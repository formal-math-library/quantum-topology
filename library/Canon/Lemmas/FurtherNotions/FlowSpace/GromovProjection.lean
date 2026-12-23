/-
The first singular vectors of a Borel–Anosov representation and the Gromov product.
-/
import Canon.Lemmas.FurtherNotions.Anosov.FlowSplitting
import Canon.Lemmas.FurtherNotions.FlowSpace.WordLine

/-!
# Singular vectors and the Gromov product

Let the singular values of a representation of a word-hyperbolic group separate linearly in the word
length.  Then the spans of the first left singular vectors of the images of two elements are
exponentially close in the Gromov product of the elements.

## Main results

* `FurtherNotions.FlowSpace.dist_one_eq_wordLength`: word length as a distance in the Cayley graph.
* `FurtherNotions.FlowSpace.exists_norm_topProj_sub_le`: that estimate.
-/

open FockGoncharov GarsideBaxter.Anosov FurtherNotions.Anosov SimpleGraph
open scoped MatrixGroups

namespace FurtherNotions.FlowSpace

variable {G : Type*} [Group G] {S : Set G} {m : ℕ} {ρ : G →* RealPGL m}

/-- The word length is the distance from `1` in the Cayley graph. -/
theorem dist_one_eq_wordLength (hS : Subgroup.closure S = ⊤) (g : G) :
    (mulCayley S).dist 1 g = wordLength S g := by
  have hc := connected_mulCayley hS
  -- a walk spells a word
  have h1 : ∀ {a b : G} (p : (mulCayley S).Walk a b), ∃ l : List G, l.length = p.length ∧
      (∀ x ∈ l, x ∈ S ∨ x⁻¹ ∈ S) ∧ a * l.prod = b := by
    intro a b p
    induction p with
    | nil => exact ⟨[], by simp⟩
    | @cons a b c h p ih =>
      obtain ⟨l, hl, hS, e⟩ := ih
      obtain ⟨-, s, hs, h | h⟩ := (mulCayley_adj' _ _ _).1 h
      · exact ⟨s :: l, by simp [hl], by simpa [hs] using hS, by rw [← e, ← h]; simp [mul_assoc]⟩
      · exact ⟨s⁻¹ :: l, by simp [hl], by simpa [hs] using hS, by rw [← e, h]; simp [mul_assoc]⟩
  -- a word is a walk
  have h2 : ∀ (l : List G) (a : G), (∀ x ∈ l, x ∈ S ∨ x⁻¹ ∈ S) →
      (mulCayley S).dist a (a * l.prod) ≤ l.length := by
    intro l
    induction l with
    | nil => simp
    | cons s l ih =>
      intro a hl
      have h3 := ih (a * s) fun x hx => hl x (List.mem_cons_of_mem s hx)
      have h4 : (mulCayley S).dist a (a * s) ≤ 1 := by
        by_cases h : a = a * s
        · simp [← h]
        · refine (dist_eq_one_iff_adj.2 ((mulCayley_adj' _ _ _).2 ⟨h, ?_⟩)).le
          rcases hl s (by simp) with hs | hs
          · exact ⟨s, hs, Or.inl rfl⟩
          · exact ⟨s⁻¹, hs, Or.inr (by simp)⟩
      rw [List.prod_cons, ← mul_assoc, List.length_cons]
      exact (hc.dist_triangle (v := a * s)).trans (by omega)
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist 1 g
  obtain ⟨l, hl, hl', e⟩ := h1 p
  rw [one_mul] at e
  have hmem : (mulCayley S).dist 1 g ∈ {k | ∃ l : List G, l.length = k ∧
      (∀ x ∈ l, x ∈ S ∨ x⁻¹ ∈ S) ∧ l.prod = g} := ⟨l, hl.trans hp, hl', e⟩
  refine le_antisymm ?_ (Nat.sInf_le hmem)
  obtain ⟨l, hl, hl', e⟩ := Nat.sInf_mem ⟨_, hmem⟩
  have h3 := h2 l 1 hl'
  rwa [one_mul, e, hl] at h3

open scoped Matrix.Norms.L2Operator

/-- The quotients of the singular values decrease exponentially in the word length. -/
theorem exists_ratio_le (h : IsBorelAnosov S ρ) : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
    ∀ (g : G) (A : GL (Fin m) ℝ), (A : RealPGL m) = ρ g → ∀ p, p + 1 < m →
      ratio A p ≤ C * Real.exp (-c * (mulCayley S).dist 1 g) := by
  obtain ⟨-, hS, c, C, hc, -, h⟩ := h
  refine ⟨c, Real.exp C, hc, (Real.exp_pos C).le, fun g A hA p hp => ?_⟩
  have h1 := h g A hA p hp
  have h2 : 0 < singularValue A.val p / singularValue A.val (p + 1) :=
    div_pos (singularValue_pos _ (by omega)) (singularValue_pos _ hp)
  have h3 : ratio A p =
      Real.exp (-Real.log (singularValue A.val p / singularValue A.val (p + 1))) := by
    rw [Real.exp_neg, Real.exp_log h2, inv_div]
    rfl
  rw [h3, ← Real.exp_add, Real.exp_le_exp, dist_one_eq_wordLength hS]
  linarith

/-- The lifts of finitely many elements have bounded condition numbers. -/
theorem exists_norm_mul_norm_inv_le (ρ : G →* RealPGL m) {s : Set G} (hs : s.Finite) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ g ∈ s, ∀ A : GL (Fin m) ℝ, (A : RealPGL m) = ρ g →
      ‖A.val‖ * ‖A⁻¹.val‖ ≤ M := by
  choose L hL using fun g => QuotientGroup.mk_surjective (ρ g)
  obtain ⟨M, hM⟩ := (hs.image fun g => ‖(L g).val‖ * ‖(L g)⁻¹.val‖).bddAbove
  refine ⟨max M 0, le_max_right _ _, fun g hg A hA => le_max_of_le_left ?_⟩
  obtain ⟨r, hr, e⟩ := exists_smul_eq_of_mk_eq (hA.trans (hL g).symm)
  have e' : A⁻¹.val = r⁻¹ • (L g)⁻¹.val := by
    rw [← mul_one A⁻¹.val, Units.inv_mul_eq_iff_eq_mul, e, Matrix.smul_mul, Matrix.mul_smul,
      Units.mul_inv, smul_smul, mul_inv_cancel₀ hr, one_smul]
  refine le_trans (le_of_eq ?_) (hM ⟨g, hg, rfl⟩)
  rw [e, e', norm_smul, norm_smul, norm_inv]
  have : ‖r‖ ≠ 0 := norm_ne_zero_iff.2 hr
  field_simp

/-- Elements at a bounded distance have almost the same first singular vectors. -/
theorem exists_norm_topProj_sub_le_of_dist (hS : S.Finite) (hSg : Subgroup.closure S = ⊤) {c C : ℝ}
    (hc : 0 < c) (hC : 0 ≤ C) (h : ∀ (g : G) (A : GL (Fin m) ℝ), (A : RealPGL m) = ρ g → ∀ p,
      p + 1 < m → ratio A p ≤ C * Real.exp (-c * (mulCayley S).dist 1 g)) (R : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ g g' : G, (mulCayley S).dist g g' ≤ R → ∀ A A' : GL (Fin m) ℝ,
      (A : RealPGL m) = ρ g → (A' : RealPGL m) = ρ g' → ∀ p,
        ‖topProj A' p - topProj A p‖ ≤ K * Real.exp (-c * (mulCayley S).dist 1 g) := by
  obtain ⟨M, hM0, hM⟩ := exists_norm_mul_norm_inv_le ρ (finite_setOf_dist_mulCayley_le hSg hS 1 R)
  refine ⟨M * (C + C * Real.exp (c * R)), by positivity, fun g g' hg A A' hA hA' p => ?_⟩
  rcases p with _ | p
  · rw [topProj_zero, topProj_zero, sub_self, norm_zero]
    positivity
  by_cases hp : p + 1 < m
  swap
  · rw [topProj_of_le _ (by omega), topProj_of_le _ (by omega), sub_self, norm_zero]
    positivity
  have h1 := norm_topProj_sub_topProj_le A (A⁻¹ * A') (p := p) (by omega)
  rw [mul_inv_cancel_left] at h1
  have h2 := h g A hA p hp
  have h3 := h g' A' hA' p hp
  have h4 := hM (g⁻¹ * g') (by
    show (mulCayley S).dist 1 (g⁻¹ * g') ≤ R
    rwa [← dist_mulCayley_eq_dist_one hSg]) (A⁻¹ * A')
    (by rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hA, hA', map_mul, map_inv])
  have h5 := (connected_mulCayley hSg).dist_triangle (u := 1) (v := g') (w := g)
  rw [SimpleGraph.dist_comm (u := g')] at h5
  have h6 : ((mulCayley S).dist 1 g : ℝ) ≤ (mulCayley S).dist 1 g' + R := by
    exact_mod_cast h5.trans (by omega)
  have h7 : Real.exp (-c * (mulCayley S).dist 1 g') ≤
      Real.exp (c * R) * Real.exp (-c * (mulCayley S).dist 1 g) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith
  refine (h1.trans (mul_le_mul h4 (add_le_add h2 (h3.trans (mul_le_mul_of_nonneg_left h7 hC)))
    (add_nonneg (ratio_nonneg _ _) (ratio_nonneg _ _)) hM0)).trans_eq (by ring)

/-- Along a geodesic from `1` the first singular vectors converge exponentially. -/
theorem exists_norm_topProj_sub_le_of_between (hS : S.Finite) (hSg : Subgroup.closure S = ⊤)
    {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (h : ∀ (g : G) (A : GL (Fin m) ℝ), (A : RealPGL m) = ρ g → ∀ p, p + 1 < m →
      ratio A p ≤ C * Real.exp (-c * (mulCayley S).dist 1 g)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x g : G, (mulCayley S).dist 1 x + (mulCayley S).dist x g =
      (mulCayley S).dist 1 g → ∀ A B : GL (Fin m) ℝ, (A : RealPGL m) = ρ x →
        (B : RealPGL m) = ρ g → ∀ p,
          ‖topProj B p - topProj A p‖ ≤ K * Real.exp (-c * (mulCayley S).dist 1 x) := by
  obtain ⟨K, hK, H⟩ := exists_norm_topProj_sub_le_of_dist hS hSg hc hC h 1
  have hr : Real.exp (-c) < 1 := by simpa using hc
  have h1r : 0 < 1 - Real.exp (-c) := sub_pos.2 hr
  have hcon := connected_mulCayley hSg
  refine ⟨K / (1 - Real.exp (-c)), by positivity, fun x g hx A B hA hB p => ?_⟩
  obtain ⟨n, hn⟩ : ∃ n, (mulCayley S).dist x g = n := ⟨_, rfl⟩
  induction n generalizing x A with
  | zero =>
    refine (H x g (hn.trans_le zero_le_one) A B hA hB p).trans
      (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    rw [le_div_iff₀ h1r]
    nlinarith [Real.exp_pos (-c)]
  | succ n ih =>
    obtain ⟨w, hw⟩ := hcon.exists_walk_length_eq_dist x g
    cases w with
    | nil => simp at hn
    | @cons _ y _ hxy w =>
      have h1 : (mulCayley S).dist x y = 1 := dist_eq_one_iff_adj.2 hxy
      have h2 : (mulCayley S).dist y g ≤ w.length := SimpleGraph.dist_le w
      have h3 := hcon.dist_triangle (u := x) (v := y) (w := g)
      have h4 := hcon.dist_triangle (u := 1) (v := x) (w := y)
      have h5 := hcon.dist_triangle (u := 1) (v := y) (w := g)
      rw [Walk.length_cons] at hw
      obtain ⟨A', hA'⟩ := QuotientGroup.mk_surjective (ρ y)
      have h6 := ih y (by omega) A' hA' (by omega)
      have h7 := H x y h1.le A A' hA hA' p
      have h8 : ((mulCayley S).dist 1 y : ℝ) = (mulCayley S).dist 1 x + 1 := by
        exact_mod_cast (by omega : (mulCayley S).dist 1 y = (mulCayley S).dist 1 x + 1)
      rw [h8, mul_add, mul_one, Real.exp_add] at h6
      have h9 := norm_add_le (topProj B p - topProj A' p) (topProj A' p - topProj A p)
      rw [sub_add_sub_cancel] at h9
      refine (h9.trans (add_le_add h6 h7)).trans_eq ?_
      field_simp
      ring

/-- **Singular vectors and the Gromov product.**  If the singular values of a representation of a
word-hyperbolic group separate linearly in the word length, the first left singular vectors of the
images of two elements are exponentially close in the Gromov product `N` of the elements. -/
theorem exists_norm_topProj_sub_le (hG : Group.IsWordHyperbolic G) (h : IsBorelAnosov S ρ) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ (g h : G) (N : ℕ),
      2 * N + (mulCayley S).dist g h ≤ (mulCayley S).dist 1 g + (mulCayley S).dist 1 h →
        ∀ A B : GL (Fin m) ℝ, (A : RealPGL m) = ρ g → (B : RealPGL m) = ρ h → ∀ p,
          ‖topProj B p - topProj A p‖ ≤ K * Real.exp (-c * N) := by
  obtain ⟨c, C, hc, hC, H⟩ := exists_ratio_le h
  obtain ⟨hS, hSg, -⟩ := h
  obtain ⟨δ, hδ⟩ := exists_fourPoint_word hG hS hSg
  obtain ⟨K, hK, H1⟩ := exists_norm_topProj_sub_le_of_between hS hSg hc hC H
  obtain ⟨K', hK', H2⟩ := exists_norm_topProj_sub_le_of_dist hS hSg hc hC H (2 * δ)
  have hcon := connected_mulCayley hSg
  refine ⟨c, K + K' + K, hc, by positivity, fun g h N hN A B hA hB p => ?_⟩
  -- the points of two geodesics at the distance `N` from `1`
  have hex (g : G) (hg : N ≤ (mulCayley S).dist 1 g) : ∃ x, (mulCayley S).dist 1 x = N ∧
      N + (mulCayley S).dist x g = (mulCayley S).dist 1 g := by
    obtain ⟨w, hw⟩ := hcon.exists_walk_length_eq_dist 1 g
    have h1 := w.dist_getVert_getVert_of_length_eq_dist hw hcon (Nat.zero_le N) (hw.ge.trans' hg)
    have h2 := w.dist_getVert_getVert_of_length_eq_dist hw hcon (hw.ge.trans' hg) le_rfl
    rw [Walk.getVert_zero, Nat.sub_zero] at h1
    rw [Walk.getVert_length] at h2
    exact ⟨w.getVert N, h1, by omega⟩
  have t1 := hcon.dist_triangle (u := 1) (v := g) (w := h)
  have t2 := hcon.dist_triangle (u := 1) (v := h) (w := g)
  rw [SimpleGraph.dist_comm (u := h)] at t2
  obtain ⟨x, hx, hxg⟩ := hex g (by omega)
  obtain ⟨y, hy, hyh⟩ := hex h (by omega)
  have h1 := hδ 1 x g h
  have h2 := hδ 1 y h x
  have h3 : (mulCayley S).dist x y ≤ 2 * δ := by
    rw [SimpleGraph.dist_comm (u := y) (v := x), SimpleGraph.dist_comm (u := h) (v := x)] at h2
    omega
  obtain ⟨A', hA'⟩ := QuotientGroup.mk_surjective (ρ x)
  obtain ⟨B', hB'⟩ := QuotientGroup.mk_surjective (ρ y)
  have e1 := H1 x g (by omega) A' A hA' hA p
  have e2 := H2 x y h3 A' B' hA' hB' p
  have e3 := H1 y h (by omega) B' B hB' hB p
  rw [hx] at e1 e2
  rw [hy] at e3
  rw [norm_sub_rev] at e1
  calc ‖topProj B p - topProj A p‖ = ‖(topProj B p - topProj B' p) + (topProj B' p - topProj A' p) +
        (topProj A' p - topProj A p)‖ := by congr 1; abel
    _ ≤ K * Real.exp (-c * N) + K' * Real.exp (-c * N) + K * Real.exp (-c * N) :=
        (norm_add₃_le).trans (add_le_add (add_le_add e3 e2) e1)
    _ = _ := by ring

end FurtherNotions.FlowSpace
