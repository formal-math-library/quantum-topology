/-
Identities of the structure constants of an invariant inner product, summed over colourings.
-/
import Canon.Lemmas.Gauge.ChernWeilClosed
import Canon.Lemmas.Gauge.GraphForm

/-!
# The structure constants summed over colourings

The structure constants of an invariant inner product in an orthonormal basis are invariant under
cyclic permutations, antisymmetric, and satisfy the Jacobi identity.  For two vertices joined by
an edge, the colours summed, this gives two identities: with a second edge between them that
carries an antisymmetric tensor of vanishing contraction with the bracket the sum is zero, and
without one the three ways to attach the four other slots add up to zero.

## Main definitions

* `Gauge.AxelrodSinger.IsBracketTensor`: cyclic, antisymmetric, Jacobi.
* `Gauge.AxelrodSinger.vertexWeight`: the product of the constants over the vertices.

## Main results

* `Gauge.AxelrodSinger.isBracketTensor_structureConstant`
* `Gauge.AxelrodSinger.sum_bubble_eq_zero`: two vertices with two edges between them.
* `Gauge.AxelrodSinger.sum_exchange_eq_zero`: two vertices with one edge between them.

This file contains lemmas and auxiliary definitions only.
-/

open Module Function
open scoped Manifold ContDiff

noncomputable section

namespace Gauge.AxelrodSinger

/-- Constants with the symmetries of the structure constants of an invariant inner product. -/
structure IsBracketTensor {κ : Type*} [Fintype κ] (σ : κ → κ → κ → ℝ) : Prop where
  /-- Invariance under cyclic permutations. -/
  cycle : ∀ a b c, σ a b c = σ b c a
  /-- Antisymmetry. -/
  swap : ∀ a b c, σ a b c = -σ a c b
  /-- The Jacobi identity. -/
  jacobi : ∀ a c d f,
    ∑ e, (σ a c e * σ e d f + σ a d e * σ e f c + σ a f e * σ e c d) = 0

section LieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {B : LinearMap.BilinForm ℝ E}

/-- An invariant symmetric form is invariant under the bracket. -/
theorem bilin_modelBracket (hB : ∀ x y, B x y = B y x)
    (hinv : IsInvariantUnderAdjointAction I G B) (x y z : E) :
    B x (modelBracket I G y z) = B (modelBracket I G x y) z := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  let B' : GroupLieAlgebra I G →ₗ[ℝ] GroupLieAlgebra I G →ₗ[ℝ] ℝ := B
  let pol : LieGroup.invariantForms I G 2 := ⟨
    (B'.compMultilinearMap (MultilinearMap.ofSubsingleton ℝ (GroupLieAlgebra I G)
      (GroupLieAlgebra I G) (0 : Fin 1) LinearMap.id)).uncurryRight,
    fun σ u => by
      have e : ∀ u : Fin 2 → GroupLieAlgebra I G,
          (B'.compMultilinearMap (MultilinearMap.ofSubsingleton ℝ (GroupLieAlgebra I G)
            (GroupLieAlgebra I G) (0 : Fin 1) LinearMap.id)).uncurryRight u = B' (u 0) (u 1) :=
        fun u => rfl
      rw [e, e]
      obtain rfl | rfl : σ = 1 ∨ σ = Equiv.swap 0 1 := by revert σ; decide
      · rfl
      · simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
        exact hB _ _,
    fun g u => hinv g _ _⟩
  have h := LieGroup.invariantForms.sum_lie_eq_zero pol (show GroupLieAlgebra I G from y)
    ![(show GroupLieAlgebra I G from x), (show GroupLieAlgebra I G from z)]
  rw [Fin.sum_univ_two] at h
  have h' : B (modelBracket I G y x) z + B x (modelBracket I G y z) = 0 := h
  rw [(modelBracket_linear I G y y x 1).2.2.2.2, map_neg, LinearMap.neg_apply] at h'
  linarith

/-- **The structure constants in an orthonormal basis.** -/
theorem isBracketTensor_structureConstant (hB : ∀ x y, B x y = B y x)
    (hinv : IsInvariantUnderAdjointAction I G B) {b : Basis (Fin (finrank ℝ E)) ℝ E}
    (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0) :
    IsBracketTensor (structureConstant I (G := G) B b) where
  cycle i j k := by
    rw [structureConstant_eq, structureConstant_eq, bilin_modelBracket hB hinv (b j)]
    exact hB _ _
  swap i j k := by
    rw [structureConstant_eq, structureConstant_eq,
      (modelBracket_linear I G (b j) (b j) (b k) 1).2.2.2.2, map_neg]
  jacobi := sum_structureConstant_ihx hB hb

end LieGroup

variable {κ : Type*} [Fintype κ] {σ : κ → κ → κ → ℝ}

/-- Two edges between two vertices, one of them with a tensor without contraction with the
bracket. -/
theorem IsBracketTensor.sum_bubble (hσ : IsBracketTensor σ) {r : κ → κ → ℝ}
    (hr : ∀ c d, r d c = -r c d) (hr0 : ∀ a, ∑ c, ∑ d, σ a c d * r c d = 0) (a b : κ) :
    ∑ e, ∑ c, ∑ d, σ a e c * σ b e d * r c d = 0 := by
  have hz : ∑ c, ∑ d, ∑ e, (σ a c e * σ e d b + σ a d e * σ e b c + σ a b e * σ e c d) * r c d
      = 0 :=
    Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => by
      rw [← Finset.sum_mul, hσ.jacobi, zero_mul]
  simp only [add_mul, Finset.sum_add_distrib] at hz
  have h3 : ∑ c, ∑ d, ∑ e, σ a b e * σ e c d * r c d = 0 := by
    rw [Finset.sum_comm_cycle]
    refine Finset.sum_eq_zero fun e _ => ?_
    simp only [mul_assoc, ← Finset.mul_sum, hr0, mul_zero]
  have h2 : ∑ c, ∑ d, ∑ e, σ a d e * σ e b c * r c d =
      ∑ c, ∑ d, ∑ e, σ a c e * σ e d b * r c d := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ =>
      Finset.sum_congr rfl fun e _ => ?_
    rw [hσ.swap e b d, hr c d]
    ring
  rw [h2, h3, add_zero, ← two_mul, mul_eq_zero] at hz
  rw [← neg_eq_zero, ← hz.resolve_left two_ne_zero, Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => ?_
  rw [hσ.swap a e c, hσ.cycle e d b, hσ.cycle d b e]
  ring

/-- A value of the constants in any order of the three slots. -/
theorem IsBracketTensor.exists_sign (hσ : IsBracketTensor σ) {k i j : Fin 3} (hki : k ≠ i)
    (hkj : k ≠ j) (hij : i ≠ j) :
    ∃ s : ℝ, ∀ f : Fin 3 → κ, σ (f 0) (f 1) (f 2) = s * σ (f k) (f i) (f j) := by
  have h1 : ∀ a b c, σ b a c = -σ a b c := fun a b c => by
    rw [hσ.cycle b a c, hσ.swap a c b]
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ne_eq, not_true_eq_false, Fin.reduceEq] at hki hkj hij ⊢
  · exact ⟨1, fun f => by ring⟩
  · exact ⟨-1, fun f => by rw [hσ.swap (f 0) (f 2) (f 1)]; ring⟩
  · exact ⟨-1, fun f => by rw [h1 (f 0) (f 1) (f 2)]; ring⟩
  · exact ⟨1, fun f => by rw [hσ.cycle (f 0) (f 1) (f 2)]; ring⟩
  · exact ⟨1, fun f => by rw [hσ.cycle (f 2) (f 0) (f 1)]; ring⟩
  · exact ⟨-1, fun f => by rw [hσ.swap (f 0) (f 1) (f 2), hσ.cycle (f 0) (f 2) (f 1)]; ring⟩

/-- Summing over the colour of one slot counts every colouring once for each colour. -/
theorem sum_sum_update {S : Type*} [Fintype S] [DecidableEq S] (F : (S → κ) → ℝ) (a : S) :
    ∑ c : S → κ, ∑ e, F (update c a e) = Fintype.card κ * ∑ c : S → κ, F c := by
  let φ : (S → κ) × κ ≃ (S → κ) × κ :=
    { toFun := fun ce => (update ce.1 a ce.2, ce.1 a)
      invFun := fun ce => (update ce.1 a ce.2, ce.1 a)
      left_inv := fun ce => by simp
      right_inv := fun ce => by simp }
  rw [← Fintype.sum_prod_type' (fun c e => F (update c a e))]
  refine (Fintype.sum_equiv φ _ (fun ce => F ce.1) fun ce => rfl).trans ?_
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  simp

variable {m : ℕ}

/-- The product over the vertices of the constants at the colours of the three slots. -/
def vertexWeight (σ : κ → κ → κ → ℝ) (c : Fin m × Fin 3 → κ) : ℝ :=
  ∏ v : Fin m, σ (c (v, 0)) (c (v, 1)) (c (v, 2))

omit [Fintype κ] in
/-- The weight is the constants at two vertices times a factor that does not see their colours. -/
theorem exists_vertexWeight_split {v w : Fin m} (hvw : v ≠ w) (c : Fin m × Fin 3 → κ) :
    ∃ K : ℝ, ∀ c' : Fin m × Fin 3 → κ,
      (∀ s : Fin m × Fin 3, s.1 ≠ v → s.1 ≠ w → c' s = c s) →
      vertexWeight σ c' =
        σ (c' (v, 0)) (c' (v, 1)) (c' (v, 2)) * σ (c' (w, 0)) (c' (w, 1)) (c' (w, 2)) * K := by
  refine ⟨∏ u ∈ (Finset.univ.erase v).erase w, σ (c (u, 0)) (c (u, 1)) (c (u, 2)),
    fun c' h => ?_⟩
  rw [vertexWeight, ← Finset.mul_prod_erase _ _ (Finset.mem_univ v), mul_assoc,
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hvw.symm, Finset.mem_univ w⟩)]
  refine congrArg (_ * ·) (congrArg (_ * ·) (Finset.prod_congr rfl fun u hu => ?_))
  simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hu
  simp only [h (u, _) hu.2 hu.1]

variable [DecidableEq κ]

/-- **Two vertices with two edges between them.**  One edge has one colour at both ends, the other
carries an antisymmetric tensor whose contraction with the bracket vanishes, and the rest does not
see the colours of the two edges: the sum over all colourings is zero. -/
theorem sum_bubble_eq_zero (hσ : IsBracketTensor σ) {r : κ → κ → ℝ}
    (hr : ∀ c d, r d c = -r c d) (hr0 : ∀ a, ∑ c, ∑ d, σ a c d * r c d = 0)
    {v w : Fin m} (hvw : v ≠ w) {i j i' j' : Fin 3} (hij : i ≠ j) (hij' : i' ≠ j')
    (R : (Fin m × Fin 3 → κ) → ℝ)
    (hR : ∀ c c' : Fin m × Fin 3 → κ,
      (∀ s, s ≠ (v, i) → s ≠ (v, j) → s ≠ (w, i') → s ≠ (w, j') → c s = c' s) →
      c (v, i) = c (w, i') → c' (v, i) = c' (w, i') → R c = R c') :
    ∑ c, vertexWeight σ c *
      (if c (v, i) = c (w, i') then r (c (v, j)) (c (w, j')) * R c else 0) = 0 := by
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨e₀⟩⟩
  · have : IsEmpty (Fin m × Fin 3 → κ) := ⟨fun c => hκ.false (c (v, i))⟩
    simp
  set F : (Fin m × Fin 3 → κ) → ℝ := fun c =>
    vertexWeight σ c * if c (v, i) = c (w, i') then r (c (v, j)) (c (w, j')) * R c else 0
  have hn : ((Fintype.card κ : ℝ)) ≠ 0 := by
    have : Nonempty κ := ⟨e₀⟩
    exact_mod_cast Fintype.card_ne_zero
  suffices h : ∀ c : Fin m × Fin 3 → κ, ∑ e, ∑ e', ∑ x, ∑ y,
      F (update (update (update (update c (v, i) e) (w, i') e') (v, j) x) (w, j') y) = 0 by
    have h1 : (Fintype.card κ : ℝ) * ((Fintype.card κ : ℝ) * ((Fintype.card κ : ℝ) *
        ((Fintype.card κ : ℝ) * ∑ c, F c))) = 0 := by
      rw [← sum_sum_update F (w, j'), ← sum_sum_update _ (v, j), ← sum_sum_update _ (w, i'),
        ← sum_sum_update _ (v, i)]
      exact Finset.sum_eq_zero fun c _ => h c
    simpa [hn] using h1
  intro c
  obtain ⟨k, hki, hkj⟩ := (by decide : ∀ i j : Fin 3, ∃ k, k ≠ i ∧ k ≠ j) i j
  obtain ⟨k', hki', hkj'⟩ := (by decide : ∀ i j : Fin 3, ∃ k, k ≠ i ∧ k ≠ j) i' j'
  obtain ⟨s, hs⟩ := hσ.exists_sign hki hkj hij
  obtain ⟨s', hs'⟩ := hσ.exists_sign hki' hkj' hij'
  obtain ⟨K, hK⟩ := exists_vertexWeight_split (σ := σ) hvw c
  set C : κ → κ → κ → κ → Fin m × Fin 3 → κ := fun e e' x y =>
    update (update (update (update c (v, i) e) (w, i') e') (v, j) x) (w, j') y with hC
  have hne : ∀ a b : Fin 3, ((v, a) : Fin m × Fin 3) ≠ (w, b) := fun a b e =>
    hvw (congrArg Prod.fst e)
  have hvi : ∀ e e' x y, C e e' x y (v, i) = e := fun e e' x y => by
    simp [hC, update_of_ne, hne, hij]
  have hwi : ∀ e e' x y, C e e' x y (w, i') = e' := fun e e' x y => by
    simp [hC, update_of_ne, (hne _ _).symm, hij']
  have hvj : ∀ e e' x y, C e e' x y (v, j) = x := fun e e' x y => by
    simp [hC, update_of_ne, hne]
  have hwj : ∀ e e' x y, C e e' x y (w, j') = y := fun e e' x y => by simp [hC]
  have ho : ∀ e e' x y s, s ≠ (v, i) → s ≠ (v, j) → s ≠ (w, i') → s ≠ (w, j') →
      C e e' x y s = c s := fun e e' x y s h1 h2 h3 h4 => by
    simp [hC, update_of_ne h1, update_of_ne h2, update_of_ne h3, update_of_ne h4]
  have hweight : ∀ e e' x y, vertexWeight σ (C e e' x y) =
      σ (c (v, k)) e x * σ (c (w, k')) e' y * (s * s' * K) := fun e e' x y => by
    rw [hK _ fun t h1 h2 => ho _ _ _ _ t (fun h => h1 (congrArg Prod.fst h)) (fun h => h1 (congrArg Prod.fst h))
      (fun h => h2 (congrArg Prod.fst h)) (fun h => h2 (congrArg Prod.fst h)), hs fun a => C e e' x y (v, a),
      hs' fun a => C e e' x y (w, a)]
    simp only [hvi, hvj, hwi, hwj, ho _ _ _ _ (v, k) (by simp [hki]) (by simp [hkj])
      (hne _ _) (hne _ _), ho _ _ _ _ (w, k') (hne _ _).symm (hne _ _).symm (by simp [hki'])
      (by simp [hkj'])]
    ring
  set R₀ := R (C e₀ e₀ e₀ e₀)
  show ∑ e, ∑ e', ∑ x, ∑ y, F (C e e' x y) = 0
  have hterm : ∀ e e' x y, F (C e e' x y) = if e = e' then
      σ (c (v, k)) e x * σ (c (w, k')) e y * r x y * (s * s' * K * R₀) else 0 := by
    intro e e' x y
    simp only [F, hvi, hwi, hvj, hwj, hweight]
    split_ifs with he
    · subst he
      rw [hR (C e e x y) (C e₀ e₀ e₀ e₀) (fun t h1 h2 h3 h4 => by
        rw [ho _ _ _ _ t h1 h2 h3 h4, ho _ _ _ _ t h1 h2 h3 h4]) (by rw [hvi, hwi])
        (by rw [hvi, hwi])]
      ring
    · ring
  simp only [hterm]
  calc ∑ e, ∑ e', ∑ x, ∑ y, (if e = e' then
        σ (c (v, k)) e x * σ (c (w, k')) e y * r x y * (s * s' * K * R₀) else 0)
      = ∑ e, ∑ x, ∑ y, σ (c (v, k)) e x * σ (c (w, k')) e y * r x y * (s * s' * K * R₀) :=
        Finset.sum_congr rfl fun e _ => by
          rw [Finset.sum_eq_single e (fun e' _ h => by simp [Ne.symm h]) (by simp)]
          simp
    _ = 0 := by
        simp only [← Finset.sum_mul, hσ.sum_bubble hr hr0, zero_mul]

/-- **Two vertices with one edge between them.**  Where the rest does not see the colour of the
edge, the colourings and their exchanges at the ends of the edge add up to zero. -/
theorem sum_exchange_eq_zero (hσ : IsBracketTensor σ) {v w : Fin m} (hvw : v ≠ w)
    {i x j y y' : Fin 3} (hxi : x ≠ i) (hyj : y ≠ j) (hyj' : y' ≠ j) (hyy : y ≠ y')
    (R : (Fin m × Fin 3 → κ) → ℝ)
    (hR : ∀ c c' : Fin m × Fin 3 → κ, (∀ s, s ≠ (v, i) → s ≠ (w, j) → c s = c' s) →
      c (v, i) = c (w, j) → c' (v, i) = c' (w, j) → R c = R c') :
    ∑ c, (vertexWeight σ c - vertexWeight σ (c ∘ Equiv.swap (v, x) (w, y)) -
        vertexWeight σ (c ∘ Equiv.swap (v, x) (w, y'))) *
      (if c (v, i) = c (w, j) then R c else 0) = 0 := by
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨e₀⟩⟩
  · have : IsEmpty (Fin m × Fin 3 → κ) := ⟨fun c => hκ.false (c (v, i))⟩
    simp
  set W : (Fin m × Fin 3 → κ) → ℝ := fun c =>
    vertexWeight σ c - vertexWeight σ (c ∘ Equiv.swap (v, x) (w, y)) -
      vertexWeight σ (c ∘ Equiv.swap (v, x) (w, y'))
  set F : (Fin m × Fin 3 → κ) → ℝ := fun c =>
    W c * if c (v, i) = c (w, j) then R c else 0
  have hn : ((Fintype.card κ : ℝ)) ≠ 0 := by
    have : Nonempty κ := ⟨e₀⟩
    exact_mod_cast Fintype.card_ne_zero
  suffices h : ∀ c : Fin m × Fin 3 → κ, ∑ e, ∑ e', F (update (update c (v, i) e) (w, j) e') = 0 by
    have h1 : (Fintype.card κ : ℝ) * ((Fintype.card κ : ℝ) * ∑ c, F c) = 0 := by
      rw [← sum_sum_update F (w, j), ← sum_sum_update _ (v, i)]
      exact Finset.sum_eq_zero fun c _ => h c
    simpa [hn] using h1
  intro c
  obtain ⟨x', hxx, hxi'⟩ := (by decide : ∀ i j : Fin 3, ∃ k, k ≠ i ∧ k ≠ j) x i
  obtain ⟨s, hs⟩ := hσ.exists_sign hxx hxi' hxi
  obtain ⟨s', hs'⟩ := hσ.exists_sign hyj.symm hyj'.symm hyy
  obtain ⟨K, hK⟩ := exists_vertexWeight_split (σ := σ) hvw c
  set C : κ → Fin m × Fin 3 → κ := fun e => update (update c (v, i) e) (w, j) e with hC
  have hne : ∀ a b : Fin 3, ((v, a) : Fin m × Fin 3) ≠ (w, b) := fun a b e =>
    hvw (congrArg Prod.fst e)
  have hvi : ∀ e, C e (v, i) = e := fun e => by simp [hC, update_of_ne, hne]
  have hwj : ∀ e, C e (w, j) = e := fun e => by simp [hC]
  have ho : ∀ e s, s ≠ (v, i) → s ≠ (w, j) → C e s = c s := fun e s h1 h2 => by
    simp [hC, update_of_ne h1, update_of_ne h2]
  set a := c (v, x)
  set a' := c (v, x')
  set b₁ := c (w, y)
  set b₂ := c (w, y')
  have hva : ∀ e, C e (v, x) = a := fun e => ho e _ (by simp [hxi]) (hne _ _)
  have hva' : ∀ e, C e (v, x') = a' := fun e => ho e _ (by simp [hxi']) (hne _ _)
  have hwb₁ : ∀ e, C e (w, y) = b₁ := fun e => ho e _ (hne _ _).symm (by simp [hyj])
  have hwb₂ : ∀ e, C e (w, y') = b₂ := fun e => ho e _ (hne _ _).symm (by simp [hyj'])
  -- the weight at any exchange
  have hout : ∀ (e : κ) (t : Fin m × Fin 3) (z : Fin 3), t.1 ≠ v → t.1 ≠ w →
      (C e ∘ Equiv.swap (v, x) (w, z)) t = c t := fun e t z h1 h2 => by
    rw [comp_apply, Equiv.swap_apply_of_ne_of_ne (fun h => h1 (congrArg Prod.fst h)) (fun h => h2 (congrArg Prod.fst h)),
      ho e t (fun h => h1 (congrArg Prod.fst h)) (fun h => h2 (congrArg Prod.fst h))]
  have hw0 : ∀ e, vertexWeight σ (C e) = σ a' a e * σ e b₁ b₂ * (s * s' * K) := fun e => by
    rw [hK _ fun t h1 h2 => ho e t (fun h => h1 (congrArg Prod.fst h)) (fun h => h2 (congrArg Prod.fst h)),
      hs fun k => C e (v, k), hs' fun k => C e (w, k)]
    simp only [hvi, hwj, hva, hva', hwb₁, hwb₂]
    ring
  have hw1 : ∀ e, vertexWeight σ (C e ∘ Equiv.swap (v, x) (w, y)) =
      σ a' b₁ e * σ e a b₂ * (s * s' * K) := fun e => by
    rw [hK _ fun t h1 h2 => hout e t y h1 h2,
      hs fun k => (C e ∘ Equiv.swap (v, x) (w, y)) (v, k),
      hs' fun k => (C e ∘ Equiv.swap (v, x) (w, y)) (w, k)]
    simp only [comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    rw [Equiv.swap_apply_of_ne_of_ne (by simp [hxx]) (hne _ _),
      Equiv.swap_apply_of_ne_of_ne (by simp [hxi.symm]) (hne _ _),
      Equiv.swap_apply_of_ne_of_ne (hne _ _).symm (by simp [hyj.symm]),
      Equiv.swap_apply_of_ne_of_ne (hne _ _).symm (by simp [hyy.symm])]
    simp only [hvi, hwj, hva, hva', hwb₁, hwb₂]
    ring
  have hw2 : ∀ e, vertexWeight σ (C e ∘ Equiv.swap (v, x) (w, y')) =
      σ a' b₂ e * σ e b₁ a * (s * s' * K) := fun e => by
    rw [hK _ fun t h1 h2 => hout e t y' h1 h2,
      hs fun k => (C e ∘ Equiv.swap (v, x) (w, y')) (v, k),
      hs' fun k => (C e ∘ Equiv.swap (v, x) (w, y')) (w, k)]
    simp only [comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    rw [Equiv.swap_apply_of_ne_of_ne (by simp [hxx]) (hne _ _),
      Equiv.swap_apply_of_ne_of_ne (by simp [hxi.symm]) (hne _ _),
      Equiv.swap_apply_of_ne_of_ne (hne _ _).symm (by simp [hyj'.symm]),
      Equiv.swap_apply_of_ne_of_ne (hne _ _).symm (by simp [hyy])]
    simp only [hvi, hwj, hva, hva', hwb₁, hwb₂]
    ring
  set R₀ := R (C e₀)
  calc ∑ e, ∑ e', F (update (update c (v, i) e) (w, j) e') = ∑ e, F (C e) := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.sum_eq_single e (fun e' _ h => ?_) (by simp)]
        have : update (update c (v, i) e) (w, j) e' (v, i) = e := by simp [update_of_ne, hne]
        simp only [F, this, update_self, if_neg (Ne.symm h), mul_zero]
    _ = ∑ e, (σ a' a e * σ e b₁ b₂ + σ a' b₁ e * σ e b₂ a + σ a' b₂ e * σ e a b₁) *
          (s * s' * K * R₀) := by
        refine Finset.sum_congr rfl fun e _ => ?_
        simp only [F, W, hw0, hw1, hw2, hvi, hwj, if_true]
        rw [hR (C e) (C e₀) (fun t h1 h2 => by rw [ho e t h1 h2, ho e₀ t h1 h2])
          (by rw [hvi, hwj]) (by rw [hvi, hwj]), hσ.swap e b₂ a, hσ.swap e a b₁,
          hσ.swap e b₁ a]
        ring
    _ = 0 := by rw [← Finset.sum_mul, hσ.jacobi, zero_mul]

end Gauge.AxelrodSinger

end
