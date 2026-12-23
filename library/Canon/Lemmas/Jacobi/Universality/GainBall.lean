/-
The gain of a configuration with an empty annulus around a point.
-/
import Canon.Lemmas.Jacobi.Universality.Pointwise

/-!
# The gain of a ball

If no vertex of a configuration lies in a wide annulus around a point and some edge crosses it,
then the coordinate vectors at the vertices inside the ball move the ends of every edge that is
not inside it by little against the length of the edge, and there are more of these vectors than
half-edges of the edges inside.  Annuli of width a power of the radius exist around the double
points, unless the legs at the double points are confined, and around the origin when a trivalent
vertex is far away.

## Main results

* `Jacobi.Universality.exists_gap`: the pigeonhole for an empty annulus.
* `Jacobi.Universality.exists_crossing_columns`: the vectors of a ball with an empty annulus.
* `Jacobi.Universality.exists_columns_centres`, `Jacobi.Universality.exists_columns_infinity`:
  the two annuli.
* `Jacobi.Universality.Tree.exists_gain_centres`, `Jacobi.Universality.Tree.exists_gain_infinity`:
  the gains of the density times the volume of a closest tree.
-/

open Jacobi.Diagram

noncomputable section

namespace Jacobi.Universality

/-- Between `A` and `B` there is an interval of ratio `(B / A) ^ (1 / N)` free of given numbers,
fewer than `N`. -/
theorem exists_gap {ι : Type*} [Fintype ι] (x : ι → ℝ) {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B)
    {N : ℕ} (hN : Fintype.card ι < N) :
    ∃ a, A ≤ a ∧ a * (B / A) ^ (N : ℝ)⁻¹ ≤ B ∧
      ∀ i, x i ≤ a ∨ a * (B / A) ^ (N : ℝ)⁻¹ ≤ x i := by
  set ρ := (B / A) ^ (N : ℝ)⁻¹
  have hρ : 1 ≤ ρ := Real.one_le_rpow ((one_le_div hA).2 hAB) (by positivity)
  have hρN : ρ ^ N = B / A :=
    Real.rpow_inv_natCast_pow ((zero_le_one.trans ((one_le_div hA).2 hAB))) (by omega)
  by_contra! h
  choose f hf using fun i : Fin N => h (A * ρ ^ (i : ℕ)) (le_mul_of_one_le_right hA.le
    (one_le_pow₀ hρ)) (by
      rw [mul_assoc, ← pow_succ, ← le_div_iff₀' hA, ← hρN]
      exact pow_le_pow_right₀ hρ i.2)
  have key : ∀ i j : Fin N, f i = f j → i ≤ j := fun i j hij => by
    by_contra hlt
    have h1 := (hf i).1
    have h2 := (hf j).2
    rw [hij] at h1
    rw [mul_assoc, ← pow_succ] at h2
    have h3 : A * ρ ^ ((j : ℕ) + 1) ≤ A * ρ ^ (i : ℕ) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hρ (not_le.1 hlt)) hA.le
    linarith
  have hle := Fintype.card_le_of_injective f fun i j hij =>
    le_antisymm (key i j hij) (key j i hij.symm)
  rw [Fintype.card_fin] at hle
  omega

/-- The reciprocal of the width of the annulus. -/
theorem div_rpow_self {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (β : ℝ) :
    1 ≤ (A / B) ^ β * (B / A) ^ β := by
  rw [← Real.mul_rpow (by positivity) (by positivity),
    show A / B * (B / A) = 1 by field_simp, Real.one_rpow]

variable {t s : ℕ} {D : Diagram (Fin t) (Fin s)} {γ : ℝ → Space} {P : Finset ℝ} {r : ℝ}
  {c : (Fin s → ℝ) × (Fin t → Space)} {S : Tree t s}
  {q : HalfEdge (Fin t) (Fin s) → Fin t ⊕ Fin s → Space} {C' K a b : ℝ} {p : Space}

/-- **The vectors of a ball with an empty annulus.**  If an edge crosses the annulus, the vectors
at the vertices of the ball outnumber the half-edges of the edges inside, and on the other edges
they move the ends by at most a multiple of `a / b` times the length. -/
theorem exists_crossing_columns {point : Fin t ⊕ Fin s → Space} {w : Fin t ⊕ Fin s → ℝ}
    (hC' : 0 ≤ C') (hK : 0 ≤ K) (ha : 0 < a)
    (hgap : ∀ v, ‖point v - p‖ ≤ a ∨ b ≤ ‖point v - p‖)
    (hab : (1 + C' * K) * a < b) (hab' : 2 * a ≤ b)
    (hw : ∀ v, ‖point v - p‖ ≤ a → w v ≤ K * a)
    (hqv : ∀ h v, q h v ≠ 0 → ‖point v - point (vertexOf h)‖ ≤ C' * w (vertexOf h))
    (hqn : ∀ h v, ‖q h v‖ ≤ C' * w (vertexOf h))
    (hcross : ∃ h, ‖point (vertexOf h) - p‖ ≤ a ∧ a < ‖point (vertexOf (D.pair h)) - p‖) :
    ∃ cols inner : Finset (HalfEdge (Fin t) (Fin s)), inner ⊆ cols ∧
      (∀ h ∈ inner, D.pair h ∈ inner) ∧ inner.card < cols.card ∧
      ∀ h ∉ inner, ∀ x ∈ cols, ‖Convergence.edgeVelocity D h (q x)‖ ≤
        2 * (C' * K) * (a / b) * ‖point (vertexOf (D.pair h)) - point (vertexOf h)‖ := by
  classical
  set cols := Finset.univ.filter fun h : HalfEdge (Fin t) (Fin s) =>
    ‖point (vertexOf h) - p‖ ≤ a
  set inner := Finset.univ.filter fun h : HalfEdge (Fin t) (Fin s) =>
    ‖point (vertexOf h) - p‖ ≤ a ∧ ‖point (vertexOf (D.pair h)) - p‖ ≤ a
  have hsub : inner ⊆ cols := fun h hh => by
    simp only [inner, cols, Finset.mem_filter] at hh ⊢
    exact ⟨hh.1, hh.2.1⟩
  refine ⟨cols, inner, hsub, fun h hh => ?_,
    Finset.card_lt_card (hsub.ssubset_of_ne fun he => ?_), fun h hh x hx => ?_⟩
  · simp only [inner, Finset.mem_filter] at hh ⊢
    refine ⟨Finset.mem_univ _, hh.2.2, ?_⟩
    rw [D.pair_pair]
    exact hh.2.1
  · obtain ⟨h, h1, h2⟩ := hcross
    have hm : h ∈ cols := by simp [cols, h1]
    rw [← he] at hm
    simp only [inner, Finset.mem_filter] at hm
    exact h2.not_ge hm.2.2
  have hb0 : 0 < b := by linarith
  have hxa : ‖point (vertexOf x) - p‖ ≤ a := by simpa [cols] using hx
  have hwx : C' * w (vertexOf x) ≤ C' * K * a := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hw _ hxa) hC'
  have hzero : ∀ v, a < ‖point v - p‖ → q x v = 0 := fun v hv => by
    by_contra hne
    have h1 := (hqv x v hne).trans hwx
    have h2 : b ≤ ‖point v - p‖ := (hgap v).resolve_left hv.not_ge
    have h3 := norm_sub_le_norm_sub_add_norm_sub (point v) (point (vertexOf x)) p
    linarith
  show ‖q x (vertexOf (D.pair h)) - q x (vertexOf h)‖ ≤ _
  set u := vertexOf (D.pair h)
  set v := vertexOf h
  have hnn : 0 ≤ 2 * (C' * K) * (a / b) * ‖point u - point v‖ := by positivity
  rcases le_or_gt ‖point v - p‖ a with hv | hv <;> rcases le_or_gt ‖point u - p‖ a with hu | hu
  · exact absurd (by simp [inner, u, v, hv, hu] : h ∈ inner) hh
  all_goals
    first
      | (rw [hzero u hu, hzero v hv, sub_self, norm_zero]; exact hnn)
      | (have hlong : b / 2 ≤ ‖point u - point v‖ := by
          rcases hgap v, hgap u with ⟨hv' | hv', hu' | hu'⟩ <;>
          · have h3 := norm_sub_le_norm_sub_add_norm_sub (point u) (point v) p
            have h4 := norm_sub_le_norm_sub_add_norm_sub (point v) (point u) p
            rw [norm_sub_rev (point v) (point u)] at h4
            linarith
         have hnorm : ‖q x u - q x v‖ ≤ C' * K * a := by
          first
            | (rw [hzero u hu, zero_sub, norm_neg]; exact (hqn x v).trans hwx)
            | (rw [hzero v hv, sub_zero]; exact (hqn x u).trans hwx)
         refine hnorm.trans (le_trans (le_of_eq ?_)
           (mul_le_mul_of_nonneg_left hlong (by positivity)))
         field_simp)

/-- The weights in a ball with an empty annulus that contains a leg. -/
theorem weight_le_of_ball (hS : S.Valid) (hc : S.IsClosest γ c)
    (hab : 3 * a < b) (hgap : ∀ v, ‖knotPosition γ c v - p‖ ≤ a ∨ b ≤ ‖knotPosition γ c v - p‖)
    {l : Fin s} (hl : ‖γ (c.1 l) - p‖ ≤ a) (hK : 2 ≤ K)
    (hscale : ∀ m : Fin s, ‖γ (c.1 m) - p‖ ≤ a → scaleAt P r (c.1 m) ≤ K * a)
    (v : Fin t ⊕ Fin s) (hv : ‖knotPosition γ c v - p‖ ≤ a) :
    S.weight γ P r c v ≤ K * a := by
  classical
  have ha : 0 ≤ a := (norm_nonneg _).trans hl
  rcases v with w | m
  swap
  · have hs := hscale m hv
    simp only [Tree.weight]
    split
    · exact hs
    · exact (min_le_right _ _).trans hs
  obtain ⟨l₀, hl₀, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun m : Fin s => ‖γ (c.1 m) - p‖ ≤ a) (fun m => S.index (Sum.inr m))
    ⟨l, by simpa using hl⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl₀ hmin
  have h0 : S.index (Sum.inl w : Fin t ⊕ Fin s) ≠ 0 := fun e => by
    simpa using hS.root_leg _ e
  have hne : S.index (Sum.inl w : Fin t ⊕ Fin s) ≠ S.index (Sum.inr l₀) := fun e => by
    simpa using S.order.symm.injective (Fin.ext e)
  have hdist : ‖knotPosition γ c (Sum.inr l₀) - knotPosition γ c (Sum.inl w)‖ ≤ 2 * a := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ p _).trans ?_
    rw [norm_sub_rev p]
    exact (add_le_add hl₀ hv).trans_eq (by ring)
  by_cases hlt : S.index (Sum.inr l₀ : Fin t ⊕ Fin s) < S.index (Sum.inl w)
  · exact ((hc (Sum.inl w) h0 _ _ hlt le_rfl).trans hdist).trans
      (mul_le_mul_of_nonneg_right hK ha)
  have hlt' : S.index (Sum.inl w : Fin t ⊕ Fin s) < S.index (Sum.inr l₀) := by omega
  have h0' : S.index (Sum.inr l₀ : Fin t ⊕ Fin s) ≠ 0 := by omega
  have hstep := hc (Sum.inr l₀) h0' _ _ hlt' le_rfl
  rw [norm_sub_rev (knotPosition γ c (Sum.inl w))] at hstep
  have hpar := hS.parent_leg _ h0' rfl
  have hplt := hS.parent_lt _ h0'
  obtain ⟨m, hm⟩ : ∃ m, S.parent (Sum.inr l₀) = Sum.inr m := by
    rcases hu : S.parent (Sum.inr l₀) with u | m
    · rw [hu] at hpar; simp at hpar
    · exact ⟨m, rfl⟩
  rw [hm] at hstep hplt
  have hma : ‖γ (c.1 m) - p‖ ≤ a := by
    refine (hgap (Sum.inr m)).resolve_right fun hbad => ?_
    have h3 := norm_sub_le_norm_sub_add_norm_sub (knotPosition γ c (Sum.inr m))
      (knotPosition γ c (Sum.inr l₀)) p
    rw [norm_sub_rev (knotPosition γ c (Sum.inr m)) (knotPosition γ c (Sum.inr l₀))] at h3
    have h4 : ‖knotPosition γ c (Sum.inr l₀) - p‖ ≤ a := hl₀
    linarith [hstep.trans hdist]
  exact absurd (hmin m hma) (by omega)

/-- **The annulus around a double point.**  Unless the legs at the double points are confined,
there are vectors outnumbering the half-edges of some edges and small, by a power of `r`, on all
the other edges. -/
theorem exists_columns_centres {k : ℕ} {pts : Fin k → Space} {η C : ℝ} {ℓ : Fin k → Fin s}
    (hS : S.Valid) (hc : S.IsClosest γ c) (hr : 0 < r) (hη : 0 < η) (hC : 1 ≤ C) (hC' : 0 ≤ C')
    (hP : CentreBounds γ P pts r η C) (hℓ : ∀ j, ‖γ (c.1 (ℓ j)) - pts j‖ ≤ C * r)
    (hconf : ¬IsConfined D ℓ)
    (hqv : ∀ h v, q h v ≠ 0 →
      ‖knotPosition γ c v - knotPosition γ c (vertexOf h)‖ ≤ C' * S.weight γ P r c (vertexOf h))
    (hqn : ∀ h v, ‖q h v‖ ≤ C' * S.weight γ P r c (vertexOf h)) :
    let N : ℕ := (t + s) * k + 1
    let G := 4 * (1 + C * C') * (3 * C / η) ^ (N : ℝ)⁻¹ * r ^ (N : ℝ)⁻¹
    1 ≤ G ∨ ∃ cols inner : Finset (HalfEdge (Fin t) (Fin s)), inner ⊆ cols ∧
      (∀ h ∈ inner, D.pair h ∈ inner) ∧ inner.card < cols.card ∧
      ∀ h ∉ inner, ∀ x ∈ cols, ‖Convergence.edgeVelocity D h (q x)‖ ≤
        G * ‖knotPosition γ c (vertexOf (D.pair h)) - knotPosition γ c (vertexOf h)‖ := by
  intro N G
  classical
  refine (le_or_gt 1 G).imp id fun hG => ?_
  set β := (N : ℝ)⁻¹
  have hβ : 0 < β := by positivity
  have hA : 0 < C * r := by positivity
  have hB : 0 < η / 3 := by positivity
  have hGe : G = 4 * (1 + C * C') * (C * r / (η / 3)) ^ β := by
    rw [show C * r / (η / 3) = 3 * C / η * r by field_simp, Real.mul_rpow (by positivity) hr.le]
    exact mul_assoc _ _ _
  have hC4 : 1 ≤ 1 + C * C' := le_add_of_nonneg_right (by positivity)
  have hAB : C * r ≤ η / 3 := by
    by_contra! hlt
    have := Real.one_le_rpow ((one_le_div hB).2 hlt.le) hβ.le
    nlinarith
  have hinv := div_rpow_self hA hB β
  set ρ := (η / 3 / (C * r)) ^ β
  set u := (C * r / (η / 3)) ^ β
  have hρ : 0 < ρ := by positivity
  have hρbig : 4 * (1 + C * C') < ρ := by nlinarith
  have hinv' : ρ⁻¹ ≤ u := (inv_le_iff_one_le_mul₀ hρ).2 hinv
  obtain ⟨a, haA, haB, hgap⟩ := exists_gap
    (fun z : (Fin t ⊕ Fin s) × Fin k => ‖knotPosition γ c z.1 - pts z.2‖) hA hAB
    (N := N) (by simp [N])
  have ha : 0 < a := hA.trans_le haA
  have h4 : 4 * (1 + C * C') * a < a * ρ := by
    rw [mul_comm]
    exact mul_lt_mul_of_pos_left hρbig ha
  have hca : 0 ≤ C * C' * a := by positivity
  have h2a : 2 * a < η := by
    have : a * ρ ≤ η / 3 := haB
    linarith
  have hra : r ≤ a := (le_mul_of_one_le_left hr.le hC).trans haA
  have huniq : ∀ v i j, ‖knotPosition γ c v - pts i‖ ≤ a → ‖knotPosition γ c v - pts j‖ ≤ a →
      i = j := fun v i j hi hj => by
    by_contra hne
    have h1 := norm_sub_le_norm_sub_add_norm_sub (pts i) (knotPosition γ c v) (pts j)
    rw [norm_sub_rev (pts i) (knotPosition γ c v)] at h1
    linarith [hP.apart i j hne]
  obtain ⟨j, h, hh, hh'⟩ : ∃ j h, ‖knotPosition γ c (vertexOf h) - pts j‖ ≤ a ∧
      a < ‖knotPosition γ c (vertexOf (D.pair h)) - pts j‖ := by
    by_contra! hno
    refine hconf ⟨fun v => if hv : ∃ j, ‖knotPosition γ c v - pts j‖ ≤ a then some hv.choose
      else none, fun h => ?_, fun j => ?_⟩
    · by_cases hv : ∃ j, ‖knotPosition γ c (vertexOf h) - pts j‖ ≤ a
      · have hp : ∃ j, ‖knotPosition γ c (vertexOf (D.pair h)) - pts j‖ ≤ a :=
          ⟨_, hno _ _ hv.choose_spec⟩
        simp only [dif_pos hv, dif_pos hp, Option.some.injEq]
        exact huniq _ _ _ hp.choose_spec (hno _ _ hv.choose_spec)
      · have hp : ¬∃ j, ‖knotPosition γ c (vertexOf (D.pair h)) - pts j‖ ≤ a := fun ⟨j, hj⟩ =>
          hv ⟨j, by simpa [D.pair_pair] using hno j _ hj⟩
        simp only [dif_neg hv, dif_neg hp]
    · have hv : ∃ i, ‖knotPosition γ c (Sum.inr (ℓ j)) - pts i‖ ≤ a :=
        ⟨j, (hℓ j).trans haA⟩
      simp only [dif_pos hv, Option.some.injEq]
      exact huniq _ _ _ hv.choose_spec ((hℓ j).trans haA)
  have hw := weight_le_of_ball hS hc (P := P) (r := r) (K := 2 * C) (p := pts j) (a := a)
    (b := a * ρ) (by linarith) (fun v => hgap (v, j)) ((hℓ j).trans haA) (by linarith)
    fun m hm => (hP.scale_le j (c.1 m)).trans
      ((mul_le_mul_of_nonneg_left (add_le_add hm hra) (by linarith)).trans_eq (by ring))
  obtain ⟨cols, inner, h1, h2, h3, h5⟩ := exists_crossing_columns (D := D) (q := q)
    (point := knotPosition γ c) (p := pts j) (w := S.weight γ P r c) (K := 2 * C) (b := a * ρ)
    hC' (by linarith) ha (fun v => hgap (v, j)) (by linarith) (by linarith) hw hqv hqn ⟨h, hh, hh'⟩
  refine ⟨cols, inner, h1, h2, h3, fun e he x hx => (h5 e he x hx).trans ?_⟩
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [hGe, show a / (a * ρ) = ρ⁻¹ by field_simp]
  refine mul_le_mul (by linarith) hinv' (by positivity) (by positivity)

/-- **The annulus at infinity.**  When a trivalent vertex is far away there are vectors
outnumbering the half-edges of some edges and small, by a negative power of its distance, on all
the other edges. -/
theorem exists_columns_infinity {η C R : ℝ} {v₀ : Fin t} (hS : S.Valid) (hc : S.IsClosest γ c)
    (hγ : CurveBounds γ P r η C) (hC' : 0 ≤ C') (hD : D.IsLegLinked)
    (hR : R ≤ ‖c.2 v₀‖) (hR0 : 0 < R)
    (hqv : ∀ h v, q h v ≠ 0 →
      ‖knotPosition γ c v - knotPosition γ c (vertexOf h)‖ ≤ C' * S.weight γ P r c (vertexOf h))
    (hqn : ∀ h v, ‖q h v‖ ≤ C' * S.weight γ P r c (vertexOf h)) :
    let N : ℕ := t + s + 1
    let G := 10 * (1 + C') * C ^ (N : ℝ)⁻¹ * (R⁻¹) ^ (N : ℝ)⁻¹
    1 ≤ G ∨ ∃ cols inner : Finset (HalfEdge (Fin t) (Fin s)), inner ⊆ cols ∧
      (∀ h ∈ inner, D.pair h ∈ inner) ∧ inner.card < cols.card ∧
      ∀ h ∉ inner, ∀ x ∈ cols, ‖Convergence.edgeVelocity D h (q x)‖ ≤
        G * ‖knotPosition γ c (vertexOf (D.pair h)) - knotPosition γ c (vertexOf h)‖ := by
  intro N G
  classical
  refine (le_or_gt 1 G).imp id fun hG => ?_
  set β := (N : ℝ)⁻¹
  have hβ : 0 < β := by positivity
  have hA : 0 < C := zero_lt_one.trans_le hγ.one_le
  have hGe : G = 10 * (1 + C') * (C / R) ^ β := by
    rw [div_eq_mul_inv, Real.mul_rpow hA.le (by positivity)]
    exact mul_assoc _ _ _
  have hAB : C ≤ R := by
    by_contra! hlt
    have := Real.one_le_rpow ((one_le_div hR0).2 hlt.le) hβ.le
    nlinarith
  have hinv := div_rpow_self hA hR0 β
  set ρ := (R / C) ^ β
  set u := (C / R) ^ β
  have hρ : 0 < ρ := by positivity
  have hρbig : 10 * (1 + C') < ρ := by nlinarith
  have hinv' : ρ⁻¹ ≤ u := (inv_le_iff_one_le_mul₀ hρ).2 hinv
  obtain ⟨a, haA, haB, hgap⟩ := exists_gap
    (fun v : Fin t ⊕ Fin s => ‖knotPosition γ c v - 0‖) hA hAB (N := N) (by simp [N])
  have ha : 0 < a := hA.trans_le haA
  have h10 : 10 * (1 + C') * a < a * ρ := by
    rw [mul_comm]
    exact mul_lt_mul_of_pos_left hρbig ha
  have hleg : ∀ m : Fin s, ‖γ (c.1 m) - 0‖ ≤ a := fun m => by
    rw [sub_zero]
    exact (hγ.bounded _).trans haA
  obtain ⟨h, hh, hh'⟩ : ∃ h, ‖knotPosition γ c (vertexOf h) - 0‖ ≤ a ∧
      a < ‖knotPosition γ c (vertexOf (D.pair h)) - 0‖ := by
    by_contra! hno
    obtain ⟨l, hl⟩ := hD v₀
    have hall : ∀ v w, D.Linked v w → ‖knotPosition γ c w - 0‖ ≤ a →
        ‖knotPosition γ c v - 0‖ ≤ a := by
      intro v w hvw
      induction hvw using Relation.ReflTransGen.head_induction_on with
      | refl => exact id
      | head hadj _ ih =>
        intro hw
        obtain ⟨x, rfl, hx⟩ := hadj
        have := hno (D.pair x) (hx ▸ ih hw)
        rwa [D.pair_pair] at this
    have := hall _ _ hl (hleg l)
    rw [sub_zero] at this
    have h3 : a * ρ ≤ R := haB
    nlinarith [show ‖c.2 v₀‖ ≤ a from this]
  obtain ⟨l, -⟩ := hD v₀
  have hw := weight_le_of_ball hS hc (P := P) (r := r) (K := 5) (p := 0) (a := a) (b := a * ρ)
    (by nlinarith) hgap (hleg l) (by norm_num) fun m _ => (scaleAt_le P r _).trans (by
      nlinarith [Real.pi_le_four, hγ.r_le, hγ.one_le])
  obtain ⟨cols, inner, h1, h2, h3, h5⟩ := exists_crossing_columns (D := D) (q := q)
    (point := knotPosition γ c) (p := 0) (w := S.weight γ P r c) (K := 5) (b := a * ρ)
    hC' (by norm_num) ha hgap (by nlinarith) (by nlinarith) hw hqv hqn ⟨h, hh, hh'⟩
  refine ⟨cols, inner, h1, h2, h3, fun e he x hx => (h5 e he x hx).trans ?_⟩
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [hGe, show a / (a * ρ) = ρ⁻¹ by field_simp]
  refine mul_le_mul (by linarith) hinv' (by positivity) (by positivity)

variable (t s) in
/-- The bound without gain on the density times the volume. -/
private def baseConst (η C : ℝ) : ℝ :=
  (Fintype.card (HalfEdge (Fin t) (Fin s))).factorial *
    max 1 (Tree.frameConst t s η C) ^ (2 * Fintype.card (HalfEdge (Fin t) (Fin s)))

private theorem one_le_baseConst (η C : ℝ) : 1 ≤ baseConst t s η C :=
  one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos _)
    (one_le_pow₀ (le_max_left _ _))

/-- More vectors of the frame than rows with a bound give a gain. -/
private theorem abs_density_mul_volume_le_of_columns {η C G : ℝ} (hb : CurveBounds γ P r η C)
    {T : Finset (HalfEdge (Fin t) (Fin s))} (hT : D.IsEdgeDirection T) (hS : S.Valid)
    (hinj : Function.Injective (knotPosition γ c)) (hc : S.IsClosest γ c) (hG0 : 0 ≤ G)
    (hcols : 1 ≤ G ∨ ∃ cols inner : Finset (HalfEdge (Fin t) (Fin s)), inner ⊆ cols ∧
      (∀ h ∈ inner, D.pair h ∈ inner) ∧ inner.card < cols.card ∧
      ∀ h ∉ inner, ∀ x ∈ cols,
        ‖Convergence.edgeVelocity D h (S.frameVel hS γ P r η c x)‖ ≤
          G * ‖knotPosition γ c (vertexOf (D.pair h)) - knotPosition γ c (vertexOf h)‖) :
    |D.knotConfigurationDensity T γ c| * S.volume γ P r c ≤ baseConst t s η C * G := by
  rcases hcols with hG | ⟨cols, inner, -, -, hcard, hcol⟩
  · exact (Tree.abs_density_mul_volume_le S hb D hT hS hinj hc).trans
      (le_mul_of_one_le_right (zero_le_one.trans (one_le_baseConst η C)) hG)
  rw [S.abs_density_mul_volume hb D hT hS hinj]
  refine (mul_le_of_le_one_left (abs_nonneg _)
    (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two))).trans
    (abs_pairForm_le_of_card _ _ (fun h => ?_) (fun h => ?_)
      (S.exists_norm_frame_le hb D hS hinj hc) hG0 inner cols hcard fun h hh x hx => ⟨0, ?_⟩)
  · simp [D.pair_pair]
  · refine LinearMap.ext fun q => ?_
    simp [D.pair_pair]
  · simpa [Tree.velocity_frame, Convergence.edgeVelocity] using hcol h hh x hx

private theorem frameVel_bounds {η C : ℝ} (hb : CurveBounds γ P r η C) (hS : S.Valid)
    (hinj : Function.Injective (knotPosition γ c)) (hc : S.IsClosest γ c)
    (h : HalfEdge (Fin t) (Fin s)) (v : Fin t ⊕ Fin s) :
    (S.frameVel hS γ P r η c h v ≠ 0 → ‖knotPosition γ c v - knotPosition γ c (vertexOf h)‖ ≤
        ((t + s : ℕ) + C) * S.weight γ P r c (vertexOf h)) ∧
      ‖S.frameVel hS γ P r η c h v‖ ≤ ((t + s : ℕ) + C) * S.weight γ P r c (vertexOf h) := by
  refine ⟨fun hne => Tree.norm_position_sub_le_of_isMoved hS hb hinj hc ?_,
    (Tree.norm_frameVel_le hS hb hinj h v).trans ?_⟩
  · by_contra hm
    exact hne (by simp [Tree.frameVel, hm])
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Nat.cast_nonneg _))
      (Tree.weight_pos hS hb hinj _).le

/-- **The gain at the double points.**  If legs are within `C r` of the double points and are not
confined, the density times the volume is bounded by a power of the radius. -/
theorem Tree.exists_gain_centres (t s k : ℕ) (η C : ℝ) : ∃ C' β : ℝ, 0 < β ∧
    ∀ (γ : ℝ → Space) (P : Finset ℝ) (r : ℝ) (pts : Fin k → Space)
      (D : Diagram (Fin t) (Fin s)) (T : Finset (HalfEdge (Fin t) (Fin s)))
      (S : Tree t s) (c : (Fin s → ℝ) × (Fin t → Space)) (ℓ : Fin k → Fin s),
      CurveBounds γ P r η C → CentreBounds γ P pts r η C → D.IsEdgeDirection T → S.Valid →
      Function.Injective (knotPosition γ c) → S.IsClosest γ c →
      (∀ j, ‖γ (c.1 (ℓ j)) - pts j‖ ≤ C * r) → ¬IsConfined D ℓ →
      |D.knotConfigurationDensity T γ c| * S.volume γ P r c ≤ C' * r ^ β := by
  set β : ℝ := (((t + s) * k + 1 : ℕ) : ℝ)⁻¹
  refine ⟨baseConst t s η C * (4 * (1 + C * ((t + s : ℕ) + C)) * (3 * C / η) ^ β), β,
    by positivity, fun γ P r pts D T S c ℓ hb hP hT hS hinj hc hℓ hconf => ?_⟩
  have hC := hb.nonneg
  have hr := hb.r_pos
  have hη := hb.eta_pos
  rw [mul_assoc]
  exact abs_density_mul_volume_le_of_columns hb hT hS hinj hc (by positivity)
    (exists_columns_centres hS hc hr hη hb.one_le (by positivity) hP hℓ hconf
      (fun h v => (frameVel_bounds hb hS hinj hc h v).1)
      fun h v => (frameVel_bounds hb hS hinj hc h v).2)

/-- **The gain at infinity.**  In a leg-linked graph the density times the volume is bounded by a
negative power of every weight above one. -/
theorem Tree.exists_gain_infinity (t s : ℕ) (η C : ℝ) : ∃ C' β : ℝ, 0 < β ∧
    ∀ (γ : ℝ → Space) (P : Finset ℝ) (r : ℝ) (D : Diagram (Fin t) (Fin s))
      (T : Finset (HalfEdge (Fin t) (Fin s))) (S : Tree t s)
      (c : (Fin s → ℝ) × (Fin t → Space)),
      CurveBounds γ P r η C → D.IsLegLinked → D.IsEdgeDirection T → S.Valid →
      Function.Injective (knotPosition γ c) → S.IsClosest γ c →
      ∀ v, |D.knotConfigurationDensity T γ c| * S.volume γ P r c ≤
        C' * min 1 (S.weight γ P r c v)⁻¹ ^ β := by
  set β : ℝ := ((t + s + 1 : ℕ) : ℝ)⁻¹
  set M : ℝ := 2 * max C (1 + Real.pi)
  refine ⟨baseConst t s η C * (M ^ β + 10 * (1 + ((t + s : ℕ) + C)) * C ^ β * 2 ^ β), β,
    by positivity, fun γ P r D T S c hb hD hT hS hinj hc v => ?_⟩
  have hC := hb.nonneg
  have hA : 0 ≤ baseConst t s η C := zero_le_one.trans (one_le_baseConst η C)
  have hM : 1 ≤ M := by linarith [le_max_left C (1 + Real.pi), hb.one_le]
  set W := S.weight γ P r c v
  have hW : 0 < W := Tree.weight_pos hS hb hinj v
  have hm : 0 ≤ min 1 W⁻¹ := le_min zero_le_one (inv_nonneg.2 hW.le)
  rcases le_or_gt W M with hWM | hWM
  · refine (Tree.abs_density_mul_volume_le S hb D hT hS hinj hc).trans ?_
    rw [mul_assoc]
    refine le_mul_of_one_le_right hA (le_trans ?_ (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (Real.rpow_nonneg hm β)))
    rw [← Real.mul_rpow (by linarith) hm]
    refine Real.one_le_rpow ?_ (by positivity)
    rw [mul_min_of_nonneg _ _ (zero_le_one.trans hM), mul_one, ← div_eq_mul_inv]
    exact le_min hM ((one_le_div hW).2 hWM)
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : Fin t, W / 2 ≤ ‖c.2 v₀‖ := by
    rcases v with w | l
    swap
    · linarith [Tree.weight_leg_le (S := S) (c := c) hb l, le_max_right C (1 + Real.pi),
        Real.pi_pos]
    have h1 : W ≤ ‖c.2 w‖ + ‖knotPosition γ c (S.parent (Sum.inl w))‖ := norm_sub_le _ _
    rcases le_or_gt (W / 2) ‖c.2 w‖ with hw | hw
    · exact ⟨w, hw⟩
    rcases hu : S.parent (Sum.inl w) with u | l
    · refine ⟨u, ?_⟩
      rw [hu] at h1
      change W ≤ ‖c.2 w‖ + ‖c.2 u‖ at h1
      linarith
    · rw [hu] at h1
      change W ≤ ‖c.2 w‖ + ‖γ (c.1 l)‖ at h1
      linarith [hb.bounded (c.1 l), le_max_left C (1 + Real.pi)]
  rw [min_eq_right (inv_le_one_of_one_le₀ (hM.trans hWM.le)), mul_assoc]
  refine le_trans (abs_density_mul_volume_le_of_columns hb hT hS hinj hc ?_
    (exists_columns_infinity hS hc hb (by positivity) hD hv₀ (by positivity)
      (fun h v => (frameVel_bounds hb hS hinj hc h v).1)
      fun h v => (frameVel_bounds hb hS hinj hc h v).2)) (mul_le_mul_of_nonneg_left ?_ hA)
  · positivity
  rw [show (W / 2)⁻¹ = 2 * W⁻¹ by field_simp, Real.mul_rpow zero_le_two (inv_nonneg.2 hW.le),
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)

end Jacobi.Universality
