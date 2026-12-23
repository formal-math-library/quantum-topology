/-
The displacement that lifts the corners of a polygon step.
-/
import Canon.Lemmas.FloerLinks.FlatMap.ProductPiece
import Canon.Lemmas.FloerLinks.FlatMap.Shear
import Canon.Lemmas.LinkPoly.FoamEvaluation.PolygonStepIndex

/-!
# Lifting the corners of a polygon step

A polygon step between two product foams has its membrane at height `5 / 8`.  Moving the corners
there by given amounts extends to a displacement along the verticals that is affine on every
triangle, so that the moved foam has as levels sections of a piecewise linear height over the
polygon.

* `FloerLinks.threeStorey`: the foam.
* `FloerLinks.exists_kneeShift`: the displacement.
-/

namespace FloerLinks

open GlFoam GlFoam.Triangulation FoamCat Set

variable {n : ℕ} [NeZero n] {Γ Γ' : PlaneWeb} {P : Fin n → ℝ × ℝ} {C : ℝ × ℝ} {m : ℕ}
  {M : FoamBetween Γ Γ'} {U : Set (ℝ × ℝ)}

/-- A foam between two product foams. -/
noncomputable def threeStorey (M : FoamBetween Γ Γ') : FoamBetween Γ Γ' :=
  (productFoam Γ).stack (M.stack (productFoam Γ'))

/-- The triangles of the three storeys. -/
theorem threeStorey_cases (M : FoamBetween Γ Γ') (t : Fin (threeStorey M).numTriangles) :
    (∀ k, ((threeStorey M).vertex t k).2 ∈ Icc (0 : ℝ) (1 / 2)) ∨
      (∀ k, ((threeStorey M).vertex t k).2 ∈ Icc (3 / 4 : ℝ) 1) ∨
      ∃ u, (threeStorey M).vertex t = fun k => ((M.vertex u k).1, 1 / 2 + (M.vertex u k).2 / 4) := by
  change Fin ((productFoam Γ).numTriangles +
    (M.numTriangles + (productFoam Γ').numTriangles)) at t
  induction t using Fin.addCases with
  | left u =>
    refine Or.inl fun k => ?_
    show ((productFoam Γ).stackVertex _ _ k).2 ∈ _
    erw [FoamBetween.stackVertex_castAdd]
    have h := (productFoam Γ).height_mem u k
    exact ⟨show 0 ≤ _ / 2 by linarith [h.1], show _ / 2 ≤ (1 / 2 : ℝ) by linarith [h.2]⟩
  | right t =>
    have hv : (threeStorey M).vertex (Fin.natAdd _ t) =
        fun k => upperHalf ((M.stack (productFoam Γ')).vertex t k) :=
      (productFoam Γ).stackVertex_natAdd (M.stack (productFoam Γ')) t
    induction t using Fin.addCases with
    | left u =>
      refine Or.inr (Or.inr ⟨u, hv.trans (funext fun k => ?_)⟩)
      show upperHalf (M.stackVertex _ _ k) = _
      erw [FoamBetween.stackVertex_castAdd]
      exact Prod.ext rfl (show (_ / 2 + 1) / 2 = _ by ring)
    | right u =>
      refine Or.inr (Or.inl fun k => ?_)
      erw [hv]
      show (upperHalf (M.stackVertex _ _ k)).2 ∈ _
      erw [FoamBetween.stackVertex_natAdd]
      have h := (productFoam Γ').height_mem u k
      exact ⟨show (3 / 4 : ℝ) ≤ ((_ + 1) / 2 + 1) / 2 by linarith [h.1],
        show ((_ + 1) / 2 + 1) / 2 ≤ (1 : ℝ) by linarith [h.2]⟩

theorem threeStorey_low (M : FoamBetween Γ Γ') (t : Fin (threeStorey M).numTriangles) (k : Fin 3)
    (hk : ((threeStorey M).vertex t k).2 = 0) (l : Fin 3) :
    ((threeStorey M).vertex t l).2 ≤ 1 / 2 := by
  rcases threeStorey_cases M t with h | h | ⟨u, hu⟩
  · exact (h l).2
  · linarith [(h k).1]
  · rw [hu] at hk
    simp only at hk
    linarith [(M.height_mem u k).1]

theorem threeStorey_high (M : FoamBetween Γ Γ') (t : Fin (threeStorey M).numTriangles) (k : Fin 3)
    (hk : ((threeStorey M).vertex t k).2 = 1) (l : Fin 3) :
    3 / 4 ≤ ((threeStorey M).vertex t l).2 := by
  rcases threeStorey_cases M t with h | h | ⟨u, hu⟩
  · linarith [(h k).2]
  · exact (h l).1
  · rw [hu] at hk
    simp only at hk
    linarith [(M.height_mem u k).2]

/-- The height of the tent over the band at `5 / 8`. -/
noncomputable def tent (z : ℝ) : ℝ := max 0 (1 - 8 * |z - 5 / 8|)

theorem tent_nonneg (z : ℝ) : 0 ≤ tent z := le_max_left _ _

theorem tent_of_notMem {z : ℝ} (hz : z ∉ Ioo (1 / 2 : ℝ) (3 / 4)) : tent z = 0 := by
  refine max_eq_left ?_
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at hz
  rcases hz with h | h
  · linarith [neg_le_abs (z - 5 / 8)]
  · linarith [le_abs_self (z - 5 / 8)]

theorem tent_knee : tent (5 / 8) = 1 := by simp [tent]

theorem tent_sum_low {w x : Fin 3 → ℝ} (hw : ∀ k, 0 ≤ w k) (hw₁ : ∑ k, w k = 1)
    (hx : (∀ k, x k ∈ Icc (1 / 2 : ℝ) (5 / 8)) ∨ ∀ k, x k ∈ Icc (5 / 8 : ℝ) (3 / 4)) :
    tent (∑ k, w k * x k) = ∑ k, w k * tent (x k) := by
  rcases hx with h | h
  · have e : ∀ y ∈ Icc (1 / 2 : ℝ) (5 / 8), tent y = 8 * y - 4 := fun y hy => by
      rw [tent, abs_of_nonpos (by linarith [hy.2]), max_eq_right (by linarith [hy.1])]
      ring
    have hm := (convex_Icc _ _).sum_mem (t := Finset.univ) (fun k _ => hw k) hw₁ fun k _ => h k
    simp only [smul_eq_mul] at hm
    rw [e _ hm]
    simp only [e _ (h _), mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_mul, hw₁]
    simp [mul_left_comm]
  · have e : ∀ y ∈ Icc (5 / 8 : ℝ) (3 / 4), tent y = 6 - 8 * y := fun y hy => by
      rw [tent, abs_of_nonneg (by linarith [hy.1]), max_eq_right (by linarith [hy.2])]
      ring
    have hm := (convex_Icc _ _).sum_mem (t := Finset.univ) (fun k _ => hw k) hw₁ fun k _ => h k
    simp only [smul_eq_mul] at hm
    rw [e _ hm]
    simp only [e _ (h _), mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_mul, hw₁]
    simp [mul_left_comm]

/-- How far a point is moved: a corner by its amount. -/
noncomputable def cornerShift (P : Fin n → ℝ × ℝ) (a : Fin n → ℝ) (q : ℝ × ℝ) : ℝ :=
  open Classical in ∑ j, if q = P j then a j else 0

omit [NeZero n] in
theorem cornerShift_corner (hP : Function.Injective P) (a : Fin n → ℝ) (j : Fin n) :
    cornerShift P a (P j) = a j := by
  simp [cornerShift, hP.eq_iff]

/-- How far a vertex is moved: a corner in the middle plane of the band by its amount. -/
noncomputable def vertexShift (P : Fin n → ℝ × ℝ) (a : Fin n → ℝ) (v : Space) : ℝ :=
  open Classical in if v.2 = 5 / 8 then cornerShift P a v.1 else 0

/-- The positive part of a hat plus the tent, less one, is affine on a wall triangle. -/
theorem hat_affine_wall {A B : ℝ × ℝ} {α β c : ℝ}
    (hαβ : (α = 0 ∧ β = 0) ∨ (α = 1 ∧ β = 0) ∨ (α = 0 ∧ β = 1)) (hc : c = 1 / 2 ∨ c = 3 / 4)
    {H : ℝ × ℝ → ℝ}
    (hH : ∀ u ∈ Icc (0 : ℝ) 1, H (AffineMap.lineMap A B u) = (1 - u) * α + u * β)
    (j : Fin 4) :
    (∀ w : Fin 3 → ℝ, (∀ k, 0 ≤ w k) → ∑ k, w k = 1 →
      max 0 (H (∑ k, w k • collarFan A B c (5 / 8) j k).1 +
          tent (∑ k, w k • collarFan A B c (5 / 8) j k).2 - 1) =
        ∑ k, w k * max 0 (H (collarFan A B c (5 / 8) j k).1 +
          tent (collarFan A B c (5 / 8) j k).2 - 1)) ∧
    ∀ k, max 0 (H (collarFan A B c (5 / 8) j k).1 + tent (collarFan A B c (5 / 8) j k).2 - 1) =
      if (collarFan A B c (5 / 8) j k).2 = 5 / 8 then H (collarFan A B c (5 / 8) j k).1 else 0 := by
  let τ : Fin 4 → Fin 3 → ℝ :=
    ![![0, 1, 1 / 2], ![1, 1, 1 / 2], ![1, 0, 1 / 2], ![0, 0, 1 / 2]]
  let ρ : Fin 4 → Fin 3 → ℝ :=
    ![![0, 0, 1 / 2], ![0, 1, 1 / 2], ![1, 1, 1 / 2], ![1, 0, 1 / 2]]
  have hq : ∀ k, (collarFan A B c (5 / 8) j k).1 = AffineMap.lineMap A B (τ j k) := fun k => by
    fin_cases j <;> fin_cases k <;>
      simp [collarFan, τ, AffineMap.lineMap_apply_module, smul_add] <;> norm_num
  have hz : ∀ k, tent (collarFan A B c (5 / 8) j k).2 = ρ j k ∧
      (collarFan A B c (5 / 8) j k).2 ∈ (if c = 1 / 2 then Icc (1 / 2 : ℝ) (5 / 8)
        else Icc (5 / 8 : ℝ) (3 / 4)) := fun k => by
    rcases hc with rfl | rfl <;> fin_cases j <;> fin_cases k <;>
      norm_num [collarFan, ρ, tent, abs_of_neg, abs_of_pos]
  have hτ : ∀ k, τ j k ∈ Icc (0 : ℝ) 1 := fun k => by
    fin_cases j <;> fin_cases k <;> norm_num [τ]
  have hval : ∀ k, H (collarFan A B c (5 / 8) j k).1 +
      tent (collarFan A B c (5 / 8) j k).2 - 1 =
        (1 - τ j k) * α + τ j k * β + ρ j k - 1 := fun k => by
    rw [hq, hH _ (hτ k), (hz k).1]
  refine ⟨fun w hw hw₁ => ?_, fun k => ?_⟩
  · have h₁ : H (∑ k, w k • collarFan A B c (5 / 8) j k).1 =
        ∑ k, w k * H (collarFan A B c (5 / 8) j k).1 := by
      have e : (∑ k, w k • collarFan A B c (5 / 8) j k).1 =
          AffineMap.lineMap A B (∑ k, w k * τ j k) := by
        simp only [Prod.fst_sum, Prod.smul_fst, hq, AffineMap.lineMap_apply_module, smul_add,
          smul_smul, Finset.sum_add_distrib, ← Finset.sum_smul, mul_sub, mul_one,
          Finset.sum_sub_distrib, hw₁]
      have hm := (convex_Icc _ _).sum_mem (t := Finset.univ) (fun k _ => hw k) hw₁ fun k _ => hτ k
      simp only [smul_eq_mul] at hm
      rw [e, hH _ hm]
      simp only [hq, hH _ (hτ _), mul_add, sub_mul, one_mul, mul_sub, ← mul_assoc,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hw₁]
    have h₂ : tent (∑ k, w k • collarFan A B c (5 / 8) j k).2 =
        ∑ k, w k * tent (collarFan A B c (5 / 8) j k).2 := by
      simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul]
      refine tent_sum_low hw hw₁ ?_
      rcases hc with rfl | rfl
      · exact Or.inl fun k => by simpa using (hz k).2
      · exact Or.inr fun k => by
          have h := (hz k).2
          rwa [if_neg (by norm_num)] at h
    rw [h₁, h₂, show ∀ x y : ℝ, x + y - 1 = x + y - (∑ k, w k) from fun x y => by rw [hw₁],
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    rw [← sum_weight_max_zero hw (ℓ := fun k => H (collarFan A B c (5 / 8) j k).1 +
      tent (collarFan A B c (5 / 8) j k).2 - 1)]
    · exact congrArg (max 0) (Finset.sum_congr rfl fun k _ => by ring)
    simp only [hval]
    rcases hαβ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases j <;>
      solve
      | left; intro k; fin_cases k <;> norm_num [τ, ρ]
      | right; intro k; fin_cases k <;> norm_num [τ, ρ]
  · rw [hval, hq, hH _ (hτ k)]
    rcases hc with rfl | rfl <;> rcases hαβ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      fin_cases j <;> fin_cases k <;> norm_num [τ, ρ, collarFan]

open Classical in
/-- **The displacement.** -/
theorem exists_kneeShift (hM : IsPolygonShaped M P C m) (hP : Function.Injective P)
    (hC : ∀ j, C ≠ P j) (hU : Convex ℝ U) (hΓ : IsClearOutside U Γ)
    (hPU : ∀ j, P j ∈ interior U) (a : Fin n → ℝ) :
    ∃ Δ : Space → ℝ, IsBandShift Δ (8 * ∑ j, |a j|) ∧ IsAffineOn Δ (threeStorey M) ∧
      (∀ t k, Δ ((threeStorey M).vertex t k) = vertexShift P a ((threeStorey M).vertex t k)) ∧
      (∀ x : Space, x.1 ∈ webSupport Γ \ interior U → Δ x = 0) ∧
      (∀ x, (∃ e, x = (Γ.tail e, Γ.head e)) ∨ (∃ e, x = (Γ'.tail e, Γ'.head e)) →
        ∀ u ∈ Icc (0 : ℝ) 1, Δ (AffineMap.lineMap x.1 x.2 u, 5 / 8) =
          (1 - u) * cornerShift P a x.1 + u * cornerShift P a x.2) ∧
      ∀ (i : Fin n) (w : Fin 3 → ℝ), (∀ k, 0 ≤ w k) → ∑ k, w k = 1 →
        Δ (w 0 • P i + w 1 • P (i + 1) + w 2 • C, 5 / 8) = w 0 * a i + w 1 * a (i + 1) := by
  obtain ⟨φ, hφ⟩ := hM.exists_numbering
  have hind : ∀ t, AffineIndependent ℝ (M.vertex t) := fun t => M.embedded.2.1 t
  have hinter : ∀ t t', convexHull ℝ (range (M.vertex t)) ∩ convexHull ℝ (range (M.vertex t')) ⊆
      convexHull ℝ (range (M.vertex t) ∩ range (M.vertex t')) := fun t t' => by
    simpa using M.embedded.2.2.1 t t'
  choose Φ hΦ hΦb using fun i : Fin n =>
    exists_interpolation hind hinter fun v => if v = (P i, (1 / 2 : ℝ)) then 1 else 0
  let H : Fin n → ℝ × ℝ → ℝ := fun i q => Φ i (q, 1 / 2)
  let Δ : Space → ℝ := fun x => ∑ i, a i * max 0 (H i x.1 + tent x.2 - 1)
  have hH01 : ∀ i q, H i q ∈ Icc (0 : ℝ) 1 := fun i q =>
    hΦb i 0 1 le_rfl zero_le_one (fun x => by split_ifs <;> norm_num) _
  -- along a segment at the middle height
  have hseg : ∀ (x : (ℝ × ℝ) × (ℝ × ℝ)),
      (∃ e, x = (Γ.tail e, Γ.head e)) ∨ (∃ e, x = (Γ'.tail e, Γ'.head e)) →
      ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, H i (AffineMap.lineMap x.1 x.2 u) =
        (1 - u) * (if x.1 = P i then 1 else 0) + u * if x.2 = P i then 1 else 0 := by
    intro x hx i u hu
    rcases hx with ⟨e, rfl⟩ | ⟨e, rfl⟩
    · have h := hΦ i (φ (polygonLower Γ Γ' n (e, 2))) ![1 - u, u, 0]
        (fun k => by fin_cases k <;> simp [hu.1, hu.2]) (by simp [Fin.sum_univ_three])
      rw [(hφ _).1, polygonVertex_lower, Fin.sum_univ_three, Fin.sum_univ_three,
        show (![1 - u, u, (0 : ℝ)]) 2 = 0 from rfl, zero_smul, zero_mul, add_zero, add_zero] at h
      simpa [H, collarFan, Fin.sum_univ_three, AffineMap.lineMap_apply_module, Prod.ext_iff, ite_self,
        ← add_mul] using h
    · have h := hΦ i (φ (polygonUpper Γ Γ' n (e, 2))) ![u, 1 - u, 0]
        (fun k => by fin_cases k <;> simp [hu.1, hu.2]) (by simp [Fin.sum_univ_three])
      rw [(hφ _).1, polygonVertex_upper, Fin.sum_univ_three, Fin.sum_univ_three,
        show (![u, 1 - u, (0 : ℝ)]) 2 = 0 from rfl, zero_smul, zero_mul, add_zero, add_zero] at h
      simpa [H, collarFan, Fin.sum_univ_three, AffineMap.lineMap_apply_module, Prod.ext_iff, ite_self,
        ← add_mul, add_comm] using h
  -- on the membrane
  have hmem : ∀ l i (w : Fin 3 → ℝ), (∀ k, 0 ≤ w k) → ∑ k, w k = 1 →
      H i (w 0 • P l + w 1 • P (l + 1) + w 2 • C) =
        w 0 * (if P l = P i then 1 else 0) + w 1 * if P (l + 1) = P i then 1 else 0 := by
    intro l i w hw hw₁
    have h := hΦ i (φ (polygonMembrane Γ Γ' l)) w hw hw₁
    rw [(hφ _).1, polygonVertex_membrane] at h
    have hh : w 0 * 2⁻¹ + w 1 * 2⁻¹ + w 2 * 2⁻¹ = (2⁻¹ : ℝ) := by
      rw [Fin.sum_univ_three] at hw₁
      rw [← add_mul, ← add_mul, hw₁, one_mul]
    simpa [H, Fin.sum_univ_three, hC i, hh] using h
  have hends : ∀ {x : (ℝ × ℝ) × (ℝ × ℝ)}, x.1 ≠ x.2 → ∀ i,
      ((if x.1 = P i then (1 : ℝ) else 0) = 0 ∧ (if x.2 = P i then (1 : ℝ) else 0) = 0) ∨
      ((if x.1 = P i then (1 : ℝ) else 0) = 1 ∧ (if x.2 = P i then (1 : ℝ) else 0) = 0) ∨
      ((if x.1 = P i then (1 : ℝ) else 0) = 0 ∧ (if x.2 = P i then (1 : ℝ) else 0) = 1) := by
    intro x hne i
    by_cases h₁ : x.1 = P i <;> by_cases h₂ : x.2 = P i <;> simp [h₁, h₂]
    exact hne (h₁.trans h₂.symm)
  have outside : ∀ x : Space, x.2 ∉ Ioo (1 / 2 : ℝ) (3 / 4) → Δ x = 0 := fun x hx => by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [tent_of_notMem hx, max_eq_left (by linarith [(hH01 i x.1).2]), mul_zero]
  have knee : ∀ q, Δ (q, 5 / 8) = ∑ i, a i * H i q := fun q =>
    Finset.sum_congr rfl fun i _ => by
      show a i * max 0 (H i q + tent (5 / 8) - 1) = _
      rw [tent_knee, add_sub_cancel_right, max_eq_right (hH01 i q).1]
  have tri : ∀ t, (∀ w : Fin 3 → ℝ, (∀ k, 0 ≤ w k) → ∑ k, w k = 1 →
      Δ (∑ k, w k • (threeStorey M).vertex t k) = ∑ k, w k * Δ ((threeStorey M).vertex t k)) ∧
      ∀ k, Δ ((threeStorey M).vertex t k) = vertexShift P a ((threeStorey M).vertex t k) := by
    intro t
    have off : ∀ {S : Set ℝ}, Convex ℝ S → (∀ z ∈ S, z ∉ Ioo (1 / 2 : ℝ) (3 / 4)) →
        (∀ k, ((threeStorey M).vertex t k).2 ∈ S) →
        (∀ w : Fin 3 → ℝ, (∀ k, 0 ≤ w k) → ∑ k, w k = 1 →
          Δ (∑ k, w k • (threeStorey M).vertex t k) = ∑ k, w k * Δ ((threeStorey M).vertex t k)) ∧
        ∀ k, Δ ((threeStorey M).vertex t k) = vertexShift P a ((threeStorey M).vertex t k) := by
      refine fun hS hSo hk => ⟨fun w hw hw₁ => ?_, fun k => ?_⟩
      · rw [outside _ (hSo _ (by
          simpa [Prod.snd_sum] using hS.sum_mem (fun k _ => hw k) hw₁ fun k _ => hk k))]
        simp [fun k => outside _ (hSo _ (hk k))]
      · rw [outside _ (hSo _ (hk k)), vertexShift, if_neg fun e => hSo _ (hk k) (by rw [e]; norm_num)]
    have lift : (∀ i, (∀ w : Fin 3 → ℝ, (∀ k, 0 ≤ w k) → ∑ k, w k = 1 →
        max 0 (H i (∑ k, w k • (threeStorey M).vertex t k).1 +
            tent (∑ k, w k • (threeStorey M).vertex t k).2 - 1) =
          ∑ k, w k * max 0 (H i ((threeStorey M).vertex t k).1 +
            tent ((threeStorey M).vertex t k).2 - 1)) ∧
        ∀ k, max 0 (H i ((threeStorey M).vertex t k).1 +
            tent ((threeStorey M).vertex t k).2 - 1) =
          if ((threeStorey M).vertex t k).2 = 5 / 8 then
            if ((threeStorey M).vertex t k).1 = P i then 1 else 0 else 0) →
        (∀ w : Fin 3 → ℝ, (∀ k, 0 ≤ w k) → ∑ k, w k = 1 →
          Δ (∑ k, w k • (threeStorey M).vertex t k) = ∑ k, w k * Δ ((threeStorey M).vertex t k)) ∧
        ∀ k, Δ ((threeStorey M).vertex t k) = vertexShift P a ((threeStorey M).vertex t k) := by
      refine fun h => ⟨fun w hw hw₁ => ?_, fun k => ?_⟩
      · simp only [Δ, (h _).1 w hw hw₁, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
      · simp only [Δ, (h _).2 k, vertexShift, cornerShift]
        split_ifs <;> simp
    rcases threeStorey_cases M t with hk | hk | ⟨u, hu⟩
    · exact off (convex_Icc _ _) (fun z hz hz' => not_le.2 hz'.1 hz.2) hk
    · exact off (convex_Icc _ _) (fun z hz hz' => not_le.2 hz'.2 hz.1) hk
    refine lift fun i => ?_
    obtain ⟨u, rfl⟩ := φ.surjective u
    rw [hu, (hφ u).1]
    have fan : ∀ (A B : ℝ × ℝ) (c : ℝ) (v : Fin 3 → Space) (j : Fin 4),
        c = 1 / 2 ∨ c = 3 / 4 → A ≠ B → v = collarFan A B c (5 / 8) j →
        (∀ s ∈ Icc (0 : ℝ) 1, H i (AffineMap.lineMap A B s) =
          (1 - s) * (if A = P i then 1 else 0) + s * if B = P i then 1 else 0) →
        (∀ w : Fin 3 → ℝ, (∀ k, 0 ≤ w k) → ∑ k, w k = 1 →
          max 0 (H i (∑ k, w k • v k).1 + tent (∑ k, w k • v k).2 - 1) =
            ∑ k, w k * max 0 (H i (v k).1 + tent (v k).2 - 1)) ∧
        ∀ k, max 0 (H i (v k).1 + tent (v k).2 - 1) =
          if (v k).2 = 5 / 8 then if (v k).1 = P i then 1 else 0 else 0 := by
      rintro A B c _ j hc hAB rfl hH
      obtain ⟨h₁, h₂⟩ := hat_affine_wall (hends (x := (A, B)) hAB i) hc (H := H i) hH j
      refine ⟨h₁, fun k => (h₂ k).trans ?_⟩
      by_cases hz : (collarFan A B c (5 / 8) j k).2 = 5 / 8
      swap; · rw [if_neg hz, if_neg hz]
      rw [if_pos hz, if_pos hz]
      have hA := hH 0 (by norm_num)
      have hB := hH 1 (by norm_num)
      simp only [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] at hA hB
      fin_cases j <;> fin_cases k <;>
        simp [collarFan] at hz hA hB ⊢ <;>
        first | exact hA | exact hB | (rcases hc with rfl | rfl <;> norm_num at hz)
    rcases polygonTriangle_cases Γ Γ' u with ⟨⟨e, j⟩, rfl⟩ | ⟨⟨e, j⟩, rfl⟩ | ⟨l, rfl⟩
    · refine fan (Γ.head e) (Γ.tail e) (1 / 2) _ j (Or.inl rfl) (Γ.tail_ne_head e).symm
        (funext fun k => ?_) fun s hs => ?_
      · rw [polygonVertex_lower, collarFan_map (fun z => 1 / 2 + z / 4) (fun x y => by ring)]
        norm_num
      · rw [← AffineMap.lineMap_apply_one_sub,
          hseg (Γ.tail e, Γ.head e) (Or.inl ⟨e, rfl⟩) i _ ⟨by linarith [hs.2], by linarith [hs.1]⟩]
        ring
    · refine fan (Γ'.tail e) (Γ'.head e) (3 / 4) _ j (Or.inr rfl) (Γ'.tail_ne_head e)
        (funext fun k => ?_) fun s hs => hseg (_, _) (Or.inr ⟨e, rfl⟩) i _ hs
      rw [polygonVertex_upper, collarFan_map (fun z => 1 / 2 + z / 4) (fun x y => by ring)]
      norm_num
    · rw [polygonVertex_membrane]
      have hv : ∀ k, (1 / 2 + ((![(P l, 1 / 2), (P (l + 1), 1 / 2), (C, 1 / 2)] :
          Fin 3 → Space) k).2 / 4 : ℝ) = 5 / 8 := fun k => by fin_cases k <;> norm_num
      simp only [hv]
      have hend : ∀ k, H i ((![(P l, 1 / 2), (P (l + 1), 1 / 2), (C, 1 / 2)] :
          Fin 3 → Space) k).1 = if ((![(P l, 1 / 2), (P (l + 1), 1 / 2), (C, 1 / 2)] :
          Fin 3 → Space) k).1 = P i then 1 else 0 := fun k => by
        have h := hmem l i (Pi.single k 1) (fun m => by by_cases hm : m = k <;> simp [hm])
          (by simp)
        fin_cases k <;> simp at h ⊢ <;> simp [h, hC i]
      refine ⟨fun w hw hw₁ => ?_, fun k => ?_⟩
      · simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
          ← Finset.sum_mul, hw₁, one_mul, tent_knee, add_sub_cancel_right,
          max_eq_right (hH01 i _).1]
        simp only [hend]
        have h := hmem l i w hw hw₁
        simp [Fin.sum_univ_three, hC i] at h ⊢
        convert h <;> exact if_congr Iff.rfl rfl rfl
      · simp only [tent_knee, add_sub_cancel_right, max_eq_right (hH01 i _).1, if_true]
        exact hend k
  refine ⟨Δ, ⟨outside, fun q z z' => ?_⟩, fun t => (tri t).1, fun t => (tri t).2,
    fun x ⟨hx, hxU⟩ => ?_, fun x hx u hu => ?_, fun i w hw hw₁ => ?_⟩
  · simp only [Δ, ← Finset.sum_sub_distrib, ← mul_sub, Finset.mul_sum, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, mul_comm 8 |a i|, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
    rw [sub_sub_sub_cancel_right, add_sub_add_left_eq_sub, tent, tent]
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
    rw [sub_sub_sub_cancel_left, ← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8)]
    refine mul_le_mul_of_nonneg_left ((abs_abs_sub_abs_le_abs_sub _ _).trans ?_) (by norm_num)
    rw [sub_sub_sub_cancel_right, abs_sub_comm]
  · obtain ⟨e, he⟩ := mem_iUnion.1 hx
    rw [segment_eq_image_lineMap] at he
    obtain ⟨u, hu, hux⟩ := he
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← hux, hseg (Γ.tail e, Γ.head e) (Or.inl ⟨e, rfl⟩) i u hu, max_eq_left, mul_zero]
    have htent : tent x.2 ≤ 1 := max_le zero_le_one (by linarith [abs_nonneg (x.2 - 5 / 8)])
    have hcorner : ∀ {p q : ℝ × ℝ} {v : ℝ}, p = P i → q ≠ P i →
        ((p = Γ.tail e ∧ q = Γ.head e) ∨ (p = Γ.head e ∧ q = Γ.tail e)) → v ∈ Icc (0 : ℝ) 1 →
        x.1 = AffineMap.lineMap p q v → v = 1 := by
      intro p q v hp _ hpq hv hxv
      by_contra hv1
      rcases hΓ e with hin | hout
      · have hq : q ∈ U := by rcases hpq with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> [exact hin.2; exact hin.1]
        refine hxU ?_
        rw [hxv, AffineMap.lineMap_apply_module]
        exact hU.combo_interior_self_mem_interior (hp ▸ hPU i) hq
          (by linarith [lt_of_le_of_ne hv.2 hv1]) hv.1 (by ring)
      · refine Set.eq_empty_iff_forall_notMem.1 hout.1 (P i) ⟨?_, hPU i⟩
        rw [← hp]
        rcases hpq with ⟨rfl, -⟩ | ⟨rfl, -⟩
        exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
    rcases hends (x := (Γ.tail e, Γ.head e)) (Γ.tail_ne_head e) i with
      ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [h₁, h₂]; linarith
    · have ht : Γ.tail e = P i := by_contra fun h => by simp [h] at h₁
      have hh : Γ.head e ≠ P i := fun h => Γ.tail_ne_head e (ht.trans h.symm)
      rw [h₁, h₂, hcorner ht hh (Or.inl ⟨rfl, rfl⟩) hu hux.symm]
      linarith
    · have hh : Γ.head e = P i := by_contra fun h => by simp [h] at h₂
      have ht : Γ.tail e ≠ P i := fun h => Γ.tail_ne_head e (h.trans hh.symm)
      have h0 : 1 - u = 1 := hcorner hh ht (Or.inr ⟨rfl, rfl⟩)
        ⟨by linarith [hu.2], by linarith [hu.1]⟩
        (hux.symm.trans (AffineMap.lineMap_apply_one_sub _ _ _).symm)
      rw [h₁, h₂, show u = 0 by linarith]
      linarith
  · rw [knee]
    simp only [hseg x hx _ u hu, cornerShift, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
  · rw [knee]
    simp [hmem i _ w hw hw₁, mul_add, Finset.sum_add_distrib, hP.eq_iff, mul_comm]

end FloerLinks
