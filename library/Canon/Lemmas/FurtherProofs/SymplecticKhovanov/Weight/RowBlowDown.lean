/-
The first row of the matrices of a fibre as a blow-down.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.BlowDownCriterion
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.RowPoints
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.Target

/-!
# The target as a blow-up

The first row of the matrices of a fibre, a pair of polynomials, also is a function of the points
near the poles.  It determines the point unless the two polynomials have a common zero at a root of
the determinant; then the quotient of the rows may have any leading coefficient.  So near a simple
zero of the resultant the first row blows the target of the strips with poles down.

## Main definitions

* `SymplecticKhovanov.IsFirstRow ι κ j i r`: the function `r` of the target is the first row.

## Main results

* `SymplecticKhovanov.IsPoleTarget.exists_isFirstRow`: the first row extends to the target.
* `SymplecticKhovanov.IsFirstRow.derivAt_complexStructurePath`: it is holomorphic.
* `SymplecticKhovanov.IsFirstRow.isBlowDownMap`: it is a blow-down near the simple zeros of the
  resultant.
-/

open Set Function HeegaardFloer EmbeddedKahler FurtherProofs.SeidelSmith SeidelSmith
open scoped Manifold ContDiff Topology

noncomputable section

namespace SymplecticKhovanov

section Embedding

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ} {M : Type*}
  [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] {ι : M → E}
  (hι : IsKahlerEmbedding (d := d) ι) {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] {x : M}

include hι

/-- The chain rule on an embedded manifold. -/
theorem derivAt_comp {F : E → W} {L : E →L[ℂ] W} (hF : HasFDerivAt F L (ι x)) (v : Fin d → ℂ) :
    derivAt (F ∘ ι) x v = L (differentialAt ι x v) :=
  congrArg (fun L => L v) ((hF.restrictScalars ℝ).hasMFDerivAt.comp x
    (hι.1.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv

/-- Functions that agree on an embedded manifold have the same derivatives along it. -/
theorem fderiv_eq_of_comp_eq {F G : E → W} (hF : DifferentiableAt ℂ F (ι x))
    (hG : DifferentiableAt ℂ G (ι x)) (h : ∀ x, F (ι x) = G (ι x)) (v : Fin d → ℂ) :
    fderiv ℂ F (ι x) (differentialAt ι x v) = fderiv ℂ G (ι x) (differentialAt ι x v) := by
  rw [← derivAt_comp hι hF.hasFDerivAt, ← derivAt_comp hι hG.hasFDerivAt, show F ∘ ι = G ∘ ι from
    funext h]

end Embedding

/-- The determinant is constant along a fibre. -/
theorem mixedDet_tail_eq_zero {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Fin (2 * n) → ℂ) M] {ι : M → Slice n} (hι : IsKahlerEmbedding (d := 2 * n) ι)
    {μ : Fin (2 * n) → ℂ} (hY : range ι = fibre n μ) (x : M) (v : Fin (2 * n) → ℂ) :
    mixedDet (blockPolynomial (ι x)) (tail (differentialAt (d := 2 * n) ι x v)) = 0 := by
  ext k
  have h := fderiv_eq_of_comp_eq hι (x := x) (G := fun _ => (fibrePolynomial μ).coeff k)
    ((contDiff_apply_det (Polynomial.lcoeff ℂ k)).differentiable (by simp) _)
      (differentiableAt_const _) (fun x => congrArg (fun P => P.coeff k)
        (mem_fibre_iff.1 (hY ▸ mem_range_self x))) v
  rw [fderiv_apply_det, fderiv_const_apply] at h
  exact neg_eq_zero.1 h

/-- The determinant is constant on the coordinates near the poles. -/
theorem mixedDet_poleTail_eq_zero {n : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (Fin (2 * n) → ℂ) N] {κ : N → Slice n} (hn : n ≠ 0)
    (hκ : IsKahlerEmbedding (d := 2 * n) κ) {p : Polynomial ℂ} (hZ : range κ = poleSet n p) (z : N)
    (v : Fin (2 * n) → ℂ) :
    mixedDet (poleMatrix (κ z)) (poleTail n (differentialAt (d := 2 * n) κ z v)) = 0 := by
  ext k
  set u := differentialAt (d := 2 * n) κ z v
  by_cases hk : k < 2 * n - 1
  · have h := fderiv_eq_of_comp_eq hκ (x := z) (G := fun _ => 0)
      ((contDiff_poleEquation n p).differentiable (by simp) _) (differentiableAt_const _)
        (fun z => funext fun k => by
          have hz : (poleMatrix (κ z)).det = p := by
            change κ z ∈ poleSet n p
            exact hZ ▸ mem_range_self z
          rw [poleEquation, hz, sub_self, Polynomial.coeff_zero]
          rfl) v
    rw [fderiv_const_apply] at h
    exact (fderiv_poleEquation_apply p (κ z) u ⟨k, hk⟩).symm.trans (congrFun h _)
  · have h1 := sub_mem (det_poleMatrix_sub_mem hn (κ z + (1 : ℂ) • u))
      (det_poleMatrix_sub_mem hn (κ z + (-1 : ℂ) • u))
    have h2 : (poleMatrix (κ z + (1 : ℂ) • u)).det - Polynomial.X ^ (2 * n) -
        ((poleMatrix (κ z + (-1 : ℂ) • u)).det - Polynomial.X ^ (2 * n)) =
          Polynomial.C 2 * mixedDet (poleMatrix (κ z)) (poleTail n u) := by
      simp only [Matrix.det_fin_two, poleMatrix_add_smul, mixedDet, Polynomial.C_neg,
        Polynomial.C_1, Polynomial.C_ofNat]
      ring
    have h3 := Polynomial.coeff_eq_zero_of_degree_lt ((Polynomial.mem_degreeLT.1 (h2 ▸ h1)).trans_le
      (Nat.cast_le.2 (not_lt.1 hk)))
    rw [Polynomial.coeff_C_mul] at h3
    exact (mul_eq_zero.1 h3).resolve_left two_ne_zero

section FirstRow

variable {n : ℕ} {M N X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (2 * n) → ℂ) X]
  {ι : M → Slice n} {κ : N → Slice n} {j : M → X} {i : N → X} {r : X → Fin 2 → Fin n → ℂ}

/-- The first row of the matrices as a function of the target. -/
structure IsFirstRow (ι : M → Slice n) (κ : N → Slice n) (j : M → X) (i : N → X)
    (r : X → Fin 2 → Fin n → ℂ) : Prop where
  contMDiff : ContMDiff 𝓘(ℝ, Fin (2 * n) → ℂ) 𝓘(ℝ, Fin 2 → Fin n → ℂ) ∞ r
  apply_left : ∀ x, r (j x) = rowCoeff (ι x)
  apply_right : ∀ z, r (i z) = poleRow (κ z)

variable [TopologicalSpace M] [ChartedSpace (Fin (2 * n) → ℂ) M] [TopologicalSpace N]
  [ChartedSpace (Fin (2 * n) → ℂ) N]

/-- A function of the target that is a function of the matrices on the fibre has the derivatives of
that function. -/
theorem IsPoleTarget.derivAt_left (h : IsPoleTarget ι κ j i)
    (hι : IsKahlerEmbedding (d := 2 * n) ι) {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {f : X → W} {x : M} (hf : MDifferentiableAt 𝓘(ℝ, Fin (2 * n) → ℂ) 𝓘(ℝ, W) f (j x))
    {F : Slice n → W} {L : Slice n →L[ℂ] W} (hF : HasFDerivAt F L (ι x))
    (hfF : ∀ x, f (j x) = F (ι x)) (v : Fin (2 * n) → ℂ) :
    derivAt f (j x) v = L (differentialAt (d := 2 * n) ι x v) := by
  have h1 := h.isChartExtension.mfderiv_comp hf
  rw [show f ∘ j = F ∘ ι from funext hfF] at h1
  exact (congrArg (fun L => L v) h1).symm.trans (derivAt_comp hι hF v)

/-- The first row extends to the target. -/
theorem IsPoleTarget.exists_isFirstRow [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ M]
    [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ X] (h : IsPoleTarget ι κ j i)
    (hι : IsKahlerEmbedding (d := 2 * n) ι) (hκ : IsKahlerEmbedding (d := 2 * n) κ) :
    ∃ r, IsFirstRow ι κ j i r := by
  have hj := h.isChartExtension
  let r : X → Fin 2 → Fin n → ℂ :=
    extend j (fun x => rowCoeff (ι x)) (extend i (fun z => poleRow (κ z)) 0)
  have hrj : ∀ x, r (j x) = rowCoeff (ι x) := hj.isOpenEmbedding.injective.extend_apply _ _
  have hri : ∀ z, r (i z) = poleRow (κ z) := fun z => by
    by_cases hz : i z ∈ range j
    · obtain ⟨x, hx⟩ := hz
      rw [← hx, hrj, ((h.apply_eq_iff x z).1 hx).2, poleRow]
    · exact (extend_apply' _ _ _ hz).trans (h.injective.extend_apply _ _ z)
  have hs : ∀ {F : Slice n → Fin 2 → Fin n → ℂ}, ContDiff ℂ ω F →
      ContMDiff 𝓘(ℝ, Slice n) 𝓘(ℝ, Fin 2 → Fin n → ℂ) ∞ F := fun hF =>
    ((hF.restrict_scalars ℝ).of_le (by exact_mod_cast le_top)).contMDiff
  refine ⟨r, fun q => ?_, hrj, hri⟩
  obtain ⟨x, rfl⟩ | ⟨z, rfl⟩ : q ∈ range j ∪ range i := h.range_union_range ▸ mem_univ q
  · refine hj.contMDiffAt_of_comp ?_
    rw [show r ∘ j = rowCoeff ∘ ι from funext hrj]
    exact (hs (LinearMap.toContinuousLinearMap rowCoeff).contDiff).comp hι.1.contMDiff x
  · refine (h.isLocalDiffeomorph z).contMDiffAt_comp_iff.1 ?_
    rw [show r ∘ i = poleRow ∘ κ from funext hri]
    exact (hs contDiff_poleRow).comp hκ.1.contMDiff z

namespace IsFirstRow

variable (hr : IsFirstRow ι κ j i r) (h : IsPoleTarget ι κ j i)
  (hι : IsKahlerEmbedding (d := 2 * n) ι) (hκ : IsKahlerEmbedding (d := 2 * n) κ)

include hr h

include hι in
/-- The derivative of the first row on the fibre. -/
theorem derivAt_left (x : M) (v : Fin (2 * n) → ℂ) :
    derivAt r (j x) v = rowCoeff (differentialAt (d := 2 * n) ι x v) := by
  let ρ : Slice n →L[ℂ] Fin 2 → Fin n → ℂ := LinearMap.toContinuousLinearMap rowCoeff
  exact h.derivAt_left hι (hr.contMDiff.mdifferentiableAt (by simp)) ρ.hasFDerivAt hr.apply_left v

include hκ in
/-- The derivative of the first row near the poles. -/
theorem derivAt_right (z : N) (v : Fin (2 * n) → ℂ) :
    derivAt r (i z) (mfderiv 𝓘(ℝ, Fin (2 * n) → ℂ) 𝓘(ℝ, Fin (2 * n) → ℂ) i z v) =
      fderiv ℂ poleRow (κ z) (differentialAt (d := 2 * n) κ z v) := by
  have h1 := derivAt_comp hκ (contDiff_poleRow.differentiable (by simp) (κ z)).hasFDerivAt v
  have h2 := mfderiv_comp z (hr.contMDiff.mdifferentiableAt (by simp))
    ((h.isLocalDiffeomorph z).mdifferentiableAt (by simp))
  rw [show r ∘ i = poleRow ∘ κ from funext hr.apply_right] at h2
  exact (congrArg (fun L => L v) h2).symm.trans h1

include hι hκ in
/-- The first row is holomorphic. -/
theorem derivAt_complexStructurePath {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (q : X)
    (v : TangentSpace 𝓘(ℝ, Fin (2 * n) → ℂ) q) :
    derivAt r q (complexStructurePath (d := 2 * n) X s q v) = Complex.I • derivAt r q v := by
  obtain ⟨x, rfl⟩ | ⟨z, rfl⟩ : q ∈ range j ∪ range i := h.range_union_range ▸ mem_univ q
  · refine (hr.derivAt_left h hι x _).trans ((congrArg _ (hι.2.2 x v)).trans ?_)
    rw [map_smul]
    exact congrArg (fun u => Complex.I • u) (hr.derivAt_left h hι x v).symm
  · obtain ⟨v, rfl⟩ :=
      ((h.isLocalDiffeomorph z).mfderivToContinuousLinearEquiv (by simp)).surjective v
    refine (congrArg _ (h.intertwinesPaths s hs z v).symm).trans
      ((hr.derivAt_right h hκ z _).trans ((congrArg _ (hκ.2.2 z v)).trans ?_))
    rw [map_smul]
    exact congrArg (fun u => Complex.I • u) (hr.derivAt_right h hκ z v).symm

end IsFirstRow

end FirstRow

section BlowDown

variable {m : ℕ} {M N X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (2 * (m + 1)) → ℂ) X]
  {ι : M → Slice (m + 1)} {κ : N → Slice (m + 1)} {j : M → X} {i : N → X}
  {μ : Fin (2 * (m + 1)) → ℂ} {r : X → Fin 2 → Fin (m + 1) → ℂ}

/-- Every row with at most one common zero is the first row of a point. -/
theorem IsFirstRow.exists_apply_eq (hr : IsFirstRow ι κ j i r) (hY : range ι = fibre (m + 1) μ)
    (hZ : range κ = poleSet (m + 1) (fibrePolynomial μ)) {w : Fin 2 → Fin (m + 1) → ℂ}
    (hw : HasSimpleZero w) : ∃ q, r q = w := by
  have hp := fibrePolynomial_sub_mem m.succ_ne_zero μ
  by_cases h0 : coeffResultant w = 0
  · obtain ⟨z, hz, -, rfl⟩ := exists_poleRow_eq h0 hw hp
    obtain ⟨z, rfl⟩ := hZ ▸ hz
    exact ⟨i z, hr.apply_right z⟩
  · obtain ⟨y, hy, rfl⟩ := exists_rowCoeff_eq h0 hp
    obtain ⟨x, rfl⟩ := hY ▸ mem_fibre_iff.2 hy
    exact ⟨j x, hr.apply_left x⟩

variable [TopologicalSpace M] [ChartedSpace (Fin (2 * (m + 1)) → ℂ) M] [TopologicalSpace N]
  [ChartedSpace (Fin (2 * (m + 1)) → ℂ) N]

/-- A point of the target is in the fibre or a pole. -/
theorem IsPoleTarget.exists_eq_or (h : IsPoleTarget ι κ j i) (hY : range ι = fibre (m + 1) μ)
    (hZ : range κ = poleSet (m + 1) (fibrePolynomial μ)) (q : X) :
    (∃ x, j x = q) ∨ ∃ z, i z = q ∧ poleFunction (m + 1) (κ z) = 0 := by
  refine or_iff_not_imp_left.2 fun hq => ?_
  obtain ⟨z, rfl⟩ : q ∈ range i :=
    (h.range_union_range ▸ mem_univ q : q ∈ range j ∪ range i).resolve_left hq
  refine ⟨z, rfl, by_contra fun hz => hq ?_⟩
  obtain ⟨x, hx⟩ : poleMap (κ z) ∈ range ι := by
    rw [hY, poleMap_mem_fibre_iff m.succ_ne_zero hz, ← hZ]
    exact mem_range_self z
  exact ⟨x, (h.apply_eq_iff x z).2 ⟨hz, hx⟩⟩

namespace IsFirstRow

variable (hr : IsFirstRow ι κ j i r) (h : IsPoleTarget ι κ j i)

include hr h

/-- The first row determines the point if the resultant or the slope is not zero. -/
theorem eq_of_apply_eq (hι : Injective ι) (hκ : Injective κ) (hY : range ι = fibre (m + 1) μ)
    (hZ : range κ = poleSet (m + 1) (fibrePolynomial μ)) {q q' : X} (hq : HasSimpleZero (r q))
    (h0 : coeffResultant (r q) ≠ 0 ∨ rowSlope (fibrePolynomial μ) (r q) ≠ 0) (hqq' : r q = r q') :
    q = q' := by
  have hY' : ∀ x, ι x ∈ fibre (m + 1) μ := fun x => hY ▸ mem_range_self x
  have hZ' : ∀ z, κ z ∈ poleSet (m + 1) (fibrePolynomial μ) := fun z => hZ ▸ mem_range_self z
  have h1 : ∀ x z, r (j x) = r (i z) → poleFunction (m + 1) (κ z) = 0 →
      coeffResultant (r (j x)) = 0 ∧ rowSlope (fibrePolynomial μ) (r (j x)) = 0 := by
    intro x z h hz
    have h1 : coeffResultant (r (j x)) = 0 := by
      rw [h, hr.apply_right, ← poleFunction_mul_rowSlope (hZ' z), hz, zero_mul]
    refine ⟨h1, ?_⟩
    rw [hr.apply_left] at h1 ⊢
    rw [rowSlope_rowCoeff (hY' x), h1, zero_mul]
  obtain ⟨x, rfl⟩ | ⟨z, rfl, hz⟩ := h.exists_eq_or hY hZ q <;>
    obtain ⟨x', rfl⟩ | ⟨z', rfl, hz'⟩ := h.exists_eq_or hY hZ q'
  · rw [hr.apply_left, hr.apply_left] at hqq'
    rw [hr.apply_left] at hq h0
    refine congrArg j (hι (eq_of_rowCoeff_eq hq (fun h2 => ?_) ?_ hqq'))
    · rw [rowSlope_rowCoeff (hY' x), h2, zero_mul] at h0
      exact h0.elim (fun h => h rfl) fun h => h rfl
    · rw [mem_fibre_iff.1 (hY' x), mem_fibre_iff.1 (hY' x')]
  · exact absurd (h1 x z' hqq' hz') (not_and_or.2 h0)
  · exact absurd (hqq' ▸ h1 x' z hqq'.symm hz) (not_and_or.2 h0)
  · rw [hr.apply_right, hr.apply_right] at hqq'
    rw [hr.apply_right] at hq
    exact congrArg i (hκ (eq_of_poleRow_eq hq hz hz' ((hZ' z).trans (hZ' z').symm) hqq'))

variable [IsManifold 𝓘(ℝ, Fin (2 * (m + 1)) → ℂ) ∞ M] [IsManifold 𝓘(ℝ, Fin (2 * (m + 1)) → ℂ) ∞ N]
  (hι : IsKahlerEmbedding (d := 2 * (m + 1)) ι) (hκ : IsKahlerEmbedding (d := 2 * (m + 1)) κ)

include hι hκ

/-- The derivative of the first row is injective if the resultant or the slope is not zero. -/
theorem eq_zero_of_derivAt_eq_zero (hY : range ι = fibre (m + 1) μ)
    (hZ : range κ = poleSet (m + 1) (fibrePolynomial μ)) {q : X}
    (hq : HasSimpleZero (r q))
    (h0 : coeffResultant (r q) ≠ 0 ∨ rowSlope (fibrePolynomial μ) (r q) ≠ 0)
    {v : Fin (2 * (m + 1)) → ℂ} (hv : derivAt r q v = 0) : v = 0 := by
  obtain ⟨x, rfl⟩ | ⟨z, rfl, hz⟩ := h.exists_eq_or hY hZ q
  · rw [hr.apply_left] at hq h0
    have h1 := eq_zero_of_rowCoeff_eq_zero hq (mixedDet_tail_eq_zero hι hY x v)
      ((hr.derivAt_left h hι x v).symm.trans hv) (.inl fun h1 => by
        rw [rowSlope_rowCoeff (hY ▸ mem_range_self x), h1, zero_mul] at h0
        exact h0.elim (fun h => h rfl) fun h => h rfl)
    exact (hι.1.isImmersion.isImmersionAt x).mfderiv_injective (by simp)
      (h1.trans (map_zero (differentialAt (d := 2 * (m + 1)) ι x)).symm)
  · have hZ' : ∀ z, κ z ∈ poleSet (m + 1) (fibrePolynomial μ) := fun z => hZ ▸ mem_range_self z
    obtain ⟨v, rfl⟩ :=
      ((h.isLocalDiffeomorph z).mfderivToContinuousLinearEquiv (by simp)).surjective v
    have h1 : fderiv ℂ poleRow (κ z) (differentialAt (d := 2 * (m + 1)) κ z v) = 0 :=
      (hr.derivAt_right h hκ z v).symm.trans hv
    rw [hr.apply_right] at hq h0
    rw [← poleFunction_mul_rowSlope (hZ' z), hz, zero_mul] at h0
    replace h0 := h0.resolve_left fun h => h rfl
    have h2 : poleFunction (m + 1) (differentialAt (d := 2 * (m + 1)) κ z v) = 0 := by
      have hr := contDiff_poleRow.differentiable (by simp) (κ z)
      have hα := contDiff_coeffResultant.differentiable (by simp) (poleRow (κ z))
      have hβ := ((contDiff_rowSlope (fibrePolynomial μ)).differentiable (by simp)
        (poleRow (κ z))).comp (κ z) hr
      let ℓ : Slice (m + 1) →L[ℂ] ℂ := LinearMap.toContinuousLinearMap (poleFunction (m + 1))
      have hf : HasFDerivAt (fun y => poleFunction (m + 1) y) ℓ (κ z) := ℓ.hasFDerivAt
      have h3 := fderiv_eq_of_comp_eq hκ (hf.mul hβ.hasFDerivAt).differentiableAt (hα.comp _ hr)
        (fun z => poleFunction_mul_rowSlope (hZ' z)) v
      rw [(hf.mul hβ.hasFDerivAt).fderiv, fderiv_comp _ hα hr, ContinuousLinearMap.comp_apply, h1,
        map_zero] at h3
      change ℓ _ = 0
      simpa [hz, h0] using h3
    have h3 := eq_zero_of_fderiv_poleRow hq hz h2
      (mixedDet_poleTail_eq_zero m.succ_ne_zero hκ hZ z v) h1
    have h4 : v = 0 := (hκ.1.isImmersion.isImmersionAt z).mfderiv_injective (by simp)
      (h3.trans (map_zero (differentialAt (d := 2 * (m + 1)) κ z)).symm)
    exact (congrArg _ h4).trans (map_zero _)

/-- **The first row blows the target down** near the points where the resultant has a simple
zero. -/
theorem isBlowDownMap [IsManifold 𝓘(ℝ, Fin (2 * (m + 1)) → ℂ) ∞ X] (hμ : Injective μ)
    (hY : range ι = fibre (m + 1) μ) (hZ : range κ = poleSet (m + 1) (fibrePolynomial μ)) {x : M}
    (hx : rowResultant (ι x) = 0)
    (hx' : derivAt (E := Fin (2 * (m + 1)) → ℂ) (fun x => rowResultant (ι x)) x ≠ 0) :
    IsBlowDownMap (d := 2 * (m + 1)) (range i) (extend i (fun z => poleFunction (m + 1) (κ z)) 0)
      (j x) r coeffResultant (rowSlope (fibrePolynomial μ)) {w | HasSimpleZero w} := by
  have hj := h.isChartExtension
  have hY' : ∀ x, ι x ∈ fibre (m + 1) μ := fun x => hY ▸ mem_range_self x
  have hZ' : ∀ z, κ z ∈ poleSet (m + 1) (fibrePolynomial μ) := fun z => hZ ▸ mem_range_self z
  -- the derivatives of the resultant and of the numerator of the slope
  let ρ : Slice (m + 1) →L[ℂ] Fin 2 → Fin (m + 1) → ℂ := LinearMap.toContinuousLinearMap rowCoeff
  obtain ⟨u, hu⟩ := ContinuousLinearMap.exists_ne_zero hx'
  have hα := derivAt_comp hι ((contDiff_coeffResultant.differentiable (by simp)
    (rowCoeff (ι x))).hasFDerivAt.comp (ι x) ρ.hasFDerivAt) u
  rw [show (coeffResultant ∘ rowCoeff) ∘ ι = fun x => rowResultant (ι x) from
    funext fun x => coeffResultant_rowCoeff (ι x)] at hα
  rw [hα] at hu
  rw [← coeffResultant_rowCoeff] at hx
  obtain ⟨w, hw⟩ := exists_fderiv_mul_ne hμ (hY' x) hx hu
  have h0 := eventually_hasSimpleZero hx hu
  -- the slope
  let ℓ : Slice (m + 1) →L[ℂ] ℂ := LinearMap.toContinuousLinearMap (poleFunction (m + 1))
  let c : X → ℂ := extend j (fun x => -ℓ (ι x)) 0
  have hcj : ∀ x, c (j x) = -ℓ (ι x) := hj.isOpenEmbedding.injective.extend_apply _ _
  have hc : ∀ x, ContMDiffAt 𝓘(ℝ, Fin (2 * (m + 1)) → ℂ) 𝓘(ℝ, ℂ) ∞ c (j x) := fun x =>
    hj.contMDiffAt_of_comp (by
      rw [show c ∘ j = (-ℓ) ∘ ι from funext hcj]
      exact ((-ℓ).restrictScalars ℝ).contDiff.contMDiff.comp hι.1.contMDiff x)
  have hβ : ∀ x, rowSlope (fibrePolynomial μ) (r (j x)) = coeffResultant (r (j x)) * c (j x) :=
    fun x => by
      rw [hr.apply_left, rowSlope_rowCoeff (hY' x), hcj, show blockPolynomial (ι x) 1 0 =
        -tail (ι x) 1 0 from zero_sub _, Polynomial.coeff_neg]
      rfl
  have hO : ∀ q, rowSlope (fibrePolynomial μ) (r q) ≠ 0 → q ∈ range i := fun q hq => by
    obtain ⟨x, rfl⟩ | ⟨z, rfl, -⟩ := h.exists_eq_or hY hZ q
    · obtain ⟨z, hz⟩ := h.exists_apply_eq m.succ_ne_zero hY hZ (x := x) fun hx => hq (by
        rw [hr.apply_left, rowSlope_rowCoeff (hY' x)]
        exact mul_eq_zero_of_right _ hx)
      exact ⟨z, hz.symm⟩
    · exact mem_range_self z
  have hker : ∀ v : Fin (2 * (m + 1)) → ℂ, derivAt r (j x) v = 0 → derivAt c (j x) v = 0 →
      v = 0 := fun v hv hv' => by
    have h1 := h.derivAt_left hι ((hc x).mdifferentiableAt (by simp)) (-ℓ).hasFDerivAt hcj v
    have h2 := eq_zero_of_rowCoeff_eq_zero h0.self_of_nhds (mixedDet_tail_eq_zero hι hY x v)
      ((hr.derivAt_left h hι x v).symm.trans hv) (.inr (neg_eq_zero.1 (h1.symm.trans hv')))
    exact (hι.1.isImmersion.isImmersionAt x).mfderiv_injective (by simp)
      (h2.trans (map_zero (differentialAt (d := 2 * (m + 1)) ι x)).symm)
  rw [← hr.apply_left] at hx hw h0
  exact
    { finrank_eq := by simp [Module.finrank_pi_fintype]
      contMDiff := hr.contMDiff
      contDiff_fst := contDiff_coeffResultant
      contDiff_snd := contDiff_rowSlope _
      exists_mul_ne := ⟨_, w, hw⟩
      eq_zero := hx
      mem_nhds := h0
      exists_eq := fun w hw _ => hr.exists_apply_eq hY hZ hw
      eq_of_eq := fun q q' => hr.eq_of_apply_eq h hι.1.isEmbedding.injective
        hκ.1.isEmbedding.injective hY hZ
      eq_zero_of_derivAt := fun q hq h0 v => hr.eq_zero_of_derivAt_eq_zero h hι hκ hY hZ hq h0
      mem_of_ne_zero := hO
      mul_eq := forall_mem_range.2 fun z => by
        rw [h.injective.extend_apply, hr.apply_right, poleFunction_mul_rowSlope (hZ' z)]
      exists_slope := ⟨c, range j, hj.isOpenEmbedding.isOpen_range, mem_range_self x,
        forall_mem_range.2 fun x => ⟨hc x, hβ x⟩, hker⟩ }

end IsFirstRow

end BlowDown

end SymplecticKhovanov
