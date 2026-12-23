/-
The triple product of a connection in the coordinates of a sheet.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Volume
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.ImageVolume
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.SignRegions
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.TurnIntegral

/-!
# Triple products in coordinates

The triple product of a connection is a three-form, so its integral is at most the integral in the
coordinates of a sheet, if it vanishes off the translates of a compact part of the sheet.

## Main definitions

* `FurtherProofs.PropertyP.sheetEquiv`: the coordinates.
* `FurtherProofs.PropertyP.coordinateField`: the frame in the coordinates.

## Main results

* `FurtherProofs.PropertyP.IsSheet.lintegral_tripleProduct_le`
-/

open scoped ContDiff ENNReal Manifold Quaternion Topology RealInnerProductSpace
open Set Manifold MeasureTheory Module

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.PropertyP

/-- The coordinates of a sheet. -/
def sheetEquiv : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℝ × ℂ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun y => (y 0, ⟨y 1, y 2⟩)
      invFun := fun x => WithLp.toLp 2 ![x.1, x.2.re, x.2.im]
      map_add' := fun _ _ => rfl
      map_smul' := fun c y => Prod.ext rfl (Complex.ext (by simp) (by simp))
      left_inv := fun y => by
        ext i
        fin_cases i <;> rfl
      right_inv := fun _ => rfl }

theorem sheetEquiv_apply (y : EuclideanSpace ℝ (Fin 3)) : sheetEquiv y = (y 0, ⟨y 1, y 2⟩) := rfl

/-- The standard basis in the coordinates of a sheet. -/
def coordinateBasis : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis

theorem coordinateBasis_addHaar : coordinateBasis.addHaar = volume :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).addHaar_eq_volume

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {G : Type*} [CommGroup G] [MulAction G N] {d d' : Fin 3 → G}
  {up low p : ℝ × ℂ → N} {e : Fin 3 → (x : N) → TangentSpace (𝓡 3) x} {q : G → ℍ[ℝ]}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {A : Fin 3 → N → ℍ[ℝ]}
  {s : Fin 3 → ℤˣ} {y : EuclideanSpace ℝ (Fin 3)}

/-- The fields of the frame in the coordinates of a sheet. -/
def coordinateField (p : ℝ × ℂ → N) (e : Fin 3 → (x : N) → TangentSpace (𝓡 3) x) (i : Fin 3)
    (y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  sheetEquiv.symm (sheetField (𝓡 3) p e i (sheetEquiv y))

omit [IsManifold (𝓡 3) ∞ N] in
/-- The fields represent the frame. -/
theorem IsSheet.mfderiv_coordinateField (hp : IsSheet (𝓡 3) d p) (hy : sheetEquiv y ∈ sheet)
    (i : Fin 3) : mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) p (sheetEquiv y)
      (sheetEquiv (coordinateField p e i y)) = e i (p (sheetEquiv y)) :=
  (congrArg (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) p (sheetEquiv y))
    (sheetEquiv.apply_symm_apply (sheetField (𝓡 3) p e i (sheetEquiv y)))).trans
      (hp.mfderiv_sheetField hy i)

/-- The triple product in the coordinates of a sheet. -/
theorem IsSheet.tripleProduct_eq (hp : IsSheet (𝓡 3) d p) (hA : ∀ i x, (A i x).re = 0)
    (hy : sheetEquiv y ∈ sheet) : tripleProduct A (p (sheetEquiv y)) =
      coordinateBasis.det (fun i => coordinateField p e i y) *
        ⟪formPullback he p A (sheetEquiv y) (1, 0), formPullback he p A (sheetEquiv y) (0, 1) *
          formPullback he p A (sheetEquiv y) (0, Complex.I)⟫ := by
  have h1 := inner_apply_mul coordinateBasis
    (α := (formPullback he p A (sheetEquiv y) ∘L sheetEquiv.toContinuousLinearMap).toLinearMap)
    (fun v => by
      simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, formPullback_apply,
        Fin.sum_univ_three]
      simp [hA]) fun i => coordinateField p e i y
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, coordinateField,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
    hp.formPullback_sheetField hy] at h1
  refine h1.trans (congrArg _ ?_)
  have h2 : ∀ i, sheetEquiv (coordinateBasis i) =
      (![(1, 0), (0, 1), (0, Complex.I)] : Fin 3 → ℝ × ℂ) i := fun i => by
    rw [coordinateBasis, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
      sheetEquiv_apply]
    fin_cases i <;> simp [Complex.ext_iff]
  rw [h2, h2, h2]
  rfl

/-- The fields are a basis. -/
theorem IsSheet.det_coordinateField_ne_zero (hp : IsSheet (𝓡 3) d p)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hy : sheetEquiv y ∈ sheet) :
    coordinateBasis.det (fun i => coordinateField p e i y) ≠ 0 := by
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ContinuousLinearMap.comp (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) p (sheetEquiv y))
      sheetEquiv.toContinuousLinearMap
  have h1 : ∀ i, L (coordinateField p e i y) = e i (p (sheetEquiv y)) :=
    hp.mfderiv_coordinateField hy
  have h2 : LinearIndependent ℝ fun i => L (coordinateField p e i y) := by
    rw [funext h1]
    exact he.linearIndependent (mem_univ (p (sheetEquiv y)))
  have h3 := LinearIndependent.of_comp L.toLinearMap h2
  exact ((Basis.is_basis_iff_det coordinateBasis).1 ⟨h3, h3.span_eq_top_of_card_eq_finrank
    (by simp)⟩).ne_zero

theorem IsSheet.continuousOn_coordinateField (hp : IsSheet (𝓡 3) d p)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (i : Fin 3) :
    ContinuousOn (coordinateField p e i) (sheetEquiv ⁻¹' sheet) :=
  sheetEquiv.symm.continuous.comp_continuousOn ((hp.contDiffOn_sheetField he i).continuousOn.comp
    sheetEquiv.continuous.continuousOn fun _ h => h)

theorem sheetEquiv_mem_sheet (hy : y ∈ turnBox) : sheetEquiv y ∈ sheet := fun m _ => by
  have h1 : y 1 ∈ Icc (3 / 8 : ℝ) (5 / 8) := hy 1
  exact Or.inl (lt_abs_sub_intCast (r := y 1) ⟨by linarith [h1.1], by linarith [h1.2]⟩ m)

variable [CompactSpace N] [MeasurableSpace N] [BorelSpace N] [Fintype G]

/-- **The integral of the triple product** in the coordinates of a sheet. -/
theorem IsSheet.lintegral_tripleProduct_le (hp : IsSheet (𝓡 3) d p) (ht : IsTwist e q)
    (hA : IsConnection (𝓡 3) q A) {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsCompact K)
    (hKs : ∀ y ∈ K, sheetEquiv y ∈ sheet)
    (h0 : ∀ z, tripleProduct A z ≠ 0 → ∃ (γ : G), ∃ y ∈ K, γ • p (sheetEquiv y) = z) :
    ∫⁻ z, ENNReal.ofReal |tripleProduct A z| ∂frameVolume e ≤ Fintype.card G *
      ∫⁻ y in K, ENNReal.ofReal |⟪formPullback he p A (sheetEquiv y) (1, 0),
        formPullback he p A (sheetEquiv y) (0, 1) *
          formPullback he p A (sheetEquiv y) (0, Complex.I)⟫| := by
  set S : Set N := (p ∘ sheetEquiv) '' K
  set φ : N → ℝ≥0∞ := fun z => ENNReal.ofReal |tripleProduct A z|
  have h1 : (⋃ γ : G, (fun z => γ • z) '' S).indicator φ = φ := by
    refine indicator_eq_self.2 fun z hz => ?_
    obtain ⟨γ, y, hy, h2⟩ := h0 z fun h => hz (by simp [φ, h])
    exact mem_iUnion.2 ⟨γ, p (sheetEquiv y), ⟨y, hy, rfl⟩, h2⟩
  have h2 : ∀ γ : G, ∫⁻ z in (fun z => γ • z) '' S, φ z ∂frameVolume e =
      ∫⁻ z in S, φ z ∂frameVolume e := fun γ => by
    rw [← (ht.measurePreserving γ).setLIntegral_comp_emb (ht.homeomorph γ).measurableEmbedding]
    simp only [φ, tripleProduct_smul ht hA]
  have h3 := setLIntegral_image_le (I := 𝓡 3) (c := p ∘ sheetEquiv) (e := e)
    (v := coordinateField p e) coordinateBasis (isOpen_sheet.preimage sheetEquiv.continuous)
    (fun y hy => IsLocalDiffeomorphAt.comp (𝓡 3) N
      (sheetEquiv.toDiffeomorph.isLocalDiffeomorph y) (hp.isLocalDiffeomorphAt _ hy))
    (fun i => hp.continuousOn_coordinateField he i) (fun y hy i => ?_) hK hKs φ
  · rw [coordinateBasis_addHaar] at h3
    calc ∫⁻ z, φ z ∂frameVolume e
        ≤ ∫⁻ z in ⋃ γ : G, (fun z => γ • z) '' S, φ z ∂frameVolume e := by
          conv_lhs => rw [← h1]
          exact lintegral_indicator_le _ _
      _ ≤ ∑' γ : G, ∫⁻ z in (fun z => γ • z) '' S, φ z ∂frameVolume e := lintegral_iUnion_le _ _
      _ = Fintype.card G * ∫⁻ z in S, φ z ∂frameVolume e := by
          simp [tsum_fintype, h2]
      _ ≤ _ := mul_le_mul_right (h3.trans_eq (setLIntegral_congr_fun hK.measurableSet
          fun y hy => ?_)) _
    have h4 := hp.det_coordinateField_ne_zero he (hKs y hy)
    have h5 : ENNReal.ofReal |coordinateBasis.det fun i => coordinateField p e i y| ≠ 0 := by
      rwa [ne_eq, ENNReal.ofReal_eq_zero, not_le, abs_pos]
    simp only [φ, Function.comp_apply, hp.tripleProduct_eq (he := he) (fun i => (hA i).2.1)
      (hKs y hy), abs_mul]
    rw [ENNReal.ofReal_mul (abs_nonneg _), ← mul_assoc,
      ENNReal.inv_mul_cancel h5 ENNReal.ofReal_ne_top, one_mul]
  · have h4 := mfderiv_comp y ((hp.isLocalDiffeomorphAt _ hy).mdifferentiableAt (by simp))
      sheetEquiv.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv, ContinuousLinearEquiv.fderiv] at h4
    exact (DFunLike.congr_fun h4 _).trans (hp.mfderiv_coordinateField hy i)

end FurtherProofs.PropertyP
