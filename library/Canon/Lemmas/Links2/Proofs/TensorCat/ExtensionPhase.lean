import Canon.Lemmas.ModularExtension.Minimal.Torsor
import Canon.Lemmas.TensorCat.CyclotomicEmbedding
import Canon.Lemmas.TensorCat.FPdimNat
import Canon.Lemmas.TensorCat.FPGauss.PositiveTwist
import Canon.Lemmas.TensorCat.GaussSumPositive
import Canon.Lemmas.TensorCat.GlobalDimRibbon
import Canon.Lemmas.TensorCat.ModularityCriterion
import Canon.Lemmas.TensorCat.PremodularData
import Canon.TensorCat.MultiplicativeCentralCharge

/-!
# The phase of a minimal extension and the central charge

`TensorCat.MinimalMext.phase` sends the class of a minimal non-degenerate extension to the phase of
its Frobenius–Perron Gauss sum, for which no ribbon structure is needed.
`TensorCat.multiplicativeCentralCharge` is the central charge `ξ` of a ribbon structure. For each
ribbon structure `θ` on the extension there is exactly one simple object `Y` whose column of the
S-matrix is proportional to the Frobenius–Perron dimensions, and the phase is `θ_Y / ξ`. So it is
`1 / ξ` exactly when `θ_Y = 1`, and this is the case when all dimensions are positive, for which `Y`
is the unit object.

## Main results

* `Published2.Links.ExtensionPhase.existsUnique_sMatrix_eq`: the simple object `Y`.
* `Published2.Links.ExtensionPhase.phase_mk_eq_mul`: the phase is `θ_Y / ξ`.
* `Published2.Links.ExtensionPhase.phase_mk_eq_inv_iff`: when it is `1 / ξ`.
* `Published2.Links.ExtensionPhase.phase_mk_eq_inv`: it is `1 / ξ` for positive dimensions.
-/

open CategoryTheory hiding SimpleClass
open MonoidalCategory TensorCat Matrix

namespace Published2.Links.ExtensionPhase

universe v u

section Column

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- In a modular category over `ℂ` exactly one column of the S-matrix is proportional to the
Frobenius–Perron dimensions of the simple objects. -/
theorem existsUnique_sMatrix_eq (h : IsModular ℂ θ) : ∃! y : SimpleClass C,
    ∀ x : SimpleClass C,
      sMatrix ℂ θ x y = ((FPdim x.out : ℝ) : ℂ) * ribbonScalarDim ℂ θ y.out := by
  classical
  have := h.1.1
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian ℂ C
  have := Fintype.ofFinite (SimpleClass C)
  have hp := h.1.2.isPremodularData ℂ
  have hdet := h.isUnit_det_sMatrix ℂ
  obtain ⟨y, hy⟩ := ModularData.exists_eq_S_div_of_mul_eq_sum hdet hp.hdual hp.hfrob hp.hcomm
    hp.hS hp.hd (ψ := fun x => ((FPdim x.out : ℝ) : ℂ))
    (fun x z => by
      exact_mod_cast congrArg (fun r : ℝ => (r : ℂ)) (FrobeniusPerron.FPdim_out_mul_out ℂ x z))
    (fun h0 => by
      have h1 := FrobeniusPerron.one_le_FPdim (k := ℂ) (SimpleClass.unit ℂ C).out
        (Simple.not_isZero _)
      have h2 := Complex.ofReal_eq_zero.1 (congrFun h0 (SimpleClass.unit ℂ C))
      linarith)
  have hcol : ∀ x : SimpleClass C,
      sMatrix ℂ θ x y = ((FPdim x.out : ℝ) : ℂ) * ribbonScalarDim ℂ θ y.out := fun x => by
    rw [hy x, div_mul_cancel₀ _ (hp.hd y), hp.hsymm]
  refine ⟨y, hcol, fun y' hy' => ?_⟩
  by_contra hne
  have h0 : sMatrix ℂ θ *ᵥ (Pi.single y (ribbonScalarDim ℂ θ y'.out) -
      Pi.single y' (ribbonScalarDim ℂ θ y.out)) = 0 := by
    ext x
    simp only [Matrix.mulVec_sub, Matrix.mulVec_single, Pi.sub_apply, Pi.smul_apply,
      Matrix.col_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, Pi.zero_apply]
    rw [hcol, hy']
    ring
  have h1 := congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdet.ne_zero h0) y
  simp [Ne.symm hne] at h1
  exact hp.hd y' h1

/-- In a modular category over `ℂ` the Frobenius–Perron Gauss sum is the Gauss sum `τ⁻` times the
twist of the simple object whose column of the S-matrix is proportional to the Frobenius–Perron
dimensions. -/
theorem fpGaussSum_eq (h : IsModular ℂ θ) {y : SimpleClass C}
    (hy : ∀ x : SimpleClass C,
      sMatrix ℂ θ x y = ((FPdim x.out : ℝ) : ℂ) * ribbonScalarDim ℂ θ y.out) :
    fpGaussSum C = twistScalar ℂ θ y.out * gaussSum ℂ θ (-1) := by
  classical
  have := h.1.1
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian ℂ C
  have := Fintype.ofFinite (SimpleClass C)
  have hp := h.1.2.isPremodularData ℂ
  have key := h.sum_inv_twistScalar_mul_ribbonScalarDim_mul_sMatrix y
  refine mul_left_cancel₀ (hp.hd y) ?_
  rw [← mul_assoc, ← key, fpGaussSum, finsum_eq_sum_of_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hk : endScalar ℂ (kinkTrace x.out (x.outᘁ : C) (𝟙 x.out)) =
      endScalar ℂ (quantumTraceB (drinfeldMorphism x.out)) := by
    rw [← quantumTraceB_comp_drinfeldMorphism, Category.id_comp]
  rw [hk, hy x, ribbonScalarDim_eq_twistScalar_mul ℂ θ (X := x.out)
    (IsLocallyFinite.bijective_algebraMap_end ℂ x.out),
    inv_mul_cancel_left₀ (twistScalar_out_ne_zero ℂ θ x)]
  ring

end Column

/-- The central charge for the inclusion of the cyclotomic numbers in `ℂ`. -/
theorem multiplicativeCentralCharge_subtype {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
    (h : IsPremodular ℂ θ) : multiplicativeCentralCharge (maxCyclotomic ℂ).subtype θ =
      centralCharge (RingHom.id ℂ) θ := by
  have := h.1
  rw [multiplicativeCentralCharge, dif_pos ⟨h, h.gaussSum_mem_maxCyclotomic ℂ 1,
    globalDim_mem_maxCyclotomic ℂ C⟩, centralCharge_eq, ← h.2.globalDim_eq_premodularDim ℂ]
  rfl

section Phase

variable {C : Type u} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [IsFusion ℂ C] {θ : 𝟭 C ≅ 𝟭 C}

/-- The phase of the Frobenius–Perron Gauss sum of a modular category over `ℂ` is the inverse of the
central charge times the twist of the simple object whose column of the S-matrix is proportional to
the Frobenius–Perron dimensions. -/
theorem gaussPhase_eq_mul (h : IsModular ℂ θ) {y : SimpleClass C}
    (hy : ∀ x : SimpleClass C,
      sMatrix ℂ θ x y = ((FPdim x.out : ℝ) : ℂ) * ribbonScalarDim ℂ θ y.out) :
    gaussPhase C = twistScalar ℂ θ y.out *
      (multiplicativeCentralCharge (maxCyclotomic ℂ).subtype θ)⁻¹ := by
  rw [multiplicativeCentralCharge_subtype h.1]
  obtain ⟨r, hr, hD, hξ⟩ := h.1.centralCharge_mul_sqrt (RingHom.id ℂ)
  rw [RingHom.id_apply] at hD hξ
  have hξ1 : ‖centralCharge (RingHom.id ℂ) θ‖ = 1 :=
    (h.isOfFinOrder_centralCharge_map (RingHom.id ℂ)).norm_eq_one
  have ht1 : ‖twistScalar ℂ θ y.out‖ = 1 := (h.1.isOfFinOrder_twistScalar ℂ y).norm_eq_one
  have hs := Real.sqrt_pos.2 hr
  have hs0 : ((Real.sqrt r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  have hξ0 : centralCharge (RingHom.id ℂ) θ ≠ 0 := fun h0 => by simp [h0] at hξ1
  have hτ : gaussSum ℂ θ (-1) = (Real.sqrt r : ℝ) * (centralCharge (RingHom.id ℂ) θ)⁻¹ := by
    have hprod := h.gaussSum_mul_gaussSum ℂ
    rw [hD, ← hξ] at hprod
    have hr2 : ((r : ℝ) : ℂ) = (Real.sqrt r : ℝ) * (Real.sqrt r : ℝ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hr.le]
    rw [hr2] at hprod
    field_simp
    refine mul_left_cancel₀ hs0 ?_
    linear_combination hprod
  rw [gaussPhase_eq, fpGaussSum_eq h hy, hτ, norm_mul, norm_mul, norm_inv, hξ1, ht1,
    Complex.norm_real, Real.norm_of_nonneg hs.le, inv_one, mul_one, one_mul]
  field_simp

end Phase

section Extension

variable {C : Type u} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] (E : MinimalExtension C) [RightRigidCategory E.carrier]
  {θ : 𝟭 E.carrier ≅ 𝟭 E.carrier}

/-- A minimal non-degenerate extension is modular for each of its ribbon structures. -/
theorem isModular_carrier (hθ : IsRibbon θ) : IsModular ℂ θ := by
  have h : IsPremodular ℂ θ := ⟨inferInstance, hθ⟩
  obtain ⟨r, hr, hD⟩ := h.exists_pos_map_premodularDim (RingHom.id ℂ)
  refine (isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter ℂ θ h fun X _ =>
    IsLocallyFinite.bijective_algebraMap_end ℂ X).2
      ⟨?_, E.isMinimalExtension.hasTrivialMugerCenter⟩
  rw [show premodularDim ℂ θ = (r : ℂ) from hD]
  exact Complex.ofReal_ne_zero.2 hr.ne'

/-- Let `θ` be a ribbon structure on a minimal non-degenerate extension, and let `y` be the class of
simple objects whose column of the S-matrix is proportional to the Frobenius–Perron dimensions. The
phase of the class of the extension is the twist of `y` divided by the central charge of `θ`. -/
theorem phase_mk_eq_mul (hθ : IsRibbon θ) {y : SimpleClass E.carrier}
    (hy : ∀ x : SimpleClass E.carrier,
      sMatrix ℂ θ x y = ((FPdim x.out : ℝ) : ℂ) * ribbonScalarDim ℂ θ y.out) :
    (MinimalMext.mk E).phase = twistScalar ℂ θ y.out *
      (multiplicativeCentralCharge (maxCyclotomic ℂ).subtype θ)⁻¹ :=
  gaussPhase_eq_mul (isModular_carrier E hθ) hy

/-- The phase of the class of a minimal non-degenerate extension is the inverse of the central
charge of a ribbon structure exactly when the twist is trivial on the simple object whose column of
the S-matrix is proportional to the Frobenius–Perron dimensions. -/
theorem phase_mk_eq_inv_iff (hθ : IsRibbon θ) {y : SimpleClass E.carrier}
    (hy : ∀ x : SimpleClass E.carrier,
      sMatrix ℂ θ x y = ((FPdim x.out : ℝ) : ℂ) * ribbonScalarDim ℂ θ y.out) :
    (MinimalMext.mk E).phase = (multiplicativeCentralCharge (maxCyclotomic ℂ).subtype θ)⁻¹ ↔
      twistScalar ℂ θ y.out = 1 := by
  have h := isModular_carrier E hθ
  have h1 : ‖centralCharge (RingHom.id ℂ) θ‖ = 1 :=
    (h.isOfFinOrder_centralCharge_map (RingHom.id ℂ)).norm_eq_one
  have h0 : centralCharge (RingHom.id ℂ) θ ≠ 0 := fun h0 => by simp [h0] at h1
  rw [phase_mk_eq_mul E hθ hy, multiplicativeCentralCharge_subtype h.1,
    mul_eq_right₀ (inv_ne_zero h0)]

/-- If a ribbon structure gives all simple objects of a minimal non-degenerate extension positive
dimensions, then the phase of the class of the extension is the inverse of the central charge. -/
theorem phase_mk_eq_inv (hθ : IsPositiveTwist (RingHom.id ℂ) θ) :
    (MinimalMext.mk E).phase = (multiplicativeCentralCharge (maxCyclotomic ℂ).subtype θ)⁻¹ := by
  have h1 := hθ.1.2.1.twistScalar_unit_out ℂ
  rw [phase_mk_eq_mul E hθ.1.2 (y := SimpleClass.unit ℂ E.carrier) fun x => ?_, h1, one_mul]
  rw [sMatrix_unit_right ℂ θ x, ribbonScalarDim_unit_out ℂ θ hθ.1.2.1, mul_one]
  exact hθ.map_ribbonScalarDim_eq_FPdim x

end Extension

end Published2.Links.ExtensionPhase
