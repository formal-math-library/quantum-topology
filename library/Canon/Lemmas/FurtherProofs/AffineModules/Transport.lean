/-
Chevalley generators and affine data carried along an isomorphism of Lie algebras.
-/
import Canon.Lemmas.FurtherProofs.AffineModules.Datum

/-!
# Transport of affine data

An isomorphism of Lie algebras carries Chevalley generators, root vectors of the highest root and
the invariant form of one to those of the other.

## Main definitions

* `LieAlgebra.AffineDatum.mapBasis`: the images of Chevalley generators.
* `LieAlgebra.AffineDatum.map`: the images of affine data.

## Main results

* `LieAlgebra.AffineDatum.isSimple_of_lieEquiv`: simplicity passes along isomorphisms.
-/

noncomputable section

open Set

namespace LieAlgebra.AffineDatum

variable {ι : Type*} [Fintype ι] {g g' : Type*} [LieRing g] [LieAlgebra ℂ g] [LieRing g']
  [LieAlgebra ℂ g']

/-- Simplicity passes along isomorphisms of Lie algebras. -/
theorem isSimple_of_lieEquiv (h : IsSimple ℂ g) (η : g ≃ₗ⁅ℂ⁆ g') : IsSimple ℂ g' where
  eq_bot_or_eq_top I := by
    have key (y : g') : y ∈ I ↔ η.symm y ∈ I.comap η.toLieHom := by simp
    refine (h.eq_bot_or_eq_top (I.comap η.toLieHom)).imp (fun hI => ?_) fun hI => ?_
    · ext y
      simp [key, hI]
    · ext y
      simp [key, hI]
  non_abelian hL := h.non_abelian (η.injective.isLieAbelian hL)

/-- The images of Chevalley generators under an isomorphism. -/
@[simps]
def mapBasis {H : LieSubalgebra ℂ g} (b : LieAlgebra.Basis ι H) (η : g ≃ₗ⁅ℂ⁆ g') :
    LieAlgebra.Basis ι (H.map η.toLieHom) where
  A := b.A
  h i := η (b.h i)
  e i := η (b.e i)
  f i := η (b.f i)
  cartan_eq_lieSpan := by
    conv_lhs => rw [b.cartan_eq_lieSpan]
    rw [LieSubalgebra.map_lieSpan, ← range_comp]
    rfl
  span_ef := by
    have h := congrArg (LieSubalgebra.map η.toLieHom) b.span_ef
    rw [LieSubalgebra.map_lieSpan, image_union, ← range_comp, ← range_comp] at h
    refine h.trans (eq_top_iff.2 fun y _ => ?_)
    exact ⟨η.symm y, trivial, η.apply_symm_apply y⟩
  linInd := b.linInd.map' η.toLinearEquiv.toLinearMap η.toLinearEquiv.ker
  nondegen := b.nondegen
  sl2 i :=
    { h_ne_zero := fun h => (b.sl2 i).h_ne_zero (η.injective (h.trans (map_zero η).symm))
      lie_e_f := by rw [← LieEquiv.map_lie, (b.sl2 i).lie_e_f]
      lie_h_e_nsmul := by rw [← LieEquiv.map_lie, (b.sl2 i).lie_h_e_nsmul, map_nsmul]
      lie_h_f_nsmul := by rw [← LieEquiv.map_lie, (b.sl2 i).lie_h_f_nsmul, map_neg, map_nsmul] }
  lie_h_h i j := by rw [← LieEquiv.map_lie, b.lie_h_h, map_zero]
  lie_h_e i j := by rw [← LieEquiv.map_lie, b.lie_h_e, map_zsmul]
  lie_h_f i j := by rw [← LieEquiv.map_lie, b.lie_h_f, map_zsmul]
  lie_e_f_ne i j hij := by rw [← LieEquiv.map_lie, b.lie_e_f_ne i j hij, map_zero]

/-- The images of affine data under an isomorphism. -/
@[simps cartan gen form comark mark]
def map (D : AffineDatum ι g) (η : g ≃ₗ⁅ℂ⁆ g') : AffineDatum ι g' where
  cartan := D.cartan.map η.toLieHom
  gen := mapBasis D.gen η
  form := D.form.compl₁₂ η.symm.toLinearEquiv.toLinearMap η.symm.toLinearEquiv.toLinearMap
  form_inv x y z := by
    have h := D.form_inv (η.symm x) (η.symm y) (η.symm z)
    rw [← LieEquiv.map_lie, ← LieEquiv.map_lie] at h
    exact h
  form_symm := ⟨fun x y => D.form_symm.eq (η.symm x) (η.symm y)⟩
  E := η D.E
  F := η D.F
  form_E_F := by
    have h := D.form_E_F
    rw [← η.symm_apply_apply D.E, ← η.symm_apply_apply D.F] at h
    exact h
  e_lie_E i := by rw [mapBasis_e, ← LieEquiv.map_lie, D.e_lie_E, map_zero]
  f_lie_F i := by rw [mapBasis_f, ← LieEquiv.map_lie, D.f_lie_F, map_zero]
  comark := D.comark
  E_lie_F := by
    rw [← LieEquiv.map_lie, D.E_lie_F, map_sum]
    exact Finset.sum_congr rfl fun i _ => map_nsmul η _ _
  mark := D.mark
  h_lie_E i := by rw [mapBasis_h, ← LieEquiv.map_lie, D.h_lie_E, map_zsmul]
  h_lie_F i := by rw [mapBasis_h, ← LieEquiv.map_lie, D.h_lie_F, map_neg, map_zsmul]
  sum_comark_mul_mark := D.sum_comark_mul_mark
  ratio := D.ratio
  ratio_pos := D.ratio_pos
  form_e_f i := by
    have h := D.form_e_f i
    rw [← η.symm_apply_apply (D.gen.e i), ← η.symm_apply_apply (D.gen.f i)] at h
    exact h

/-- The invariant form of the images. -/
theorem map_form_apply (D : AffineDatum ι g) (η : g ≃ₗ⁅ℂ⁆ g') (x y : g) :
    (D.map η).form (η x) (η y) = D.form x y := by
  show D.form (η.symm (η x)) (η.symm (η y)) = _
  rw [η.symm_apply_apply, η.symm_apply_apply]

end LieAlgebra.AffineDatum
