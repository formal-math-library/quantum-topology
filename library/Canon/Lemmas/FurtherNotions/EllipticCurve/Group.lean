import Canon.Lemmas.FurtherNotions.EllipticCurve.Sum

/-!
# The group law of an elliptic curve over a reduced noetherian ring

The identities of a group scheme can be checked at field-valued points, because the powers of an
elliptic curve over a reduced noetherian ring are reduced.

## Main definitions

* `FurtherNotions.WeierstrassScheme.zeroSection`: the zero section of a Weierstrass curve.
* `FurtherNotions.WeierstrassScheme.grpObj`: the group scheme.
-/

open CategoryTheory hiding Projective
open Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open WeierstrassCurve (Projective)
open WeierstrassCurve.Projective

universe u

noncomputable section

namespace FurtherNotions.WeierstrassScheme

variable {R : Type u} [CommRing R] (W : Projective R)

theorem exists_zeroSection : ∃ p : Spec (.of R) ⟶ scheme W, HasCoord W p ![0, 1, 0] :=
  exists_hasCoord (i := 0) equation_zero isUnit_one

/-- The zero section `(0 : 1 : 0)` of a Weierstrass curve. -/
def zeroSection : 𝟙_ (Over (Spec (.of R))) ⟶ curve W :=
  Over.homMk (exists_zeroSection W).choose
    ((exists_zeroSection W).choose_spec.comp_structureMap.trans (Spec.map_id (.of R)))

theorem hasCoord_zeroSection : HasCoord W (zeroSection W).left ![0, 1, 0] :=
  (exists_zeroSection W).choose_spec

theorem toPoint_zeroSection [W.IsElliptic] {K : Type u} [Field K] [Algebra R K]
    (t : specOver R K ⟶ 𝟙_ (Over (Spec (.of R)))) : toPoint (t ≫ zeroSection W) = 0 := by
  have h : t.left = Spec.map (CommRingCat.ofHom (Algebra.ofId R K).toRingHom) :=
    (Category.comp_id t.left).symm.trans (Over.w t)
  ext1
  refine (toPoint_point_eq_iff _ _).2 ?_
  have := (hasCoord_zeroSection W).map (Algebra.ofId R K)
  rw [← h, comp_fin3, map_zero, map_one] at this
  exact this

section Reduced

theorem isLocallyNoetherian_tensor (T : Over (Spec (.of R))) [IsLocallyNoetherian T.left] :
    IsLocallyNoetherian (curve W ⊗ T).left :=
  LocallyOfFiniteType.isLocallyNoetherian (pullback.snd (structureMap W) T.hom)

variable [W.IsElliptic]

theorem isReduced_tensor (T : Over (Spec (.of R))) [IsReduced T.left] [IsLocallyNoetherian T.left] :
    IsReduced (curve W ⊗ T).left :=
  inferInstanceAs (IsReduced (pullback (structureMap W) T.hom))

/-- Morphisms to an elliptic curve from a reduced scheme are determined by Mathlib's points. -/
theorem hom_ext_of_toPoint {T : Over (Spec (.of R))} [IsReduced T.left] {f g : T ⟶ curve W}
    (h : ∀ (K : Type u) [Field K] [Algebra R K] (t : specOver R K ⟶ T),
      toPoint (t ≫ f) = toPoint (t ≫ g)) : f = g :=
  have : IsSeparated (curve W).hom := inferInstanceAs (IsSeparated (structureMap W))
  hom_ext_of_field fun K _ _ t => toPoint_injective (h K t)

variable [IsNoetherianRing R] [_root_.IsReduced R]

instance : IsReduced (curve W).left :=
  GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian (structureMap W)

instance : IsLocallyNoetherian (curve W).left :=
  LocallyOfFiniteType.isLocallyNoetherian (structureMap W)

instance : IsReduced (curve W ⊗ curve W).left := isReduced_tensor W _

instance : IsReduced (curve W ⊗ (curve W ⊗ curve W)).left :=
  have := isLocallyNoetherian_tensor W (curve W)
  isReduced_tensor W _

/-- The addition of an elliptic curve over a reduced noetherian ring. -/
def add : curve W ⊗ curve W ⟶ curve W := (exists_hom_add (fst _ _) (snd _ _)).choose

theorem toPoint_add {K : Type u} [Field K] [Algebra R K] (a : specOver R K ⟶ curve W ⊗ curve W) :
    toPoint (a ≫ add W) = toPoint (a ≫ fst _ _) + toPoint (a ≫ snd _ _) :=
  (exists_hom_add (fst (curve W) (curve W)) (snd _ _)).choose_spec K a

/-- The inverse of an elliptic curve over a reduced noetherian ring. -/
def neg : curve W ⟶ curve W := (exists_hom_neg (𝟙 (curve W))).choose

theorem toPoint_neg {K : Type u} [Field K] [Algebra R K] (a : specOver R K ⟶ curve W) :
    toPoint (a ≫ neg W) = -toPoint a := by
  refine ((exists_hom_neg (𝟙 (curve W))).choose_spec K a).trans ?_
  rw [Category.comp_id]

/-- An elliptic curve over a reduced noetherian ring is a group scheme. -/
@[instance_reducible]
def grpObj : GrpObj (curve W) where
  one := zeroSection W
  mul := add W
  one_mul := by
    rw [← cancel_epi (λ_ (curve W)).inv]
    refine hom_ext_of_toPoint W fun K _ _ t => ?_
    rw [← Category.assoc, ← Category.assoc, toPoint_add]
    simp only [Category.assoc, whiskerRight_fst, whiskerRight_snd, leftUnitor_inv_fst_assoc,
      leftUnitor_inv_snd, Iso.inv_hom_id]
    rw [← Category.assoc, toPoint_zeroSection, zero_add]
  mul_one := by
    rw [← cancel_epi (ρ_ (curve W)).inv]
    refine hom_ext_of_toPoint W fun K _ _ t => ?_
    rw [← Category.assoc, ← Category.assoc, toPoint_add]
    simp only [Category.assoc, whiskerLeft_fst, whiskerLeft_snd, rightUnitor_inv_fst,
      rightUnitor_inv_snd_assoc, Iso.inv_hom_id]
    rw [← Category.assoc _ _ (zeroSection W), toPoint_zeroSection, add_zero]
  mul_assoc := by
    rw [← cancel_epi (α_ (curve W) (curve W) (curve W)).inv]
    refine hom_ext_of_toPoint W fun K _ _ t => ?_
    simp only [Iso.inv_hom_id_assoc]
    simp only [← Category.assoc, toPoint_add]
    simp only [Category.assoc, whiskerRight_fst, whiskerRight_snd, whiskerLeft_fst, whiskerLeft_snd]
    simp only [← Category.assoc, toPoint_add]
    simp only [Category.assoc, associator_inv_fst_fst, associator_inv_fst_snd, associator_inv_snd]
    rw [add_assoc]
  inv := neg W
  left_inv := by
    refine hom_ext_of_toPoint W fun K _ _ t => ?_
    rw [← Category.assoc, toPoint_add, Category.assoc, Category.assoc, lift_fst, lift_snd,
      toPoint_neg, Category.comp_id, neg_add_cancel, ← Category.assoc, toPoint_zeroSection]
  right_inv := by
    refine hom_ext_of_toPoint W fun K _ _ t => ?_
    rw [← Category.assoc, toPoint_add, Category.assoc, Category.assoc, lift_fst, lift_snd,
      toPoint_neg, Category.comp_id, add_neg_cancel, ← Category.assoc, toPoint_zeroSection]

end Reduced

end FurtherNotions.WeierstrassScheme
