/-
Self-braidings of the two kinds of central bimodule endofunctor of a bimodule category.
-/
import Canon.TensorCat.BimoduleCentreFactors
import Canon.TensorCat.DrinfeldCenterCat

/-!
# Self-braidings of the two centre factors

For a finite bimodule category `M`, the central endofunctor `z ⊙ₗ -`, in the centre of
`oppositeEndCat M`, has the self-braiding of `z` when that is a scalar; `- ⊙ᵣ w` has the inverse
scalar. The same holds after tensoring with the image of the other unit, and
`DrinfeldCenter.toMonoidalOpposite` inverts the scalar.
-/

noncomputable section

namespace FurtherTheory.CentrePairBraiding

open CategoryTheory CategoryTheory.Limits MonoidalCategory Functor.LaxMonoidal
open TensorCat TensorCat.FinBimodCat

universe w v u

/-- A scalar self-braiding is inherited along an isomorphism. -/
theorem braiding_self_of_iso {k : Type w} [CommRing k] {B : Type u} [Category.{v} B]
    [Preadditive B] [Linear k B] [MonoidalCategory B] [BraidedCategory B] {X L : B} (e : X ≅ L)
    {q : k} (h : (β_ L L).hom = q • 𝟙 (L ⊗ L)) : (β_ X X).hom = q • 𝟙 (X ⊗ X) := by
  rw [← cancel_mono (e.hom ⊗ₘ e.hom), ← BraidedCategory.braiding_naturality, h]
  simp

/-- Equal scalar multiples of the identity of a nonzero object have equal scalars. -/
theorem eq_of_smul_id_eq {k : Type w} [Field k] {B : Type u} [Category.{v} B] [Preadditive B]
    [Linear k B] {X : B} (hX : 𝟙 X ≠ 0) {r s : k} (h : r • 𝟙 X = s • 𝟙 X) : r = s := by
  have h0 : (r - s) • 𝟙 X = 0 := by rw [sub_smul, h, sub_self]
  exact sub_eq_zero.1 ((smul_eq_zero.1 h0).resolve_right hX)

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, v, u} k} (M : FinBimodCat k C D)

/-- The left factor is linear on morphisms. -/
theorem leftCentreFunctor_map_smul {z z' : DrinfeldCenter C.carrier} (r : k) (f : z ⟶ z') :
    M.leftCentreFunctor.map (r • f) = r • M.leftCentreFunctor.map f :=
  DrinfeldCenter.hom_ext (BimoduleFunctor.hom_ext (by
    ext m
    have := (M.leftAction_bilinear.2 m).2.1
    exact ((MonoidalLeftAction.curriedAction C.carrier M.carrier).flip.obj m).map_smul r f.f))

/-- The right factor is linear on morphisms. -/
theorem rightCentreFunctor_map_smul {w w' : DrinfeldCenter D.carrier} (r : k) (f : w ⟶ w') :
    M.rightCentreFunctor.map (r • f) = r • M.rightCentreFunctor.map f :=
  DrinfeldCenter.hom_ext (BimoduleFunctor.hom_ext (by
    ext m
    have := (M.rightAction_bilinear.2 m).2.1
    exact ((MonoidalRightAction.curriedAction D.carrier M.carrier).flip.obj m).map_smul r f.f))

/-- The left factor keeps a scalar self-braiding. -/
theorem selfBraiding_leftCentreFunctor (a : DrinfeldCenter C.carrier) (q : k)
    (h : (β_ a a).hom = q • 𝟙 (a ⊗ a)) :
    (β_ (M.leftCentreFunctor.obj a) (M.leftCentreFunctor.obj a)).hom =
      q • 𝟙 (M.leftCentreFunctor.obj a ⊗ M.leftCentreFunctor.obj a) := by
  have h1 : μ M.leftCentreFunctor a a ≫ M.leftCentreFunctor.map (β_ a a).hom =
      (β_ (M.leftCentreFunctor.obj a) (M.leftCentreFunctor.obj a)).hom ≫
        μ M.leftCentreFunctor a a :=
    letI := M.leftCentreBraided
    Functor.LaxBraided.braided (F := M.leftCentre) a a
  rw [h, leftCentreFunctor_map_smul, CategoryTheory.Functor.map_id] at h1
  rw [← cancel_mono (μ M.leftCentreFunctor a a), ← h1]
  simp

/-- The right factor inverts a scalar self-braiding. -/
theorem selfBraiding_rightCentreFunctor (b : DrinfeldCenter D.carrier) (q : kˣ)
    (h : (β_ b b).hom = (q : k) • 𝟙 (b ⊗ b)) :
    (β_ (M.rightCentreFunctor.obj b) (M.rightCentreFunctor.obj b)).hom =
      ((q⁻¹ : kˣ) : k) • 𝟙 (M.rightCentreFunctor.obj b ⊗ M.rightCentreFunctor.obj b) := by
  have h1 : μ M.rightCentreFunctor b b ≫ M.rightCentreFunctor.map (β_ b b).inv =
      (β_ (M.rightCentreFunctor.obj b) (M.rightCentreFunctor.obj b)).hom ≫
        μ M.rightCentreFunctor b b :=
    letI : BraidedCategory (Center D.carrier) := reverseBraiding (Center D.carrier)
    letI := M.rightCentreBraided
    Functor.LaxBraided.braided (F := M.rightCentre) b b
  have hb : (β_ b b).inv = ((q⁻¹ : kˣ) : k) • 𝟙 (b ⊗ b) := by
    rw [← cancel_epi (β_ b b).hom, Iso.hom_inv_id, h, Linear.smul_comp, Category.id_comp,
      smul_smul, Units.mul_inv, one_smul]
  rw [hb, rightCentreFunctor_map_smul, CategoryTheory.Functor.map_id] at h1
  rw [← cancel_mono (μ M.rightCentreFunctor b b), ← h1]
  simp

/-- Tensoring with the image of the unit of the right centre changes nothing. -/
def leftPairIso (a : DrinfeldCenter C.carrier) :
    M.leftCentreFunctor.obj a ⊗ M.rightCentreFunctor.obj (𝟙_ _) ≅ M.leftCentreFunctor.obj a :=
  whiskerLeftIso _ (Functor.Monoidal.εIso M.rightCentreFunctor).symm ≪≫ ρ_ _

/-- Tensoring with the image of the unit of the left centre changes nothing. -/
def rightPairIso (b : DrinfeldCenter D.carrier) :
    M.leftCentreFunctor.obj (𝟙_ _) ⊗ M.rightCentreFunctor.obj b ≅ M.rightCentreFunctor.obj b :=
  whiskerRightIso (Functor.Monoidal.εIso M.leftCentreFunctor).symm _ ≪≫ λ_ _

/-- `toMonoidalOpposite` inverts a scalar self-braiding in the centre of the endofunctors. -/
theorem selfBraiding_toMonoidalOpposite (X : DrinfeldCenter M.oppositeEndCat) (q : kˣ)
    (h : (β_ X X).hom = (q : k) • 𝟙 (X ⊗ X)) :
    letI Y : DrinfeldCenter M.endCat :=
      (DrinfeldCenter.toMonoidalOpposite M.oppositeEndCat).obj X
    (β_ Y Y).hom = ((q⁻¹ : kˣ) : k) • 𝟙 (Y ⊗ Y) := by
  let G : DrinfeldCenter M.oppositeEndCat ⥤ DrinfeldCenter M.endCat :=
    DrinfeldCenter.toMonoidalOpposite M.oppositeEndCat
  let : G.Monoidal := DrinfeldCenter.toMonoidalOppositeMonoidal M.oppositeEndCat
  have h1 : μ G X X ≫ G.map (β_ X X).inv = (β_ (G.obj X) (G.obj X)).hom ≫ μ G X X :=
    DrinfeldCenter.μ_toMonoidalOpposite_map_braiding _ X X
  have hX : (β_ X X).inv = ((q⁻¹ : kˣ) : k) • 𝟙 (X ⊗ X) := by
    rw [← cancel_epi (β_ X X).hom, Iso.hom_inv_id, h, Linear.smul_comp, Category.id_comp,
      smul_smul, Units.mul_inv, one_smul]
  have hG : G.map (β_ X X).inv = ((q⁻¹ : kˣ) : k) • 𝟙 (G.obj (X ⊗ X)) := by
    rw [hX]
    exact DrinfeldCenter.hom_ext rfl
  change (β_ (G.obj X) (G.obj X)).hom = ((q⁻¹ : kˣ) : k) • 𝟙 (G.obj X ⊗ G.obj X)
  rw [← cancel_mono (μ G X X), ← h1, hG]
  simp

/-- On the regular bimodule category the square of the left factor of `a` vanishes only if
`a ⊗ a` does. -/
theorem id_leftCentreFunctor_ne_zero (C : FinTensorCat.{w, v, u} k)
    (a : DrinfeldCenter C.carrier)
    (ha : 𝟙 ((DrinfeldCenter.forget C.carrier).obj (a ⊗ a)) ≠ 0) :
    𝟙 ((regular C).leftCentreFunctor.obj a ⊗ (regular C).leftCentreFunctor.obj a) ≠ 0 := by
  intro h
  let F := (regular C).leftCentreFunctor
  have e : 𝟙 (F.obj (a ⊗ a)) = 0 := by
    rw [← cancel_epi (μ F a a), Category.comp_id, comp_zero, ← Category.id_comp (μ F a a), h,
      zero_comp]
  have e' := congrArg (fun t => ((oppositeEndCat.toHom (regular C)).map
    ((DrinfeldCenter.forget _).map t)).1.app (𝟙_ C.carrier)) e
  change 𝟙 ((DrinfeldCenter.forget C.carrier).obj (a ⊗ a) ⊗ 𝟙_ C.carrier) = 0 at e'
  exact ha (by
    rw [← cancel_epi (ρ_ _).hom, Category.comp_id, comp_zero,
      ← Category.id_comp (ρ_ ((DrinfeldCenter.forget C.carrier).obj (a ⊗ a))).hom, e', zero_comp])

end FurtherTheory.CentrePairBraiding

end
