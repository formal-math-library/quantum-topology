import Canon.InfinityCat.EquivalenceOver
import Canon.InfinityCat.FibrewisePaths
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.LeftFibrationLocality
import Canon.Lemmas.InfinityCat.PathReplacementFibration
import Canon.Lemmas.InfinityCat.ProductDescent
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence
import Canon.Lemmas.InfinityCat.UniversalMapFactor

/-!
# Models of maps of left fibrations by left fibrations

A map `f : Q ⟶ S` of left fibrations over a quasicategory is an equivalence over the base followed
by a left fibration: the fibrewise paths ending in the image of a point of `Q` project to `Q` by a
trivial fibration and to `S` by a left fibration, and the constant paths are a section.

## Main results

* `SSet.leftFibrations.exists_leftFibration_model`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open InfinityCat InfinityCat.CatTransfer

noncomputable section

namespace SSet.leftFibrations

variable {B : SSet.{u}} [Quasicategory B] {Q S : Over B}

/-- **A map of left fibrations is an equivalence over the base followed by a left fibration**; the
equivalence is a section of a trivial fibration, and every left fibration is local along it. -/
theorem exists_leftFibration_model (hQ : leftFibrations Q.hom) (hS : leftFibrations S.hom)
    (f : Q ⟶ S) :
    ∃ (W : Over B) (φ : W ⟶ S) (e : Q ⟶ W) (r : W ⟶ Q),
      leftFibrations W.hom ∧ leftFibrations φ.left ∧
        (MorphismProperty.monomorphisms SSet.{u}).rlp r.left ∧ e ≫ φ = f ∧
        IsEquivalenceOver Q.hom W.hom e.left ∧
        ∀ V : Over B, leftFibrations V.hom → IsLocalAlong e V := by
  let W := pathFibreProduct (𝟙 S) f
  let φ : W ⟶ S := pathFibreProduct.fst (𝟙 S) f
  let r : W ⟶ Q := pathFibreProduct.snd (𝟙 S) f
  let e : Q ⟶ W := pathFibreProduct.lift f (𝟙 Q) (by rw [Category.comp_id, Category.id_comp])
  have heφ : e ≫ φ = f := Over.OverMorphism.ext ((pullback.lift_fst_assoc _ _ _ _).trans
    (pullback.lift_fst _ _ _))
  have her : e ≫ r = 𝟙 Q := Over.OverMorphism.ext ((pullback.lift_fst_assoc _ _ _ _).trans
    (pullback.lift_snd _ _ _))
  have hW : leftFibrations W.hom := pathFibreProduct.leftFibrations_hom _ _ hS hQ hS
  have hφ : leftFibrations φ.left :=
    MorphismProperty.comp_mem leftHornInclusions.{u}.rlp _ _
      (MorphismProperty.pullback_fst (P := leftHornInclusions.{u}.rlp) _ _ hS.leftFibrations_ends)
      (MorphismProperty.pullback_fst (P := leftHornInclusions.{u}.rlp) _ _ hQ)
  have hr : (MorphismProperty.monomorphisms SSet.{u}).rlp r.left :=
    pathFibreProduct.trivialFibrations_snd_id f hS
  obtain ⟨g, H, -, H₀, H₁, hH⟩ := exists_section_homotopy_over r.left fun n =>
    hr _ (MorphismProperty.monomorphisms.infer_property (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι)
  have hHW : H ≫ W.hom = fst _ _ ≫ W.hom := by
    rw [← Over.w r, reassoc_of% hH]
  have hq : IsCoCartesianFibration W.hom := hW.isCoCartesianFibration
  have := hW.innerFibration
  have h₁ : AreNaturallyEquivalentOver W.hom (𝟙 W.left) (r.left ≫ g) :=
    areNaturallyEquivalentOver_of_overHomotopy (T := W) hW H H₀ H₁ hHW
  have h₂ : AreNaturallyEquivalentOver W.hom e.left g := by
    have h := areNaturallyEquivalentOver_comp_left e.left h₁
    rwa [Category.comp_id, ← Category.assoc, ← Over.comp_left, her, Over.id_left,
      Category.id_comp] at h
  have h₃ : AreNaturallyEquivalentOver W.hom (r.left ≫ e.left) (𝟙 W.left) :=
    areNaturallyEquivalentOver_trans hq (areNaturallyEquivalentOver_comp_left r.left h₂)
      (areNaturallyEquivalentOver_symm hq h₁)
  refine ⟨W, φ, e, r, hW, hφ, hr, heφ, ⟨Over.w e, r.left, Over.w r, ?_, h₃⟩, fun V hV => ?_⟩
  · have := hQ.innerFibration
    rw [← Over.comp_left, her, Over.id_left]
    exact areNaturallyEquivalentOver_rfl _
  · have hid : ∀ X : Over B, IsLocalAlong (𝟙 X) V := fun X => isLocalAlong_of_isIso hV _
    have hre : IsLocalAlong (r ≫ e) V := by
      obtain ⟨K, K₀, K₁, hK, -⟩ := h₃.exists_invertibleTransformation
      have := hV.kanComplex_mapOver W.hom
      refine (isLocalAlong_iff_isEquivalence_precomp (r ≫ e) V).2
        (((isLocalAlong_iff_isEquivalence_precomp (𝟙 W) V).1 (hid W)).of_areNaturallyEquivalent ?_)
      exact (areNaturallyEquivalent_precomp hV K K₀ K₁
        (hK.trans (congrArg (fst _ _ ≫ ·) ((Category.assoc _ _ _).trans
          ((congrArg (r.left ≫ ·) (Over.w e)).trans (Over.w r)))))).symm
    have hr' : IsLocalAlong r V :=
      IsLocalAlong.of_two_out_of_six (f := e) (g := r) (h := e) (her ▸ hid Q) hre
    exact IsLocalAlong.of_comp_right hr' (her ▸ hid Q)

end SSet.leftFibrations
