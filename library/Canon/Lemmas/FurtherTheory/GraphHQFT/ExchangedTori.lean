/-
The cylinder over two tori whose outgoing ends are exchanged.
-/
import Canon.FurtherTheory.GraphHQFT.Gluing.Cobordism
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.SurfaceModel
import Canon.Lemmas.FurtherTheory.GraphHQFT.Strand
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Unique.SumMaps

/-!
# Two exchanged tori

## Main definitions

* `FurtherTheory.GraphHQFT.tori`: two tori, with a constant map.
* `FurtherTheory.GraphHQFT.exchanged`: the cylinder over them as a coloured cobordism, the outgoing
  end being identified with them in the other order.

## Main results

* `FurtherTheory.GraphHQFT.not_joined_exchanged`: it joins no point to the same point.
-/

open Set CategoryTheory MonoidalCategory TensorCat HQFT
open DefectTQFT.SurfaceModel (torus)
open FieldTheoryResults.HQFTUnique (sumPointed isPreserving_sumElim)
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] (x : X)

/-- Two tori, with a constant map. -/
def tori : XManifold.{0} X x 2 :=
  { sumPointed torus torus with
    charMap := .const _ x
    charMap_basepoint := fun _ _ => rfl }

/-- The exchange of both tori. -/
def exchange : (tori x).XHomeomorph (tori x) where
  toDiffeomorph := Diffeomorph.sumComm (𝓡 2) torus.M ∞ torus.M
  isPreserving := isPreserving_sumElim
    ((Diffeomorph.sumComm (𝓡 2) torus.M ∞ torus.M).mdifferentiable (by simp))
    (ManifoldOrientation.isPreserving_inr _ torus.orientation)
    (torus.orientation.isPreserving_inl _)
  image_basepoints := by
    change Sum.elim Sum.inr Sum.inl '' (Sum.inl '' torus.basepoints ∪ Sum.inr '' torus.basepoints) =
      Sum.inl '' torus.basepoints ∪ Sum.inr '' torus.basepoints
    rw [image_union, ← image_comp, ← image_comp, union_comm]
    rfl
  charMap_comp _ := rfl

variable {x} {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
  (S : BraidedGCrossed k G C) (φ : FundamentalGroup.Concat X x ≃* G)

/-- The cylinder over both tori, with those of the outgoing surface exchanged. -/
def exchanged : ColouredCobordism (.ofXManifold S φ (tori x)) (.ofXManifold S φ (tori x)) :=
  .ofXCobordism S φ (tori x).cylinderCobordism (tori x).cylinderData.base₀ (exchange x)

/-- It joins no point to the same point of the other surface. -/
theorem not_joined_exchanged (m : (tori x).M) :
    ¬ Joined ((exchanged S φ).source.toFun m) ((exchanged S φ).target.toFun m) := by
  rintro ⟨γ⟩
  let side (w : (tori x).cylinderCobordism.W) : Bool :=
    Sum.elim (fun _ : torus.M => true) (fun _ : torus.M => false) (pair (M := tori x) w).2
  have hc : Continuous side :=
    (continuous_const.sumElim continuous_const).comp (pair (M := tori x)).continuous.snd
  have key : side (γ 0) = side (γ 1) :=
    PreconnectedSpace.constant inferInstance (hc.comp γ.continuous)
  rw [γ.source, γ.target] at key
  rcases m with m | m <;> exact Bool.noConfusion key

end FurtherTheory.GraphHQFT

end
