import Canon.Bridge.Proofs.LinkHomology.CubeFunctor
import Canon.Lemmas.Links3.Proofs.LinkHomology.DiagramCompositeBoxes
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.ComposedBoxes
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.FunctorIso

/-!
# Composites of little boxes along a functor on the cube

For vertices `w < v < u` of the cube, some proofs compose the little boxes that are labelled by the
spans from `u` to `v` and from `v` to `w` along the span data of the functor
(`Canon.LinkHomology.BurnsideCubeFunctor.compBoxes`). Officially they are composed along a lax
functor (`Published3.BurnsideFunctor.compBoxes`). The two composites agree.

## Main results

* `Published3.Links.CubeCompositeBoxes.compBoxes_eq`: the composites along a lax functor and along
  its span data are equal.
* `Published3.Links.CubeCompositeBoxes.box_compBoxes`: the same for any span data that are
  isomorphic to those of the lax functor.
-/

open CategoryTheory Burnside
open Canon.LinkHomology (BoxSpace BurnsideCubeFunctor CubeVertex)
open Published3.Links.DiagramCompositeBoxes Published3.Links.LittleBoxes

namespace Published3.Links.CubeCompositeBoxes

variable {n k : ℕ} {L : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{0}}
  {u v w : CubeVertex n} (huv : v < u) (hvw : w < v)

/-- **Composites of little boxes.** Let the span data `F` be isomorphic to those of the lax functor
`L`. When corresponding labels of two strict inequalities have equal boxes, so have corresponding
labels of their composite. -/
theorem box_compBoxes {F : BurnsideCubeFunctor n} (φ : BurnsideCubeFunctor.Iso (toCubeFunctor L) F)
    {e₁ : BoxSpace k (F.src : F.hom u v huv → F.obj u)}
    {e₂ : BoxSpace k (F.src : F.hom v w hvw → F.obj v)}
    {c₁ : BoxMap.Config k (L.map (cubeArrow huv.le).toLoc).source}
    {c₂ : BoxMap.Config k (L.map (cubeArrow hvw.le).toLoc).source}
    (h₁ : ∀ a, e₁.box (φ.hom huv a) = boxOfConfig c₁ a)
    (h₂ : ∀ b, e₂.box (φ.hom hvw b) = boxOfConfig c₂ b)
    (p : (L.map (cubeArrow (hvw.trans huv).le).toLoc).carrier) :
    (F.compBoxes huv hvw (hvw.trans huv) e₁ e₂).box (φ.hom (hvw.trans huv) p) =
      boxOfConfig (BurnsideFunctor.compBoxes L (cubeArrow huv.le) (cubeArrow hvw.le) c₂ c₁) p := by
  obtain ⟨q, rfl⟩ :=
    (L.mapComp (cubeArrow huv.le).toLoc (cubeArrow hvw.le).toLoc).toEquiv.surjective p
  exact (congrArg (F.compBoxes huv hvw (hvw.trans huv) e₁ e₂).box
    (φ.comp_hom huv hvw q.1.2 q.1.1 q.2.symm)).trans
      ((F.compBoxes_box_comp huv hvw e₁ e₂ _).trans
        ((congrArg₂ Canon.LinkHomology.Box.comp (h₁ _) (h₂ _)).trans
          (boxOfConfig_compBoxes c₂ c₁ q).symm))

/-- **Composites of little boxes.** The composite of two collections of boxes along the span data of
a lax functor on the cube is their composite along the functor. -/
theorem compBoxes_eq (c₂ : BoxMap.Config k (L.map (cubeArrow hvw.le).toLoc).source)
    (c₁ : BoxMap.Config k (L.map (cubeArrow huv.le).toLoc).source) :
    (toCubeFunctor L).compBoxes huv hvw (hvw.trans huv) (toBoxSpace c₁) (toBoxSpace c₂) =
      toBoxSpace (BurnsideFunctor.compBoxes L (cubeArrow huv.le) (cubeArrow hvw.le) c₂ c₁) := by
  refine BoxSpace.ext (funext fun p => ?_)
  exact box_compBoxes (L := L) (F := toCubeFunctor L) huv hvw
    ⟨fun _ => .refl _, fun _ => .refl _, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ _ => rfl⟩
    (fun _ => rfl) (fun _ => rfl) p

end Published3.Links.CubeCompositeBoxes
