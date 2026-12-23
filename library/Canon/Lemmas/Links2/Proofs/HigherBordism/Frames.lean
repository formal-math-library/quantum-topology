/-
Framed bordisms as bordisms with a field of frames.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.Curves
import Canon.Lemmas.Links2.Proofs.HigherBordism.Framed

/-!
# Framed bordisms as bordisms with a field of frames

Some proofs describe a framed bordism of dimension `n` as a bordism with a field of `n` independent
vectors, which varies continuously over the topological simplices.  The official framed bordisms are
`HigherBord.PBordFrGamma n n`.  The natural map `FusionFieldTheory.TwoDim.toFrames n` restricts the
official families and reads their framings as fields.

## Main results

* `Published2.Links.HigherBordism.toFrames_agrees`: the two diagrams agree in every dimension.
* `Published2.Links.HigherBordism.curves_agrees`: the case of curves.
-/

open CategoryTheory HigherCat HigherBord Opposite Simplicial

namespace Published2.Links.HigherBordism

/-- **Framed bordisms.**  In every dimension the natural map from the official framed bordisms to
the bordisms with a field of frames is a bijection of the bordisms without parameters and a weak
equivalence, for every number of labels and all numbers of intervals. -/
theorem toFrames_agrees (n : ℕ) (d : CobordismLow.Local.Index n) :
    Function.Bijective (((FusionFieldTheory.TwoDim.toFrames n).app d).app (op ⦋0⦌)) ∧
      IsWeakEquivalence ((FusionFieldTheory.TwoDim.toFrames n).app d) := by
  obtain ⟨h, h'⟩ := framedComparison_agrees n d.1 d.2
  let e := (CobordismGeneral.Assembly.framesIso n).hom.app d
  exact ⟨((isIso_iff_bijective (e.app (op ⦋0⦌))).1 inferInstance).comp h,
    h'.comp (isWeakEquivalence_of_isIso e)⟩

/-- **Framed curves.**  The natural map from the official framed bordisms of dimension one to the
continuous framed curves of the proofs is a bijection of the curves without parameters and a weak
equivalence at every index. -/
theorem curves_agrees : ∃ f : Functor.uncurry.obj (PBordFrGamma 1 1) ⟶
    FusionFieldTheory.CircleValue.curves, ∀ d, Function.Bijective ((f.app d).app (op ⦋0⦌)) ∧
      IsWeakEquivalence (f.app d) :=
  ⟨FusionFieldTheory.TwoDim.toFrames 1, toFrames_agrees 1⟩

end Published2.Links.HigherBordism
