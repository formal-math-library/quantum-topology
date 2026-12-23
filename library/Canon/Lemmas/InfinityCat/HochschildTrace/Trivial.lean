import Canon.Lemmas.InfinityCat.HochschildTrace.Unique
import Canon.Lemmas.InfinityCat.MonoidTrace.NerveCones
import Canon.Lemmas.InfinityCat.NerveEdges

/-!
# The trace of the trivial algebra

In pointed finite sets, the trivial symmetric monoidal infinity-category, there is one associative
algebra, and its trace has one cone.

## Main results

* `InfinityCat.TrivialTrace.isHochschildTrace_cone`
* `InfinityCat.TrivialTrace.eq_cone`
-/

universe u

open CategoryTheory SSet Simplicial Opposite FurtherTheory

noncomputable section

namespace InfinityCat.TrivialTrace

/-- The cells of the bar construction. -/
abbrev barCells : (DeltaN.{u} 1)ᵒᵖ ⥤ FinPtd.{u} :=
  (DeltaN.bar.{u} ⋙ (DeltaN.cellular DeltaN.two).ι ⋙ Over.forget _).op ⋙ DeltaN.cut 1

/-- The cone that puts all cells together. -/
def cone : Join (DeltaN.{u} 1)ᵒᵖ (Fin 1) ⥤ FinPtd.{u} :=
  Join.mkFunctor barCells ((Functor.const _).obj (FinPtd.of 1))
    { app := fun _ ↦ show Fin _ → Option (Fin 1) from fun _ ↦ some 0
      naturality := fun _ _ f ↦ funext fun i ↦
        have ⟨_, hj⟩ := Option.ne_none_iff_exists'.1 (DeltaN.cut_map_ne_none_of_isActive
          (f := (DeltaN.barOver.map f.1.unop).left) (fun _ ↦ ⟨rfl, DeltaN.barFun_last _⟩) i)
        congrArg (Option.bind · _) hj }

/-- **The trace of the trivial algebra.** -/
theorem isHochschildTrace_cone :
    IsHochschildTrace (𝟙 NFin.{u}) AssociativeCut.forgetMap (nerveMap cone) :=
  ⟨inferInstance, ⟨Category.comp_id _, fun _ he ↦ ⟨he.1, isCoCartesianEdge_id _⟩⟩,
    ⟨nerveHomotopy DeltaN.circleFolding, Category.comp_id _, ι₀_nerveHomotopy _,
      ι₁_nerveHomotopy _, fun _ ↦ isCoCartesianEdge_id _⟩,
    ⟨cone, Category.comp_id _, rfl, fun _ _ h ↦ nomatch h⟩,
    fun _ _ w hf _ ↦ ⟨w, hf.symm.trans (Category.comp_id _), Category.comp_id _⟩⟩

/-- The trivial algebra has no other cone. -/
theorem eq_cone {c : nerve (Join (DeltaN.{u} 1)ᵒᵖ (Fin 1)) ⟶ NFin.{u}}
    (h : IsHochschildTrace (𝟙 NFin.{u}) AssociativeCut.forgetMap c) : c = nerveMap cone :=
  isHochschildTrace_cone.comp_eq h

/-- The empty set and a point are not isomorphic as pointed sets with a base point added. -/
theorem not_exists_invertibleEdge :
    ¬ ∃ e : Edge (NFin.pt.{u} 0) (NFin.pt.{u} 1), IsInvertibleEdge e := by
  rintro ⟨e, he⟩
  have := (isInvertibleEdge_iff_isIso_homEquiv e).1 he
  let φ : FinPtd.of.{u} 0 ⟶ FinPtd.of.{u} 1 := nerve.homEquiv e
  have : IsIso φ := this
  have h := congrFun (IsIso.inv_hom_id φ) (0 : Fin 1)
  rcases hi : (inv φ : Fin 1 → Option (Fin 0)) 0 with - | i
  · exact nomatch (congrArg (Option.bind · φ) hi).symm.trans h
  · exact i.elim0

end InfinityCat.TrivialTrace
