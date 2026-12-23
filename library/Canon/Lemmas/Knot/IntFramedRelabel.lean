/-
Integer-framed links whose components are relabelled and reversed.
-/
import Canon.Knot.IntFramed
import Canon.Knot.Standard
import Canon.Lemmas.Knot.Isotopy

/-!
# Relabelled and reversed framed links

Framed links carry neither an order nor an orientation of their components.  A framed link is
therefore isotopic to every framed link obtained from it by a permutation of the labels and a
reversal of some components, as long as each framing stays with its component.

## Main results

* `Knot.IntFramedLink.isotopicB_reorient_reindex`: the statement for an arbitrary framed link.
* `Knot.IntFramedLink.isotopicB_hopfLink_swap`: the Hopf link with framings `1` and `-2`, its two
  components interchanged and one of them reversed.
-/

open scoped Manifold

namespace Knot.IntFramedLink

/-- A framed link is isotopic to the framed link obtained by relabelling its components by a
permutation and reversing some of them, each framing following its component. -/
theorem isotopicB_reorient_reindex
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))} {M : Type}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [Fact (IsSphereOrSpace I M)]
    {n : ℕ} (L : IntFramedLink I M n) (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool) :
    L.IsotopicB ⟨(L.toLink.reindex σ).reorient ε, fun j => L.framing (σ j)⟩ :=
  ⟨σ, ε, Link.IsotopicB.of_eq rfl, fun _ => rfl⟩

/-- The Hopf link whose components have the framings `1` and `-2` is isotopic to the framed link
in which the two components are interchanged and one of them is reversed, with framings `-2`
and `1`. -/
theorem isotopicB_hopfLink_swap :
    (⟨hopfLink, ![1, -2]⟩ : IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2).IsotopicB
      ⟨(hopfLink.reindex (Equiv.swap 0 1)).reorient ![true, false], ![-2, 1]⟩ := by
  convert isotopicB_reorient_reindex
    (⟨hopfLink, ![1, -2]⟩ : IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2)
    (Equiv.swap 0 1) ![true, false] using 2
  ext j
  fin_cases j <;> rfl

end Knot.IntFramedLink
