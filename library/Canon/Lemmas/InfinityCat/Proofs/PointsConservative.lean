import Canon.InfinityCat.IndCompletionPredicate
import Canon.Lemmas.InfinityCat.ColimitVertexMove
import Canon.Lemmas.InfinityCat.EdgeColimit
import Canon.Lemmas.InfinityCat.Proofs.GenerationDetects

/-!
# The points of compact generators are jointly conservative

Let `j : A ⟶ D` exhibit an Ind-completion and let `F a ⊣ m a` be adjunctions, one for each object
`a` of `A`, with some value of `F a` equivalent to `j a`, as for the points `S ↦ j a` of spectra.
Then an edge of `D` is invertible as soon as all its images under the `m a` are.

See more: Gaitsgory–Rozenblyum, Chapter 1, proof of Proposition 7.3.2.

## Main results

* `InfinityCat.IsIndCompletion.isInvertibleEdge_of_map`: joint conservativity.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

/-- **The right adjoints of points at the values of an Ind-completion detect invertible edges.** -/
theorem IsIndCompletion.isInvertibleEdge_of_map {A : SSet.{u}} {U D : SSet.QCat.{u}}
    {j : A ⟶ D.obj} (hj : IsIndCompletion.{w} j) (s : U.obj _⦋0⦌) {F : A _⦋0⦌ → (U ⟶ D)}
    {m : A _⦋0⦌ → (D ⟶ U)} (adj : ∀ a, InfinityCat.Adjunction (F a) (m a))
    (hF : ∀ a, ∃ e : Edge ((F a).hom.app _ s) (j.app _ a), IsInvertibleEdge e)
    {x y : D.obj _⦋0⦌} (f : Edge x y) (hf : ∀ a, IsInvertibleEdge (f.map (m a).hom)) :
    IsInvertibleEdge f := by
  obtain ⟨_, _, -, -, -, hgen⟩ := hj
  refine Adjunction.isInvertibleEdge_of_map_of_generated_family adj Set.univ
    (fun P hP hclosed z => hgen (· ∈ P) (fun a => ?_) (fun K _ p c _ hc hk => ?_) z) f hf
  · obtain ⟨e, he⟩ := hF a
    obtain ⟨c, hc₀, hc⟩ :=
      (isColimitCocone_const_stdSimplex_zero ((F a).hom.app _ s)).exists_of_invertible_edge e he
    refine hclosed _ trivial c _ hc fun k => ?_
    rw [hc₀, comp_const, const_app_zero]
    exact hP a s
  · refine hclosed K trivial _ _ (isColimitCocone_of_sset hc) fun k => ?_
    rw [ι₀_coconeCylinder]
    exact hk k

end InfinityCat
