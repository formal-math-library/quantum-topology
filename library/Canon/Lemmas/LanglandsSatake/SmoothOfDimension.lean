import Canon.Lemmas.AlgebraicGeometry.OpenDenseDimension
import Canon.Lemmas.AlgebraicGeometry.SmoothDimension

/-!
# The relative dimension of a smooth irreducible scheme

A smooth irreducible scheme of dimension `m` over an algebraically closed field is smooth of
relative dimension `m`. The same statement is
`AlgebraicGeometry.smoothOfRelativeDimension_of_topologicalKrullDim_eq`; here it is deduced from
the dimension of a smooth scheme of given relative dimension, without abelian varieties.

## Main results

* `LanglandsSatake.smoothOfRelativeDimension_of_dimension`
-/

universe u

open CategoryTheory AlgebraicGeometry RingHom

namespace LanglandsSatake

/-- A smooth irreducible scheme of dimension `m` over an algebraically closed field is smooth of
relative dimension `m`. -/
theorem smoothOfRelativeDimension_of_dimension {k : Type u} [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k)) [Smooth f] [IrreducibleSpace X] {m : ℕ}
    (hm : topologicalKrullDim X = m) : SmoothOfRelativeDimension m f where
  exists_isStandardSmoothOfRelativeDimension x := by
    obtain ⟨U, hU, V, hV, hx, e, hf⟩ := Smooth.exists_isStandardSmooth f x
    refine ⟨U, hU, V, hV, hx, e, ?_⟩
    algebraize [(f.appLE U V e).hom]
    obtain ⟨ι, σ, hσ, hι, ⟨P⟩⟩ := Algebra.IsStandardSmooth.out
      (R := Γ(Spec (CommRingCat.of k), U)) (S := Γ(X, V))
    have hn : IsStandardSmoothOfRelativeDimension P.dimension (f.appLE U V e).hom :=
      P.isStandardSmoothOfRelativeDimension rfl
    suffices P.dimension = m by rwa [← this]
    have : SmoothOfRelativeDimension P.dimension (Spec.map (f.appLE U V e)) :=
      (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension P.dimension)).2
        (locally_of isStandardSmoothOfRelativeDimension_respectsIso _ hn)
    have hg : SmoothOfRelativeDimension (P.dimension + 0) (hV.fromSpec ≫ f) :=
      IsAffineOpen.SpecMap_appLE_fromSpec f hU hV e ▸ inferInstance
    rw [add_zero] at hg
    have : Nonempty V := ⟨⟨x, hx⟩⟩
    have hV' : topologicalKrullDim V = P.dimension :=
      hV.isoSpec.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq.trans
        (topologicalKrullDim_eq_of_smoothOfRelativeDimension (hV.fromSpec ≫ f) P.dimension)
    have hle := topologicalKrullDim_le_inter_of_isOpen f isClosed_univ
      (IrreducibleSpace.isIrreducible_univ X) V.2 ⟨x, trivial, hx⟩
    rw [Set.univ_inter, (Homeomorph.Set.univ X).isHomeomorph.topologicalKrullDim_eq, hm] at hle
    exact_mod_cast le_antisymm
      (hV'.ge.trans (Topology.IsInducing.subtypeVal.topologicalKrullDim_le.trans hm.le))
      (hle.trans hV'.le)

end LanglandsSatake
