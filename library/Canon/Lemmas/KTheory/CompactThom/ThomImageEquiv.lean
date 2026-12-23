/-
Images under the Thom homomorphism are the values of the Thom isomorphism.
-/
import Canon.Lemmas.KTheory.CompactThom.TwistedThom

/-!
# Images under the Thom homomorphism

`KTheory.CompactOperatorBundle.IsThomImage` relates a class over `Y` to its exterior products with
the Thom class of a representation `V`.  This relation is the graph of an isomorphism of the twisted
`K`-group of `Y` with that of `Y × V`.

## Main results

* `KTheory.CompactOperatorBundle.exists_addEquiv_isThomImage_iff`: the Thom isomorphism.
-/

noncomputable section

namespace KTheory.CompactOperatorBundle

/-- **The Thom isomorphism.**  One isomorphism of the twisted `K`-group of `Y` with that of `Y × V`
takes `x` to `z` exactly when `z` is the image of `x` under the Thom homomorphism. -/
theorem exists_addEquiv_isThomImage_iff {G V X Y H P : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [MulAction G V] [ContinuousSMul G V] {q : V → ℝ} [TopologicalSpace X] [MulAction G X]
    [ContinuousSMul G X] [TopologicalSpace Y] [T2Space Y] [MulAction G Y] [ContinuousSMul G Y]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G X H P)
    (f : EquivariantMap G Y X) (S : SpinorModule G V q) :
    ∃ Θ : (τ.pullback f).twistedK ≃+ (τ.pullback (compFst (V := V) f)).twistedK,
      ∀ x z, Θ x = z ↔ τ.IsThomImage f S x.1 z.1 :=
  ⟨τ.thomEquiv f S, fun x _ => ⟨fun h => h ▸ τ.isThomImage_thomHom f S x,
    fun h => Subtype.ext ((τ.isThomImage_thomHom f S x).unique h)⟩⟩

end KTheory.CompactOperatorBundle
