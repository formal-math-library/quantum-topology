/-
Separable tensor categories whose simple objects have scalar endomorphisms.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.LabelEdges
import Canon.Published2.SplitCategory

/-!
# Split separable tensor categories

The proofs on framed field theories use the finite tensor categories that are separable and whose
simple objects have scalar endomorphisms (`FusionFieldTheory.Dualizable.IsSplitSeparable`).  These
are the tensor categories that are officially separable and split (`TensorCat.IsSeparable` and
`Published2.IsSplitCategory`).
-/

namespace Published2.Links.TensorCat

/-- **A finite tensor category is split separable in the sense of the proofs if and only if it is
separable and its underlying linear category is split**, over every field. -/
theorem isSplitSeparable_iff {k : Type} [Field k] (C : _root_.TensorCat.FinTensorCat.{0, 0, 1} k) :
    FusionFieldTheory.Dualizable.IsSplitSeparable C ↔
      _root_.TensorCat.IsSeparable k C.carrier ∧ Published2.IsSplitCategory k C.carrier :=
  ⟨fun h => ⟨h.separable, fun S hS x => h.scalar S hS x⟩,
    fun h => ⟨h.1, fun S _ x => h.2 S x⟩⟩

end Published2.Links.TensorCat
