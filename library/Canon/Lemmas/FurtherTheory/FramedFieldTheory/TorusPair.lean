/-
Two closed framed manifolds, both non-empty, that no framed diffeomorphism joins.
-/
import Canon.Lemmas.BraidedDualizability.ClosedFramedTorus

/-!
# One torus and two tori

The flat torus is connected and two copies of it are not, so no framed embedding maps the one onto
the other.

## Main results

* `FurtherTheory.FramedMarking.exists_forall_not_surjective`: the two manifolds.
-/

open Manifold
open scoped Manifold ContDiff

namespace FurtherTheory.FramedMarking

/-- A framed torus has no framed embedding onto two copies of it. -/
theorem exists_forall_not_surjective (n : ℕ) [NeZero n] :
    ∃ X Y : ClosedTangentFramed (𝓡∂ n), Nonempty X.carrier ∧ Nonempty Y.carrier ∧
      ∀ f : FramedEmbedding X.isTangentFraming Y.isTangentFraming,
        ¬ Function.Surjective f.toFun := by
  let Φ : FlatTorus n ≃ₘ^∞⟮𝓡 n, 𝓡∂ n⟯ OverHalfSpace n (FlatTorus n) :=
    OverHalfSpace.diffeomorph n (FlatTorus n) ∞
  let T : ClosedTangentFramed (𝓡∂ n) :=
    { carrier := OverHalfSpace n (FlatTorus n)
      framing := _
      isTangentFraming := isTangentFraming_mapFraming Φ (by simp)
        (isTangentFraming_refl_flatTorus n) }
  have : ConnectedSpace (FlatTorus n) := inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin n)))
  have hT : ConnectedSpace T.carrier := Φ.surjective.connectedSpace Φ.continuous
  have : BoundarylessManifold (𝓡∂ n) (T.carrier ⊕ T.carrier) :=
    ModelWithCorners.boundaryless_disjointUnion
  refine ⟨T, { carrier := T.carrier ⊕ T.carrier
               framing := sumFraming T.framing T.framing
               isTangentFraming :=
                 isTangentFraming_sumFraming T.isTangentFraming T.isTangentFraming },
    inferInstance, inferInstance, fun f hf => ?_⟩
  have hc : Continuous fun x => (f.toFun x).isLeft :=
    ((continuous_sum_dom (f := Sum.isLeft)).2
      ⟨continuous_const (y := true), continuous_const (y := false)⟩).comp
      f.isSmoothEmbedding.isEmbedding.continuous
  obtain ⟨x₀⟩ := hT.toNonempty
  obtain ⟨x, hx⟩ := hf (Sum.inl x₀)
  obtain ⟨y, hy⟩ := hf (Sum.inr x₀)
  have h := PreconnectedSpace.constant (x := x) (y := y) inferInstance hc
  rw [hx, hy] at h
  exact Bool.false_ne_true h.symm

end FurtherTheory.FramedMarking
