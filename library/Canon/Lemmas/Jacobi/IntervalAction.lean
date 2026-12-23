import Canon.Lemmas.Jacobi.ProductLaws
import Canon.Lemmas.Jacobi.Wheeling.Closing
import Canon.Lemmas.Links2.JacobiDiagram.CutCircle

/-!
# The action of the diagrams on an interval

The diagrams on an interval act on the diagrams on a skeleton along each of its intervals: a diagram
is inserted into the interval.  Closing the interval identifies them with the closed diagrams, and
the action is the connected sum with the closed diagram.

## Main results

* `Jacobi.TangleSpace.exists_connSum_interval`
-/

namespace Jacobi.TangleSpace

open TangleDiagram

variable (k : Type*) [CommRing k] [Invertible (2 : k)] {S : Type} [DecidableEq S]
  {κ : S → SiteKind} {s : S}

/-- **The connected sum along an interval is the action of the diagrams on an interval.**  These are
the closed diagrams, each diagram being the same after closing, and a bilinear map inserts each
diagram on an interval into the interval `s` exactly when it is the connected sum along `s` with the
closed diagram. -/
theorem exists_connSum_interval (hs : κ s = SiteKind.interval) :
    ∃ c : TangleSpace k (fun _ : Unit => SiteKind.interval) ≃ₗ[k] ClosedSpace k,
      (∀ D, c (of k _ D) = of k _ D) ∧
        ∀ f : TangleSpace k (fun _ : Unit => SiteKind.interval) →ₗ[k]
          TangleSpace k κ →ₗ[k] TangleSpace k κ,
          (∀ D E, f (of k _ D) (of k κ E) = of k κ (unionAt s D E)) ↔
            ∀ a x, f a x = connSum k κ s (Or.inl hs) (c a) x := by
  have hu : ∀ t : Unit, t ≠ () → False := fun t ht => ht (Subsingleton.elim t ())
  let c : TangleSpace k (fun _ : Unit => SiteKind.interval) ≃ₗ[k] ClosedSpace k :=
    .ofLinearMap (closeIntervalAt k () _ _ rfl rfl fun t ht => (hu t ht).elim)
      (Published2.JacobiDiagram.cutCircle (x := ()) rfl rfl (fun t ht => (hu t ht).elim)
        fun t ht => (hu t ht).elim)
      (hom_ext fun D => by
        rw [LinearMap.comp_apply, Published2.JacobiDiagram.cutCircle_of, closeIntervalAt_of]; rfl)
      (hom_ext fun D => by
        rw [LinearMap.comp_apply, closeIntervalAt_of, Published2.JacobiDiagram.cutCircle_of]; rfl)
  have hc : ∀ D, c (of k _ D) = of k _ D := fun D =>
    closeIntervalAt_of k () _ _ rfl rfl (fun t ht => (hu t ht).elim) D
  refine ⟨c, hc, fun f => ⟨fun h => ?_, fun h D E => by rw [h, hc, connSum_of_of]⟩⟩
  have e : f = connSum k κ s (Or.inl hs) ∘ₗ c.toLinearMap := hom_ext fun D => hom_ext fun E => by
    rw [h, LinearMap.comp_apply]
    exact ((congrArg (connSum k κ s _ · _) (hc D)).trans (connSum_of_of ..)).symm
  exact fun a x => by rw [e]; rfl

end Jacobi.TangleSpace
