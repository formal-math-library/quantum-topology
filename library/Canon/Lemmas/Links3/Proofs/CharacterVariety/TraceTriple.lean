import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.TraceMoves
import Canon.Published3.CharacterVariety.FourHoledSphere

/-!
# Traces on a sphere with four holes of one trace

The traces of two-bridge links are followed through triples that satisfy a cubic relation, with the
square of the trace of a meridian as a parameter. It is Fricke's relation for the sphere with four
holes.

## Main results

* `Published3.Links.isTraceTriple_iff_isFrickeTriple`
-/

namespace Published3.Links

/-- **Trace triples satisfy Fricke's relation** for a sphere with four holes that all have the trace
`t`. The parameter of a trace triple is the square of `t`; the trace itself may lie in a larger
ring. -/
theorem isTraceTriple_iff_isFrickeTriple {R S : Type*} [CommRing R] [CommRing S] {f : R →+* S}
    (hf : Function.Injective f) {c : R} {t : S} (ht : t ^ 2 = f c) {x : R × R × R} :
    Canon.UnorientedVirtualTangleDiagram.IsTraceTriple c x ↔
      IsFrickeTriple t t t t (f x.1) (f x.2.1) (f x.2.2) := by
  rw [Canon.UnorientedVirtualTangleDiagram.IsTraceTriple, IsFrickeTriple, ← map_eq_zero_iff f hf,
    ← sub_eq_zero (a := _ + _)]
  refine Eq.congr_left ?_
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, ← ht]
  ring

end Published3.Links
