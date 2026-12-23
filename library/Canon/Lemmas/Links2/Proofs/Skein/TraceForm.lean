/-
The trace form of a representation on the skein module at `A = -1`, in the two parts of the library.
-/
import Canon.Lemmas.Links2.Proofs.Skein.LinkTrace
import Canon.Lemmas.Links2.Proofs.Skein.SkeinModule
import Canon.Other.Proofs.Lemmas.Skein.TraceMap.Existence
import Canon.Published2.SkeinTrace

/-!
# The trace form of a representation

A representation of the fundamental group of an oriented three-manifold in `SL₂` has a trace along
every framed link, and this defines a linear map on the skein module at `A = -1`.  In the proofs it
is `Canon.Skein.traceForm`, on the skein module of framed links given by curves with vector fields;
officially it is `Published2.SkeinTrace.traceForm`, on the skein module of unions of annuli.

## Main results

* `Published2.Links.Skein.traceForm_mk_eq`: the values on framed links agree.
* `Published2.Links.Skein.traceForm_moduleEquiv`: the two linear maps agree.
-/

open scoped Manifold ContDiff MatrixGroups

namespace Published2.Links.Skein

open LinkClass _root_.Skein.OtherBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [PathConnectedSpace M] {x : M} (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3)
  (S : Type*) [CommRing S] {R : Type*} [CommRing R] [Algebra S R]
  (ρ : FundamentalGroup M x →* SL(2, R))

/-- **The values of the two trace forms on framed links agree**: on the class of a framed link given
by curves with vector fields the trace form of the proofs has the value of the official one on the
class of every union of annuli whose isotopy class corresponds. -/
theorem traceForm_mk_eq (L : Canon.FramedLink I M) (K : _root_.Skein.FramedLink I M)
    (h : linkClassEquiv o hE (Canon.LinkClass.mk L) =
      Quotient.mk (_root_.Skein.FramedLink.isotopySetoid I M) K) :
    Canon.Skein.traceForm ρ o.toOther (Canon.SkeinModule.mk o.toOther S (-1) L) =
      SkeinTrace.traceForm o x S ρ (_root_.Skein.SkeinModule.mk o S (-1) K) := by
  obtain ⟨L', hL, hL'⟩ := exists_isIsotopic_isInterior L
  have e : Canon.LinkClass.mk L = Canon.LinkClass.mk L' := Quotient.sound hL
  have e' : Canon.SkeinModule.mk o.toOther S (-1) L = Canon.SkeinModule.mk o.toOther S (-1) L' :=
    congrArg (fun c => Submodule.Quotient.mk (Finsupp.single c 1)) e
  rw [e, linkClassEquiv_mk o hE hL'] at h
  obtain ⟨k, c, hc⟩ := K.exists_hasCores
  choose γ hγ using fun i => FundamentalGroup.exists_representsLoop x (c i)
  rw [e', Canon.Skein.traceForm_mk, linkTrace_eq_prod ρ hL' h hc hγ]
  exact (Classical.choose_spec (SkeinTrace.existsUnique_traceForm o x S ρ).exists
    k K c hc γ hγ).symm

/-- **The two trace forms agree**: under the isomorphism of the skein modules the trace form of the
proofs is the official one, for every representation over every commutative ring. -/
theorem traceForm_moduleEquiv [SecondCountableTopology M] :
    Canon.Skein.traceForm ρ o.toOther =
      SkeinTrace.traceForm o x S ρ ∘ₗ (SkeinModule.moduleEquiv o hE S (-1)).toLinearMap :=
  Canon.SkeinModule.hom_ext fun L => by
    obtain ⟨K, hK⟩ := Quotient.exists_rep (linkClassEquiv o hE (Canon.LinkClass.mk L))
    rw [traceForm_mk_eq o hE S ρ L K hK.symm, LinearMap.comp_apply, LinearEquiv.coe_coe,
      SkeinModule.moduleEquiv_mk o hE S (-1) L K hK.symm]

end Published2.Links.Skein
