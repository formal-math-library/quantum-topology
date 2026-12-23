/-
Threading a framed link with a polynomial for each component.
-/
import Canon.Bridge.Proofs.Export.Skein.ModuleThreading
import Canon.Export.Skein.ColouredLink
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SectorTrace.TubeColours

/-!
# Threading one component of a framed link

The proofs thread a framed link with one polynomial for each component and regard the result as a
linear map of the polynomial on one of them.  The values of this map are the official coloured links
`Export.colouredLink`.

## Main statements

* `Published2.Links.Skein.skeinModuleEquiv_threadAt`
-/

open scoped Manifold ContDiff
open Skein Skein.OtherBridge

namespace Published2.Links.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SecondCountableTopology M]

/-- **Threading one component of a framed link**, in an oriented three-manifold without boundary:
whatever the bands `b` whose middle curves are the components of `K`, framed across the band, the
comparison of skein modules sends `Canon.SkeinModule.threadAt K P c p` to the official coloured link
`Export.colouredLink` with the polynomial `p` on the component `c` and the polynomials of `P` on the
other components. -/
theorem skeinModuleEquiv_threadAt (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3)
    {R : Type*} [CommRing R] (A : Rˣ) (K : Canon.FramedLink I M)
    {b : Fin K.numComponents → ℝ × ℝ → M} (hb : IsBandFamily I b)
    (hK : ∀ c t, K.band c t = Canon.bandLongitude I (b c) 0 t)
    (P : Fin K.numComponents → Polynomial R) (c : Fin K.numComponents) (p : Polynomial R) :
    skeinModuleEquiv o hE R A (Canon.SkeinModule.threadAt (o := o.toOther) (A := A) K P c p) =
      Export.colouredLink o A (Function.update P c p) b := by
  have e : K = Canon.bandCoreLink hb := by
    obtain ⟨n, B, hB⟩ := K
    congr
    exact funext fun c => funext fun t => hK c t
  have h : ∀ (K' : Canon.FramedLink I M) (hn : K'.numComponents = K.numComponents)
      (_ : K' = Canon.bandCoreLink hb) (Q : Fin K.numComponents → Polynomial R),
      skeinModuleEquiv o hE R A
        (Canon.SkeinModule.threadEach o.toOther A K' fun i => Q (Fin.cast hn i)) =
      Export.colouredLink o A Q b := by
    rintro _ hn rfl Q
    exact (Export.skeinModuleEquiv_threadEach o hE A hb Q).trans (if_pos hb).symm
  exact h K rfl e (Function.update P c p)

end Published2.Links.Skein
