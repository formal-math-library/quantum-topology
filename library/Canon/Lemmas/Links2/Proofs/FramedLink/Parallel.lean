/-
Parallel copies of a framed link as cables of its annuli.
-/
import Canon.Bridge.Proofs.Export.Skein.SpaceThreading
import Canon.Lemmas.Links2.Proofs.FramedLink.Basic

/-!
# Parallel copies of a framed link as cables

The chosen parallel copies `Canon.FramedLink.parallel` of a family of curves with a vector field
are, up to isotopy, the cable `Skein.cable` of the annuli along these curves with the same
multiplicities.

## Main results

* `Published2.Links.FramedLink.linkClass_parallel`: the isotopy classes agree.
* `Published2.Links.FramedLink.isotopicB_cable`: annuli that thicken the parallel copies are
  isotopic to the cable.
-/

open scoped Manifold ContDiff

namespace Published2.Links.FramedLink

open _root_.Skein _root_.Skein.OtherBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The parallel copies of a framed link with multiplicities `k` are isotopic to the cable, with
the same multiplicities, of any annuli that have the link as their framed cores. -/
theorem linkClass_parallel {L : Canon.FramedLink I M} {b : Fin L.numComponents → ℝ × ℝ → M}
    (hb : IsBandFamily I b)
    (hL : ∀ i t, tangentMap 𝓘(ℝ, ℝ × ℝ) I (b i) ⟨(t, 0), ((0 : ℝ), (1 : ℝ))⟩ = L.band i t)
    (k : Fin L.numComponents → ℕ) :
    linkClass (L.parallel k) = Quotient.mk (FramedLink.isotopySetoid I M) (cable I b k) := by
  obtain ⟨n, u, hu⟩ := L
  change Fin n → ℝ × ℝ → M at b
  change Fin n → ℕ at k
  obtain rfl : u = fun i t => tangentMap 𝓘(ℝ, ℝ × ℝ) I (b i) ⟨(t, 0), ((0 : ℝ), (1 : ℝ))⟩ :=
    funext fun i => funext fun t => (hL i t).symm
  obtain ⟨P, hP, h, -⟩ := Export.exists_isParallelCopies_linkClass_cable hb k
  rw [← h]
  exact linkClass_eq_of_isIsotopic
    (((Canon.bandCoreLink hb).isParallelCopies_parallel k).isIsotopic hP)

/-- Annuli that thicken the parallel copies of a framed link are isotopic to the cable of annuli
that thicken the link. -/
theorem isotopicB_cable {L : Canon.FramedLink I M} {b : Fin L.numComponents → ℝ × ℝ → M}
    (hb : IsBandFamily I b)
    (hL : ∀ i t, tangentMap 𝓘(ℝ, ℝ × ℝ) I (b i) ⟨(t, 0), ((0 : ℝ), (1 : ℝ))⟩ = L.band i t)
    (k : Fin L.numComponents → ℕ) {K : _root_.Skein.FramedLink I M}
    (hK : Thickens K (L.parallel k)) : K.IsotopicB (cable I b k) :=
  Quotient.exact (hK.linkClass_eq.symm.trans (linkClass_parallel hb hL k))

end Published2.Links.FramedLink
