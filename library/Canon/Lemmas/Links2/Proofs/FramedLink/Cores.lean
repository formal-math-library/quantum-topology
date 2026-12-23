/-
The curves of a framed link as centre lines of annuli.
-/
import Canon.Lemmas.Links2.Proofs.FramedLink.Basic
import Canon.Skein.Cores

/-!
# The curves of a framed link as centre lines of annuli

The loops along the centre lines of a union of disjoint annuli, `Skein.FramedLink.HasCores`, are
the curves, `Canon.FramedLink.curve`, of the framed links that the annuli thicken.

## Main results

* `Published2.Links.FramedLink.Thickens.hasCores`: the curves of a link are centre lines of annuli
  that thicken it.
* `Published2.Links.FramedLink.hasCores_iff`: all centre lines are of this kind.
-/

open scoped Manifold ContDiff

namespace Published2.Links.FramedLink

open _root_.Skein _root_.Skein.OtherBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The curves of a framed link are centre lines of the annuli that thicken it. -/
theorem Thickens.hasCores {K : _root_.Skein.FramedLink I M} {L : Canon.FramedLink I M}
    (h : Thickens K L) {c : Fin L.numComponents → C(Circle, M)}
    (hc : ∀ i s, c i (Circle.exp (2 * Real.pi * s)) = L.curve i s) : K.HasCores c := by
  obtain ⟨b, hb, hK, hL⟩ := h
  exact ⟨b, hb, hK, fun i s => (hc i s).trans (congrArg Bundle.TotalSpace.proj (hL i s)).symm⟩

/-- The loops `c i` are centre lines of the components of `K` exactly when they run along the
curves of a framed link that `K` thickens. -/
theorem hasCores_iff {n : ℕ} {K : _root_.Skein.FramedLink I M} {c : Fin n → C(Circle, M)} :
    K.HasCores c ↔ ∃ (u : Fin n → ℝ → TangentBundle I M) (hu : Canon.IsFramedLinkBand u),
      Thickens K ⟨n, u, hu⟩ ∧
      ∀ i s, c i (Circle.exp (2 * Real.pi * s)) = Canon.FramedLink.curve ⟨n, u, hu⟩ i s :=
  ⟨fun ⟨b, hb, hK, hc⟩ => ⟨_, (bandLink hb.isBandGerm).isFramedLinkBand,
    ⟨b, hb, hK, fun _ _ => rfl⟩, hc⟩, fun ⟨_, _, h, hc⟩ => h.hasCores hc⟩

end Published2.Links.FramedLink
