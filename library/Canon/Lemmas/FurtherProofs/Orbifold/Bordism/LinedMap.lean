/-
Maps of a manifold which keep a field of lines, as maps of an orbifold which contains it.
-/
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.LineSections
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Oriented
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.AgreeAt
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.LinedParts

/-!
# Maps which keep lines

An open part of an orbifold is a manifold with the bundle of a field of complex lines.  Maps of this
manifold which keep the orientation and the lines keep the bundle over the orbifold.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.exists_agreesAt_of_consistsOf`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}
  {T : MetricFrame I X n} {S : InstantonKnot.MetricFrame I M n}
  {F : QuaternionBundle T} {G : InstantonKnot.QuaternionBundle S} {m : ℕ}
  {P : M → Matrix (Fin m) (Fin m) ℂ} {e : M → X}

/-- **Maps which keep the lines** keep the bundle over an orbifold which contains the manifold. -/
theorem QuaternionBundle.exists_agreesAt_of_consistsOf (hF : F.IsWindow G.toMetricBundle e)
    (hr : (proj : Cover I X → X) ⁻¹' range e ⊆ regular) (hG : G.ConsistsOf P)
    {o : Manifold.Orientation I M} (hS : S.IsOriented o) {c : M → M} {z : M}
    (hc : IsLocalDiffeomorphAt I I ∞ c z) (ho : o.PreservesAt o c z)
    (hP : ∀ᶠ w in 𝓝 z, P (c w) = P w) :
    ∃ J : X → X, F.AgreesAt F.toMetricBundle J (e z) ∧ ∀ᶠ w in 𝓝 z, J (e w) = e (c w) := by
  have : Nonempty M := ⟨z⟩
  obtain ⟨D, hD, hDo, hzD⟩ := eventually_nhds_iff.1
    (hP.and (ho.eventually (hc.contMDiffAt.of_le (by simp))))
  obtain ⟨Φ, hΦ, hcΦ⟩ := hc
  let j := Φ.toOpenPartialHomeomorph.restrOpen D hDo
  have hj (x : M) (hx : x ∈ j.source) : c x = j x := hcΦ hx.1
  have hj' : S.IsPositive S j := hS.isPositive hS (Φ.contMDiffOn_toFun.mono fun x hx => hx.1)
    (Φ.contMDiffOn_invFun.mono fun x hx => hx.1) fun x hx =>
      (hD x hx.2).2.congr_of_eventuallyEq (by
        filter_upwards [j.open_source.mem_nhds hx] with y hy using hj y hy)
  obtain ⟨J, W, h1, h2, h3, -, h4⟩ := exists_isCovered_of_isLineBy hF hF hr hr hG hG hj'
    fun x hx => hj x hx ▸ (hD x hx.2).1
  refine ⟨J, ⟨J, h1 ▸ mem_image_of_mem e ⟨hΦ, hzD⟩, .rfl, h3, fun y hy => ?_⟩, ?_⟩
  · obtain ⟨d, R, hd⟩ := h4 y hy
    refine ⟨d, R, hd.toIsLift, hd.isCovered, fun hz hz' => (hd.apply_eq hz hz').trans ?_⟩
    obtain ⟨x, hx, hx'⟩ := h1.subset (hd.proj_mem_source hz)
    rw [← hx', (h2 x hx).2]
    rfl
  · filter_upwards [j.open_source.mem_nhds ⟨hΦ, hzD⟩] with w hw
    rw [(h2 w hw).1, hj w hw]

end FurtherProofs.Orbifold
