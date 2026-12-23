/-
Extension of gauge transformations from small holes along strata which have ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Compactness.EndExtension

/-!
# Points whose strata have ends

Over an orbifold with cylindrical ends gauge transformations extend from small holes at the points
whose strata have ends.  Other components of the strata may be compact.

## Main result

* `FurtherProofs.Orbifold.IsEndSystem.hasOuterExtension_of_mem`
-/

open Set

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} {τ : M → ℝ}
  {Φ : κ → T.End J} [T2Space M]

/-- **Gauge transformations extend from small holes** at a point whose component of the strata has
an end. -/
theorem IsEndSystem.hasOuterExtension_of_mem (h : IsEndSystem τ Φ) {x : M}
    (hτ : ∀ U : Set M, IsClopenOnStrata I U → x ∈ U → ∃ y ∈ U, 0 < τ y) {F : QuaternionBundle T}
    {F' : ∀ k, QuaternionBundle (Φ k).frame}
    (hF : ∀ k, (F' k).cylinder.toMetricBundle.IsIdentification F.toMetricBundle (Φ k).map) :
    F.HasOuterExtension x where
  not_isClopenOnStrata hx := by
    obtain ⟨_, rfl, hy⟩ := hτ _ hx (mem_singleton x)
    obtain ⟨k, p, hp, rfl⟩ := h.exists_map_eq hy
    exact MetricFrame.End.not_isClopenOnStrata hp hx
  exists_extension := by
    by_contra hx
    obtain ⟨y, hy, hy0⟩ := hτ _ F.isClopenOnStrata_extendsFrom.compl hx
    obtain ⟨k, p, hp, rfl⟩ := h.exists_map_eq hy0
    refine hy (MetricFrame.End.extendsFrom (fun c hc => ?_) (hF k) hp)
    -- the later part of the end is closed
    convert (isClosed_le (continuous_const (y := c)) h.contMDiff.continuous).sdiff
      (isOpen_biUnion fun m (_ : m ≠ k) => (Φ m).map.open_target) using 1
    ext x
    refine ⟨?_, fun ⟨hx, hxk⟩ => ?_⟩
    · rintro ⟨p, hp, rfl⟩
      have hp' := ((Φ k).mem_source_map p).2 (hc.trans_le hp)
      exact ⟨hp.trans_eq (h.apply_map k p hp').symm, fun h1 =>
        let ⟨m, hm, hpm⟩ := mem_iUnion₂.1 h1
        disjoint_left.1 (h.disjoint hm) hpm ((Φ k).map.map_source hp')⟩
    · obtain ⟨m, q, hq, rfl⟩ := h.exists_map_eq (hc.trans_le hx)
      obtain rfl : m = k := of_not_not fun hm =>
        hxk (mem_biUnion (show m ∈ {m | m ≠ k} from hm) ((Φ m).map.map_source hq))
      exact ⟨q, hx.trans_eq (h.apply_map m q hq), rfl⟩

end FurtherProofs.Orbifold
