/-
The orbit map is smooth in the orbifold charts of sections.
-/
import Canon.Lemmas.Geometry.Manifold.Slice.OrbifoldChart

/-!
# The orbit map in the charts of sections

Near a point whose orbit meets a section, the orbit map lifts to a smooth map into the cover of the
chart: an element of the group moves the point to the section, and the parameter of the section is
smooth around it.

## Main result

* `FurtherNotions.ReducedAtlas.exists_contMDiffOn_proj`.
-/

open Filter
open scoped Manifold ContDiff Topology

namespace FurtherNotions.ReducedAtlas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [MulAction G M] {n : ℕ} {K : Subgroup G} {S : Set M} {Q : Type*} [TopologicalSpace Q]
  {q : S → Q}

/-- Near a point whose orbit lies in the chart of a section, the orbit map lifts to a smooth map
into the cover. -/
theorem exists_contMDiffOn_proj (hq : Manifold.IsOrbitMap J K S q)
    (c : Manifold.OrbifoldSection I J (EuclideanSpace ℝ (Fin n)) K S) {z : S}
    (hz : q z ∈ (c.chart hq).domain) :
    ∃ U ∈ 𝓝 (z : M), ∃ s : M → (c.chart hq).cover, ContMDiffOn J (𝓡 n) ∞ s U ∧
      ∀ p : S, (p : M) ∈ U → q p = (c.chart hq).proj (s p) := by
  classical
  obtain ⟨⟨v, hv⟩, hvz⟩ : ∃ v, c.orbit (q := q) v = q z := hz
  obtain ⟨k, hk, hkz⟩ := (hq.apply_eq_iff _ _).1 hvz.symm
  obtain ⟨⟨-, hU⟩, hp, -⟩ := c.proj_param v hv
  have hsm : ∀ p : M, k • p ∈ c.U → ContMDiffAt J (𝓡 n) ∞ (fun p : M => c.proj (k • p)) p :=
    fun p hkp => (c.contMDiffOn_proj.contMDiffAt (c.isOpen_U.mem_nhds hkp)).comp _
      (hq.contMDiff_smul k hk).contMDiffAt
  have hnear : ∀ p : M, k • p ∈ c.U → c.proj (k • p) ∈ c.V →
      ∀ᶠ x in 𝓝 p, k • x ∈ c.U ∧ c.proj (k • x) ∈ c.V := fun p hkp hkV =>
    ((hq.contMDiff_smul k hk).continuous.continuousAt.eventually_mem
      (c.isOpen_U.mem_nhds hkp)).and
        ((hsm p hkp).continuousAt.eventually_mem (c.isOpen_V.mem_nhds hkV))
  refine ⟨{p | k • p ∈ c.U ∧ c.proj (k • p) ∈ c.V},
    hnear z (hkz ▸ hU) (by rwa [hkz, hp]),
    fun p => if h : c.proj (k • p) ∈ c.V then ⟨_, h⟩ else ⟨v, hv⟩, fun p hkp => ?_,
    fun p hkp => ?_⟩
  · refine ((ContMDiffAt.subtypeVal_comp_iff _ _ _).1
      ((hsm p hkp.1).congr_of_eventuallyEq ?_)).contMDiffWithinAt
    filter_upwards [hnear p hkp.1 hkp.2] with x hx
    exact congrArg Subtype.val (dif_pos hx.2)
  · obtain ⟨hpV, hs, hsp⟩ := c.shift_smul_param _ ⟨hq.smul_mem k hk p p.2, hkp.1⟩
    refine Eq.trans ?_ (congrArg (c.orbit (q := q)) (dif_pos hpV).symm)
    exact (hq.apply_eq_iff _ _).2
      ⟨_, mul_mem (inv_mem hs) hk, by rw [mul_smul, inv_smul_eq_iff, hsp]⟩

end FurtherNotions.ReducedAtlas
