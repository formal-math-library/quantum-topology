/-
The normal cone of the zeros of a section in charts.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.ObstructionChart.NormalCone

/-!
# The normal cone in charts

In charts a section of an orbibundle is a function with values in a complex vector space.  The
vectors of the normal cone of its zeros are, up to the group of the chart, the limits of multiples
of values of this function.

## Main results

* `GromovWitten.Orbibundle.toFun_mem_normalCone_iff`: the normal cone in charts.
-/

open Set Filter Topology Bornology StableMappingClass.Moduli

noncomputable section

namespace GromovWitten.Orbibundle

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B] {D v : ℕ}
  {chart : B → OrbifoldChart D B} {w : Fin v → ℕ} {F : Orbibundle chart w} {s : X → F.Total}

/-- If the points of a chart of an orbibundle converge in the total space, then those of one
translate converge in the chart. -/
private theorem exists_tendsto_of_toFun {α : Type*} {U : Ultrafilter α} {b : B}
    {q : α → (Fin D → ℂ) × (Fin v → ℂ)} (hq : ∀ᶠ a in U, (q a).1 ∈ (F.chartAt b).source)
    {z : (Fin D → ℂ) × (Fin v → ℂ)} (hz : z.1 ∈ (F.chartAt b).source)
    (h : Tendsto (fun a => (F.chartAt b).toFun (q a)) U (𝓝 ((F.chartAt b).toFun z))) :
    ∃ γ, Tendsto q U (𝓝 ((chart b).act γ z.1, (F.chartAt b).rep γ z.2)) := by
  by_contra! hU
  simp_rw [tendsto_def] at hU
  push Not at hU
  choose N hN hNU using hU
  have h1 : ∀ᶠ q in 𝓝 z, ∀ γ, ((chart b).act γ q.1, (F.chartAt b).rep γ q.2) ∈ N γ :=
    eventually_all.2 fun γ => (((chart b).act γ).continuous.fst'.prodMk
      ((F.chartAt b).rep γ).continuous.snd').continuousAt (hN γ)
  have h2 : ∀ᶠ a in U, ∀ γ, q a ∉ N γ :=
    eventually_all.2 fun γ => Ultrafilter.compl_mem_iff_notMem.2 (hNU γ)
  obtain ⟨a, ha, ⟨q', ⟨hq', hq's⟩, hqq'⟩, haN⟩ :=
    (hq.and ((h.eventually_mem (F.mem_nhds_image hz h1)).and h2)).exists
  obtain ⟨γ, hγ, hγ'⟩ := ((F.chartAt b).eq_iff _ hq's.1 _ ha _ _).1 hqq'
  have h3 : ((chart b).act γ q'.1, (F.chartAt b).rep γ q'.2) = q a := Prod.ext hγ hγ'
  exact haN γ (h3 ▸ hq' γ)

/-- **The normal cone in charts.**  Let `p` be a chart of the space, and let the section be the
function `g` in a chart of the bundle.  A vector `y` lies in the normal cone exactly if, up to the
group of the chart, it is a limit of the values of `c • g` for `c → ∞`. -/
theorem toFun_mem_normalCone_iff {Z : Type*} [TopologicalSpace Z] {p : Z → X} {z : Z}
    (hp : map p (𝓝 z) = 𝓝 (p z)) {b : B} {u : Z → Fin D → ℂ} {g : Z → Fin v → ℂ}
    (hu : ContinuousAt u z) (hz : u z ∈ (F.chartAt b).source)
    (h : ∀ᶠ z' in 𝓝 z, s (p z') = (F.chartAt b).toFun (u z', g z')) {y : Fin v → ℂ} :
    (p z, (F.chartAt b).toFun (u z, y)) ∈ F.normalCone s ↔ ∃ γ, (chart b).act γ (u z) = u z ∧
      MapClusterPt ((F.chartAt b).rep γ y) (𝓝 z ×ˢ cobounded ℂ) fun q => q.2 • g q.1 := by
  have hs : ∀ᶠ z' in 𝓝 z, u z' ∈ (F.chartAt b).source :=
    hu.eventually_mem ((F.chartAt b).isOpen_source.mem_nhds hz)
  have h1 : MapClusterPt ((F.chartAt b).toFun (u z, y)) (𝓝 (p z) ×ˢ cobounded ℂ)
      (fun q => F.unweighted.scale q.2 (s q.1)) ↔ MapClusterPt ((F.chartAt b).toFun (u z, y))
        (𝓝 z ×ˢ cobounded ℂ) fun q => (F.chartAt b).toFun (u q.1, q.2 • g q.1) := by
    rw [← hp, prod_map_left]
    refine mapClusterPt_comp.symm.trans (EventuallyEq.mapClusterPt_iff ?_)
    filter_upwards [(h.and hs).prod_inl _] with q hq
    exact (congrArg _ hq.1).trans (F.unweighted_scale_toFun hq.2 _ _)
  rw [mem_normalCone_iff, h1]
  constructor
  · intro h
    obtain ⟨U, hU, h⟩ := mapClusterPt_iff_ultrafilter.1 h
    have h2 : ∀ᶠ q : Z × ℂ in U, u q.1 ∈ (F.chartAt b).source := hU (hs.prod_inl (cobounded ℂ))
    obtain ⟨γ, hγ⟩ := exists_tendsto_of_toFun h2 hz h
    exact ⟨γ, tendsto_nhds_unique hγ.fst_nhds (hu.tendsto.comp (tendsto_fst.mono_left hU)),
      mapClusterPt_iff_ultrafilter.2 ⟨U, hU, hγ.snd_nhds⟩⟩
  · rintro ⟨γ, hγ, h⟩
    obtain ⟨U, hU, h⟩ := mapClusterPt_iff_ultrafilter.1 h
    rw [((F.chartAt b).eq_iff _ hz _ hz _ _).2 ⟨γ, hγ, rfl⟩]
    exact mapClusterPt_iff_ultrafilter.2 ⟨U, hU, (((F.chartAt b).continuousOn.continuousAt
      (((F.chartAt b).isOpen_source.prod isOpen_univ).mem_nhds ⟨hz, mem_univ _⟩)).tendsto.comp
        ((hu.tendsto.comp (tendsto_fst.mono_left hU)).prodMk_nhds h))⟩

end GromovWitten.Orbibundle

end
