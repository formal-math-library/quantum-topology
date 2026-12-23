/-
The normal cone of the zeros of a section of an orbibundle.
-/
import Canon.Lemmas.GromovWitten.Orbibundle.Topology
import Canon.Lemmas.GromovWitten.Orbibundle.Unweighted
import Canon.Lemmas.GromovWitten.VirtualClass.ObstructionChart.Basic

/-!
# The normal cone of the zeros of a section

Let `s` be a section of a bundle `F`, pulled back to a space `X`.  The multiples `c • s` have the
same zeros, and for `c → ∞` their graphs tend to the normal cone of the zeros, a cone in the
restriction of `F` to the zeros.

## Main definitions

* `GromovWitten.Orbibundle.normalCone`: the normal cone of the zeros of a section.
* `GromovWitten.ObstructionChart.normalCone`: the cone of a chart of an obstruction theory.

## Main results

* `GromovWitten.Orbibundle.apply_eq_zero_of_mem_normalCone`: it lies over the zeros.
* `GromovWitten.Orbibundle.scale_mem_normalCone`: it is a cone.
* `GromovWitten.Orbibundle.mem_normalCone_iff_of_nhds_le_map`: where the section is a submersion it
  is the whole bundle.
* `GromovWitten.Orbibundle.mem_normalCone_iff_of_eventually_mem`: where the section is zero it is
  the zero section.
* `GromovWitten.ObstructionChart.act_mem_normalCone`: the cone of a chart is invariant under the
  action.
-/

open Set Filter Topology Bornology StableMappingClass.Moduli

noncomputable section

namespace GromovWitten

namespace Orbibundle

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B] {D v : ℕ}
  {chart : B → OrbifoldChart D B} {w : Fin v → ℕ} (F : Orbibundle chart w) (s : X → F.Total)

/-- The **normal cone** of the zeros of a section `s` of the bundle `F`, pulled back to the space
`X`: the limits of the graphs of the multiples `c • s` for `c → ∞`. -/
def normalCone : Set (X × F.Total) :=
  ⋂ r : ℝ, closure {p | ∃ c : ℂ, r ≤ ‖c‖ ∧ F.unweighted.scale c (s p.1) = p.2}

variable {F s} {x : X} {y : F.Total}

/-- The vectors of the normal cone are the limits of multiples of values of the section. -/
theorem mem_normalCone_iff : (x, y) ∈ F.normalCone s ↔
    MapClusterPt y (𝓝 x ×ˢ cobounded ℂ) fun q => F.unweighted.scale q.2 (s q.1) := by
  have hb := (𝓝 x).basis_sets.prod (hasBasis_cobounded_norm (E := ℂ))
  simp only [normalCone, mem_iInter, mem_closure_iff_nhds]
  refine ⟨fun h => mapClusterPt_iff_frequently.2 fun O hO => hb.frequently_iff.2 fun i hi => ?_,
    fun h r T hT => ?_⟩
  · obtain ⟨p, hp, c, hc, h⟩ := h i.2 _ (prod_mem_nhds hi.1 hO)
    exact ⟨(p.1, c), ⟨hp.1, hc⟩, by simpa only [h] using hp.2⟩
  · obtain ⟨N, hN, O, hO, hT⟩ := mem_nhds_prod_iff.1 hT
    obtain ⟨q, hq, h⟩ := hb.frequently_iff.1 (mapClusterPt_iff_frequently.1 h O hO)
      (i := (N, r)) ⟨hN, trivial⟩
    exact ⟨(q.1, _), hT ⟨hq.1, h⟩, q.2, hq.2, rfl⟩

/-- The normal cone is closed. -/
theorem isClosed_normalCone : IsClosed (F.normalCone s) :=
  isClosed_iInter fun _ => isClosed_closure

/-- **The graphs of the multiples tend to the normal cone**: in a compact set, the graph of `c • s`
lies near the normal cone when `c` is large. -/
theorem exists_forall_graph_mem {T N : Set (X × F.Total)} (hT : IsCompact T) (hN : IsOpen N)
    (h : F.normalCone s ∩ T ⊆ N) : ∃ r : ℝ, ∀ c : ℂ, r ≤ ‖c‖ → ∀ x,
      (x, F.unweighted.scale c (s x)) ∈ T → (x, F.unweighted.scale c (s x)) ∈ N := by
  obtain ⟨r, hr⟩ := (hT.diff hN).elim_directed_family_closed
    (fun r : ℝ => closure {p | ∃ c : ℂ, r ≤ ‖c‖ ∧ F.unweighted.scale c (s p.1) = p.2})
    (fun _ => isClosed_closure)
    (eq_empty_of_forall_notMem fun p hp => hp.1.2 (h ⟨hp.2, hp.1.1⟩))
    (directed_of_isDirected_le fun _ _ hr =>
      closure_mono fun _ ⟨c, hc, hp⟩ => ⟨c, hr.trans hc, hp⟩)
  exact ⟨r, fun c hc x hx => by_contra fun hn =>
    eq_empty_iff_forall_notMem.1 hr _ ⟨⟨hx, hn⟩, subset_closure ⟨c, hc, rfl⟩⟩⟩

private theorem scale_inv_scale {c : ℂ} (hc : c ≠ 0) (y : F.Total) :
    F.unweighted.scale c⁻¹ (F.unweighted.scale c y) = y :=
  (F.unweighted.mul_scale _ _ _).symm.trans
    ((congrArg (F.unweighted.scale · y) (inv_mul_cancel₀ hc)).trans (F.unweighted.one_scale _))

/-- **The normal cone lies over the zeros of the section.** -/
theorem apply_eq_zero_of_mem_normalCone [T2Space B] (hs : ContinuousAt s x)
    (h : (x, y) ∈ F.normalCone s) : s x = F.zero (F.proj y) := by
  have := F.t2Space
  obtain ⟨U, hU, h⟩ := mapClusterPt_iff_ultrafilter.1 (mem_normalCone_iff.1 h)
  have h1 : Tendsto (fun q : X × ℂ => s q.1) U (𝓝 (s x)) :=
    (hs.tendsto.comp tendsto_fst).mono_left hU
  have h2 : Tendsto (fun q : X × ℂ => q.2) U (cobounded ℂ) := tendsto_snd.mono_left hU
  refine tendsto_nhds_unique h1 (Tendsto.congr' ?_
    (F.unweighted.zero_scale y ▸ (F.unweighted.continuous_scale.tendsto (0, y)).comp
      ((tendsto_inv₀_cobounded.comp h2).prodMk_nhds h)))
  filter_upwards [h2.eventually (eventually_ne_cobounded 0)] with q hq
  exact scale_inv_scale hq _

/-- The zero vectors over the zeros of the section lie in the normal cone. -/
theorem mk_apply_mem_normalCone (h : s x ∈ range F.zero) : (x, s x) ∈ F.normalCone s := by
  obtain ⟨b, hb⟩ := h
  refine mem_iInter.2 fun r => subset_closure ⟨(|r| : ℝ), ?_, ?_⟩
  · simpa using le_abs_self r
  · change F.unweighted.scale _ (s x) = s x
    rw [← hb]
    exact F.unweighted.scale_zero _ b

/-- **The normal cone is a cone**: it contains the multiples of its vectors. -/
theorem scale_mem_normalCone (h : (x, y) ∈ F.normalCone s) (t : ℂ) :
    (x, F.unweighted.scale t y) ∈ F.normalCone s := by
  have hc : Continuous fun t : ℂ => (x, F.unweighted.scale t y) := continuous_const.prodMk
    (F.unweighted.continuous_scale.comp (continuous_id.prodMk continuous_const))
  have key : ({0}ᶜ : Set ℂ) ⊆ (fun t => (x, F.unweighted.scale t y)) ⁻¹' F.normalCone s :=
      fun t ht => by
    obtain ⟨U, hU, h⟩ := mapClusterPt_iff_ultrafilter.1 (mem_normalCone_iff.1 h)
    have h1 : Tendsto (fun q : X × ℂ => (q.1, t * q.2)) U (𝓝 x ×ˢ cobounded ℂ) :=
      (tendsto_fst.mono_left hU).prodMk
        ((tendsto_mul_left_cobounded ht).comp (tendsto_snd.mono_left hU))
    refine mem_normalCone_iff.2 (mapClusterPt_iff_ultrafilter.2 ⟨U.map _, h1, tendsto_map'_iff.2
      (Tendsto.congr (fun q => (F.unweighted.mul_scale t q.2 (s q.1)).symm)
        ((F.unweighted.continuous_scale.tendsto (t, y)).comp (tendsto_const_nhds.prodMk_nhds h)))⟩)
  exact (isClosed_normalCone.preimage hc).closure_subset_iff.2 key (dense_compl_singleton 0 t)

/-- **Over the points where the section is a submersion** the normal cone is the whole bundle. -/
theorem mem_normalCone_iff_of_nhds_le_map [T2Space B] (hs : ContinuousAt s x)
    (hx : s x ∈ range F.zero) (h : 𝓝 (s x) ≤ map s (𝓝 x)) :
    (x, y) ∈ F.normalCone s ↔ F.proj y = F.proj (s x) := by
  refine ⟨fun h => ?_, fun hy => mem_normalCone_iff.2 (mapClusterPt_iff_frequently.2
    fun O hO => ((𝓝 x).basis_sets.prod (hasBasis_cobounded_norm (E := ℂ))).frequently_iff.2
      fun i hi => ?_)⟩
  · rw [apply_eq_zero_of_mem_normalCone hs h, F.proj_zero]
  · have h0 : F.unweighted.scale 0 y = s x := by
      obtain ⟨b, hb⟩ := hx
      rw [← hb, F.proj_zero] at hy
      rw [← hb, ← hy]
      exact F.unweighted.zero_scale y
    have h1 : Tendsto (fun c : ℂ => F.unweighted.scale c⁻¹ y) (cobounded ℂ) (𝓝 (s x)) :=
      h0 ▸ (F.unweighted.continuous_scale.tendsto (0, y)).comp
        (tendsto_inv₀_cobounded.prodMk_nhds tendsto_const_nhds)
    obtain ⟨c, ⟨x', hx', hc⟩, hc0, hci⟩ := ((h1.eventually (h (image_mem_map hi.1))).and
      ((eventually_ne_cobounded 0).and (hasBasis_cobounded_norm.mem_of_mem hi.2))).exists
    refine ⟨(x', c), ⟨hx', hci⟩, ?_⟩
    have h2 := scale_inv_scale (inv_ne_zero hc0) y
    rw [inv_inv, ← hc] at h2
    exact (congrArg (· ∈ O) h2).mpr (mem_of_mem_nhds hO)

/-- **Where the section is zero** the normal cone is the zero section. -/
theorem mem_normalCone_iff_of_eventually_mem [T2Space B] (hs : ContinuousAt s x)
    (h : ∀ᶠ x' in 𝓝 x, s x' ∈ range F.zero) : (x, y) ∈ F.normalCone s ↔ y = s x := by
  refine ⟨fun hy => ?_, fun hy => hy ▸ mk_apply_mem_normalCone h.self_of_nhds⟩
  have := F.t2Space
  obtain ⟨U, hU, hy⟩ := mapClusterPt_iff_ultrafilter.1 (mem_normalCone_iff.1 hy)
  refine tendsto_nhds_unique hy (Tendsto.congr' ?_ ((hs.tendsto.comp tendsto_fst).mono_left hU))
  filter_upwards [(tendsto_fst.mono_left hU).eventually h] with q ⟨b, hb⟩
  change s q.1 = _
  rw [← hb]
  exact (F.unweighted.scale_zero _ b).symm

/-- Maps that respect the sections and the multiplication of vectors respect the normal cones. -/
theorem map_mem_normalCone {X' B' : Type} [TopologicalSpace X'] [TopologicalSpace B'] {D' v' : ℕ}
    {chart' : B' → OrbifoldChart D' B'} {w' : Fin v' → ℕ} {F' : Orbibundle chart' w'}
    {s' : X' → F'.Total} {f : X → X'} {g : F.Total → F'.Total} (hf : ContinuousAt f x)
    (hg : ContinuousAt g y) (hs : ∀ x, s' (f x) = g (s x))
    (hc : ∀ (c : ℂ) z, g (F.unweighted.scale c z) = F'.unweighted.scale c (g z))
    (h : (x, y) ∈ F.normalCone s) : (f x, g y) ∈ F'.normalCone s' := by
  obtain ⟨U, hU, h⟩ := mapClusterPt_iff_ultrafilter.1 (mem_normalCone_iff.1 h)
  have h1 : Tendsto (fun q : X × ℂ => (f q.1, q.2)) U (𝓝 (f x) ×ˢ cobounded ℂ) :=
    (hf.tendsto.comp (tendsto_fst.mono_left hU)).prodMk (tendsto_snd.mono_left hU)
  refine mem_normalCone_iff.2 (mapClusterPt_iff_ultrafilter.2 ⟨U.map _, h1, tendsto_map'_iff.2
    (Tendsto.congr (fun q => ?_) (hg.tendsto.comp h))⟩)
  exact (hc _ _).trans (congrArg _ (hs _).symm)

end Orbibundle

namespace ObstructionChart

variable {M B : Type} [TopologicalSpace M] [MulAction (Unit → ℂˣ) M] [TopologicalSpace B] {D : ℕ}
  {aut : M → ℕ} {chart : B → OrbifoldChart D B} {i : C(B, M)} (K : ObstructionChart aut chart i)

/-- The **cone of a chart** of an obstruction theory: the normal cone of the zeros of the section in
the space of deformations.  It lies in the bundle of obstructions over the zeros. -/
def normalCone : Set (K.deformations.Total × K.obstructions.Total) :=
  K.obstructions.normalCone K.toFun

variable {K} {x : K.deformations.Total} {y : K.obstructions.Total}

/-- The cone of a chart lies over the zeros. -/
theorem toFun_eq_zero_of_mem_normalCone [T2Space B] (h : (x, y) ∈ K.normalCone) :
    K.toFun x = K.obstructions.zero (K.deformations.proj x) := by
  have h1 := Orbibundle.apply_eq_zero_of_mem_normalCone K.toFun.continuous.continuousAt h
  rw [h1, ← K.proj_toFun, h1, K.obstructions.proj_zero]

/-- The cone of a chart lies over the base. -/
theorem proj_eq_of_mem_normalCone [T2Space B] (h : (x, y) ∈ K.normalCone) :
    K.obstructions.proj y = K.deformations.proj x := by
  rw [← K.proj_toFun, Orbibundle.apply_eq_zero_of_mem_normalCone K.toFun.continuous.continuousAt h,
    K.obstructions.proj_zero]

/-- **The cone of a chart is invariant** under the action of the multiplicative group. -/
theorem act_mem_normalCone (h : (x, y) ∈ K.normalCone) (t : ℂˣ) :
    (K.action.act t x, K.obstructionAction.act t y) ∈ K.normalCone :=
  Orbibundle.map_mem_normalCone
    (K.action.continuous_act.comp (.prodMk_right t)).continuousAt
    (K.obstructionAction.continuous_act.comp (.prodMk_right t)).continuousAt
    (fun x => K.toFun_act t x) (fun c z => K.obstructionAction.act_unweighted_scale t c z) h

end ObstructionChart

end GromovWitten
