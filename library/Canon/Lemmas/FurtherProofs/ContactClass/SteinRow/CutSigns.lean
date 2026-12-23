/-
Two cut functions of one connected curve count crossings equally up to one sign.
-/
import Canon.Lemmas.FloerAnalysis.ISO.CutFunction
import Mathlib.Topology.ExtendFrom

/-!
# The sign between two cut functions of one curve

Near each of its points a two-sided curve `C` has two sides, and a cut function of `C` jumps by
one from one side to the other.  For two cut functions `c` and `c'` either the difference or the
sum extends continuously over `C` near a given point, and never both.  If `C` is connected, the
same case holds along all of `C`, so the two cut functions count the crossings of every path
equally, up to one sign.

## Main results

* `FloerAnalysis.Isotopy.exists_crossing_eq_mul`: the crossing numbers differ by one sign.
-/

open Set Filter Topology

namespace FloerAnalysis.Isotopy

variable {X : Type*} [TopologicalSpace X] {C : Set X} {c c' : X → ℝ}

/-- The points near which the function `f`, given off `C`, has a continuous extension. -/
private def extensionPoints (C : Set X) (f : X → ℝ) : Set X :=
  {p | ∃ W : Set X, IsOpen W ∧ p ∈ W ∧ ∃ k : X → ℝ, ContinuousOn k W ∧ ∀ x ∈ W \ C, k x = f x}

/-- These points form an open set. -/
private theorem isOpen_extensionPoints (C : Set X) (f : X → ℝ) :
    IsOpen (extensionPoints C f) := by
  refine isOpen_iff_mem_nhds.2 fun p ⟨W, hW, hpW, k, hk, hkf⟩ => ?_
  filter_upwards [hW.mem_nhds hpW] with q hq
  exact ⟨W, hW, hq, k, hk, hkf⟩

/-- A cut function has no continuous extension near a point of the curve. -/
private theorem notMem_extensionPoints (h : IsCutFunction C c) {p : X} (hp : p ∈ C) :
    p ∉ extensionPoints C c := by
  rintro ⟨W, hW, hpW, k, hk, hkc⟩
  obtain ⟨U, Up, Um, g, hU, hpU, hUW, -, -, -, -, hd, hun, hclp, hclm, hg, hgp, hgm⟩ :=
    h.sides p hp W (hW.mem_nhds hpW)
  have hcont : ContinuousAt (fun x => g x - k x) p :=
    (hg.continuousAt (hU.mem_nhds hpU)).sub (hk.continuousAt (hW.mem_nhds hpW))
  have h1 : g p - k p = 1 := by
    have : Tendsto (fun x => g x - k x) (𝓝[Up] p) (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hxU := hun.subset (Or.inl hx)
      rw [hgp x hx, hkc x ⟨hUW hxU.1, hxU.2⟩]
      ring
    have hne : (𝓝[Up] p).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hclp
    exact tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds) this
  have h0 : g p - k p = 0 := by
    have : Tendsto (fun x => g x - k x) (𝓝[Um] p) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hxU := hun.subset (Or.inr hx)
      rw [hgm x ⟨hxU.1, fun h' => disjoint_left.1 hd h' hx⟩, hkc x ⟨hUW hxU.1, hxU.2⟩]
      ring
    have hne : (𝓝[Um] p).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hclm
    exact tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds) this
  linarith

/-- Near a point of the curve the difference or the sum of two cut functions extends. -/
private theorem mem_extensionPoints_or (h : IsCutFunction C c) (h' : IsCutFunction C c') {p : X}
    (hp : p ∈ C) : p ∈ extensionPoints C (fun x => c x - 1 * c' x) ∨
      p ∈ extensionPoints C (fun x => c x - -1 * c' x) := by
  obtain ⟨U, Up, Um, g, hU, hpU, -, hUp, hUm, -, -, hd, hun, hclp, hclm, hg, hgp, hgm⟩ :=
    h.sides p hp univ univ_mem
  obtain ⟨U', Up', Um', g', hU', hpU', hUU, -, -, hcp', hcm', hd', hun', -, -, hg', hgp', hgm'⟩ :=
    h'.sides p hp U (hU.mem_nhds hpU)
  have hsub : Up' ∪ Um' ⊆ Up ∪ Um := by
    rw [hun, hun']
    exact sdiff_subset_sdiff_left hUU
  have hside : ∀ {S : Set X}, IsPreconnected S → S ⊆ Up ∪ Um → S ⊆ Up ∨ S ⊆ Um := fun hS hS' =>
    isPreconnected_iff_subset_of_disjoint.1 hS Up Um hUp hUm hS' (by
      rw [hd.inter_eq, inter_empty])
  obtain ⟨x, hxU, hx⟩ := mem_closure_iff.1 hclp U' hU' hpU'
  obtain ⟨y, hyU, hy⟩ := mem_closure_iff.1 hclm U' hU' hpU'
  have hx' : x ∈ Up' ∪ Um' := hun'.symm.subset ⟨hxU, (hun.subset (Or.inl hx)).2⟩
  have hy' : y ∈ Up' ∪ Um' := hun'.symm.subset ⟨hyU, (hun.subset (Or.inr hy)).2⟩
  have hm' : ∀ x ∈ Um', x ∈ U' \ Up' := fun x hx =>
    ⟨(hun'.subset (Or.inr hx)).1, fun h => disjoint_left.1 hd' h hx⟩
  have hm : ∀ x ∈ Um, x ∈ U \ Up := fun x hx =>
    ⟨(hun.subset (Or.inr hx)).1, fun h => disjoint_left.1 hd h hx⟩
  rcases hside hcp' (subset_union_left.trans hsub) with h1 | h1 <;>
    rcases hside hcm' (subset_union_right.trans hsub) with h2 | h2
  · exact (disjoint_left.1 hd (hy'.elim (fun h => h1 h) fun h => h2 h) hy).elim
  · refine Or.inl ⟨U', hU', hpU', fun x => g x - g' x, (hg.mono hUU).sub hg', fun x hx => ?_⟩
    beta_reduce
    rcases hun'.symm.subset hx with hx | hx
    · rw [hgp x (h1 hx), hgp' x hx]
      ring
    · rw [hgm x (hm x (h2 hx)), hgm' x (hm' x hx)]
      ring
  · refine Or.inr ⟨U', hU', hpU', fun x => g x + g' x - 1,
      ((hg.mono hUU).add hg').sub continuousOn_const, fun x hx => ?_⟩
    beta_reduce
    rcases hun'.symm.subset hx with hx | hx
    · rw [hgm x (hm x (h1 hx)), hgp' x hx]
      ring
    · rw [hgp x (h2 hx), hgm' x (hm' x hx)]
      ring
  · exact (disjoint_left.1 hd hx (hx'.elim (fun h => h1 h) fun h => h2 h)).elim

/-- If `c - e c'` extends over the curve, the crossing numbers differ by the factor `e`. -/
private theorem crossing_eq_mul (h : IsCutFunction C c) (h' : IsCutFunction C c') {e : ℤ}
    (hC : C ⊆ extensionPoints C fun x => c x - e * c' x) {x y : X} (γ : Path x y) (hx : x ∉ C)
    (hy : y ∉ C) : crossing h γ = e * crossing h' γ := by
  have hoff : ∀ z ∉ C, Tendsto (fun x => c x - e * c' x) (𝓝[Cᶜ] z) (𝓝 (c z - e * c' z)) :=
    fun z hz => ((h.continuousOn z hz).sub (continuousWithinAt_const.mul (h'.continuousOn z hz)))
  set k := extendFrom Cᶜ fun x => c x - e * c' x with hk
  have hkc : Continuous k := by
    refine continuous_extendFrom h.dense_compl fun z => ?_
    by_cases hz : z ∈ C
    · obtain ⟨W, hW, hzW, f, hf, hfc⟩ := hC hz
      refine ⟨f z, ((hf.continuousAt (hW.mem_nhds hzW)).tendsto.mono_left
        nhdsWithin_le_nhds).congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hW.mem_nhds hzW)]
        with w h1 h2 using hfc w ⟨h2, h1⟩
    · exact ⟨_, hoff z hz⟩
  have hkeq : ∀ z ∉ C, k z = c z - e * c' z := fun z hz =>
    extendFrom_eq (h.dense_compl z) (hoff z hz)
  have hcoe : ∀ z, ((k z : ℝ) : AddCircle (1 : ℝ)) + e • (c' z : AddCircle (1 : ℝ)) =
      (c z : AddCircle (1 : ℝ)) := by
    have h1 : Continuous fun z => ((k z : ℝ) : AddCircle (1 : ℝ)) +
        e • (c' z : AddCircle (1 : ℝ)) :=
      ((AddCircle.continuous_mk' 1).comp hkc).add (h'.continuous_coe.const_smul e)
    refine fun z => congrFun (h1.ext_on h.dense_compl h.continuous_coe fun w hw => ?_) z
    show ((k w : ℝ) : AddCircle (1 : ℝ)) + e • (c' w : AddCircle (1 : ℝ)) = _
    rw [hkeq w hw, ← AddCircle.coe_zsmul, ← AddCircle.coe_add, zsmul_eq_mul, sub_add_cancel]
  set l := (AddCircle.isCoveringMap_coe (1 : ℝ)).liftPath (h'.circleMap.comp γ.toContinuousMap)
    (c' x) (by simp) with hl
  have hl' : ∀ t, (l t : AddCircle (1 : ℝ)) = h'.circleMap (γ t) := fun t =>
    congrFun ((AddCircle.isCoveringMap_coe (1 : ℝ)).liftPath_lifts _ _ _) t
  have hm : Continuous fun t => k (γ t) + e * l t :=
    (hkc.comp γ.continuous).add (continuous_const.mul l.continuous)
  rw [crossing, crossing, change_eq_sub h'.circleMap γ l hl',
    change_eq_sub h.circleMap γ ⟨_, hm⟩ fun t => ?_]
  · simp only [ContinuousMap.coe_mk, γ.source, γ.target, hkeq x hx, hkeq y hy]
    ring
  · rw [IsCutFunction.circleMap_apply, ← hcoe, ← IsCutFunction.circleMap_apply h', ← hl' t]
    simp [← zsmul_eq_mul]

/-- **Crossing numbers up to sign.**  Two cut functions of one connected curve count the
crossings of every path between points off the curve equally, up to one sign. -/
theorem exists_crossing_eq_mul {X : Type*} [TopologicalSpace X] {C : Set X} (hC : IsConnected C)
    {c c' : X → ℝ} (h : IsCutFunction C c) (h' : IsCutFunction C c') :
    ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ ∀ {x y : X} (γ : Path x y), x ∉ C → y ∉ C →
      crossing h' γ = e * crossing h γ := by
  have hdisj : C ∩ (extensionPoints C (fun x => c x - 1 * c' x) ∩
      extensionPoints C fun x => c x - -1 * c' x) = ∅ := by
    refine eq_empty_of_forall_notMem fun p ⟨hp, ⟨W, hW, hpW, k, hk, hkf⟩,
      ⟨W', hW', hpW', k', hk', hkf'⟩⟩ => notMem_extensionPoints h hp
        ⟨W ∩ W', hW.inter hW', ⟨hpW, hpW'⟩, fun x => (k x + k' x) / 2,
          ((hk.mono inter_subset_left).add (hk'.mono inter_subset_right)).div_const 2,
          fun x hx => ?_⟩
    beta_reduce
    rw [hkf x ⟨hx.1.1, hx.2⟩, hkf' x ⟨hx.1.2, hx.2⟩]
    ring
  rcases isPreconnected_iff_subset_of_disjoint.1 hC.isPreconnected _ _
    (isOpen_extensionPoints C _) (isOpen_extensionPoints C _)
    (fun p hp => mem_extensionPoints_or h h' hp) hdisj with hs | hs
  · refine ⟨1, Or.inl rfl, fun γ hx hy => ?_⟩
    have := crossing_eq_mul h h' (e := 1) (by simpa using hs) γ hx hy
    rw [this]
    simp
  · refine ⟨-1, Or.inr rfl, fun γ hx hy => ?_⟩
    have := crossing_eq_mul h h' (e := -1) (by simpa using hs) γ hx hy
    rw [this]
    simp

end FloerAnalysis.Isotopy
