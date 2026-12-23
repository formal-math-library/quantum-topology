/-
Functions with their peaks on loops and saddles only.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.LegendrianPage.PeakFunction
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.PageComponents
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.SurfaceRibbon
import Canon.Lemmas.FurtherProofs.ContactClass.PageFunction.Proofs.Existence

/-!
# Functions with their peaks on loops exist

Loops in the part of a closed surface where a function is positive are the peaks of a function with
only saddles elsewhere in this part.  Near the loops it is a constant minus a distance from them.

## Main results

* `FurtherProofs.ContactClass.IsPositiveSystem.exists_isPeakFunction`: the function.
-/

open Set Function Filter Topology Canon
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

/-- A smooth function that is constant before `e / 4` and `1 + e - t` after `e / 2`. -/
theorem exists_descending {e : ℝ} (he : 0 < e) : ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧
    (∀ t < e / 4, ψ t = 1 + e) ∧ (∀ t, e / 2 ≤ t → ψ t = 1 + e - t) ∧ ∀ t < e / 2, 1 < ψ t := by
  let β : ℝ → ℝ := fun t => Real.smoothTransition (4 * t / e - 1)
  have h0 : ∀ t < e / 4, β t = 0 := fun t ht => Real.smoothTransition.zero_of_nonpos (by
    rw [sub_nonpos, div_le_one he]
    linarith)
  have h1 : ∀ t, e / 2 ≤ t → β t = 1 := fun t ht => Real.smoothTransition.one_of_one_le (by
    rw [le_sub_iff_add_le, le_div_iff₀ he]
    linarith)
  refine ⟨fun t => 1 + e - t * β t, ?_, fun t ht => by simp [h0 t ht],
    fun t ht => by simp [h1 t ht], fun t ht => ?_⟩
  · have : ContDiff ℝ ∞ β := Real.smoothTransition.contDiff.comp (by fun_prop)
    fun_prop
  · have h2 : 0 ≤ β t := Real.smoothTransition.nonneg _
    have h3 : β t ≤ 1 := Real.smoothTransition.le_one _
    nlinarith

/-- In an open part of a locally connected space the components are neighbourhoods. -/
theorem exists_subset_isPreconnected {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]
    {P : Set X} (hP : IsOpen P) (B : Set X) {z : X} (hz : z ∈ P) :
    ∃ K ⊆ P, IsPreconnected K ∧ ∀ᶠ y in 𝓝 z, y ∈ P ∪ B → y ∈ K :=
  ⟨_, connectedComponentIn_subset _ z, isPreconnected_connectedComponentIn, mem_of_superset
    (hP.connectedComponentIn.mem_nhds (mem_connectedComponentIn hz)) fun _ hy _ => hy⟩

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [T2Space X]
  {κ : Type} {S : κ → ℝ × ℝ → X} {Γ V : Set X} {ε ρ : ℝ} {f : X → ℝ}

/-- Closed rings about the loops are closed. -/
theorem IsSurfaceRibbon.isClosed_ring
    (hf : IsSurfaceRibbon (E := EuclideanSpace ℝ (Fin 2)) S Γ V ε ρ f) {r : ℝ} (hr : r ≤ ε) :
    IsClosed {y ∈ V | f y ≤ r} := by
  have h1 : {y ∈ V | f y ≤ r} = {y ∈ V | f y ≤ ε} ∩ f ⁻¹' Iic r :=
    Subset.antisymm (fun y hy => ⟨⟨hy.1, hy.2.trans hr⟩, hy.2⟩) fun y hy => ⟨hy.1.1, hy.2⟩
  exact h1 ▸ hf.isCompact.isClosed.inter (isClosed_Iic.preimage hf.continuous)

/-- A part of the surface has no component in a thin ring about the loops: there the distance from
the loops has no maximum. -/
theorem IsSurfaceRibbon.exists_mem_connectedComponentIn
    (hf : IsSurfaceRibbon (E := EuclideanSpace ℝ (Fin 2)) S Γ V ε ρ f) {P : Set X} (hP : IsOpen P)
    (hVP : V ⊆ P) {e : ℝ} (he : 0 < e) (heε : e < ε) {x : X} (hx : x ∈ P \ {y ∈ V | f y ≤ e}) :
    ∃ z ∈ connectedComponentIn (P \ {y ∈ V | f y ≤ e}) x, z ∉ {y ∈ V | f y < ε} := by
  have : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) X
  by_contra! hD
  have hS := hP.sdiff (hf.isClosed_ring heε.le)
  set D := connectedComponentIn (P \ {y ∈ V | f y ≤ e}) x with hDdef
  have hxD : x ∈ D := mem_connectedComponentIn hx
  have hV : closure D ⊆ {y ∈ V | f y ≤ ε} :=
    closure_minimal (fun y hy => ⟨(hD y hy).1, (hD y hy).2.le⟩) hf.isCompact.isClosed
  obtain ⟨u, hu, hmax⟩ := (hf.isCompact.of_isClosed_subset isClosed_closure hV).exists_isMaxOn
    ⟨x, subset_closure hxD⟩ hf.continuous.continuousOn
  have hue : e < f u := lt_of_lt_of_le (not_le.1 fun h => hx.2 ⟨(hD x hxD).1, h⟩)
    (hmax (subset_closure hxD))
  have hu0 := he.trans hue
  have huV := (hV hu).1
  have huS : u ∈ P \ {y ∈ V | f y ≤ e} := ⟨hVP huV, fun h => h.2.not_gt hue⟩
  have huD : D ∈ 𝓝 u := by
    obtain ⟨y, hyu, hyD⟩ := mem_closure_iff.1 hu _ hS.connectedComponentIn
      (mem_connectedComponentIn huS)
    rw [hDdef, connectedComponentIn_eq hyD, ← connectedComponentIn_eq hyu]
    exact hS.connectedComponentIn.mem_nhds (mem_connectedComponentIn huS)
  refine hf.mfderiv_ne_zero u huV hu0 ?_
  rw [((hf.contMDiffAt u huV hu0).mdifferentiableAt (by simp)).mfderiv]
  have h1 : IsLocalMax (f ∘ (extChartAt (𝓡 2) u).symm) (extChartAt (𝓡 2) u u) := by
    have h2 := continuousAt_extChartAt_symm (I := 𝓡 2) u
    rw [ContinuousAt, extChartAt_to_inv] at h2
    simpa [IsLocalMax, IsMaxFilter] using
      h2.eventually (hmax.isLocalMax (mem_of_superset huD subset_closure))
  rw [modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  exact h1.fderiv_eq_zero

variable [CompactSpace X] {h : X → ℝ} {g : κ → ℝ → X} {w : X} {χ : ℂ → X} {a : κ × Bool → ℂ}
  (hg : IsPositiveSystem h g w χ a S)
include hg

/-- The part where the function is positive is joined to the zeros off a thin ring about the loops
too. -/
theorem IsPositiveSystem.exists_ring (hh : Continuous h) (hε : 0 < ε)
    (hf : IsSurfaceRibbon (E := EuclideanSpace ℝ (Fin 2)) S (⋃ i, g i '' Icc 0 1) V ε ρ f)
    (hV : V ⊆ {y | 0 < h y}) : ∃ e > 0, e < ε ∧ ∀ x ∈ {y | 0 < h y} \ {y ∈ V | f y ≤ e},
      ∃ y ∈ closure (connectedComponentIn ({y | 0 < h y} \ {y ∈ V | f y ≤ e}) x), h y = 0 := by
  have : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) X
  obtain ⟨t, ht, hjoin⟩ := exists_forall_isPreconnected (Y := univ) (B := {y | h y ≤ 0})
    (Γ := ⋃ i, g i '' Icc 0 1) (K := fun t => {y ∈ V | f y ≤ min t (ε / 2)})
    (W := {y ∈ V | f y < ε}ᶜ) (fun s t hst y hy => ⟨hy.1, hy.2.trans (min_le_min_right _ hst)⟩)
    (fun z hz => by
      have hK : ∀ t, IsClosed {y ∈ V | f y ≤ min t (ε / 2)} := fun t =>
        hf.isClosed_ring ((min_le_right _ _).trans (half_le_self hε.le))
      by_cases hzV : z ∈ V
      · have h1 : 0 < f z := (hf.nonneg z).lt_of_ne' fun h => hz.2 ((hf.eq_zero_iff z hzV).1 h)
        exact ⟨f z / 2, half_pos h1, fun h =>
          (half_lt_self h1).not_ge (h.2.trans (min_le_left _ _)), hK _⟩
      · exact ⟨1, one_pos, fun h => hzV h.1, hK _⟩)
    (fun z _ N hN => by
      obtain ⟨C, ⟨hC, hzC, hCc⟩, hCN⟩ :=
        (LocallyConnectedSpace.open_connected_basis z).mem_iff.1 hN
      exact ⟨C, fun y hy => ⟨hCN hy, trivial⟩, hCc.isPreconnected,
        mem_of_superset (hC.mem_nhds hzC) fun y hy _ => hy⟩)
    (hf.isOpen.inter (isOpen_lt hf.continuous continuous_const)).isClosed_compl.isCompact
    (fun x hx => by
      have hxΓ : x ∉ ⋃ i, g i '' Icc 0 1 := fun h =>
        hx ⟨hf.subset h, ((hf.eq_zero_iff x (hf.subset h)).2 h).trans_lt hε⟩
      rcases le_or_gt (h x) 0 with h0 | h0
      · exact ⟨{x}, singleton_subset_iff.2 ⟨trivial, hxΓ⟩, isPreconnected_singleton, rfl, x, rfl,
          h0⟩
      · obtain ⟨C, hC, hCc, hxC, y, hy, hy0⟩ := hg.exists_reaching x h0 hxΓ
        exact ⟨C, fun y hy => ⟨trivial, (hC hy).2⟩, hCc, hxC, y, hy, hy0.le⟩)
  have he : 0 < min t (ε / 2) := lt_min ht (half_pos hε)
  have heε : min t (ε / 2) < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
  have hpos : IsOpen {y | 0 < h y} := isOpen_lt continuous_const hh
  refine ⟨min t (ε / 2), he, heε, fun x hx => ?_⟩
  obtain ⟨z, hz, hzε⟩ := hf.exists_mem_connectedComponentIn hpos hV he heε hx
  obtain ⟨K, hK, hKc, hzK, hKB⟩ := hjoin z hzε
  obtain ⟨y, hy, hy0⟩ := nonempty_closure_connectedComponentIn_inter
    (S := {y | 0 < h y} \ {y ∈ V | f y ≤ min t (ε / 2)}) hKc
    (fun y hy => (lt_or_ge 0 (h y)).imp (fun h => ⟨h, (hK hy).2⟩) id) hzK
    (connectedComponentIn_subset _ x hz) hKB fun z hz =>
      exists_subset_isPreconnected (hpos.sdiff (hf.isClosed_ring heε.le)) _ hz
  rw [← connectedComponentIn_eq hz] at hy
  refine ⟨y, hy, le_antisymm hy0 (closure_minimal (t := {y | 0 ≤ h y}) (fun y hy => ?_)
    (isClosed_le continuous_const hh) hy)⟩
  exact le_of_lt (show 0 < h y from (connectedComponentIn_subset _ x hy).1)

/-- **Functions with their peaks on loops.**  Loops in the part of a closed surface where a function
with regular value `0` is positive are the peaks of a function with only saddles elsewhere in this
part. -/
theorem IsPositiveSystem.exists_isPeakFunction [IsManifold (𝓡 2) ∞ X] [Finite κ] [Nonempty κ]
    (hh : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ h) (hreg : ∀ y, h y = 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) h y ≠ 0)
    (hc : IsPreconnected {y | 0 < h y}) :
    ∃ c ν, IsPeakFunction h (⋃ i, g i '' Icc 0 1) c ν := by
  have hpos : IsOpen {y | 0 < h y} := isOpen_lt continuous_const hh.continuous
  obtain ⟨V, ε, ρ, f, hVh, hε, -, -, hf⟩ := hg.toIsLoopSystem.exists_isSurfaceRibbon
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) (hpos.mem_nhdsSet.2 (iUnion_subset fun i => by
      rintro _ ⟨u, -, rfl⟩
      exact hg.pos i u)) one_pos
  obtain ⟨e, he, heε, hlow⟩ := hg.exists_ring hh.continuous hε hf hVh
  set Γ := ⋃ i, g i '' Icc 0 1 with hΓ
  set C := {y ∈ V | f y ≤ e}
  have hC : IsClosed C := hf.isClosed_ring heε.le
  have hΓC : Γ ⊆ C := fun x hx =>
    ⟨hf.subset hx, ((hf.eq_zero_iff x (hf.subset hx)).2 hx).trans_le he.le⟩
  -- near the loops the function is a constant minus `f`
  have hfs : ∀ x ∈ V, x ∉ Γ → 0 < f x := fun x hx hxΓ =>
    (hf.nonneg x).lt_of_ne' fun h => hxΓ ((hf.eq_zero_iff x hx).1 h)
  have hfd : ∀ x ∈ V, 0 < f x → ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun y => 1 + e - f y) x ∧
      mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun y => 1 + e - f y) x ≠ 0 := fun x hx hx0 => by
    have h1 := hf.contMDiffAt x hx hx0
    refine ⟨contMDiffAt_const.sub h1, fun h2 => hf.mfderiv_ne_zero x hx hx0 ?_⟩
    have h3 := mfderiv_sub (mdifferentiableAt_const (c := 1 + e)) (h1.mdifferentiableAt (by simp))
    exact (sub_eq_zero.1 (h3.symm.trans h2)).symm.trans mfderiv_const
  obtain ⟨ψ, hψ, hψ0, hψ1, hψ2⟩ := exists_descending he
  have hψf : ∀ x, e / 2 < f x → ψ ∘ f =ᶠ[𝓝 x] fun y => 1 + e - f y := fun x hx => by
    filter_upwards [hf.continuous.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    exact hψ1 _ hy.le
  have hψe : ∀ t, 1 ≤ ψ t ↔ t ≤ e := fun t => by
    rcases lt_or_ge t (e / 2) with h1 | h1
    · exact iff_of_true (hψ2 t h1).le (by linarith)
    · rw [hψ1 t h1]
      constructor <;> intro <;> linarith
  obtain ⟨μ, hμ, hμC, hμh, hμI, hμs⟩ := exists_saddleFunction (R := h) (C := C)
    (U := {y ∈ V | f y < ε}) (m := ψ ∘ f) hh hreg hC (fun x hx => hVh hx.1)
    (hf.isOpen.inter (isOpen_lt hf.continuous continuous_const))
    (fun x hx => ⟨hx.1, hx.2.trans_lt heε⟩)
    (fun x hx => by
      refine ContMDiffAt.contMDiffWithinAt ?_
      rcases (hf.nonneg x).eq_or_lt with h0 | h0
      · refine (contMDiffAt_const (c := 1 + e)).congr_of_eventuallyEq ?_
        filter_upwards [hf.continuous.continuousAt.eventually (gt_mem_nhds
          (h0.symm.trans_lt (show 0 < e / 4 by positivity)))] with y hy
        exact hψ0 _ hy
      · exact hψ.contDiffAt.contMDiffAt.comp x (hf.contMDiffAt x hx.1 h0))
    (fun x hx => ⟨fun h => (hψe _).2 h.2, fun h => ⟨hx.1, (hψe _).1 h⟩⟩)
    (fun x hx hx1 => by
      have h1 : e / 2 < f x := by
        by_contra! h1
        rcases h1.lt_or_eq with h1 | h1
        · exact (hψ2 _ h1).ne' hx1
        · linarith [(hψ1 _ h1.ge).symm.trans hx1]
      rw [(hψf x h1).mfderiv_eq]
      exact (hfd x hx.1 ((half_pos he).trans h1)).2)
    (fun x hx hxC => hlow x ⟨hx, hxC⟩)
    (fun x hx hxC => by
      have : LocallyConnectedSpace X :=
        ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) X
      obtain ⟨i⟩ := ‹Nonempty κ›
      exact nonempty_closure_connectedComponentIn_inter hc
        (fun y hy => (em (y ∈ C)).symm.imp (fun h => ⟨hy, h⟩) id) hx ⟨hx, hxC⟩
        ⟨g i 0, hg.pos i 0, hΓC (mem_iUnion.2 ⟨i, 0, by norm_num, rfl⟩)⟩
        fun z hz => exists_subset_isPreconnected (hpos.sdiff hC) _ hz)
  classical
  have hin : ∀ x ∈ C, C.piecewise (fun y => 1 + e - f y) μ =ᶠ[𝓝 x] fun y => 1 + e - f y :=
    fun x hx => by
      rcases hx.2.lt_or_eq with h1 | h1
      · filter_upwards [hf.isOpen.mem_nhds hx.1, hf.continuous.continuousAt.eventually
          (gt_mem_nhds h1)] with y hyV hy
        exact piecewise_eq_of_mem _ _ _ ⟨hyV, hy.le⟩
      · filter_upwards [hμC x hx, hψf x (by linarith)] with y hy hy'
        by_cases hyC : y ∈ C
        · exact piecewise_eq_of_mem _ _ _ hyC
        · rw [piecewise_eq_of_notMem _ _ _ hyC, hy, hy']
  have hout : ∀ x ∉ C, C.piecewise (fun y => 1 + e - f y) μ =ᶠ[𝓝 x] μ := fun x hx => by
    filter_upwards [hC.isOpen_compl.mem_nhds hx] with y hy using piecewise_eq_of_notMem _ _ _ hy
  have hμ1 : ∀ x ∉ C, μ x < 1 := fun x hx => by
    rcases lt_or_ge 0 (h x) with h0 | h0
    · exact (hμI x h0 hx).2
    · rw [(hμh x h0).eq_of_nhds]
      linarith
  refine ⟨1 + e, C.piecewise (fun y => 1 + e - f y) μ,
    { continuous := continuous_iff_continuousAt.2 fun x => ?_
      le := fun x => ?_
      eq_iff := fun x => ?_
      contMDiffAt := fun x hx => ?_
      eventuallyEq := fun x hx => (hout x fun h => hx.not_gt (hVh h.1)).trans (hμh x hx)
      pos := fun x hx => ?_
      exists_saddle := fun q hq hqΓ h0 => exists_saddleChart ?_ }⟩
  · by_cases hx : x ∈ C
    · exact (continuous_const.sub hf.continuous).continuousAt.congr (hin x hx).symm
    · exact hμ.continuous.continuousAt.congr (hout x hx).symm
  · by_cases hx : x ∈ C
    · rw [(hin x hx).eq_of_nhds]
      linarith [hf.nonneg x]
    · rw [(hout x hx).eq_of_nhds]
      linarith [hμ1 x hx]
  · by_cases hx : x ∈ C
    · rw [(hin x hx).eq_of_nhds, sub_eq_self, hf.eq_zero_iff x hx.1]
    · rw [(hout x hx).eq_of_nhds]
      exact iff_of_false (by linarith [hμ1 x hx]) fun h => hx (hΓC h)
  · by_cases hxC : x ∈ C
    · exact (hfd x hxC.1 (hfs x hxC.1 hx)).1.congr_of_eventuallyEq (hin x hxC)
    · exact hμ.contMDiffAt.congr_of_eventuallyEq (hout x hxC)
  · by_cases hxC : x ∈ C
    · rw [(hin x hxC).eq_of_nhds]
      linarith [hxC.2]
    · rw [(hout x hxC).eq_of_nhds]
      exact (hμI x hx hxC).1
  · by_cases hqC : q ∈ C
    · rw [(hin q hqC).mfderiv_eq] at h0
      exact absurd h0 (hfd q hqC.1 (hfs q hqC.1 hqΓ)).2
    · rw [(hout q hqC).mfderiv_eq] at h0
      exact (HandleCalculus.Cerf.hasMorseIndex_congr (hout q hqC)).2 (hμs q hq hqC h0)

end FurtherProofs.ContactClass
