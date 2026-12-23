/-
The weak topology and the compact-open topology.
-/
import Canon.Published2.WeakTopology
import Mathlib.Topology.CompactOpen

/-!
# The weak topology and the compact-open topology

The weak topology on differentiable maps is finer than the compact-open topology, and for maps of
class `C⁰` it is the compact-open topology.

## Main results

* `Published2.WeakTopology.continuous_toContinuousMap`
* `Published2.WeakTopology.zero_eq_induced`
-/

open Set Metric Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace Published2.WeakTopology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {r : ℕ∞}

/-- A `C^r` map as a continuous map. -/
def toContinuousMap (f : C^r⟮I, M; I', N⟯) : C(M, N) :=
  ⟨f, f.contMDiff.continuous⟩

theorem norm_iteratedFDerivWithin_zero_sub (F G : E → E') (s : Set E) (p : E) :
    ‖iteratedFDerivWithin ℝ 0 F s p - iteratedFDerivWithin ℝ 0 G s p‖ = ‖F p - G p‖ := by
  rw [iteratedFDerivWithin_zero_eq_comp, iteratedFDerivWithin_zero_eq_comp, Function.comp_apply,
    Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map]

/-- **The weak topology is finer than the compact-open topology.** -/
theorem continuous_toContinuousMap [LocallyCompactSpace M] :
    Continuous[weakTopology I M I' N r, _]
      (toContinuousMap (I := I) (I' := I') (M := M) (N := N)) := by
  let := weakTopology I M I' N r
  refine ContinuousMap.continuous_compactOpen.2 fun K hK U hU =>
    isOpen_iff_mem_nhds.2 fun f hf => ?_
  refine hK.induction_on (p := fun A => ∀ᶠ g : C^r⟮I, M; I', N⟯ in 𝓝 f, MapsTo g A U)
    (.of_forall fun g => mapsTo_empty _ _) (fun A B hAB hB => hB.mono fun g hg => hg.mono_left hAB)
    (fun A B hA hB => (hA.and hB).mono fun g hg => hg.1.union hg.2) fun z hz => ?_
  have hO : (extChartAt I z).source ∩ f ⁻¹' ((extChartAt I' (f z)).source ∩ U) ∈ 𝓝 z :=
    inter_mem (extChartAt_source_mem_nhds z) (f.contMDiff.continuous.continuousAt.preimage_mem_nhds
      (inter_mem (extChartAt_source_mem_nhds _) (hU.mem_nhds (hf hz))))
  obtain ⟨C, hCz, hCO, hC⟩ := local_compact_nhds hO
  obtain ⟨u, hu, hu'⟩ := continuousOn_iff'.1 (continuousOn_extChartAt_symm (I := I') (f z)) U hU
  have hfC : ∀ w ∈ C, extChartAt I' (f z) (f w) ∈ u := fun w hw =>
    (hu'.subset ⟨mem_preimage.2 (((extChartAt I' (f z)).left_inv (hCO hw).2.1).symm ▸ (hCO hw).2.2),
      (extChartAt I' (f z)).map_source (hCO hw).2.1⟩).1
  obtain ⟨ε, hε, h⟩ := (hC.image_of_continuousOn ((continuousOn_extChartAt (I := I') (f z)).comp
    f.contMDiff.continuous.continuousOn fun w hw => (hCO hw).2.1)).exists_thickening_subset_open hu
      (image_subset_iff.2 hfC)
  refine ⟨C, mem_nhdsWithin_of_mem_nhds hCz, mem_of_superset (IsOpen.mem_nhds (.basic _
    ⟨f, z, f z, C, 0, ε, hC, fun w hw => (hCO hw).1, fun w hw => (hCO hw).2.1, zero_le, hε, rfl⟩)
      ⟨fun w hw => (hCO hw).2.1, fun w _ j _ => by simpa using hε⟩) fun g hg w hw => ?_⟩
  have hd := hg.2 w hw 0 le_rfl
  rw [norm_iteratedFDerivWithin_zero_sub] at hd
  simp only [Function.comp_apply, (extChartAt I z).left_inv (hCO hw).1] at hd
  have hg' := hu'.symm.subset ⟨h (mem_thickening_iff.2
    ⟨_, mem_image_of_mem _ hw, (dist_eq_norm _ _).trans_lt hd⟩),
      (extChartAt I' (f z)).map_source (hg.1 hw)⟩
  exact (extChartAt I' (f z)).left_inv (hg.1 hw) ▸ hg'.1

/-- **The weak topology on maps of class `C⁰`** is the compact-open topology. -/
theorem zero_eq_induced [LocallyCompactSpace M] : weakTopology I M I' N 0 =
    .induced (toContinuousMap (I := I) (I' := I') (M := M) (N := N)) inferInstance := by
  refine le_antisymm continuous_toContinuousMap.le_induced (le_generateFrom ?_)
  rintro _ ⟨f, x, y, K, k, ε, hK, hKx, hKy, hk, hε, rfl⟩
  obtain rfl : k = 0 := by simpa using hk
  let O : Set (M × N) := ((f ∘ Prod.fst) ⁻¹' (extChartAt I' y).source ∩
    Prod.snd ⁻¹' (extChartAt I' y).source) ∩
      (fun p => extChartAt I' y p.2 - extChartAt I' y (f p.1)) ⁻¹' ball 0 ε
  have hO : IsOpen O := by
    have hf : Continuous f := f.contMDiff.continuous
    refine ContinuousOn.isOpen_inter_preimage (.sub ?_ ?_)
      (((isOpen_extChartAt_source y).preimage (hf.comp continuous_fst)).inter
        ((isOpen_extChartAt_source y).preimage continuous_snd)) isOpen_ball
    · exact (continuousOn_extChartAt y).comp continuous_snd.continuousOn fun p hp => hp.2
    · exact (continuousOn_extChartAt y).comp (hf.comp continuous_fst).continuousOn fun p hp => hp.1
  have hev : Continuous fun q : C(M, N) × M => (q.2, q.1 q.2) :=
    continuous_snd.prodMk continuous_eval
  refine ⟨{h | ∀ z ∈ K, (z, h z) ∈ O}, isOpen_iff_mem_nhds.2 fun h hh =>
    hK.eventually_forall_of_forall_eventually fun z hz =>
      (hO.preimage hev).mem_nhds (x := (h, z)) (hh z hz), Set.ext fun g => ?_⟩
  have e : ∀ z ∈ K, ‖iteratedFDerivWithin ℝ 0 (extChartAt I' y ∘ g ∘ (extChartAt I x).symm)
      (extChartAt I x).target (extChartAt I x z) -
        iteratedFDerivWithin ℝ 0 (extChartAt I' y ∘ f ∘ (extChartAt I x).symm)
          (extChartAt I x).target (extChartAt I x z)‖ =
      ‖extChartAt I' y (g z) - extChartAt I' y (f z)‖ := fun z hz => by
    rw [norm_iteratedFDerivWithin_zero_sub]
    simp only [Function.comp_apply, (extChartAt I x).left_inv (hKx hz)]
  constructor
  · exact fun h => ⟨fun z hz => (h z hz).1.2, fun z hz j hj => by
      obtain rfl := Nat.le_zero.1 hj
      exact (e z hz).trans_lt (mem_ball_zero_iff.1 (h z hz).2)⟩
  · exact fun h z hz => ⟨⟨hKy hz, h.1 hz⟩,
      mem_ball_zero_iff.2 ((e z hz).symm.trans_lt (h.2 z hz 0 le_rfl))⟩

end Published2.WeakTopology

end
