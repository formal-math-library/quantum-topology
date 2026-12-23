import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Basic

/-!
# Families of framed manifolds with walls: pull-backs and open parts

Families of framed manifolds with walls pull back along smooth maps of the parameters, and so do
fibre bundles.  Their open parts are such families, also over a smaller set of parameters.

## Main results

* `HigherFusion.FramedFamily.IsManifold.pull`, `HigherFusion.FramedFamily.IsFibreBundle.pull`
* `HigherFusion.FramedFamily.IsManifold.inter`, `HigherFusion.FramedFamily.IsFibreBundle.inter`
-/

open Set Filter Topology
open scoped ContDiff Matrix

noncomputable section

namespace HigherFusion

variable {Q Q' : ParameterSpace}

namespace ParameterSpace

/-- Smooth functions are smooth on smaller sets. -/
theorem IsSmoothOn.mono {N : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Q.Points N → F} {S T : Set (Q.Points N)} (hf : Q.IsSmoothOn f S) (h : T ⊆ S) :
    Q.IsSmoothOn f T := fun x hx =>
  have ⟨g, hg, hfg⟩ := hf x (h hx)
  ⟨g, hg, hfg.filter_mono (nhdsWithin_mono x h)⟩

/-- The map of the coordinates of a smooth map of parameters. -/
theorem IsSmooth.contDiff_prodMk {g : Q'.Point → Q.Point} (hg : IsSmooth g) (N : ℕ) :
    ContDiff ℝ ∞ fun v : (Fin N → ℝ) × Q'.Vec => (v.1, Q.vec (g (Q'.retract v.2))) :=
  contDiff_fst.prodMk (ContDiff.comp (g := fun v => Q.vec (g (Q'.retract v))) hg contDiff_snd)

/-- Smooth functions pull back along smooth maps of the parameters. -/
theorem IsSmoothOn.pull {N : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Q.Points N → F} {S : Set (Q.Points N)} (hf : Q.IsSmoothOn f S) {g : Q'.Point → Q.Point}
    (hg : IsSmooth g) :
    Q'.IsSmoothOn (fun x => f (x.1, g x.2)) {x | (x.1, g x.2) ∈ S} := by
  intro x hx
  obtain ⟨F, hF, hfF⟩ := hf _ hx
  have hG := hg.contDiff_prodMk N
  refine ⟨fun v => F (v.1, Q.vec (g (Q'.retract v.2))), ?_, ?_⟩
  · have ht := hG.continuous.tendsto (Q'.toVec x)
    simp only [toVec, Q'.retract_vec] at ht ⊢
    filter_upwards [ht.eventually hF] with v hv
    exact ContDiffAt.comp (g := F) v hv hG.contDiffAt
  · have hc : Continuous fun y : Q'.Points N => (y.1, g y.2) :=
      continuous_fst.prodMk (hg.continuous.comp' continuous_snd)
    filter_upwards [(hc.continuousWithinAt.tendsto_nhdsWithin fun _ h => h).eventually hfF]
      with y hy
    simpa only [toVec, Q'.retract_vec] using hy

end ParameterSpace

namespace FramedFamily

open ParameterSpace (IsSmooth)

variable {W : FramedFamily Q} {B C : Set Q.Point}

/-- Charts pull back along smooth maps of the parameters. -/
theorem IsChartAt.pull {g : Q'.Point → Q.Point} (hg : IsSmooth g) {w : Q'.Points W.dim}
    {m : Set ℝ × Set ℝ} {φ : (Fin W.dim → ℝ) × Q.Vec → Fin 3 → ℝ}
    {κ : (Fin 3 → ℝ) × Q.Vec → Fin W.dim → ℝ} (h : W.IsChartAt B (w.1, g w.2) m φ κ) :
    (W.pull g).IsChartAt (g ⁻¹' B) w m (fun v => φ (v.1, Q.vec (g (Q'.retract v.2))))
      fun v => κ (v.1, Q.vec (g (Q'.retract v.2))) := by
  have hc : Continuous fun y : Q'.Points W.dim => (y.1, g y.2) :=
    continuous_fst.prodMk (hg.continuous.comp' continuous_snd)
  have hG := hg.contDiff_prodMk W.dim
  have hG' := hg.contDiff_prodMk 3
  have ht := hG.continuous.tendsto (Q'.toVec w)
  have ht' := hG'.continuous.tendsto
    (φ ((Q'.toVec w).1, Q.vec (g (Q'.retract (Q'.toVec w).2))), Q'.vec w.2)
  simp only [ParameterSpace.toVec, Q'.retract_vec] at ht ht'
  refine ⟨h.mem_wallModels, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [ParameterSpace.toVec, Q'.retract_vec]
  · filter_upwards [ht.eventually h.contDiffAt] with v hv
    exact ContDiffAt.comp (g := φ) v hv hG.contDiffAt
  · filter_upwards [ht'.eventually h.contDiffAt_symm] with v hv
    exact ContDiffAt.comp (g := κ) v hv hG'.contDiffAt
  · exact ht'.eventually h.left_inv
  · exact (hc.tendsto w).eventually h.mem_space
  · exact (hc.tendsto w).eventually h.mem_wall

/-- Families of manifolds pull back along smooth maps of the parameters. -/
theorem IsManifold.pull (h : W.IsManifold B) {g : Q'.Point → Q.Point} (hg : IsSmooth g) :
    (W.pull g).IsManifold (g ⁻¹' B) where
  exists_isChartAt w hw := by
    obtain ⟨m, φ, κ, hc⟩ := h.exists_isChartAt _ hw
    exact ⟨m, _, _, hc.pull hg⟩
  subset _ hw := h.subset hw
  continuousOn := h.continuousOn.comp (continuous_fst.prodMk
    (hg.continuous.comp' continuous_snd)).continuousOn fun _ hw => hw
  injOn _ hw := h.injOn _ hw
  eq_zero _ hw := h.eq_zero _ hw

/-- Fibre bundles pull back along smooth maps of the parameters. -/
theorem IsFibreBundle.pull (h : W.IsFibreBundle B) {g : Q'.Point → Q.Point} (hg : IsSmooth g) :
    (W.pull g).IsFibreBundle (g ⁻¹' B) := by
  intro b hb
  obtain ⟨O, hO, τ, σ, hτ, hσ, hτ', hσ'⟩ := h _ hb
  exact ⟨g ⁻¹' O, hg.continuous.continuousAt.preimage_mem_nhds hO, fun x => τ (x.1, g x.2),
    fun x => σ (x.1, g x.2), hτ.pull hg, hσ.pull hg, fun w hw hwO => hτ' _ hw hwO,
    fun w hw hwO => hσ' (w.1, g w.2) hw hwO⟩

/-- The parts of a family over a smaller set of parameters and their open parts are families of
manifolds. -/
theorem IsManifold.inter (h : W.IsManifold B) {S : Set (Q.Points W.dim)}
    (hS : ∀ w ∈ W.space ∩ S, ∀ᶠ z in 𝓝[W.space] w, z ∈ S ↔ z.2 ∈ C) :
    (W.inter S).IsManifold (B ∩ C) where
  exists_isChartAt w hw := by
    obtain ⟨m, φ, κ, hc⟩ := h.exists_isChartAt _ hw.1
    refine ⟨m, φ, κ, hc.mem_wallModels, hc.contDiffAt, hc.contDiffAt_symm, hc.left_inv, ?_, ?_⟩
    · filter_upwards [hc.mem_space, eventually_nhdsWithin_iff.1 (hS w hw)] with z hz hzS
      refine ⟨fun hzW => ?_, fun hzC => ?_⟩
      · exact ⟨⟨(hz.1 hzW.1).1, (hzS hzW.1).1 hzW.2⟩, (hz.1 hzW.1).2⟩
      · have := hz.2 ⟨hzC.1.1, hzC.2⟩
        exact ⟨this, (hzS this).2 hzC.1.2⟩
    · filter_upwards [hc.mem_wall] with z hz
      exact ⟨fun hzW => ⟨⟨(hz.1 hzW.1).1, hzW.2⟩, (hz.1 hzW.1).2⟩,
        fun hzW => ⟨hz.2 ⟨hzW.1.1, hzW.2⟩, hzW.1.2⟩⟩
  subset := inter_subset_inter_left S h.subset
  continuousOn := (h.continuousOn.mono inter_subset_left).congr fun _ hw =>
    indicator_of_mem hw.2 W.frame
  injOn w hw := by
    have := (h.injOn w hw.1).mono (tangentConeAt_mono (𝕜 := ℝ) (x := w.1)
      fun y (hy : (y, w.2) ∈ W.space ∩ S) => hy.1)
    rwa [← indicator_of_mem hw.2 W.frame] at this
  eq_zero w hw := by
    by_cases hwS : w ∈ S
    · exact (indicator_of_mem hwS W.frame).trans (h.eq_zero w fun hwW => hw ⟨hwW, hwS⟩)
    · exact indicator_of_notMem hwS W.frame

/-- The parts of a fibre bundle that contain everything over a smaller set of parameters are fibre
bundles over this set. -/
theorem IsFibreBundle.inter (h : W.IsFibreBundle B) (hC : C ⊆ B) {S : Set (Q.Points W.dim)}
    (hS : ∀ w ∈ W.space, w.2 ∈ C → w ∈ S) : (W.inter S).IsFibreBundle C := by
  intro b hb
  obtain ⟨O, hO, τ, σ, hτ, hσ, hτ', hσ'⟩ := h b (hC hb)
  refine ⟨O, hO, τ, σ, hτ.mono fun w hw => ⟨hw.1.1, hw.2.1, hC hw.2.2⟩,
    hσ.mono fun w hw => ⟨hw.1.1, hw.2.1, hC hw.2.2⟩, fun w hw hwO => ?_, fun w hw hwO => ?_⟩
  · obtain ⟨h₁, h₂, h₃⟩ := hτ' w hw.1 ⟨hwO.1, hC hwO.2⟩
    have hτS := hS _ h₁ hb
    exact ⟨⟨h₁, hτS⟩, h₂, (and_iff_left hτS).trans (h₃.trans (and_iff_left hw.2).symm)⟩
  · obtain ⟨h₁, h₂⟩ := hσ' w hw.1 ⟨hwO.1, hC hwO.2⟩
    exact ⟨⟨h₁, hS _ h₁ hwO.2⟩, h₂⟩

end FramedFamily

end HigherFusion

end
