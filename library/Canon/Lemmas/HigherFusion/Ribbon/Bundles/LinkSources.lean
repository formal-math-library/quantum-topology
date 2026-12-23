import Canon.Lemmas.HigherFusion.Ribbon.Bundles.ConicallySmooth
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.UnframedOperators

/-!
# Sources of link maps

Open parts of families of manifolds with walls are such families, and a link map composed with an
isomorphism of its source is a link map.

## Main results

* `HigherFusion.WalledFamily.IsManifold.inter_isOpen`: open parts.
* `HigherFusion.WalledFamily.IsLinkMap.comp_iso`: isomorphisms of the source.
-/

open Set Filter Topology

namespace HigherFusion.WalledFamily

/-- Open parts of families of manifolds with walls are families of manifolds with walls. -/
theorem IsManifold.inter_isOpen {Q : ParameterSpace} {W : WalledFamily Q} {B : Set Q.Point}
    (h : W.IsManifold B) {S : Set (Q.Points W.dim)} (hS : IsOpen S) : (W.inter S).IsManifold B where
  exists_isChartAt w hw := by
    obtain ⟨m, φ, κ, hc⟩ := h.exists_isChartAt _ hw.1
    refine ⟨m, φ, κ, hc.mem_wallModels, hc.contDiffAt, hc.contDiffAt_symm, hc.left_inv, ?_, ?_⟩
    · filter_upwards [hc.mem_space, hS.mem_nhds hw.2] with z hz hzS
      exact (and_iff_left hzS).trans hz
    · filter_upwards [hc.mem_wall, hS.mem_nhds hw.2] with z hz hzS
      exact (and_iff_left hzS).trans (hz.trans (and_congr_left' (and_iff_left hzS).symm))
  subset := inter_subset_inter_left _ h.subset

variable {Q Q' : ParameterSpace} {V W : WalledFamily Q} {W' : WalledFamily Q'}
  {ρ : Q.Point → Q'.Point} {C : Set Q.Point} {f : Q.Points W.dim → Fin W'.dim → ℝ}
  {a : Q.Points V.dim → Fin W.dim → ℝ} {b : Q.Points W.dim → Fin V.dim → ℝ}

/-- **A link map composed with an isomorphism of its source is a link map.** -/
theorem IsLinkMap.comp_iso (hf : W.IsLinkMap W' ρ C f) (ha : V.IsSmoothMap W id C a)
    (hb : W.IsSmoothMap V id C b) (hba : ∀ v ∈ V.space, v.2 ∈ C → b (a v, v.2) = v.1)
    (hab : ∀ w ∈ W.space, w.2 ∈ C → a (b w, w.2) = w.1) (hV : V.wall ⊆ V.space) :
    V.IsLinkMap W' ρ C ({v ∈ V.space | v.2 ∈ C}.indicator fun v => f (a v, v.2)) := by
  have hF : ∀ v ∈ V.space, v.2 ∈ C →
      {v ∈ V.space | v.2 ∈ C}.indicator (fun v => f (a v, v.2)) v = f (a v, v.2) :=
    fun v hv hC => indicator_of_mem (s := {v ∈ V.space | v.2 ∈ C}) ⟨hv, hC⟩ _
  refine ⟨⟨fun v hv => indicator_of_notMem (s := {v ∈ V.space | v.2 ∈ C}) hv _, fun v hv hC => ?_,
    fun v hv hC => ?_, ?_⟩, fun v hv hC => ?_, fun K hK hKc => ?_⟩
  · rw [hF v hv hC]
    exact hf.mapsTo _ (ha.mapsTo v hv hC) hC
  · rw [hF v (hV hv) hC]
    exact hf.mapsTo_wall _ (ha.mapsTo_wall v hv hC) hC
  · refine (hf.contDiffOn.comp (ha.contDiffOn.prodMk contDiff_snd.contDiffOn)
      fun v hv => ?_).congr fun v hv => hF _ hv.1 hv.2
    exact ⟨ha.mapsTo _ hv.1 hv.2, hv.2⟩
  · have hav : (a v, v.2) ∈ W.space := ha.mapsTo v hv hC
    obtain ⟨A, hA⟩ := (ha.contDiffOn_points hC).differentiableOn (by simp) v.1 hv
    obtain ⟨B, hB⟩ := (hb.contDiffOn_points hC).differentiableOn (by simp) (a v) hav
    obtain ⟨L, hL, hLf⟩ := hf.submersion _ hav hC
    have hmb : MapsTo (fun y => b (y, v.2)) {y | (y, v.2) ∈ W.space} {y | (y, v.2) ∈ V.space} :=
      fun y hy => hb.mapsTo _ hy hC
    have hbv : b (a v, v.2) = v.1 := hba v hv hC
    refine ⟨L.comp A, ?_, ?_⟩
    · exact (HasFDerivWithinAt.comp (g := fun y => f (y, v.2)) (f := fun y => a (y, v.2)) v.1 hL hA
        fun y hy => ha.mapsTo _ hy hC).congr (fun y hy => hF (y, v.2) hy hC) (hF v hv hC)
    · rw [hF v hv hC]
      refine hLf.trans (image_subset_iff.2 fun u hu => ⟨B u, ?_, congrArg L ?_⟩)
      · have h : B u ∈ tangentConeAt ℝ ((fun y => b (y, v.2)) '' W.stratum (a v, v.2))
            (b (a v, v.2)) := (hB.mono fun y hy => hy.1).mapsTo_tangent_cone hu
        rw [hbv] at h
        refine tangentConeAt_mono (t := V.stratum v) ?_ h
        rintro _ ⟨y, hy, rfl⟩
        have hy' : (b (y, v.2), v.2) ∈ V.wall ↔ (y, v.2) ∈ W.wall :=
          ⟨fun h => (congrArg (fun z => (z, v.2) ∈ W.wall) (hab _ hy.1 hC)).mp
            (ha.mapsTo_wall _ h hC), fun h => hb.mapsTo_wall _ h hC⟩
        refine ⟨hmb hy.1, hy'.trans (hy.2.trans ⟨fun h => ?_, fun h => ha.mapsTo_wall v h hC⟩)⟩
        exact (congrArg (fun z => (z, v.2) ∈ V.wall) hbv).mp (hb.mapsTo_wall _ h hC)
      · have h := HasFDerivWithinAt.comp (g := fun y => a (y, v.2)) (f := fun y => b (y, v.2)) (a v)
          (hbv.symm ▸ hA) hB hmb
        have h' := (hasFDerivWithinAt_id (𝕜 := ℝ) (a v) {y | (y, v.2) ∈ W.space}).congr
          (fun y hy => hab (y, v.2) hy hC) (hab _ hav hC)
        exact h.unique_on h' (tangentConeAt_mono (fun y hy => hy.1) hu)
  · refine (congrArg IsCompact (Set.ext fun v => ⟨?_, fun hv => ?_⟩)).mp
      ((hf.proper K hK hKc).image_of_continuousOn ((hb.continuousOn_map.prodMk
        continuousOn_snd).mono fun w hw => ⟨hw.1, hw.2.1⟩))
    · rintro ⟨w, ⟨hw, hC, hwK⟩, rfl⟩
      have hbw := hb.mapsTo w hw hC
      refine ⟨hbw, hC, (congrArg (fun z => (z, w.2) ∈ K) ?_).mpr hwK⟩
      exact (hF _ hbw hC).trans (congrArg (fun z => f (z, w.2)) (hab w hw hC))
    · refine ⟨(a v, v.2), ⟨ha.mapsTo v hv.1 hv.2.1, hv.2.1, ?_⟩, Prod.ext (hba v hv.1 hv.2.1) rfl⟩
      rw [← hF v hv.1 hv.2.1]
      exact hv.2.2

end HigherFusion.WalledFamily
