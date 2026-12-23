import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Folds
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.LinkFolds
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Links
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.TangentLifts
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.UnframedOperators

/-!
# Constructible maps are folds

Over the walls a framed map that is a constructible bundle is a fold at every point.

## Main results

* `HigherFusion.FramedFamily.IsConstructibleMap.isFoldAt`
-/

open Set Filter Topology
open scoped ContDiff Matrix

noncomputable section

namespace HigherFusion.FramedFamily

variable {Q Q' : ParameterSpace} {W : FramedFamily Q} {W' : FramedFamily Q'}
  {ρ : Q.Point → Q'.Point} {B C : Set Q.Point} {B' C' : Set Q'.Point}
  {f : Q.Points W.dim → Fin W'.dim → ℝ}
  {F : Q.Points W.dim → unitInterval → Matrix (Fin 3) (Fin 3) ℝ}

/-- **Constructible framed maps are folds** at the points over the walls. -/
theorem IsConstructibleMap.isFoldAt [FiniteDimensional ℝ Q.Vec] (cf : W.IsConstructibleMap W' ρ C f)
    (hW : W.IsManifold B) (hC : C ⊆ B) (hW' : W'.IsManifold B') (hC' : C' ⊆ B')
    (hρ : ParameterSpace.IsSmooth ρ) (hρC : MapsTo ρ C C') (hf : W.IsFramedMap W' ρ C f F)
    (hfs : Q.IsSmoothOn f {w ∈ W.space | w.2 ∈ C}) {w : Q.Points W.dim} (hw : w ∈ W.space)
    (hwC : w.2 ∈ C) (hwW : (f w, ρ w.2) ∈ W'.wall) : W.IsFoldAt W' ρ C C' f w := by
  intro m' φ' κ' h'
  have hWm := hW.shape.over C
  rw [inter_eq_right.2 hC] at hWm
  have hWm' := (hW'.shape.pull hρ).over C
  rw [inter_eq_right.2 (hρC.mono_right hC').subset_preimage] at hWm'
  have hL : (W.shape.inter {w | w.2 ∈ C}).IsLinkMap ((W'.shape.pull ρ).inter {w | w.2 ∈ C}) id C
      f := ((hf.isLinkMap hW hW').pull (g := id) (g' := ρ) (σ := id) Q.contDiff_vec_retract
    (fun _ _ => rfl) hW.subset).over subset_rfl fun _ h => h
  have hι : Continuous fun y : Q.Points W'.dim => (y.1, ρ y.2) :=
    continuous_fst.prodMk (hρ.continuous.comp' continuous_snd)
  have hG := hρ.contDiff_prodMk W'.dim
  have hG' := hρ.contDiff_prodMk 3
  have ht := hG.continuous.tendsto (Q.toVec (f w, w.2))
  have ht' := hG'.continuous.tendsto (φ' (Q'.toVec (f w, ρ w.2)), Q.vec w.2)
  simp only [ParameterSpace.toVec, Q.retract_vec] at ht ht'
  obtain ⟨m, φ, κ, e, h, h0, h1⟩ := hL.exists_fold_chart hWm hWm' hfs ⟨hw, hwC⟩ ⟨hwW, hwC⟩
    (m' := m') (φ' := fun v => φ' (v.1, Q'.vec (ρ (Q.retract v.2))))
    (κ' := fun v => κ' (v.1, Q'.vec (ρ (Q.retract v.2)))) (by
      refine ⟨h'.mem_wallModels, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp only [ParameterSpace.toVec, Q.retract_vec]
      · filter_upwards [ht.eventually h'.contDiffAt] with v hv
        exact ContDiffAt.comp (g := φ') v hv hG.contDiffAt
      · filter_upwards [ht'.eventually h'.contDiffAt_symm] with v hv
        exact ContDiffAt.comp (g := κ') v hv hG'.contDiffAt
      · exact ht'.eventually h'.left_inv
      · filter_upwards [(hι.tendsto _).eventually h'.mem_space] with z hz
        exact and_comm.trans (and_congr_right fun h => hz (hρC h))
      · filter_upwards [(hι.tendsto _).eventually h'.mem_wall] with z hz
        exact ⟨fun h => ⟨⟨hW'.subset h.1, h.2⟩, (hz (hρC h.2) (hW'.subset h.1)).1 h.1⟩,
          fun h => ⟨(hz (hρC h.1.2) h.1.1).2 h.2, h.1.2⟩⟩) (by
      intro b hb
      obtain ⟨O, hO, τ, σ, hτ, hσ, h1, h2⟩ := cf.1 b ⟨hb.1.1, hb.2⟩
      refine ⟨O, hO, τ, σ, hτ.mono fun x hx => ⟨⟨hx.1.1.1, hx.1.2⟩, hx.2.1, hx.2.2.1.1, hx.2.2.2⟩,
        hσ.mono fun x hx => ⟨⟨hx.1.1.1, hx.1.2⟩, hx.2.1, hx.2.2.1.1, hx.2.2.2⟩, fun x hx hxO => ?_,
          fun x hx hxO => ?_⟩
      · obtain ⟨h3, h4, h5⟩ := h1 x ⟨hx.1.1, hx.2⟩ ⟨hxO.1, hxO.2.1.1, hxO.2.2⟩
        exact ⟨⟨⟨h3.1, hb.2⟩, h3.2⟩, h4, ⟨fun h => ⟨⟨(h5.1 ⟨h.1.1, h.2⟩).1, hx.1.2⟩, hx.2⟩,
          fun h => ⟨⟨(h5.2 ⟨h.1.1, h.2⟩).1, hb.2⟩, h3.2⟩⟩⟩
      · obtain ⟨h3, h4⟩ := h2 x ⟨hx.1.1, hx.2⟩ ⟨hxO.1, hxO.2.1.1, hxO.2.2⟩
        exact ⟨⟨⟨h3.1, hxO.2.2⟩, h3.2⟩, h4⟩)
  refine ⟨m, φ, κ, e, (isCoordinatesAt_iff hW.subset).2 ⟨⟨h.mem_wallModels, h.contDiffAt,
    h.contDiffAt_symm, h.left_inv, h.mem_space, h.mem_wall⟩, h0⟩, ?_⟩
  filter_upwards [eventually_nhdsWithin_iff.1 h1] with z hz hzW hzC
  simpa only [ParameterSpace.toVec, Q.retract_vec] using hz ⟨hzW, hzC⟩

end HigherFusion.FramedFamily

end
