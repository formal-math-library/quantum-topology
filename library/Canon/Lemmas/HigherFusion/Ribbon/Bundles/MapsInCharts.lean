import Canon.Lemmas.Analysis.ParametricInverse
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.StratumTangents

/-!
# Link maps of manifolds with walls in terms of charts

In terms of charts the derivative of a link map takes the first two coordinates, and off the walls
all three of them, onto those of the target.

## Main results

* `HigherFusion.FramedFamily.IsChartAt.exists_comp`: changes of coordinates.
* `HigherFusion.WalledFamily.IsLinkMap.exists_fderiv_eq`: the derivative of a link map.
-/

open Set Filter Topology
open scoped ContDiff Matrix

noncomputable section

namespace HigherFusion

variable {Q : ParameterSpace} {B C : Set Q.Point} {m m' : Set ℝ × Set ℝ}

namespace FramedFamily

variable {W : FramedFamily Q} {w : Q.Points W.dim} {φ : (Fin W.dim → ℝ) × Q.Vec → Fin 3 → ℝ}
  {κ : (Fin 3 → ℝ) × Q.Vec → Fin W.dim → ℝ}

/-- **Changes of coordinates.**  A chart followed by a family of local diffeomorphisms of `ℝ³` that
match the standard manifolds is a chart. -/
theorem IsChartAt.exists_comp [FiniteDimensional ℝ Q.Vec] (h : W.IsChartAt B w m φ κ)
    (hm : m' ∈ wallModels) {Ψ : (Fin 3 → ℝ) × Q.Vec → Fin 3 → ℝ}
    (hΨ : ∀ᶠ v in 𝓝 (φ (Q.toVec w), Q.vec w.2), ContDiffAt ℝ ∞ Ψ v)
    (hb : Function.Bijective fun a => fderiv ℝ Ψ (φ (Q.toVec w), Q.vec w.2) (a, 0))
    (hΨm : ∀ᶠ v in 𝓝 (φ (Q.toVec w), Q.vec w.2),
      (Ψ v 2 ∈ m'.1 ↔ v.1 2 ∈ m.1) ∧ (Ψ v 2 ∈ m'.2 ↔ v.1 2 ∈ m.2)) :
    ∃ κ', W.IsChartAt B w m' (fun v => Ψ (φ v, v.2)) κ' := by
  have := FiniteDimensional.complete ℝ Q.Vec
  obtain ⟨χ, h1, h2, h3⟩ := exists_contDiffAt_inverse_fst hΨ hb
  have hc := h.continuousAt
  have hχ : Tendsto (fun y => (χ y, y.2)) (𝓝 (Ψ (φ (Q.toVec w), Q.vec w.2), Q.vec w.2))
      (𝓝 (φ (Q.toVec w), Q.vec w.2)) := by
    have h4 := h1.self_of_nhds.continuousAt.tendsto
    rw [h3.self_of_nhds] at h4
    exact h4.prodMk_nhds (continuous_snd.tendsto _)
  have hφ : Tendsto (fun v => (φ v, v.2)) (𝓝 (Q.toVec w)) (𝓝 (φ (Q.toVec w), Q.vec w.2)) :=
    h.contDiffAt.self_of_nhds.continuousAt.tendsto.prodMk_nhds (continuous_snd.tendsto _)
  refine ⟨fun y => κ (χ y, y.2), hm, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [h.contDiffAt, hφ.eventually hΨ] with v h4 h5
    exact h5.comp v (h4.prodMk contDiffAt_snd)
  · filter_upwards [h1, hχ.eventually h.contDiffAt_symm] with y h4 h5
    exact h5.comp y (h4.prodMk contDiffAt_snd)
  · filter_upwards [h2, hχ.eventually h.left_inv] with y h4 h5
    exact (congrArg (fun v => Ψ (v, y.2)) h5).trans h4
  · filter_upwards [h.mem_space, hc.eventually hΨm, hc.eventually h3] with z h4 h5 h6
    exact h4.trans (and_congr_right fun _ => and_congr h5.1.symm
      (iff_of_eq (congrArg (fun v => κ (v, Q.vec z.2) = z.1) h6.symm)))
  · filter_upwards [h.mem_wall, hc.eventually hΨm] with z h4 h5
    exact h4.trans (and_congr_right fun _ => h5.2.symm)

end FramedFamily

namespace WalledFamily

variable {W W' : WalledFamily Q} {w : Q.Points W.dim} {φ : (Fin W.dim → ℝ) × Q.Vec → Fin 3 → ℝ}
  {κ : (Fin 3 → ℝ) × Q.Vec → Fin W.dim → ℝ} {φ' : (Fin W'.dim → ℝ) × Q.Vec → Fin 3 → ℝ}
  {κ' : (Fin 3 → ℝ) × Q.Vec → Fin W'.dim → ℝ} {f : Q.Points W.dim → Fin W'.dim → ℝ}
  {g : (Fin W.dim → ℝ) × Q.Vec → Fin W'.dim → ℝ}

/-- The tangent space of a stratum in terms of a chart. -/
theorem tangent_eq_image (h : (W.withFrame 0).IsChartAt B w m φ κ) (hW : W.wall ⊆ W.space)
    (hw : w ∈ W.space) : W.tangent w =
      (fun v => fderiv ℝ κ (φ (Q.toVec w), Q.vec w.2) (v, 0)) '' {v | w ∈ W.wall → v 2 = 0} := by
  by_cases hw' : w ∈ W.wall
  · have h1 : W.stratum w = {y | (y, w.2) ∈ W.wall} :=
      Set.ext fun y => ⟨fun h => h.2.2 hw', fun h => ⟨hW h, iff_of_true h hw'⟩⟩
    refine (congrArg (tangentConeAt ℝ · w.1) h1).trans
      (((h.walls hw').tangent_eq.self_of_nhdsWithin hw').2.trans (congrArg _ ?_))
    exact Set.ext fun v => ⟨fun h _ => h rfl, fun h _ => h hw'⟩
  · have hm : IsClosed m.2 := by
      rcases h.mem_wallModels with rfl | rfl | rfl | rfl | rfl
      exacts [isClosed_empty, isClosed_singleton, isClosed_singleton, isClosed_singleton,
        isClosed_singleton]
    have hm' : m.1 ≠ {0} := fun hm => hw' <| h.mem_wall.self_of_nhds.2 ⟨hw, by
      have h0 := hm.le (h.mem_space.self_of_nhds.1 hw).2.1
      rcases h.mem_wallModels with rfl | rfl | rfl | rfl | rfl
      · exact absurd (hm.le (mem_univ 1)) one_ne_zero
      all_goals exact h0⟩
    have hφ : φ (Q.toVec w) 2 ∉ m.2 := fun h2 => hw' (h.mem_wall.self_of_nhds.2 ⟨hw, h2⟩)
    have hc : ContinuousAt (fun z => φ (Q.toVec z) 2) w :=
      (continuous_apply 2).continuousAt.comp' (continuous_fst.continuousAt.comp' h.continuousAt)
    have hn : ∀ᶠ z in 𝓝 w, z ∉ W.wall := by
      filter_upwards [h.mem_wall, hc.eventually (hm.isOpen_compl.mem_nhds hφ)] with z hz hz'
      exact fun hzW => hz' (hz.1 hzW).2
    have ht : W.tangent w = (W.withFrame 0).tangent w := by
      refine tangentConeAt_congr (nhdsWithin_eq_iff_eventuallyEq.2 (eventuallyEq_set.2 ?_))
      filter_upwards [(Continuous.prodMk_left w.2).continuousAt.eventually hn] with y hy
      exact ⟨fun h => h.1, fun h => ⟨h, iff_of_false hy hw'⟩⟩
    refine ht.trans ((h.tangent_eq.self_of_nhdsWithin hw).2.trans (congrArg _ ?_))
    exact Set.ext fun v => ⟨fun _ h => absurd h hw', fun _ h => absurd h hm'⟩

/-- A map in terms of a parametrisation of its source and a chart of its target. -/
def inCharts (κ : (Fin 3 → ℝ) × Q.Vec → Fin W.dim → ℝ)
    (φ' : (Fin W'.dim → ℝ) × Q.Vec → Fin 3 → ℝ)
    (g : (Fin W.dim → ℝ) × Q.Vec → Fin W'.dim → ℝ) (v : (Fin 3 → ℝ) × Q.Vec) : Fin 3 → ℝ :=
  φ' (g (κ v, v.2), v.2)

/-- **The derivative of a link map in terms of charts** takes the tangent space of a stratum onto
that of the stratum of the image. -/
theorem IsLinkMap.exists_fderiv_eq (hf : W.IsLinkMap W' id C f) (hC : w.2 ∈ C)
    (h : (W.withFrame 0).IsChartAt B w m φ κ)
    (h' : (W'.withFrame 0).IsChartAt B (f w, w.2) m' φ' κ') (hW : W.wall ⊆ W.space)
    (hW' : W'.wall ⊆ W'.space) (hw : w ∈ W.space) (hg : ContDiffAt ℝ ∞ g (Q.toVec w))
    (hfg : ∀ᶠ y in 𝓝[W.space] w, y.2 ∈ C → f y = g (Q.toVec y)) {u : Fin 3 → ℝ}
    (hu : (f w, w.2) ∈ W'.wall → u 2 = 0) : ∃ a : Fin 3 → ℝ, (w ∈ W.wall → a 2 = 0) ∧
      fderiv ℝ (inCharts κ φ' g) (φ (Q.toVec w), Q.vec w.2) (a, 0) = u := by
  obtain ⟨L, hL, hs⟩ := hf.submersion w hw hC
  have hm := hf.mapsTo w hw hC
  obtain ⟨v, hv, hLv⟩ := hs ((tangent_eq_image h' hW' hm).ge ⟨u, hu, rfl⟩)
  obtain ⟨a, ha, rfl⟩ := (tangent_eq_image h hW hw).le hv
  refine ⟨a, ha, ?_⟩
  have hκ : κ (φ (Q.toVec w), Q.vec w.2) = w.1 := (h.mem_space.self_of_nhds.1 hw).2.2
  have hfw : g (Q.toVec w) = f w := (hfg.self_of_nhdsWithin hw hC).symm
  have hK := (h.contDiffAt_symm.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have hG := (hg.differentiableAt (by simp)).hasFDerivAt
  have hΦ := (h'.contDiffAt.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have hK' := (h'.contDiffAt_symm.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  -- the derivative of the extension on the tangent space
  have hgL : fderiv ℝ g (Q.toVec w) (fderiv ℝ κ (φ (Q.toVec w), Q.vec w.2) (a, 0), 0) =
      L (fderiv ℝ κ (φ (Q.toVec w), Q.vec w.2) (a, 0)) := by
    have h1 : HasFDerivWithinAt (fun y => g (y, Q.vec w.2))
        ((fderiv ℝ g (Q.toVec w)).comp (.inl ℝ _ _)) {y | (y, w.2) ∈ W.space} w.1 :=
      (HasFDerivAt.comp w.1 (g := g) (f := fun y => (y, Q.vec w.2)) hG
        (hasFDerivAt_prodMk_left _ _)).hasFDerivWithinAt
    have h2 := (Continuous.prodMk_left w.2).continuousAt.continuousWithinAt.tendsto_nhdsWithin
      (s := {y | (y, w.2) ∈ W.space}) (t := W.space) (x := w.1) (f := (·, w.2)) fun _ h => h
    have h3 := h1.congr_of_eventuallyEq (f₁ := fun y => f (y, w.2))
      ((h2.eventually hfg).mono fun y hy => hy hC) hfw.symm
    exact h3.unique_on hL (tangentConeAt_mono (fun y hy => hy.1) hv)
  have h1 : HasFDerivAt (fun v : (Fin 3 → ℝ) × Q.Vec => (κ v, v.2)) _
      (φ (Q.toVec w), Q.vec w.2) := hK.prodMk hasFDerivAt_snd
  have h2 : HasFDerivAt (fun v : (Fin 3 → ℝ) × Q.Vec => g (κ v, v.2)) _
      (φ (Q.toVec w), Q.vec w.2) := HasFDerivAt.comp _ (g := g) (by rw [hκ]; exact hG) h1
  have h3 : HasFDerivAt (inCharts κ φ' g) ((fderiv ℝ φ' (Q.toVec (f w, w.2))).comp
      (((fderiv ℝ g (Q.toVec w)).comp ((fderiv ℝ κ (φ (Q.toVec w), Q.vec w.2)).prod
        (.snd ℝ _ _))).prod (.snd ℝ _ _))) (φ (Q.toVec w), Q.vec w.2) := by
    refine HasFDerivAt.comp _ (g := φ') ?_ (h2.prodMk hasFDerivAt_snd)
    rw [hκ]
    exact (congrArg (fun y => HasFDerivAt φ' (fderiv ℝ φ' (Q.toVec (f w, w.2))) (y, Q.vec w.2))
      hfw).mpr hΦ
  rw [h3.fderiv]
  change fderiv ℝ φ' (Q.toVec (f w, w.2)) (fderiv ℝ g (Q.toVec w)
    (fderiv ℝ κ (φ (Q.toVec w), Q.vec w.2) (a, 0), 0), 0) = u
  rw [hgL, hLv]
  -- the parametrisation of the target is inverse to its chart
  have hκ' : κ' (φ' (Q.toVec (f w, w.2)), Q.vec w.2) = f w := (h'.mem_space.self_of_nhds.1 hm).2.2
  have h4 : HasFDerivAt (fun v : (Fin 3 → ℝ) × Q.Vec => φ' (κ' v, v.2)) _
      (φ' (Q.toVec (f w, w.2)), Q.vec w.2) :=
    HasFDerivAt.comp _ (g := φ') (by rw [hκ']; exact hΦ) (hK'.prodMk hasFDerivAt_snd)
  exact DFunLike.congr_fun (h4.unique (hasFDerivAt_fst.congr_of_eventuallyEq h'.left_inv)) (u, 0)

end WalledFamily

end HigherFusion

end
