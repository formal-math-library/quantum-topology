import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Isomorphisms
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.TangentFrames
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Unframed

/-!
# Tangent spaces of the strata of manifolds with walls

The strata of a manifold with walls are its walls and their complement.  A solid framing takes the
tangent spaces of the complement onto `ℝ³` and those of the walls onto planes.

## Main results

* `HigherFusion.FramedFamily.IsManifold.image_tangent`: the images of the tangent spaces of the
  complement of the walls.
* `HigherFusion.FramedFamily.IsManifold.exists_wallPlane_eq`: the images of those of the walls.
-/

open Set Filter Topology
open scoped ContDiff Matrix

noncomputable section

namespace HigherFusion.FramedFamily

variable {Q : ParameterSpace} {W : FramedFamily Q} {B : Set Q.Point} {w : Q.Points W.dim}
  {m : Set ℝ × Set ℝ} {φ : (Fin W.dim → ℝ) × Q.Vec → Fin 3 → ℝ}
  {κ : (Fin 3 → ℝ) × Q.Vec → Fin W.dim → ℝ}

/-- Near a point of a wall a parametrisation is one of the walls. -/
theorem IsChartAt.walls (h : W.IsChartAt B w m φ κ) (hw : w ∈ W.wall) :
    IsChartAt ⟨W.dim, W.wall, W.wall, W.frame⟩ B w ({0}, {0}) φ κ := by
  have hm : m.2 = {0} ∧ (0 : ℝ) ∈ m.1 := by
    have h0 := (h.mem_wall.self_of_nhds.1 hw).2
    rcases h.mem_wallModels with rfl | rfl | rfl | rfl | rfl
    · exact h0.elim
    · exact ⟨rfl, mem_univ _⟩
    · exact ⟨rfl, self_mem_Ici⟩
    · exact ⟨rfl, self_mem_Iic⟩
    · exact ⟨rfl, rfl⟩
  have H : ∀ᶠ z in 𝓝 w, z ∈ W.wall ↔
      z.2 ∈ B ∧ φ (Q.toVec z) 2 = 0 ∧ κ (φ (Q.toVec z), Q.vec z.2) = z.1 := by
    filter_upwards [h.mem_space, h.mem_wall] with z hz hz'
    rw [hz', hz, hm.1]
    exact ⟨fun h => ⟨h.1.1, h.2, h.1.2.2⟩, fun h =>
      ⟨⟨h.1, (mem_singleton_iff.1 h.2.1).symm ▸ hm.2, h.2.2⟩, h.2.1⟩⟩
  refine ⟨.inr (.inr (.inr (.inr rfl))), h.contDiffAt, h.contDiffAt_symm, h.left_inv, H, ?_⟩
  filter_upwards [H] with z hz
  exact ⟨fun h => ⟨h, (hz.1 h).2.1⟩, fun h => h.1⟩

/-- Off the walls the stratum of a point is the manifold near this point. -/
theorem IsChartAt.tangent_shape (h : W.IsChartAt B w m φ κ) (hw : w ∈ W.space) (hw' : w ∉ W.wall) :
    W.shape.tangent w = W.tangent w := by
  have hm : IsClosed m.2 := by
    rcases h.mem_wallModels with rfl | rfl | rfl | rfl | rfl
    exacts [isClosed_empty, isClosed_singleton, isClosed_singleton, isClosed_singleton,
      isClosed_singleton]
  have hφ : φ (Q.toVec w) 2 ∉ m.2 := fun h2 => hw' (h.mem_wall.self_of_nhds.2 ⟨hw, h2⟩)
  have hc : ContinuousAt (fun z => φ (Q.toVec z) 2) w :=
    (continuous_apply 2).continuousAt.comp' (continuous_fst.continuousAt.comp' h.continuousAt)
  have hn : ∀ᶠ z in 𝓝 w, z ∉ W.wall := by
    filter_upwards [h.mem_wall, hc.eventually (hm.isOpen_compl.mem_nhds hφ)] with z hz hz'
    exact fun hzW => hz' (hz.1 hzW).2
  refine tangentConeAt_congr (nhdsWithin_eq_iff_eventuallyEq.2 (eventuallyEq_set.2 ?_))
  filter_upwards [(Continuous.prodMk_left w.2).continuousAt.eventually hn] with y hy
  exact ⟨fun h => h.1, fun h => ⟨h, iff_of_false hy hw'⟩⟩

/-- Off the walls the tangent spaces of the strata are those of the manifolds. -/
theorem IsManifold.tangent_shape (hW : W.IsManifold B) (hw : w ∈ W.space) (hw' : w ∉ W.wall) :
    W.shape.tangent w = W.tangent w :=
  have ⟨_, _, _, h⟩ := hW.exists_isChartAt w hw
  h.tangent_shape hw hw'

/-- The stratum of a point of a wall is the wall. -/
theorem IsManifold.tangent_shape_wall (hW : W.IsManifold B) (hw : w ∈ W.wall) :
    W.shape.tangent w = tangentConeAt ℝ {y | (y, w.2) ∈ W.wall} w.1 :=
  congrArg (tangentConeAt ℝ · w.1) (Set.ext fun _ =>
    ⟨fun h => h.2.2 hw, fun h => ⟨hW.subset h, iff_of_true h hw⟩⟩)

/-- **Off the walls a solid framing takes the tangent spaces onto `ℝ³`.** -/
theorem IsManifold.image_tangent (hW : W.IsManifold B) (hw : w ∈ W.space) (hw' : w ∉ W.wall) :
    (W.frame w *ᵥ ·) '' W.tangent w = univ := by
  obtain ⟨m, φ, κ, h⟩ := hW.exists_isChartAt w hw
  have hm : m.1 ≠ {0} := fun hm => hw' <| h.mem_wall.self_of_nhds.2 ⟨hw, by
    have h0 := hm.le (h.mem_space.self_of_nhds.1 hw).2.1
    rcases h.mem_wallModels with rfl | rfl | rfl | rfl | rfl
    · exact absurd (hm.le (mem_univ 1)) one_ne_zero
    all_goals exact h0⟩
  obtain ⟨hi, ht⟩ := h.tangent_eq.self_of_nhdsWithin hw
  have ht' := ht.trans (congrArg _ (eq_univ_of_forall fun v h => absurd h hm))
  have hA : Function.Injective ((W.frame w).mulVecLin ∘ₗ
      ((fderiv ℝ κ (φ (Q.toVec w), Q.vec w.2)).comp (.inl ℝ _ _)).toLinearMap) := fun v v' hv =>
    hi (hW.injOn w hw (ht'.ge ⟨v, trivial, rfl⟩) (ht'.ge ⟨v', trivial, rfl⟩) hv)
  rw [ht', image_image, image_univ]
  exact (LinearMap.injective_iff_surjective.1 hA).range_eq

/-- **A solid framing takes the tangent spaces of the walls onto planes.** -/
theorem IsManifold.exists_wallPlane_eq (hW : W.IsManifold B) (hw : w ∈ W.wall) :
    ∃ p : Submodule ℝ (Fin 3 → ℝ), Module.finrank ℝ p = 2 ∧ W.wallPlane w = p := by
  obtain ⟨m, φ, κ, h⟩ := hW.exists_isChartAt w (hW.subset hw)
  obtain ⟨hi, ht⟩ := (h.walls hw).tangent_eq.self_of_nhdsWithin hw
  let K : (Fin 3 → ℝ) →ₗ[ℝ] (Fin W.dim → ℝ) :=
    ((fderiv ℝ κ (φ (Q.toVec w), Q.vec w.2)).comp (.inl ℝ _ _)).toLinearMap
  let q : Submodule ℝ (Fin 3 → ℝ) := LinearMap.ker (LinearMap.proj 2)
  have hK : ∀ v ∈ q, K v ∈ W.tangent w := fun v hv =>
    tangentConeAt_wall_subset hW.subset w (ht.ge ⟨v, fun _ => hv, rfl⟩)
  have hi' : Function.Injective (((W.frame w).mulVecLin ∘ₗ K).domRestrict q) := fun v v' hv =>
    Subtype.ext (hi (hW.injOn w (hW.subset hw) (hK v v.2) (hK v' v'.2) hv))
  have hq := LinearMap.finrank_range_add_finrank_ker
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2)
  refine ⟨q.map ((W.frame w).mulVecLin ∘ₗ K), ?_, ?_⟩
  · rw [← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj hi']
    rw [LinearMap.range_eq_top.2 (LinearMap.proj_surjective 2), finrank_top, Module.finrank_self,
      Module.finrank_fin_fun] at hq
    exact Nat.add_left_cancel (k := 2) hq
  · have ht' : tangentConeAt ℝ {y | (y, w.2) ∈ W.wall} w.1 = K '' q :=
      ht.trans (congrArg _ (Set.ext fun v => ⟨fun h => h rfl, fun h _ => h⟩))
    rw [wallPlane, ht', image_image]
    rfl

end HigherFusion.FramedFamily

end
