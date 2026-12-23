import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Sections
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Stratified

/-!
# Unzips are determined over the open cube

The points of an unzip over the open cube are dense in it, and there the unzip maps injectively to
the total space.

## Main definitions

* `HigherFusion.WalledBundle.inner`: the points over the open cube.

## Main results

* `HigherFusion.WalledBundle.dense_inner`, `HigherFusion.WalledBundle.injOn_toTotal`
* `HigherFusion.WalledFamily.IsManifold.isManifold_wall`: the walls form a family of manifolds.
* `HigherFusion.WalledBundle.mem_wall_iff_frequently`: a point of an unzip lies in the wall if and
  only if there are points of the wall over the open cube near it.
-/

open Set Filter Topology

noncomputable section

namespace HigherFusion

/-- The walls of a family of manifolds with walls form a family of manifolds. -/
theorem WalledFamily.IsManifold.isManifold_wall {Q : ParameterSpace} {W : WalledFamily Q}
    {B : Set Q.Point} (hW : W.IsManifold B) :
    WalledFamily.IsManifold ⟨W.dim, W.wall, W.wall⟩ B := by
  refine ⟨fun w hw => ?_, Subset.rfl⟩
  obtain ⟨m, φ, κ, h⟩ := hW.exists_isChartAt w (hW.subset hw)
  have hm : (0 : ℝ) ∈ m.1 ∧ m.2 = {0} := by
    have h1 := (h.mem_wall.self_of_nhds.1 hw).2
    have h2 := h.mem_wallModels
    simp only [wallModels, mem_insert_iff, mem_singleton_iff] at h2
    rcases h2 with rfl | rfl | rfl | rfl | rfl <;> simp_all
  refine ⟨({0}, {0}), φ, κ, by simp [wallModels], h.contDiffAt, h.contDiffAt_symm, h.left_inv,
    ?_, ?_⟩
  · filter_upwards [h.mem_space, h.mem_wall] with z h1 h2
    refine h2.trans ((and_congr_left' h1).trans ?_)
    rw [hm.2]
    exact ⟨fun h => ⟨h.1.1, h.2, h.1.2.2⟩, fun h => ⟨⟨h.1, h.2.1 ▸ hm.1, h.2.2⟩, h.2.1⟩⟩
  · filter_upwards [h.mem_wall] with z h2
    exact ⟨fun h => ⟨h, hm.2 ▸ (h2.1 h).2⟩, fun h => h.1⟩

namespace WalledBundle

variable {P : ParameterSpace} {n : ℕ} {Y : WalledBundle P n} {j : Fin (n + 1)}

variable (Y j) in
/-- The points of an unzip over the open cube. -/
def inner : Set (Y.unzip j).space := {z | ∀ k, z.1.2.2 k ∈ Ioc 0 1}

variable (Y j) in
/-- The points over the open cube are dense. -/
theorem dense_inner : Dense (Y.inner j) := by
  rintro ⟨w, hw⟩
  obtain ⟨y, hy, hyW⟩ := (Y.isManifold j).exists_tendsto_pos hw j
  refine closure_subtype.2 (mem_closure_of_tendsto hy ?_)
  filter_upwards [hyW] with ε ⟨h, hl⟩
  exact ⟨⟨_, h⟩, fun k => ⟨(hl k).1 k.2, (mem_overCube h k).2⟩, rfl⟩

instance (y : (Y.unzip j).space) : NeBot (𝓝[Y.inner j] y) :=
  mem_closure_iff_nhdsWithin_neBot.1 (Y.dense_inner j y)

/-- Points over the open cube are determined by their points in the total space. -/
theorem injOn_toTotal : InjOn (toTotal : (Y.unzip j).space → Y.TotalSpace) (Y.inner j) := by
  intro x hx y hy h
  rw [toTotal_eq_totalPoint hx, toTotal_eq_totalPoint hy] at h
  exact Subtype.ext (congrArg (fun z => z.1) (eq_of_heq (Sigma.mk.inj h).2))

/-- A point of an unzip lies in the wall if and only if there are points of the wall over the open
cube near it. -/
theorem mem_wall_iff_frequently (x : (Y.unzip j).space) :
    x.1 ∈ (Y.unzip j).wall ↔ ∃ᶠ z in 𝓝[Y.inner j] x, z.1 ∈ (Y.unzip j).wall := by
  have hm := Y.isManifold j
  refine ⟨fun hx => ?_, fun h =>
    (hm.isClosed_wall (isClosed_overCube P j)).mem_of_frequently_of_tendsto
      (h.filter_mono nhdsWithin_le_nhds) tendsto_id⟩
  obtain ⟨y, hy, hy'⟩ := hm.isManifold_wall.exists_tendsto_pos hx j
  rw [frequently_nhdsWithin_iff, nhds_subtype_eq_comap, frequently_comap]
  refine hy.frequently (hy'.mono fun ε hε => ?_).frequently
  exact ⟨⟨y ε, hm.subset hε.1⟩, rfl, hε.1, fun k =>
    ⟨(hε.2 k).1 k.2, (hm.mem_base (hm.subset hε.1) k).2⟩⟩

end WalledBundle

end HigherFusion

end
