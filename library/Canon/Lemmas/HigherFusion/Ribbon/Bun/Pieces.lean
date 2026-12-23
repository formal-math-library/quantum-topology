import Canon.Lemmas.HigherFusion.Ribbon.Bun.Embedding
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Field

/-!
# Abstract families of manifolds with walls from pieces

A space over the parameters that is covered by open parts of families of manifolds with walls, with
smooth changes between them, has an atlas of walled charts.  So it is itself such a family.

## Main definitions

* `HigherFusion.IsWalledCover`: the conditions on such a cover.

## Main results

* `HigherFusion.IsWalledCover.exists_isWalledAtlas`: the atlas.
* `HigherFusion.IsWalledCover.exists_isManifold`: the family.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace HigherFusion

open ParameterSpace

variable {Q : ParameterSpace} {B : Set Q.Point}

namespace WalledFamily

variable {W : WalledFamily Q} {w : Q.Points W.dim} {m : Set ℝ × Set ℝ}
  {φ : (Fin W.dim → ℝ) × Q.Vec → Fin 3 → ℝ} {κ : (Fin 3 → ℝ) × Q.Vec → Fin W.dim → ℝ}

/-- A chart of a family is, with the parameter, an open map to the standard manifold. -/
theorem map_chart (h : (W.withFrame 0).IsChartAt B w m φ κ) (hw : w ∈ W.space) :
    map (fun z => (φ (Q.toVec z), z.2)) (𝓝[W.space] w) =
      𝓝[{x | x.2 ∈ B ∧ x.1 2 ∈ m.1}] (φ (Q.toVec w), w.2) := by
  have hφ : Tendsto (fun z : Q.Points W.dim => (φ (Q.toVec z), z.2)) (𝓝 w)
      (𝓝 (φ (Q.toVec w), w.2)) :=
    (h.contDiffAt.self_of_nhds.continuousAt.tendsto.comp (continuous_toVec.tendsto w)).prodMk_nhds
      (continuous_snd.tendsto w)
  have hv : Tendsto (fun x : (Fin 3 → ℝ) × Q.Point => (x.1, Q.vec x.2)) (𝓝 (φ (Q.toVec w), w.2))
      (𝓝 (φ (Q.toVec w), Q.vec w.2)) :=
    (continuous_fst.prodMk (Q.continuous_vec.comp' continuous_snd)).tendsto _
  have hκ : Tendsto (fun x : (Fin 3 → ℝ) × Q.Point => (κ (x.1, Q.vec x.2), x.2))
      (𝓝 (φ (Q.toVec w), w.2)) (𝓝 w) := by
    have h1 := h.contDiffAt_symm.self_of_nhds.continuousAt.tendsto.comp hv
    rw [(h.mem_space.self_of_nhds.1 hw).2.2] at h1
    exact h1.prodMk_nhds (continuous_snd.tendsto _)
  refine le_antisymm (tendsto_nhdsWithin_iff.2 ⟨hφ.mono_left nhdsWithin_le_nhds, ?_⟩) ?_
  · filter_upwards [nhdsWithin_le_nhds h.mem_space, self_mem_nhdsWithin] with z hz hzW
    exact ⟨(hz.1 hzW).1, (hz.1 hzW).2.1⟩
  · have h1 : Tendsto (fun x : (Fin 3 → ℝ) × Q.Point => (κ (x.1, Q.vec x.2), x.2))
        (𝓝[{x | x.2 ∈ B ∧ x.1 2 ∈ m.1}] (φ (Q.toVec w), w.2)) (𝓝[W.space] w) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hκ.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [nhdsWithin_le_nhds (hκ.eventually h.mem_space),
        nhdsWithin_le_nhds (hv.eventually h.left_inv), self_mem_nhdsWithin] with x hx hx' hxB
      have e : φ (Q.toVec (κ (x.1, Q.vec x.2), x.2)) = x.1 := hx'
      refine hx.2 ⟨hxB.1, ?_, ?_⟩ <;> rw [e]
      exact hxB.2
    refine le_trans ?_ (map_mono h1)
    rw [map_map]
    refine le_of_eq_of_le map_id.symm (le_of_eq (Filter.map_congr ?_))
    filter_upwards [nhdsWithin_le_nhds (hv.eventually h.left_inv)] with x hx
    exact Prod.ext hx.symm rfl

end WalledFamily

/-- The conditions on a cover of the space `Y` over the parameters in `B` by open parts `U i` of
families `W i` of manifolds with walls.  The maps `f i` are the positions in these families; they
are smooth functions of each other. -/
structure IsWalledCover {Y ι : Type*} [TopologicalSpace Y] (B : Set Q.Point) (base : Y → Q.Point)
    (wall : Set Y) (U : ι → Set Y) (W : ι → WalledFamily Q)
    (f : ∀ i, Y → Fin (W i).dim → ℝ) : Prop where
  isManifold : ∀ i, (W i).IsManifold B
  isOpen : ∀ i, IsOpen (U i)
  exists_mem : ∀ y, ∃ i, y ∈ U i
  injOn : ∀ i, InjOn (fun y => (f i y, base y)) (U i)
  map_nhds : ∀ i, ∀ y ∈ U i,
    map (fun z => (f i z, base z)) (𝓝 y) = 𝓝[(W i).space] (f i y, base y)
  mem_wall : ∀ i, ∀ y ∈ U i, y ∈ wall ↔ (f i y, base y) ∈ (W i).wall
  isSmoothAlong : ∀ i j, ∀ y ∈ U i, y ∈ U j → Q.IsSmoothAlong base (f i) (f j) y

namespace IsWalledCover

variable {Y ι : Type*} [TopologicalSpace Y] {base : Y → Q.Point} {wall : Set Y} {U : ι → Set Y}
  {W : ι → WalledFamily Q} {f : ∀ i, Y → Fin (W i).dim → ℝ}

/-- The positions of a piece lie in its family. -/
theorem mem_space (h : IsWalledCover B base wall U W f) {i : ι} {y : Y} (hy : y ∈ U i) :
    (f i y, base y) ∈ (W i).space := by
  have h1 : pure (f i y, base y) ≤ 𝓝[(W i).space] (f i y, base y) := by
    rw [← h.map_nhds i y hy, ← map_pure (fun z => (f i z, base z)) y]
    exact map_mono (pure_le_nhds y)
  exact h1 self_mem_nhdsWithin

/-- Every point of a piece has a chart in which the positions are smooth, and conversely. -/
theorem exists_chart (h : IsWalledCover B base wall U W f) {i : ι} {y : Y} (hy : y ∈ U i) :
    ∃ (V : Set Y) (m : Set ℝ × Set ℝ) (t : Y → Fin 3 → ℝ), IsOpen V ∧ y ∈ V ∧ V ⊆ U i ∧
      m ∈ wallModels ∧ InjOn (fun z => (t z, base z)) V ∧ ∀ z ∈ V,
        map (fun z => (t z, base z)) (𝓝 z) = 𝓝[{x | x.2 ∈ B ∧ x.1 2 ∈ m.1}] (t z, base z) ∧
          (z ∈ wall ↔ t z 2 ∈ m.2) ∧ Q.IsSmoothAlong base (f i) t z ∧
            Q.IsSmoothAlong base t (f i) z := by
  obtain ⟨m, φ, κ, hc⟩ := (h.isManifold i).exists_isChartAt _ (h.mem_space hy)
  have hf : ∀ z ∈ U i, Tendsto (fun z => (f i z, base z)) (𝓝 z) (𝓝[(W i).space] (f i z, base z)) :=
    fun z hz => (h.map_nhds i z hz).le
  obtain ⟨V, hV, hVo, hyV⟩ := eventually_nhds_iff.1 (((h.isOpen i).eventually_mem hy).and
    (((hf y hy).mono_right nhdsWithin_le_nhds).eventually hc.eventually_isChartAt))
  refine ⟨V, m, fun z => φ (Q.toVec (f i z, base z)), hVo, hyV, fun z hz => (hV z hz).1,
    hc.mem_wallModels, fun z hz z' hz' e => ?_, fun z hz => ?_⟩
  · obtain ⟨hzU, hz⟩ := hV z hz
    obtain ⟨hzU', hz'⟩ := hV z' hz'
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    refine h.injOn i hzU hzU' (Prod.ext ?_ e2)
    have e3 := (hz.mem_space.self_of_nhds.1 (h.mem_space hzU)).2.2
    have e4 := (hz'.mem_space.self_of_nhds.1 (h.mem_space hzU')).2.2
    exact e3.symm.trans ((congrArg₂ (fun a b => κ (a, Q.vec b)) e1 e2).trans e4)
  · obtain ⟨hzU, hz⟩ := hV z hz
    refine ⟨?_, ?_, ⟨φ, hz.contDiffAt, .of_forall fun _ => rfl⟩, ⟨κ, hz.contDiffAt_symm, ?_⟩⟩
    · refine Eq.trans ?_ (WalledFamily.map_chart hz (h.mem_space hzU))
      rw [← h.map_nhds i z hzU, map_map]
      rfl
    · exact (h.mem_wall i z hzU).trans
        (hz.mem_wall.self_of_nhds.trans (and_iff_right (h.mem_space hzU)))
    · filter_upwards [(hf z hzU).eventually (nhdsWithin_le_nhds hz.mem_space),
        (hf z hzU).eventually self_mem_nhdsWithin] with z' h1 h2
      exact (h1.1 h2).2.2.symm

/-- **A space that is covered by pieces of families of manifolds with walls has an atlas.**  The
positions in the pieces are smooth functions of the charts, and conversely. -/
theorem exists_isWalledAtlas (h : IsWalledCover B base wall U W f) :
    ∃ (V : Y → Set Y) (m : Y → Set ℝ × Set ℝ) (t : Y → Y → Fin 3 → ℝ),
      IsWalledAtlas B base wall V m t ∧ ∀ i x, ∀ y ∈ U i, y ∈ V x →
        Q.IsSmoothAlong base (f i) (t x) y ∧ Q.IsSmoothAlong base (t x) (f i) y := by
  choose i hi using h.exists_mem
  choose V m t hV hyV hVU hm hinj ht using fun y => h.exists_chart (hi y)
  have H : ∀ j x, ∀ y ∈ U j, y ∈ V x →
      Q.IsSmoothAlong base (f j) (t x) y ∧ Q.IsSmoothAlong base (t x) (f j) y := fun j x y hj hx =>
    ⟨(h.isSmoothAlong j (i x) y hj (hVU x hx)).trans (ht x y hx).2.2.1,
      (ht x y hx).2.2.2.trans (h.isSmoothAlong (i x) j y (hVU x hx) hj)⟩
  exact ⟨V, m, t, ⟨hV, fun y => ⟨y, hyV y⟩, hm, hinj, fun x y hy => (ht x y hy).1,
    fun x y hy => (ht x y hy).2.1, fun x x' y hy hy' =>
      (ht x y hy).2.2.2.trans (H (i x) x' y (hVU x hy) hy').1⟩, H⟩

/-- **A space that is covered by pieces of families of manifolds with walls is itself such a
family**, in some `ℝ^N`.  The positions in this family are smooth functions of those in the pieces,
and conversely. -/
theorem exists_isManifold [T2Space Y] [SecondCountableTopology Y] [FiniteDimensional ℝ Q.Vec]
    (h : IsWalledCover B base wall U W f) (hB : IsClosed B) :
    ∃ (V : WalledFamily Q) (e : Y → Fin V.dim → ℝ), V.IsManifold B ∧
      IsEmbedding (fun y => (e y, base y)) ∧ range (fun y => (e y, base y)) = V.space ∧
        (∀ y, (e y, base y) ∈ V.wall ↔ y ∈ wall) ∧ ∀ i, ∀ y ∈ U i,
          Q.IsSmoothAlong base (f i) e y ∧ Q.IsSmoothAlong base e (f i) y := by
  obtain ⟨V, m, t, hA, ht⟩ := h.exists_isWalledAtlas
  obtain ⟨N, e, he, hs, hM⟩ := hA.exists_isManifold hB
  refine ⟨_, e, hM, he, rfl, fun y => he.injective.mem_set_image, fun i y hy => ?_⟩
  obtain ⟨x, hx⟩ := hA.exists_mem y
  exact ⟨(ht i x y hy hx).1.trans (hs x y hx).1, (hs x y hx).2.trans (ht i x y hy hx).2⟩

end IsWalledCover

end HigherFusion

end
