import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Unframed

/-!
# Abstract families of manifolds with walls

A family of manifolds with walls over a space of parameters may be given as a space with charts,
without a surrounding `ℝ^N`.

## Main definitions

* `HigherFusion.ParameterSpace.IsSmoothAlong`: near a point a function is a smooth function of the
  values of another one and of the parameters.
* `HigherFusion.IsWalledAtlas`: the charts of an abstract family of manifolds with walls.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace HigherFusion

variable {Q : ParameterSpace} {Y E F F' ι : Type*} [TopologicalSpace Y] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F']
  [NormedSpace ℝ F']

namespace ParameterSpace

/-- Near the point `y` of a space over the parameters the function `g` is a smooth function of the
values of `f` and of the parameters. -/
def IsSmoothAlong (Q : ParameterSpace) (base : Y → Q.Point) (f : Y → E) (g : Y → F) (y : Y) :
    Prop :=
  ∃ G : E × Q.Vec → F, (∀ᶠ v in 𝓝 (f y, Q.vec (base y)), ContDiffAt ℝ ∞ G v) ∧
    ∀ᶠ z in 𝓝 y, g z = G (f z, Q.vec (base z))

variable {base : Y → Q.Point} {f : Y → E} {g : Y → F} {k : Y → F'} {y : Y}

/-- A function is a smooth function of its own values. -/
theorem isSmoothAlong_refl : Q.IsSmoothAlong base f f y :=
  ⟨Prod.fst, .of_forall fun _ => contDiffAt_fst, .of_forall fun _ => rfl⟩

/-- Smooth functions of smooth functions are smooth. -/
theorem IsSmoothAlong.trans (hg : Q.IsSmoothAlong base f g y) (hk : Q.IsSmoothAlong base g k y) :
    Q.IsSmoothAlong base f k y := by
  obtain ⟨G, hG, hgG⟩ := hg
  obtain ⟨K, hK, hkK⟩ := hk
  have h0 : G (f y, Q.vec (base y)) = g y := hgG.self_of_nhds.symm
  refine ⟨fun v => K (G v, v.2), ?_, ?_⟩
  · have hc : ContinuousAt (fun v : E × Q.Vec => (G v, v.2)) (f y, Q.vec (base y)) :=
      hG.self_of_nhds.continuousAt.prodMk continuousAt_snd
    have h1 := hc.eventually (p := fun v => ContDiffAt ℝ ∞ K v) (by
      beta_reduce
      rw [h0]
      exact hK)
    filter_upwards [hG, h1] with v hv hv'
    exact ContDiffAt.comp (g := K) v hv' (hv.prodMk contDiffAt_snd)
  · filter_upwards [hgG, hkK] with z hz hz'
    rw [hz', hz]

/-- Smooth functions of continuous functions are continuous. -/
theorem IsSmoothAlong.continuousAt (hg : Q.IsSmoothAlong base f g y) (hf : ContinuousAt f y)
    (hb : ContinuousAt base y) : ContinuousAt g y := by
  obtain ⟨G, hG, hgG⟩ := hg
  refine (ContinuousAt.comp (g := G) (f := fun z => (f z, Q.vec (base z)))
    hG.self_of_nhds.continuousAt (hf.prodMk (Q.continuous_vec.continuousAt.comp hb))).congr ?_
  filter_upwards [hgG] with z hz
  exact hz.symm

end ParameterSpace

/-- The conditions on the charts of an abstract family of manifolds with walls over the set `B` of
parameters.  A chart has the open domain `U i` and the coordinates `t i`, which with the parameter
take it onto an open part of the standard manifold with the wall `m i`. -/
structure IsWalledAtlas (B : Set Q.Point) (base : Y → Q.Point) (wall : Set Y) (U : ι → Set Y)
    (m : ι → Set ℝ × Set ℝ) (t : ι → Y → Fin 3 → ℝ) : Prop where
  isOpen : ∀ i, IsOpen (U i)
  exists_mem : ∀ y, ∃ i, y ∈ U i
  mem_wallModels : ∀ i, m i ∈ wallModels
  injOn : ∀ i, InjOn (fun y => (t i y, base y)) (U i)
  map_nhds : ∀ i, ∀ y ∈ U i, map (fun z => (t i z, base z)) (𝓝 y) =
    𝓝[{x | x.2 ∈ B ∧ x.1 2 ∈ (m i).1}] (t i y, base y)
  mem_wall : ∀ i, ∀ y ∈ U i, y ∈ wall ↔ t i y 2 ∈ (m i).2
  isSmoothAlong : ∀ i j, ∀ y ∈ U i, y ∈ U j → Q.IsSmoothAlong base (t i) (t j) y

namespace IsWalledAtlas

variable {B : Set Q.Point} {base : Y → Q.Point} {wall : Set Y} {U : ι → Set Y}
  {m : ι → Set ℝ × Set ℝ} {t : ι → Y → Fin 3 → ℝ}

/-- The coordinates of a chart are continuous on its domain. -/
theorem continuousAt (h : IsWalledAtlas B base wall U m t) {i : ι} {y : Y} (hy : y ∈ U i) :
    ContinuousAt (fun z => (t i z, base z)) y := by
  rw [ContinuousAt, Tendsto, h.map_nhds i y hy]
  exact nhdsWithin_le_nhds

/-- The projection to the parameters is continuous. -/
theorem continuous_base (h : IsWalledAtlas B base wall U m t) : Continuous base :=
  continuous_iff_continuousAt.2 fun y =>
    have ⟨_, hi⟩ := h.exists_mem y
    (h.continuousAt hi).snd

/-- The coordinates of a chart lead to its model. -/
theorem mem_model (h : IsWalledAtlas B base wall U m t) {i : ι} {y : Y} (hy : y ∈ U i) :
    base y ∈ B ∧ t i y 2 ∈ (m i).1 := by
  have h1 : pure (t i y, base y) ≤ 𝓝[{x | x.2 ∈ B ∧ x.1 2 ∈ (m i).1}] (t i y, base y) := by
    rw [← h.map_nhds i y hy, ← map_pure (fun z => (t i z, base z)) y]
    exact map_mono (pure_le_nhds y)
  exact h1 self_mem_nhdsWithin

/-- Points of the domain of a chart with near coordinates are near. -/
theorem eventually_of_eventually (h : IsWalledAtlas B base wall U m t) {i : ι} {y : Y}
    (hy : y ∈ U i) {p : Y → Prop} (hp : ∀ᶠ z in 𝓝 y, p z) :
    ∀ᶠ x in 𝓝 (t i y, base y), ∀ z ∈ U i, (t i z, base z) = x → p z := by
  have h1 : (fun z => (t i z, base z)) '' {z | p z ∧ z ∈ U i} ∈
      𝓝[{x | x.2 ∈ B ∧ x.1 2 ∈ (m i).1}] (t i y, base y) := by
    rw [← h.map_nhds i y hy]
    exact image_mem_map (hp.and ((h.isOpen i).mem_nhds hy))
  filter_upwards [mem_nhdsWithin_iff_eventually.1 h1] with x hx z hz hzx
  obtain ⟨z', hz', h2⟩ := hx (hzx ▸ h.mem_model hz)
  exact h.injOn i hz'.2 hz (h2.trans hzx.symm) ▸ hz'.1

/-- Every point of the model with near coordinates comes from a near point. -/
theorem exists_of_eventually (h : IsWalledAtlas B base wall U m t) {i : ι} {y : Y}
    (hy : y ∈ U i) {p : Y → Prop} (hp : ∀ᶠ z in 𝓝 y, p z) :
    ∀ᶠ x in 𝓝 (t i y, base y), x.2 ∈ B → x.1 2 ∈ (m i).1 → ∃ z, p z ∧ (t i z, base z) = x := by
  have h1 : (fun z => (t i z, base z)) '' {z | p z} ∈
      𝓝[{x | x.2 ∈ B ∧ x.1 2 ∈ (m i).1}] (t i y, base y) := by
    rw [← h.map_nhds i y hy]
    exact image_mem_map hp
  filter_upwards [mem_nhdsWithin_iff_eventually.1 h1] with x hx h2 h3
  exact hx ⟨h2, h3⟩

/-- A family over a closed set of parameters of finite dimension is locally compact. -/
theorem locallyCompactSpace [FiniteDimensional ℝ Q.Vec] (h : IsWalledAtlas B base wall U m t)
    (hB : IsClosed B) : LocallyCompactSpace Y := by
  have := Q.t2Space
  have : ProperSpace Q.Vec := FiniteDimensional.proper ℝ Q.Vec
  have : LocallyCompactSpace Q.Point := (Function.LeftInverse.isClosedEmbedding Q.retract_vec
    Q.continuous_retract Q.continuous_vec).locallyCompactSpace
  refine ⟨fun y s hs => ?_⟩
  obtain ⟨i, hi⟩ := h.exists_mem y
  have hm : IsClosed (m i).1 := by
    rcases h.mem_wallModels i with h1 | h1 | h1 | h1 | h1 <;> rw [h1]
    exacts [isClosed_univ, isClosed_univ, isClosed_Ici, isClosed_Iic, isClosed_singleton]
  obtain ⟨L, hL, hLs, hLc⟩ := local_compact_nhds
    (h.exists_of_eventually hi (p := (· ∈ s ∩ U i)) (inter_mem hs ((h.isOpen i).mem_nhds hi)))
  let L' : Set ((Fin 3 → ℝ) × Q.Point) := L ∩ {x | x.2 ∈ B ∧ x.1 2 ∈ (m i).1}
  have hL' : IsCompact L' := hLc.inter_right ((hB.preimage continuous_snd).inter
    (hm.preimage ((continuous_apply 2).comp' continuous_fst)))
  have hg : ∀ x : L', ∃ z, z ∈ s ∩ U i ∧ (t i z, base z) = x.1 := fun x => hLs x.2.1 x.2.2.1 x.2.2.2
  choose g hgs hg using hg
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun x p hp => by
    have h1 := h.eventually_of_eventually (hgs x).2 hp
    rw [hg x] at h1
    refine mem_map.2 ?_
    filter_upwards [continuous_subtype_val.continuousAt.eventually h1] with x' hx'
    exact hx' _ (hgs x').2 (hg x')
  have := isCompact_iff_compactSpace.1 hL'
  refine ⟨range g, ?_, range_subset_iff.2 fun x => (hgs x).1, isCompact_range hgc⟩
  filter_upwards [(h.continuousAt hi).eventually hL, (h.isOpen i).mem_nhds hi] with z hz hz'
  exact ⟨⟨_, hz, h.mem_model hz'⟩, h.injOn i (hgs _).2 hz' (hg _)⟩

end IsWalledAtlas

end HigherFusion

end
