import Canon.Lemmas.Analysis.Calculus.OpenGluing
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.StratumProduct
import Mathlib.Topology.LocallyClosed

/-!
# Fields on manifolds with walls that lift the rays to a vertex

A family of manifolds with walls over the cube carries a smooth field that is tangent to the
manifolds and to their walls and lifts the field `1 - u` of the cube, whose trajectories are the
rays to the vertex `u = 1`.  Over the stratum the family is a product with the fibre over the
vertex; there the field can be chosen so that near infinity its trajectories are constant in the
fibre.

## Main results

* `HigherFusion.FramedFamily.exists_isOpen`: manifolds and their walls are closed in an open set.
* `HigherFusion.FramedFamily.exists_field`: the field.
-/

open Set Filter Topology
open scoped ContDiff Matrix

noncomputable section

/-- The velocity of a curve that goes into a set is a direction of its tangent cone. -/
theorem mem_tangentConeAt_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {γ : ℝ → E} {v : E} (hγ : HasDerivAt γ v 0) (h : ∀ᶠ s in 𝓝[>] 0, γ s ∈ S) :
    v ∈ tangentConeAt ℝ S (γ 0) := by
  refine mem_tangentConeAt_of_seq (𝓝[>] (0 : ℝ)) (fun s => s⁻¹) (fun s => γ s - γ 0) ?_ ?_ ?_
  · have h := (hγ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds : Tendsto γ (𝓝[>] 0) _)
    simpa using h.sub_const (γ 0)
  · simpa using h
  · have h := (hasDerivWithinAt_iff_tendsto_slope' (self_notMem_Ioi (a := (0 : ℝ)))).1
      (hγ.hasDerivWithinAt (s := Ioi 0))
    refine h.congr fun s => ?_
    rw [slope, sub_zero, vsub_eq_sub]

namespace HigherFusion

open ParameterSpace (cube)

variable {P : ParameterSpace} {j N : ℕ}

/-- The point at the time `s` of the ray from a point over the cube to the vertex `u = 1`. -/
def ray (b : (P.prod (cube j)).Point) (s : ℝ) : (P.prod (cube j)).Point :=
  (b.1, fun k => b.2 k + s * (1 - b.2 k))

/-- The velocity of the ray. -/
def rayDir (v : (P.prod (cube j)).Vec) : (P.prod (cube j)).Vec := (0, fun k => 1 - v.2 k)

/-- The coordinates of the points of the ray. -/
theorem vec_ray (b : (P.prod (cube j)).Point) (s : ℝ) :
    (P.prod (cube j)).vec (ray b s) = (P.prod (cube j)).vec b +
      s • rayDir ((P.prod (cube j)).vec b) := by
  refine Prod.ext ?_ rfl
  change P.vec b.1 = P.vec b.1 + s • 0
  rw [smul_zero, add_zero]

/-- The ray starts at its point. -/
theorem ray_zero (b : (P.prod (cube j)).Point) : ray b 0 = b :=
  Prod.ext rfl (funext fun k => by simp [ray])

/-- The ray is continuous. -/
theorem continuous_ray (b : (P.prod (cube j)).Point) : Continuous (ray b) :=
  continuous_const.prodMk (continuous_pi fun _ => by fun_prop)

/-- The ray stays over the cube. -/
theorem eventually_ray_mem_overCube {b : (P.prod (cube j)).Point} (hb : b ∈ overCube P j) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ray b s ∈ overCube P j := by
  filter_upwards [Ioc_mem_nhdsGT one_pos] with s hs k
  have h := hb k
  change b.2 k + s * (1 - b.2 k) ∈ Icc 0 1
  constructor <;> nlinarith [h.1, h.2, hs.1, hs.2]

/-- Over the stratum the ray can be continued. -/
theorem eventually_ray_mem_overStratum {b : (P.prod (cube j)).Point} (hb : b ∈ overStratum P j) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ray b s ∈ overStratum P j := by
  refine eventually_all.2 fun k => ?_
  have h := hb k
  have hc : Continuous fun s : ℝ => b.2 k + s * (1 - b.2 k) := by fun_prop
  have h0 := hc.tendsto 0
  simp only [zero_mul, add_zero] at h0
  filter_upwards [h0.eventually_const_lt h.1, Iio_mem_nhds one_pos] with s h1 h2
  refine ⟨h1, ?_⟩
  change b.2 k + s * (1 - b.2 k) ≤ 1
  nlinarith [h.2, h2.out]

section Lift

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {τ : (P.prod (cube j)).Points N → F} {σ : F × (P.prod (cube j)).Point → Fin N → ℝ}
  {a : (Fin N → ℝ) × (P.prod (cube j)).Vec → F} {b : F × (P.prod (cube j)).Vec → Fin N → ℝ}

/-- The lift of the ray along which the coordinates `τ` are constant; `σ` leads back. -/
def rayLift (τ : (P.prod (cube j)).Points N → F) (σ : F × (P.prod (cube j)).Point → Fin N → ℝ)
    (w : (P.prod (cube j)).Points N) (s : ℝ) : (P.prod (cube j)).Points N :=
  (σ (τ w, ray w.2 s), ray w.2 s)

/-- The velocity of the lift of the ray, from smooth extensions of both maps. -/
def liftDir (a : (Fin N → ℝ) × (P.prod (cube j)).Vec → F)
    (b : F × (P.prod (cube j)).Vec → Fin N → ℝ) (v : (Fin N → ℝ) × (P.prod (cube j)).Vec) :
    (Fin N → ℝ) × (P.prod (cube j)).Vec :=
  (fderiv ℝ b (a v, v.2) (0, rayDir v.2), rayDir v.2)

/-- The velocity of the lift is smooth. -/
theorem eventually_contDiffAt_liftDir {x : (Fin N → ℝ) × (P.prod (cube j)).Vec}
    (ha : ∀ᶠ v in 𝓝 x, ContDiffAt ℝ ∞ a v) (hb : ∀ᶠ p in 𝓝 (a x, x.2), ContDiffAt ℝ ∞ b p) :
    ∀ᶠ v in 𝓝 x, ContDiffAt ℝ ∞ (liftDir a b) v := by
  have hc : Tendsto (fun v : (Fin N → ℝ) × (P.prod (cube j)).Vec => (a v, v.2)) (𝓝 x)
      (𝓝 (a x, x.2)) :=
    ha.self_of_nhds.continuousAt.tendsto.prodMk_nhds (continuous_snd.tendsto _)
  filter_upwards [ha, hc.eventually hb] with v h1 h2
  have h3 : ContDiff ℝ ∞ fun v : (Fin N → ℝ) × (P.prod (cube j)).Vec => rayDir v.2 :=
    contDiff_const.prodMk (contDiff_pi.2 fun k => contDiff_const.sub
      ((contDiff_apply ℝ ℝ k).comp (contDiff_snd.comp contDiff_snd)))
  exact (((h2.fderiv_right (m := ∞) (by simp)).comp v (h1.prodMk contDiffAt_snd)).clm_apply
    (contDiffAt_const.prodMk h3.contDiffAt)).prodMk h3.contDiffAt

/-- The velocity of the lift is its derivative. -/
theorem hasDerivAt_rayLift {z : (P.prod (cube j)).Points N}
    (ha : τ z = a ((P.prod (cube j)).toVec z))
    (hb : DifferentiableAt ℝ b (τ z, (P.prod (cube j)).vec z.2))
    (hσ : ∀ᶠ s in 𝓝 (0 : ℝ), σ (τ z, ray z.2 s) = b (τ z, (P.prod (cube j)).vec (ray z.2 s))) :
    HasDerivAt (fun s => (P.prod (cube j)).toVec (rayLift τ σ z s))
      (liftDir a b ((P.prod (cube j)).toVec z)) 0 := by
  set r := rayDir ((P.prod (cube j)).vec z.2) with hr
  have hl : HasDerivAt (fun s : ℝ => (P.prod (cube j)).vec z.2 + s • r) r 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const r).const_add ((P.prod (cube j)).vec z.2)
  have h1 : HasDerivAt (fun s : ℝ => b (τ z, (P.prod (cube j)).vec z.2 + s • r))
      (fderiv ℝ b (τ z, (P.prod (cube j)).vec z.2) (0, r)) 0 := by
    refine HasFDerivAt.comp_hasDerivAt 0 ?_ ((hasDerivAt_const 0 (τ z)).prodMk hl)
    rw [zero_smul, add_zero]
    exact hb.hasFDerivAt
  rw [ha] at h1
  refine (h1.prodMk hl).congr_of_eventuallyEq (hσ.mono fun s hs => ?_)
  rw [vec_ray, ha] at hs
  exact Prod.ext ((congrArg σ (by rw [ha])).trans hs) (vec_ray z.2 s)

end Lift

namespace FramedFamily

open ParameterSpace

section

variable {Q : ParameterSpace} {W : FramedFamily Q} {B : Set Q.Point} {w : Q.Points W.dim}
  {m : Set ℝ × Set ℝ} {φ : (Fin W.dim → ℝ) × Q.Vec → Fin 3 → ℝ}
  {κ : (Fin 3 → ℝ) × Q.Vec → Fin W.dim → ℝ}

/-- A chart at a point is a chart at the points nearby. -/
theorem IsChartAt.eventually_isChartAt (h : W.IsChartAt B w m φ κ) :
    ∀ᶠ z in 𝓝 w, W.IsChartAt B z m φ κ := by
  have h1 : Tendsto Q.toVec (𝓝 w) (𝓝 (Q.toVec w)) := continuous_toVec.tendsto w
  have h2 : Tendsto (fun z : Q.Points W.dim => (φ (Q.toVec z), Q.vec z.2)) (𝓝 w)
      (𝓝 (φ (Q.toVec w), Q.vec w.2)) :=
    (h.contDiffAt.self_of_nhds.continuousAt.tendsto.comp h1).prodMk_nhds
      ((Q.continuous_vec.comp continuous_snd).tendsto w)
  filter_upwards [h1.eventually h.contDiffAt.eventually_nhds,
    h2.eventually h.contDiffAt_symm.eventually_nhds, h2.eventually h.left_inv.eventually_nhds,
    h.mem_space.eventually_nhds, h.mem_wall.eventually_nhds] with z h3 h4 h5 h6 h7
  exact ⟨h.mem_wallModels, h3, h4, h5, h6, h7⟩

/-- Near a chart the limits of points of the manifold are in it, and so are those of the wall. -/
theorem IsChartAt.mem_of_mem_closure (h : W.IsChartAt B w m φ κ) (hB : IsClosed B) :
    (w ∈ closure W.space → w ∈ W.space) ∧ (w ∈ W.space → w ∈ closure W.wall → w ∈ W.wall) := by
  have hm : IsClosed m.1 ∧ IsClosed m.2 := by
    have hm := h.mem_wallModels
    simp only [wallModels, mem_insert_iff, mem_singleton_iff] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    exacts [⟨isClosed_univ, isClosed_empty⟩, ⟨isClosed_univ, isClosed_singleton⟩,
      ⟨isClosed_Ici, isClosed_singleton⟩, ⟨isClosed_Iic, isClosed_singleton⟩,
      ⟨isClosed_singleton, isClosed_singleton⟩]
  have hφ : ContinuousAt (fun y => φ (Q.toVec y)) w :=
    h.contDiffAt.self_of_nhds.continuousAt.comp continuous_toVec.continuousAt
  have hκ : ContinuousAt (fun y : Q.Points W.dim => κ (φ (Q.toVec y), Q.vec y.2)) w :=
    ContinuousAt.comp (g := κ) h.contDiffAt_symm.self_of_nhds.continuousAt
      (hφ.prodMk (Q.continuous_vec.comp continuous_snd).continuousAt)
  constructor
  · intro hw
    have h2 : ∃ᶠ y in 𝓝 w, y.2 ∈ B ∧ φ (Q.toVec y) 2 ∈ m.1 ∧
        κ (φ (Q.toVec y), Q.vec y.2) - y.1 = 0 :=
      ((mem_closure_iff_frequently.1 hw).and_eventually h.mem_space).mono fun y hy =>
        (hy.2.1 hy.1).imp id (And.imp id sub_eq_zero.2)
    refine (h.mem_space.self_of_nhds).2 ⟨?_, ?_, ?_⟩
    · exact hB.mem_of_frequently_of_tendsto (h2.mono fun y hy => hy.1) (continuous_snd.tendsto w)
    · exact hm.1.mem_of_frequently_of_tendsto (h2.mono fun y hy => hy.2.1)
        (((continuous_apply 2).tendsto _).comp hφ)
    · exact sub_eq_zero.1 (isClosed_singleton.mem_of_frequently_of_tendsto
        (h2.mono fun y hy => hy.2.2) (hκ.sub continuousAt_fst))
  · intro hw hw'
    have h2 : ∃ᶠ y in 𝓝 w, φ (Q.toVec y) 2 ∈ m.2 :=
      ((mem_closure_iff_frequently.1 hw').and_eventually h.mem_wall).mono fun y hy =>
        (hy.2.1 hy.1).2
    exact (h.mem_wall.self_of_nhds).2 ⟨hw, hm.2.mem_of_frequently_of_tendsto h2
      (((continuous_apply 2).tendsto _).comp hφ)⟩

/-- Manifolds and their walls are closed in an open set. -/
theorem exists_isOpen (hW : ∀ w ∈ W.space, ∃ m φ κ, W.IsChartAt B w m φ κ)
    (hsub : W.wall ⊆ W.space) (hB : IsClosed B) :
    ∃ O Z Z' : Set ((Fin W.dim → ℝ) × Q.Vec), IsOpen O ∧ IsClosed Z ∧ IsClosed Z' ∧
      Q.toVec '' W.space = O ∩ Z ∧ Q.toVec '' W.wall = O ∩ Z' := by
  obtain ⟨O, Z, hO, hZ, hs⟩ : IsLocallyClosed W.space := by
    refine ((isLocallyClosed_tfae W.space).out 0 3).2 fun w hw => ?_
    obtain ⟨m, φ, κ, h⟩ := hW w hw
    obtain ⟨U, hU, hUo, hwU⟩ := eventually_nhds_iff.1 h.eventually_isChartAt
    exact ⟨U, hwU, hUo, fun z hz => ((hU z hz.1).mem_of_mem_closure hB).1 hz.2⟩
  have hw : W.wall = O ∩ (Z ∩ closure W.wall) := by
    rw [← inter_assoc, ← hs]
    refine Subset.antisymm (subset_inter hsub subset_closure) fun w hw => ?_
    obtain ⟨m, φ, κ, h⟩ := hW w hw.1
    exact (h.mem_of_mem_closure hB).2 hw.1 hw.2
  have he : IsClosedEmbedding (Q.toVec (N := W.dim)) :=
    Function.LeftInverse.isClosedEmbedding Q.ofVec_toVec continuous_ofVec continuous_toVec
  obtain ⟨O', hO', rfl⟩ := he.isInducing.isOpen_iff.1 hO
  refine ⟨O', _, _, hO', he.isClosedMap Z hZ,
    he.isClosedMap _ (hZ.inter (isClosed_closure (s := W.wall))), ?_, ?_⟩
  · rw [inter_comm O', ← image_inter_preimage, inter_comm Z, ← hs]
  · rw [inter_comm O', ← image_inter_preimage, inter_comm (Z ∩ closure W.wall), ← hw]

end

variable {W : FramedFamily (P.prod (cube j))} {w : (P.prod (cube j)).Points W.dim}
  {m : Set ℝ × Set ℝ} {φ : (Fin W.dim → ℝ) × (P.prod (cube j)).Vec → Fin 3 → ℝ}
  {κ : (Fin 3 → ℝ) × (P.prod (cube j)).Vec → Fin W.dim → ℝ}

/-- The lift of the ray that is constant in the coordinates of a chart stays in the manifold and in
the wall. -/
theorem IsChartAt.eventually_rayLift_mem (h : W.IsChartAt (overCube P j) w m φ κ)
    (hw : w ∈ W.space) :
    rayLift (fun z => φ ((P.prod (cube j)).toVec z))
        (fun y => κ (y.1, (P.prod (cube j)).vec y.2)) w 0 = w ∧
      HasDerivAt (fun s => (P.prod (cube j)).toVec (rayLift (fun z => φ ((P.prod (cube j)).toVec z))
        (fun y => κ (y.1, (P.prod (cube j)).vec y.2)) w s))
          (liftDir φ κ ((P.prod (cube j)).toVec w)) 0 ∧
        ∀ᶠ s in 𝓝[>] (0 : ℝ), rayLift (fun z => φ ((P.prod (cube j)).toVec z))
            (fun y => κ (y.1, (P.prod (cube j)).vec y.2)) w s ∈ W.space ∧
          (w ∈ W.wall → rayLift (fun z => φ ((P.prod (cube j)).toVec z))
            (fun y => κ (y.1, (P.prod (cube j)).vec y.2)) w s ∈ W.wall) := by
  obtain ⟨h1, h2, h3⟩ := (h.mem_space.self_of_nhds).1 hw
  set γ := rayLift (fun z => φ ((P.prod (cube j)).toVec z))
    (fun y => κ (y.1, (P.prod (cube j)).vec y.2)) w with hγ
  have h4 : γ 0 = w := by
    simp only [hγ, rayLift, ray_zero]
    exact Prod.ext h3 rfl
  have h5 : HasDerivAt (fun s => (P.prod (cube j)).toVec (γ s))
      (liftDir φ κ ((P.prod (cube j)).toVec w)) 0 :=
    hasDerivAt_rayLift rfl (h.contDiffAt_symm.self_of_nhds.differentiableAt (by simp))
      (.of_forall fun s => rfl)
  refine ⟨h4, h5, ?_⟩
  have h6 : ∀ {p : (P.prod (cube j)).Points W.dim → Prop}, (∀ᶠ z in 𝓝 w, p z) →
      ∀ᶠ s in 𝓝[>] (0 : ℝ), p (γ s) := fun hp => by
    have h7 := h5.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rw [h4] at h7
    simpa only [ofVec_toVec] using h7.eventually (eventually_nhds_toVec hp)
  have h7 : Tendsto (fun s => (φ ((P.prod (cube j)).toVec w), (P.prod (cube j)).vec (ray w.2 s)))
      (𝓝[>] 0) (𝓝 (φ ((P.prod (cube j)).toVec w), (P.prod (cube j)).vec w.2)) := by
    have h8 := ((P.prod (cube j)).continuous_vec.comp (continuous_ray w.2)).tendsto 0
    simp only [Function.comp_apply, ray_zero] at h8
    exact tendsto_const_nhds.prodMk_nhds (h8.mono_left nhdsWithin_le_nhds)
  filter_upwards [eventually_ray_mem_overCube h1, h6 h.mem_space, h6 h.mem_wall,
    h7.eventually h.left_inv] with s h8 h9 h10 h11
  have h12 : φ ((P.prod (cube j)).toVec (γ s)) = φ ((P.prod (cube j)).toVec w) := h11
  rw [h12] at h9 h10
  have h13 := h9.2 ⟨h8, h2, rfl⟩
  exact ⟨h13, fun hwall => h10.2 ⟨h13, ((h.mem_wall.self_of_nhds).1 hwall).2⟩⟩

/-- Near a point over the stratum the manifolds lie over the stratum. -/
theorem eventually_mem_overStratum
    (hW : ∀ w ∈ W.space, ∃ m φ κ, W.IsChartAt (overCube P j) w m φ κ) (hw : w ∈ W.space)
    (hw' : w.2 ∈ overStratum P j) : ∀ᶠ z in 𝓝 w, z ∈ W.space → z.2 ∈ overStratum P j := by
  obtain ⟨m, φ, κ, h⟩ := hW w hw
  have h1 : ∀ᶠ z in 𝓝 w, ∀ k, 0 < z.2.2 k := eventually_all.2 fun k =>
    (((continuous_apply k).comp (continuous_snd.comp continuous_snd)).tendsto w).eventually_const_lt
      (hw' k).1
  filter_upwards [h1, h.mem_space] with z h2 h3 hz k
  exact ⟨h2 k, ((h3.1 hz).1 k).2⟩

namespace IsProduct

variable {τ σ : (P.prod (cube j)).Points W.dim → Fin W.dim → ℝ}

/-- The lift of the ray that is constant in the fibre over the vertex starts at the point. -/
theorem rayLift_zero (h : W.IsProduct τ σ) (hw : w ∈ W.space) (hw' : w.2 ∈ overStratum P j) :
    rayLift τ σ w 0 = w := by
  simp only [rayLift, ray_zero]
  exact Prod.ext (h.fst w hw hw').2.1 rfl

/-- It stays in the manifold and in the wall, and the point of the fibre stays the same. -/
theorem eventually_rayLift_mem (h : W.IsProduct τ σ) (hw : w ∈ W.space)
    (hw' : w.2 ∈ overStratum P j) : ∀ᶠ s in 𝓝 (0 : ℝ), rayLift τ σ w s ∈ W.space ∧
      (w ∈ W.wall → rayLift τ σ w s ∈ W.wall) ∧ τ (rayLift τ σ w s) = τ w := by
  filter_upwards [eventually_ray_mem_overStratum hw'] with s hs
  have h1 := h.fst w hw hw'
  have h2 := h.snd (τ w, ray w.2 s) h1.1 hs
  refine ⟨h2.1, fun hwall => (h.fst _ h2.1 hs).2.2.1 ?_, h2.2⟩
  have e : τ (rayLift τ σ w s) = τ w := h2.2
  change (τ (rayLift τ σ w s), w.2.1, 1) ∈ W.wall
  rw [e]
  exact h1.2.2.2 hwall

/-- Its velocity is, near every point, a smooth function. -/
theorem exists_smooth (h : W.IsProduct τ σ) (hw : w ∈ W.space) (hw' : w.2 ∈ overStratum P j) :
    ∃ a b : (Fin W.dim → ℝ) × (P.prod (cube j)).Vec → Fin W.dim → ℝ,
      (∀ᶠ v in 𝓝 ((P.prod (cube j)).toVec w), ContDiffAt ℝ ∞ (liftDir a b) v) ∧
        ∀ᶠ z in 𝓝 w, z ∈ W.space → z.2 ∈ overStratum P j →
          HasDerivAt (fun s => (P.prod (cube j)).toVec (rayLift τ σ z s))
            (liftDir a b ((P.prod (cube j)).toVec z)) 0 := by
  obtain ⟨a, ha, haτ⟩ := h.smooth_fst w ⟨hw, hw'⟩
  have h1 := h.fst w hw hw'
  obtain ⟨b, hb, hbσ⟩ := h.smooth_snd (τ w, w.2) ⟨h1.1, hw'⟩
  have haw : τ w = a ((P.prod (cube j)).toVec w) := haτ.self_of_nhdsWithin ⟨hw, hw'⟩
  rw [eventually_nhdsWithin_iff] at haτ hbσ
  have hb' : ∀ᶠ p in 𝓝 (a ((P.prod (cube j)).toVec w), (P.prod (cube j)).vec w.2),
      ContDiffAt ℝ ∞ b p := haw ▸ hb
  refine ⟨a, b, eventually_contDiffAt_liftDir ha hb', ?_⟩
  have h2 : Tendsto (fun z : (P.prod (cube j)).Points W.dim =>
      ((a ((P.prod (cube j)).toVec z), z.2) : (P.prod (cube j)).Points W.dim)) (𝓝 w)
        (𝓝 (τ w, w.2)) := by
    rw [haw]
    exact (ha.self_of_nhds.continuousAt.tendsto.comp (continuous_toVec.tendsto w)).prodMk_nhds
      (continuous_snd.tendsto _)
  filter_upwards [haτ, h2.eventually ((continuous_toVec.tendsto (τ w, w.2)).eventually hb),
    h2.eventually hbσ.eventually_nhds] with z h3 h4 h5 hz hz'
  have h3 := h3 ⟨hz, hz'⟩
  rw [← h3] at h4 h5
  refine hasDerivAt_rayLift h3 (h4.differentiableAt (by simp)) ?_
  have hr : Tendsto (fun s : ℝ => ((τ z, ray z.2 s) : (P.prod (cube j)).Points W.dim)) (𝓝 0)
      (𝓝 (τ z, z.2)) := by
    have h7 := (continuous_ray z.2).tendsto 0
    rw [ray_zero] at h7
    exact tendsto_const_nhds.prodMk_nhds h7
  filter_upwards [hr.eventually h5, eventually_ray_mem_overStratum hz'] with s h8 h9
  exact h8 ⟨(h.fst z hz hz').1, h9⟩

end IsProduct

/-- The admissible values at a point of the field on the family: they lift the velocity of the ray
and are spanned by tangent directions of the manifold and the wall.  Where the function `E` is large
they are constant in the fibre over the vertex. -/
def fieldValues (W : FramedFamily (P.prod (cube j)))
    (τ σ : (P.prod (cube j)).Points W.dim → Fin W.dim → ℝ)
    (E : (Fin W.dim → ℝ) × (P.prod (cube j)).Vec → ℝ)
    (x : (Fin W.dim → ℝ) × (P.prod (cube j)).Vec) :
    Set ((Fin W.dim → ℝ) × (P.prod (cube j)).Vec) :=
  {v | v.2 = rayDir x.2 ∧ ∀ w ∈ W.space, (P.prod (cube j)).toVec w = x →
    v ∈ Submodule.span ℝ (tangentConeAt ℝ ((P.prod (cube j)).toVec '' W.space) x) ∧
    (w ∈ W.wall → v ∈ Submodule.span ℝ (tangentConeAt ℝ ((P.prod (cube j)).toVec '' W.wall) x)) ∧
    (w.2 ∈ overStratum P j → 1 ≤ (∏ k, w.2.2 k) * (1 + E x) →
      HasDerivAt (fun s => (P.prod (cube j)).toVec (rayLift τ σ w s)) v 0)}

variable {τ σ : (P.prod (cube j)).Points W.dim → Fin W.dim → ℝ}
  {E : (Fin W.dim → ℝ) × (P.prod (cube j)).Vec → ℝ}

/-- The admissible values are a convex set. -/
theorem convex_fieldValues (x : (Fin W.dim → ℝ) × (P.prod (cube j)).Vec) :
    Convex ℝ (W.fieldValues τ σ E x) := by
  intro a ha b hb s s' _ _ hss
  refine ⟨?_, fun w hw hx => ⟨?_, fun hwall => ?_, fun h1 h2 => ?_⟩⟩
  · change s • a.2 + s' • b.2 = _
    rw [ha.1, hb.1, ← add_smul, hss, one_smul]
  · exact add_mem (Submodule.smul_mem _ _ (ha.2 w hw hx).1)
      (Submodule.smul_mem _ _ (hb.2 w hw hx).1)
  · exact add_mem (Submodule.smul_mem _ _ ((ha.2 w hw hx).2.1 hwall))
      (Submodule.smul_mem _ _ ((hb.2 w hw hx).2.1 hwall))
  · have h3 := (ha.2 w hw hx).2.2 h1 h2
    rw [((hb.2 w hw hx).2.2 h1 h2).unique h3, ← add_smul, hss, one_smul]
    exact h3

/-- The velocity of a curve in the manifold, or in the wall, is spanned by tangent directions. -/
theorem mem_span_of_hasDerivAt {γ : ℝ → (P.prod (cube j)).Points W.dim}
    {v : (Fin W.dim → ℝ) × (P.prod (cube j)).Vec} (h0 : γ 0 = w)
    (hγ : HasDerivAt (fun s => (P.prod (cube j)).toVec (γ s)) v 0)
    (h : ∀ᶠ s in 𝓝[>] (0 : ℝ), γ s ∈ W.space ∧ (w ∈ W.wall → γ s ∈ W.wall)) :
    v ∈ Submodule.span ℝ (tangentConeAt ℝ ((P.prod (cube j)).toVec '' W.space)
      ((P.prod (cube j)).toVec w)) ∧
    (w ∈ W.wall → v ∈ Submodule.span ℝ (tangentConeAt ℝ ((P.prod (cube j)).toVec '' W.wall)
      ((P.prod (cube j)).toVec w))) := by
  subst h0
  exact ⟨Submodule.subset_span (mem_tangentConeAt_of_hasDerivAt hγ
    (h.mono fun s hs => mem_image_of_mem _ hs.1)), fun hwall => Submodule.subset_span
      (mem_tangentConeAt_of_hasDerivAt hγ (h.mono fun s hs => mem_image_of_mem _ (hs.2 hwall)))⟩

/-- Near every point of the manifolds there is a smooth field with admissible values. -/
theorem exists_local_field
    (hW : ∀ w ∈ W.space, ∃ m φ κ, W.IsChartAt (overCube P j) w m φ κ) (h : W.IsProduct τ σ)
    (hw : w ∈ W.space) (hE : ContinuousAt E ((P.prod (cube j)).toVec w)) :
    ∃ g, (∀ᶠ x in 𝓝 ((P.prod (cube j)).toVec w), ContDiffAt ℝ ∞ g x) ∧
      ∀ᶠ x in 𝓝 ((P.prod (cube j)).toVec w), g x ∈ W.fieldValues τ σ E x := by
  by_cases h1 : w.2 ∈ overStratum P j ∧
    1 ≤ (∏ k, w.2.2 k) * (1 + E ((P.prod (cube j)).toVec w))
  · obtain ⟨a, b, hg, hgz⟩ := h.exists_smooth hw h1.1
    refine ⟨_, hg, ?_⟩
    filter_upwards [eventually_nhds_toVec hgz, eventually_nhds_toVec
      (eventually_mem_overStratum hW hw h1.1)] with x h2 h3
    refine ⟨rfl, ?_⟩
    rintro z hz rfl
    rw [ofVec_toVec] at h2 h3
    have h4 := h2 hz (h3 hz)
    have h5 := mem_span_of_hasDerivAt (h.rayLift_zero hz (h3 hz)) h4 (nhdsWithin_le_nhds
      ((h.eventually_rayLift_mem hz (h3 hz)).mono fun s hs => ⟨hs.1, hs.2.1⟩))
    exact ⟨h5.1, h5.2, fun _ _ => h4⟩
  · obtain ⟨m, φ, κ, hχ⟩ := hW w hw
    refine ⟨liftDir φ κ, eventually_contDiffAt_liftDir hχ.contDiffAt hχ.contDiffAt_symm, ?_⟩
    have h2 : (∏ k, w.2.2 k) * (1 + E ((P.prod (cube j)).toVec w)) < 1 := by
      by_contra h2
      have h3 := ((hχ.mem_space.self_of_nhds).1 hw).1
      refine h1 ⟨fun k => ⟨(h3 k).1.lt_of_ne fun hk => h2 ?_, (h3 k).2⟩, not_lt.1 h2⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ k) hk.symm, zero_mul]
      exact one_pos
    have h3 : ∀ᶠ x : (Fin W.dim → ℝ) × (P.prod (cube j)).Vec in 𝓝 ((P.prod (cube j)).toVec w),
        (∏ k, x.2.2 k) * (1 + E x) < 1 := by
      refine ContinuousAt.eventually_lt ?_ continuousAt_const h2
      exact (Continuous.continuousAt (by fun_prop)).mul (continuousAt_const.add hE)
    filter_upwards [eventually_nhds_toVec hχ.eventually_isChartAt, h3] with x h4 h5
    refine ⟨rfl, ?_⟩
    rintro z hz rfl
    rw [ofVec_toVec] at h4
    obtain ⟨h6, h7, h8⟩ := h4.eventually_rayLift_mem hz
    have h9 := mem_span_of_hasDerivAt h6 h7 h8
    exact ⟨h9.1, h9.2, fun _ h10 => (h5.not_ge h10).elim⟩

/-- **The field.**  Let the manifolds be closed in the open set `O`.  Then there are a smooth field
on `O` that lifts the field `1 - u` of the cube and is tangent to the manifolds and their walls, and
a function with compact sublevel sets, such that the field is constant in the fibre over the vertex
where this function is large. -/
theorem exists_field [FiniteDimensional ℝ P.Vec]
    (hW : ∀ w ∈ W.space, ∃ m φ κ, W.IsChartAt (overCube P j) w m φ κ) (hsub : W.wall ⊆ W.space)
    (h : W.IsProduct τ σ) {O Z : Set ((Fin W.dim → ℝ) × P.Vec × (Fin j → ℝ))} (hO : IsOpen O)
    (hZ : IsClosed Z) (hs : (P.prod (cube j)).toVec '' W.space = O ∩ Z) :
    ∃ (X : (Fin W.dim → ℝ) × P.Vec × (Fin j → ℝ) → (Fin W.dim → ℝ) × P.Vec × (Fin j → ℝ))
      (E : (Fin W.dim → ℝ) × P.Vec × (Fin j → ℝ) → ℝ), ContDiffOn ℝ ∞ X O ∧
      (∀ x ∈ O, (X x).2 = (0, 1 - x.2.2)) ∧
      (∀ x ∈ (P.prod (cube j)).toVec '' W.space,
        X x ∈ Submodule.span ℝ (tangentConeAt ℝ ((P.prod (cube j)).toVec '' W.space) x)) ∧
      (∀ x ∈ (P.prod (cube j)).toVec '' W.wall,
        X x ∈ Submodule.span ℝ (tangentConeAt ℝ ((P.prod (cube j)).toVec '' W.wall) x)) ∧
      ContinuousOn E O ∧ (∀ x, 0 ≤ E x) ∧
      (∀ c, IsCompact {x ∈ (P.prod (cube j)).toVec '' W.space | E x ≤ c}) ∧
      ∀ w ∈ W.space, w.2 ∈ overStratum P j →
        1 ≤ (∏ k, w.2.2 k) * (1 + E ((P.prod (cube j)).toVec w)) →
          ∃ L : (Fin W.dim → ℝ) × P.Vec × (Fin j → ℝ) →L[ℝ] Fin W.dim → ℝ,
            HasFDerivWithinAt (fun x => τ ((P.prod (cube j)).ofVec x)) L
              ((P.prod (cube j)).toVec '' W.space) ((P.prod (cube j)).toVec w) ∧
                L (X ((P.prod (cube j)).toVec w)) = 0 := by
  obtain ⟨E, hE, hE0, hEc⟩ := exists_contDiffOn_isCompact_sublevel hO
  have hsO : ∀ {w}, w ∈ W.space → (P.prod (cube j)).toVec w ∈ O ∩ Z := fun hw =>
    hs.le (mem_image_of_mem _ hw)
  obtain ⟨X, hX, hXt⟩ := exists_contDiffOn_forall_mem_convex hO
    (t := W.fieldValues τ σ E) (fun x _ => convex_fieldValues x) fun x hx => by
      obtain ⟨g, hg, hgt⟩ : ∃ g, (∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g y) ∧
          ∀ᶠ y in 𝓝 x, g y ∈ W.fieldValues τ σ E y := by
        by_cases hxZ : x ∈ Z
        · obtain ⟨w, hw, rfl⟩ := hs.ge ⟨hx, hxZ⟩
          exact exists_local_field hW h hw (hE.continuousOn.continuousAt (hO.mem_nhds hx))
        · refine ⟨liftDir (fun _ => (0 : ℝ)) 0, eventually_contDiffAt_liftDir
            (.of_forall fun _ => contDiffAt_const) (.of_forall fun _ => contDiffAt_const), ?_⟩
          filter_upwards [hZ.isOpen_compl.mem_nhds hxZ] with y hy
          refine ⟨rfl, ?_⟩
          rintro w hw rfl
          exact (hy (hsO hw).2).elim
      exact ⟨{y | ContDiffAt ℝ ∞ g y ∧ g y ∈ W.fieldValues τ σ E y}, hg.and hgt, g,
        fun y hy => hy.1.contDiffWithinAt, fun y hy => hy.2⟩
  have hXw : ∀ {w} (hw : w ∈ W.space), _ := fun {w} hw => (hXt _ (hsO hw).1).2 w hw rfl
  refine ⟨X, E, hX, fun x hx => (hXt x hx).1, ?_, ?_, hE.continuousOn, hE0, fun c => ?_,
    fun w hw hw' h1 => ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact (hXw hw).1
  · rintro _ ⟨w, hwall, rfl⟩
    exact (hXw (hsub hwall)).2.1 hwall
  · rw [hs]
    refine (congrArg IsCompact (Set.ext fun x => ?_)).mp ((hEc c).inter_right hZ)
    exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
  · have h2 := (hXw hw).2.2 hw' h1
    obtain ⟨a, ha, haτ⟩ := h.smooth_fst w ⟨hw, hw'⟩
    have ha := (ha.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    have haw := haτ.self_of_nhdsWithin ⟨hw, hw'⟩
    have h3 : ∀ᶠ z in 𝓝 w, z ∈ W.space → τ z = a ((P.prod (cube j)).toVec z) := by
      filter_upwards [eventually_nhdsWithin_iff.1 haτ, eventually_mem_overStratum hW hw hw']
        with z h3 h4 hz using h3 ⟨hz, h4 hz⟩
    refine ⟨fderiv ℝ a ((P.prod (cube j)).toVec w), ?_, ?_⟩
    · refine ha.hasFDerivWithinAt.congr_of_eventuallyEq (eventually_nhdsWithin_iff.2 ?_) ?_
      · filter_upwards [eventually_nhds_toVec h3]
        rintro _ h4 ⟨z, hz, rfl⟩
        rw [ofVec_toVec] at h4 ⊢
        exact h4 hz
      · rw [ofVec_toVec]
        exact haw
    · have h4 : HasDerivAt (fun s => a ((P.prod (cube j)).toVec (rayLift τ σ w s))) 0 0 := by
        refine (hasDerivAt_const 0 (τ w)).congr_of_eventuallyEq ?_
        have h5 := h2.continuousAt.tendsto
        rw [h.rayLift_zero hw hw'] at h5
        filter_upwards [h.eventually_rayLift_mem hw hw', h5.eventually (eventually_nhds_toVec h3)]
          with s h6 h7
        rw [ofVec_toVec] at h7
        rw [← h7 h6.1, h6.2.2]
      rw [← h.rayLift_zero hw hw'] at ha
      have h5 := (ha.comp_hasDerivAt 0 h2).unique h4
      rwa [h.rayLift_zero hw hw'] at h5

end FramedFamily

end HigherFusion

end
