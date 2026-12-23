import Canon.Lemmas.HigherFusion.Ribbon.Bundles.StratumTangents
import Canon.Lemmas.HigherFusion.Ribbon.Framings.Basic
import Mathlib.LinearAlgebra.CrossProduct

/-!
# The rank of a solid framing

A solid framing of a constructible bundle is injective on the tangent spaces of the strata of the
fibres.  On the unzips of the closures of the strata of the base its rank is at least two.

## Main results

* `HigherFusion.WalledBundle.SolidFraming.exists_cross_ne_zero`: the rank is at least two.
* `HigherFusion.WalledBundle.SolidFraming.space_subset_closure`: the points where it is injective
  on the tangent space of the manifold are dense.
-/

open Set Filter Topology
open scoped ContDiff Matrix

noncomputable section

namespace HigherFusion

open ParameterSpace (cube)
open Region (face lower)

variable {P Q : ParameterSpace} {n : ℕ}

namespace WalledFamily

variable {W : WalledFamily Q} {B : Set Q.Point} {w : Q.Points W.dim}

/-- The tangent spaces of the strata contain planes. -/
theorem IsManifold.exists_plane_subset (hW : W.IsManifold B) (hw : w ∈ W.space) :
    ∃ K : (Fin 3 → ℝ) →ₗ[ℝ] (Fin W.dim → ℝ), Function.Injective K ∧
      ∀ v, v 2 = 0 → K v ∈ W.tangent w := by
  obtain ⟨m, φ, κ, h⟩ := hW.exists_isChartAt w hw
  refine ⟨((fderiv ℝ κ (φ (Q.toVec w), Q.vec w.2)).comp (.inl ℝ _ _)).toLinearMap, ?_⟩
  by_cases hw' : w ∈ W.wall
  · obtain ⟨hi, ht⟩ := (h.walls hw').tangent_eq.self_of_nhdsWithin hw'
    have hs : W.stratum w = {y | (y, w.2) ∈ W.wall} := Set.ext fun _ =>
      ⟨fun h => h.2.2 hw', fun h => ⟨hW.subset h, iff_of_true h hw'⟩⟩
    refine ⟨hi, fun v hv => ?_⟩
    rw [tangent, hs]
    exact ht.ge ⟨v, fun _ => hv, rfl⟩
  · obtain ⟨hi, ht⟩ := h.tangent_eq.self_of_nhdsWithin hw
    exact ⟨hi, fun v hv => (h.tangent_shape hw hw').ge (ht.ge ⟨v, fun _ => hv, rfl⟩)⟩

/-- The tangent space of a stratum lies in that of the manifold. -/
theorem tangent_subset (w : Q.Points W.dim) :
    W.tangent w ⊆ tangentConeAt ℝ {y | (y, w.2) ∈ W.space} w.1 :=
  tangentConeAt_mono fun _ hy => hy.1

/-- In the standard manifolds with a wall a direction leads off the wall, unless all is wall. -/
theorem exists_direction {m : Set ℝ × Set ℝ} (hm : m ∈ wallModels) {q : ℝ} (hq : q ∈ m.1) :
    ∃ s : ℝ, ∀ t > 0, q + s * t ∈ m.1 ∧ (m.1 = {0} ∨ q + s * t ∉ m.2) := by
  have hp (h : 0 ≤ q) (t : ℝ) (ht : 0 < t) : 0 < q + 1 * t := by linarith
  have hn (h : q ≤ 0) (t : ℝ) (ht : 0 < t) : q + -1 * t < 0 := by linarith
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, fun _ _ => ⟨mem_univ _, .inr id⟩⟩
  · exact (le_total 0 q).elim (fun h => ⟨1, fun t ht => ⟨mem_univ _, .inr (hp h t ht).ne'⟩⟩)
      fun h => ⟨-1, fun t ht => ⟨mem_univ _, .inr (hn h t ht).ne⟩⟩
  · exact ⟨1, fun t ht => ⟨(hp hq t ht).le, .inr (hp hq t ht).ne'⟩⟩
  · exact ⟨-1, fun t ht => ⟨(hn hq t ht).le, .inr (hn hq t ht).ne⟩⟩
  · exact ⟨0, fun t _ => ⟨by simpa using hq, .inl rfl⟩⟩

/-- **The interior points of the strata are dense** in a family over a cube, already for fixed
parameters: over the open stratum of the cube there are points whose stratum is open in the
manifold. -/
theorem IsManifold.mem_closure {j : ℕ} {W : WalledFamily (P.prod (cube j))}
    (hW : W.IsManifold (overCube P j)) {w : (P.prod (cube j)).Points W.dim} (hw : w ∈ W.space) :
    w ∈ closure {z ∈ W.space | z.2.1 = w.2.1 ∧ z.2 ∈ overStratum P j ∧
      W.tangent z = tangentConeAt ℝ {y | (y, z.2) ∈ W.space} z.1} := by
  obtain ⟨m, φ, κ, h⟩ := hW.exists_isChartAt w hw
  obtain ⟨hwB, hwm, hwκ⟩ := h.mem_space.self_of_nhds.1 hw
  obtain ⟨s, hs⟩ := exists_direction h.mem_wallModels hwm
  let b : ℝ → (P.prod (cube j)).Point := fun t => (w.2.1, fun k => max (w.2.2 k) t)
  let q : ℝ → Fin 3 → ℝ := fun t => φ ((P.prod (cube j)).toVec w) + (s * t) • Pi.single 2 1
  let z : ℝ → (P.prod (cube j)).Points W.dim := fun t => (κ (q t, (P.prod (cube j)).vec (b t)), b t)
  have hb : Continuous b := by fun_prop
  have hq : Continuous q := by fun_prop
  have hb0 : b 0 = w.2 := Prod.ext rfl (funext fun k => max_eq_left (hwB k).1)
  have hq0 : q 0 = φ ((P.prod (cube j)).toVec w) := by simp [q]
  have hqb : Tendsto (fun t => (q t, (P.prod (cube j)).vec (b t))) (𝓝[>] 0)
      (𝓝 (φ ((P.prod (cube j)).toVec w), (P.prod (cube j)).vec w.2)) := by
    have h1 := (hq.prodMk ((P.prod (cube j)).continuous_vec.comp hb)).tendsto 0
    simp only [Function.comp_apply, hb0, hq0] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have hz : Tendsto z (𝓝[>] 0) (𝓝 w) := by
    have h1 := h.contDiffAt_symm.self_of_nhds.continuousAt.tendsto.comp hqb
    have h2 := hb.tendsto 0
    rw [hb0] at h2
    have h3 := h1.prodMk_nhds (h2.mono_left nhdsWithin_le_nhds)
    rwa [hwκ] at h3
  refine mem_closure_of_tendsto hz ?_
  filter_upwards [eventually_mem_nhdsWithin, Ioo_mem_nhdsGT zero_lt_one,
    hqb.eventually h.left_inv, hz.eventually (eventually_eventually_nhds.2 h.mem_space),
    hz.eventually (eventually_eventually_nhds.2 h.mem_wall)] with t ht ht1 h1 h2 h3
  have hq2 : q t 2 = φ ((P.prod (cube j)).toVec w) 2 + s * t := by simp [q]
  have hφ : φ ((P.prod (cube j)).toVec (z t)) = q t := h1
  have hbt : b t ∈ overStratum P j := fun k =>
    ⟨lt_max_of_lt_right ht, max_le (hwB k).2 ht1.2.le⟩
  have hzt : z t ∈ W.space := h2.self_of_nhds.2
    ⟨fun k => Ioc_subset_Icc_self (hbt k), by rw [hφ, hq2]; exact (hs t ht).1, by rw [hφ]⟩
  refine ⟨hzt, rfl, hbt, ?_⟩
  rcases (hs t ht).2 with hm | hm
  · have hm2 : m.1 ⊆ m.2 := by
      rcases h.mem_wallModels with rfl | rfl | rfl | rfl | rfl
      · exact absurd (hm.le (mem_univ 1)) one_ne_zero
      · exact hm.le
      · exact hm.le
      · exact hm.le
      · exact subset_rfl
    have hw : ∀ᶠ x in 𝓝 (z t), x ∈ W.space → x ∈ W.wall := by
      filter_upwards [h2, h3] with x hx hx' hxs
      exact hx'.2 ⟨hxs, hm2 (hx.1 hxs).2.1⟩
    refine tangentConeAt_congr (nhdsWithin_eq_iff_eventuallyEq.2 (eventuallyEq_set.2 ?_))
    filter_upwards [(Continuous.prodMk_left (z t).2).continuousAt.eventually hw] with y hy
    exact ⟨fun h => h.1, fun h => ⟨h, iff_of_true (hy h) (hw.self_of_nhds hzt)⟩⟩
  · obtain ⟨m', φ', κ', h'⟩ := hW.exists_isChartAt (z t) hzt
    refine h'.tangent_shape hzt fun hzw => hm ?_
    have := (h3.self_of_nhds.1 hzw).2
    rwa [hφ, hq2] at this

end WalledFamily

/-- Every point of a cube lies in the interior of one of its faces towards the lower strata. -/
theorem Region.exists_mem_face {j : ℕ} {u : Fin j → ℝ} (hu : ∀ k, u k ∈ Icc 0 1) :
    ∃ (i : ℕ) (h : i ≤ j), u ∈ face i j ∧ ∀ k, lower h u k ∈ Ioc 0 1 := by
  classical
  have hex : ∃ i : ℕ, ∀ h : i < j, u ⟨i, h⟩ = 0 := ⟨j, fun h => absurd h (lt_irrefl j)⟩
  have hj : Nat.find hex ≤ j := Nat.find_min' hex fun h => absurd h (lt_irrefl j)
  refine ⟨Nat.find hex, hj, ⟨hu, Nat.find_spec hex⟩, fun k => ?_⟩
  have hk := Nat.find_min hex k.2
  push Not at hk
  obtain ⟨h, h0⟩ := hk
  exact ⟨(hu _).1.lt_of_ne' h0, (hu _).2⟩

namespace WalledBundle.SolidFraming

variable {B : WalledBundle P n} (F : B.SolidFraming)

/-- **The rank of a solid framing is at least two** on every tangent space. -/
theorem exists_cross_ne_zero (j : Fin (n + 1))
    {w : (P.prod (cube j)).Points (B.unzip j).dim} (hw : w ∈ (B.unzip j).space) :
    ∃ v ∈ tangentConeAt ℝ {y | (y, w.2) ∈ (B.unzip j).space} w.1,
      ∃ v' ∈ tangentConeAt ℝ {y | (y, w.2) ∈ (B.unzip j).space} w.1,
        F.map j (w, v) ⨯₃ F.map j (w, v') ≠ 0 := by
  obtain ⟨i, h, hface, hlow⟩ := Region.exists_mem_face (mem_overCube hw)
  let i' : Fin (n + 1) := ⟨i, h.trans_lt j.2⟩
  have hij : i' ≤ j := h
  let z : (P.prod (cube i')).Points (B.unzip i').dim := (B.link i' j hij w, w.2.1, lower h w.2.2)
  have hL := B.isLinkMap i' j hij
  have hz : z ∈ (B.unzip i').space := hL.mapsTo w hw hface
  obtain ⟨L, hLd, hLt⟩ := hL.submersion w hw hface
  obtain ⟨K, hK, hKt⟩ := (B.isManifold i').exists_plane_subset hz
  obtain ⟨A, hA⟩ := (F.isTangentMap i').exists_matrix z
  have hinj := F.injOn i' z hz hlow
  have key (v : Fin 3 → ℝ) (hv : v 2 = 0) : ∃ u ∈ (B.unzip j).tangent w,
      F.map j (w, u) = A *ᵥ K v ∧ F.map i' (z, K v) = A *ᵥ K v := by
    obtain ⟨u, hu, hu'⟩ := hLt (hKt v hv)
    have h1 := F.link i' j hij (w, u) ⟨hw, WalledFamily.tangent_subset w hu⟩ hface L hLd
    have h2 := hA (K v) ⟨hz, WalledFamily.tangent_subset z (hKt v hv)⟩
    exact ⟨u, hu, h1.trans ((congrArg (fun y => F.map i' (z, y)) hu').trans h2), h2⟩
  obtain ⟨u₀, hu₀, h₀, -⟩ := key (Pi.single 0 1) rfl
  obtain ⟨u₁, hu₁, h₁, -⟩ := key (Pi.single 1 1) rfl
  refine ⟨u₀, WalledFamily.tangent_subset w hu₀, u₁, WalledFamily.tangent_subset w hu₁, ?_⟩
  rw [h₀, h₁, crossProduct_ne_zero_iff_linearIndependent, LinearIndependent.pair_iff]
  intro s t hst
  have hv : (s • Pi.single 0 1 + t • Pi.single 1 1 : Fin 3 → ℝ) 2 = 0 := by simp
  obtain ⟨-, -, -, h2⟩ := key _ hv
  obtain ⟨-, -, -, h3⟩ := key 0 rfl
  have h4 := hK (hinj (hKt _ hv) (hKt 0 rfl) (h2.trans (Eq.trans ?_ h3.symm)))
  · exact ⟨by simpa using congrFun h4 0, by simpa using congrFun h4 1⟩
  · rw [map_zero, Matrix.mulVec_zero, ← hst]
    simp [Matrix.mulVec_add, Matrix.mulVec_smul]

/-- **The points where a solid framing is injective on the tangent space are dense.** -/
theorem space_subset_closure (j : Fin (n + 1)) : (B.unzip j).space ⊆
    closure {w ∈ (B.unzip j).space | InjOn (fun v => F.map j (w, v))
      (tangentConeAt ℝ {y | (y, w.2) ∈ (B.unzip j).space} w.1)} := fun w hw => by
  refine closure_mono ?_ ((B.isManifold j).mem_closure hw)
  exact fun z hz => ⟨hz.1, hz.2.2.2 ▸ F.injOn j z hz.1 hz.2.2.1⟩

end WalledBundle.SolidFraming

end HigherFusion

end
