/-
The branch points of a holomorphic family of maps.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.GluedBranch
import Canon.Lemmas.GromovWitten.VirtualClass.SimpleBranchPoints
import Canon.Lemmas.GromovWitten.VirtualClass.Unramified
import Canon.Lemmas.GromovWitten.VirtualClass.VertexBranch
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Branch points of holomorphic families

If maps from the sphere to the sphere depend holomorphically on a parameter, so do their branch
points, near a map whose branch points are different.

## Main definition

* `GromovWitten.FixedMaps.StableMap.IsHolomorphicFamily`: a family of maps of the sphere.

## Main results

* `GromovWitten.FixedMaps.exists_analyticAt_critical`: the critical points of a family of functions.
* `GromovWitten.FixedMaps.StableMap.IsHolomorphicFamily.exists_branchPoints_eq`: the branch points.
-/

open Function Set Filter Topology Metric StableMappingClass.Moduli OnePoint
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps

section Critical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {H : E × ℂ → ℂ} {p : E × ℂ}

/-- The derivative in the last variable. -/
private theorem hasDerivAt_right (hH : AnalyticAt ℂ H p) :
    HasDerivAt (fun z => H (p.1, z)) (fderiv ℂ H p (0, 1)) p.2 :=
  hH.differentiableAt.hasFDerivAt.comp_hasDerivAt p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))

private theorem analyticAt_right (hH : AnalyticAt ℂ H p) :
    AnalyticAt ℂ (fun z => H (p.1, z)) p.2 :=
  AnalyticAt.comp (f := fun z => (p.1, z)) hH (analyticAt_const.prod analyticAt_id)

private theorem analyticAt_fderiv_right (hH : AnalyticAt ℂ H p) :
    AnalyticAt ℂ (fun p => fderiv ℂ H p (0, 1)) p :=
  ((ContinuousLinearMap.apply ℂ ℂ ((0, 1) : E × ℂ)).analyticAt _).comp hH.fderiv

open scoped ContDiff in
/-- **Simple critical points** of a function that depends holomorphically on a parameter are
holomorphic functions of the parameter. -/
theorem exists_analyticAt_critical [CompleteSpace E] {v₀ : E} {w : ℂ}
    (hH : AnalyticAt ℂ H (v₀, w)) (h : analyticOrderAt (deriv fun z => H (v₀, z)) w = 1) :
    ∃ z : E → ℂ, AnalyticAt ℂ z v₀ ∧ z v₀ = w ∧
      ∀ᶠ v in 𝓝 v₀, analyticOrderAt (deriv fun y => H (v, y)) (z v) = 1 := by
  set f : E × ℂ → ℂ := fun p => fderiv ℂ H p (0, 1)
  have hfa : AnalyticAt ℂ f (v₀, w) := analyticAt_fderiv_right hH
  have horder : ∀ᶠ p in 𝓝 (v₀, w), analyticOrderAt (deriv fun y => H (p.1, y)) p.2 =
      analyticOrderAt (fun y => f (p.1, y)) p.2 := by
    filter_upwards [hH.eventually_analyticAt.eventually_nhds] with p hp
    have h1 : Tendsto (fun y => (p.1, y)) (𝓝 p.2) (𝓝 p) := by
      simpa using (continuous_const.prodMk continuous_id).tendsto (X := ℂ) (Y := E × ℂ) p.2
    exact analyticOrderAt_congr ((h1.eventually hp).mono fun y hy => (hasDerivAt_right hy).deriv)
  have h0 := horder.self_of_nhds
  rw [h] at h0
  have hf0 : f (v₀, w) = 0 := apply_eq_zero_of_analyticOrderAt_ne_zero
    (f := fun y => f (v₀, y)) (h0.symm.trans_ne one_ne_zero)
  have hf1 : fderiv ℂ f (v₀, w) (0, 1) ≠ 0 := by
    rw [← (hasDerivAt_right hfa).deriv]
    have h1 := analyticOrderAt_deriv_of_pos (n := 0) (analyticAt_right hfa) (by simpa using h0.symm)
    exact ((analyticAt_right hfa).deriv.analyticOrderAt_eq_zero).1 (by simpa using h1)
  have hinv : (fderiv ℂ f (v₀, w) ∘L .inr ℂ E ℂ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hf1),
      ContinuousLinearMap.ext_ring ?_⟩
    simp
  have hω : (ω : WithTop ℕ∞) ≠ 0 := by simp
  set z := hfa.contDiffAt.implicitFunction hω hinv
  have hz : AnalyticAt ℂ z v₀ := (hfa.contDiffAt.contDiffAt_implicitFunction hω hinv).analyticAt
  have hz0 : z v₀ = w := hfa.contDiffAt.implicitFunction_apply_self hω hinv
  have hlim : Tendsto (fun v => (v, z v)) (𝓝 v₀) (𝓝 (v₀, w)) := by
    have := continuousAt_id.prodMk hz.continuousAt
    rwa [ContinuousAt, hz0] at this
  refine ⟨z, hz, hz0, ?_⟩
  have hf1' := (analyticAt_fderiv_right hfa).continuousAt.eventually_ne hf1
  filter_upwards [hfa.contDiffAt.eventually_apply_implicitFunction hω hinv, hlim.eventually horder,
    hlim.eventually hfa.eventually_analyticAt, hlim.eventually hf1'] with v h1 h2 h3 h4
  rw [h2]
  exact (analyticAt_right h3).analyticOrderAt_eq_one_of_zero_deriv_ne_zero (h1.trans hf0)
    ((hasDerivAt_right h3).deriv.trans_ne h4)

end Critical

/-- A holomorphic map between spaces of the same dimension is injective near a point at which its
derivative is injective. -/
theorem exists_injOn_of_fderiv {r : ℕ} {y : (Fin r → ℂ) → Fin r → ℂ} {v : Fin r → ℂ}
    (hy : AnalyticAt ℂ y v) (h : ∀ u, fderiv ℂ y v u = 0 → u = 0) : ∃ S ∈ 𝓝 v, InjOn y S := by
  let L : (Fin r → ℂ) ≃L[ℂ] (Fin r → ℂ) := (LinearEquiv.ofInjectiveEndo (fderiv ℂ y v).toLinearMap
    ((injective_iff_map_eq_zero _).2 h)).toContinuousLinearEquiv
  have h1 : HasStrictFDerivAt y (L : (Fin r → ℂ) →L[ℂ] (Fin r → ℂ)) v := hy.hasStrictFDerivAt
  exact ⟨_, (h1.toOpenPartialHomeomorph y).open_source.mem_nhds
    h1.mem_toOpenPartialHomeomorph_source, (h1.toOpenPartialHomeomorph y).injOn⟩

/-- The critical points of a map of the sphere in the coordinate of the plane. -/
theorem mapRamification_coe {F : OnePoint ℂ → OnePoint ℂ} {h : ℂ → ℂ} {w : ℂ}
    (hh : AnalyticAt ℂ h w) (hF : ∀ᶠ z : ℂ in 𝓝 w, F z = h z) :
    mapRamification F w = (analyticOrderAt (deriv h) w).toNat := by
  have h1 : (fun z : ℂ => coordinate (F z)) =ᶠ[𝓝 w] h :=
    hF.mono fun z hz => (congrArg coordinate hz).trans (coordinate_coe _)
  rw [mapRamification_eq_of_eventuallyEq (f := fun z : ℂ => F z) (isLocalDiffeomorphAt_coe w)
      (.refl _ _), mapRamification_eq (f := fun z : ℂ => F z) ?_
      (hF.self_of_nhds.trans_ne (coe_ne_infty _)),
    ramification_eq_analyticOrderAt (φ := fun z : ℂ => coordinate (F z)) (hh.congr h1.symm),
    analyticOrderAt_congr h1.deriv]
  exact (continuous_coe.continuousAt.comp hh.continuousAt).congr (hF.mono fun z hz => hz.symm)

namespace StableMap

variable {d r : ℕ}

/-- The maps `g b`, read on the sphere by the biholomorphisms `e b`, depend holomorphically on `b`
near `b = 0` and near every point of the plane that is no pole. The point `∞` of the sphere is no
critical point of `g 0`. When the map moves in some direction, then one of its critical values in
the plane does so too, if there are enough of them. -/
structure IsHolomorphicFamily (g : ball (0 : Fin r → ℂ) 1 → StableMap 0 0 d)
    (e : ∀ b, RiemannSurface.Biholomorph (OnePoint ℂ) (g b).curve.carrier) : Prop where
  mapRamification_infty : mapRamification (g ⟨0, mem_ball_self one_pos⟩).toFun
    ((e ⟨0, mem_ball_self one_pos⟩).toEquiv ∞) = 0
  exists_analyticAt : ∀ w₀ : ℂ, (g ⟨0, mem_ball_self one_pos⟩).toFun
      ((e ⟨0, mem_ball_self one_pos⟩).toEquiv w₀) ≠ ∞ →
    ∃ H : (Fin r → ℂ) × ℂ → ℂ, AnalyticAt ℂ H (0, w₀) ∧
      ∀ᶠ p in 𝓝 ((0 : Fin r → ℂ), w₀), ∀ b : ball (0 : Fin r → ℂ) 1, b.1 = p.1 →
        (g b).toFun ((e b).toEquiv ((p.2 : ℂ) : OnePoint ℂ)) = ((H p : ℂ) : OnePoint ℂ)
  eq_zero_of_fderiv : ∀ w : Fin r → ℂ, Injective w → ∀ u : Fin r → ℂ, (∀ j,
    ∃ H : (Fin r → ℂ) × ℂ → ℂ, DifferentiableAt ℂ H (0, w j) ∧
      (∀ᶠ p in 𝓝 ((0 : Fin r → ℂ), w j), ∀ b : ball (0 : Fin r → ℂ) 1, b.1 = p.1 →
        (g b).toFun ((e b).toEquiv ((p.2 : ℂ) : OnePoint ℂ)) = ((H p : ℂ) : OnePoint ℂ)) ∧
      fderiv ℂ H (0, w j) (u, 0) = 0 ∧ fderiv ℂ H (0, w j) (0, 1) = 0) → u = 0

/-- **The branch points** of a holomorphic family of maps are holomorphic coordinates, near a map
with different branch points in the plane. -/
theorem IsHolomorphicFamily.exists_branchPoints_eq (hd : 0 < d) (hr : r + 2 = 2 * d)
    {g : ball (0 : Fin r → ℂ) 1 → StableMap 0 0 d}
    {e : ∀ b, RiemannSurface.Biholomorph (OnePoint ℂ) (g b).curve.carrier}
    (h : IsHolomorphicFamily g e) {b : Fin r → ℂ} (hb : Injective b)
    (hgb : (g ⟨0, mem_ball_self one_pos⟩).toModuli.branchPoints =
      Finset.univ.val.map fun j => (b j : OnePoint ℂ)) :
    ∃ N ∈ 𝓝 (0 : Fin r → ℂ), ∃ y : (Fin r → ℂ) → Fin r → ℂ, DifferentiableOn ℂ y N ∧ InjOn y N ∧
      y 0 = b ∧ ∀ v ∈ N, ∀ hv : v ∈ ball (0 : Fin r → ℂ) 1, (g ⟨v, hv⟩).toModuli.branchPoints =
        Finset.univ.val.map fun j => (y v j : OnePoint ℂ) := by
  set o : ball (0 : Fin r → ℂ) 1 := ⟨0, mem_ball_self one_pos⟩
  obtain ⟨-, c, hc, hc1, -⟩ := (branchPoints_eq_iff hd (coe_injective.comp hb)).1 hgb
  have hw : ∀ j, ∃ w : ℂ, (e o).toEquiv w = c j := fun j => by
    obtain ⟨x, hx⟩ := (e o).toEquiv.surjective (c j)
    induction x using OnePoint.rec with
    | infty =>
      have h1 := h.mapRamification_infty
      rw [hx, hc1] at h1
      exact absurd h1 one_ne_zero
    | coe w => exact ⟨w, hx⟩
  choose w hw using hw
  choose H hHa hH using fun j => h.exists_analyticAt (w j) (by
    rw [hw, hc]
    exact coe_ne_infty _)
  -- the critical points of one of the maps in the plane
  have hram : ∀ j (v : ball (0 : Fin r → ℂ) 1) (z : ℂ), AnalyticAt ℂ (H j) (v.1, z) →
      (∀ᶠ p in 𝓝 (v.1, z), ∀ b : ball (0 : Fin r → ℂ) 1, b.1 = p.1 →
        (g b).toFun ((e b).toEquiv ((p.2 : ℂ) : OnePoint ℂ)) = ((H j p : ℂ) : OnePoint ℂ)) →
      mapRamification (g v).toFun ((e v).toEquiv z) =
        (analyticOrderAt (deriv fun y => H j (v.1, y)) z).toNat := fun j v z ha hv => by
    have h1 : Tendsto (fun y => (v.1, y)) (𝓝 z) (𝓝 (v.1, z)) :=
      (continuous_const.prodMk continuous_id).tendsto z
    rw [← mapRamification_comp_right]
    exact mapRamification_coe (analyticAt_right ha) ((h1.eventually hv).mono fun y hy => hy v rfl)
  have hord : ∀ j, analyticOrderAt (deriv fun z => H j (0, z)) (w j) = 1 := fun j => by
    have h1 := hram j o (w j) (hHa j) (hH j)
    rw [hw, hc1] at h1
    exact (ENat.toNat_eq_iff one_ne_zero).1 h1.symm
  choose z hz hz0 hz1 using fun j => exists_analyticAt_critical (hHa j) (hord j)
  have hlim : ∀ j, Tendsto (fun v => (v, z j v)) (𝓝 0) (𝓝 (0, w j)) := fun j => by
    have := continuousAt_id.prodMk (hz j).continuousAt
    rwa [ContinuousAt, hz0] at this
  have hy : ∀ j, AnalyticAt ℂ (fun v => H j (v, z j v)) 0 := fun j => by
    refine AnalyticAt.comp (f := fun v => (v, z j v)) ?_ (analyticAt_id.prod (hz j))
    rw [hz0]
    exact hHa j
  have hy0 : ∀ j, H j (0, w j) = b j := fun j => coe_injective (by
    rw [← (hH j).self_of_nhds o rfl, hw, hc]
    rfl)
  have hinj : ∀ᶠ v in 𝓝 (0 : Fin r → ℂ), Injective fun j => H j (v, z j v) := by
    have h1 : ∀ i j, i ≠ j → ∀ᶠ v in 𝓝 (0 : Fin r → ℂ), H i (v, z i v) ≠ H j (v, z j v) :=
      fun i j hij => (((hy i).sub (hy j)).continuousAt.eventually_ne (y := 0) (by
        simpa only [Pi.sub_apply, hz0, hy0, sub_ne_zero] using hb.ne hij)).mono
          fun v hv => sub_ne_zero.1 hv
    filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 (h1 i j)]
      with v hv i j hij
    exact by_contra fun hne => hv i j hne hij
  -- the branch points are coordinates
  have hyi : ∃ S ∈ 𝓝 (0 : Fin r → ℂ), InjOn (fun v j => H j (v, z j v)) S := by
    refine exists_injOn_of_fderiv (AnalyticAt.pi hy) fun u hu => h.eq_zero_of_fderiv w
      (fun i j hij => hb (coe_injective ((hc i).symm.trans
        (.trans (by rw [← hw, ← hw, hij]) (hc j))))) u fun j => ?_
    have h1 : fderiv ℂ (H j) (0, w j) (0, 1) = 0 := (hasDerivAt_right (hHa j)).deriv.symm.trans
      (apply_eq_zero_of_analyticOrderAt_ne_zero ((hord j).trans_ne one_ne_zero))
    refine ⟨H j, (hHa j).differentiableAt, hH j, ?_, h1⟩
    have h2 := (hasFDerivAt_pi'.1 (AnalyticAt.pi hy).differentiableAt.hasFDerivAt j).unique
      (HasFDerivAt.comp (f := fun v => (v, z j v)) (0 : Fin r → ℂ)
        (hz0 j ▸ (hHa j).differentiableAt.hasFDerivAt)
          ((hasFDerivAt_id 0).prodMk (hz j).differentiableAt.hasFDerivAt))
    have h3 := DFunLike.congr_fun h2 u
    have h4 : ((u, fderiv ℂ (z j) 0 u) : (Fin r → ℂ) × ℂ) =
        (u, 0) + fderiv ℂ (z j) 0 u • (0, 1) := by simp
    rw [ContinuousLinearMap.comp_apply, hu, map_zero, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, h4, hz0, map_add,
      ContinuousLinearMap.map_smul, h1, smul_zero, add_zero] at h3
    exact h3.symm
  obtain ⟨S, hS, hSi⟩ := hyi
  have hN := (((eventually_all.2 fun j => (hy j).eventually_analyticAt).and
    (eventually_all.2 hz1)).and (eventually_all.2 fun j =>
      ((hlim j).eventually (hHa j).eventually_analyticAt).and
        ((hlim j).eventually (hH j).eventually_nhds))).and hinj
  refine ⟨_, inter_mem hN hS, fun v j => H j (v, z j v), ?_, hSi.mono inter_subset_right,
    funext fun j => by simp only [hz0, hy0], ?_⟩
  · exact fun v hv => differentiableWithinAt_pi.2 fun j =>
      (hv.1.1.1.1 j).differentiableAt.differentiableWithinAt
  · rintro v ⟨hv, -⟩ hvb
    refine (Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset (Finset.univ.nodup.map
      (coe_injective.comp hv.2))).2 fun q hq => ?_) ?_).symm
    · obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hq
      have h1 := hram j ⟨v, hvb⟩ (z j v) (hv.1.2 j).1 (hv.1.2 j).2
      rw [hv.1.1.2 j] at h1
      have h2 := (hv.1.2 j).2.self_of_nhds ⟨v, hvb⟩ rfl
      by_contra h3
      obtain ⟨-, h4⟩ := (g ⟨v, hvb⟩).exists_injOn_of_notMem_branchPoints
        (x := (e ⟨v, hvb⟩).toEquiv (z j v)) (by rw [h2]; exact h3)
      rw [mapRamification_eq_zero_of_injOn (g ⟨v, hvb⟩).mdifferentiable h4] at h1
      exact absurd h1 (by simp)
    · have h1 := (g ⟨v, hvb⟩).card_branchPoints hd
      have h2 : Multiset.card (g ⟨v, hvb⟩).toModuli.branchPoints + 2 = 2 * 0 + 2 * d := h1
      simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]
      omega

end StableMap

end GromovWitten.FixedMaps
