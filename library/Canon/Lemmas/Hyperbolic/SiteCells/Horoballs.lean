/-
The horoballs at the null sites of a symmetric system of sites, and the completed space.
-/
import Canon.Lemmas.Hyperbolic.SiteCells.Equivariant
import Canon.Lemmas.ExtendedBloch.CuspChains
import Mathlib.GroupTheory.GroupAction.SubMulAction
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Horoballs at the null sites

The sites on the light cone are the ideal points of a symmetric system of sites. Some horoball
about each of them, of one height for all, meets no cell of several sites: the site alone
minimises on it. These horoballs form a ball system on the hyperboloid, and the deep
neighbourhoods of an ideal point are its smaller horoballs.

## Main results

* `Hyperbolic.SiteCells.Sites.Action.exists_horoball_height`
* `Hyperbolic.SiteCells.Sites.Action.ballSystem`: the hyperboloid with the ideal points.
-/

noncomputable section

open Filter Set
open scoped Topology Pointwise

namespace Hyperbolic.SiteCells.Sites.Action

variable {ι G : Type*} [Group G] [MulAction G ι] {S : Sites ι} (ρ : S.Action G)

/-- The hyperboloid: the points of the open cone of determinant one, acted on through `ρ`. -/
def Point (_ρ : S.Action G) : Type := {x : Space // x ∈ future ∧ quad x = 1}

namespace Point

variable {ρ}

/-- The vector of a point. -/
def vec (x : ρ.Point) : Space := x.1

/-- The vector lies in the open cone. -/
theorem vec_mem_future (x : ρ.Point) : x.vec ∈ future := x.2.1

/-- The vector has determinant one. -/
theorem quad_vec (x : ρ.Point) : quad x.vec = 1 := x.2.2

/-- A point is determined by its vector. -/
theorem vec_injective : Function.Injective (vec : ρ.Point → Space) := Subtype.val_injective

/-- The topology of the hyperboloid. -/
instance : TopologicalSpace ρ.Point := TopologicalSpace.induced vec inferInstance

/-- The vector depends continuously on the point. -/
theorem continuous_vec : Continuous (vec : ρ.Point → Space) := continuous_induced_dom

/-- The action on the hyperboloid. -/
instance : MulAction G ρ.Point where
  smul g x := ⟨ρ.rep g x.vec, ρ.rep_mem_future g _ x.vec_mem_future, by
    rw [ρ.quad_rep, x.quad_vec]⟩
  one_smul x := vec_injective (show ρ.rep 1 x.vec = x.vec by rw [map_one, Module.End.one_apply])
  mul_smul g g' x := vec_injective (show ρ.rep (g * g') x.vec = ρ.rep g (ρ.rep g' x.vec) by
    rw [map_mul, Module.End.mul_apply])

/-- The vector of a translate. -/
@[simp]
theorem vec_smul (g : G) (x : ρ.Point) : (g • x).vec = ρ.rep g x.vec := rfl

instance : ContinuousConstSMul G ρ.Point :=
  ⟨fun g => continuous_induced_rng.2 <|
    (LinearMap.continuous_of_finiteDimensional (ρ.rep g)).comp continuous_vec⟩

/-- The action on the hyperboloid is free. -/
theorem eq_one_of_smul_eq (g : G) (x : ρ.Point) (h : g • x = x) : g = 1 :=
  ρ.free g _ x.vec_mem_future (congrArg vec h)

end Point

/-- The point of the hyperboloid on the ray of a point of the open cone. -/
def normalise (y : Space) (hy : y ∈ future) : ρ.Point :=
  ⟨(√(quad y))⁻¹ • y, smul_mem_future (inv_pos.2 (Real.sqrt_pos.2 hy.2)) hy, by
    rw [quad_smul, inv_pow, Real.sq_sqrt hy.2.le, inv_mul_cancel₀ hy.2.ne']⟩

/-- The vector of the point on a ray. -/
@[simp]
theorem vec_normalise (y : Space) (hy : y ∈ future) :
    (ρ.normalise y hy).vec = (√(quad y))⁻¹ • y := rfl

include ρ in
/-- **A horoball height**: where the value at a null site is small the site alone minimises. -/
theorem exists_horoball_height : ∃ ε > 0, ∀ a, quad (S.site a) = 0 → ∀ x ∈ future,
    S.value a x < ε * √(quad x) → S.minimisers x = {a} := by
  classical
  obtain ⟨q, hq⟩ := ρ.isCompact_core.exists_bound_of_continuousOn continuous_quad.continuousOn
  have hF := S.finite_le ρ.core ρ.isCompact_core ρ.core_subset (|S.bound| * √(|q|))
  have hlow : ∀ b, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ ρ.core, ε * √(quad x) < S.value b x := fun b => by
    obtain ⟨m, hm, hle⟩ := ρ.isCompact_core.exists_forall_le'
      (f := fun x => S.value b x) (continuous_polar _).continuousOn (a := 0) fun x hx => by
        show 0 < polar (S.site b) x
        rw [polar_comm]
        exact polar_pos (ρ.core_subset hx) (S.site_mem b) (S.site_ne b)
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (div_pos hm (show 0 < √(|q|) + 1 by positivity)))]
      with ε (hε : 0 < ε) hεm x hx
    have h1 : √(quad x) ≤ √(|q|) :=
      Real.sqrt_le_sqrt ((le_abs_self _).trans ((hq x hx).trans (le_abs_self q)))
    rw [mem_Iio, lt_div_iff₀ (by positivity)] at hεm
    nlinarith [mul_le_mul_of_nonneg_left h1 hε.le, hle x hx]
  obtain ⟨ε, hε, hε0⟩ :=
    (((Finset.eventually_all hF.toFinset).2 fun b _ => hlow b).and self_mem_nhdsWithin).exists
  have hε0 : 0 < ε := hε0
  have hcard : ∀ x ∈ future, ∀ b, S.IsMin x b → S.value b x < ε * √(quad x) →
      (S.minimisers x).card ≤ 1 := by
    intro x hx b hb hlt
    by_contra! h1
    obtain ⟨g, c, hc, hmem⟩ := ρ.exists_mem_core x hx h1
    have hgf := ρ.rep_mem_future g x hx
    have hmin : S.IsMin (c • ρ.rep g x) (g • b) := by
      rw [← S.mem_minimisers (ρ.core_subset hmem), S.minimisers_smul hc hgf,
        ρ.minimisers_rep g hx, Finset.smul_mem_smul_finset_iff, S.mem_minimisers hx]
      exact hb
    have hbF : g • b ∈ hF.toFinset := hF.mem_toFinset.2 ⟨_, hmem,
      (hmin.le_bound (ρ.core_subset hmem)).trans (mul_le_mul (le_abs_self _)
        (Real.sqrt_le_sqrt ((le_abs_self _).trans ((hq _ hmem).trans (le_abs_self q))))
        (Real.sqrt_nonneg _) (abs_nonneg _))⟩
    have h := hε _ hbF _ hmem
    rw [quad_smul, ρ.quad_rep, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le, map_smul,
      smul_eq_mul, ρ.value_rep, mul_left_comm] at h
    exact (lt_of_mul_lt_mul_left h hc.le).not_gt hlt
  refine ⟨ε, hε0, fun a ha x hx hlt => ?_⟩
  have hy : ∀ μ : ℝ, 0 ≤ μ → x + μ • S.site a ∈ future := fun μ hμ =>
    add_mem_future hx (smul_mem_causal hμ (S.site_mem a))
  have hylt : ∀ μ : ℝ, 0 ≤ μ →
      S.value a (x + μ • S.site a) < ε * √(quad (x + μ • S.site a)) := fun μ hμ => by
    have e : S.value a (x + μ • S.site a) = S.value a x := by
      simp [map_add, map_smul, polar_self, ha]
    rw [e]
    refine hlt.trans_le (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hε0.le)
    rw [quad_add, map_smul, smul_eq_mul, quad_smul, ha]
    nlinarith [polar_nonneg (future_subset_causal hx) (S.site_mem a)]
  have hone : ∀ μ : ℝ, 0 ≤ μ → (S.minimisers (x + μ • S.site a)).card = 1 := fun μ hμ => by
    obtain ⟨b, hb⟩ := S.exists_isMin (hy μ hμ)
    exact le_antisymm (hcard _ (hy μ hμ) b hb ((hb a).trans_lt (hylt μ hμ)))
      (Finset.card_pos.2 (S.minimisers_nonempty (hy μ hμ)))
  have hconst : IsLocallyConstant fun μ : Ici (0 : ℝ) => S.minimisers (x + (μ : ℝ) • S.site a) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro μ
    have hc : Continuous fun ν : Ici (0 : ℝ) => x + (ν : ℝ) • S.site a := by fun_prop
    filter_upwards [(hc.tendsto μ).eventually (S.eventually_minimisers_subset (hy μ μ.2))]
      with ν hν
    exact Finset.eq_of_subset_of_card_le hν (by rw [hone μ μ.2, hone ν ν.2])
  have : PreconnectedSpace (Ici (0 : ℝ)) := Subtype.preconnectedSpace isPreconnected_Ici
  obtain ⟨μ, hμ, hμ0⟩ :=
    ((S.eventually_minimisers_add_smul_site a hx).and (eventually_ge_atTop 0)).exists
  have h := hconst.apply_eq_of_preconnectedSpace ⟨0, self_mem_Ici⟩ ⟨μ, hμ0⟩
  simpa using h.trans hμ

/-- The horoball height. -/
def height : ℝ := ρ.exists_horoball_height.choose

/-- The horoball height is positive. -/
theorem height_pos : 0 < ρ.height := ρ.exists_horoball_height.choose_spec.1

/-- The site alone minimises on its horoball. -/
theorem minimisers_eq_of_value_lt {a : ι} (ha : quad (S.site a) = 0) {x : Space} (hx : x ∈ future)
    (h : S.value a x < ρ.height * √(quad x)) : S.minimisers x = {a} :=
  ρ.exists_horoball_height.choose_spec.2 a ha x hx h

/-- The null sites, the ideal points. -/
def idealSites : SubMulAction G ι where
  carrier := {a | quad (S.site a) = 0}
  smul_mem' g a (ha : quad (S.site a) = 0) := by
    show quad (S.site (g • a)) = 0
    rw [← ρ.rep_site, ρ.quad_rep, ha]

/-- The hyperboloid with the horoballs at the ideal points. -/
def ballSystem : CuspChains.BallSystem G ρ.Point ρ.idealSites where
  ball p := {x | S.value p.1 x.vec < ρ.height}
  isOpen_ball p := isOpen_lt ((continuous_polar _).comp Point.continuous_vec) continuous_const
  eq_of_mem {p q x} hp hq := by
    have key : ∀ r : ρ.idealSites, S.value r.1 x.vec < ρ.height → S.minimisers x.vec = {r.1} :=
      fun r hr => ρ.minimisers_eq_of_value_lt r.2 x.vec_mem_future (by
        rwa [x.quad_vec, Real.sqrt_one, mul_one])
    exact Subtype.ext (Finset.singleton_injective ((key p hp).symm.trans (key q hq)))
  smul_mem_ball g p x := by
    show S.value (g • p.1) (ρ.rep g x.vec) < _ ↔ _
    rw [ρ.value_rep]
    rfl
  nhd p := comap (fun x => S.value p.1 x.vec) (𝓝 0)
  ball_mem_nhd _ := preimage_mem_comap (Iio_mem_nhds ρ.height_pos)
  preimage_mem_nhd g p U hU := by
    obtain ⟨V, hV, hVU⟩ := hU
    refine ⟨V, hV, fun x hx => hVU ?_⟩
    show S.value (g • p.1) (ρ.rep g x.vec) ∈ V
    rw [ρ.value_rep]
    exact hx

end Hyperbolic.SiteCells.Sites.Action
