/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.CurryZeroAtInfty
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.ConstMulAction

/-!
# Functions vanishing at infinity on a space with an action

A topological group that acts continuously on a locally compact space and on a normed algebra
acts continuously on the functions vanishing at infinity, by translation and values.  With the
trivial action on the space this is the action by values.  Homeomorphisms that commute with the
actions and currying commute with these actions.

## Main results

* `KTheory.AlgAction.zeroAtInftySpace`: the action.
* `KTheory.AlgAction.isEquivariant_comp_of_commute`: equivariant proper maps.
* `KTheory.AlgAction.k0EquivSpaceCurry`: the isomorphism of currying.
* `KTheory.AlgAction.k0EquivSpaceHomeomorph`: the isomorphism of an equivariant homeomorphism.
* `KTheory.AlgAction.k0EquivOfTrivial`: for a trivial action, the action by values.
-/

open Filter
open scoped ZeroAtInfty Topology

namespace KTheory

namespace AlgAction

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A]
  (α : AlgAction G A)
  (X : Type*) [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- The map `x ↦ g⁻¹ x`, with the preimages of compact sets compact. -/
def inverseTranslation (g : G) : CocompactMap X X :=
  (Homeomorph.smul g⁻¹ : X ≃ₜ X).toCocompactMap

omit [IsTopologicalGroup G] in
/-- The values of the translation by an inverse. -/
@[simp]
theorem inverseTranslation_apply (g : G) (x : X) : inverseTranslation X g x = g⁻¹ • x := rfl

/-- The image of a function vanishing at infinity under translation and values. -/
noncomputable def mapZeroAtInftySpace (g : G) : C₀(X, A) →ₙₐ[ℂ] C₀(X, A) :=
  (α.mapZeroAtInfty X g).comp
    (ZeroAtInftyContinuousMap.compNonUnitalAlgHom (R := ℂ) (inverseTranslation X g))

omit [IsTopologicalGroup G] in
/-- The values of the image of a function. -/
@[simp]
theorem mapZeroAtInftySpace_apply (g : G) (f : C₀(X, A)) (x : X) :
    α.mapZeroAtInftySpace X g f x = α.toFun g (f (g⁻¹ • x)) := rfl

omit [NormedSpace ℂ A] in
/-- Translation of a function vanishing at infinity depends continuously on both arguments. -/
theorem continuous_comp_inverseTranslation [LocallyCompactSpace X] :
    Continuous fun q : G × C₀(X, A) => q.2.comp (inverseTranslation X q.1) := by
  refine continuous_iff_continuousAt.2 fun ⟨g₀, f₀⟩ => Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨K, hK, hfK⟩ := exists_isCompact_norm_lt f₀ (show 0 < ε / 8 by positivity)
  obtain ⟨L, hL, hKL⟩ := exists_compact_superset hK
  have hC : IsCompact ((fun x : X => g₀ • x) '' L) := hL.image (continuous_const_smul g₀)
  have hnear : ∀ᶠ g in 𝓝 g₀, ∀ x ∈ (fun x : X => g₀ • x) '' L,
      ‖f₀ (g⁻¹ • x) - f₀ (g₀⁻¹ • x)‖ < ε / 4 := by
    refine hC.eventually_forall_of_forall_eventually fun x _ => ?_
    have hc : Continuous fun z : G × X => f₀ (z.1⁻¹ • z.2) - f₀ (g₀⁻¹ • z.2) :=
      ((map_continuous f₀).comp (continuous_fst.inv.smul continuous_snd)).sub
        ((map_continuous f₀).comp (continuous_snd.const_smul g₀⁻¹))
    exact (hc.norm.tendsto' _ 0 (by simp)).eventually (gt_mem_nhds (by positivity))
  have hstay : ∀ᶠ g in 𝓝 g₀, ∀ k ∈ K, (g₀⁻¹ * g) • k ∈ interior L := by
    refine hK.eventually_forall_of_forall_eventually fun k hk => ?_
    have hc : Continuous fun z : G × X => (g₀⁻¹ * z.1) • z.2 :=
      (continuous_const.mul continuous_fst).smul continuous_snd
    refine (hc.tendsto' (g₀, k) k (by simp)).eventually (isOpen_interior.mem_nhds (hKL hk))
  filter_upwards [prod_mem_nhds (hnear.and hstay)
    (Metric.ball_mem_nhds f₀ (show 0 < ε / 4 by positivity))] with q hq
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hq
  rw [Metric.mem_ball, dist_eq_norm] at h₃
  rw [dist_eq_norm]
  refine (norm_zeroAtInfty_le (c := ε / 2) (by positivity) fun x => ?_).trans_lt (half_lt_self hε)
  simp only [ZeroAtInftyContinuousMap.sub_apply,
    ZeroAtInftyContinuousMap.coe_comp_to_continuous_fun, Function.comp_apply,
    inverseTranslation_apply]
  have hd := norm_zeroAtInfty_apply_le (q.2 - f₀) (q.1⁻¹ • x)
  rw [ZeroAtInftyContinuousMap.sub_apply] at hd
  rw [← sub_add_sub_cancel (q.2 (q.1⁻¹ • x)) (f₀ (q.1⁻¹ • x)) (f₀ (g₀⁻¹ • x))]
  refine (norm_add_le _ _).trans ?_
  by_cases hx : x ∈ (fun x : X => g₀ • x) '' L
  · linarith [h₁ x hx]
  · have hout₁ : g₀⁻¹ • x ∉ K := fun h =>
      hx ⟨g₀⁻¹ • x, interior_subset (hKL h), smul_inv_smul g₀ x⟩
    have hout₂ : q.1⁻¹ • x ∉ K := fun h => by
      refine hx ⟨g₀⁻¹ • x, interior_subset ?_, smul_inv_smul g₀ x⟩
      simpa [mul_smul] using h₂ _ h
    linarith [norm_sub_le (f₀ (q.1⁻¹ • x)) (f₀ (g₀⁻¹ • x)), hfK _ hout₁, hfK _ hout₂]

variable [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]

/-- The action on the functions vanishing at infinity on a space with an action, by translation
and values. -/
noncomputable def zeroAtInftySpace [LocallyCompactSpace X] : AlgAction G C₀(X, A) where
  toFun := α.mapZeroAtInftySpace X
  map_one f := by ext x; simp [α.map_one]
  map_mul g h f := by ext x; simp [α.map_mul, mul_smul]
  continuous := (α.continuous_mapZeroAtInfty X).comp
    (continuous_fst.prodMk (continuous_comp_inverseTranslation X))

variable {X} {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  [LocallyCompactSpace X] [LocallyCompactSpace Y]

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- Composition with an equivariant map with compact preimages of compact sets is equivariant. -/
theorem isEquivariant_comp_of_commute (φ : CocompactMap X Y)
    (hφ : ∀ (g : G) x, φ (g • x) = g • φ x) :
    (α.zeroAtInftySpace Y).IsEquivariant (α.zeroAtInftySpace X)
      (ZeroAtInftyContinuousMap.compNonUnitalAlgHom (R := ℂ) φ) :=
  fun g f => ZeroAtInftyContinuousMap.ext fun x => by
    show α.toFun g (f (g⁻¹ • φ x)) = α.toFun g (f (φ (g⁻¹ • x)))
    rw [hφ]

/-- Equivariantly homeomorphic spaces give isomorphic `K_0`. -/
noncomputable def k0EquivSpaceHomeomorph (e : X ≃ₜ Y) (he : ∀ (g : G) x, e (g • x) = g • e x) :
    (α.zeroAtInftySpace Y).k0 ≃+ (α.zeroAtInftySpace X).k0 :=
  k0Equiv _ _ (α.isEquivariant_comp_of_commute e.toCocompactMap he)
    (α.isEquivariant_comp_of_commute e.symm.toCocompactMap fun g y => e.injective <| by
      show e (e.symm (g • y)) = e (g • e.symm y)
      rw [e.apply_symm_apply, he, e.apply_symm_apply])
    (fun f => ZeroAtInftyContinuousMap.ext fun y => congrArg f (e.apply_symm_apply y))
    fun f => ZeroAtInftyContinuousMap.ext fun x => congrArg f (e.symm_apply_apply x)

/-- `K_0` of a product is `K_0` of the iterated functions vanishing at infinity. -/
noncomputable def k0EquivSpaceCurry :
    (α.zeroAtInftySpace (X × Y)).k0 ≃+ ((α.zeroAtInftySpace Y).zeroAtInftySpace X).k0 :=
  k0Equiv curryZeroAtInfty uncurryZeroAtInfty
    (fun g f => by ext x y; simp [zeroAtInftySpace])
    (fun g f => by ext z; simp [zeroAtInftySpace]) (fun f => by ext z; simp)
    fun F => by ext x y; simp

/-- For a trivial action on the space the action is that by values. -/
noncomputable def k0EquivOfTrivial (h : ∀ (g : G) (x : X), g • x = x) :
    (α.zeroAtInftySpace X).k0 ≃+ (α.zeroAtInfty X).k0 :=
  k0Equiv (NonUnitalAlgHom.id ℂ C₀(X, A)) (NonUnitalAlgHom.id ℂ C₀(X, A))
    (fun g f => by ext x; simp [zeroAtInftySpace, zeroAtInfty, h])
    (fun g f => by ext x; simp [zeroAtInftySpace, zeroAtInfty, h]) (fun _ => rfl) fun _ => rfl

end AlgAction

end KTheory
