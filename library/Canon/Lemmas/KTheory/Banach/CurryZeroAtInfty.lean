/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.Action
import Mathlib.Topology.ContinuousMap.CocompactMap

/-!
# Functions vanishing at infinity on a product, and iterated suspensions

A function vanishing at infinity on `X × Y` with values in a normed algebra is the same as a
function vanishing at infinity on `X` with values in the functions vanishing at infinity on `Y`.
Both this and the change of space along a homeomorphism commute with the actions by values, so
that they give isomorphisms of equivariant `K_0`.

## Main results

* `KTheory.AlgAction.curryZeroAtInfty`, `KTheory.AlgAction.uncurryZeroAtInfty`: the two maps.
* `KTheory.AlgAction.k0EquivCurry`: the isomorphism of `K_0` of a product with the iterated one.
* `KTheory.AlgAction.k0EquivHomeomorph`: the isomorphism along a homeomorphism.
-/

open Filter
open scoped ZeroAtInfty Topology

namespace KTheory

namespace AlgAction

variable {X Y A : Type*} [TopologicalSpace X] [TopologicalSpace Y] [NonUnitalNormedRing A]

/-- The norm of a function vanishing at infinity is bounded by a bound of its values. -/
theorem norm_zeroAtInfty_le {f : C₀(X, A)} {c : ℝ} (hc : 0 ≤ c) (h : ∀ x, ‖f x‖ ≤ c) : ‖f‖ ≤ c := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact (BoundedContinuousFunction.norm_le hc).2 h

/-- The values of a function vanishing at infinity are bounded by its norm. -/
theorem norm_zeroAtInfty_apply_le (f : C₀(X, A)) (x : X) : ‖f x‖ ≤ ‖f‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact f.toBCF.norm_coe_le_norm x

/-- The values of a function vanishing at infinity are small outside a compact set. -/
theorem exists_isCompact_norm_lt (f : C₀(X, A)) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set X, IsCompact K ∧ ∀ x ∉ K, ‖f x‖ < ε := by
  obtain ⟨K, hK, h⟩ := mem_cocompact.1 ((zero_at_infty f) (Metric.ball_mem_nhds 0 hε))
  exact ⟨K, hK, fun x hx => by simpa using h hx⟩

/-- The function of the second variable at a value of the first. -/
def fibreZeroAtInfty (f : C₀(X × Y, A)) (x : X) : C₀(Y, A) where
  toFun y := f (x, y)
  continuous_toFun := (map_continuous f).comp (continuous_const.prodMk continuous_id)
  zero_at_infty' := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨K, hK, h⟩ := exists_isCompact_norm_lt f hε
    refine mem_cocompact.2 ⟨Prod.snd '' K, hK.image continuous_snd, fun y hy => ?_⟩
    simpa using h (x, y) fun hxy => hy ⟨(x, y), hxy, rfl⟩

/-- The values of the function of the second variable. -/
@[simp]
theorem fibreZeroAtInfty_apply (f : C₀(X × Y, A)) (x : X) (y : Y) :
    fibreZeroAtInfty f x y = f (x, y) := rfl

/-- The function of the second variable depends continuously on the first. -/
theorem continuous_fibreZeroAtInfty (f : C₀(X × Y, A)) : Continuous (fibreZeroAtInfty f) := by
  refine continuous_iff_continuousAt.2 fun x₀ => Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨K, hK, h⟩ := exists_isCompact_norm_lt f (show 0 < ε / 4 by positivity)
  have hev : ∀ y ∈ Prod.snd '' K, ∀ᶠ z : X × Y in 𝓝 (x₀, y),
      ‖f z - f (x₀, z.2)‖ < ε / 2 := by
    intro y _
    have hc : Continuous fun z : X × Y => f z - f (x₀, z.2) :=
      (map_continuous f).sub ((map_continuous f).comp (continuous_const.prodMk continuous_snd))
    exact (hc.norm.tendsto' _ 0 (by simp)).eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [(hK.image continuous_snd).eventually_forall_of_forall_eventually
    (P := fun x y => ‖f (x, y) - f (x₀, y)‖ < ε / 2) hev] with x hx
  rw [dist_eq_norm]
  refine (norm_zeroAtInfty_le (half_pos hε).le fun y => ?_).trans_lt (half_lt_self hε)
  by_cases hy : y ∈ Prod.snd '' K
  · simpa using (hx y hy).le
  · have h₁ := h (x, y) fun hxy => hy ⟨(x, y), hxy, rfl⟩
    have h₂ := h (x₀, y) fun hxy => hy ⟨(x₀, y), hxy, rfl⟩
    simp only [ZeroAtInftyContinuousMap.sub_apply, fibreZeroAtInfty_apply]
    exact (norm_sub_le _ _).trans (by linarith)

/-- The curried form of a function vanishing at infinity on a product. -/
noncomputable def curryFun (f : C₀(X × Y, A)) : C₀(X, C₀(Y, A)) where
  toFun := fibreZeroAtInfty f
  continuous_toFun := continuous_fibreZeroAtInfty f
  zero_at_infty' := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨K, hK, h⟩ := exists_isCompact_norm_lt f (half_pos hε)
    refine mem_cocompact.2 ⟨Prod.fst '' K, hK.image continuous_fst, fun x hx => ?_⟩
    rw [Set.mem_ofPred_eq, dist_zero_right]
    exact (norm_zeroAtInfty_le (half_pos hε).le fun y =>
      (h (x, y) fun hxy => hx ⟨(x, y), hxy, rfl⟩).le).trans_lt (half_lt_self hε)

/-- The function on a product of a curried one. -/
noncomputable def uncurryFun (F : C₀(X, C₀(Y, A))) : C₀(X × Y, A) where
  toFun z := F z.1 z.2
  continuous_toFun := by
    refine continuous_iff_continuousAt.2 fun ⟨x₀, y₀⟩ => Metric.tendsto_nhds.2 fun ε hε => ?_
    have h₁ : ∀ᶠ x in 𝓝 x₀, ‖F x - F x₀‖ < ε / 2 :=
      (((map_continuous F).sub continuous_const).norm.tendsto' _ 0 (by simp)).eventually
        (gt_mem_nhds (half_pos hε))
    have h₂ : ∀ᶠ y in 𝓝 y₀, ‖F x₀ y - F x₀ y₀‖ < ε / 2 :=
      (((map_continuous (F x₀)).sub continuous_const).norm.tendsto' _ 0 (by simp)).eventually
        (gt_mem_nhds (half_pos hε))
    filter_upwards [prod_mem_nhds h₁ h₂] with z hz
    rw [dist_eq_norm, ← sub_add_sub_cancel (F z.1 z.2) (F x₀ z.2) (F x₀ y₀)]
    refine (norm_add_le _ _).trans_lt ?_
    have := (norm_zeroAtInfty_apply_le (F z.1 - F x₀) z.2).trans_lt hz.1
    rw [ZeroAtInftyContinuousMap.sub_apply] at this
    have := hz.2
    simp only [Set.mem_ofPred_eq] at this
    linarith
  zero_at_infty' := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨K, hK, h⟩ := exists_isCompact_norm_lt F hε
    have hloc : ∀ x ∈ K, ∃ U ∈ 𝓝 x, ∃ L : Set Y, IsCompact L ∧
        ∀ x' ∈ U, ∀ y ∉ L, ‖F x' y‖ < ε := fun x _ => by
      obtain ⟨L, hL, hLF⟩ := exists_isCompact_norm_lt (F x) (half_pos hε)
      have hnear : ∀ᶠ x' in 𝓝 x, ‖F x' - F x‖ < ε / 2 :=
        (((map_continuous F).sub continuous_const).norm.tendsto' _ 0 (by simp)).eventually
          (gt_mem_nhds (half_pos hε))
      refine ⟨_, hnear, L, hL, fun x' hx' y hy => ?_⟩
      have := (norm_zeroAtInfty_apply_le (F x' - F x) y).trans_lt hx'
      rw [ZeroAtInftyContinuousMap.sub_apply] at this
      have := norm_le_norm_sub_add (F x' y) (F x y)
      linarith [hLF y hy]
    choose! U hU L hL hUL using hloc
    obtain ⟨t, htK, ht⟩ := hK.elim_nhds_subcover U hU
    refine mem_cocompact.2 ⟨K ×ˢ ⋃ x ∈ t, L x,
      hK.prod (t.isCompact_biUnion fun x hx => hL x (htK x hx)), fun z hz => ?_⟩
    rw [Set.mem_ofPred_eq, dist_zero_right]
    by_cases hzK : z.1 ∈ K
    · obtain ⟨x, hx, hxU⟩ := Set.mem_iUnion₂.1 (ht hzK)
      exact hUL x (htK x hx) _ hxU _ fun hy => hz ⟨hzK, Set.mem_iUnion₂.2 ⟨x, hx, hy⟩⟩
    · exact (norm_zeroAtInfty_apply_le (F z.1) z.2).trans_lt (h _ hzK)

variable [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]

/-- Currying, as a map of algebras. -/
noncomputable def curryZeroAtInfty : C₀(X × Y, A) →ₙₐ[ℂ] C₀(X, C₀(Y, A)) where
  toFun := curryFun
  map_smul' c f := by ext x y; simp [curryFun]
  map_zero' := by ext x y; simp [curryFun]
  map_add' f g := by ext x y; simp [curryFun]
  map_mul' f g := by ext x y; simp [curryFun]

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- The values of a curried function. -/
@[simp]
theorem curryZeroAtInfty_apply (f : C₀(X × Y, A)) (x : X) (y : Y) :
    curryZeroAtInfty f x y = f (x, y) := rfl

/-- Uncurrying, as a map of algebras. -/
noncomputable def uncurryZeroAtInfty : C₀(X, C₀(Y, A)) →ₙₐ[ℂ] C₀(X × Y, A) where
  toFun := uncurryFun
  map_smul' c f := by ext z; simp [uncurryFun]
  map_zero' := by ext z; simp [uncurryFun]
  map_add' f g := by ext z; simp [uncurryFun]
  map_mul' f g := by ext z; simp [uncurryFun]

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- The values of an uncurried function. -/
@[simp]
theorem uncurryZeroAtInfty_apply (F : C₀(X, C₀(Y, A))) (z : X × Y) :
    uncurryZeroAtInfty F z = F z.1 z.2 := rfl

variable {G : Type*} [Group G] [TopologicalSpace G] (α : AlgAction G A)

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- Currying commutes with the actions by values. -/
theorem isEquivariant_curryZeroAtInfty :
    (α.zeroAtInfty (X × Y)).IsEquivariant ((α.zeroAtInfty Y).zeroAtInfty X) curryZeroAtInfty :=
  fun g f => by ext x y; simp [zeroAtInfty]

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- Uncurrying commutes with the actions by values. -/
theorem isEquivariant_uncurryZeroAtInfty :
    ((α.zeroAtInfty Y).zeroAtInfty X).IsEquivariant (α.zeroAtInfty (X × Y)) uncurryZeroAtInfty :=
  fun g f => by ext z; simp [zeroAtInfty]

variable {A' : Type*} [NonUnitalNormedRing A'] [NormedSpace ℂ A'] [IsScalarTower ℂ A' A']
  [SMulCommClass ℂ A' A'] {α} {β : AlgAction G A'}

/-- An equivariant map that is the identity induces the identity. -/
theorem k0Map_eq_id {f : A →ₙₐ[ℂ] A} (hf : α.IsEquivariant α f) (h : ∀ a, f a = a)
    (x : α.k0) : k0Map f hf x = x := by
  refine Subtype.ext ?_
  rw [coe_k0Map]
  refine DFunLike.congr_fun (k0_hom_ext (φ := unitK0Map f hf) (ψ := AddMonoidHom.id _)
    fun P => ?_) (x : equivariantK0 α.unitAction)
  rw [unitK0Map_of, AddMonoidHom.id_apply]
  congr 1
  simp only [EquivariantIdempotent.map]
  congr 1
  ext i j <;> simp [h]

/-- Mutually inverse equivariant maps give an isomorphism of equivariant `K_0`. -/
noncomputable def k0Equiv (f : A →ₙₐ[ℂ] A') (g : A' →ₙₐ[ℂ] A) (hf : α.IsEquivariant β f)
    (hg : β.IsEquivariant α g) (h₁ : ∀ a, g (f a) = a) (h₂ : ∀ b, f (g b) = b) :
    α.k0 ≃+ β.k0 where
  toFun := k0Map f hf
  invFun := k0Map g hg
  left_inv x := (k0Map_k0Map hf hg x).trans (k0Map_eq_id _ h₁ x)
  right_inv x := (k0Map_k0Map hg hf x).trans (k0Map_eq_id _ h₂ x)
  map_add' := map_add _

variable (α X Y)

/-- `K_0` of a product is `K_0` of the iterated functions vanishing at infinity. -/
noncomputable def k0EquivCurry :
    (α.zeroAtInfty (X × Y)).k0 ≃+ ((α.zeroAtInfty Y).zeroAtInfty X).k0 :=
  k0Equiv curryZeroAtInfty uncurryZeroAtInfty α.isEquivariant_curryZeroAtInfty
    α.isEquivariant_uncurryZeroAtInfty (fun f => by ext z; simp) fun F => by ext x y; simp

variable {X Y}

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- Composition with a homeomorphism commutes with the actions by values. -/
theorem isEquivariant_compHomeomorph (e : X ≃ₜ Y) :
    (α.zeroAtInfty Y).IsEquivariant (α.zeroAtInfty X)
      (ZeroAtInftyContinuousMap.compNonUnitalAlgHom (R := ℂ) e.toCocompactMap) :=
  fun g f => by ext x; rfl

/-- Homeomorphic spaces give isomorphic `K_0`. -/
noncomputable def k0EquivHomeomorph (e : X ≃ₜ Y) :
    (α.zeroAtInfty Y).k0 ≃+ (α.zeroAtInfty X).k0 :=
  k0Equiv _ _ (α.isEquivariant_compHomeomorph e) (α.isEquivariant_compHomeomorph e.symm)
    (fun f => ZeroAtInftyContinuousMap.ext fun y => congrArg f (e.apply_symm_apply y))
    fun f => ZeroAtInftyContinuousMap.ext fun x => congrArg f (e.symm_apply_apply x)

end AlgAction

end KTheory
