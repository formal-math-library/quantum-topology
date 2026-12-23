/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.ThomHom
import Canon.Lemmas.FurtherProofs.PushForward.TorusPush.UnitalClass

/-!
# Exterior multiplication of the class of an idempotent

The exterior product of a scalar class `x` with the class of an idempotent `p` of an algebra is the
image of `x` under `f ↦ f p`.

## Main results

* `KTheory.AlgAction.thomHom_ofUnital_smulHom`: the exterior product.
-/

noncomputable section

open Filter Topology
open scoped OnePoint ZeroAtInfty

namespace KTheory

/-- A bijective equivariant map of algebras is injective on classes. -/
theorem k0_map_injective_of_bijective {G R S : Type*} [Group G] [TopologicalSpace G] [Semiring R]
    [Algebra ℂ R] [Semiring S] [Algebra ℂ S] {σ : G →* (R →ₐ[ℂ] R)} {υ : G →* (S →ₐ[ℂ] S)}
    (f : R →ₐ[ℂ] S) (hf : ∀ g r, f (σ g r) = υ g (f r)) (hb : Function.Bijective f) :
    Function.Injective (equivariantK0.map f hf) := by
  let e := AlgEquiv.ofBijective f hb
  have he : ∀ g r, e.symm.toAlgHom (υ g r) = σ g (e.symm.toAlgHom r) := fun g r => hb.1 <| by
    rw [hf]
    exact (e.apply_symm_apply _).trans (congrArg _ (e.apply_symm_apply r).symm)
  refine Function.LeftInverse.injective (g := equivariantK0.map e.symm.toAlgHom he) fun x => ?_
  exact (k0_map_map_eq _ _ _ he (AlgHom.id ℂ _) (fun _ _ => rfl) e.symm_apply_apply x).trans
    (k0_map_id (fun _ _ => rfl) x)

namespace AlgAction

variable (G A : Type*) [Group G] [TopologicalSpace G] [NonUnitalNormedRing A] [NormedSpace ℂ A]

/-- The complex numbers with a unit adjoined map to the complex numbers. -/
def l1Counit : WithLp 1 (Unitization ℂ ℂ) →ₐ[ℂ] ℂ :=
  (Unitization.lift (NonUnitalAlgHom.id ℂ ℂ)).comp (ofL1Hom ℂ)

@[simp]
theorem l1Counit_apply (x : WithLp 1 (Unitization ℂ ℂ)) :
    l1Counit x = (WithLp.ofLp x).fst + (WithLp.ofLp x).snd := by
  simp [l1Counit, Unitization.lift_apply]

/-- The counit is continuous. -/
theorem continuous_l1Counit : Continuous l1Counit :=
  ((continuous_fst_ofLp (A := ℂ)).add (continuous_snd_ofLp (A := ℂ))).congr fun x =>
    (l1Counit_apply x).symm

variable (V : Type*) [TopologicalSpace V] [T2Space V]

/-- The scalar functions that vanish at infinity, with a unit adjoined, are the functions on the
one-point compactification. -/
def scalarPoint : Unitization ℂ C₀(V, ℂ) →ₐ[ℂ] C(OnePoint V, ℂ) :=
  (l1Counit.compLeftContinuous ℂ continuous_l1Counit).comp (onePointHom V)

/-- The value at infinity. -/
@[simp]
theorem scalarPoint_infty (F : Unitization ℂ C₀(V, ℂ)) : scalarPoint V F ∞ = F.fst := by
  simp [scalarPoint, ofLp_onePointHom_infty]

/-- The values at the points of the space. -/
@[simp]
theorem scalarPoint_coe (F : Unitization ℂ C₀(V, ℂ)) (v : V) :
    scalarPoint V F v = F.fst + F.snd v := by
  simp [scalarPoint, ofLp_onePointHom_coe]

/-- Every function on the one-point compactification is the sum of a constant and a function that
vanishes at infinity, in one way. -/
theorem bijective_scalarPoint : Function.Bijective (scalarPoint V) := by
  constructor
  · intro F F' h
    have h₀ : F.fst = F'.fst := by
      rw [← scalarPoint_infty, ← scalarPoint_infty, h]
    refine Unitization.ext h₀ (ZeroAtInftyContinuousMap.ext fun v => ?_)
    have h₁ := congrArg (fun f => f (v : OnePoint V)) h
    simpa [h₀] using h₁
  · intro F
    have h : Tendsto (fun v : V => F v - F ∞) (cocompact V) (𝓝 0) := by
      have h := (OnePoint.continuousAt_infty'.1 F.continuous.continuousAt).sub_const (F ∞)
      rwa [sub_self, coclosedCompact_eq_cocompact] at h
    let f : C₀(V, ℂ) := ⟨⟨fun v => F v - F ∞,
      (F.continuous.comp OnePoint.continuous_coe).sub continuous_const⟩, h⟩
    refine ⟨Unitization.inl (F ∞) + Unitization.inr f, ContinuousMap.ext fun z => ?_⟩
    induction z using OnePoint.rec with
    | infty => simp
    | coe v => simp [f]

variable {G V} [IsTopologicalGroup G] [LocallyCompactSpace V] [MulAction G V] [ContinuousSMul G V]

/-- The functions on the one-point compactification are moved in the same way. -/
theorem scalarPoint_unitAction (g : G) (F : Unitization ℂ C₀(V, ℂ)) :
    scalarPoint V (((trivialAction G ℂ).zeroAtInftySpace V).unitAction g F) =
      onePointAction V (1 : G →* (ℂ →ₐ[ℂ] ℂ)) (fun _ => continuous_id) g (scalarPoint V F) := by
  refine ContinuousMap.ext fun z => ?_
  induction z using OnePoint.rec with
  | infty =>
    change _ = scalarPoint V F ∞
    simp [unitAction_apply]
  | coe v =>
    change _ = scalarPoint V F ((g⁻¹ • v : V) : OnePoint V)
    rw [scalarPoint_coe, scalarPoint_coe, unitAction_apply, fst_unitMap, snd_unitMap]
    rfl

/-- The scalar class on the one-point compactification of a class of functions that vanish at
infinity. -/
def scalarPointClass : ((trivialAction G ℂ).zeroAtInftySpace V).k0 →+
    equivariantK0 (onePointAction V (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id) :=
  (equivariantK0.map (scalarPoint V) scalarPoint_unitAction).comp (AddSubgroup.subtype _)

/-- It vanishes at infinity. -/
theorem map_infty_scalarPointClass (x : ((trivialAction G ℂ).zeroAtInftySpace V).k0) :
    equivariantK0.map (evalHom (∞ : OnePoint V))
      (evalInfty_onePointAction (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id)
        (scalarPointClass x) = 0 :=
  (k0_map_map_eq _ _ _ _ _ ((trivialAction G ℂ).zeroAtInftySpace V).fstHom_unitAction
    (fun F => scalarPoint_infty V F) _).trans x.2

/-- The counit keeps the complex numbers. -/
theorem lift_coe (z : ℂ) : Unitization.lift (NonUnitalAlgHom.id ℂ ℂ) (z : Unitization ℂ ℂ) = z := by
  simp [Unitization.lift_apply]

/-- The exterior product with the class of the unit of the complex numbers. -/
theorem thomHom_repOne (x : ((trivialAction G ℂ).zeroAtInftySpace V).k0) :
    (trivialAction G ℂ).thomHom (map_infty_scalarPointClass x)
      (ofUnital (NonUnitalAlgHom.id ℂ ℂ) (fun _ _ => rfl) (repOne G)) = x := by
  refine Subtype.ext (k0_map_injective_of_bijective _ scalarPoint_unitAction
    (bijective_scalarPoint V) ?_)
  have hl : ∀ (g : G) r, l1Counit ((trivialAction G ℂ).l1Action g r) =
      (1 : G →* (ℂ →ₐ[ℂ] ℂ)) g (l1Counit r) := fun g r => by
    simp [unitAction_apply, trivialAction]
  have h₁ : equivariantK0.map l1Counit hl ((trivialAction G ℂ).k0ToL1
      (ofUnital (α := trivialAction G ℂ) (NonUnitalAlgHom.id ℂ ℂ) (fun _ _ => rfl) (repOne G))) =
        repOne G := by
    refine (k0_map_map_eq _ (trivialAction G ℂ).toL1Hom_equivariant _ hl
      (Unitization.lift (NonUnitalAlgHom.id ℂ ℂ)) (fun g r => ?_) (fun _ => rfl) _).trans ?_
    · simp [unitAction_apply, Unitization.lift_apply, trivialAction]
    · refine (congrArg _ (coe_ofUnital_of _ _ _)).trans ((equivariantK0.map_of _ _ _).trans
        (congrArg equivariantK0.of (EquivariantIdempotent.mk_congr (Matrix.ext fun i j => ?_))))
      exact lift_coe _
  refine (k0_map_map_eq _ ((trivialAction G ℂ).onePointHom_equivariant V)
    (l1Counit.compLeftContinuous ℂ continuous_l1Counit)
      (compLeft_onePointAction (hσ := (trivialAction G ℂ).continuous_l1Action)
        (hτ := fun _ => continuous_id) _ continuous_l1Counit hl) _ scalarPoint_unitAction
      (fun _ => rfl) _).symm.trans ?_
  refine (congrArg _ (sectionsHom_thomHom _ _ _)).trans ?_
  refine (map_exteriorMul (trivialAction G ℂ).l1Action (trivialAction G ℂ).continuous_l1Action
    (1 : G →* (ℂ →ₐ[ℂ] ℂ)) (fun _ => continuous_id) _ l1Counit continuous_l1Counit hl _).trans ?_
  rw [h₁]
  have hc := isCommutingPair_scalarFun V (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id
  have hc' := isCommutingPair_constAlgHom V (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id
  have h₂ : IsCommutingPair (1 : G →* (ℂ →ₐ[ℂ] ℂ))
      (onePointAction V (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id)
      (onePointAction V (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id)
      (Algebra.ofId ℂ C(OnePoint V, ℂ)) (AlgHom.id ℂ C(OnePoint V, ℂ)) :=
    isCommutingPair_numbers _
  exact (k0Product_comm hc hc' _ _).symm.trans ((k0Product_congr (Subsingleton.elim _ _)
    (AlgHom.ext fun F => ContinuousMap.ext fun z => by simp [scalarFun]) hc' h₂ _ _).trans
      (repAct_repOne _))

variable {A} [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] (α : AlgAction G A)

/-- The functions times an idempotent. -/
def mulIdempotent (V : Type*) [TopologicalSpace V] (p : A) (hp : p * p = p) :
    C₀(V, ℂ) →ₙₐ[ℂ] C₀(V, A) :=
  ZeroAtInftyContinuousMap.mapValues V (smulHom p hp) (continuous_id.smul continuous_const)

omit [MulAction G V] [ContinuousSMul G V] [LocallyCompactSpace V] [T2Space V] in
@[simp]
theorem mulIdempotent_apply (p : A) (hp : p * p = p) (f : C₀(V, ℂ)) (v : V) :
    mulIdempotent V p hp f v = f v • p := rfl

/-- **The exterior product of a scalar class with the class of an idempotent.** -/
theorem thomHom_ofUnital_smulHom {p : A} (hp : p * p = p)
    (hs : ∀ (g : G) r, smulHom p hp ((1 : G →* (ℂ →ₐ[ℂ] ℂ)) g r) = α.toFun g (smulHom p hp r))
    (he : ((trivialAction G ℂ).zeroAtInftySpace V).IsEquivariant (α.zeroAtInftySpace V)
      (mulIdempotent V p hp)) (x : ((trivialAction G ℂ).zeroAtInftySpace V).k0) :
    α.thomHom (map_infty_scalarPointClass x) (ofUnital (smulHom p hp) hs (repOne G)) =
      k0Map (mulIdempotent V p hp) he x := by
  have hq : (trivialAction G ℂ).IsEquivariant α (smulHom p hp) := fun g r => hs g r
  exact (congrArg (α.thomHom _) (k0Map_ofUnital (NonUnitalAlgHom.id ℂ ℂ) (fun _ _ => rfl)
    (smulHom p hp) hq (smulHom p hp) hs (fun _ => rfl) (repOne G)).symm).trans
      ((thomHom_k0Map (map_infty_scalarPointClass x) hq _ _).trans
        (congrArg _ (thomHom_repOne x)))

end AlgAction

end KTheory

end
