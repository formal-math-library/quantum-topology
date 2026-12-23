/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.CompactThom.IteratedSections
import Canon.Lemmas.KTheory.CompactThom.SumClass

/-!
# Exterior multiplication by a product of two classes

Multiplication by a class over a product `X × Y` that is the exterior product of two classes is
multiplication by the one over `Y` followed by multiplication by the one over `X`.

## Main results

* `KTheory.map_collapseCurry_exteriorMul`: products of three classes.
* `KTheory.AlgAction.thomHom_prod`: the composition law.
-/

noncomputable section

open Filter Topology
open scoped OnePoint ZeroAtInfty

namespace KTheory

section Exterior

variable {G : Type*} [Group G] [TopologicalSpace G] {X Y : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [MulAction G X] [ContinuousConstSMul G X] [TopologicalSpace Y] [T2Space Y]
  [LocallyCompactSpace Y] [MulAction G Y] [ContinuousConstSMul G Y] {R : Type*} [NormedRing R]
  [NormedAlgebra ℂ R] (σ : G →* (R →ₐ[ℂ] R)) (hσ : ∀ g, Continuous (σ g))
  {a : equivariantK0 (onePointAction (X × Y) (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id)}
  {b : equivariantK0 (onePointAction X (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id)}
  {c : equivariantK0 (onePointAction Y (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id)}

/-- Exterior multiplication by a product of two classes, pulled back to functions of two variables,
is the composite of the two multiplications. -/
theorem map_collapseCurry_exteriorMul
    (h : equivariantK0.map (collapseCurry X Y)
        (collapseCurry_onePointAction X Y (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id) a =
      exteriorMul X (onePointAction Y (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id)
        (continuous_onePointAction Y (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id) b c)
    (y : equivariantK0 σ) :
    equivariantK0.map (collapseCurry X Y) (collapseCurry_onePointAction X Y σ hσ)
        (exteriorMul (X × Y) σ hσ a y) =
      exteriorMul X (onePointAction Y σ hσ) (continuous_onePointAction Y σ hσ) b
        (exteriorMul Y σ hσ c y) := by
  set s₀ : G →* (C(OnePoint Y, ℂ) →ₐ[ℂ] C(OnePoint Y, ℂ)) :=
    onePointAction Y (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id
  set hs₀ : ∀ g, Continuous (s₀ g) :=
    continuous_onePointAction Y (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id
  set f : C(OnePoint X, C(OnePoint Y, ℂ)) →ₐ[ℂ] C(OnePoint X, C(OnePoint Y, R)) :=
    (scalarFun R Y).compLeftContinuous ℂ (ContinuousMap.continuous_postcomp _)
  set g : R →ₐ[ℂ] C(OnePoint X, C(OnePoint Y, R)) :=
    (constAlgHom (X := X)).comp (constAlgHom (X := Y))
  have h₂ : IsCommutingPair (onePointAction X s₀ hs₀) σ
      (onePointAction X (onePointAction Y σ hσ) (continuous_onePointAction Y σ hσ)) f g := by
    refine ⟨fun _ _ => ContinuousMap.ext fun _ => ContinuousMap.ext fun _ => Algebra.commutes _ _,
      fun x _ => ContinuousMap.ext fun _ => ContinuousMap.ext fun _ => ((σ x).commutes _).symm,
      fun x r => ?_⟩
    ext a b
    simp [g]
  have hq := collapseCurry_onePointAction X Y σ hσ
  have hf : (collapseCurry X Y).comp (scalarFun R (X × Y)) = f.comp (collapseCurry X Y) :=
    AlgHom.ext fun _ => ContinuousMap.ext fun _ => ContinuousMap.ext fun _ => rfl
  have hg : (collapseCurry X Y).comp (constAlgHom (X := X × Y)) = g.comp (AlgHom.id ℂ R) :=
    AlgHom.ext fun _ => ContinuousMap.ext fun _ => ContinuousMap.ext fun _ => rfl
  have h' : IsCommutingPair (onePointAction (X × Y) (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id) σ
      (onePointAction X (onePointAction Y σ hσ) (continuous_onePointAction Y σ hσ))
      ((collapseCurry X Y).comp (scalarFun R (X × Y)))
      ((collapseCurry X Y).comp (constAlgHom (X := X × Y))) :=
    ⟨fun a b => ((isCommutingPair_scalarFun _ σ hσ).commute a b).map (collapseCurry _ _),
      fun x a => (congrArg _ ((isCommutingPair_scalarFun _ σ hσ).equivariant_left x a)).trans
        (hq x _),
      fun x b => (congrArg _ ((isCommutingPair_scalarFun _ σ hσ).equivariant_right x b)).trans
        (hq x _)⟩
  have h'' : IsCommutingPair
      (onePointAction (X × Y) (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id) σ
      (onePointAction X (onePointAction Y σ hσ) (continuous_onePointAction Y σ hσ))
      (f.comp (collapseCurry X Y)) (g.comp (AlgHom.id ℂ R)) := by
    rw [← hf, ← hg]
    exact h'
  rw [exteriorMul, map_k0Product (isCommutingPair_scalarFun _ σ hσ) _ hq h',
    k0Product_congr hf hg h' h'',
    ← k0Product_map h₂ _ (collapseCurry_onePointAction X Y
      (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id) (AlgHom.id ℂ R) (fun _ _ => rfl) h'',
    h, k0_map_id (σ := σ) fun _ _ => rfl, exteriorMul, exteriorMul, exteriorMul]
  exact k0Product_assoc (isCommutingPair_scalarFun X s₀ hs₀) (isCommutingPair_scalarFun Y σ hσ) h₂
    (isCommutingPair_scalarFun X (onePointAction Y σ hσ) (continuous_onePointAction Y σ hσ))
    (fun a => ContinuousMap.ext fun z => ContinuousMap.ext fun w => rfl)
    (fun b => ContinuousMap.ext fun z => ContinuousMap.ext fun w => rfl)
    (fun c => rfl) _ _ y

end Exterior

namespace AlgAction

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {A : Type*}
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  (α : AlgAction G A) {X Y : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [MulAction G X] [ContinuousSMul G X] [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
  [MulAction G Y] [ContinuousSMul G Y]

variable (X Y A) in
omit [LocallyCompactSpace Y] in
/-- The functions of one variable after the other that vanish at infinity, inside the functions of
two variables on the compactifications. -/
def iteratedSections : Unitization ℂ C₀(X, C₀(Y, A)) →ₐ[ℂ]
    C(OnePoint X, C(OnePoint Y, WithLp 1 (Unitization ℂ A))) :=
  (((onePointHom Y).comp (ofL1Hom C₀(Y, A))).compLeftContinuous ℂ
    (continuous_onePointHom_comp_ofL1Hom (A := A) Y)).comp (onePointHom X)

/-- Currying identifies the two inclusions. -/
theorem iteratedSections_unitMap_curry (F : Unitization ℂ C₀(X × Y, A)) :
    iteratedSections A X Y (unitMap curryZeroAtInfty F) = pairSections A X Y F := by
  refine ContinuousMap.ext fun u => ContinuousMap.ext fun v => WithLp.ofLp_injective 1 ?_
  have hv : iteratedSections A X Y (unitMap curryZeroAtInfty F) u v = onePointHom Y (WithLp.ofLp
    (onePointHom X (unitMap curryZeroAtInfty F) u)) v := rfl
  rw [hv, pairSections, AlgHom.comp_apply, collapseCurry_apply]
  induction u using OnePoint.rec <;> induction v using OnePoint.rec <;>
    simp only [onePointCollapse_coe, onePointCollapse_infty_left, onePointCollapse_infty_right,
      ofLp_onePointHom_infty, ofLp_onePointHom_coe, fst_unitMap, snd_unitMap, Unitization.fst_inl,
      Unitization.snd_inl, Unitization.fst_add, Unitization.snd_add, Unitization.fst_inr,
      Unitization.snd_inr, add_zero, zero_add, ZeroAtInftyContinuousMap.zero_apply,
      Unitization.inr_zero, curryZeroAtInfty_apply]

variable {b : equivariantK0 (onePointAction X (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id)}
  (hb : equivariantK0.map (evalHom (∞ : OnePoint X))
    (evalInfty_onePointAction (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id) b = 0)

variable (X Y) in
/-- The inclusion of the functions of one variable after the other is equivariant. -/
theorem iteratedSections_equivariant (g : G) (F : Unitization ℂ C₀(X, C₀(Y, A))) :
    iteratedSections A X Y (((α.zeroAtInftySpace Y).zeroAtInftySpace X).unitAction g F) =
      α.pairAction X Y g (iteratedSections A X Y F) :=
  (congrArg (((onePointHom Y).comp (ofL1Hom C₀(Y, A))).compLeftContinuous ℂ
        (continuous_onePointHom_comp_ofL1Hom (A := A) Y))
    ((α.zeroAtInftySpace Y).onePointHom_equivariant X g F)).trans
    (compLeft_onePointAction (hσ := (α.zeroAtInftySpace Y).continuous_l1Action) _ _
      (fun g r => α.onePointHom_equivariant Y g (WithLp.ofLp r)) g _)

/-- The image of a product with a class over `X`. -/
theorem map_iteratedSections_thomHom (x : (α.zeroAtInftySpace Y).k0) :
    equivariantK0.map (iteratedSections A X Y) (α.iteratedSections_equivariant X Y)
        ((α.zeroAtInftySpace Y).thomHom hb x :
          equivariantK0 ((α.zeroAtInftySpace Y).zeroAtInftySpace X).unitAction) =
      exteriorMul X (onePointAction Y α.l1Action α.continuous_l1Action)
        (continuous_onePointAction Y α.l1Action α.continuous_l1Action) b (α.sectionsHom Y x) := by
  have hκ : ∀ g r, (onePointHom (A := A) Y).comp (ofL1Hom C₀(Y, A))
      ((α.zeroAtInftySpace Y).l1Action g r) =
      onePointAction Y α.l1Action α.continuous_l1Action g
        ((onePointHom (A := A) Y).comp (ofL1Hom C₀(Y, A)) r) :=
    fun g r => α.onePointHom_equivariant Y g (WithLp.ofLp r)
  have hx : equivariantK0.map _ hκ ((α.zeroAtInftySpace Y).k0ToL1 x) = α.sectionsHom Y x :=
    k0_map_map_eq _ _ _ hκ (onePointHom Y) (α.onePointHom_equivariant Y)
      (fun r => by rw [AlgHom.comp_apply, ofL1Hom_toL1Hom]) _
  have hnat := map_exteriorMul (α.zeroAtInftySpace Y).l1Action
    (α.zeroAtInftySpace Y).continuous_l1Action
    (onePointAction Y α.l1Action α.continuous_l1Action)
    (continuous_onePointAction Y α.l1Action α.continuous_l1Action) b _
    (continuous_onePointHom_comp_ofL1Hom (A := A) Y) hκ ((α.zeroAtInftySpace Y).k0ToL1 x)
  rw [hx, ← sectionsHom_thomHom _ hb] at hnat
  exact (k0_map_map_eq _ _ _ _ (iteratedSections A X Y) (α.iteratedSections_equivariant X Y)
    (fun W => by rw [iteratedSections, AlgHom.comp_apply]) _).symm.trans hnat

variable {a : equivariantK0 (onePointAction (X × Y) (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id)}
  (ha : equivariantK0.map (evalHom (∞ : OnePoint (X × Y)))
    (evalInfty_onePointAction (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id) a = 0)
  {c : equivariantK0 (onePointAction Y (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id)}
  (hc : equivariantK0.map (evalHom (∞ : OnePoint Y))
    (evalInfty_onePointAction (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id) c = 0)

/-- **Multiplication by a product of two classes is the composite of the two multiplications.** -/
theorem thomHom_prod
    (h : equivariantK0.map (collapseCurry X Y)
        (collapseCurry_onePointAction X Y (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id) a =
      exteriorMul X (onePointAction Y (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id)
        (continuous_onePointAction Y (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id) b c)
    (y : α.k0) :
    α.k0EquivSpaceCurry (α.thomHom ha y) = (α.zeroAtInftySpace Y).thomHom hb (α.thomHom hc y) := by
  have hcu : (α.zeroAtInftySpace (X × Y)).IsEquivariant
      ((α.zeroAtInftySpace Y).zeroAtInftySpace X) curryZeroAtInfty :=
    fun g f => by ext x y; simp [zeroAtInftySpace]
  have hcurry : ∀ w : (α.zeroAtInftySpace (X × Y)).k0,
      equivariantK0.map (iteratedSections A X Y) (α.iteratedSections_equivariant X Y)
        (α.k0EquivSpaceCurry w) =
      equivariantK0.map (pairSections A X Y) (α.pairSections_equivariant X Y)
        (w : equivariantK0 (α.zeroAtInftySpace (X × Y)).unitAction) := fun w =>
    k0_map_map_eq _ hcu.unitMap _ (α.iteratedSections_equivariant X Y) _
      (α.pairSections_equivariant X Y) (iteratedSections_unitMap_curry (A := A)) _
  rw [← α.k0EquivSpaceCurry.apply_symm_apply ((α.zeroAtInftySpace Y).thomHom hb (α.thomHom hc y))]
  refine congrArg _ (sub_eq_zero.1 (α.map_pairSections_injective X Y _ ?_))
  rw [AddSubgroup.coe_sub, map_sub, sub_eq_zero, ← hcurry (α.k0EquivSpaceCurry.symm _),
    AddEquiv.apply_symm_apply, map_iteratedSections_thomHom, sectionsHom_thomHom,
    ← map_collapseCurry_exteriorMul _ _ h, ← sectionsHom_thomHom α ha]
  exact (k0_map_map_eq _ (α.onePointHom_equivariant (X × Y)) _
    (collapseCurry_onePointAction X Y α.l1Action α.continuous_l1Action) _
    (α.pairSections_equivariant X Y) (fun _ => rfl) _).symm

end AlgAction

end KTheory
