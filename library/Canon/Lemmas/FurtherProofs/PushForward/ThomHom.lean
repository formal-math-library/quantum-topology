/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.ExteriorClass
import Canon.Lemmas.KTheory.Banach.Periodicity

/-!
# Exterior multiplication on the equivariant `K_0` of an algebra without unit

A class `b` of scalar functions on the one-point compactification of a space `V` that vanishes at
infinity multiplies the equivariant `K_0` of an algebra `A` with an action to that of the
functions on `V` vanishing at infinity with values in `A`.

## Main results

* `KTheory.AlgAction.thomHom`: the multiplication.
* `KTheory.AlgAction.thomHom_k0Map`: its naturality.
-/

noncomputable section

open Topology
open scoped OnePoint ZeroAtInfty

namespace KTheory

/-- A commutative square of equivariant maps gives one of equivariant `K_0`. -/
theorem k0_map_square {G R S S' T : Type*} [Group G] [TopologicalSpace G] [Semiring R] [Algebra ℂ R]
    [Semiring S] [Algebra ℂ S] [Semiring S'] [Algebra ℂ S'] [Semiring T] [Algebra ℂ T]
    {σ : G →* (R →ₐ[ℂ] R)} {τ : G →* (S →ₐ[ℂ] S)} {τ' : G →* (S' →ₐ[ℂ] S')}
    {υ : G →* (T →ₐ[ℂ] T)} (f : R →ₐ[ℂ] S) (hf : ∀ g r, f (σ g r) = τ g (f r)) (f' : S →ₐ[ℂ] T)
    (hf' : ∀ g r, f' (τ g r) = υ g (f' r)) (k : R →ₐ[ℂ] S') (hk : ∀ g r, k (σ g r) = τ' g (k r))
    (k' : S' →ₐ[ℂ] T) (hk' : ∀ g r, k' (τ' g r) = υ g (k' r)) (he : ∀ r, f' (f r) = k' (k r))
    (x : equivariantK0 σ) :
    equivariantK0.map f' hf' (equivariantK0.map f hf x) =
      equivariantK0.map k' hk' (equivariantK0.map k hk x) :=
  have hc : ∀ g r, f'.comp f (σ g r) = υ g (f'.comp f r) := fun g r => by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, hf, hf']
  (k0_map_map_eq f hf f' hf' (f'.comp f) hc (fun _ => rfl) x).trans
    (k0_map_map_eq k hk k' hk' (f'.comp f) hc (fun r => (he r).symm) x).symm

section Exterior

variable {G : Type*} [Group G] [TopologicalSpace G] {X : Type*} [TopologicalSpace X]
  [MulAction G X] [ContinuousConstSMul G X] {R R' : Type*} [NormedRing R] [NormedAlgebra ℂ R]
  [NormedRing R'] [NormedAlgebra ℂ R'] (σ : G →* (R →ₐ[ℂ] R)) (hσ : ∀ g, Continuous (σ g))
  (σ' : G →* (R' →ₐ[ℂ] R')) (hσ' : ∀ g, Continuous (σ' g))
  (b : equivariantK0 (onePointAction X (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id))

/-- Exterior multiplication is natural. -/
theorem map_exteriorMul (φ : R →ₐ[ℂ] R') (hφc : Continuous φ) (hφ : ∀ g r, φ (σ g r) = σ' g (φ r))
    (r : equivariantK0 σ) :
    equivariantK0.map (φ.compLeftContinuous ℂ hφc) (compLeft_onePointAction φ hφc hφ)
        (exteriorMul X σ hσ b r) =
      exteriorMul X σ' hσ' b (equivariantK0.map φ hφ r) := by
  have h := isCommutingPair_scalarFun X σ hσ
  have h' := isCommutingPair_scalarFun X σ' hσ'
  have hs : (φ.compLeftContinuous ℂ hφc).comp (scalarFun R X) =
      (scalarFun R' X).comp (AlgHom.id ℂ _) :=
    AlgHom.ext fun F => ContinuousMap.ext fun z => φ.commutes _
  have hc : (φ.compLeftContinuous ℂ hφc).comp (constAlgHom (X := X)) =
      (constAlgHom (X := X)).comp φ :=
    AlgHom.ext fun r => ContinuousMap.ext fun z => rfl
  have h₁ : IsCommutingPair (onePointAction X (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id) σ
      (onePointAction X σ' hσ') ((φ.compLeftContinuous ℂ hφc).comp (scalarFun R X))
      ((φ.compLeftContinuous ℂ hφc).comp (constAlgHom (X := X))) :=
    ⟨fun a b => (h.commute a b).map (φ.compLeftContinuous ℂ hφc),
      fun g a => (congrArg _ (h.equivariant_left g a)).trans (compLeft_onePointAction φ hφc hφ g _),
      fun g b =>
        (congrArg _ (h.equivariant_right g b)).trans (compLeft_onePointAction φ hφc hφ g _)⟩
  have h₂ : IsCommutingPair (onePointAction X (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id) σ
      (onePointAction X σ' hσ') ((scalarFun R' X).comp (AlgHom.id ℂ _))
      ((constAlgHom (X := X)).comp φ) := by
    rw [← hs, ← hc]
    exact h₁
  set s := onePointAction X (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id
  have hid : ∀ g F, AlgHom.id ℂ C(OnePoint X, ℂ) (s g F) = s g (AlgHom.id ℂ C(OnePoint X, ℂ) F) :=
    fun _ _ => rfl
  rw [exteriorMul, exteriorMul, map_k0Product h _ _ h₁, k0Product_congr hs hc h₁ h₂,
    ← k0Product_map h' (AlgHom.id ℂ _) hid φ hφ h₂, k0_map_id (σ := s)]

omit [TopologicalSpace G] in
/-- The value at a fixed point commutes with the actions. -/
theorem evalHom_onePointAction {z : OnePoint X} (hz : ∀ g : G, onePointTranslation X g z = z) (g : G)
    (F : C(OnePoint X, R)) : evalHom z (onePointAction X σ hσ g F) = σ g (evalHom z F) := by
  rw [evalHom_apply, onePointAction_apply, hz, evalHom_apply]

/-- The value of an exterior product at a fixed point is a product with a scalar class. -/
theorem map_evalHom_exteriorMul {z : OnePoint X} (hz : ∀ g : G, onePointTranslation X g z = z)
    (r : equivariantK0 σ) :
    equivariantK0.map (evalHom z) (evalHom_onePointAction σ hσ hz) (exteriorMul X σ hσ b r) =
      k0Product (isCommutingPair_scalars σ)
        (equivariantK0.map (evalHom z) (evalHom_onePointAction _ _ hz) b) r := by
  have h := isCommutingPair_scalarFun X σ hσ
  have hf : (evalHom z).comp (scalarFun R X) = (Algebra.ofId ℂ R).comp (evalHom z) :=
    AlgHom.ext fun _ => rfl
  have hg : (evalHom z).comp (constAlgHom (X := X)) = (AlgHom.id ℂ R).comp (AlgHom.id ℂ R) :=
    AlgHom.ext fun _ => rfl
  have h' : IsCommutingPair (onePointAction X (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id) σ σ
      ((evalHom z).comp (scalarFun R X)) ((evalHom z).comp (constAlgHom (X := X))) :=
    ⟨fun a b => (h.commute a b).map (evalHom z),
      fun x a => (congrArg _ (h.equivariant_left x a)).trans (evalHom_onePointAction σ hσ hz x _),
      fun x b => (congrArg _ (h.equivariant_right x b)).trans (evalHom_onePointAction σ hσ hz x _)⟩
  have h'' : IsCommutingPair (onePointAction X (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id) σ σ
      ((Algebra.ofId ℂ R).comp (evalHom z)) ((AlgHom.id ℂ R).comp (AlgHom.id ℂ R)) := by
    rw [← hf, ← hg]
    exact h'
  rw [exteriorMul, map_k0Product h _ (evalHom_onePointAction σ hσ hz) h',
    k0Product_congr hf hg h' h'', ← k0Product_map (isCommutingPair_scalars σ) _
      (evalHom_onePointAction (1 : G →* (ℂ →ₐ[ℂ] ℂ)) (fun _ => continuous_id) hz) (AlgHom.id ℂ R)
      (fun _ _ => rfl) h'', k0_map_id (σ := σ) fun _ _ => rfl]

/-- The value at infinity of an exterior product with a class that vanishes there. -/
theorem map_infty_exteriorMul
    (hb : equivariantK0.map (evalHom (∞ : OnePoint X))
      (evalInfty_onePointAction (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id) b = 0)
    (h : ∀ g F, (constAlgHom (X := X)).comp (evalHom (∞ : OnePoint X)) (onePointAction X σ hσ g F) =
      onePointAction X σ hσ g ((constAlgHom (X := X)).comp (evalHom (∞ : OnePoint X)) F))
    (r : equivariantK0 σ) :
    equivariantK0.map ((constAlgHom (X := X)).comp (evalHom (∞ : OnePoint X))) h
      (exteriorMul X σ hσ b r) = 0 := by
  rw [← k0_map_map_eq (evalHom (∞ : OnePoint X)) (evalHom_onePointAction σ hσ fun _ => rfl)
    constAlgHom (const_onePointAction σ hσ) _ h fun _ => rfl,
    map_evalHom_exteriorMul (hz := fun _ => rfl), hb, map_zero, AddMonoidHom.zero_apply, map_zero]

/-- The representation ring acts naturally. -/
theorem map_k0Product_scalars (φ : R →ₐ[ℂ] R') (hφ : ∀ g r, φ (σ g r) = σ' g (φ r))
    (c : equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ))) (r : equivariantK0 σ) :
    equivariantK0.map φ hφ (k0Product (isCommutingPair_scalars σ) c r) =
      k0Product (isCommutingPair_scalars σ') c (equivariantK0.map φ hφ r) := by
  have hf : φ.comp (Algebra.ofId ℂ R) = (Algebra.ofId ℂ R').comp (AlgHom.id ℂ ℂ) :=
    Subsingleton.elim _ _
  have hg : φ.comp (AlgHom.id ℂ R) = (AlgHom.id ℂ R').comp φ := rfl
  have h : IsCommutingPair (1 : G →* (ℂ →ₐ[ℂ] ℂ)) σ σ' ((Algebra.ofId ℂ R').comp (AlgHom.id ℂ ℂ))
      ((AlgHom.id ℂ R').comp φ) :=
    ⟨fun a b => Algebra.commutes a _, (isCommutingPair_scalars σ').equivariant_left, hφ⟩
  rw [map_k0Product (isCommutingPair_scalars σ) φ hφ (hf ▸ hg ▸ h), k0Product_congr hf hg _ h,
    ← k0Product_map (isCommutingPair_scalars σ') (AlgHom.id ℂ ℂ) (fun _ _ => rfl) φ hφ h,
    k0_map_id (σ := (1 : G →* (ℂ →ₐ[ℂ] ℂ)))]

end Exterior

namespace AlgAction

section RepMul

variable {G : Type*} [Group G] [TopologicalSpace G] {A : Type*} [NonUnitalNormedRing A]
  [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] (α : AlgAction G A)

/-- **The action of the representation ring** on the classes of an algebra. -/
def repMul (c : equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ))) : α.k0 →+ α.k0 :=
  (α.k0OfL1.comp ((k0Product (isCommutingPair_scalars α.l1Action) c).comp
    (α.k0ToL1.comp α.k0.subtype))).codRestrict α.k0 fun y => by
      rw [← map_l1ScalarEmb_k0ToL1_eq_zero_iff, AddMonoidHom.comp_apply, k0ToL1_k0OfL1,
        AddMonoidHom.comp_apply, map_k0Product_scalars (hφ := α.l1ScalarEmb_equivariant)]
      exact (congrArg _ ((α.map_l1ScalarEmb_k0ToL1_eq_zero_iff _).2 y.2)).trans (map_zero _)

/-- The action of the representation ring over the normed algebra with a unit adjoined. -/
theorem k0ToL1_repMul (c : equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ))) (y : α.k0) :
    α.k0ToL1 (α.repMul c y) = k0Product (isCommutingPair_scalars α.l1Action) c (α.k0ToL1 y) :=
  α.k0ToL1_k0OfL1 _

end RepMul

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {A : Type*}
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  (α : AlgAction G A) {V : Type*} [TopologicalSpace V] [T2Space V] [LocallyCompactSpace V]
  [MulAction G V] [ContinuousSMul G V]
  {b : equivariantK0 (onePointAction V (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id)}
  (hb : equivariantK0.map (evalHom (∞ : OnePoint V))
    (evalInfty_onePointAction (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id) b = 0)

include hb in
/-- The exterior product with a class of rank zero is killed by the value at infinity and by the
scalar part. -/
theorem exists_sectionsHom_eq_exteriorMul (y : α.k0) : ∃ w, α.sectionsHom V w =
    exteriorMul V α.l1Action α.continuous_l1Action b (α.k0ToL1 y) :=
  α.exists_sectionsHom_eq V _ (map_infty_exteriorMul _ _ b hb _ _) <| by
    have h : equivariantK0.map (l1ScalarEmb.compLeftContinuous ℂ continuous_l1ScalarEmb)
        (compLeft_onePointAction (hσ := α.continuous_l1Action) (hτ := α.continuous_l1Action)
          l1ScalarEmb continuous_l1ScalarEmb α.l1ScalarEmb_equivariant)
        (exteriorMul V α.l1Action α.continuous_l1Action b (α.k0ToL1 y)) = 0 := by
      rw [map_exteriorMul (hφ := α.l1ScalarEmb_equivariant),
        (α.map_l1ScalarEmb_k0ToL1_eq_zero_iff _).2 y.2, map_zero]
    exact h

/-- **Exterior multiplication** by a class of scalar functions that vanishes at infinity. -/
def thomHom : α.k0 →+ (α.zeroAtInftySpace V).k0 :=
  (AddMonoidHom.ofInjective (α.sectionsHom_injective V)).symm.toAddMonoidHom.comp
    (((exteriorMul V α.l1Action α.continuous_l1Action b).comp
      (α.k0ToL1.comp α.k0.subtype)).codRestrict _ (α.exists_sectionsHom_eq_exteriorMul hb))

/-- The image of an exterior product. -/
theorem sectionsHom_thomHom (y : α.k0) : α.sectionsHom V (α.thomHom hb y) =
    exteriorMul V α.l1Action α.continuous_l1Action b (α.k0ToL1 y) :=
  AddMonoidHom.apply_ofInjective_symm (α.sectionsHom_injective V)
    ⟨_, α.exists_sectionsHom_eq_exteriorMul hb y⟩

section Natural

open ZeroAtInftyContinuousMap (mapValues)

variable {B : Type*} [NonUnitalNormedRing B] [NormedSpace ℂ B] [IsScalarTower ℂ B B]
  [SMulCommClass ℂ B B] {α} {β : AlgAction G B} {f : A →ₙₐ[ℂ] B}

/-- The functions with values in the algebras with a unit adjoined, in the two ways. -/
theorem sectionsHom_k0Map (hf : α.IsEquivariant β f) (hc : Continuous f)
    (hl : ∀ g r, (toL1Hom B).comp ((unitMap f).comp (ofL1Hom A)) (α.l1Action g r) =
      β.l1Action g ((toL1Hom B).comp ((unitMap f).comp (ofL1Hom A)) r))
    (w : (α.zeroAtInftySpace V).k0) :
    β.sectionsHom V (k0Map (mapValues V f hc) (hf.mapValuesSpace hc) w) =
      equivariantK0.map (((toL1Hom B).comp ((unitMap f).comp (ofL1Hom A))).compLeftContinuous ℂ
        (continuous_toL1Hom_unitMap hc)) (compLeft_onePointAction (hσ := α.continuous_l1Action)
          (hτ := β.continuous_l1Action) _ (continuous_toL1Hom_unitMap hc) hl)
        (α.sectionsHom V w) := by
  refine k0_map_square _ (hf.mapValuesSpace hc).unitMap _ (β.onePointHom_equivariant V) _
    (α.onePointHom_equivariant V) _ (compLeft_onePointAction (hσ := α.continuous_l1Action)
      (hτ := β.continuous_l1Action) _ (continuous_toL1Hom_unitMap hc) hl) (fun F => ?_) w
  refine ContinuousMap.ext fun z => WithLp.ofLp_injective 1 ?_
  induction z using OnePoint.rec <;>
    simp [ofLp_onePointHom_infty, ofLp_onePointHom_coe] <;> ext <;> simp

/-- **Exterior multiplication is natural.** -/
theorem thomHom_k0Map (hf : α.IsEquivariant β f) (hc : Continuous f) (y : α.k0) :
    β.thomHom hb (k0Map f hf y) =
      k0Map (mapValues V f hc) (hf.mapValuesSpace hc) (α.thomHom hb y) := by
  refine β.sectionsHom_injective V ?_
  set l := (toL1Hom B).comp ((unitMap f).comp (ofL1Hom A)) with hldef
  have hl : ∀ g r, l (α.l1Action g r) = β.l1Action g (l r) := fun g r =>
    congrArg (toL1Hom B) (hf.unitMap g (WithLp.ofLp r))
  have hy : β.k0ToL1 (k0Map f hf y) = equivariantK0.map l hl (α.k0ToL1 y) :=
    k0_map_square _ hf.unitMap _ β.toL1Hom_equivariant _ α.toL1Hom_equivariant l hl
      (fun r => by simp only [hldef, AlgHom.comp_apply, ofL1Hom_toL1Hom]) _
  rw [sectionsHom_thomHom, hy, sectionsHom_k0Map hf hc hl, sectionsHom_thomHom,
    map_exteriorMul (hφ := hl)]

end Natural

end AlgAction

end KTheory

end
