/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.TorusFrames
import Canon.Lemmas.FurtherProofs.PushForward.TorusPush.SymbolPath

/-!
# The Thom class of a square in a product of tori

Collapse the complement of an open square around the unit of a product of two tori.  The
pull-back of the Thom class of the directions of the tori is the product of the pull-backs of the
Bott classes of the planes, up to a sign.

## Main results

* `KTheory.exists_pullCollapse_scalarThomClass`: the product of the Bott classes.
-/

noncomputable section

open Topology
open scoped OnePoint

namespace KTheory

section torus

open SpaceK

variable {K κ : Type} [Group K] [TopologicalSpace K] [Fintype κ]

variable (K) in
omit [Fintype κ] in
/-- The projection to one plane. -/
def torusPlaneMap (i : κ) : C(TorusPair K κ, Circle × Circle) :=
  ⟨fun p => (p.out.1 i, p.out.2 i),
    show Continuous fun p : (κ → Circle) × (κ → Circle) => (p.1 i, p.2 i) by fun_prop⟩

variable (K κ) in
/-- Complex coordinates on the directions of the tori. -/
def torusPlaneCoord : TorusPlane K κ ≃L[ℝ] (Fin (Fintype.card κ) → ℂ) :=
  let f : ((κ → ℝ) × (κ → ℝ)) ≃ₗ[ℝ] (Fin (Fintype.card κ) → ℂ) :=
    { toFun := fun v i => ⟨v.1 ((Fintype.equivFin κ).symm i), v.2 ((Fintype.equivFin κ).symm i)⟩
      invFun := fun z =>
        (fun i => (z (Fintype.equivFin κ i)).re, fun i => (z (Fintype.equivFin κ i)).im)
      map_add' := fun _ _ => rfl
      map_smul' := fun r v => funext fun i => Complex.ext (by simp) (by simp)
      left_inv := fun v => by simp
      right_inv := fun z => by simp }
  f.toContinuousLinearEquiv

variable (K) in
/-- The complex coordinate on the plane. -/
def planeCoord : WithTrivialAction K (Fin 2 → ℝ) ≃L[ℝ] (Fin 1 → ℂ) :=
  let f : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ) :=
    { toFun := fun v _ => ⟨v 0, v 1⟩
      invFun := fun z => ![(z 0).re, (z 0).im]
      map_add' := fun _ _ => rfl
      map_smul' := fun r v => funext fun i => Complex.ext (by simp) (by simp)
      left_inv := fun v => by ext i; fin_cases i <;> rfl
      right_inv := fun z => by ext i; simp [Subsingleton.elim i 0] }
  f.toContinuousLinearEquiv

/-- **The Thom class of the squares around the unit is the product of the Bott classes** of the
planes, up to one sign. -/
theorem exists_pullCollapse_scalarThomClass {q₀ : TorusPlane K κ → ℝ}
    (S₀ : SpinorModule K (TorusPlane K κ) q₀) (hS₀ : ∀ k, S₀.rep k = 1) :
    ∃ ε : ℤˣ, ∀ (r : ℝ → ℝ) (hr : Continuous r)
        (C : C(TorusPair K κ, OnePoint (TorusPlane K κ)))
        (c : C(Circle × Circle, OnePoint (WithTrivialAction K (Fin 2 → ℝ)))),
      (∀ v, C ((torusChart K κ hr).1 v) = v) →
      (∀ z, z ∉ Set.range (torusChart K κ hr).1 → C z = ∞) →
      (∀ v : Fin 2 → ℝ, c (Circle.exp (r (v 0)), Circle.exp (r (v 1))) =
        (WithTrivialAction.mk v : WithTrivialAction K (Fin 2 → ℝ))) →
      (∀ z, (∀ v : Fin 2 → ℝ, z ≠ (Circle.exp (r (v 0)), Circle.exp (r (v 1)))) → c z = ∞) →
      pullCollapse C S₀.scalarThomClass = (ε : ℤ) •
        ∏ i, pull (torusPlaneMap K i) (pullCollapse c
          (bottClass (k := 1) K (W := Fin 2 → ℝ) (ContinuousLinearEquiv.refl ℝ _))) := by
  have : IsTopologicalAddGroup (TorusPlane K κ) :=
    inferInstanceAs (IsTopologicalAddGroup ((κ → ℝ) × (κ → ℝ)))
  have : ContinuousSMul ℝ (TorusPlane K κ) :=
    inferInstanceAs (ContinuousSMul ℝ ((κ → ℝ) × (κ → ℝ)))
  have : LocallyCompactSpace (TorusPlane K κ) :=
    inferInstanceAs (LocallyCompactSpace ((κ → ℝ) × (κ → ℝ)))
  have : IsTopologicalAddGroup (WithTrivialAction K (Fin 2 → ℝ)) :=
    inferInstanceAs (IsTopologicalAddGroup (Fin 2 → ℝ))
  have : ContinuousSMul ℝ (WithTrivialAction K (Fin 2 → ℝ)) :=
    inferInstanceAs (ContinuousSMul ℝ (Fin 2 → ℝ))
  have : LocallyCompactSpace (WithTrivialAction K (Fin 2 → ℝ)) :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → ℝ))
  obtain ⟨ε₀, h₀⟩ := exists_pullFixed_scalarThomClass.{0} S₀ hS₀ (fun _ _ => rfl)
    (torusPlaneCoord K κ)
  obtain ⟨ε₁, h₁⟩ := exists_pullFixed_scalarThomClass.{0}
    (standardSpinors (k := 1) K (W := Fin 2 → ℝ) (ContinuousLinearEquiv.refl ℝ _)) (fun _ => rfl)
    (fun _ _ => rfl) (planeCoord K)
  refine ⟨ε₀ * ε₁ ^ Fintype.card κ, fun r hr C c hC hC' hc hc' => ?_⟩
  let f : WithTrivialAction K (Fin 2 → ℝ) ≃ₜ WeightLine (1 : K →ₜ* Circle) :=
    (toLines K (planeCoord K)).trans (Homeomorph.funUnique (Fin 1) _)
  let c₁ : C(Circle × Circle, OnePoint (WeightLine (1 : K →ₜ* Circle))) :=
    (f.onePointCongr : C(_, _)).comp c
  have hplane := h₁ (fun _ => c₁) c fun x => by
    change (∀ v : FixedLines K 1, (∀ i : Fin 1, f.onePointCongr (c x) = v i) →
      (toLines K (planeCoord K)).onePointCongr (c x) = v) ∧ ∀ i : Fin 1,
        f.onePointCongr (c x) = ∞ → (toLines K (planeCoord K)).onePointCongr (c x) = ∞
    induction c x using OnePoint.rec with
    | infty => exact ⟨fun v h => (OnePoint.infty_ne_coe _ (h 0)).elim, fun _ _ => rfl⟩
    | coe w =>
      refine ⟨fun v h => congrArg OnePoint.some (funext fun i => ?_),
        fun i h => (OnePoint.coe_ne_infty _ h).elim⟩
      rw [Subsingleton.elim i 0]
      exact OnePoint.coe_injective (h 0)
  have htorus := h₀ (fun i => c₁.comp (torusPlaneMap K ((Fintype.equivFin κ).symm i))) C fun x => by
    by_cases hx : x ∈ Set.range (torusChart K κ hr).1
    · obtain ⟨w, rfl⟩ := hx
      have hw (i) : c₁.comp (torusPlaneMap K ((Fintype.equivFin κ).symm i))
          ((torusChart K κ hr).1 w) = toLines K (torusPlaneCoord K κ) w i :=
        congrArg f.onePointCongr (hc ![w.out.1 _, w.out.2 _])
      have hw' : (toLines K (torusPlaneCoord K κ)).onePointCongr (C ((torusChart K κ hr).1 w)) =
          (toLines K (torusPlaneCoord K κ) w : OnePoint (FixedLines K _)) :=
        congrArg (toLines K (torusPlaneCoord K κ)).onePointCongr (hC w)
      refine ⟨fun v h => hw'.trans (congrArg OnePoint.some (funext fun i =>
        OnePoint.coe_injective ((hw i).symm.trans (h i)))), fun i h => ?_⟩
      exact (OnePoint.coe_ne_infty _ ((hw i).symm.trans h)).elim
    · have hw : (toLines K (torusPlaneCoord K κ)).onePointCongr (C x) = ∞ :=
        congrArg (toLines K (torusPlaneCoord K κ)).onePointCongr (hC' x hx)
      refine ⟨fun v h => (hx ?_).elim, fun _ _ => hw⟩
      have h1 (i : κ) : ∃ u : Fin 2 → ℝ,
          torusPlaneMap K i x = (Circle.exp (r (u 0)), Circle.exp (r (u 1))) := by
        by_contra hu
        have h2 := h (Fintype.equivFin κ i)
        rw [ContinuousMap.comp_apply, Equiv.symm_apply_apply] at h2
        exact OnePoint.infty_ne_coe _
          ((congrArg f.onePointCongr (hc' _ (not_exists.1 hu))).symm.trans h2)
      choose u hu using h1
      exact ⟨WithTrivialAction.mk (fun i => u i 0, fun i => u i 1), Prod.ext
        (funext fun i => (Prod.ext_iff.1 (hu i)).1.symm)
        (funext fun i => (Prod.ext_iff.1 (hu i)).2.symm)⟩
  have hpull (i : κ) : pull (torusPlaneMap K i) (pullFixed smul_line c₁ (bottElement 1)) =
      pullFixed smul_line (c₁.comp (torusPlaneMap K i)) (bottElement 1) :=
    k0_map_map_eq _ _ _ _ _ _ (fun _ => rfl) _
  have hplane' : pullCollapse c (bottClass (k := 1) K (W := Fin 2 → ℝ)
      (ContinuousLinearEquiv.refl ℝ _)) = (ε₁ : ℤ) • pullFixed smul_line c₁ (bottElement 1) :=
    hplane.trans (by rw [Fin.prod_univ_one])
  rw [hplane']
  simp_rw [map_zsmul, hpull, Finset.prod_smul, Finset.prod_const, smul_smul]
  refine htorus.trans (congrArg₂ (· • ·) ?_ ((Fintype.equivFin κ).symm.prod_comp fun i =>
    pullFixed smul_line (c₁.comp (torusPlaneMap K i)) (bottElement 1)))
  rw [Finset.card_univ, ← Units.val_pow_eq_pow_val, ← Units.val_mul, mul_assoc, ← mul_pow,
    Int.units_mul_self, one_pow, mul_one]

end torus

end KTheory
