/-
The wedge product over the edges of a graph as an alternating form.
-/
import Canon.Jacobi.ConfigurationIntegral
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.StdBasis

/-!
# Wedge products of two-forms over a pairing

The antisymmetrised product of two-forms, one for each pair, is an alternating form, so it takes
the determinant out, and the wedge product over the edges of a graph is such a product.

## Main definitions

* `Jacobi.PointClusters.wedgeForm`: the antisymmetrised product.
* `Jacobi.PointClusters.pointBasis`: the basis of `(ℝ³)^m` indexed by the slots.

## Main results

* `Jacobi.PointClusters.wedgeForm_comp`: the determinant rule.
* `Jacobi.PointClusters.configurationDensity_eq_wedgeForm`: the density as a wedge form.

This file contains lemmas and auxiliary definitions only.
-/

open Module
open scoped Manifold ContDiff

noncomputable section

namespace Jacobi.PointClusters

variable {H : Type*} [Fintype H] [DecidableEq H] {W : Type*} [NormedAddCommGroup W]
  [NormedSpace ℝ W] {p : H → H} {T : Finset H}

omit [Fintype H] in
/-- Each index is exactly in one pair. -/
theorem exists_pair_of (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T) (a : H) :
    ∃ h₀ ∈ T, (a = h₀ ∧ p h₀ ≠ a ∨ a = p h₀ ∧ h₀ ≠ a) ∧ ∀ h ∈ T, h ≠ h₀ → h ≠ a ∧ p h ≠ a := by
  by_cases haT : a ∈ T
  · refine ⟨a, haT, Or.inl ⟨rfl, fun e => (hT a).1 haT (by rwa [e])⟩, fun h hh hne =>
      ⟨hne, fun e => (hT h).1 hh (by rwa [e])⟩⟩
  · have hpa : p a ∈ T := (hT _).2 (by rwa [hp a])
    refine ⟨p a, hpa, Or.inr ⟨(hp a).symm, fun e => haT (by rwa [e] at hpa)⟩, fun h hh hne =>
      ⟨fun e => haT (by rwa [← e]), fun e => hne ?_⟩⟩
    rw [← e, hp h]

/-- The product of the forms on the pairs of vectors, as a multilinear map. -/
def formProduct (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T)
    (α : H → W [⋀^Fin 2]→L[ℝ] ℝ) : MultilinearMap ℝ (fun _ : H => W) ℝ :=
  MultilinearMap.mk' (fun w => ∏ h ∈ T, α h ![w h, w (p h)])
    (fun w a x x' => by
      obtain ⟨h₀, hh₀, ha, hrest⟩ := exists_pair_of hp hT a
      have hsplit : ∀ z, ∏ h ∈ T, α h ![Function.update w a z h, Function.update w a z (p h)] =
          α h₀ ![Function.update w a z h₀, Function.update w a z (p h₀)] *
            ∏ h ∈ T.erase h₀, α h ![w h, w (p h)] := fun z => by
        rw [← Finset.mul_prod_erase _ _ hh₀]
        congr 1
        refine Finset.prod_congr rfl fun h hh => ?_
        obtain ⟨hne, hhT⟩ := Finset.mem_erase.1 hh
        rw [Function.update_of_ne (hrest h hhT hne).1, Function.update_of_ne (hrest h hhT hne).2]
      rw [hsplit, hsplit, hsplit, ← add_mul]
      congr 1
      rcases ha with ⟨rfl, hne⟩ | ⟨rfl, hne⟩
      · simp only [Function.update_self, Function.update_of_ne hne]
        exact (α a).vecCons_add ![w (p a)] _ _
      · simp only [Function.update_self, Function.update_of_ne hne]
        have e : ∀ v, Function.update ![w h₀, x] 1 v = ![w h₀, v] := fun v => by
          ext i; fin_cases i <;> simp
        have h := (α h₀).map_update_add ![w h₀, x] 1 x x'
        rwa [e, e, e] at h)
    (fun w a c x => by
      obtain ⟨h₀, hh₀, ha, hrest⟩ := exists_pair_of hp hT a
      have hsplit : ∀ z, ∏ h ∈ T, α h ![Function.update w a z h, Function.update w a z (p h)] =
          α h₀ ![Function.update w a z h₀, Function.update w a z (p h₀)] *
            ∏ h ∈ T.erase h₀, α h ![w h, w (p h)] := fun z => by
        rw [← Finset.mul_prod_erase _ _ hh₀]
        congr 1
        refine Finset.prod_congr rfl fun h hh => ?_
        obtain ⟨hne, hhT⟩ := Finset.mem_erase.1 hh
        rw [Function.update_of_ne (hrest h hhT hne).1, Function.update_of_ne (hrest h hhT hne).2]
      rw [hsplit, hsplit, smul_eq_mul, ← mul_assoc]
      congr 1
      rcases ha with ⟨rfl, hne⟩ | ⟨rfl, hne⟩
      · simp only [Function.update_self, Function.update_of_ne hne]
        exact (α a).vecCons_smul ![w (p a)] _ _
      · simp only [Function.update_self, Function.update_of_ne hne]
        have e : ∀ v, Function.update ![w h₀, x] 1 v = ![w h₀, v] := fun v => by
          ext i; fin_cases i <;> simp
        have h := (α h₀).map_update_smul ![w h₀, x] 1 c x
        rwa [e, e, smul_eq_mul] at h)

/-- The antisymmetrised product of the forms. -/
def wedgeForm (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T)
    (α : H → W [⋀^Fin 2]→L[ℝ] ℝ) : W [⋀^H]→ₗ[ℝ] ℝ :=
  MultilinearMap.alternatization (formProduct hp hT α)

/-- The value of the antisymmetrised product. -/
theorem wedgeForm_apply (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T)
    (α : H → W [⋀^Fin 2]→L[ℝ] ℝ) (w : H → W) :
    wedgeForm hp hT α w = ∑ σ : Equiv.Perm H, ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      ∏ h ∈ T, α h ![w (σ h), w (σ (p h))] := by
  rw [wedgeForm, MultilinearMap.alternatization_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp [formProduct, Units.smul_def]

/-- Pulling the forms back is evaluating on the images. -/
theorem wedgeForm_map {W' : Type*} [NormedAddCommGroup W'] [NormedSpace ℝ W']
    (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T)
    (α : H → W [⋀^Fin 2]→L[ℝ] ℝ) (f : W' →L[ℝ] W) (w : H → W') :
    wedgeForm hp hT (fun h => (α h).compContinuousLinearMap f) w =
      wedgeForm hp hT α (f ∘ w) := by
  simp only [wedgeForm_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    Function.comp_apply]
  refine Finset.sum_congr rfl fun σ _ => congrArg _ (Finset.prod_congr rfl fun h _ => ?_)
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The value of the pulled back forms on a basis is the determinant times the value. -/
theorem wedgeForm_comp (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T)
    (α : H → W [⋀^Fin 2]→L[ℝ] ℝ) (b : Basis H ℝ W) (f : W →L[ℝ] W) :
    wedgeForm hp hT (fun h => (α h).compContinuousLinearMap f) b =
      LinearMap.det (f : W →ₗ[ℝ] W) * wedgeForm hp hT α b := by
  rw [wedgeForm_map]
  conv_lhs => rw [(wedgeForm hp hT α).eq_smul_basis_det b]
  rw [AlternatingMap.smul_apply, show ⇑f ∘ ⇑b = ⇑(f : W →ₗ[ℝ] W) ∘ ⇑b from rfl, b.det_comp,
    b.det_self, mul_one, smul_eq_mul, mul_comm]

/-- The value on fixed vectors depends continuously on the forms. -/
theorem continuous_wedgeForm (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T) (w : H → W) :
    Continuous fun α : H → W [⋀^Fin 2]→L[ℝ] ℝ => wedgeForm hp hT α w := by
  simp only [wedgeForm_apply]
  exact continuous_finsetSum _ fun σ _ => continuous_const.mul (continuous_finsetProd _ fun h _ =>
    (continuous_eval_const _).comp (continuous_apply h))

/-! ### The graph -/

variable {m : ℕ} (D : Diagram (Fin m) Empty)

theorem slotPair_involutive : Function.Involutive D.slotPair := fun h => by
  simp [Diagram.slotPair]

theorem slotPair_ne (h : Fin m × Fin 3) : D.slotPair h ≠ h := by
  intro e
  apply D.pair_ne (Sum.inl h)
  have := congrArg (Equiv.sumEmpty (Fin m × Fin 3) Empty).symm e
  simpa [Diagram.slotPair] using this

theorem mem_tailSlots_iff (h : Fin m × Fin 3) :
    h ∈ D.tailSlots ↔ D.slotPair h ∉ D.tailSlots := by
  simp only [Diagram.tailSlots, Finset.mem_filter, Finset.mem_univ, true_and,
    slotPair_involutive D h, not_lt]
  exact ⟨fun h1 => h1.le, fun h1 => h1.lt_of_ne fun e => slotPair_ne D h (toLex.injective e).symm⟩

/-- The basis of the configurations of `m` points of space indexed by the slots. -/
def pointBasis (m : ℕ) : Basis (Fin m × Fin 3) ℝ (Fin m → EuclideanSpace ℝ (Fin 3)) :=
  (Pi.basis fun _ : Fin m => (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis).reindex
    (Equiv.sigmaEquivProd (Fin m) (Fin 3))

theorem pointBasis_apply (a : Fin m × Fin 3) :
    pointBasis m a = Pi.single a.1 (EuclideanSpace.single a.2 (1 : ℝ)) := by
  simp [pointBasis]

/-- The pair of components of a configuration at the ends of a slot's edge. -/
def endsProj (h : Fin m × Fin 3) : (Fin m → EuclideanSpace ℝ (Fin 3)) →L[ℝ]
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  (ContinuousLinearMap.proj h.1).prod (ContinuousLinearMap.proj (D.slotPair h).1)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The density is the antisymmetrised product of the forms at the edges. -/
theorem configurationDensity_eq_wedgeForm
    (η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ)
    (x : Fin m → M) (u : Fin m × Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    D.configurationDensity η x u = ((2 : ℝ) ^ D.tailSlots.card)⁻¹ *
      wedgeForm (slotPair_involutive D) (mem_tailSlots_iff D)
        (fun h => (η (x h.1, x (D.slotPair h).1) :
          (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ
            ).compContinuousLinearMap (endsProj D h))
        (fun a => Pi.single a.1 (u a)) := by
  have hs : ∀ a t, Diagram.slotVector t u a =
      (Pi.single a.1 (u a) : Fin m → EuclideanSpace ℝ (Fin 3)) t := fun a t => by
    simp only [Diagram.slotVector, Pi.single_apply]
    exact ite_congr (propext eq_comm) (fun _ => rfl) fun _ => rfl
  simp only [Diagram.configurationDensity, Diagram.edgeWedge, wedgeForm_apply, hs]
  refine congrArg _ (Finset.sum_congr rfl fun σ _ => congrArg _
    (Finset.prod_congr rfl fun h _ => ?_))
  refine congrArg (η (x h.1, x (D.slotPair h).1) :
    (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ) (funext fun i => ?_)
  fin_cases i <;> rfl

end Jacobi.PointClusters

end
