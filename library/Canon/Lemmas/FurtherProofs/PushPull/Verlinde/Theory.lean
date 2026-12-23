/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushPull.Theory.Exists
import Canon.Lemmas.FurtherProofs.PushPull.Verlinde.Values

/-!
# The two-dimensional theory of the Verlinde ring

Let `C` be the Cartan datum of a simple Lie algebra and `h` a level.  Some two-dimensional theory
over the integers has the Verlinde ring on the circle, with its unit, product and counit.  Its
values at the closed surfaces are the Verlinde numbers, and its operations of the connected
surfaces have the values `FurtherProofs.PushPull.surfaceValue`.

* `FurtherProofs.PushPull.exists_verlindeTheory`: this theory.
-/

noncomputable section

open QuantumGroup BordismB CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace FurtherProofs.PushPull

variable {N : ℕ} {C : CartanDatum (Fin N)} {h : ℕ}

variable (C h) in
/-- The evaluation of the Verlinde ring at a weight, a character of the ring. -/
def ringCharacter (σ : Point C h) : Verlinde.ring C h →ₐ[ℤ] ℂ :=
  RingHom.toIntAlgHom
    { toFun := ringValue C h σ
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }

/-- The values of a character. -/
theorem ringCharacter_apply (σ : Point C h) (u : Verlinde.ring C h) :
    ringCharacter C h σ u = ringValue C h σ u :=
  rfl

/-- The value of a class. -/
theorem ringValue_ringClass (σ x : Point C h) :
    ringValue C h σ (Verlinde.ringClass x) = Verlinde.simpleClass C h x σ :=
  rfl

variable (hC : C.IsSimple)

include hC

/-- Different weights of level `h` have different characters. -/
theorem ringCharacter_injective : Function.Injective (ringCharacter C h) := by
  intro σ τ hστ
  by_contra hne
  have hval : ∀ x : Point C h, Verlinde.simpleClass C h x σ = Verlinde.simpleClass C h x τ :=
    fun x => by
      rw [← ringValue_ringClass, ← ringValue_ringClass, ← ringCharacter_apply, hστ,
        ringCharacter_apply]
  have h1 := Verlinde.sum_conjClass_mul_simpleClass hC σ τ
  have h2 := Verlinde.sum_conjClass_mul_simpleClass hC σ σ
  rw [if_neg hne] at h1
  rw [if_pos rfl, Finset.sum_congr rfl fun x _ => by rw [hval x], h1] at h2
  exact inv_ne_zero (Complex.ofReal_ne_zero.2
    (Verlinde.LevelWeights.projectorTrace_pos C h σ.2).ne') h2.symm

omit hC in
/-- The value of a tensor after an isomorphism of its factors. -/
theorem tensorValue_map {A : Type*} [AddCommGroup A] (Φ : Verlinde.ring C h ≃+ A) {k : ℕ}
    (σ : Fin k → Point C h) (t : ⨂[ℤ]^k (Verlinde.ring C h)) :
    tensorValue (fun w => (ringValue C h w).comp Φ.symm.toAddMonoidHom) σ
        (PiTensorProduct.map (fun _ => Φ.toIntLinearEquiv.toLinearMap) t) =
      FrobeniusAlgebra.characterPow (fun i => ringCharacter C h (σ i)) t := by
  induction t using PiTensorProduct.induction_on with
  | smul_tprod r v =>
    rw [map_smul, map_smul, map_smul, PiTensorProduct.map_tprod, tensorValue_tprod,
      FrobeniusAlgebra.characterPow_tprod]
    refine congrArg (r • ·) (Finset.prod_congr rfl fun i _ => ?_)
    exact congrArg (ringValue C h (σ i)) (Φ.symm_apply_apply (v i))
  | add s s' hs hs' => rw [map_add, map_add, map_add, hs, hs']

/-- **The two-dimensional theory of the Verlinde ring.** -/
theorem exists_verlindeTheory :
    ∃ (R : TQFT 1 (ModuleCat.{0} ℤ)) (ψ : Verlinde.ring C h ≃+ R.obj circle),
      ψ 1 = R.circleUnit 1 ∧ (∀ u v, ψ (u * v) = R.circleMul (ψ u ⊗ₜ ψ v)) ∧
      (∀ u, ((R.circleCounit (ψ u) : ℤ) : ℂ) = Coalgebra.counit (R := ℂ) u.1) ∧
      (∀ (g : ℕ) (W : BordismB (𝟙_ (ClosedOrientedManifold 1)) (𝟙_ (ClosedOrientedManifold 1))),
        Surface.IsOfType W.carrier g 0 0 →
          ((R.partitionFunction W : ℤ) : ℂ) = Verlinde.number C h g) ∧
      ∀ (A : Type) [AddCommGroup A] (Φ : Verlinde.ring C h ≃+ A) (g b p m : ℕ)
        (W : BordismB (BraidRep.tensorPow circle p) (BraidRep.tensorPow circle (m + 1))),
        Surface.IsOfType W.carrier g b 0 → ∀ (v : ⨂[ℤ]^p A) (σ : Fin (m + 1) → Point C h),
          tensorValue (fun w => (ringValue C h w).comp Φ.symm.toAddMonoidHom) σ
              (R.operationOn (Φ.symm.trans ψ).toIntLinearEquiv W v) =
            surfaceValue C h g (fun w => tensorValue
              (fun w => (ringValue C h w).comp Φ.symm.toAddMonoidHom) (fun _ => w) v) σ := by
  obtain ⟨ε, hε, hbij⟩ := Verlinde.exists_bijective_mul_compr₂ (k := h) hC
  have : Module.Finite ℤ (Verlinde.ring C h) := .of_basis (Verlinde.classBasis hC)
  have : Module.Free ℤ (Verlinde.ring C h) := .of_basis (Verlinde.classBasis hC)
  obtain ⟨c, hc, hF⟩ := FrobeniusAlgebra.exists_coalgebra_of_bijective ε hbij
  let _ := c
  have _ := hF
  have hε' : ∀ u : Verlinde.ring C h, ((Coalgebra.counit (R := ℤ) u : ℤ) : ℂ) =
      Coalgebra.counit (R := ℂ) u.1 := fun u => by
    rw [← hε u]
    exact congrArg (fun f : Verlinde.ring C h →ₗ[ℤ] ℤ => ((f u : ℤ) : ℂ)) hc
  obtain ⟨R, ψ, h1, h2, h3, h4, h5⟩ := exists_theory.{0, 0} ℤ (Verlinde.ring C h)
  refine ⟨R, ψ.toAddEquiv, h1, h2, fun u => ?_, fun g W hW => ?_,
    fun A _ Φ g b p m W hW v σ => ?_⟩
  · rw [← hε' u, ← h3 u]
    rfl
  · rw [h4 g W hW, Verlinde.counit_handleElement_pow hC hε']
  · let e : A ≃ₗ[ℤ] Verlinde.ring C h := Φ.symm.toIntLinearEquiv
    let ψ' : A ≃ₗ[ℤ] R.obj circle := (Φ.symm.trans ψ.toAddEquiv).toIntLinearEquiv
    have he : ψ' = e.trans ψ := LinearEquiv.ext fun _ => rfl
    change tensorValue (fun w => (ringValue C h w).comp Φ.symm.toAddMonoidHom) σ
      (R.operationOn ψ' W v) = _
    rw [he, R.operationOn_trans]
    refine (tensorValue_map Φ σ _).trans ?_
    have hpt : (∀ i, ringCharacter C h (σ i) = ringCharacter C h (σ 0)) ↔ ∀ i, σ i = σ 0 :=
      forall_congr' fun i => (ringCharacter_injective hC).eq_iff
    have hH : ringCharacter C h (σ 0) (FrobeniusAlgebra.handleElement ℤ (Verlinde.ring C h)) =
        (Verlinde.projectorTrace C h (σ 0) : ℂ)⁻¹ := Verlinde.handleElement_apply hC hε' (σ 0)
    classical
    induction v using PiTensorProduct.induction_on with
    | smul_tprod r a =>
      rw [map_smul, PiTensorProduct.map_tprod, map_smul, map_smul, h5 g b p m W hW ℂ
        (fun i => ringCharacter C h (σ i)), surfaceValue]
      simp only [hpt]
      split_ifs with hσ
      · rw [map_mul, map_pow, hH, map_prod, map_smul, tensorValue_tprod, mul_smul_comm]
        rfl
      · exact smul_zero r
    | add v v' hv hv' =>
      rw [map_add, map_add, map_add, hv, hv', surfaceValue, surfaceValue, surfaceValue]
      split_ifs with hσ
      · rw [map_add, mul_add]
      · exact add_zero 0

end FurtherProofs.PushPull
