/-
Ideals modulo which the lowest coefficients of the matrix of the boundary are invertible.
-/
import Canon.Lemmas.FurtherTheorems.PuncturedSurface.BottomCoefficient

/-!
# Ideals with invertible lowest coefficients

Let `π` be an algebra map of the moduli algebra for which the images of the lowest coefficients
`φ (M v)` of the matrix of the boundary are invertible.  For a factorisable braiding the kernel of
`π` is then stable under the small quantum group.

* `FurtherTheorems.PuncturedSurface.apply_act_eq_zero_of_isUnit`.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup ChainFactorization

noncomputable section

namespace FurtherTheorems.PuncturedSurface

section Coefficients

variable {U A : Type*} [AddCommGroup U] [Module ℂ U] [Ring A] [Algebra ℂ A]

/-- The map `u ⊗ a ↦ φ (S u) a`. -/
def rightCoef (S : Module.End ℂ U ⊗[ℂ] A) (φ : Module.Dual ℂ U) : U ⊗[ℂ] A →ₗ[ℂ] A :=
  TensorProduct.lift (LinearMap.mul ℂ A ∘ₗ (coefLin S).flip φ)

/-- The value on a pure tensor. -/
@[simp]
theorem rightCoef_tmul (S : Module.End ℂ U ⊗[ℂ] A) (φ : Module.Dual ℂ U) (u : U) (a : A) :
    rightCoef S φ (u ⊗ₜ[ℂ] a) = coef S u φ * a :=
  rfl

/-- The coefficients of a product of matrices. -/
theorem coef_mul_eq_rightCoef (S T : Module.End ℂ U ⊗[ℂ] A) (u : U) (φ : Module.Dual ℂ U) :
    coef (S * T) u φ = rightCoef S φ (applyMatrix T u) := by
  induction T using TensorProduct.induction_on with
  | zero => simp [coef]
  | add s t hs ht =>
    simp only [coef] at hs ht ⊢
    simp only [mul_add, map_add, LinearMap.add_apply, hs, ht]
  | tmul f b =>
    rw [applyMatrix_tmul, rightCoef_tmul]
    induction S using TensorProduct.induction_on with
    | zero => simp [coef]
    | tmul e a => simp [entriesOf_tmul]
    | add s t hs ht =>
      simp only [coef] at hs ht ⊢
      simp only [add_mul, map_add, LinearMap.add_apply, hs, ht]

/-- The coefficients of a product whose first factor has coefficients of the form `φ u • a`. -/
theorem rightCoef_eq {S : Module.End ℂ U ⊗[ℂ] A} {φ ψ χ : Module.Dual ℂ U} {a b : A}
    (h : ∀ u, coef S u φ = ψ u • a + χ u • b) (T : Module.End ℂ U ⊗[ℂ] A) (u : U) :
    coef (S * T) u φ = a * coef T u ψ + b * coef T u χ := by
  rw [coef_mul_eq_rightCoef]
  induction T using TensorProduct.induction_on with
  | zero => simp [coef]
  | add s t hs ht =>
    simp only [coef] at hs ht ⊢
    simp only [mul_add, map_add, LinearMap.add_apply, hs, ht]
    abel
  | tmul f c =>
    rw [applyMatrix_tmul, rightCoef_tmul, h, coef_tmul, coef_tmul, add_mul, smul_mul_assoc,
      smul_mul_assoc, mul_smul_comm, mul_smul_comm]

/-- A matrix with the coefficients `φ u • a` at `φ` multiplies the coefficients at `φ` by `a`. -/
theorem rightCoef_eq_mul {S : Module.End ℂ U ⊗[ℂ] A} {φ : Module.Dual ℂ U} {a : A}
    (h : ∀ u, coef S u φ = φ u • a) (T : Module.End ℂ U ⊗[ℂ] A) (u : U) :
    coef (S * T) u φ = a * coef T u φ := by
  rw [rightCoef_eq (ψ := φ) (χ := 0) (b := 0) (a := a) (fun u => by rw [h, smul_zero, add_zero]),
    zero_mul, add_zero]

end Coefficients

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} {g : ℕ}

/-- Products of elements of the torus on the moduli algebra. -/
theorem surfaceAct_K_K {m n μ : Λ →+ ℤ} (h : ∀ y, q ^ n y * q ^ m y = q ^ μ y)
    (a : moduliAlgebra D g) :
    surfaceAct D g (RestrictedUq.K G.latticeDatum ℂ q m)
      (surfaceAct D g (RestrictedUq.K G.latticeDatum ℂ q n) a) =
        surfaceAct D g (RestrictedUq.K G.latticeDatum ℂ q μ) a := by
  refine LinearMap.congr_fun (moduliAlgebra_ext
    (L := surfaceAct D g (RestrictedUq.K G.latticeDatum ℂ q m) ∘ₗ
      surfaceAct D g (RestrictedUq.K G.latticeDatum ℂ q n))
    (L' := surfaceAct D g (RestrictedUq.K G.latticeDatum ℂ q μ)) fun Z f hf y z hz => ?_) a
  rw [LinearMap.comp_apply, surfaceAct_K_map hf n hz, map_smul, surfaceAct_K_map hf m hz,
    surfaceAct_K_map hf μ hz, smul_smul, ← Units.val_mul, h]

/-- The actions of `K_μ` and `K_(-μ)` are inverse to each other. -/
theorem surfaceAct_K_neg (m : Λ →+ ℤ) (a : moduliAlgebra D g) :
    surfaceAct D g (RestrictedUq.K G.latticeDatum ℂ q m)
      (surfaceAct D g (RestrictedUq.K G.latticeDatum ℂ q (-m)) a) = a ∧
    surfaceAct D g (RestrictedUq.K G.latticeDatum ℂ q (-m))
      (surfaceAct D g (RestrictedUq.K G.latticeDatum ℂ q m) a) = a := by
  have h0 : surfaceAct D g (RestrictedUq.K G.latticeDatum ℂ q 0) a = a := by
    refine LinearMap.congr_fun (moduliAlgebra_ext
      (L := surfaceAct D g (RestrictedUq.K G.latticeDatum ℂ q 0)) (L' := LinearMap.id)
      fun Z f hf y z hz => ?_) a
    rw [surfaceAct_K_map hf 0 hz, AddMonoidHom.zero_apply, zpow_zero, Units.val_one, one_smul,
      LinearMap.id_apply]
  constructor
  · rw [surfaceAct_K_K (μ := 0) (fun y => by simp), h0]
  · rw [surfaceAct_K_K (μ := 0) (fun y => by simp), h0]

variable {B : Type*} [Ring B] [Algebra ℂ B] {π : moduliAlgebra D g →ₐ[ℂ] B}

/-- **Ideals modulo which the lowest coefficients are invertible are stable** under the small
quantum group. -/
theorem apply_act_eq_zero_of_isUnit (hq : G.IsFrobeniusOrder q) (hD : D.qRoot ^ orderOf q = 1)
    (hf : ∀ x : Λ, (∀ y, D.bicharacter x y ^ 2 = 1) → ∃ z, x = orderOf q • z)
    (hu : ∀ (V : FreeLusztigRep G ℂ q) (x : Λ), (∀ i, G.coroot i x ≤ 0) → IsBottom V x →
      ∀ v ∈ V.obj.weight x, ∀ φ : Module.Dual ℂ V.obj.V,
        (∀ w ≠ x, ∀ u ∈ V.obj.weight w, φ u = 0) → φ v = 1 →
          IsUnit (π (coef (momentMatrix D g V) v φ)))
    {u : RestrictedUq G.latticeDatum ℂ q} (hu' : u ∈ G.smallSubalgebra q) {a : moduliAlgebra D g}
    (ha : π a = 0) : π (surfaceAct D g u a) = 0 := by
  -- the data of a character of the torus
  have hdata : ∀ μ : Λ →+ ℤ, ∃ (x : Λ) (m : Λ →+ ℤ) (V : FreeLusztigRep G ℂ q) (v : V.obj.V)
      (φ : Module.Dual ℂ V.obj.V), (∀ y, D.bicharacter x y = q ^ m y) ∧
        (∀ y, D.bicharacter x y ^ 2 = q ^ μ y) ∧ IsBottom V x ∧ v ∈ V.obj.weight x ∧
          (∀ w ≠ x, ∀ u ∈ V.obj.weight w, φ u = 0) ∧ φ v = 1 ∧
            IsUnit (π (coef (momentMatrix D g V) v φ)) := by
    intro μ
    obtain ⟨x, hx, hb⟩ := exists_antidominant_bicharacter_sq_eq hq hD hf μ
    obtain ⟨m, hm⟩ := exists_bicharacter_eq hq hD hb
    obtain ⟨V, v, hV, hv, h0⟩ := exists_isBottom G q hx
    obtain ⟨φ, hφ, h1⟩ := exists_form_eq_one hv h0
    exact ⟨x, m, V, v, φ, hm, hb, hV, hv, hφ, h1, hu V x hx hV v hv φ hφ h1⟩
  -- the torus
  have hK : ∀ (μ : Λ →+ ℤ) (a : moduliAlgebra D g), π a = 0 →
      π (surfaceAct D g (RestrictedUq.K G.latticeDatum ℂ q μ) a) = 0 := by
    intro μ a ha
    obtain ⟨x, m, V, v, φ, hm, hb, hV, hv, hφ, h1, hΔ⟩ := hdata μ
    have h : coef (momentMatrix D g V * _) v φ = coef (_ * momentMatrix D g V) v φ :=
      congrArg (fun X => coef X v φ) (momentMatrix_mul_braidHom V D hq hD
        (surfaceAct D g (RestrictedUq.K G.latticeDatum ℂ q m) a))
    rw [coef_mul_eq_rightCoef, applyMatrix_braidHom_bottom hq hD hm hV hv, rightCoef_tmul,
      surfaceAct_K_K (μ := μ) (fun y => by rw [← hm, ← sq, hb]),
      rightCoef_eq_mul fun w => coef_braidHom_bottom hq hD hm hV hφ w _,
      (surfaceAct_K_neg m a).2] at h
    have h2 := congrArg π h
    rw [map_mul, map_mul, ha, zero_mul] at h2
    exact hΔ.mul_right_eq_zero.1 h2
  -- a weight on which `K_i ^ 2` is not trivial
  have hval : ∀ {x : Λ} {i : I}, (∀ y, D.bicharacter x y ^ 2 = q ^ G.rootPairing i y) →
      (kValue G q i x ^ 2 - 1 : ℂ) ≠ 0 := fun {x i} hb h0 => by
    refine kValue_root_ne_one hq i (Units.ext ?_)
    rw [kValue, ← hb, bicharacter_root, Units.val_pow_eq_pow_val, Units.val_one]
    exact sub_eq_zero.1 h0
  have hE : ∀ (i : I) (a : moduliAlgebra D g), π a = 0 →
      π (surfaceAct D g (RestrictedUq.E G.latticeDatum ℂ q i 1) a) = 0 := by
    intro i a ha
    obtain ⟨x, m, V, v, φ, hm, hb, hV, hv, hφ, h1, hΔ⟩ := hdata (G.rootPairing i)
    have h : coef (momentMatrix D g V * _) (opE V i v) φ =
        coef (_ * momentMatrix D g V) (opE V i v) φ :=
      congrArg (fun X => coef X (opE V i v) φ) (momentMatrix_mul_braidHom V D hq hD
        (surfaceAct D g (RestrictedUq.K G.latticeDatum ℂ q (-m)) a))
    rw [coef_mul_eq_rightCoef, applyMatrix_braidHom_E_bottom hq hD hm hV i hv, map_sub, map_smul,
      rightCoef_tmul, rightCoef_tmul, (surfaceAct_K_neg m a).1,
      rightCoef_eq_mul fun w => coef_braidHom_bottom hq hD hm hV hφ w _] at h
    have h2 := congrArg π h
    rw [map_sub, map_mul, map_mul, hK _ _ (hK _ _ ha), hK _ _ (hK _ _ ha), mul_zero, zero_mul,
      zero_sub, neg_eq_zero, map_smul, map_mul, smul_eq_zero_iff_right (hval hb)] at h2
    exact hΔ.mul_right_eq_zero.1 h2
  have hF : ∀ (i : I) (a : moduliAlgebra D g), π a = 0 →
      π (surfaceAct D g (RestrictedUq.F G.latticeDatum ℂ q i 1) a) = 0 := by
    intro i a ha
    obtain ⟨x, m, V, v, φ, hm, hb, hV, hv, hφ, h1, hΔ⟩ := hdata (G.rootPairing i)
    have h : coef (momentMatrix D g V * _) v (φ ∘ₗ opF V i) =
        coef (_ * momentMatrix D g V) v (φ ∘ₗ opF V i) :=
      congrArg (fun X => coef X v (φ ∘ₗ opF V i)) (momentMatrix_mul_braidHom V D hq hD
        (surfaceAct D g (RestrictedUq.K G.latticeDatum ℂ q m) a))
    rw [coef_mul_eq_rightCoef, applyMatrix_braidHom_bottom hq hD hm hV hv, rightCoef_tmul,
      rightCoef_eq (ψ := φ ∘ₗ opF V i) (χ := φ) fun w =>
        (coef_braidHom_F_bottom hq hD hm hV hφ i w _).trans (by rw [smul_comm]; rfl),
      (surfaceAct_K_neg m a).2] at h
    have h2 := congrArg π h
    have hc : (kValue G q i x : ℂ) - ((kValue G q i x)⁻¹ : ℂˣ) ≠ 0 := fun h0 => by
      refine hval hb (i := i) ?_
      have hk := congrArg ((kValue G q i x : ℂ) * ·) h0
      simp only [mul_sub, Units.mul_inv, mul_zero] at hk
      rw [sq, hk]
    rw [map_mul, map_add, map_mul, map_mul, hK _ _ (hK _ _ ha), hK _ _ (hK _ _ ha), mul_zero,
      zero_mul, zero_add, map_smul, smul_mul_assoc, eq_comm, smul_eq_zero_iff_right hc] at h2
    exact hΔ.mul_left_eq_zero.1 h2
  let S : Subalgebra ℂ (RestrictedUq G.latticeDatum ℂ q) :=
    { carrier := {u | ∀ a, π a = 0 → π (surfaceAct D g u a) = 0}
      mul_mem' := fun hu hu' a ha => by
        rw [map_mul, Module.End.mul_apply]
        exact hu _ (hu' a ha)
      add_mem' := fun hu hu' a ha => by
        rw [map_add, LinearMap.add_apply, map_add, hu a ha, hu' a ha, add_zero]
      algebraMap_mem' := fun c a ha => by
        rw [AlgHom.commutes, Module.algebraMap_end_apply, map_smul, ha, smul_zero] }
  refine (Algebra.adjoin_le (S := S) ?_ : G.smallSubalgebra q ≤ S) hu' a ha
  rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨μ, rfl⟩)
  · exact hE i
  · exact hF i
  · exact hK μ

end FurtherTheorems.PuncturedSurface

end
