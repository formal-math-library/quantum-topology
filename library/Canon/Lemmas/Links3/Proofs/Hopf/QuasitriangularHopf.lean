import Canon.Lemmas.Links3.Proofs.Hopf.QuasitriangularQuasiHopf
import Canon.Other.Proofs.Lemmas.Algebra.CompletedExtendLinear
import Canon.Published3.Hopf.QuasitriangularHopf

/-!
# Quasitriangular Hopf algebras of formal series

Let `A` be an algebra over a commutative ring `k`. The proofs take a quasitriangular Hopf algebra
structure on `A⟦X⟧` as series over the tensor powers of `A`, with an ordinary antipode. These are
the quasitriangular quasi-Hopf algebras with associator `1`: an antipode `(S, α, β)` has then
`α β = β α = 1`, and `x ↦ β S(x) α` is an ordinary antipode. So they are the structures of the
official notion for the ring `k⟦X⟧`, its ideal `(X)` and the algebra `A⟦X⟧`.

## Main results

* `Published3.Links.QuasitriangularHopf.isQuasitriangularHopf_iff_quasi`
* `Published3.Links.QuasitriangularHopf.isQuasitriangularHopf_iff`
-/

open PowerSeries Hadic Canon.HAdic
open scoped TensorProduct

noncomputable section

namespace Published3.Links.QuasitriangularHopf

open AdicSeries

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k A] {n : ℕ}

/-- The contraction with given factors as a linear map. -/
def contractMap (f : Fin n → A →ₗ[k] PowerSeries A) :
    PowerSeries (⨂[k] _ : Fin n, A) →ₗ[k] PowerSeries A where
  toFun := contract f
  map_add' u v := by
    ext N
    simp [contract, extendLinear, Finset.sum_add_distrib]
  map_smul' r u := by
    ext N
    simp [contract, extendLinear, Finset.smul_sum]

theorem contract_X_mul (f : Fin n → A →ₗ[k] PowerSeries A)
    (u : PowerSeries (⨂[k] _ : Fin n, A)) : contract f (X * u) = X * contract f u := by
  ext N
  rcases N with _ | N
  · simp [contract, extendLinear]
  · simp [contract, extendLinear, coeff_succ_X_mul, Finset.Nat.sum_antidiagonal_succ]

theorem contract_C_tprod (f : Fin n → A →ₗ[k] PowerSeries A) (a : Fin n → A) :
    contract f (C (PiTensorProduct.tprod k a)) = (List.ofFn fun i => f i (a i)).prod := by
  ext N
  rw [contract, extendLinear, coeff_mk, Finset.sum_eq_single (0, N)]
  · simp
  · rintro ⟨i, j⟩ hij hne
    rcases i with _ | i
    · simp_all
    · simp
  · simp

theorem contract_one (f : Fin n → A →ₗ[k] PowerSeries A) :
    contract f 1 = (List.ofFn fun i => f i 1).prod :=
  contract_C_tprod f 1

/-- Contractions whose factors multiply to the same up to constants on both sides. -/
theorem contract_eq_mul_mul {f g : Fin n → A →ₗ[k] PowerSeries A} {b c : PowerSeries A}
    (h : ∀ a : Fin n → A, (List.ofFn fun i => f i (a i)).prod =
      b * (List.ofFn fun i => g i (a i)).prod * c) (u : PowerSeries (⨂[k] _ : Fin n, A)) :
    contract f u = b * contract g u * c :=
  contract_eq f (LinearMap.mulRight k c ∘ₗ LinearMap.mulLeft k b ∘ₗ contractMap g)
    (fun u => by
      change b * contract g (X * u) * c = X * (b * contract g u * c)
      rw [contract_X_mul, ← mul_assoc, (commute_X b).eq]
      simp only [mul_assoc])
    (fun a => by
      rw [h, ← contract_C_tprod]
      rfl) u

variable (Δ : A →ₐ[k] PowerSeries (⨂[k] _ : Fin 2, A)) (ε : A →ₐ[k] k)
  (R : PowerSeries (⨂[k] _ : Fin 2, A))

/-- The quasitriangular Hopf algebras are the quasitriangular quasi-Hopf algebras with
associator `1`. -/
theorem isQuasitriangularHopf_iff_quasi :
    IsQuasitriangularHopf Δ ε R ↔ IsQuasitriangularQuasiHopf Δ ε 1 R := by
  constructor
  · intro h
    obtain ⟨S, hS, h₁, h₂⟩ := h.antipode
    have e : LinearMap.mulRight k (1 : PowerSeries A) = LinearMap.id :=
      LinearMap.ext fun x => mul_one x
    refine ⟨fun x => by simp [h.coassoc], by simp, h.counit_left, h.counit_right, by simp,
      ⟨S, 1, 1, hS, fun x => ?_, fun x => ?_, ?_, ?_⟩, h.isUnit, h.flip_comul_mul,
      by simp [h.comul_first], by simp [h.comul_second]⟩
    · rw [e, LinearMap.id_comp, h₁, Algebra.algebraMap_eq_smul_one]
    · rw [e, LinearMap.id_comp, h₂, Algebra.algebraMap_eq_smul_one]
    · simp [contract_one, List.ofFn_succ, Canon.constSeries, hS.1]
    · simp [contract_one, List.ofFn_succ, Canon.constSeries, hS.1]
  · intro h
    obtain ⟨S, α, β, hS, h₁, h₂, h₃, h₄⟩ := h.antipode
    have hβα : β * α = 1 := by
      simpa [contract_one, List.ofFn_succ, Canon.constSeries, hS.1] using h₃
    have hαβ : α * β = 1 := by
      simpa [contract_one, List.ofFn_succ, Canon.constSeries, hS.1] using h₄
    let T : PowerSeries A ≃ₗ[k] PowerSeries A := S.trans
      { LinearMap.mulRight k α ∘ₗ LinearMap.mulLeft k β with
        invFun := fun u => α * u * β
        left_inv := fun u => by
          change α * (β * u * α) * β = u
          rw [mul_assoc β, ← mul_assoc α, hαβ, one_mul, mul_assoc, hαβ, mul_one]
        right_inv := fun u => by
          change β * (α * u * β) * α = u
          rw [mul_assoc α, ← mul_assoc β, hβα, one_mul, mul_assoc, hβα, mul_one] }
    have hT : ∀ u, T u = β * S u * α := fun u => rfl
    refine ⟨fun x => by simpa using (h.quasi_coassoc x).symm, h.counit_left, h.counit_right,
      ⟨T, ⟨?_, fun x y => ?_, ?_⟩, fun x => ?_, fun x => ?_⟩, h.isUnit, h.flip_comul_mul,
      by simpa using h.hexagon_first, by simpa using h.hexagon_second⟩
    · rw [hT, hS.1, mul_one, hβα]
    · rw [hT, hT, hT, hS.2.1]
      simp only [mul_assoc]
      rw [← mul_assoc α β, hαβ, one_mul]
    · rw [hT, hS.2.2, (commute_X β).eq, mul_assoc, hβα, mul_one]
    · rw [contract_eq_mul_mul (b := β) (c := 1) (g := ![(LinearMap.mulRight k α).comp
        (S.toLinearMap.comp Canon.HAdic.const), Canon.HAdic.const]) (fun a => ?_), h₁,
        mul_one, mul_smul_comm, hβα, Algebra.algebraMap_eq_smul_one]
      simp [List.ofFn_succ, hT, mul_assoc]
    · rw [contract_eq_mul_mul (b := 1) (c := α) (g := ![(LinearMap.mulRight k β).comp
        Canon.HAdic.const, S.toLinearMap.comp Canon.HAdic.const]) (fun a => ?_), h₂,
        one_mul, smul_mul_assoc, hβα, Algebra.algebraMap_eq_smul_one]
      simp [List.ofFn_succ, hT, mul_assoc]

/-- The condition of the proofs holds exactly when the series come from a structure of the official
notion. -/
theorem isQuasitriangularHopf_iff :
    IsQuasitriangularHopf Δ ε R ↔
      ∃ Q : QuasitriangularHopfAlgebra (Ideal.span {(X : k⟦X⟧)}) (FormalSeries A),
        (∀ a, FormalSeries.toPowerSeries (lift (two k A) (Q.comul (FormalSeries.const a))) = Δ a) ∧
        (∀ a, Q.counit (FormalSeries.const a) = C (ε a)) ∧
        FormalSeries.toPowerSeries (lift (two k A) Q.rMatrix.val) = R := by
  rw [isQuasitriangularHopf_iff_quasi,
    QuasitriangularQuasiHopf.isQuasitriangularQuasiHopf_iff]
  constructor
  · rintro ⟨Q, hΔ, hε, hΦ, hR⟩
    refine ⟨⟨Q, Units.ext (QuasitriangularQuasiHopf.three_injective
      (FormalSeries.toPowerSeries.injective (hΦ.trans ?_)))⟩, hΔ, hε, hR⟩
    rw [Units.val_one, Units.val_one, map_one, map_one]
  · rintro ⟨Q, hΔ, hε, hR⟩
    refine ⟨Q.toQuasitriangularQuasiHopfAlgebra, hΔ, hε, ?_, hR⟩
    rw [Q.associator_eq_one, Units.val_one, map_one, map_one, Units.val_one]

end Published3.Links.QuasitriangularHopf
