/-
The quantum theta functions of the standard seed of type A₁.
-/
import Canon.Lemmas.Cluster.Scattering.PrincipalWall
import Canon.Lemmas.Cluster.SeedAOne
import Canon.Lemmas.Links3.Cluster.QuantumRankOne

/-!
# The quantum theta functions of the standard seed of type `A₁`

The standard seed of type `A₁` has one exchangeable and one frozen variable, and its compatibility
matrix satisfies `Λ B = (inclusion)`.

## Main results

* `Published3.ThetaTypeA.exists_isQuantumClusterDiagram`: the seed has a scattering diagram.
* `Published3.ThetaTypeA.add_sq_eq`: the square of the mutated cluster variable.
* `Published3.ThetaTypeA.quantumTheta_one`, `quantumTheta_two`, `quantumTheta_behind`: theta
  functions of the points `(-1, 0)` and `(-2, 0)`.
-/

open Cluster TorusModel Matrix

namespace Published3.ThetaTypeA

variable {k : Type*} [CommRing k] [IsDomain k] {v : kˣ}

/-- There is one exchangeable index. -/
theorem eq_zero (j : ({0} : Finset (Fin 2))) : j = ⟨0, Finset.mem_singleton_self 0⟩ :=
  Subtype.ext (Finset.mem_singleton.1 j.2)

/-- The compatibility of the matrices of the seed. -/
theorem mul_apply (v : kˣ) (i : Fin 2) (j : ({0} : Finset (Fin 2))) :
    ((seedA₁ v).Λ * (seedA₁ v).B) i j = if i = j then ((1 : ℕ) : ℤ) else 0 := by
  rw [seedA₁_Λ, seedA₁_B]
  revert i j
  decide

/-- The seed has a quantum scattering diagram for every parameter. -/
theorem exists_isQuantumClusterDiagram (v q : kˣ) :
    ∃ 𝔇 : ScatteringDiagram (seedA₁ v).B k, 𝔇.IsQuantumClusterDiagram q := by
  have hinj : Function.Injective (seedA₁ v).B.mulVec := fun x y h => funext fun j => by
    rw [Subsingleton.elim j default]
    simpa [seedA₁_B, Matrix.mulVec, dotProduct] using congrFun h 1
  obtain ⟨𝔇, -, h, -, -⟩ :=
    QuantumRankOne.exists_isQuantumClusterDiagram (k := k) eq_zero rfl hinj q
  exact ⟨𝔇, h⟩

/-- The square of the mutated cluster variable: its two middle terms differ by `v ^ 2`. -/
theorem add_sq_eq (v : kˣ) : ((seedA₁ v).M ![-1, 0] + (seedA₁ v).M ![-1, 1]) ^ 2 =
    Finsupp.linearCombination k (seedA₁ v).M (Finsupp.single ![-2, 0] 1 +
      Finsupp.single ![-2, 1] (((v⁻¹ : kˣ) : k) + v) + Finsupp.single ![-2, 2] 1) := by
  have e : (![-1, 0] ⬝ᵥ (seedA₁ v).Λ *ᵥ ![-1, 0] = 0 ∧
      ![-1, 0] ⬝ᵥ (seedA₁ v).Λ *ᵥ ![-1, 1] = -1) ∧
      ![-1, 1] ⬝ᵥ (seedA₁ v).Λ *ᵥ ![-1, 0] = 1 ∧
      ![-1, 1] ⬝ᵥ (seedA₁ v).Λ *ᵥ ![-1, 1] = 0 := by
    rw [seedA₁_Λ]
    decide
  rw [sq, add_mul, mul_add, mul_add, QuantumSeed.M_mul, QuantumSeed.M_mul, QuantumSeed.M_mul,
    QuantumSeed.M_mul, e.1.1, e.1.2, e.2.1, e.2.2]
  simp [Units.smul_def]
  abel

variable {𝔇 : ScatteringDiagram (seedA₁ v).B k} {q : kˣ} (h : 𝔇.IsQuantumClusterDiagram q)
  {Q : Fin 2 → ℝ} (hQ : LinearIndependent ℚ Q)

include h hQ

/-- The theta function of `(-1, 0)` on the positive side of the wall. -/
theorem quantumTheta_one (hQ0 : 0 < Q 0) : 𝔇.quantumTheta q Q ![-1, 0] =
    (Finsupp.single ![-1, 0] 1 + Finsupp.single ![-1, 1] 1 : (Fin 2 → ℤ) →₀ k) := by
  rw [QuantumRankOne.quantumTheta_of_eq_neg_one eq_zero h (.of_linearIndependent hQ) rfl hQ0,
    show (![-1, 0] + fun i => (seedA₁ v).B i ⟨0, _⟩ : Fin 2 → ℤ) = ![-1, 1] by
      rw [seedA₁_B]; decide]

/-- The theta function of `(-2, 0)` on the positive side of the wall. -/
theorem quantumTheta_two (hQ0 : 0 < Q 0) : 𝔇.quantumTheta q Q ![-2, 0] =
    (Finsupp.single ![-2, 0] 1 + Finsupp.single ![-2, 1] (((q⁻¹ : kˣ) : k) + q) +
      Finsupp.single ![-2, 2] 1 : (Fin 2 → ℤ) →₀ k) := by
  rw [QuantumRankOne.quantumTheta_of_eq_neg_two eq_zero h (.of_linearIndependent hQ) rfl hQ0,
    show (![-2, 0] + fun i => (seedA₁ v).B i ⟨0, _⟩ : Fin 2 → ℤ) = ![-2, 1] by
      rw [seedA₁_B]; decide,
    show (![-2, 0] + 2 • fun i => (seedA₁ v).B i ⟨0, _⟩ : Fin 2 → ℤ) = ![-2, 2] by
      rw [seedA₁_B]; decide]

/-- The theta function of `(-1, 0)` on the negative side of the wall. -/
theorem quantumTheta_behind (hQ0 : Q 0 < 0) :
    𝔇.quantumTheta q Q ![-1, 0] = (Finsupp.single ![-1, 0] 1 : (Fin 2 → ℤ) →₀ k) :=
  QuantumRankOne.quantumTheta_of_nonneg eq_zero h (.of_linearIndependent hQ) (by simpa using hQ0.le)

end Published3.ThetaTypeA
