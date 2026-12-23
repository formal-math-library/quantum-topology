import Canon.Lemmas.Cluster.Adjacent
import Canon.Lemmas.QuantumTorus.Pentagon

/-!
# Mutations of quantum seeds as conjugations

Let the toric frame of a quantum seed be `M α = Θ (E (G α))`, for a family `E` that multiplies like
the generators of a quantum torus, an isometry `G` and an automorphism `Θ`.  If an automorphism `τ`
sends one monomial of an exchange relation to the exchange binomial, and fixes the monomials that
do not involve the exchanged variable, then the mutated frame is `M' α = Θ (τ (E (G (m α))))`, for
the linear map `m` that replaces the basis vector of the variable by the exponent of this monomial.

## Main results

* `FurtherTheorems.QuantumDouble.mutate_form_eq`: the form of the mutated seed.
* `FurtherTheorems.QuantumDouble.mutate_M_eq`: the frame of the mutated seed.
-/

namespace FurtherTheorems.QuantumDouble

open Cluster Cluster.QuantumSeed Skein

variable {K : Type*} [CommRing K] {v : Kˣ} {F : Type*} [DivisionRing F] [Algebra K F]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι}

/-- The linear map of `ℤ ^ ι` that sends the basis vector of `i` to `e` and fixes the other basis
vectors. -/
def replaceBasis (i : ι) (e : ι → ℤ) : (ι → ℤ) →+ (ι → ℤ) where
  toFun α := Function.update α i 0 + α i • e
  map_zero' := by simp
  map_add' α β := by
    ext j
    rcases eq_or_ne j i with rfl | hj <;> simp [*] <;> ring

omit [Fintype ι] in
/-- The values of the replacement. -/
theorem replaceBasis_apply (i : ι) (e α : ι → ℤ) :
    replaceBasis (i : ι) e α = Function.update α i 0 + α i • e := rfl

/-- The form of a mutated seed is the old form after the replacement of the basis vector by either
exponent vector of the exchange relation. -/
theorem mutate_form_eq (S : QuantumSeed v F ex) (i : ex) {e : ι → ℤ}
    (he : e = S.ePlus i ∨ e = S.eMinus i) (α β : ι → ℤ) :
    (S.mutate i).form α β = S.form (replaceBasis (i : ι) e α) (replaceBasis (i : ι) e β) := by
  rw [(S.isMutation_mutate i).form_eq]
  rcases he with rfl | rfl
  · rfl
  · obtain ⟨D, -, hD⟩ := S.exists_form_col
    have h : ∀ α, replaceBasis (i : ι) (S.eMinus i) α = S.mutE i α - α i • S.col i := fun α => by
      rw [replaceBasis_apply, mutE, ← S.ePlus_sub_eMinus, smul_sub]
      abel
    rw [h, h]
    simp only [S.form_sub_left, S.form_sub_right, S.form_smul_left, S.form_smul_right, S.form_self,
      S.form_skew (S.col i), hD, S.mutE_apply_self]
    ring

/-- **The frame of a mutated seed as a conjugate.** -/
theorem mutate_M_eq (S : QuantumSeed v F ex) (i : ex) {L : Type*} [AddCommGroup L]
    {ω : L →+ L →+ ℤ} (hω : ∀ x, ω x x = 0) {E : L → F} (hE : IsTwisted v ω E) {G : (ι → ℤ) →+ L}
    (hG : ∀ α β, S.form α β = ω (G α) (G β)) {Θ τ : F ≃ₐ[K] F} (hM : ∀ α, S.M α = Θ (E (G α)))
    {e e' : ι → ℤ} (he : e = S.ePlus i ∧ e' = S.eMinus i ∨ e = S.eMinus i ∧ e' = S.ePlus i)
    (h0 : ∀ α : ι → ℤ, α i = 0 → τ (E (G α)) = E (G α)) (h1 : τ (E (G e)) = E (G e) + E (G e'))
    (α : ι → ℤ) : (S.mutate i).M α = Θ (τ (E (G (replaceBasis (i : ι) e α)))) := by
  have hu : Function.update α (i : ι) 0 i = 0 := Function.update_self ..
  have hexch : S.exch i = Θ (τ (E (G e))) := by
    rw [h1, map_add, ← hM, ← hM]
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact add_comm ..
  have hform : S.form (Function.update α (i : ι) 0) (S.ePlus i) =
      ω (G (Function.update α (i : ι) 0)) (G e) := by
    rw [← hG]
    rcases he with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · rfl
    · rw [S.form_skew, S.form_ePlus_eq_form_eMinus i hu, ← S.form_skew]
  rw [S.mutate_M, mutM, replaceBasis_apply, map_add, map_zsmul, hE.map_add, ← hE.zpow hω, map_smul,
    map_smul, map_mul, map_mul, h0 _ hu, ← hM, map_zpow₀, map_zpow₀, ← hexch, hform, map_zsmul,
    smul_eq_mul]
  rfl

end FurtherTheorems.QuantumDouble
