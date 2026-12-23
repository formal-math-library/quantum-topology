/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ConjugationTwisting
import Canon.Lemmas.Lie.CompactStrata.Exists
import Canon.Lemmas.Lie.CompactStrata.Surjective
import Canon.Lemmas.Lie.MatrixGroup.CompactFormExists

/-!
# Frames in unitary groups

Every basis of Chevalley generators of a complex semisimple Lie algebra is that of a frame of a
simply connected compact group of unitary matrices.

## Main results

* `LieStrata.IsCompactFrame.exists_unitary`: a frame is conjugate to one in a unitary group.
* `LieStrata.exists_isCompactFrame_unitary`: the frame of a basis.
-/

open NormedSpace Module LieAlgebra Matrix KTheory
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LieStrata

variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [LieRing L] [LieAlgebra ℂ L] [IsKilling ℂ L]
  [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}

omit [DecidableEq ι] in
/-- A frame of a simply connected compact group is conjugate to that of a group of unitary
matrices. -/
theorem IsCompactFrame.exists_unitary {n : Type*} [Fintype n] [DecidableEq n]
    {G : Submonoid (Matrix n n ℂ)} {φ : L →ₗ[ℂ] Matrix n n ℂ} {b : LieAlgebra.Basis ι H}
    {τ : L →ₛₗ[starRingEnd ℂ] L} (hF : IsCompactFrame G φ b τ) :
    ∃ (K : Subgroup (unitaryGroup n ℂ)) (ψ : L →ₗ[ℂ] Matrix n n ℂ),
      IsCompactFrame (matrixSubmonoid K) ψ b τ := by
  have hG := hF.isCompactForm
  obtain ⟨P, Q, hPQ, hQP, hskew⟩ := exists_skewHermitian_conj hG
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℝ _
  let u : (Matrix n n ℂ)ˣ := ⟨P, Q, hPQ, hQP⟩
  have hexp : ∀ (t : ℝ) (X : Matrix n n ℂ), exp (t • (P * X * Q)) = P * exp (t • X) * Q :=
    fun t X => by
      rw [show t • (P * X * Q) = P * (t • X) * Q by rw [mul_smul_comm, smul_mul_assoc]]
      exact NormedSpace.exp_units_conj u (t • X)
  have hunit : ∀ g ∈ G, P * g * Q ∈ unitaryGroup n ℂ := fun g hg => by
    obtain ⟨x, hx, rfl⟩ := hF.exists_exp_eq hg
    have h := exp_mem_unitary_of_mem_skewAdjoint (x := P * φ x * Q)
      (hskew _ ((hF.mem_lieAlgebra _).2 ⟨x, hx, rfl⟩))
    have h1 := hexp 1 (φ x)
    rw [one_smul, one_smul] at h1
    rwa [← h1]
  have hQ : ∀ X, Q * (P * X * Q) * P = X := fun X => by
    rw [← mul_assoc, ← mul_assoc, hQP, one_mul, mul_assoc, hQP, mul_one]
  have hP : ∀ X, P * (Q * X * P) * Q = X := fun X => by
    rw [← mul_assoc, ← mul_assoc, hPQ, one_mul, mul_assoc, hPQ, mul_one]
  have hmul : ∀ X Y, Q * (X * Y) * P = (Q * X * P) * (Q * Y * P) := fun X Y => by
    simp only [mul_assoc]
    rw [← mul_assoc P Q, hPQ, one_mul]
  let K : Subgroup (unitaryGroup n ℂ) :=
    { carrier := {v | Q * (v : Matrix n n ℂ) * P ∈ G}
      one_mem' := by
        show Q * (1 : Matrix n n ℂ) * P ∈ G
        rw [mul_one, hQP]
        exact one_mem G
      mul_mem' := fun {v w} hv hw => by
        show Q * ((v : Matrix n n ℂ) * w) * P ∈ G
        rw [hmul]
        exact mul_mem hv hw
      inv_mem' := fun {v} hv => by
        show Q * ((v⁻¹ : unitaryGroup n ℂ) : Matrix n n ℂ) * P ∈ G
        obtain ⟨h, hh, h1⟩ := hG.exists_inv _ hv
        have h2 : (Q * ((v⁻¹ : unitaryGroup n ℂ) : Matrix n n ℂ) * P) * (Q * v * P) = 1 := by
          rw [← hmul]
          show Q * (((v⁻¹ * v : unitaryGroup n ℂ)) : Matrix n n ℂ) * P = 1
          rw [inv_mul_cancel]
          show Q * (1 : Matrix n n ℂ) * P = 1
          rw [mul_one, hQP]
        rwa [left_inv_eq_right_inv h2 h1] }
  have hK : ∀ X, X ∈ matrixSubmonoid K ↔ Q * X * P ∈ G := fun X => by
    refine ⟨?_, fun h => ⟨⟨X, ?_⟩, h, rfl⟩⟩
    · rintro ⟨v, hv, rfl⟩
      exact hv
    · have := hunit _ h
      rwa [hP] at this
  have hlie : ∀ X, X ∈ Gauge.lieAlgebra (matrixSubmonoid K) ↔ Q * X * P ∈ Gauge.lieAlgebra G :=
    fun X => forall_congr' fun t => by
      rw [hK]
      have := hexp t (Q * X * P)
      rw [hP] at this
      rw [this, hQ]
  let ψ : L →ₗ[ℂ] Matrix n n ℂ := (LinearMap.mulRight ℂ Q).comp ((LinearMap.mulLeft ℂ P).comp φ)
  have hψ : ∀ x, ψ x = P * φ x * Q := fun _ => rfl
  have hψφ : ∀ x, Q * ψ x * P = φ x := fun x => hQ _
  let e : matrixSubmonoid K ≃ₜ G :=
    { toFun := fun X => ⟨Q * X * P, (hK _).1 X.2⟩
      invFun := fun X => ⟨P * X * Q, (hK _).2 (by rw [hQ]; exact X.2)⟩
      left_inv := fun X => Subtype.ext (hP _)
      right_inv := fun X => Subtype.ext (hQ _)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hGs := hG.simplyConnectedSpace
  refine ⟨K, ψ, ⟨⟨fun X hX => ?_, ?_, e.toHomotopyEquiv.simplyConnectedSpace, fun x y => ?_,
    fun x y h => ?_, ?_⟩, hF.conj_lie, hF.conj_conj, hF.conj_h, hF.conj_e, hF.conj_f,
    fun X => ?_⟩⟩
  · obtain ⟨v, -, rfl⟩ := hX
    exact IsUnit.of_mul_eq_one _ (mem_unitaryGroup_iff.1 v.2)
  · have himg : (matrixSubmonoid K : Set (Matrix n n ℂ)) = (fun X => P * X * Q) '' G :=
      Set.ext fun X => ⟨fun h => ⟨_, (hK X).1 h, hP X⟩, by
        rintro ⟨Y, hY, rfl⟩
        exact (hK _).2 (by rwa [hQ])⟩
    rw [himg]
    exact hG.isCompact.image (by fun_prop)
  · rw [hψ, hψ, hψ, hG.map_lie, mul_sub, sub_mul]
    simp only [mul_assoc]
    rw [← mul_assoc Q P, hQP, one_mul, ← mul_assoc Q P, hQP, one_mul]
  · exact hG.injective (by rw [← hψφ x, h, hψφ])
  · refine le_antisymm ?_ (Submodule.span_le.2 fun X hX => ?_)
    · rintro _ ⟨x, rfl⟩
      have hx : φ x ∈ Submodule.span ℂ (Gauge.lieAlgebra G) :=
        hG.range_eq ▸ LinearMap.mem_range_self φ x
      have h := Submodule.mem_map_of_mem
        (f := (LinearMap.mulRight ℂ Q).comp (LinearMap.mulLeft ℂ P)) hx
      rw [Submodule.map_span] at h
      refine Submodule.span_mono ?_ h
      rintro _ ⟨X, hX, rfl⟩
      exact (hlie _).2 (by
        show Q * (P * X * Q) * P ∈ _
        rwa [hQ])
    · obtain ⟨x, -, hx⟩ := (hF.mem_lieAlgebra _).1 ((hlie X).1 hX)
      exact ⟨x, by rw [hψ, hx, hP]⟩
  · rw [hlie, hF.mem_lieAlgebra]
    exact exists_congr fun x => and_congr_right fun _ =>
      ⟨fun h => by rw [hψ, h, hP], fun h => by rw [← h, hψφ]⟩

/-- **The frame of a basis.** -/
theorem exists_isCompactFrame_unitary (b : LieAlgebra.Basis ι H) :
    ∃ (N : ℕ) (G : Subgroup (unitaryGroup (Fin N) ℂ)) (φ : L →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ)
      (τ : L →ₛₗ[starRingEnd ℂ] L), IsCompactFrame (matrixSubmonoid G) φ b τ := by
  obtain ⟨τ, hlie, hinv, hτh, hτe, hτf⟩ := b.exists_compactConjugation
  obtain ⟨N, G, φ, hG, hmem⟩ :=
    IsKilling.exists_isSimplyConnectedCompactForm_of_basis b τ hlie hinv hτh hτe hτf
  obtain ⟨K, ψ, h⟩ := IsCompactFrame.exists_unitary (b := b) (τ := τ)
    ⟨hG, hlie, hinv, hτh, hτe, hτf, hmem⟩
  exact ⟨N, K, ψ, τ, h⟩

end LieStrata
