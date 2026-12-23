import Canon.Quantum.QubitSpace
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Approximating the operators on qubits

Operators on a Hilbert space `H` approximate the operators on `m` qubits through an isometry of the
space of the qubits into `H`.  Commuting operators cannot do so when `m ≠ 0`; operators that are
dense in the unitary group of `H` up to phases can, when `H` is large enough.
-/

namespace Published3.Anyon

open Quantum

/-- On `m + 1` qubits the bit flip and the sign of the first qubit are unitary operators that
anticommute. -/
theorem exists_anticommute (m : ℕ) :
    ∃ U W : QubitSpace (Fin (m + 1)) ≃ₗᵢ[ℂ] QubitSpace (Fin (m + 1)),
      ∀ x, U (W x) = -W (U x) := by
  let e : Fin (m + 1) → ZMod 2 := Pi.single 0 1
  refine ⟨LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.addRight e),
    LinearIsometryEquiv.piLpCongrRight 2 fun s : Fin (m + 1) → ZMod 2 =>
      if s 0 = 0 then LinearIsometryEquiv.refl ℂ ℂ else LinearIsometryEquiv.neg ℂ, fun x => ?_⟩
  ext s
  change (if (s + -e) 0 = 0 then LinearIsometryEquiv.refl ℂ ℂ else LinearIsometryEquiv.neg ℂ)
      (x (s + -e)) =
    -(if s 0 = 0 then LinearIsometryEquiv.refl ℂ ℂ else LinearIsometryEquiv.neg ℂ) (x (s + -e))
  have he : e 0 = 1 := Pi.single_eq_same 0 1
  have h : (s + -e) 0 = s 0 + 1 := by
    rw [Pi.add_apply, Pi.neg_apply, he, CharTwo.neg_eq]
  rw [h]
  obtain h0 | h0 : s 0 = 0 ∨ s 0 = 1 := by
    generalize s 0 = a
    revert a
    decide
  · rw [h0, if_neg (by decide), if_pos rfl]
    rfl
  · rw [h0, if_pos (by decide), if_neg (by decide)]
    exact (neg_neg _).symm

/-- Two commuting isometries `A` and `B` of `H` do not approximate two anticommuting operators `U`
and `W` through an isometry `V` to the precision `1 / 4`, up to phases. -/
theorem not_commute_of_approx {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [Nontrivial E] [NormedAddCommGroup H] [InnerProductSpace ℂ H] {U W : E ≃ₗᵢ[ℂ] E}
    (hUW : ∀ x, U (W x) = -W (U x)) {A B : H ≃ₗᵢ[ℂ] H} {V : E →ₗᵢ[ℂ] H} {a b : ℂ} (ha : ‖a‖ = 1)
    (hb : ‖b‖ = 1) (hA : ∀ x, ‖A (V x) - a • V (U x)‖ ≤ 1 / 4 * ‖x‖)
    (hB : ∀ x, ‖B (V x) - b • V (W x)‖ ≤ 1 / 4 * ‖x‖) : ¬ Commute A B := by
  intro h
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h1 : ‖A (B (V x)) - (b * a) • V (U (W x))‖ ≤ 1 / 2 * ‖x‖ := by
    have e1 : A (B (V x)) - (b * a) • V (U (W x)) =
        A (B (V x) - b • V (W x)) + b • (A (V (W x)) - a • V (U (W x))) := by
      rw [map_sub, map_smul, smul_sub, smul_smul]
      abel
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map, norm_smul, hb, one_mul]
    have := hA (W x)
    rw [LinearIsometryEquiv.norm_map] at this
    linarith [hB x]
  have h2 : ‖B (A (V x)) - (a * b) • V (W (U x))‖ ≤ 1 / 2 * ‖x‖ := by
    have e1 : B (A (V x)) - (a * b) • V (W (U x)) =
        B (A (V x) - a • V (U x)) + a • (B (V (U x)) - b • V (W (U x))) := by
      rw [map_sub, map_smul, smul_sub, smul_smul]
      abel
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map, norm_smul, ha, one_mul]
    have := hB (U x)
    rw [LinearIsometryEquiv.norm_map] at this
    linarith [hA x]
  have h3 : A (B (V x)) = B (A (V x)) := LinearIsometryEquiv.congr_fun h.eq (V x)
  have h4 : (2 * (a * b)) • V (W (U x)) =
      (A (B (V x)) - (b * a) • V (U (W x))) - (B (A (V x)) - (a * b) • V (W (U x))) := by
    rw [h3, hUW, map_neg, smul_neg, mul_comm b a, two_mul, add_smul]
    abel
  have h5 := norm_sub_le (A (B (V x)) - (b * a) • V (U (W x)))
    (B (A (V x)) - (a * b) • V (W (U x)))
  rw [← h4, norm_smul, norm_mul, norm_mul, ha, hb, LinearIsometry.norm_map,
    LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map] at h5
  norm_num at h5
  linarith

/-- Commuting operators do not approximate all operators on `m + 1` qubits. -/
theorem not_forall_approx_of_commute {G H : Type*} [Group G] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (ρ : G →* (H ≃ₗᵢ[ℂ] H)) (hρ : ∀ g g', Commute (ρ g) (ρ g')) {m : ℕ}
    (hm : m ≠ 0) (V : QubitSpace (Fin m) →ₗᵢ[ℂ] H) :
    ¬ ∀ U : QubitSpace (Fin m) ≃ₗᵢ[ℂ] QubitSpace (Fin m), ∀ ε > (0 : ℝ),
      ∃ (g : G) (z : ℂ), ‖z‖ = 1 ∧ ∀ x, ‖ρ g (V x) - z • V (U x)‖ ≤ ε * ‖x‖ := by
  intro h
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  obtain ⟨U, W, hUW⟩ := exists_anticommute m
  obtain ⟨g, a, ha, hA⟩ := h U (1 / 4) (by norm_num)
  obtain ⟨g', b, hb, hB⟩ := h W (1 / 4) (by norm_num)
  exact not_commute_of_approx hUW ha hb hA hB (hρ g g')

/-- A Hilbert space of finite dimension embeds isometrically in every Hilbert space of at least that
dimension. -/
theorem exists_linearIsometry {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (h : Module.finrank ℂ E ≤ Module.finrank ℂ H) : Nonempty (E →ₗᵢ[ℂ] H) := by
  let b := stdOrthonormalBasis ℂ E
  let c := stdOrthonormalBasis ℂ H
  refine ⟨(b.toBasis.constr ℂ fun i => c (Fin.castLE h i)).isometryOfOrthonormal (v := b.toBasis)
    ?_ ?_⟩
  · rw [b.coe_toBasis]
    exact b.orthonormal
  · have e : (b.toBasis.constr ℂ fun i => c (Fin.castLE h i)) ∘ b.toBasis =
        c ∘ Fin.castLE h := by
      ext i
      exact b.toBasis.constr_basis ℂ _ i
    rw [e]
    exact c.orthonormal.comp _ (Fin.castLE_injective h)

/-- A unitary operator of a line is a phase. -/
theorem exists_phase {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (h : Module.finrank ℂ E = 1) (U : E ≃ₗᵢ[ℂ] E) : ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ x, z • U x = x := by
  obtain ⟨c, hc, -⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one h
    U.toLinearEquiv.toLinearMap
  have hU (x : E) : U x = c • x := LinearMap.congr_fun hc x
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℂ) (by rw [h]; exact one_pos)
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have h1 : ‖c‖ = 1 := by
    have h2 := U.norm_map x
    rw [hU, norm_smul] at h2
    exact mul_right_cancel₀ (norm_ne_zero_iff.2 hx) (h2.trans (one_mul _).symm)
  have hc0 : c ≠ 0 := norm_ne_zero_iff.1 (by rw [h1]; exact one_ne_zero)
  exact ⟨c⁻¹, by rw [norm_inv, h1, inv_one], fun x => by
    rw [hU, smul_smul, inv_mul_cancel₀ hc0, one_smul]⟩

/-- Every representation on a non-zero space approximates the operators of the line of no qubits, up
to phases. -/
theorem exists_approx_zero {G H : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Nontrivial H] (ρ : G →* (H ≃ₗᵢ[ℂ] H)) : ∃ V : QubitSpace (Fin 0) →ₗᵢ[ℂ] H,
      ∀ U : QubitSpace (Fin 0) ≃ₗᵢ[ℂ] QubitSpace (Fin 0), ∀ ε > (0 : ℝ),
        ∃ (g : G) (z : ℂ), ‖z‖ = 1 ∧ ∀ x, ‖ρ g (V x) - z • V (U x)‖ ≤ ε * ‖x‖ := by
  obtain ⟨w, hw⟩ := exists_ne (0 : H)
  have h1 : Module.finrank ℂ (QubitSpace (Fin 0)) = 1 := by
    rw [finrank_euclideanSpace, Fintype.card_unique]
  obtain ⟨V⟩ := exists_linearIsometry (E := QubitSpace (Fin 0)) (H := Submodule.span ℂ {w})
    (by rw [h1, finrank_span_singleton hw])
  refine ⟨(Submodule.span ℂ {w}).subtypeₗᵢ.comp V, fun U ε hε => ?_⟩
  obtain ⟨z, hz, hU⟩ := exists_phase h1 U
  refine ⟨1, z, hz, fun x => ?_⟩
  rw [map_one, ← map_smul, hU, LinearIsometryEquiv.coe_one, id_eq, sub_self, norm_zero]
  positivity

/-- A unitary operator of a subspace, given by an isometry `V` into `H`, extends to `H`. -/
theorem exists_extend {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] (V : E →ₗᵢ[ℂ] H)
    (U : E ≃ₗᵢ[ℂ] E) : ∃ W : H ≃ₗᵢ[ℂ] H, ∀ x, W (V x) = V (U x) := by
  let L : LinearMap.range V.toLinearMap →ₗᵢ[ℂ] H :=
    (V.comp U.toLinearIsometry).comp V.equivRange.symm.toLinearIsometry
  refine ⟨L.extend.toLinearIsometryEquiv rfl, fun x => ?_⟩
  have h := L.extend_apply (V.equivRange x)
  exact h.trans (congrArg (fun y => V (U y)) (V.equivRange.symm_apply_apply x))

end Published3.Anyon
