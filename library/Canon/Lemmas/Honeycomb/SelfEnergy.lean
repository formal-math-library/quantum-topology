import Canon.Lemmas.Honeycomb.LowOrders
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The Dyson equation for the self-energy of the honeycomb model

Let `Υ` be an isometry of a Hilbert space `F` into a Hilbert space `K` whose range consists of
eigenvectors of an operator `H₀` for the eigenvalue `E₀`, and let `G` invert `E - H₀` on the
orthogonal complement of the range of `Υ` and vanish on the range. For a perturbation `V` and an
inverse `R` of `1 - G V`, the wave operator `R Υ` satisfies the Dyson equation
`(E - H₀ - V) R Υ = Υ (E - E₀ - Σ)` with the self-energy `Σ = Υ† V R Υ`. Hence the compression
`Υ† (E - H₀ - V)⁻¹ Υ` of the resolvent is the inverse of `E - E₀ - Σ`, and `E` is an eigenvalue of
`H₀ + V` if `E - E₀ - Σ` has a kernel. For `‖G V‖ < 1` the inverse `R` is the geometric series and
`Σ` is the series `Υ† (V + V G V + V G V G V + ⋯) Υ`.

For the honeycomb model with `J_z ≠ 0` the range of the embedding `Υ` is spanned by the basis
vectors with the ground state energy of the main part `H₀`, so `Υ Υ†` is the projection onto the
ground states of `H₀`, and `Υ† G₀′(E) = 0`.
-/

namespace Honeycomb

open ContinuousLinearMap

variable {F K : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The Dyson equation: `(E - H₀ - V) R Υ = Υ (E - E₀ - Υ† V R Υ)` for an inverse `R` of
`1 - G V`. -/
theorem dyson_comp {Υ : F →L[ℂ] K} {H₀ V G R : K →L[ℂ] K} {E E₀ : ℂ}
    (hH₀ : H₀.comp Υ = E₀ • Υ) (hG : (E • 1 - H₀) * G = 1 - Υ.comp (adjoint Υ))
    (hR : (1 - G * V) * R = 1) :
    (E • 1 - (H₀ + V)).comp (R.comp Υ) =
      Υ.comp ((E - E₀) • 1 - (adjoint Υ).comp ((V * R).comp Υ)) := by
  refine ContinuousLinearMap.ext fun v => ?_
  have hw : Υ v + G (V (R (Υ v))) = R (Υ v) := by
    have h := DFunLike.congr_fun hR (Υ v)
    simp only [mul_apply_eq_comp, _root_.sub_apply, one_apply_eq_self] at h
    exact (sub_eq_iff_eq_add.mp h).symm
  have h1 : E • G (V (R (Υ v))) - H₀ (G (V (R (Υ v)))) =
      V (R (Υ v)) - Υ (adjoint Υ (V (R (Υ v)))) := by
    have h := DFunLike.congr_fun hG (V (R (Υ v)))
    simpa only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply,
      _root_.sub_apply, _root_.smul_apply,
      one_apply_eq_self] using h
  have h2 : H₀ (Υ v) = E₀ • Υ v := by
    have h := DFunLike.congr_fun hH₀ v
    simpa only [ContinuousLinearMap.comp_apply, _root_.smul_apply] using h
  have key : E • R (Υ v) - H₀ (R (Υ v)) =
      (E • Υ v - H₀ (Υ v)) + (E • G (V (R (Υ v))) - H₀ (G (V (R (Υ v))))) := by
    have h : E • R (Υ v) - H₀ (R (Υ v)) =
        E • (Υ v + G (V (R (Υ v)))) - H₀ (Υ v + G (V (R (Υ v)))) := by rw [hw]
    rw [h, smul_add, map_add]
    abel
  simp only [ContinuousLinearMap.comp_apply, _root_.sub_apply,
    _root_.add_apply, _root_.smul_apply, one_apply_eq_self,
    mul_apply_eq_comp, map_sub, map_smul]
  rw [← sub_sub, key, h1, h2, sub_smul]
  abel

/-- The wave operator `R Υ` restricts to the identity on the range of `Υ`: `Υ† R Υ = 1`. -/
theorem adjoint_comp_waveOperator {Υ : F →L[ℂ] K} {V G R : K →L[ℂ] K}
    (hΥ : (adjoint Υ).comp Υ = 1) (hΥG : (adjoint Υ).comp G = 0)
    (hR : (1 - G * V) * R = 1) :
    (adjoint Υ).comp (R.comp Υ) = 1 := by
  refine ContinuousLinearMap.ext fun v => ?_
  have hw : Υ v + G (V (R (Υ v))) = R (Υ v) := by
    have h := DFunLike.congr_fun hR (Υ v)
    simp only [mul_apply_eq_comp, _root_.sub_apply, one_apply_eq_self] at h
    exact (sub_eq_iff_eq_add.mp h).symm
  have h1 : adjoint Υ (Υ v) = v := by
    have h := DFunLike.congr_fun hΥ v
    simpa only [ContinuousLinearMap.comp_apply, one_apply_eq_self] using h
  have h2 : adjoint Υ (G (V (R (Υ v)))) = 0 := by
    have h := DFunLike.congr_fun hΥG (V (R (Υ v)))
    simpa only [ContinuousLinearMap.comp_apply, _root_.zero_apply] using h
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← hw, map_add, h1, h2,
    add_zero, one_apply_eq_self]

/-- The compression `Υ† S Υ` of a resolvent `S` of `H₀ + V` at `E` is a left inverse of
`E - E₀ - Σ`, where `Σ = Υ† V R Υ` is the self-energy. -/
theorem adjoint_resolvent_mul_sub_selfEnergy {Υ : F →L[ℂ] K} {H₀ V G R S : K →L[ℂ] K} {E E₀ : ℂ}
    (hΥ : (adjoint Υ).comp Υ = 1) (hH₀ : H₀.comp Υ = E₀ • Υ)
    (hG : (E • 1 - H₀) * G = 1 - Υ.comp (adjoint Υ)) (hΥG : (adjoint Υ).comp G = 0)
    (hR : (1 - G * V) * R = 1) (hS : S * (E • 1 - (H₀ + V)) = 1) :
    (adjoint Υ).comp (S.comp Υ) * ((E - E₀) • 1 - (adjoint Υ).comp ((V * R).comp Υ)) = 1 := by
  have h1 := dyson_comp hH₀ hG hR
  have h2 := adjoint_comp_waveOperator hΥ hΥG hR
  have h3 : S.comp ((E • 1 - (H₀ + V)).comp (R.comp Υ)) = R.comp Υ := by
    rw [← ContinuousLinearMap.comp_assoc]
    change (S * (E • 1 - (H₀ + V))).comp (R.comp Υ) = R.comp Υ
    rw [hS]
    exact ContinuousLinearMap.id_comp _
  rw [h1] at h3
  change ((adjoint Υ).comp (S.comp Υ)).comp
    ((E - E₀) • 1 - (adjoint Υ).comp ((V * R).comp Υ)) = 1
  rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, h3, h2]

/-- A vector in the kernel of `E - E₀ - Σ` gives an eigenvector of `H₀ + V` for the eigenvalue
`E`: the wave operator `R Υ` maps it to a vector `ψ` with `(H₀ + V) ψ = E ψ` and `Υ† ψ` the given
vector. -/
theorem waveOperator_apply_of_sub_selfEnergy_apply_eq_zero {Υ : F →L[ℂ] K}
    {H₀ V G R : K →L[ℂ] K} {E E₀ : ℂ} (hΥ : (adjoint Υ).comp Υ = 1) (hH₀ : H₀.comp Υ = E₀ • Υ)
    (hG : (E • 1 - H₀) * G = 1 - Υ.comp (adjoint Υ)) (hΥG : (adjoint Υ).comp G = 0)
    (hR : (1 - G * V) * R = 1) {φ : F}
    (hφ : ((E - E₀) • (1 : F →L[ℂ] F) - (adjoint Υ).comp ((V * R).comp Υ)) φ = 0) :
    (H₀ + V) (R (Υ φ)) = E • R (Υ φ) ∧ adjoint Υ (R (Υ φ)) = φ := by
  have h1 := DFunLike.congr_fun (dyson_comp hH₀ hG hR) φ
  have h2 := DFunLike.congr_fun (adjoint_comp_waveOperator hΥ hΥG hR) φ
  rw [ContinuousLinearMap.comp_apply (g := Υ), hφ, map_zero] at h1
  simp only [ContinuousLinearMap.comp_apply, _root_.sub_apply,
    _root_.smul_apply, one_apply_eq_self,
    _root_.add_apply] at h1 h2
  exact ⟨(sub_eq_zero.mp h1).symm, h2⟩

/-- For `‖X‖ < 1` the compression `Υ† V (1 + X + X² + ⋯) Υ` is the sum of the series of the
compressions `Υ† V Xⁿ Υ`. -/
theorem adjoint_comp_mul_tsum_pow_comp (Υ : F →L[ℂ] K) (V : K →L[ℂ] K) {X : K →L[ℂ] K}
    (hX : ‖X‖ < 1) :
    (adjoint Υ).comp ((V * ∑' n : ℕ, X ^ n).comp Υ) =
      ∑' n : ℕ, (adjoint Υ).comp ((V * X ^ n).comp Υ) := by
  have hs : Summable fun n : ℕ => X ^ n := summable_geometric_of_norm_lt_one hX
  exact ((compL ℂ F K F (adjoint Υ)).comp
    (((compL ℂ F K K).flip Υ).comp (compL ℂ K K K V))).map_tsum hs

/-- For `‖X‖ < 1` the series of the compressions `Υ† V Xⁿ Υ` converges. -/
theorem summable_adjoint_comp_mul_pow_comp (Υ : F →L[ℂ] K) (V : K →L[ℂ] K) {X : K →L[ℂ] K}
    (hX : ‖X‖ < 1) : Summable fun n : ℕ => (adjoint Υ).comp ((V * X ^ n).comp Υ) :=
  ((compL ℂ F K F (adjoint Υ)).comp
    (((compL ℂ F K K).flip Υ).comp (compL ℂ K K K V))).summable
      (summable_geometric_of_norm_lt_one hX)

omit [CompleteSpace F] [CompleteSpace K] in
/-- A real multiple of an operator is its multiple by the same complex number. -/
theorem ofReal_smul_eq_smul (r : ℝ) (A : F →L[ℂ] K) : ((r : ℝ) : ℂ) • A = r • A := by
  ext v
  simp

/-! ## The ground states of the main part of the honeycomb Hamiltonian -/

variable (L : ℕ) [NeZero L]

/-- For `J_z ≠ 0` the basis vectors with the ground state energy of `H₀` are those in the range of
the embedding: the bit string is the doubled string of its lower bits. -/
theorem mainEnergy_eq_groundEnergy_iff {Jz : ℝ} (hJz : Jz ≠ 0)
    (s : (ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2) :
    mainEnergy L Jz s = groundEnergy L Jz ↔ s = doubled L Jz fun j => s (j, 0) := by
  set m : ZMod L × ZMod (2 * L) → ZMod 2 := fun j => s (j, 0) with hm
  set e : (ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2 := s + doubled L Jz m with he
  have hs : s = doubled L Jz m + e := by
    funext x
    simp only [he, Pi.add_apply]
    rw [add_comm (s x), ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  have he0 : ∀ j, e (j, 0) = 0 := by
    intro j
    simp [he, hm, doubled, CharTwo.add_self_eq_zero]
  have hw : mainEnergy L Jz s = groundEnergy L Jz ↔ pairSum L e = 0 := by
    conv_lhs => rw [hs, mainEnergy_doubled_add]
    rw [add_eq_left, mul_eq_zero, ← weight_eq_zero_iff]
    constructor
    · rintro (h | h)
      · exact absurd h (mul_ne_zero two_ne_zero (abs_ne_zero.mpr hJz))
      · exact_mod_cast h
    · intro h
      right
      exact_mod_cast h
  rw [hw]
  constructor
  · intro h
    have he' : e = 0 := by
      funext x
      obtain ⟨j, t⟩ := x
      have hj := congrFun h j
      simp only [pairSum, Pi.zero_apply, he0, zero_add] at hj
      fin_cases t
      · exact he0 j
      · exact hj
    rw [hs, he', add_zero]
  · intro h
    have he' : e = 0 := by
      rw [he]
      nth_rewrite 1 [h]
      funext x
      simp [CharTwo.add_self_eq_zero]
    rw [he', pairSum_zero]

/-- For `J_z ≠ 0` the operator `Υ Υ†` is the projection onto the ground states of `H₀`: it fixes
the basis vectors with the ground state energy and kills the others. -/
theorem embedding_adjoint_single {Jz : ℝ} (hJz : Jz ≠ 0)
    (s : (ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2) :
    embedding L Jz (adjoint (embedding L Jz) (EuclideanSpace.single s 1)) =
      if mainEnergy L Jz s = groundEnergy L Jz then EuclideanSpace.single s 1 else 0 := by
  have key : adjoint (embedding L Jz) (EuclideanSpace.single s 1) =
      if s = doubled L Jz (fun j => s (j, 0)) then EuclideanSpace.single (fun j => s (j, 0)) 1
      else 0 := by
    ext m
    rw [adjoint_embedding_apply, PiLp.single_apply]
    by_cases h : s = doubled L Jz fun j => s (j, 0)
    · rw [if_pos h, PiLp.single_apply]
      congr 1
      refine propext ⟨fun h' => ?_, fun h' => ?_⟩
      · funext j
        have := congrFun h' (j, (0 : Fin 2))
        simpa [doubled] using this
      · rw [h']
        exact h.symm
    · rw [if_neg h, if_neg]
      · rfl
      · intro h'
        apply h
        have hm : m = fun j => s (j, 0) := by
          funext j
          have := congrFun h' (j, (0 : Fin 2))
          simpa [doubled] using this
        rw [← hm, h']
  rw [key]
  by_cases h : s = doubled L Jz fun j => s (j, 0)
  · rw [if_pos h, if_pos ((mainEnergy_eq_groundEnergy_iff L hJz s).mpr h), embedding_single, ← h]
  · rw [if_neg h, if_neg (fun h' => h ((mainEnergy_eq_groundEnergy_iff L hJz s).mp h')), map_zero]

/-- The Green function is diagonal and vanishes on the ground states, so `Υ† G₀′(E) = 0`. -/
theorem adjoint_embedding_comp_excitedGreen (Jz E : ℝ) :
    (adjoint (embedding L Jz)).comp (excitedGreen L Jz E) = 0 := by
  refine Quantum.ext_single fun s => ?_
  ext m
  rw [ContinuousLinearMap.comp_apply, excitedGreen_single, adjoint_embedding_apply,
    PiLp.single_apply]
  by_cases h : doubled L Jz m = s
  · subst h
    have h0 : mainEnergy L Jz (doubled L Jz m) = groundEnergy L Jz := by
      have := mainEnergy_doubled_add L Jz m 0
      simpa [(weight_eq_zero_iff L _).mpr rfl] using this
    rw [if_pos rfl, if_pos h0, zero_mul]
    rfl
  · rw [if_neg h]
    rfl

end Honeycomb
