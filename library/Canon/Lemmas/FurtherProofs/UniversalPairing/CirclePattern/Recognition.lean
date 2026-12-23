/-
Involutions that act on a rank two cusp as reflections.
-/
import Canon.Lemmas.Hyperbolic.CommutingPair
import Canon.Lemmas.Hyperbolic.Reflection.Recognition

/-!
# Reflections recognised at a cusp

Two commuting independent elements of a discrete group without fixed points are parabolic with one
common fixed point.  An involution that inverts one of them and commutes with the other fixes this
point and reverses the orientation, so it is the reflection in a plane.

## Main results

* `Canon.CirclePattern.exists_refl_eq_of_cusp`: the reflection.
-/

open Hyperbolic Matrix
open scoped MatrixGroups OnePoint

noncomputable section

namespace Canon.CirclePattern

/-- The translation `z ↦ z + 1` fixes only the point `∞`. -/
private theorem eq_infty_of_sphereMap_translation {w : OnePoint ℂ}
    (h : sphereMap (moebius (affineMatrix 0 1)) w = w) : w = ∞ := by
  induction w using OnePoint.rec with
  | infty => rfl
  | coe z =>
    exfalso
    rw [sphereMap_moebius, moebiusAtInfinity, OnePoint.gl_smul_coe_eq_ite] at h
    have h10 : (SpecialLinearGroup.toGL (affineMatrix 0 1) : GL (Fin 2) ℂ) 1 0 = 0 := rfl
    have h11 : (SpecialLinearGroup.toGL (affineMatrix 0 1) : GL (Fin 2) ℂ) 1 1 = 1 := by
      show Complex.exp (-(0 / 2)) = 1
      simp
    have h00 : (SpecialLinearGroup.toGL (affineMatrix 0 1) : GL (Fin 2) ℂ) 0 0 = 1 := by
      show Complex.exp (0 / 2) = 1
      simp
    have h01 : (SpecialLinearGroup.toGL (affineMatrix 0 1) : GL (Fin 2) ℂ) 0 1 = 1 := by
      show 1 * Complex.exp (-(0 / 2)) = 1
      simp
    rw [h10, h11, h00, h01] at h
    simp at h

/-- Products of matrices with the same Möbius transformation are equal up to the sign. -/
private theorem mul_eq_or_eq_neg {A B C D : SL(2, ℂ)}
    (h : moebius A * moebius B = moebius C * moebius D) :
    (A : Matrix (Fin 2) (Fin 2) ℂ) * B = C * D ∨ (A : Matrix (Fin 2) (Fin 2) ℂ) * B = -(C * D) := by
  rcases (moebius_eq_one_iff (A * B * (C * D)⁻¹)).1
    (by rw [map_mul, map_inv, map_mul, map_mul, h, mul_inv_cancel]) with e | e
  · exact .inl (congrArg Subtype.val (show A * B = C * D from mul_inv_eq_one.1 e))
  · exact .inr (congrArg Subtype.val (show A * B = -(C * D) by
      rw [← inv_mul_cancel_right (A * B) (C * D), e, neg_mul, one_mul]))

/-- A Möbius transformation that commutes with the translation `z ↦ z + 1` and with one inverting
it is the identity. -/
private theorem moebius_eq_one_of_commute {B C : SL(2, ℂ)}
    (hB : moebius B * moebius (affineMatrix 0 1) = moebius (affineMatrix 0 1) * moebius B)
    (hC : moebius C * moebius (affineMatrix 0 1) = moebius (affineMatrix 0 (-1)) * moebius C)
    (hCB : moebius C * moebius B = moebius B * moebius C) : moebius B = 1 := by
  have hT : ∀ z : ℂ, ((affineMatrix 0 z : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) = !![1, z; 0, 1] :=
    fun z => by simp [affineMatrix]
  have ht : ∀ X : SL(2, ℂ), ∃ a b c d : ℂ, (X : Matrix (Fin 2) (Fin 2) ℂ) = !![a, b; c, d] ∧
      a * d - b * c = 1 := fun X => ⟨_, _, _, _, eta_fin_two _, by
    rw [← det_fin_two]
    exact X.det_coe⟩
  obtain ⟨a, b, c, d, eB, hdB⟩ := ht B
  obtain ⟨a', b', c', d', eC, hdC⟩ := ht C
  replace hB := mul_eq_or_eq_neg hB
  replace hC := mul_eq_or_eq_neg hC
  replace hCB := mul_eq_or_eq_neg hCB
  rw [hT, eB, mul_fin_two, mul_fin_two] at hB
  rw [hT, hT, eC, mul_fin_two, mul_fin_two] at hC
  rw [eB, eC, mul_fin_two, mul_fin_two] at hCB
  simp only [mul_one, mul_zero, add_zero, one_mul, zero_mul, zero_add, neg_one_mul, neg_of,
    neg_cons, neg_empty, EmbeddingLike.apply_eq_iff_eq, vecCons_inj, and_true] at hB hC hCB
  have h2 : ∀ z : ℂ, z = -z → z = 0 := fun z hz => by linear_combination hz / 2
  have hB' : c = 0 ∧ a = d := by
    rcases hB with ⟨⟨h, h'⟩, -, -⟩ | ⟨⟨h, -⟩, h', -⟩
    · exact ⟨by linear_combination -h, by linear_combination h'⟩
    · have hc := h2 c h'
      have ha : a = 0 := h2 a (by linear_combination h - hc)
      simp [hc, ha] at hdB
  have hC' : c' = 0 ∧ a' = -d' := by
    rcases hC with ⟨⟨h, h'⟩, -, -⟩ | ⟨⟨h, -⟩, h', -⟩
    · exact ⟨by linear_combination h, by linear_combination h'⟩
    · have hc := h2 c' h'
      have ha : a' = 0 := h2 a' (by linear_combination h + hc)
      simp [hc, ha] at hdC
  obtain ⟨rfl, rfl⟩ := hB'
  obtain ⟨rfl, rfl⟩ := hC'
  have ha : a ≠ 0 := fun h => by simp [h] at hdB
  have hd : d' ≠ 0 := fun h => by simp [h] at hdC
  have hb : b = 0 := by
    rcases hCB with ⟨⟨-, h⟩, -, -⟩ | ⟨⟨h, -⟩, -, -⟩
    · exact (mul_eq_zero.1 (show b * d' = 0 by linear_combination -h / 2)).resolve_right hd
    · exact absurd (show a * d' = 0 by linear_combination -h / 2) (mul_ne_zero ha hd)
  subst hb
  rw [moebius_eq_one_iff]
  rcases mul_self_eq_one_iff.1 (show a * a = 1 by linear_combination hdB) with rfl | rfl
  · exact .inl (Subtype.ext (by rw [eB]; exact one_fin_two.symm))
  · refine .inr (Subtype.ext ?_)
    rw [eB]
    ext i j
    fin_cases i <;> fin_cases j <;> simp

/-- The translation `z ↦ z + 1` fixes the point `∞`. -/
private theorem sphereMap_translation_infty :
    sphereMap (moebius (affineMatrix 0 1)) ∞ = ∞ := by
  rw [sphereMap_moebius, moebiusAtInfinity, OnePoint.smul_infty_eq_ite]
  exact if_pos rfl

/-- **Reflections recognised at a cusp.** An involution that inverts one of two commuting
independent elements of a free discrete group of isometries and commutes with the other is the
reflection in a plane. -/
theorem exists_refl_eq_of_cusp {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    (hfree : ∀ g ∈ Γ, ∀ p : UpperHalfSpace, g p = p → g = 1)
    (hpd : ∀ (c : UpperHalfSpace) (r : ℝ), {g : UpperHalfSpace ≃ᵢ UpperHalfSpace |
      g ∈ Γ ∧ (g '' Metric.closedBall c r ∩ Metric.closedBall c r).Nonempty}.Finite)
    {s a b : UpperHalfSpace ≃ᵢ UpperHalfSpace} (ha : a ∈ Γ) (hb : b ∈ Γ) (hab : Commute a b)
    (hind : ∀ m n : ℤ, a ^ m * b ^ n = 1 → m = 0 ∧ n = 0) (hs : s * s = 1)
    (hsa : s * a * s = a⁻¹) (hsb : Commute s b) : ∃ u : Wall, u.refl = s := by
  obtain ⟨A, hA⟩ := exists_moebius_eq_mul_self a
  obtain ⟨B, hB⟩ := exists_moebius_eq_mul_self b
  have hind' : ∀ m n : ℤ, moebius A ^ m * moebius B ^ n = 1 → m = 0 ∧ n = 0 := fun m n h => by
    rw [← hA, ← hB, ← pow_two, ← pow_two, ← zpow_natCast, ← zpow_natCast, ← zpow_mul,
      ← zpow_mul] at h
    have h1 := hind _ _ h
    omega
  have hAB : moebius A * moebius B = moebius B * moebius A := by
    rw [← hA, ← hB]
    exact (hab.mul_left hab).mul_right (hab.mul_left hab)
  have hne : moebius A ≠ 1 := fun h1 =>
    one_ne_zero (hind' 1 0 (by rw [zpow_one, zpow_zero, mul_one, h1])).1
  obtain ⟨P, hP⟩ := (exists_moebius_eq_conj_translation_iff A).2
    ⟨hne, trace_eq_two_or_eq_neg_two_of_moebius_commute hfree hpd (hA ▸ Γ.mul_mem ha ha)
      (hB ▸ Γ.mul_mem hb hb) hAB hind'⟩
  have hinv : moebius (affineMatrix 0 (-1)) = (moebius (affineMatrix 0 1))⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← map_mul, affineMatrix_mul, Complex.exp_zero, one_mul, add_zero,
      add_neg_cancel, affineMatrix_zero_zero, map_one]
  set g := moebius P
  set T := moebius (affineMatrix 0 1)
  have hsA : s * moebius A = (moebius A)⁻¹ * s := by
    have h1 : s * a = a⁻¹ * s := by rw [← hsa, mul_assoc, hs, mul_one]
    rw [← hA, ← mul_assoc, h1, mul_assoc, h1, ← mul_assoc, _root_.mul_inv_rev]
  have hT : g⁻¹ * s * g * T = T⁻¹ * (g⁻¹ * s * g) := by
    rw [hP] at hsA
    calc g⁻¹ * s * g * T = g⁻¹ * (s * (g * T * g⁻¹)) * g := by group
      _ = T⁻¹ * (g⁻¹ * s * g) := by rw [hsA]; group
  have hw : sphereMap (g⁻¹ * s * g) ∞ = ∞ := by
    refine eq_infty_of_sphereMap_translation ?_
    have h1 : T * (g⁻¹ * s * g) * T = g⁻¹ * s * g := by rw [mul_assoc, hT, mul_inv_cancel_left]
    conv_rhs => rw [← h1, sphereMap_mul, sphereMap_translation_infty, sphereMap_mul]
  refine Wall.exists_refl_eq hs (fun ⟨C, hC⟩ => ?_) (w := sphereMap g ∞) ?_
  · have hsB : s * moebius B = moebius B * s := by
      rw [← hB]
      exact hsb.mul_right hsb
    have hB1 : moebius B = 1 := by
      have h1 : moebius (P⁻¹ * B * P) = 1 := by
        refine moebius_eq_one_of_commute (C := P⁻¹ * C * P) ?_ ?_ ?_
        · rw [map_mul, map_mul, map_inv]
          rw [hP] at hAB
          calc g⁻¹ * moebius B * g * T = g⁻¹ * (moebius B * (g * T * g⁻¹)) * g := by group
            _ = T * (g⁻¹ * moebius B * g) := by rw [← hAB]; group
        · rw [map_mul, map_mul, map_inv, hC, hinv]
          exact hT
        · rw [map_mul, map_mul, map_mul, map_mul, map_inv, hC]
          calc g⁻¹ * s * g * (g⁻¹ * moebius B * g) = g⁻¹ * (s * moebius B) * g := by group
            _ = g⁻¹ * moebius B * g * (g⁻¹ * s * g) := by rw [hsB]; group
      rw [map_mul, map_mul, map_inv] at h1
      calc moebius B = g * (g⁻¹ * moebius B * g) * g⁻¹ := by group
        _ = 1 := by rw [h1, mul_one, mul_inv_cancel]
    exact one_ne_zero (hind' 0 1 (by rw [zpow_one, zpow_zero, one_mul, hB1])).2
  · rw [← sphereMap_mul, show s * g = g * (g⁻¹ * s * g) by group, sphereMap_mul, hw]

end Canon.CirclePattern

end
