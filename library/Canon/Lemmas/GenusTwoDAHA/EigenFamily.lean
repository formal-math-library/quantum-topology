/-
A Pieri family is an eigenfamily of the genus two knot operators.
-/
import Canon.Lemmas.GenusTwoDAHA.PieriFamily

/-!
# Eigenvalues on a Pieri family

An operator that commutes with the first element, satisfies the cubic relation with each of the
other two, and takes the expected values on three small products, is diagonal on every Pieri
family containing one. This replaces the generating function argument of Arthamonov and Shakirov:
away from the triples with first excess zero the commutation suffices, and on those the cubic
relation determines the operator two steps up.
-/

namespace GenusTwoDAHA

variable {K : Type*} [Field K] (s u : K) {F : Type*} [CommRing F] [Algebra K F]

/-- The eigenvalue attached to the label `j`. -/
def eigenValue (j : ℤ) : K := s ^ j * u + (s ^ j * u)⁻¹

/-- The properties of a knot operator that determine it on a Pieri family. -/
structure IsKnotOperator (p₁ p₂ p₃ : F) (O : F →ₗ[K] F) : Prop where
  /-- It commutes with the first element. -/
  comm : ∀ f, O (p₁ * f) = p₁ * O f
  /-- The cubic relation with the second element. -/
  serre₂ : ∀ f, O (p₂ * (p₂ * f)) - (s + s⁻¹) • (p₂ * O (p₂ * f)) + p₂ * (p₂ * O f) +
    (s - s⁻¹) ^ 2 • O f = 0
  /-- The cubic relation with the third element. -/
  serre₃ : ∀ f, O (p₃ * (p₃ * f)) - (s + s⁻¹) • (p₃ * O (p₃ * f)) + p₃ * (p₃ * O f) +
    (s - s⁻¹) ^ 2 • O f = 0
  /-- The value at one. -/
  on_one : O 1 = eigenValue s u 0 • 1
  /-- The value at the second element. -/
  on_two : O p₂ = eigenValue s u 1 • p₂
  /-- The value at the third element. -/
  on_three : O p₃ = eigenValue s u 1 • p₃
  /-- The value at the product of the second and third elements. -/
  on_mul : O (p₃ * p₂) = eigenValue s u 2 • (p₃ * p₂) - (s - s⁻¹) ^ 2 • p₁

variable {s u}

/-- The roles of the second and third elements can be exchanged. -/
theorem IsKnotOperator.swap {p₁ p₂ p₃ : F} {O : F →ₗ[K] F}
    (hO : IsKnotOperator s u p₁ p₂ p₃ O) : IsKnotOperator s u p₁ p₃ p₂ O where
  comm := hO.comm
  serre₂ := hO.serre₃
  serre₃ := hO.serre₂
  on_one := hO.on_one
  on_two := hO.on_three
  on_three := hO.on_two
  on_mul := by rw [mul_comm p₂ p₃]; exact hO.on_mul

/-- The eigenvalues satisfy a three-term recursion. -/
theorem eigenValue_rec (hs : s ≠ 0) (hu : u ≠ 0) (j : ℤ) :
    eigenValue s u (j + 1) - (s + s⁻¹) * eigenValue s u j + eigenValue s u (j - 1) = 0 := by
  simp only [eigenValue, zpow_add₀ hs, zpow_sub₀ hs, zpow_one]
  field_simp
  ring

/-- Twice an eigenvalue minus the quantum two times the next one. -/
theorem two_mul_eigenValue_sub_next (hs : s ≠ 0) (hu : u ≠ 0) (j : ℤ) :
    2 * eigenValue s u j - (s + s⁻¹) * eigenValue s u (j + 1) =
      -(s - s⁻¹) * qtBracket s u (j + 1) 1 := by
  simp only [eigenValue, qtBracket, zpow_add₀ hs, zpow_one]
  field_simp
  ring

/-- Twice an eigenvalue minus the quantum two times the previous one. -/
theorem two_mul_eigenValue_sub_prev (hs : s ≠ 0) (hu : u ≠ 0) (j : ℤ) :
    2 * eigenValue s u j - (s + s⁻¹) * eigenValue s u (j - 1) =
      (s - s⁻¹) * qtBracket s u (j - 1) 1 := by
  simp only [eigenValue, qtBracket, zpow_sub₀ hs, zpow_one]
  field_simp
  ring

/-- The bracket identity on the return component of the cubic relation. -/
theorem bracket_cubic_identity (hs : s ≠ 0) (hu : u ≠ 0) (y c : ℤ) :
    qtBracket s u (y + c) 2 * qtBracket s u (c + 1) 0 * qtBracket s u (y + c + 1) 1 *
        qtBracket s u c 1 =
      qtBracket s u 0 1 * qtBracket s u y 0 * qtBracket s u (y - 1) 1 * qtBracket s u 1 0 +
        qtBracket s u c 0 * qtBracket s u (y + c - 1) 2 * qtBracket s u (y + c) 1 *
          qtBracket s u (c + 1) 1 +
        (s - s⁻¹) * eigenValue s u (y + c) * qtBracket s u (y + c) 1 * qtBracket s u c 1 *
          qtBracket s u (c + 1) 1 := by
  simp only [eigenValue, qtBracket, zpow_add₀ hs, zpow_sub₀ hs, zpow_one, zpow_zero, zpow_two]
  field_simp
  ring

/-- The diagonal values satisfy the cubic relation at the component that changes one side step. -/
theorem cubic_side (h : IsGeneric s u) {y c : ℤ} (hy : 0 ≤ y) (hc : 0 ≤ c) :
    raiseCoeff s u 0 y c * shiftCoeff s u 0 y (c + 1) *
          (2 * eigenValue s u (y + c) - (s + s⁻¹) * eigenValue s u (y + c + 1)) +
        shiftCoeff s u 0 y c * raiseCoeff s u 1 (y - 1) c *
          (2 * eigenValue s u (y + c) - (s + s⁻¹) * eigenValue s u (y + c - 1)) = 0 := by
  rw [two_mul_eigenValue_sub_next h.left_ne_zero h.right_ne_zero,
    two_mul_eigenValue_sub_prev h.left_ne_zero h.right_ne_zero]
  rcases (show (y = 0) ∨ 1 ≤ y by omega) with rfl | hy'
  · simp
  have h₁ := h.bracket_one_ne_zero (n := y + c + 1) (by omega)
  have h₂ := h.bracket_one_ne_zero (n := y + c - 1) (by omega)
  have h₃ := h.bracket_one_ne_zero (n := c) hc
  have h₄ := h.bracket_one_ne_zero (n := c + 1) (by omega)
  have h₅ := h.bracket_one_ne_zero (n := y + c) (by omega)
  simp only [raiseCoeff, shiftCoeff, pieriDen, zero_add]
  rw [show y + (c + 1) = y + c + 1 by ring, show 1 + (y - 1) + c = y + c by ring,
    show y - 1 + c = y + c - 1 by ring, add_comm 1 c]
  field_simp
  ring

/-- The diagonal values satisfy the cubic relation at the component that returns. -/
theorem cubic_return (h : IsGeneric s u) {y c : ℤ} (hy : 0 ≤ y) (hc : 0 ≤ c) :
    raiseCoeff s u 0 y c * lowerCoeff s u 0 y (c + 1) *
          (2 * eigenValue s u (y + c) - (s + s⁻¹) * eigenValue s u (y + c + 1)) +
        (shiftCoeff s u 0 y c * shiftCoeff s u (y - 1) 1 c +
            lowerCoeff s u 0 y c * raiseCoeff s u 0 y (c - 1)) *
          (2 * eigenValue s u (y + c) - (s + s⁻¹) * eigenValue s u (y + c - 1)) +
        (s - s⁻¹) ^ 2 * eigenValue s u (y + c) = 0 := by
  have key := bracket_cubic_identity h.left_ne_zero h.right_ne_zero (s := s) (u := u) y c
  rw [two_mul_eigenValue_sub_next h.left_ne_zero h.right_ne_zero,
    two_mul_eigenValue_sub_prev h.left_ne_zero h.right_ne_zero]
  have h₁ := h.bracket_one_ne_zero (n := y + c + 1) (by omega)
  have h₃ := h.bracket_one_ne_zero (n := c) hc
  have h₄ := h.bracket_one_ne_zero (n := c + 1) (by omega)
  have h₅ := h.bracket_one_ne_zero (n := y + c) (by omega)
  have hA : raiseCoeff s u 0 y c * lowerCoeff s u 0 y (c + 1) * qtBracket s u (y + c + 1) 1 =
      qtBracket s u (y + c) 2 * qtBracket s u (c + 1) 0 * qtBracket s u (y + c + 1) 1 *
        qtBracket s u c 1 /
          (qtBracket s u (y + c) 1 * qtBracket s u c 1 * qtBracket s u (c + 1) 1) := by
    simp only [raiseCoeff, lowerCoeff, pieriDen, zero_add]
    rw [show y + (c + 1) = y + c + 1 by ring]
    field_simp
  have hB : shiftCoeff s u 0 y c * shiftCoeff s u (y - 1) 1 c * qtBracket s u (y + c - 1) 1 =
      qtBracket s u 0 1 * qtBracket s u y 0 * qtBracket s u (y - 1) 1 * qtBracket s u 1 0 /
        (qtBracket s u (y + c) 1 * qtBracket s u c 1 * qtBracket s u (c + 1) 1) := by
    rcases (show (y = 0) ∨ 1 ≤ y by omega) with rfl | hy'
    · simp
    have h₂ := h.bracket_one_ne_zero (n := y + c - 1) (by omega)
    simp only [shiftCoeff, pieriDen, zero_add]
    rw [show y - 1 + c = y + c - 1 by ring, add_comm 1 c]
    field_simp
  have hC : lowerCoeff s u 0 y c * raiseCoeff s u 0 y (c - 1) * qtBracket s u (y + c - 1) 1 =
      qtBracket s u c 0 * qtBracket s u (y + c - 1) 2 * qtBracket s u (y + c) 1 *
          qtBracket s u (c + 1) 1 /
        (qtBracket s u (y + c) 1 * qtBracket s u c 1 * qtBracket s u (c + 1) 1) := by
    rcases (show (c = 0) ∨ 1 ≤ c by omega) with rfl | hc'
    · simp
    have h₂ := h.bracket_one_ne_zero (n := y + c - 1) (by omega)
    have h₆ := h.bracket_one_ne_zero (n := c - 1) (by omega)
    simp only [raiseCoeff, lowerCoeff, pieriDen, zero_add]
    rw [show y + (c - 1) = y + c - 1 by ring]
    field_simp
  rw [show ∀ A B C d m n l : K, A * (-d * m) + (B + C) * (d * n) + d ^ 2 * l =
      -d * (A * m) + d * (B * n + C * n) + d ^ 2 * l by intros; ring, hA, hB, hC]
  have hP := mul_inv_cancel₀ (mul_ne_zero (mul_ne_zero h₅ h₃) h₄)
  linear_combination (-(s - s⁻¹) * (qtBracket s u (y + c) 1 * qtBracket s u c 1 *
    qtBracket s u (c + 1) 1)⁻¹) * key - (s - s⁻¹) ^ 2 * eigenValue s u (y + c) * hP

/-- If two families agree at three neighbours and have the same rule sum, they agree at the
fourth. -/
theorem eq_of_pieriSum_eq {M : Type*} [AddCommGroup M] [Module K M] {G G' : ℤ → ℤ → ℤ → M}
    {a b c : ℤ} (hc : raiseCoeff s u a b c ≠ 0)
    (hsum : pieriSum s u G a b c = pieriSum s u G' a b c)
    (h₂ : b ≠ 0 → G (a + 1) (b - 1) c = G' (a + 1) (b - 1) c)
    (h₃ : a ≠ 0 → G (a - 1) (b + 1) c = G' (a - 1) (b + 1) c)
    (h₄ : c ≠ 0 → G a b (c - 1) = G' a b (c - 1)) : G a b (c + 1) = G' a b (c + 1) := by
  have e₂ : shiftCoeff s u a b c • G (a + 1) (b - 1) c =
      shiftCoeff s u a b c • G' (a + 1) (b - 1) c := by
    rcases eq_or_ne b 0 with rfl | hb <;> simp_all
  have e₃ : shiftCoeff s u b a c • G (a - 1) (b + 1) c =
      shiftCoeff s u b a c • G' (a - 1) (b + 1) c := by
    rcases eq_or_ne a 0 with rfl | ha <;> simp_all
  have e₄ : lowerCoeff s u a b c • G a b (c - 1) = lowerCoeff s u a b c • G' a b (c - 1) := by
    rcases eq_or_ne c 0 with rfl | hk <;> simp_all
  simp only [pieriSum, e₂, e₃, e₄, add_left_inj] at hsum
  exact smul_right_injective M hc hsum

/-- The cubic relation carries the eigenvalue two steps along an extremal line. -/
theorem IsKnotOperator.eigen_extremal (h : IsGeneric s u) {p₁ p₂ p₃ : F} {O : F →ₗ[K] F}
    (hO : IsKnotOperator s u p₁ p₂ p₃ O) {G : ℤ → ℤ → ℤ → F}
    (hG : IsPieriFamily s u p₁ p₂ p₃ G) {y c : ℤ} (hy : 0 ≤ y) (hc : 0 ≤ c)
    (low : ∀ a b d : ℤ, 0 ≤ a → 0 ≤ b → 0 ≤ d → a + b + d < y + c + 2 →
      O (G a b d) = eigenValue s u (b + d) • G a b d) :
    O (G 0 y (c + 2)) = eigenValue s u (y + (c + 2)) • G 0 y (c + 2) := by
  have hs := h.left_ne_zero
  have hu := h.right_ne_zero
  have rule := fun a b d ha hb hd => (hG.three a b d ha hb hd).trans
    (show pieriThree s u G a b d = pieriSum s u G a b d from rfl)
  have known : ∀ (r : K) (a b d : ℤ) (j : ℤ),
      (r ≠ 0 → 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ d ∧ a + b + d < y + c + 2 ∧ b + d = j) →
      r • O (G a b d) = (r * eigenValue s u j) • G a b d := by
    intro r a b d j hj
    rcases eq_or_ne r 0 with rfl | hr
    · simp
    · obtain ⟨ha, hb, hd, hlt, rfl⟩ := hj hr
      rw [low a b d ha hb hd hlt, smul_smul]
  have e0 : p₃ * G 0 y c = raiseCoeff s u 0 y c • G 0 y (c + 1) +
      shiftCoeff s u 0 y c • G 1 (y - 1) c + lowerCoeff s u 0 y c • G 0 y (c - 1) := by
    rw [rule 0 y c le_rfl hy hc]; simp [pieriSum]
  have e1 : p₃ * G 0 y (c + 1) = raiseCoeff s u 0 y (c + 1) • G 0 y (c + 2) +
      shiftCoeff s u 0 y (c + 1) • G 1 (y - 1) (c + 1) + lowerCoeff s u 0 y (c + 1) • G 0 y c := by
    rw [rule 0 y (c + 1) le_rfl hy (by omega)]; simp [pieriSum, add_assoc]
  have e2 : shiftCoeff s u 0 y c • (p₃ * G 1 (y - 1) c) = shiftCoeff s u 0 y c •
      (raiseCoeff s u 1 (y - 1) c • G 1 (y - 1) (c + 1) +
        shiftCoeff s u 1 (y - 1) c • G 2 (y - 2) c +
        shiftCoeff s u (y - 1) 1 c • G 0 y c +
        lowerCoeff s u 1 (y - 1) c • G 1 (y - 1) (c - 1)) := by
    rcases eq_or_ne y 0 with rfl | hy0
    · simp
    · rw [rule 1 (y - 1) c zero_le_one (by omega) hc]; simp [pieriSum, sub_sub]
  have e3 : lowerCoeff s u 0 y c • (p₃ * G 0 y (c - 1)) = lowerCoeff s u 0 y c •
      (raiseCoeff s u 0 y (c - 1) • G 0 y c + shiftCoeff s u 0 y (c - 1) • G 1 (y - 1) (c - 1) +
        lowerCoeff s u 0 y (c - 1) • G 0 y (c - 2)) := by
    rcases eq_or_ne c 0 with rfl | hc0
    · simp
    · rw [rule 0 y (c - 1) le_rfl hy (by omega)]; simp [pieriSum, sub_sub]
  have k0 := low 0 y c le_rfl hy hc (by omega)
  have k1 : O (G 0 y (c + 1)) = eigenValue s u (y + c + 1) • G 0 y (c + 1) := by
    rw [low 0 y (c + 1) le_rfl hy (by omega) (by omega), add_assoc]
  have k2 := known (shiftCoeff s u 0 y c) 1 (y - 1) c (y + c - 1) fun hr => by
    rcases eq_or_ne y 0 with rfl | hy0
    · simp at hr
    · omega
  have k3 := known (lowerCoeff s u 0 y c) 0 y (c - 1) (y + c - 1) fun hr => by
    rcases eq_or_ne c 0 with rfl | hc0
    · simp at hr
    · omega
  have k4 := known (shiftCoeff s u 0 y (c + 1)) 1 (y - 1) (c + 1) (y + c) fun hr => by
    rcases eq_or_ne y 0 with rfl | hy0
    · simp at hr
    · omega
  have k5 := known (shiftCoeff s u 0 y c * shiftCoeff s u 1 (y - 1) c) 2 (y - 2) c (y + c - 2)
    fun hr => by
      rcases (show y = 0 ∨ y = 1 ∨ 2 ≤ y by omega) with rfl | rfl | hy2
      · simp at hr
      · simp at hr
      · omega
  have k6 := known (shiftCoeff s u 0 y c * lowerCoeff s u 1 (y - 1) c +
      lowerCoeff s u 0 y c * shiftCoeff s u 0 y (c - 1)) 1 (y - 1) (c - 1) (y + c - 2) fun hr => by
    rcases eq_or_ne y 0 with rfl | hy0
    · simp at hr
    rcases eq_or_ne c 0 with rfl | hc0
    · simp at hr
    omega
  have k7 := known (lowerCoeff s u 0 y c * lowerCoeff s u 0 y (c - 1)) 0 y (c - 2) (y + c - 2)
    fun hr => by
      rcases (show c = 0 ∨ c = 1 ∨ 2 ≤ c by omega) with rfl | rfl | hc2
      · simp at hr
      · simp at hr
      · omega
  have k8 := known (shiftCoeff s u 0 y c * raiseCoeff s u 1 (y - 1) c) 1 (y - 1) (c + 1) (y + c)
    fun hr => by
      rcases eq_or_ne y 0 with rfl | hy0
      · simp at hr
      · omega
  have eP : p₃ * O (p₃ * G 0 y c) =
      (raiseCoeff s u 0 y c * eigenValue s u (y + c + 1)) • (p₃ * G 0 y (c + 1)) +
      eigenValue s u (y + c - 1) • (shiftCoeff s u 0 y c • (p₃ * G 1 (y - 1) c)) +
      eigenValue s u (y + c - 1) • (lowerCoeff s u 0 y c • (p₃ * G 0 y (c - 1))) := by
    rw [e0, map_add, map_add, map_smul, map_smul, map_smul, k1, k2, k3]
    simp only [mul_add, mul_smul_comm, smul_smul]
    module
  have eQ : p₃ * (p₃ * O (G 0 y c)) = eigenValue s u (y + c) •
      (raiseCoeff s u 0 y c • (p₃ * G 0 y (c + 1)) +
        shiftCoeff s u 0 y c • (p₃ * G 1 (y - 1) c) +
        lowerCoeff s u 0 y c • (p₃ * G 0 y (c - 1))) := by
    rw [k0, mul_smul_comm, mul_smul_comm, e0]
    simp only [mul_add, mul_smul_comm]
  have eR : p₃ * (p₃ * G 0 y c) =
      raiseCoeff s u 0 y c • (p₃ * G 0 y (c + 1)) +
        shiftCoeff s u 0 y c • (p₃ * G 1 (y - 1) c) +
        lowerCoeff s u 0 y c • (p₃ * G 0 y (c - 1)) := by
    rw [e0]
    simp only [mul_add, mul_smul_comm]
  have serre := hO.serre₃ (G 0 y c)
  rw [eP, eQ, eR, e1, e2, e3, k0] at serre
  simp only [map_add, map_smul] at serre
  have hR : raiseCoeff s u 0 y c * raiseCoeff s u 0 y (c + 1) ≠ 0 :=
    mul_ne_zero (h.raiseCoeff_ne_zero le_rfl hy hc) (h.raiseCoeff_ne_zero le_rfl hy (by omega))
  have rec₁ := eigenValue_rec hs hu (s := s) (u := u) (y + c + 1)
  have rec₂ := eigenValue_rec hs hu (s := s) (u := u) (y + c - 1)
  rw [show y + c + 1 + 1 = y + (c + 2) by ring, show y + c + 1 - 1 = y + c by ring] at rec₁
  rw [show y + c - 1 + 1 = y + c by ring, show y + c - 1 - 1 = y + c - 2 by ring] at rec₂
  refine smul_right_injective F hR ?_
  dsimp only
  rw [smul_smul]
  linear_combination (norm := module) serre - raiseCoeff s u 0 y c • k4 - k8 -
    (raiseCoeff s u 0 y c * lowerCoeff s u 0 y (c + 1)) • k0 -
    (shiftCoeff s u 0 y c * shiftCoeff s u (y - 1) 1 c +
      lowerCoeff s u 0 y c * raiseCoeff s u 0 y (c - 1)) • k0 - k5 - k6 - k7 -
    (raiseCoeff s u 0 y c * raiseCoeff s u 0 y (c + 1)) • rec₁ • G 0 y (c + 2) -
    (cubic_side h hy hc) • G 1 (y - 1) (c + 1) - (cubic_return h hy hc) • G 0 y c -
    (shiftCoeff s u 0 y c * shiftCoeff s u 1 (y - 1) c) • rec₂ • G 2 (y - 2) c -
    (shiftCoeff s u 0 y c * lowerCoeff s u 1 (y - 1) c +
      lowerCoeff s u 0 y c * shiftCoeff s u 0 y (c - 1)) • rec₂ • G 1 (y - 1) (c - 1) -
    (lowerCoeff s u 0 y c * lowerCoeff s u 0 y (c - 1)) • rec₂ • G 0 y (c - 2)

/-- A knot operator is diagonal on every Pieri family that contains one. -/
theorem IsKnotOperator.eigen (h : IsGeneric s u) {p₁ p₂ p₃ : F} {O : F →ₗ[K] F}
    (hO : IsKnotOperator s u p₁ p₂ p₃ O) {G : ℤ → ℤ → ℤ → F}
    (hG : IsPieriFamily s u p₁ p₂ p₃ G) (h0 : G 0 0 0 = 1) {x y z : ℤ} (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hz : 0 ≤ z) : O (G x y z) = eigenValue s u (y + z) • G x y z := by
  suffices ∀ n : ℕ, ∀ x y z : ℤ, 0 ≤ x → 0 ≤ y → 0 ≤ z → x + y + z = n →
      O (G x y z) = eigenValue s u (y + z) • G x y z from
    this (x + y + z).toNat x y z hx hy hz (by omega)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x y z hx hy hz hn
  have low : ∀ a b d : ℤ, 0 ≤ a → 0 ≤ b → 0 ≤ d → a + b + d < x + y + z →
      O (G a b d) = eigenValue s u (b + d) • G a b d := fun a b d ha hb hd hlt =>
    ih (a + b + d).toNat (by omega) a b d ha hb hd (by omega)
  rcases hx.lt_or_eq with hx | rfl
  · obtain ⟨a, rfl⟩ : ∃ a, x = a + 1 := ⟨x - 1, by ring⟩
    have ha : 0 ≤ a := by omega
    have hsum : pieriSum s u (fun i j k => O (G k i j)) y z a =
        pieriSum s u (fun i j k => eigenValue s u (y + z) • G k i j) y z a := by
      have h1 := congrArg O (hG.one a y z ha hy hz)
      rw [hO.comm, low a y z ha hy hz (by omega), mul_smul_comm, hG.one a y z ha hy hz] at h1
      simp only [pieriOne, pieriSum, map_add, map_smul] at h1 ⊢
      rw [← h1]
      module
    refine eq_of_pieriSum_eq (h.raiseCoeff_ne_zero hy hz ha) hsum ?_ ?_ ?_ <;> intro hne
    · rw [low _ _ _ (by omega) (by omega) (by omega) (by omega)]; ring_nf
    · rw [low _ _ _ (by omega) (by omega) (by omega) (by omega)]; ring_nf
    · rw [low _ _ _ (by omega) (by omega) (by omega) (by omega)]
  rcases (show 2 ≤ z ∨ z ≤ 1 ∧ 2 ≤ y ∨ z ≤ 1 ∧ y ≤ 1 by omega) with hz2 | ⟨_, hy2⟩ | ⟨hz1, hy1⟩
  · obtain ⟨c, rfl⟩ : ∃ c, z = c + 2 := ⟨z - 2, by ring⟩
    exact hO.eigen_extremal h hG hy (by omega) fun a b d ha hb hd hlt =>
      low a b d ha hb hd (by omega)
  · obtain ⟨c, rfl⟩ : ∃ c, y = c + 2 := ⟨y - 2, by ring⟩
    rw [add_comm (c + 2) z]
    exact hO.swap.eigen_extremal h hG.swap hz (by omega) fun a b d ha hb hd hlt => by
      rw [add_comm b d]; exact low a d b ha hd hb (by omega)
  · have hr := h.raiseCoeff_ne_zero (a := 0) (b := 0) (c := 0) le_rfl le_rfl le_rfl
    have g₂ : p₂ = raiseCoeff s u 0 0 0 • G 0 1 0 := by
      simpa [pieriTwo, pieriSum, h0] using hG.two 0 0 0 le_rfl le_rfl le_rfl
    have g₃ : p₃ = raiseCoeff s u 0 0 0 • G 0 0 1 := by
      simpa [pieriThree, pieriSum, h0] using hG.three 0 0 0 le_rfl le_rfl le_rfl
    have g₁ : p₁ = raiseCoeff s u 0 0 0 • G 1 0 0 := by
      simpa [pieriOne, pieriSum, h0] using hG.one 0 0 0 le_rfl le_rfl le_rfl
    rcases (show y = 0 ∨ y = 1 by omega) with rfl | rfl <;>
      rcases (show z = 0 ∨ z = 1 by omega) with rfl | rfl
    · simpa [h0] using hO.on_one
    · refine smul_right_injective F hr ?_
      dsimp only
      rw [← map_smul, smul_comm, ← g₃, zero_add]
      exact hO.on_three
    · refine smul_right_injective F hr ?_
      dsimp only
      rw [← map_smul, smul_comm, ← g₂, add_zero]
      exact hO.on_two
    · have g₂₃ : p₃ * p₂ = (raiseCoeff s u 0 0 0 * raiseCoeff s u 0 1 0) • G 0 1 1 +
          shiftCoeff s u 0 1 0 • p₁ := by
        conv_lhs => rw [g₂, mul_smul_comm, hG.three 0 1 0 le_rfl zero_le_one le_rfl]
        conv_rhs => rw [g₁]
        simp only [pieriThree, pieriSum, shiftCoeff_zero, lowerCoeff_zero, zero_smul, add_zero,
          zero_add, sub_self, smul_add, smul_smul]
        module
      have hp₁ : O p₁ = eigenValue s u 0 • p₁ := by
        rw [← mul_one p₁, hO.comm, hO.on_one, mul_smul_comm, mul_one]
      have hne : raiseCoeff s u 0 0 0 * raiseCoeff s u 0 1 0 ≠ 0 :=
        mul_ne_zero hr (h.raiseCoeff_ne_zero le_rfl zero_le_one le_rfl)
      have hshift : shiftCoeff s u 0 1 0 * (eigenValue s u 0 - eigenValue s u 2) =
          -(s - s⁻¹) ^ 2 := by
        have hs := h.left_ne_zero
        have hu := h.right_ne_zero
        have h₁ := h.bracket_one_ne_zero (n := 1) zero_le_one
        have h₂ := h.bracket_one_ne_zero (n := 0) le_rfl
        simp only [shiftCoeff, pieriDen, eigenValue, add_zero]
        field_simp
        simp only [qtBracket, zpow_zero, zpow_one]
        field_simp
        ring
      refine smul_right_injective F hne ?_
      dsimp only
      have hG₁₁ := eq_sub_of_add_eq g₂₃.symm
      rw [← map_smul, smul_comm (raiseCoeff s u 0 0 0 * raiseCoeff s u 0 1 0)
        (eigenValue s u (1 + 1)), hG₁₁, map_sub, map_smul, hO.on_mul, hp₁,
        show (1 : ℤ) + 1 = 2 from rfl]
      linear_combination (norm := module) -hshift • p₁

end GenusTwoDAHA
