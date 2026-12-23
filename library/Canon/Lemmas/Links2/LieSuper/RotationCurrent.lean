/-
The rotation algebra with an odd parameter.
-/
import Canon.Lemmas.LieSuper.SuperBracket
import Canon.LieSuper.Basic
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Prod

/-!
# The rotation algebra with an odd parameter

Let `ξ` be an odd parameter, `ξ² = 0`, and `∂` the odd derivation with `∂ ξ = 1`.  The elements
`a + b ξ + t ∂`, with `a` and `b` in the rotation algebra `ℚ³` and a scalar `t`, form a Lie
superalgebra.  Its elements `a + b ξ` form a minimal ideal on which the bracket does not vanish,
but the elements `b ξ` are a smaller ideal of that ideal.

## Main definitions

* `Published2.LieSuper.rotationCurrent`: this Lie superalgebra.
* `Published2.LieSuper.rotationIdeal`: its ideal of the elements `a + b ξ`.
-/

namespace Published2.LieSuper

/-- The even and the odd part of `ℚ³ × ℚ³ × ℚ`: the first factor, and the other two. -/
def rotationPart (i : ZMod 2) : Submodule ℚ ((Fin 3 → ℚ) × (Fin 3 → ℚ) × ℚ) :=
  if i = 0 then LinearMap.ker (LinearMap.snd ℚ _ _) else LinearMap.ker (LinearMap.fst ℚ _ _)

theorem mem_rotationPart_zero {x : (Fin 3 → ℚ) × (Fin 3 → ℚ) × ℚ} :
    x ∈ rotationPart 0 ↔ x.2 = 0 :=
  Iff.rfl

theorem mem_rotationPart_one {x : (Fin 3 → ℚ) × (Fin 3 → ℚ) × ℚ} :
    x ∈ rotationPart 1 ↔ x.1 = 0 :=
  Iff.rfl

/-- The bracket of the elements `a + b ξ + t ∂` with `a` and `b` in the rotation algebra `ℚ³`, for
an odd parameter `ξ` and the odd derivation `∂` with `∂ ξ = 1`. -/
def rotationBracket : ((Fin 3 → ℚ) × (Fin 3 → ℚ) × ℚ) →ₗ[ℚ] ((Fin 3 → ℚ) × (Fin 3 → ℚ) × ℚ) →ₗ[ℚ]
    ((Fin 3 → ℚ) × (Fin 3 → ℚ) × ℚ) :=
  LinearMap.mk₂ ℚ (fun x y => (crossProduct x.1 y.1 + x.2.2 • y.2.1 + y.2.2 • x.2.1,
      crossProduct x.1 y.2.1 + crossProduct x.2.1 y.1, 0))
    (fun x x' y => by ext <;> simp <;> ring) (fun c x y => by ext <;> simp; ring)
    (fun x y y' => by ext <;> simp <;> ring) (fun c x y => by ext <;> simp; ring)

theorem rotationBracket_apply (a b a' b' : Fin 3 → ℚ) (t t' : ℚ) :
    rotationBracket (a, b, t) (a', b', t') =
      (crossProduct a a' + t • b' + t' • b, crossProduct a b' + crossProduct b a', 0) :=
  rfl

/-- The Lie superalgebra of the elements `a + b ξ + t ∂`. -/
def rotationCurrent : LieSuperalgebraB ℚ ((Fin 3 → ℚ) × (Fin 3 → ℚ) × ℚ) where
  part := rotationPart
  isCompl := by
    have h := LinearMap.isCompl_range_inl_inr (R := ℚ) (M := Fin 3 → ℚ) (M₂ := (Fin 3 → ℚ) × ℚ)
    rwa [LinearMap.range_inl, LinearMap.range_inr] at h
  bracket := rotationBracket
  bracket_mem := by
    rintro i j ⟨a, b, t⟩ ⟨a', b', t'⟩ hx hy
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [rotationBracket_apply]
    rcases ZMod.two_eq_zero_or_one i with rfl | rfl <;>
      rcases ZMod.two_eq_zero_or_one j with rfl | rfl <;>
      simp_all [mem_rotationPart_zero, mem_rotationPart_one]
  bracket_skew := by
    rintro i j ⟨a, b, t⟩ ⟨a', b', t'⟩ hx hy
    rw [rotationBracket_apply, rotationBracket_apply]
    rcases ZMod.two_eq_zero_or_one i with rfl | rfl <;>
      rcases ZMod.two_eq_zero_or_one j with rfl | rfl <;>
      simp_all [mem_rotationPart_zero, mem_rotationPart_one, ZMod.val_one, add_comm]
  jacobi := by
    rintro i j k ⟨a, b, t⟩ ⟨a', b', t'⟩ ⟨a'', b'', t''⟩ hx hy hz
    simp only [rotationBracket_apply]
    rcases ZMod.two_eq_zero_or_one i with rfl | rfl <;>
      rcases ZMod.two_eq_zero_or_one j with rfl | rfl <;>
      rcases ZMod.two_eq_zero_or_one k with rfl | rfl <;>
      simp_all [mem_rotationPart_zero, mem_rotationPart_one, ZMod.val_one] <;>
      · ext l
        fin_cases l <;> simp [cross_apply] <;> ring

/-- The elements `a + b ξ` of `rotationCurrent`. -/
def rotationIdeal : Submodule ℚ ((Fin 3 → ℚ) × (Fin 3 → ℚ) × ℚ) :=
  LinearMap.ker (LinearMap.snd ℚ (Fin 3 → ℚ) ℚ ∘ₗ LinearMap.snd ℚ (Fin 3 → ℚ) _)

theorem mem_rotationIdeal {x : (Fin 3 → ℚ) × (Fin 3 → ℚ) × ℚ} :
    x ∈ rotationIdeal ↔ x.2.2 = 0 :=
  Iff.rfl

theorem isIdeal_rotationIdeal : rotationCurrent.IsIdeal rotationIdeal := by
  refine ⟨fun x hx => ?_, fun x y _ => rfl⟩
  rw [show x = (x.1, 0) + (0, x.2) by simp]
  exact Submodule.add_mem_sup (Submodule.mem_inf.2 ⟨rfl, mem_rotationPart_zero.2 rfl⟩)
    (Submodule.mem_inf.2 ⟨hx, mem_rotationPart_one.2 rfl⟩)

/-- The elements `a + b ξ` form a minimal ideal on which the bracket does not vanish. -/
theorem rotationIdeal_minimal :
    (∃ x ∈ rotationIdeal, ∃ y ∈ rotationIdeal, rotationCurrent.bracket x y ≠ 0) ∧
      ∀ J, rotationCurrent.IsIdeal J → J ≤ rotationIdeal → J = ⊥ ∨ J = rotationIdeal := by
  refine ⟨⟨(![1, 0, 0], 0, 0), rfl, (![0, 1, 0], 0, 0), rfl, fun h => ?_⟩, fun J hJ hle => ?_⟩
  · have h2 := congrFun (congrArg Prod.fst h) 2
    simp [rotationCurrent, rotationBracket_apply, cross_apply] at h2
  rw [or_iff_not_imp_left]
  intro hne
  obtain ⟨x, hxJ, hx0⟩ := (Submodule.ne_bot_iff _).1 hne
  -- an even element of `J` that is not zero
  obtain ⟨a, ha, ha0⟩ : ∃ a : Fin 3 → ℚ, (a, 0, 0) ∈ J ∧ a ≠ 0 := by
    obtain ⟨⟨a, b, t⟩, ⟨haJ, ha⟩, ⟨a', b', t'⟩, ⟨hbJ, hb⟩, hab⟩ := Submodule.mem_sup.1 (hJ.1 hxJ)
    obtain ⟨rfl, rfl⟩ := Prod.mk_eq_zero.1 (mem_rotationPart_zero.1 ha)
    obtain rfl : a' = 0 := mem_rotationPart_one.1 hb
    obtain rfl : t' = 0 := hle hbJ
    by_cases h : a = 0
    · refine ⟨b', by simpa [rotationCurrent, rotationBracket_apply] using hJ.2 (0, 0, 1) _ hbJ, ?_⟩
      rintro rfl
      exact hx0 (by simp [← hab, h])
    · exact ⟨a, haJ, h⟩
  -- hence all even elements
  have heven : ∀ d : Fin 3 → ℚ, (d, 0, 0) ∈ J := by
    intro d
    have h1 := J.add_mem (hJ.2 (a, 0, 0) _ (hJ.2 (d, 0, 0) _ ha)) (J.smul_mem (a ⬝ᵥ d) ha)
    have h2 : rotationCurrent.bracket (a, 0, 0) (rotationCurrent.bracket (d, 0, 0) (a, 0, 0)) +
        (a ⬝ᵥ d) • (a, 0, 0) = (a ⬝ᵥ a) • ((d, 0, 0) : (Fin 3 → ℚ) × (Fin 3 → ℚ) × ℚ) := by
      ext l
      · fin_cases l <;>
          simp [rotationCurrent, rotationBracket_apply, cross_apply, dotProduct, Fin.sum_univ_three,
            Matrix.vecHead, Matrix.vecTail] <;>
          ring
      · simp [rotationCurrent, rotationBracket_apply]
      · simp [rotationCurrent, rotationBracket_apply]
    have h3 : a ⬝ᵥ a ≠ 0 := fun h => ha0 (dotProduct_self_eq_zero.1 h)
    rw [h2] at h1
    simpa [smul_smul, inv_mul_cancel₀ h3] using J.smul_mem (a ⬝ᵥ a)⁻¹ h1
  -- and all odd elements of the ideal
  have hodd : ∀ c d : Fin 3 → ℚ, (0, crossProduct c d, 0) ∈ J := fun c d => by
    simpa [rotationCurrent, rotationBracket_apply] using hJ.2 (0, c, 0) _ (heven d)
  refine le_antisymm hle fun ⟨a, b, t⟩ hx => ?_
  obtain rfl : t = 0 := hx
  have h := J.add_mem (heven a) (J.add_mem (J.smul_mem (b 0) (hodd ![0, 1, 0] ![0, 0, 1]))
    (J.add_mem (J.smul_mem (b 1) (hodd ![0, 0, 1] ![1, 0, 0]))
      (J.smul_mem (b 2) (hodd ![1, 0, 0] ![0, 1, 0]))))
  convert h using 1
  ext l
  · simp
  · fin_cases l <;> simp [cross_apply]
  · simp

/-- The elements `b ξ` form an ideal of the Lie superalgebra of the elements `a + b ξ`: they are a
proper nonzero graded subspace of it that is stable under the brackets with its elements. -/
theorem oddPart_rotationIdeal_stable {x y : (Fin 3 → ℚ) × (Fin 3 → ℚ) × ℚ}
    (hx : x ∈ rotationIdeal) (hy : y ∈ rotationIdeal) (hy1 : y.1 = 0) :
    (rotationCurrent.bracket x y).1 = 0 := by
  obtain ⟨a, b, t⟩ := x
  obtain ⟨a', b', t'⟩ := y
  obtain rfl : t = 0 := hx
  obtain rfl : t' = 0 := hy
  obtain rfl : a' = 0 := hy1
  simp [rotationCurrent, rotationBracket_apply]

end Published2.LieSuper
