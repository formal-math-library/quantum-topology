/-
The augmentation variety of the figure-eight knot at `U = 1`.
-/
import Canon.Lemmas.AlgebraicSet.Hypersurface
import Canon.Lemmas.Braid.ClosedBraid.FigureEight
import Canon.Lemmas.KnotContact.AugmentationSet
import Canon.Lemmas.KnotContact.FigureEightPolynomial
import Canon.Lemmas.KnotContact.TrefoilAugmentation
import Canon.Lemmas.NgDGA.Markov
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FieldSimp

/-!
# The augmentation polynomial of the three-strand figure-eight knot

For `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹` at `U = 1` the cords of an augmentation are rational in the product `z`
of those from the first strand to the last and from the last to the middle one. This is a root of
a cubic and the longitude gives `λ` as a rational function of it; eliminating `z` gives the
polynomial of the figure-eight knot. As the twist of a braid is valid, a character with the two
matrix equations is fixed by the twist, so these equations suffice for the converse.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `KnotContact.purePart_slice_figureEightWord`: the two-dimensional part of the slice;
* `KnotContact.isSlicedAugmentationPolynomial_figureEightWord`: its polynomial;
* `KnotContact.eq_figureEightPoly_or_eq_neg`: it is unique up to sign.
-/

noncomputable section

namespace KnotContact

open NgDGA MvPolynomial

section Twist

variable {R : Type*} [CommRing R]

/-- A character with the two matrix equations of a valid twist is fixed by it, as the weights of
the cords are units. -/
theorem Augments.of_left_right {ι : Type*} [DecidableEq ι] [Fintype ι] {w : Weight R ι}
    {t : Twist R ι} {ε : CordAlg R ι →ₐ[R] R} (ht : t.IsValid w)
    (hα : ∀ i j, i ≠ j → IsUnit (w.α i j))
    (hl : w.mH.map ε = t.L.map ε * w.mA.map ε) (hr : w.mA.map ε = w.mH.map ε * t.R'.map ε) :
    Augments w t ε := by
  refine ⟨?_, hl, hr⟩
  ext ⟨⟨i, j⟩, hij⟩
  have h := congrArg (fun M => M.map ε) ht.mapA
  simp only [Matrix.map_mul] at h
  rw [← hl, ← hr] at h
  have e := congrFun (congrFun h i) j
  simp only [Weight.mA, weighted, Matrix.map_apply, dif_neg (show i ≠ j from hij), map_smul,
    smul_eq_mul] at e
  simpa using (hα i j hij).mul_left_cancel e

/-- The twist of `σ₀ σ₁⁻¹` on three strands. -/
def halfTwist (R : Type*) [CommRing R] : Twist R (Fin 3) :=
  swapTwist R (p := (0 : Fin 3)) (q := 1) (by decide) *
    swapTwist R (p := (2 : Fin 3)) (q := 1) (by decide)

/-- The word `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹` on three strands. -/
def figureEightWord : List (Fin (3 - 1) × Bool) :=
  [(0, true), (1, false), (0, true), (1, false)]

/-- The twist of `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹` is the square of that of `σ₀ σ₁⁻¹`. -/
theorem braidTwist_figureEightWord :
    (braidTwist R 3 (Braid.BraidGroup.mk 3 (FreeGroup.mk figureEightWord)) : Twist R (Fin 3)) =
      halfTwist R * halfTwist R := by
  rw [figureEightWord, Braid.ClosedBraid.mk_figureEightWord, map_mul, map_mul, map_mul,
    Units.val_mul, Units.val_mul, Units.val_mul, braidTwist_σ, braidTwist_σ_inv, mul_assoc]
  rfl

/-- The character with the given values on the six cords. -/
def cordChar (a b p q r s : R) : CordAlg R (Fin 3) →ₐ[R] R :=
  FreeAlgebra.lift R fun x => !![0, a, b; p, 0, q; r, s, 0] x.1.1 x.1.2

/-- Every character of the cords on three strands is given by six values. -/
theorem exists_eq_cordChar (ε : CordAlg R (Fin 3) →ₐ[R] R) :
    ∃ a b p q r s, ε = cordChar a b p q r s := by
  refine ⟨ε (FreeAlgebra.ι R ⟨((0 : Fin 3), (1 : Fin 3)), by decide⟩),
    ε (FreeAlgebra.ι R ⟨((0 : Fin 3), (2 : Fin 3)), by decide⟩),
    ε (FreeAlgebra.ι R ⟨((1 : Fin 3), (0 : Fin 3)), by decide⟩),
    ε (FreeAlgebra.ι R ⟨((1 : Fin 3), (2 : Fin 3)), by decide⟩),
    ε (FreeAlgebra.ι R ⟨((2 : Fin 3), (0 : Fin 3)), by decide⟩),
    ε (FreeAlgebra.ι R ⟨((2 : Fin 3), (1 : Fin 3)), by decide⟩), ?_⟩
  ext ⟨⟨i, j⟩, hij⟩
  fin_cases i <;> fin_cases j <;> simp at hij <;> simp [cordChar]

variable (a b p q r s : R)

/-- The effect of `σ₀ σ₁⁻¹` on the six values. -/
theorem cordChar_comp_halfTwist :
    (cordChar a b p q r s).comp (halfTwist R).φ =
      cordChar (q - b * p) (b * p * r - p - q * r) (s - a * r) (-r) (a * b * r - a - b * s)
        (-b) := by
  ext ⟨⟨i, j⟩, hij⟩
  fin_cases i <;> fin_cases j <;> simp at hij <;>
    simp [halfTwist, Twist.mul_φ, swapTwist, swapVal, cordChar, Equiv.swap_apply_def] <;> ring

/-- The left matrix of `σ₀ σ₁⁻¹` at the six values. -/
theorem halfTwist_L_map :
    (halfTwist R).L.map (cordChar a b p q r s) = !![-p, 1, 0; 0, 0, 1; 1, 0, -b] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [halfTwist, Twist.mul_L, swapTwist, swapMat, swapVal, cordChar, Matrix.mul_apply,
      Fin.sum_univ_three, Equiv.swap_apply_def]

/-- The right matrix of `σ₀ σ₁⁻¹` at the six values. -/
theorem halfTwist_R'_map :
    (halfTwist R).R'.map (cordChar a b p q r s) = !![-a, 0, 1; 1, 0, 0; 0, 1, -r] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [halfTwist, Twist.mul_R', swapTwist, swapMat, swapVal, cordChar, Matrix.mul_apply,
      Fin.sum_univ_three, Equiv.swap_apply_def]

/-- The left matrix of `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹` scaled by `c` on the first strand. -/
def leftValue (c : R) : Matrix (Fin 3) (Fin 3) R :=
  !![c, 0, 0; 0, 1, 0; 0, 0, 1] *
    (!![-(s - a * r), 1, 0; 0, 0, 1; 1, 0, -(b * p * r - p - q * r)] *
      !![-p, 1, 0; 0, 0, 1; 1, 0, -b])

/-- The right matrix of `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹` scaled by `c⁻¹ = ci` on the first
strand. -/
def rightValue (ci : R) : Matrix (Fin 3) (Fin 3) R :=
  !![-a, 0, 1; 1, 0, 0; 0, 1, -r] *
    !![-(q - b * p), 0, 1; 1, 0, 0; 0, 1, -(a * b * r - a - b * s)] *
      !![ci, 0, 0; 0, 1, 0; 0, 0, 1]

/-- A cord matrix at the six values. -/
def cordValue (d y : R) : Matrix (Fin 3) (Fin 3) R :=
  !![d, a, b; -(y * p), d, q; -(y * r), -(y * s), d]

/-- The cord matrix `A` at the six values. -/
theorem augWeight_mA_map (μ V : R) :
    (augWeight μ 1 V 3).mA.map (cordChar a b p q r s) =
      cordValue a b p q r s (1 - V * μ) (V * μ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Weight.mA, augWeight, weighted, cordChar, cordValue]

/-- The cord matrix `Â` at the six values. -/
theorem augWeight_mH_map (μ V : R) :
    (augWeight μ 1 V 3).mH.map (cordChar a b p q r s) = cordValue a b p q r s (1 - μ) μ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Weight.mH, augWeight, weighted, cordChar, cordValue]

/-- The left matrix of the scaled twist at the six values. -/
theorem scaled_L_map (c : Rˣ) :
    (halfTwist R * halfTwist R * scaleTwist ![c, 1, 1]).L.map (cordChar a b p q r s) =
      leftValue a b p q r s c := by
  rw [Twist.mul_L, Twist.mul_L, Matrix.map_mul, Matrix.map_mul, Matrix.map_map, Matrix.map_map,
    ← AlgHom.coe_comp, ← AlgHom.coe_comp, cordChar_comp_halfTwist, halfTwist_L_map,
    halfTwist_L_map, leftValue]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [scaleTwist]

/-- The right matrix of the scaled twist at the six values. -/
theorem scaled_R'_map (c : Rˣ) :
    (halfTwist R * halfTwist R * scaleTwist ![c, 1, 1]).R'.map (cordChar a b p q r s) =
      rightValue a b p q r s ((c⁻¹ : Rˣ) : R) := by
  rw [Twist.mul_R', Twist.mul_R', Matrix.map_mul, Matrix.map_mul, Matrix.map_map, Matrix.map_map,
    ← AlgHom.coe_comp, ← AlgHom.coe_comp, cordChar_comp_halfTwist, halfTwist_R'_map,
    halfTwist_R'_map, rightValue]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [scaleTwist]

/-- An augmenting character satisfies the two matrix equations and two of the fixed-point
equations. -/
theorem equations_of_augments {a b p q r s : R} {c μ V : Rˣ}
    (h : Augments (augWeight (μ : R) 1 V 3) (halfTwist R * halfTwist R * scaleTwist ![c, 1, 1])
      (cordChar a b p q r s)) :
    cordValue a b p q r s (1 - μ) μ = leftValue a b p q r s c *
        cordValue a b p q r s (1 - V * μ) (V * μ) ∧
      cordValue a b p q r s (1 - V * μ) (V * μ) = cordValue a b p q r s (1 - μ) μ *
        rightValue a b p q r s ((c⁻¹ : Rˣ) : R) ∧
      q = -(a * b * r - a - b * s) ∧ s = -(b * p * r - p - q * r) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := h.left
    rwa [augWeight_mH_map, augWeight_mA_map, scaled_L_map] at this
  · have := h.right
    rwa [augWeight_mH_map, augWeight_mA_map, scaled_R'_map] at this
  · have e := DFunLike.congr_fun h.fix
      (FreeAlgebra.ι R ⟨((1 : Fin 3), (2 : Fin 3)), by decide⟩)
    simp only [Twist.mul_φ, ← AlgHom.comp_assoc, cordChar_comp_halfTwist] at e
    simpa [scaleTwist, cordChar] using e.symm
  · have e := DFunLike.congr_fun h.fix
      (FreeAlgebra.ι R ⟨((2 : Fin 3), (1 : Fin 3)), by decide⟩)
    simp only [Twist.mul_φ, ← AlgHom.comp_assoc, cordChar_comp_halfTwist] at e
    simpa [scaleTwist, cordChar] using e.symm

end Twist

section Elimination

variable {K : Type*} [Field K]

/-- The cubic of the product of the two cords, at `w = V μ`. -/
def cordCubic (m w z : K) : K :=
  -((1 - m - w * z) * (w - 1 - w ^ 2 * z) * (1 - w * z)) -
      z * (m * w ^ 2 * (1 - m - w * z) + (w - 1 - w ^ 2 * z)) + m * w * z

/-- The equation that gives `λ` from the root of the cubic, at `w = V μ`. -/
def longitudeQuadratic (l m w z : K) : K :=
  (l * w + 1) * (w ^ 2 * z ^ 2 + (m * w - 2 * w + 1) * z) + l * (w - 1) + 1 - m

/-- The equations of an augmentation give a common root of the cubic and the quadratic. -/
theorem exists_root_of_equations {l m V c ci : K} (hc : c * V = l) {a b p q r s : K}
    (hL : cordValue a b p q r s (1 - m) m =
      leftValue a b p q r s c * cordValue a b p q r s (1 - V * m) (V * m))
    (hR : cordValue a b p q r s (1 - V * m) (V * m) =
      cordValue a b p q r s (1 - m) m * rightValue a b p q r s ci)
    (hfq : q = -(a * b * r - a - b * s)) (hfs : s = -(b * p * r - p - q * r)) :
    ∃ z, cordCubic m (V * m) z = 0 ∧ longitudeQuadratic l m (V * m) z = 0 := by
  have l12 := congrFun (congrFun hL 1) 2
  have l22 := congrFun (congrFun hL 2) 2
  have l02 := congrFun (congrFun hL 0) 2
  have r01 := congrFun (congrFun hR 0) 1
  have r11 := congrFun (congrFun hR 1) 1
  have r21 := congrFun (congrFun hR 2) 1
  simp [cordValue, leftValue, rightValue, Matrix.mul_apply, Fin.sum_univ_three]
    at l12 l22 l02 r01 r11 r21
  set w := V * m with hw
  have hq : q = w * b := by linear_combination l12
  have hr : r = w * s := by linear_combination r21
  subst hq hr
  have ha : a = 1 - m - w * (b * s) := by linear_combination r01
  subst ha
  have hp : m * p = w - 1 - w ^ 2 * (b * s) := by linear_combination r11
  have hH : b * (w - p) = 1 - m - w * (b * s) := by
    linear_combination -l22 + w * b * hfs
  have hcub : cordCubic m w (b * s) = 0 := by
    rw [cordCubic]
    linear_combination w * m * hH - (m * w - (w - 1 - w ^ 2 * (b * s))) * hfq + w * b * hp
  refine ⟨b * s, hcub, ?_⟩
  have hK : c * (b * s * (p - w) * ((1 - m - w * (b * s)) * w - 1) + w - 1) + b = 0 := by
    linear_combination l02
  rw [cordCubic] at hcub
  rw [longitudeQuadratic, ← hc]
  linear_combination m * V * hK - hfq - c * V * hcub -
    c * V * (b * s * ((1 - m - w * (b * s)) * w - 1)) * hp

/-- The left matrix equation at a common root. -/
theorem left_equation_of_root {m w c z b s : K} (hm : m ≠ 0) (hw : w ≠ 0)
    (hC : cordCubic m w z = 0) (hb : b = ((1 - m - w * z) * (1 - w * z) + z) / w)
    (hs : s = (w - 1 - w ^ 2 * z) / m * (1 - w * z) + w ^ 2 * z) (hbs : b * s = z)
    (hcz : c * (z * ((w - 1 - w ^ 2 * z) / m - w) * ((1 - m - w * z) * w - 1) + w - 1) + b = 0)
    (hden : z * ((w - 1 - w ^ 2 * z) / m - w) * ((1 - m - w * z) * w - 1) + w - 1 ≠ 0) :
    cordValue (1 - m - w * z) b ((w - 1 - w ^ 2 * z) / m) (w * b) (w * s) s (1 - m) m =
      leftValue (1 - m - w * z) b ((w - 1 - w ^ 2 * z) / m) (w * b) (w * s) s c *
        cordValue (1 - m - w * z) b ((w - 1 - w ^ 2 * z) / m) (w * b) (w * s) s (1 - w) w := by
  rw [cordCubic] at hC
  rw [← sub_eq_zero]
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [cordValue, leftValue, Matrix.sub_apply,
    Matrix.zero_apply, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one]
  · refine (mul_eq_zero.1 ?_).resolve_left hden
    linear_combination (norm := (field_simp; ring1))
      (z ^ 2 * w ^ 4 * s / m + z * w ^ 3 * s - 2 * z * w ^ 3 * s / m + 2 * z * w ^ 2 * s / m +
        w * s + w ^ 2 * s / m - 2 * w * s / m + s / m) * hcz + (-z ^ 2 * w ^ 4 / m - z * w ^ 3 +
        2 * z * w ^ 3 / m - 2 * z * w ^ 2 / m - w - w ^ 2 / m + 2 * w / m - 1 / m) * hbs +
        (-1) * hC
  · refine (mul_eq_zero.1 ?_).resolve_left hden
    linear_combination (norm := (field_simp; ring1))
      (-z ^ 3 * w ^ 5 * s / m - 2 * z ^ 2 * w ^ 4 * s + 3 * z ^ 2 * w ^ 4 * s / m -
        2 * z ^ 2 * w ^ 3 * s / m - z * m * w ^ 3 * s + 3 * z * w ^ 3 * s - 2 * z * w ^ 2 * s -
        3 * z * w ^ 3 * s / m + 4 * z * w ^ 2 * s / m - z * w * s / m - w ^ 2 * s + 2 * w * s +
        w ^ 2 * s / m - 2 * w * s / m + s / m) * hcz + (z ^ 3 * w ^ 5 / m + 2 * z ^ 2 * w ^ 4 -
        3 * z ^ 2 * w ^ 4 / m + 2 * z ^ 2 * w ^ 3 / m + z * m * w ^ 3 - 3 * z * w ^ 3 +
        2 * z * w ^ 2 + 3 * z * w ^ 3 / m - 4 * z * w ^ 2 / m + z * w / m + w ^ 2 - 2 * w -
        w ^ 2 / m + 2 * w / m - 1 / m) * hbs + (-1) * hC
  · refine (mul_eq_zero.1 ?_).resolve_left hden
    linear_combination (norm := (field_simp; ring1))
      (z ^ 2 * w ^ 4 * b * s / m + 2 * z * w ^ 3 * b * s - 2 * z * w ^ 3 * b * s / m +
        2 * z * w ^ 2 * b * s / m + m * w ^ 2 * b * s - 2 * w ^ 2 * b * s + 2 * w * b * s + w -
        1 + w ^ 2 * b * s / m - 2 * w * b * s / m + b * s / m) * hcz + (-z ^ 2 * w ^ 4 * b / m -
        2 * z * w ^ 3 * b + 2 * z * w ^ 3 * b / m - 2 * z * w ^ 2 * b / m - m * w ^ 2 * b +
        2 * w ^ 2 * b - 2 * w * b - w ^ 2 * b / m + 2 * w * b / m - b / m) * hbs
  · linear_combination (norm := (field_simp; ring1))
      (-w ^ 2) * hbs
  · linear_combination (norm := (field_simp; ring1))
      (-w) * hbs
  · ring
  · linear_combination (norm := (field_simp; ring1))
      (-z ^ 2 * w ^ 5 / m - z * w ^ 4 - z * w ^ 5 * b * s / m + 3 * z * w ^ 4 / m -
        2 * z * w ^ 3 / m - w ^ 4 * b * s + w ^ 3 - w ^ 2 + w ^ 4 * b * s / m -
        w ^ 3 * b * s / m - 2 * w ^ 3 / m + 3 * w ^ 2 / m - w / m) * hbs + (-m * w) * hs +
        (-w / m) * hC
  · linear_combination (norm := (field_simp; ring1))
      (z * w ^ 3 - z * w ^ 4 * b * s / m + m * w ^ 2 - w ^ 3 * b * s - 2 * w ^ 2 + w +
        w ^ 3 * b * s / m - w ^ 2 * b * s / m) * hbs + (-m) * hs
  · linear_combination (norm := (field_simp; ring1))
      (-z * w ^ 4 * b / m - w ^ 3 * b + w ^ 3 * b / m - w ^ 2 * b / m) * hbs +
        (-z ^ 2 * w ^ 4 / m - z * w ^ 3 + 2 * z * w ^ 3 / m - 2 * z * w ^ 2 / m - w - w ^ 2 / m +
        2 * w / m - 1 / m) * hb + (-z * w / m + 1 / m - 1 / (m * w)) * hC

/-- The right matrix equation at a common root. -/
theorem right_equation_of_root {m w c z b s : K} (hm : m ≠ 0) (hw : w ≠ 0) (hc : c ≠ 0)
    (hC : cordCubic m w z = 0) (hb : b = ((1 - m - w * z) * (1 - w * z) + z) / w)
    (hs : s = (w - 1 - w ^ 2 * z) / m * (1 - w * z) + w ^ 2 * z) (hbs : b * s = z)
    (hcz : c * (z * ((w - 1 - w ^ 2 * z) / m - w) * ((1 - m - w * z) * w - 1) + w - 1) + b = 0)
    (hden : z * ((w - 1 - w ^ 2 * z) / m - w) * ((1 - m - w * z) * w - 1) + w - 1 ≠ 0) :
    cordValue (1 - m - w * z) b ((w - 1 - w ^ 2 * z) / m) (w * b) (w * s) s (1 - w) w =
      cordValue (1 - m - w * z) b ((w - 1 - w ^ 2 * z) / m) (w * b) (w * s) s (1 - m) m *
        rightValue (1 - m - w * z) b ((w - 1 - w ^ 2 * z) / m) (w * b) (w * s) s c⁻¹ := by
  have hcden := mul_ne_zero hc hden
  rw [cordCubic] at hC
  rw [← sub_eq_zero]
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [cordValue, rightValue, Matrix.sub_apply,
    Matrix.zero_apply, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one]
  · refine (mul_eq_zero.1 ?_).resolve_left hcden
    linear_combination (norm := (field_simp; ring1))
      (-w + 1) * hcz + (-z ^ 5 * w ^ 7 / m - 4 * z ^ 4 * w ^ 6 + 4 * z ^ 4 * w ^ 6 / m -
        3 * z ^ 4 * w ^ 5 / m - 6 * z ^ 3 * m * w ^ 5 + 12 * z ^ 3 * w ^ 5 - 9 * z ^ 3 * w ^ 4 -
        6 * z ^ 3 * w ^ 5 / m + 8 * z ^ 3 * w ^ 4 / m - 3 * z ^ 3 * w ^ 3 / m -
        4 * z ^ 2 * m ^ 2 * w ^ 4 + 12 * z ^ 2 * m * w ^ 4 - 9 * z ^ 2 * m * w ^ 3 -
        13 * z ^ 2 * w ^ 4 + 17 * z ^ 2 * w ^ 3 - 6 * z ^ 2 * w ^ 2 + 4 * z ^ 2 * w ^ 4 / m -
        7 * z ^ 2 * w ^ 3 / m + 4 * z ^ 2 * w ^ 2 / m - z ^ 2 * w / m - z * m ^ 3 * w ^ 3 +
        4 * z * m ^ 2 * w ^ 3 - 3 * z * m ^ 2 * w ^ 2 - 8 * z * m * w ^ 3 + 10 * z * m * w ^ 2 -
        3 * z * m * w + 6 * z * w ^ 3 - 10 * z * w ^ 2 + 5 * z * w - z - z * w ^ 3 / m +
        2 * z * w ^ 2 / m - z * w / m - m ^ 2 * w ^ 2 + m ^ 2 * w + 2 * m * w ^ 2 - 3 * m * w +
        m - w ^ 2 + 2 * w - 1) * hb + (-z ^ 4 * w ^ 4 / m - 3 * z ^ 3 * w ^ 3 +
        3 * z ^ 3 * w ^ 3 / m - 2 * z ^ 3 * w ^ 2 / m - 3 * z ^ 2 * m * w ^ 2 +
        7 * z ^ 2 * w ^ 2 - 4 * z ^ 2 * w - 3 * z ^ 2 * w ^ 2 / m + 3 * z ^ 2 * w / m -
        z ^ 2 / m - z * m ^ 2 * w + 5 * z * m * w - 2 * z * m - 5 * z * w + 4 * z - z / w +
        z * w / m - z / m + m ^ 2 - 2 * m + m / w + 1 - 1 / w) * hC
  · linear_combination (norm := (field_simp; ring1))
      (w) * hbs
  · linear_combination (norm := (field_simp; ring1))
      (z ^ 2 * w ^ 3 + 2 * z * m * w ^ 2 + z * w ^ 3 * b * s - 3 * z * w ^ 2 + z * w +
        m ^ 2 * w + m * w ^ 2 * b * s - 3 * m * w + m - w ^ 2 * b * s + w * b * s + 2 * w -
        1) * hbs + (1) * hb + (1 / w) * hC
  · refine (mul_eq_zero.1 ?_).resolve_left hcden
    linear_combination (norm := (field_simp; ring1))
      (z * w ^ 3 / m - w ^ 2 / m + w / m) * hcz + (z ^ 6 * w ^ 9 / m ^ 2 +
        4 * z ^ 5 * w ^ 8 / m - 5 * z ^ 5 * w ^ 8 / m ^ 2 + 4 * z ^ 5 * w ^ 7 / m ^ 2 +
        6 * z ^ 4 * w ^ 7 - 16 * z ^ 4 * w ^ 7 / m + 12 * z ^ 4 * w ^ 6 / m +
        10 * z ^ 4 * w ^ 7 / m ^ 2 - 15 * z ^ 4 * w ^ 6 / m ^ 2 + 6 * z ^ 4 * w ^ 5 / m ^ 2 +
        4 * z ^ 3 * m * w ^ 6 - 18 * z ^ 3 * w ^ 6 + 12 * z ^ 3 * w ^ 5 + 25 * z ^ 3 * w ^ 6 / m -
        35 * z ^ 3 * w ^ 5 / m + 12 * z ^ 3 * w ^ 4 / m - 10 * z ^ 3 * w ^ 6 / m ^ 2 +
        21 * z ^ 3 * w ^ 5 / m ^ 2 - 15 * z ^ 3 * w ^ 4 / m ^ 2 + 4 * z ^ 3 * w ^ 3 / m ^ 2 +
        z ^ 2 * m ^ 2 * w ^ 5 - 8 * z ^ 2 * m * w ^ 5 + 4 * z ^ 2 * m * w ^ 4 +
        20 * z ^ 2 * w ^ 5 - 25 * z ^ 2 * w ^ 4 + 6 * z ^ 2 * w ^ 3 - 19 * z ^ 2 * w ^ 5 / m +
        37 * z ^ 2 * w ^ 4 / m - 22 * z ^ 2 * w ^ 3 / m + 4 * z ^ 2 * w ^ 2 / m +
        5 * z ^ 2 * w ^ 5 / m ^ 2 - 13 * z ^ 2 * w ^ 4 / m ^ 2 + 12 * z ^ 2 * w ^ 3 / m ^ 2 -
        5 * z ^ 2 * w ^ 2 / m ^ 2 + z ^ 2 * w / m ^ 2 - z * m ^ 2 * w ^ 4 + 5 * z * m * w ^ 4 -
        5 * z * m * w ^ 3 - 10 * z * w ^ 4 + 17 * z * w ^ 3 - 7 * z * w ^ 2 + 7 * z * w ^ 4 / m -
        17 * z * w ^ 3 / m + 12 * z * w ^ 2 / m - 3 * z * w / m - z * w ^ 4 / m ^ 2 +
        3 * z * w ^ 3 / m ^ 2 - 3 * z * w ^ 2 / m ^ 2 + z * w / m ^ 2 - m * w ^ 3 + m * w ^ 2 +
        2 * w ^ 3 - 4 * w ^ 2 + 2 * w - w ^ 3 / m + 3 * w ^ 2 / m - 2 * w / m) * hb +
        (z ^ 5 * w ^ 6 / m ^ 2 + 3 * z ^ 4 * w ^ 5 / m - 4 * z ^ 4 * w ^ 5 / m ^ 2 +
        3 * z ^ 4 * w ^ 4 / m ^ 2 + 3 * z ^ 3 * w ^ 4 - 10 * z ^ 3 * w ^ 4 / m +
        6 * z ^ 3 * w ^ 3 / m + 6 * z ^ 3 * w ^ 4 / m ^ 2 - 8 * z ^ 3 * w ^ 3 / m ^ 2 +
        3 * z ^ 3 * w ^ 2 / m ^ 2 + z ^ 2 * m * w ^ 3 - 8 * z ^ 2 * w ^ 3 + 3 * z ^ 2 * w ^ 2 +
        12 * z ^ 2 * w ^ 3 / m - 13 * z ^ 2 * w ^ 2 / m + 3 * z ^ 2 * w / m -
        4 * z ^ 2 * w ^ 3 / m ^ 2 + 7 * z ^ 2 * w ^ 2 / m ^ 2 - 4 * z ^ 2 * w / m ^ 2 +
        z ^ 2 / m ^ 2 - 2 * z * m * w ^ 2 + 7 * z * w ^ 2 - 5 * z * w - 6 * z * w ^ 2 / m +
        9 * z * w / m - 3 * z / m + z * w ^ 2 / m ^ 2 - 2 * z * w / m ^ 2 + z / m ^ 2 + m * w -
        2 * w + 2 + w / m - 2 / m) * hC
  · linear_combination (norm := (field_simp; ring1))
      (w ^ 2) * hbs
  · linear_combination (norm := (field_simp; ring1))
      (z * w ^ 4 * b * s - z * w ^ 2 + m * w ^ 3 * b * s - m * w - w ^ 3 * b * s +
        w ^ 2 * b * s + 2 * w - 1) * hbs + (w) * hb
  · refine (mul_eq_zero.1 ?_).resolve_left hcden
    linear_combination (norm := (field_simp; ring1))
      (-w ^ 2 * s) * hcz + (-z ^ 5 * w ^ 8 / m - 4 * z ^ 4 * w ^ 7 + 4 * z ^ 4 * w ^ 7 / m -
        4 * z ^ 4 * w ^ 6 / m - 6 * z ^ 3 * m * w ^ 6 + 12 * z ^ 3 * w ^ 6 - 12 * z ^ 3 * w ^ 5 -
        6 * z ^ 3 * w ^ 6 / m + 12 * z ^ 3 * w ^ 5 / m - 6 * z ^ 3 * w ^ 4 / m -
        4 * z ^ 2 * m ^ 2 * w ^ 5 + 12 * z ^ 2 * m * w ^ 5 - 12 * z ^ 2 * m * w ^ 4 -
        13 * z ^ 2 * w ^ 5 + 25 * z ^ 2 * w ^ 4 - 12 * z ^ 2 * w ^ 3 + 4 * z ^ 2 * w ^ 5 / m -
        12 * z ^ 2 * w ^ 4 / m + 12 * z ^ 2 * w ^ 3 / m - 4 * z ^ 2 * w ^ 2 / m -
        z * m ^ 3 * w ^ 4 + 4 * z * m ^ 2 * w ^ 4 - 4 * z * m ^ 2 * w ^ 3 - 8 * z * m * w ^ 4 +
        14 * z * m * w ^ 3 - 6 * z * m * w ^ 2 + 6 * z * w ^ 4 - 16 * z * w ^ 3 + 14 * z * w ^ 2 -
        4 * z * w - z * w ^ 4 / m + 4 * z * w ^ 3 / m - 6 * z * w ^ 2 / m + 4 * z * w / m -
        z / m - m ^ 2 * w ^ 3 + m ^ 2 * w ^ 2 + 2 * m * w ^ 3 - 4 * m * w ^ 2 + 2 * m * w -
        w ^ 3 + 4 * w ^ 2 - 3 * w + 1) * hbs + (-z ^ 3 * w ^ 4 / m - 2 * z ^ 2 * w ^ 3 +
        z ^ 2 * w ^ 3 / m - 2 * z ^ 2 * w ^ 2 / m - z * m * w ^ 2 + z * w ^ 2 - 2 * z * w +
        z * w / m - z / m + 1) * hC
  · ring
  · linear_combination (norm := (field_simp; ring1))
      (z * w ^ 3 * s + m * w ^ 2 * s - w ^ 2 * s + w * s) * hbs + (z ^ 2 * w ^ 3 +
        2 * z * m * w ^ 2 - 2 * z * w ^ 2 + z * w + m ^ 2 * w - 2 * m * w + m + w) * hs +
        (z * w ^ 2 / m + w - w / m) * hC

/-- A common root of the cubic and the quadratic gives the equations of an augmentation. -/
theorem exists_equations_of_root {l m V c z : K} (hm : m ≠ 0) (hV : V ≠ 0) (hc0 : c ≠ 0)
    (hc : c * V = l) (hz : z ≠ 0) (hC : cordCubic m (V * m) z = 0)
    (hE : longitudeQuadratic l m (V * m) z = 0) :
    ∃ a b p q r s : K, cordValue a b p q r s (1 - m) m =
        leftValue a b p q r s c * cordValue a b p q r s (1 - V * m) (V * m) ∧
      cordValue a b p q r s (1 - V * m) (V * m) =
        cordValue a b p q r s (1 - m) m * rightValue a b p q r s c⁻¹ := by
  rw [longitudeQuadratic, ← hc] at hE
  obtain ⟨w, hw⟩ : ∃ w, w = V * m := ⟨_, rfl⟩
  rw [← hw] at hC hE ⊢
  have hC' := hC
  rw [cordCubic] at hC
  have hw0 : w ≠ 0 := hw ▸ mul_ne_zero hV hm
  obtain ⟨b, hb⟩ : ∃ b, b = ((1 - m - w * z) * (1 - w * z) + z) / w := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = (w - 1 - w ^ 2 * z) / m * (1 - w * z) + w ^ 2 * z := ⟨_, rfl⟩
  have hbs : b * s = z := by
    rw [hb, hs]
    field_simp
    linear_combination (w * z - 1) * hC
  have hb0 : b ≠ 0 := left_ne_zero_of_mul (hbs ▸ hz)
  have hcz : c * (z * ((w - 1 - w ^ 2 * z) / m - w) * ((1 - m - w * z) * w - 1) + w - 1) + b =
      0 := by
    refine (mul_eq_zero.1 ?_).resolve_left (mul_ne_zero hm hV)
    rw [hb]
    subst hw
    field_simp
    linear_combination hE + c * V * hC
  have hden : z * ((w - 1 - w ^ 2 * z) / m - w) * ((1 - m - w * z) * w - 1) + w - 1 ≠ 0 :=
    fun h => hb0 (by rwa [h, mul_zero, zero_add] at hcz)
  refine ⟨1 - m - w * z, b, (w - 1 - w ^ 2 * z) / m, w * b, w * s, s, ?_, ?_⟩
  · exact left_equation_of_root hm hw0 hC' hb hs hbs hcz hden
  · exact right_equation_of_root hm hw0 hc0 hC' hb hs hbs hcz hden

/-- The two coefficients of the elimination identity. -/
theorem quadratic_mul_eq (l m V z : K) :
    longitudeQuadratic l m (V * m) z *
      (((l ^ 2 * m ^ 4 * V ^ 5 + l * m ^ 5 * V ^ 5 + l * m ^ 3 * V ^ 4 + m ^ 4 * V ^ 4) * z ^ 2 +
        (2 * l ^ 2 * m ^ 4 * V ^ 4 - 2 * l ^ 2 * m ^ 3 * V ^ 4 + l ^ 2 * m ^ 2 * V ^ 3 +
        l * m ^ 5 * V ^ 4 - 2 * l * m ^ 4 * V ^ 4 + 4 * l * m ^ 3 * V ^ 3 -
        2 * l * m ^ 2 * V ^ 3 + l * m * V ^ 2 + m ^ 4 * V ^ 3 - 2 * m ^ 3 * V ^ 3 +
        2 * m ^ 2 * V ^ 2) * z) +
        (l ^ 2 * m ^ 4 * V ^ 3 - 2 * l ^ 2 * m ^ 3 * V ^ 3 + l ^ 2 * m ^ 2 * V ^ 3 +
        l ^ 2 * m ^ 2 * V ^ 2 - l * m ^ 4 * V ^ 3 + l * m ^ 3 * V ^ 3 + 2 * l * m ^ 3 * V ^ 2 -
        2 * l * m ^ 2 * V ^ 2 + l * m * V ^ 2 + 2 * l * m * V - l * V + m ^ 2 * V ^ 2 +
        m ^ 2 * V - 2 * m * V + 1)) =
      ((V * m - 1) * m ^ 2 * V ^ 2 * l ^ 3 +
          V * (1 - 2 * m + 2 * V ^ 2 * m ^ 4 - V ^ 2 * m ^ 5) * l ^ 2 +
        (-1 + 2 * V * m - 2 * V ^ 2 * m ^ 4 + V ^ 3 * m ^ 5) * l + m ^ 2 * V * (1 - m)) +
      ((l ^ 3 * m ^ 3 * V ^ 4 + l ^ 2 * m ^ 4 * V ^ 4 + 2 * l ^ 2 * m ^ 2 * V ^ 3 +
        2 * l * m ^ 3 * V ^ 3 + l * m * V ^ 2 + m ^ 2 * V ^ 2) * z +
        (l ^ 3 * m ^ 3 * V ^ 3 - l ^ 3 * m ^ 2 * V ^ 3 - l ^ 2 * m ^ 3 * V ^ 3 +
        3 * l ^ 2 * m ^ 2 * V ^ 2 - 2 * l ^ 2 * m * V ^ 2 - 2 * l * m ^ 2 * V ^ 2 +
        3 * l * m * V - l * V - m * V + 1)) * cordCubic m (V * m) z := by
  rw [longitudeQuadratic, cordCubic]
  ring

/-- A common root of the cubic and the quadratic gives a zero of the polynomial. -/
theorem polynomial_eq_zero_of_root {l m V z : K} (hC : cordCubic m (V * m) z = 0)
    (hE : longitudeQuadratic l m (V * m) z = 0) :
    (V * m - 1) * m ^ 2 * V ^ 2 * l ^ 3 +
        V * (1 - 2 * m + 2 * V ^ 2 * m ^ 4 - V ^ 2 * m ^ 5) * l ^ 2 +
      (-1 + 2 * V * m - 2 * V ^ 2 * m ^ 4 + V ^ 3 * m ^ 5) * l + m ^ 2 * V * (1 - m) = 0 := by
  have h := quadratic_mul_eq l m V z
  rw [hC, hE, zero_mul, mul_zero, add_zero] at h
  exact h.symm

open scoped Polynomial in
/-- A zero of the polynomial gives a common root, away from a hypersurface. -/
theorem exists_root_of_polynomial_eq_zero [IsAlgClosed K] {l m V : K} (hm : m ≠ 0) (hV : V ≠ 0)
    (h1 : l + m ≠ 0) (h2 : l * m * V + 1 ≠ 0)
    (hF : (V * m - 1) * m ^ 2 * V ^ 2 * l ^ 3 +
        V * (1 - 2 * m + 2 * V ^ 2 * m ^ 4 - V ^ 2 * m ^ 5) * l ^ 2 +
      (-1 + 2 * V * m - 2 * V ^ 2 * m ^ 4 + V ^ 3 * m ^ 5) * l + m ^ 2 * V * (1 - m) = 0) :
    ∃ z, cordCubic m (V * m) z = 0 ∧ longitudeQuadratic l m (V * m) z = 0 := by
  set w := V * m with hw
  have hw0 : w ≠ 0 := mul_ne_zero hV hm
  let P : K[X] := Polynomial.C (1 - m - w * 0) - Polynomial.C w * Polynomial.X
  let Q : K[X] := Polynomial.C (w - 1) - Polynomial.C (w ^ 2) * Polynomial.X
  let cub : K[X] := -(P * Q * (1 - Polynomial.C w * Polynomial.X)) -
    Polynomial.X * (Polynomial.C (m * w ^ 2) * P + Q) + Polynomial.C (m * w) * Polynomial.X
  let qua : K[X] := Polynomial.C (l * w + 1) *
    (Polynomial.C (w ^ 2) * Polynomial.X ^ 2 +
      Polynomial.C (m * w - 2 * w + 1) * Polynomial.X) + Polynomial.C (l * (w - 1) + 1 - m)
  let cof : K[X] := Polynomial.C (
      l ^ 2 * m ^ 4 * V ^ 5 + l * m ^ 5 * V ^ 5 + l * m ^ 3 * V ^ 4 + m ^ 4 * V ^ 4) *
        Polynomial.X ^ 2 +
    Polynomial.C (2 * l ^ 2 * m ^ 4 * V ^ 4 - 2 * l ^ 2 * m ^ 3 * V ^ 4 + l ^ 2 * m ^ 2 * V ^ 3 +
        l * m ^ 5 * V ^ 4 - 2 * l * m ^ 4 * V ^ 4 + 4 * l * m ^ 3 * V ^ 3 -
        2 * l * m ^ 2 * V ^ 3 + l * m * V ^ 2 + m ^ 4 * V ^ 3 - 2 * m ^ 3 * V ^ 3 +
        2 * m ^ 2 * V ^ 2) * Polynomial.X +
    Polynomial.C (l ^ 2 * m ^ 4 * V ^ 3 - 2 * l ^ 2 * m ^ 3 * V ^ 3 + l ^ 2 * m ^ 2 * V ^ 3 +
        l ^ 2 * m ^ 2 * V ^ 2 - l * m ^ 4 * V ^ 3 + l * m ^ 3 * V ^ 3 + 2 * l * m ^ 3 * V ^ 2 -
        2 * l * m ^ 2 * V ^ 2 + l * m * V ^ 2 + 2 * l * m * V - l * V + m ^ 2 * V ^ 2 +
        m ^ 2 * V - 2 * m * V + 1)
  let quo : K[X] := Polynomial.C (
      l ^ 3 * m ^ 3 * V ^ 4 + l ^ 2 * m ^ 4 * V ^ 4 + 2 * l ^ 2 * m ^ 2 * V ^ 3 +
        2 * l * m ^ 3 * V ^ 3 + l * m * V ^ 2 + m ^ 2 * V ^ 2) *
        Polynomial.X +
    Polynomial.C (l ^ 3 * m ^ 3 * V ^ 3 - l ^ 3 * m ^ 2 * V ^ 3 - l ^ 2 * m ^ 3 * V ^ 3 +
        3 * l ^ 2 * m ^ 2 * V ^ 2 - 2 * l ^ 2 * m * V ^ 2 - 2 * l * m ^ 2 * V ^ 2 +
        3 * l * m * V - l * V - m * V + 1)
  have ecub : ∀ z, cub.eval z = cordCubic m w z := fun z => by
    simp [cub, P, Q, cordCubic]
  have equa : ∀ z, qua.eval z = longitudeQuadratic l m w z := fun z => by
    simp [qua, longitudeQuadratic]
    ring
  have hid : qua * cof = quo * cub := by
    refine Polynomial.funext fun z => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_mul, ecub, equa]
    have e := quadratic_mul_eq l m V z
    rw [hF, zero_add] at e
    simpa [cof, quo] using e
  have hcof : cof.natDegree = 2 := by
    refine Polynomial.natDegree_quadratic ?_
    have : m ^ 3 * V ^ 4 * ((l + m) * (l * m * V + 1)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero _ hm) (pow_ne_zero _ hV)) (mul_ne_zero h1 h2)
    exact fun h => this (by linear_combination h)
  have hcub : cub.natDegree = 3 := by
    have e : cub = Polynomial.C (w ^ 4) * Polynomial.X ^ 3 +
        Polynomial.C (-(w ^ 2 * (2 - m) * w) - w ^ 2 * (w - 1) + w ^ 3 * m + w ^ 2) *
          Polynomial.X ^ 2 +
        Polynomial.C ((1 - m) * w ^ 2 + w * (w - 1) + (1 - m) * (w - 1) * w -
          m * w ^ 2 * (1 - m) - (w - 1) + m * w) * Polynomial.X +
        Polynomial.C (-((1 - m) * (w - 1))) := by
      simp [cub, P, Q, map_ofNat]
      ring
    rw [e]
    exact Polynomial.natDegree_cubic (pow_ne_zero _ hw0)
  by_contra! hno
  have hcop : IsCoprime cub qua := by
    refine (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K cub qua).2 fun z => ?_
    rw [Polynomial.coe_aeval_eq_eval, ecub, equa]
    exact not_and_or.1 fun h => hno z h.1 h.2
  have hdvd : cub ∣ cof := hcop.dvd_of_dvd_mul_left ⟨quo, by rw [hid, mul_comm]⟩
  have := Polynomial.natDegree_le_of_dvd hdvd (fun h => by simp [h] at hcof)
  omega

end Elimination

section Variety

/-- The scaling of the longitude of the word at `U = 1`. -/
theorem longitudeScale_figureEightWord {R : Type*} [CommRing R] (lam μ V : Rˣ) :
    longitudeScale lam μ 1 V (Braid.BraidGroup.mk 3 (FreeGroup.mk figureEightWord)) =
      ![lam * V⁻¹, 1, 1] := by
  rw [figureEightWord, Braid.ClosedBraid.mk_figureEightWord]
  funext i
  fin_cases i
  · simp [longitudeScale, map_mul, map_inv, Braid.BraidGroup.exponentSum_σ]
  · simp [longitudeScale]
  · simp [longitudeScale]

/-- The closure of the word is a knot. -/
theorem isKnotWord_figureEightWord : IsKnotWord 3 figureEightWord := by
  refine ⟨three_pos, ?_⟩
  rw [figureEightWord, Braid.ClosedBraid.mk_figureEightWord]
  simp only [map_mul, map_inv, Braid.BraidGroup.toPerm_σ_eq_swap]
  decide

/-- The slice of the augmentation set lies in the zero set of the polynomial and contains the
points of it in the torus away from five hypersurfaces. -/
theorem slice_figureEightWord_subset_superset :
    (∀ p ∈ {p : Fin 3 → ℂ | ![p 0, p 1, 1, p 2] ∈ augmentationSet 3 figureEightWord},
      aeval p (figureEightPoly ℂ) = 0) ∧
      ∀ p, aeval p (figureEightPoly ℂ) = 0 →
        aeval p (X 0 * X 1 * X 2 * ((X 0 + X 1) * (X 0 * X 1 * X 2 + 1)) *
          ((1 - X 1) * (X 2 * X 1 - 1)) : MvPolynomial (Fin 3) ℂ) ≠ 0 →
        p ∈ {p : Fin 3 → ℂ | ![p 0, p 1, 1, p 2] ∈ augmentationSet 3 figureEightWord} := by
  constructor
  · intro p hp
    obtain ⟨-, lam, μ, U, V, he, h⟩ := (mem_augmentationSet_iff _ _).1 hp
    have e0 : p 0 = lam := congrFun he 0
    have e1 : p 1 = μ := congrFun he 1
    have e2 : (1 : ℂ) = U := congrFun he 2
    have e3 : p 2 = V := congrFun he 3
    obtain rfl : U = 1 := Units.ext e2.symm
    rw [IsAugmentablePoint, longitudeScale_figureEightWord, braidTwist_figureEightWord,
      Units.val_one] at h
    obtain ⟨ε, hε⟩ := h
    obtain ⟨a, b, p', q, r, s, rfl⟩ := exists_eq_cordChar ε
    obtain ⟨hL, hR, hq, hs⟩ := equations_of_augments hε
    obtain ⟨z, hC, hE⟩ := exists_root_of_equations (l := (lam : ℂ))
      (by simp : ((lam * V⁻¹ : ℂˣ) : ℂ) * V = lam) hL hR hq hs
    rw [aeval_figureEightPoly, e0, e1, e3]
    exact polynomial_eq_zero_of_root hC hE
  · intro p hp hg
    simp at hg
    obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3, h4⟩, h5, h6⟩ := hg
    rw [aeval_figureEightPoly] at hp
    obtain ⟨z, hC, hE⟩ := exists_root_of_polynomial_eq_zero h1 h2 h3 h4 hp
    have hz : z ≠ 0 := fun hz => by
      rw [cordCubic, hz] at hC
      exact mul_ne_zero h5 h6 (by linear_combination -hC)
    obtain ⟨a, b, p', q, r, s, hL, hR⟩ := exists_equations_of_root h1 h2
      (c := p 0 * (p 2)⁻¹) (mul_ne_zero h0 (inv_ne_zero h2)) (by field_simp) hz hC hE
    refine (mem_augmentationSet_iff _ _).2 ⟨isKnotWord_figureEightWord, Units.mk0 _ h0,
      Units.mk0 _ h1, 1, Units.mk0 _ h2, ?_, ?_⟩
    · funext i
      fin_cases i <;> rfl
    rw [IsAugmentablePoint, longitudeScale_figureEightWord, braidTwist_figureEightWord,
      Units.val_one]
    refine ⟨cordChar a b p' q r s, Augments.of_left_right ?_ ?_ ?_ ?_⟩
    · rw [← braidTwist_figureEightWord]
      exact (braidTwist_isValid_augWeight _ _ _ _).mul (scaleTwist_isValid _ _)
    · intro i j _
      simp only [augWeight]
      split_ifs
      · exact isUnit_one
      · exact isUnit_iff_ne_zero.2 (by simp [h1, h2])
    · rw [augWeight_mH_map, augWeight_mA_map, scaled_L_map]
      simpa using hL
    · rw [augWeight_mH_map, augWeight_mA_map, scaled_R'_map]
      simpa using hR

/-- The two-dimensional part of the slice of the augmentation set of the word. -/
theorem purePart_slice_figureEightWord :
    purePart ℂ 2 {p : Fin 3 → ℂ | ![p 0, p 1, 1, p 2] ∈ augmentationSet 3 figureEightWord} =
      zeroLocus ℂ (Ideal.span {figureEightPoly ℂ}) := by
  refine purePart_eq_zeroLocus_span_singleton (Fintype.card_fin 3) prime_figureEightPoly
    (x₀ := ![1, 2, 1]) ?_ ?_ slice_figureEightWord_subset_superset.1
    slice_figureEightWord_subset_superset.2
  · rw [aeval_figureEightPoly]
    simp
    norm_num
  · simp
    norm_num

/-- The polynomial of the figure-eight knot is a sliced augmentation polynomial of the word. -/
theorem isSlicedAugmentationPolynomial_figureEightWord :
    IsSlicedAugmentationPolynomial 3 figureEightWord (figureEightPoly ℤ) := by
  refine ⟨isKnotWord_figureEightWord, fun d hd => isUnit_of_C_dvd_figureEightPoly hd, ?_,
    fun i hi => ?_, ?_⟩
  · rw [map_figureEightPoly]
    exact prime_figureEightPoly.squarefree
  · obtain ⟨f, hf⟩ := hi
    fin_cases i
    · have := congrArg (aeval (![0, 2, 1] : Fin 3 → ℤ)) hf
      simp [figureEightPoly] at this
    · have := congrArg (aeval (![1, 0, 0] : Fin 3 → ℤ)) hf
      simp [figureEightPoly] at this
    · have := congrArg (aeval (![1, 0, 0] : Fin 3 → ℤ)) hf
      simp [figureEightPoly] at this
  · rw [map_figureEightPoly, purePart_slice_figureEightWord]

/-- The sliced augmentation polynomials of the word are the two signs of that polynomial. -/
theorem eq_figureEightPoly_or_eq_neg {A : MvPolynomial (Fin 3) ℤ}
    (h : IsSlicedAugmentationPolynomial 3 figureEightWord A) :
    A = figureEightPoly ℤ ∨ A = -figureEightPoly ℤ := by
  obtain ⟨-, hcont, hsq, -, hz⟩ := h
  rw [purePart_slice_figureEightWord] at hz
  obtain ⟨c, hc⟩ := exists_eq_C_mul_of_zeroLocus_eq prime_figureEightPoly hsq hz
  set d : ℤ := -aeval (![1, 0, 0] : Fin 3 → ℤ) A with hd'
  have hd : (d : ℂ) = c := by
    have h1 := congrArg (aeval ((fun i => ((![1, 0, 0] : Fin 3 → ℤ) i : ℂ)))) hc
    rw [map_mul, aeval_C, aeval_figureEightPoly, aeval_map_intCast] at h1
    simp only [d, Int.cast_neg]
    rw [h1]
    simp
  have hA : A = C d * figureEightPoly ℤ := by
    refine map_injective (Int.castRingHom ℂ) Int.cast_injective ?_
    rw [map_mul, map_C, map_figureEightPoly, hc, ← hd]
    rfl
  rcases Int.isUnit_iff.1 (hcont d ⟨_, hA⟩) with h1 | h1
  · exact Or.inl (by rw [hA, h1, map_one, one_mul])
  · exact Or.inr (by rw [hA, h1, map_neg, map_one, neg_one_mul])

/-- Both of the first two variables occur in the polynomial of the figure-eight knot. -/
theorem degreeOf_figureEightPoly_pos :
    0 < (figureEightPoly ℤ).degreeOf 0 ∧ 0 < (figureEightPoly ℤ).degreeOf 1 := by
  have key : ∀ (i : Fin 3) (f : MvPolynomial (Fin 3) ℤ) (x y : Fin 3 → ℤ),
      (∀ j, j ≠ i → x j = y j) → f.degreeOf i = 0 → eval x f = eval y f := by
    intro i f x y hxy hf
    refine eval₂Hom_congr' rfl (fun j hj _ => hxy j fun e => ?_) rfl
    exact mem_vars_iff_degreeOf_ne_zero.1 (e ▸ hj) hf
  constructor
  · refine Nat.pos_of_ne_zero fun h => ?_
    have := key 0 _ ![1, 0, 0] ![0, 0, 0] (fun j hj => by fin_cases j <;> simp at hj ⊢) h
    simp [figureEightPoly] at this
  · refine Nat.pos_of_ne_zero fun h => ?_
    have := key 1 _ ![0, 2, 1] ![0, 0, 1] (fun j hj => by fin_cases j <;> simp at hj ⊢) h
    simp [figureEightPoly] at this

/-- The polynomial of the figure-eight knot is the reduced part of every sliced augmentation
polynomial of the word. -/
theorem figureEightPoly_reduces {B₀ : MvPolynomial (Fin 3) ℤ}
    (h : IsSlicedAugmentationPolynomial 3 figureEightWord B₀) :
    Squarefree (figureEightPoly ℤ) ∧ ∀ p : MvPolynomial (Fin 3) ℤ, Irreducible p →
      (p ∣ figureEightPoly ℤ ↔ p ∣ B₀ ∧ 0 < p.degreeOf 0 ∧ 0 < p.degreeOf 1) := by
  have hass : Associated B₀ (figureEightPoly ℤ) := by
    rcases eq_figureEightPoly_or_eq_neg h with rfl | rfl
    · exact Associated.refl _
    · exact (Associated.refl _).neg_left
  refine ⟨irreducible_figureEightPoly_int.squarefree, fun p hp => ?_⟩
  refine ⟨fun hd => ⟨hd.trans hass.symm.dvd, ?_⟩, fun hd => hd.1.trans hass.dvd⟩
  obtain ⟨u, hu⟩ := hp.associated_of_dvd irreducible_figureEightPoly_int hd
  obtain ⟨d, hd', he⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.1 u.isUnit
  have := degreeOf_figureEightPoly_pos
  rw [← hu, he, mul_comm, degreeOf_C_mul _ _ (mem_nonZeroDivisors_of_ne_zero hd'.ne_zero),
    degreeOf_C_mul _ _ (mem_nonZeroDivisors_of_ne_zero hd'.ne_zero)] at this
  exact this

/-- A reduced part of a sliced augmentation polynomial of the word is the polynomial up to sign. -/
theorem associated_figureEightPoly {B₀ B : MvPolynomial (Fin 3) ℤ}
    (h : IsSlicedAugmentationPolynomial 3 figureEightWord B₀) (hB : Squarefree B)
    (hred : ∀ p : MvPolynomial (Fin 3) ℤ, Irreducible p →
      (p ∣ B ↔ p ∣ B₀ ∧ 0 < p.degreeOf 0 ∧ 0 < p.degreeOf 1)) :
    Associated (figureEightPoly ℤ) B := by
  obtain ⟨hsq, hF⟩ := figureEightPoly_reduces h
  have hdvd : ∀ p, Irreducible p → (p ∣ B ↔ p ∣ figureEightPoly ℤ) := fun p hp =>
    (hred p hp).trans (hF p hp).symm
  obtain ⟨k, rfl⟩ := (hdvd _ irreducible_figureEightPoly_int).2 dvd_rfl
  refine ⟨IsUnit.unit (a := k) ?_, rfl⟩
  by_contra hk
  obtain ⟨q, hq, hqk⟩ :=
    WfDvdMonoid.exists_irreducible_factor hk (right_ne_zero_of_mul hB.ne_zero)
  have hq' := hq.associated_of_dvd irreducible_figureEightPoly_int
    ((hdvd q hq).1 (hqk.mul_left _))
  exact irreducible_figureEightPoly_int.not_isUnit
    (hB _ (mul_dvd_mul_left _ (hq'.symm.dvd.trans hqk)))

end Variety

end KnotContact
