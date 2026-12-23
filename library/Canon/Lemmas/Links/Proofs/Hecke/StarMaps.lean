/-
The star operation of the complex Hecke algebras, as a map: the definitions agree.
-/
import Canon.Lemmas.Links.Proofs.Hecke.StarStructure
import Mathlib.Algebra.DualNumber

/-!
# The maps `starAnti` and `conjAnti` are the star operation

`HeckeAlgebraB.IsStarStructure q s` says that the map `s` is the star operation of the complex Hecke
algebra with parameter `q`: a conjugate-linear involutive anti-automorphism which fixes the
idempotents `e_i = (q - g_i) / (1 + q)`.  Two maps are constructed from their values on the
generators `g_i`: `HeckeAlgebraB.starAnti`, for `q ≠ -1` real or of modulus one, and
`HeckeAlgebraB.conjAnti`, for real `q`, which fixes the generators.  They are the star operation.

## Main results

* `Published.Links.HeckeStar.isStarStructure_iff_eq_starAnti`: for `q ≠ -1` real or of modulus one
  the star operation is `starAnti`.
* `Published.Links.HeckeStar.isStarStructure_iff_eq_conjAnti`: for real `q ≠ -1` it is `conjAnti`.
* `Published.Links.HeckeStar.eq_conjAnti_iff`: for every real `q`, the map `conjAnti` is the star
  operation which fixes the generators.
* `Published.Links.HeckeStar.exists_isStarStructure_ne_conjAnti`: for `q = -1` there are others.
-/

namespace Published.Links.HeckeStar

open HeckeAlgebraB
open scoped ComplexConjugate

variable {n : ℕ}

/-- **The star operation of the complex Hecke algebra.**  For a parameter `q ≠ -1` which is real or
of modulus one, a map satisfies `HeckeAlgebraB.IsStarStructure` exactly when it is
`HeckeAlgebraB.starAnti`. -/
theorem isStarStructure_iff_eq_starAnti {q : ℂ} (hq : 1 + q ≠ 0)
    (hβ : conj q = q ∨ q * conj q = 1)
    (s : HeckeAlgebraB ℂ (q - 1) q n → HeckeAlgebraB ℂ (q - 1) q n) :
    IsStarStructure q s ↔ s = starAnti q hq hβ n :=
  (isStarStructure_iff hq hβ s).trans
    ⟨fun h => funext fun x => MulOpposite.op_injective (h x), by rintro rfl x; rfl⟩

/-- For a real parameter `q`, the map `HeckeAlgebraB.conjAnti` is the one map which satisfies
`HeckeAlgebraB.IsStarStructure` and fixes the generators. -/
theorem eq_conjAnti_iff (q : ℝ)
    (s : HeckeAlgebraB ℂ ((q : ℂ) - 1) (q : ℂ) n → HeckeAlgebraB ℂ ((q : ℂ) - 1) (q : ℂ) n) :
    s = conjAnti q n ↔ IsStarStructure (q : ℂ) s ∧
      ∀ i, s (T ((q : ℂ) - 1) (q : ℂ) i) = T ((q : ℂ) - 1) (q : ℂ) i := by
  constructor
  · rintro rfl
    exact ⟨⟨conjAnti_add q, conjAnti_smul q, conjAnti_mul q, conjAnti_conjAnti q, conjAnti_idem q⟩,
      conjAnti_T q⟩
  · rintro ⟨h, hT⟩
    funext x
    induction x using Induced.induction_left with
    | h1 => rw [map_one h, conjAnti_one]
    | hadd x y hx hy => rw [h.1, conjAnti_add, hx, hy]
    | hsmul r x hx => rw [h.2.1, conjAnti_smul, hx]
    | hmul i x hx => rw [h.2.2.1, conjAnti_mul, hx, hT, conjAnti_T]

/-- **The star operation for a real parameter.**  For real `q ≠ -1`, a map satisfies
`HeckeAlgebraB.IsStarStructure` exactly when it is `HeckeAlgebraB.conjAnti`. -/
theorem isStarStructure_iff_eq_conjAnti {q : ℝ} (hq : q ≠ -1)
    (s : HeckeAlgebraB ℂ ((q : ℂ) - 1) (q : ℂ) n → HeckeAlgebraB ℂ ((q : ℂ) - 1) (q : ℂ) n) :
    IsStarStructure (q : ℂ) s ↔ s = conjAnti q n := by
  have hq' : 1 + (q : ℂ) ≠ 0 := by
    norm_cast
    exact fun h => hq (eq_neg_of_add_eq_zero_right h)
  refine ⟨fun h => (eq_conjAnti_iff q s).2 ⟨h, fun i => ?_⟩, fun h => ((eq_conjAnti_iff q s).1 h).1⟩
  rw [map_T h hq', starGen, starA, starB, Complex.conj_ofReal, sub_self, zero_div,
    zero_smul, zero_add, div_self hq', one_smul]

/-- The parameter `-1` is excluded above for a reason: the Hecke algebra on two strands with this
parameter has a map which satisfies `HeckeAlgebraB.IsStarStructure` and is not
`HeckeAlgebraB.conjAnti`.  It carries the generator `g` to `-2 - g`. -/
theorem exists_isStarStructure_ne_conjAnti :
    ∃ s : HeckeAlgebraB ℂ (((-1 : ℝ) : ℂ) - 1) ((-1 : ℝ) : ℂ) 2 →
        HeckeAlgebraB ℂ (((-1 : ℝ) : ℂ) - 1) ((-1 : ℝ) : ℂ) 2,
      IsStarStructure ((-1 : ℝ) : ℂ) s ∧ s ≠ conjAnti (-1) 2 := by
  have hq : ((-1 : ℝ) : ℂ) = -1 := by simp
  generalize hσ : conjAnti (-1) 2 = σ
  obtain ⟨⟨hadd, hsmul, hmul, hinv, -⟩, hT⟩ := (eq_conjAnti_iff (-1) σ).1 hσ.symm
  clear hσ
  generalize ((-1 : ℝ) : ℂ) = q at *
  subst hq
  let g : Fin (2 - 1) → HeckeAlgebraB ℂ (-1 - 1) (-1) 2 := T (-1 - 1) (-1)
  let φ : HeckeAlgebraB ℂ (-1 - 1) (-1) 2 →ₐ[ℂ] HeckeAlgebraB ℂ (-1 - 1) (-1) 2 :=
    lift (-1 - 1) (-1) (fun i => (-2 : ℂ) • 1 - g i) (fun i => by
      have := T_mul_self (R := ℂ) (-1 - 1) (-1) i
      simp only [sub_mul, mul_sub, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, g, this,
        Algebra.algebraMap_eq_smul_one]
      module) (fun i j h => by omega) (fun i j h => by omega)
  have hφ : ∀ i, φ (g i) = (-2 : ℂ) • 1 - g i := fun i => lift_T _ _ _ _ _ _ i
  have h1 : σ 1 = 1 := by
    have := hmul (σ 1) 1
    rw [mul_one, hinv 1, mul_one] at this
    exact this.symm
  have h0 : σ 0 = 0 := by simpa using hsmul 0 0
  have hsub : ∀ i, σ ((-2 : ℂ) • 1 - g i) = (-2 : ℂ) • 1 - g i := fun i => by
    rw [show (-2 : ℂ) • 1 - g i = (-2 : ℂ) • 1 + (-1 : ℂ) • g i by module, hadd, hsmul, hsmul,
      h1, hT, map_neg, map_neg, RingHom.map_one, Complex.conj_ofNat]
  have hgg : ∀ i, σ (φ (σ (φ (g i)))) = g i := fun i => by
    rw [hφ, hsub, map_sub, map_smul, _root_.map_one, hφ, sub_sub_cancel, hT]
  refine ⟨fun x => σ (φ x), ⟨fun x y => by simp only [map_add, hadd],
    fun c x => by simp only [map_smul, hsmul], fun x y => by simp only [map_mul, hmul],
    fun x => ?_, fun i => by simp [idem, h0]⟩, fun h => ?_⟩
  · induction x using Induced.induction_left with
    | h1 => simp only [_root_.map_one, h1]
    | hadd x y hx hy => simp only [map_add, hadd] at hx hy ⊢; rw [hx, hy]
    | hsmul r x hx => simp only [map_smul, hsmul, Complex.conj_conj] at hx ⊢; rw [hx]
    | hmul i x hx => simp only [map_mul, hmul] at hx ⊢; rw [hx, hgg]
  · have h2 : (-2 : ℂ) • 1 - g 0 = g 0 := by
      rw [← hsub, ← hφ]
      exact (congrFun h (g 0)).trans (hT 0)
    let ρ : HeckeAlgebraB ℂ (-1 - 1) (-1) 2 →ₐ[ℂ] DualNumber ℂ :=
      lift (-1 - 1) (-1) (fun _ => -1 + DualNumber.eps) (fun i => by
        ext <;> simp
        ring) (fun i j h => by omega) (fun i j h => by omega)
    have h3 := congrArg ρ h2
    have hρ : ρ (g 0) = -1 + DualNumber.eps := lift_T _ _ _ _ _ _ _
    rw [map_sub, map_smul, _root_.map_one, hρ] at h3
    have h4 := congrArg TrivSqZeroExt.snd h3
    norm_num at h4

end Published.Links.HeckeStar
