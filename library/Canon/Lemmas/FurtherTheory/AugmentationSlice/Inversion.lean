/-
The augmentation set of a knot does not change when `λ`, `μ` are inverted and `U`, `V` exchanged.
-/
import Canon.Lemmas.KnotContact.AugmentationSet
import Canon.Lemmas.NgDGA.Markov

/-!
# The symmetry of the augmentation set of a knot

Reversing all cords exchanges the two matrices of a braid. Hence an augmentation of the DGA of a
knot at `(λ, μ, U, V)` gives one at `(λ⁻¹, μ⁻¹, V, U)`, with the values of the reversed cords.

* `FurtherTheory.mem_augmentationSet_inv_iff`: this symmetry of the augmentation set.
-/

noncomputable section

namespace FurtherTheory

open KnotContact NgDGA Matrix

section Reverse

variable {R : Type*} [CommRing R] {ι : Type*}

/-- The character whose values are those of `ε` on the reversed cords. -/
def reverseCords (ε : CordAlg R ι →ₐ[R] R) : CordAlg R ι →ₐ[R] R :=
  FreeAlgebra.lift R fun p => ε (FreeAlgebra.ι R ⟨(p.1.2, p.1.1), p.2.symm⟩)

@[simp]
theorem reverseCords_ι (ε : CordAlg R ι →ₐ[R] R) (p : OffDiag ι) :
    reverseCords ε (FreeAlgebra.ι R p) = ε (FreeAlgebra.ι R ⟨(p.1.2, p.1.1), p.2.symm⟩) :=
  FreeAlgebra.lift_ι_apply _ _

/-- Reversing the cords takes the twist `t` to `t'` with the two matrices exchanged. -/
structure IsReversedTwist (t t' : Twist R ι) : Prop where
  φ : ∀ ε, (reverseCords ε).comp t'.φ = reverseCords (ε.comp t.φ)
  left : ∀ ε, t'.L.map (reverseCords ε) = (t.R'.map ε)ᵀ
  right : ∀ ε, t'.R'.map (reverseCords ε) = (t.L.map ε)ᵀ

/-- Reversed twists of factors multiply. -/
theorem IsReversedTwist.mul [Fintype ι] {s s' t t' : Twist R ι} (hs : IsReversedTwist s s')
    (ht : IsReversedTwist t t') : IsReversedTwist (s * t) (s' * t') where
  φ ε := by
    rw [Twist.mul_φ, Twist.mul_φ, ← AlgHom.comp_assoc, hs.φ, ht.φ, AlgHom.comp_assoc]
  left ε := by
    have h (M : Matrix ι ι (CordAlg R ι)) :
        (M.map s'.φ).map (reverseCords ε) = M.map (reverseCords (ε.comp s.φ)) := by
      rw [← hs.φ]
      rfl
    rw [Twist.mul_L, Twist.mul_R', Matrix.map_mul, Matrix.map_mul, h, ht.left, hs.left,
      transpose_mul]
    rfl
  right ε := by
    have h (M : Matrix ι ι (CordAlg R ι)) :
        (M.map s'.φ).map (reverseCords ε) = M.map (reverseCords (ε.comp s.φ)) := by
      rw [← hs.φ]
      rfl
    rw [Twist.mul_L, Twist.mul_R', Matrix.map_mul, Matrix.map_mul, h, ht.right, hs.right,
      transpose_mul]
    rfl

variable [DecidableEq ι]

/-- The identity twist is its own reverse. -/
theorem IsReversedTwist.one : IsReversedTwist (1 : Twist R ι) 1 where
  φ ε := AlgHom.ext fun x => rfl
  left ε := by simp
  right ε := by simp

/-- The twist of a crossing is its own reverse. -/
theorem IsReversedTwist.swap {p q : ι} (hpq : p ≠ q) :
    IsReversedTwist (swapTwist R hpq) (swapTwist R hpq) where
  φ ε := by
    ext ⟨⟨i, j⟩, hij⟩
    simp only [swapTwist, AlgHom.coe_comp, Function.comp_apply, FreeAlgebra.lift_ι_apply,
      reverseCords_ι, swapVal]
    by_cases h : (i = p ∧ j = q) ∨ (i = q ∧ j = p)
    · rw [if_pos h, if_pos (by tauto)]
      simp
    · rw [if_neg h, if_neg (by tauto)]
      by_cases hi : i = p
      · subst hi
        rw [dif_pos rfl, dif_neg hij.symm, dif_pos rfl]
        simp only [map_sub, map_mul, reverseCords_ι]
        rw [mul_comm]
      · by_cases hj : j = p
        · subst hj
          rw [dif_neg hi, dif_pos rfl, dif_pos rfl]
          simp only [map_sub, map_mul, reverseCords_ι]
          rw [mul_comm]
        · rw [dif_neg hi, dif_neg hj, dif_neg hj, dif_neg hi]
          simp
  left ε := by
    ext i j
    simp only [swapTwist, swapMat_map, reverseCords_ι, transpose_apply]
    simp [swapMat, Equiv.swap_apply_def]
    grind
  right ε := by
    ext i j
    simp only [swapTwist, swapMat_map, reverseCords_ι, transpose_apply]
    simp [swapMat, Equiv.swap_apply_def]
    grind

/-- A rescaling becomes the inverse one. -/
theorem IsReversedTwist.scale (v : ι → Rˣ) : IsReversedTwist (scaleTwist v) (scaleTwist v⁻¹) where
  φ ε := by
    ext ⟨⟨i, j⟩, hij⟩
    simp [scaleTwist, mul_comm]
  left ε := by simp [scaleTwist, diagonal_map]
  right ε := by simp [scaleTwist, diagonal_map]

/-- The twist of a braid is its own reverse. -/
theorem IsReversedTwist.braid {n : ℕ} (β : Braid.BraidGroup n) :
    IsReversedTwist (braidTwist R n β : Twist R (Fin n)) (braidTwist R n β) := by
  obtain ⟨w, rfl⟩ := Braid.BraidGroup.mk_surjective n β
  induction w using FreeGroup.induction_on with
  | C1 =>
    rw [map_one, map_one]
    exact .one
  | of i =>
    change IsReversedTwist (braidTwist R n (Braid.BraidGroup.σ i) : Twist R (Fin n))
      (braidTwist R n (Braid.BraidGroup.σ i))
    rw [braidTwist_σ]
    exact .swap _
  | inv_of i _ =>
    rw [map_inv]
    change IsReversedTwist (braidTwist R n (Braid.BraidGroup.σ i)⁻¹ : Twist R (Fin n))
      (braidTwist R n (Braid.BraidGroup.σ i)⁻¹)
    rw [braidTwist_σ_inv]
    exact .swap _
  | mul x y hx hy =>
    rw [map_mul, map_mul, Units.val_mul]
    exact hx.mul hy

/-- Reversing the cords exchanges the two cord matrices, up to the factor `-μ⁻¹`. -/
theorem map_reverseCords_augWeight (μ : Rˣ) (U V : R) {n : ℕ} (ε : CordAlg R (Fin n) →ₐ[R] R) :
    (augWeight ((μ⁻¹ : Rˣ) : R) V U n).mA.map (reverseCords ε) =
        -((μ⁻¹ : Rˣ) : R) • ((augWeight (μ : R) U V n).mH.map ε)ᵀ ∧
      (augWeight ((μ⁻¹ : Rˣ) : R) V U n).mH.map (reverseCords ε) =
        -((μ⁻¹ : Rˣ) : R) • ((augWeight (μ : R) U V n).mA.map ε)ᵀ := by
  have hμ : (μ : R) * ((μ⁻¹ : Rˣ) : R) = 1 := μ.mul_inv
  constructor <;> ext i j <;> obtain rfl | hij := eq_or_ne i j
  · simp [Weight.mA, Weight.mH, augWeight]
    linear_combination -hμ
  · rcases hij.lt_or_gt with h | h
    · simp [Weight.mA, Weight.mH, augWeight, weighted, hij, hij.symm, h, h.not_gt]
    · simp [Weight.mA, Weight.mH, augWeight, weighted, hij, hij.symm, h, h.not_gt]
      ring
  · simp [Weight.mA, Weight.mH, augWeight]
    linear_combination -V * hμ
  · rcases hij.lt_or_gt with h | h
    · simp [Weight.mA, Weight.mH, augWeight, weighted, hij, hij.symm, h, h.not_gt]
      linear_combination -V * ε (FreeAlgebra.ι R ⟨(j, i), hij.symm⟩) * hμ
    · simp [Weight.mA, Weight.mH, augWeight, weighted, hij, hij.symm, h, h.not_gt]

/-- An augmentation gives one of the reversed twist, with the values of the reversed cords. -/
theorem Augments.reverse {μ : Rˣ} {U V : R} {n : ℕ} {t t' : Twist R (Fin n)}
    {ε : CordAlg R (Fin n) →ₐ[R] R} (h : Augments (augWeight (μ : R) U V n) t ε)
    (ht : IsReversedTwist t t') :
    Augments (augWeight ((μ⁻¹ : Rˣ) : R) V U n) t' (reverseCords ε) where
  fix := by rw [ht.φ, h.fix]
  left := by
    rw [(map_reverseCords_augWeight μ U V ε).1, (map_reverseCords_augWeight μ U V ε).2, h.right,
      ht.left, transpose_mul, Matrix.mul_smul]
  right := by
    rw [(map_reverseCords_augWeight μ U V ε).1, (map_reverseCords_augWeight μ U V ε).2, h.left,
      ht.right, transpose_mul, Matrix.smul_mul]

end Reverse

/-- If the DGA of a knot has an augmentation at `(λ, μ, U, V)`, it has one at `(λ⁻¹, μ⁻¹, V, U)`. -/
theorem mem_augmentationSet_inv {n : ℕ} {w : List (Fin (n - 1) × Bool)} {l m U V : ℂ}
    (h : ![l, m, U, V] ∈ augmentationSet n w) : ![l⁻¹, m⁻¹, V, U] ∈ augmentationSet n w := by
  rw [mem_augmentationSet_iff] at h ⊢
  obtain ⟨hw, lam, μ, U', V', he, ε, hε⟩ := h
  refine ⟨hw, lam⁻¹, μ⁻¹, V', U', ?_, reverseCords ε,
    Augments.reverse hε ((IsReversedTwist.braid _).mul ?_)⟩
  · have e0 := congrFun he 0
    have e1 := congrFun he 1
    have e2 := congrFun he 2
    have e3 := congrFun he 3
    simp [Matrix.cons_val_two, Matrix.cons_val_three] at e0 e1 e2 e3
    simp [e0, e1, e2, e3]
  · convert IsReversedTwist.scale _ using 2
    funext i
    simp only [longitudeScale, Pi.inv_apply]
    split_ifs
    · rw [mul_inv, mul_inv, ← inv_zpow, ← inv_zpow, mul_inv, inv_inv, mul_comm V' U'⁻¹]
    · rw [inv_one]

/-- The augmentation set of a knot is symmetric under `(λ, μ, U, V) ↦ (λ⁻¹, μ⁻¹, V, U)`. -/
theorem mem_augmentationSet_inv_iff {n : ℕ} {w : List (Fin (n - 1) × Bool)} {l m U V : ℂ} :
    ![l⁻¹, m⁻¹, V, U] ∈ augmentationSet n w ↔ ![l, m, U, V] ∈ augmentationSet n w :=
  ⟨fun h => by simpa using mem_augmentationSet_inv h, mem_augmentationSet_inv⟩

end FurtherTheory
