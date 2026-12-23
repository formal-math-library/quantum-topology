/-
The modes of large degree of a current span all its modes in a finite-dimensional algebra.
-/
import Canon.Lemmas.QuantumAffine.AlgebraRelations
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Modes of large degree

In a finite-dimensional algebra the brackets with `h_{i,1}` and `h_{i,-1}` are inverse shifts of
the modes of the current `x^±_i`, up to nonzero scalars, so the modes of degree at least any given
one span all modes.

## Main statements

* `GarsideBaxter.Transfer.map_x_mem_span_ge`.
* `GarsideBaxter.Transfer.map_x_eq_zero`: what large modes kill, all modes kill.
-/

open Module QuantumGroup QuantumGroup.QuantumAffine _root_.QuantumAffine

namespace GarsideBaxter.Transfer

variable {I : Type} {C : CartanDatum I} {q : ℂˣ} {A : Type*} [Ring A] [Algebra ℂ A]
  [FiniteDimensional ℂ A] {π : QuantumAffine C q →ₐ[ℂ] A}

/-- In a finite-dimensional algebra the modes of degree at least `R` of a current span all its
modes. -/
theorem map_x_mem_span_ge (hπ : π (cHalf C q 1) = 1) (hq : ¬ IsOfFinOrder q) (s : ℤˣ) (i : I)
    (R r : ℤ) :
    π (x C q s i r) ∈ Submodule.span ℂ ((fun m => π (x C q s i m)) '' Set.Ici R) := by
  set c : ℤ → ℂ := fun t =>
    ((s : ℤ) : ℂ) * (t : ℂ)⁻¹ * qInt (qPow C q i) (t * C.cartan i i) with hcdef
  have hc : ∀ t : ℤ, t ≠ 0 → c t ≠ 0 := fun t ht =>
    mul_ne_zero (mul_ne_zero (Int.cast_ne_zero.2 s.ne_zero) (inv_ne_zero (Int.cast_ne_zero.2 ht)))
      (_root_.QuantumAffine.qInt_ne_zero (fun h => hq (h.of_pow (C.d_pos i).ne'))
        (by rw [C.cartan_diag]; omega))
  let D : {t : ℤ // t ≠ 0} → A →ₗ[ℂ] A := fun t => (c t)⁻¹ •
    (LinearMap.mulLeft ℂ (π (h C q i t)) - LinearMap.mulRight ℂ (π (h C q i t)))
  have hD : ∀ t m, D t (π (x C q s i m)) = π (x C q s i (t + m)) := fun t m => by
    simp only [D, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, map_h_commutator_x hπ, smul_smul, hcdef]
    rw [inv_mul_cancel₀ (hc t t.2), one_smul]
  set up : {t : ℤ // t ≠ 0} := ⟨1, one_ne_zero⟩
  set down : {t : ℤ // t ≠ 0} := ⟨-1, by decide⟩
  suffices ∀ (n : ℕ) (r : ℤ), (R - r).toNat ≤ n →
      π (x C q s i r) ∈ Submodule.span ℂ ((fun m => π (x C q s i m)) '' Set.Ici R) from
    this _ r le_rfl
  intro n
  induction n with
  | zero => exact fun r hr => Submodule.subset_span ⟨r, by simp only [Set.mem_Ici]; omega, rfl⟩
  | succ n ih => ?_
  intro r hr
  set S := Submodule.span ℂ ((fun m => π (x C q s i m)) '' Set.Ici R) with hS
  have hinv : ∀ y ∈ S, D down (D up y) = y := fun y hy => by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨m, -, rfl⟩ := hy
      rw [hD, hD]
      congr 3
      simp [up, down]
    | zero => simp
    | add a b _ _ ha hb => rw [map_add, map_add, ha, hb]
    | smul a y _ hy => rw [map_smul, map_smul, hy]
  have hup : ∀ y ∈ S, D up y ∈ S := fun y hy => by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨m, hm, rfl⟩ := hy
      rw [hD]
      exact Submodule.subset_span ⟨_, by simp only [Set.mem_Ici, up] at hm ⊢; omega, rfl⟩
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul a y _ hy => rw [map_smul]; exact Submodule.smul_mem _ a hy
  have hinj : Function.Injective ((D up).restrict hup) := fun a b hab => Subtype.ext <| by
    rw [← hinv a a.2, ← hinv b b.2]
    exact congrArg (D down) (congrArg Subtype.val hab)
  obtain ⟨y, hy⟩ := LinearMap.injective_iff_surjective.1 hinj ⟨_, ih (r + 1) (by omega)⟩
  have hy' : D up (y : A) = π (x C q s i (r + 1)) := congrArg Subtype.val hy
  have := congrArg (D down) hy'
  rw [hinv y y.2, hD] at this
  have e : (down : ℤ) + (r + 1) = r := by simp [down]
  rw [e] at this
  exact this ▸ y.2

/-- What the modes of large degree of a current go to zero, all its modes go to zero. -/
theorem map_x_eq_zero (hπ : π (cHalf C q 1) = 1) (hq : ¬ IsOfFinOrder q) {s : ℤˣ} {i : I}
    {R : ℤ} {M : Type*} [AddCommGroup M] [Module ℂ M] {f : A →ₗ[ℂ] M}
    (hf : ∀ m, R ≤ m → f (π (x C q s i m)) = 0) (r : ℤ) : f (π (x C q s i r)) = 0 := by
  have hle : Submodule.span ℂ ((fun m => π (x C q s i m)) '' Set.Ici R) ≤ LinearMap.ker f :=
    Submodule.span_le.2 <| by
      rintro _ ⟨m, hm, rfl⟩
      exact hf m hm
  exact hle (map_x_mem_span_ge hπ hq s i R r)

end GarsideBaxter.Transfer
