/-
A polynomial equation for the determinants of Szegő kernels of reducible representations.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Reducible
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# An equation for reducible representations

On a surface of genus two three values of the determinant of the Szegő kernel are coordinates for
the representations.  Those of the reducible representations satisfy a polynomial equation.

## Main results

* `FurtherTheory.Faithful.Szego.exists_equation`.
-/

open Complex Set Filter Topology MvPolynomial
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge QuantumRep.SUn
open scoped ComplexConjugate MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful.Szego

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)}
  {ρ : Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ} {S : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ}
  {x : Fin 3 → ℂ} {m : Fin 3 → ℂ → ℂ}

/-- Two points in general position with respect to three given ones. -/
theorem exists_pair_of_isTriple (hS : IsSzegoKernel ι ρ S) (h : IsProperCocompact ι)
    (hdim : Module.finrank ℂ (differentials ι) = 2) (hx : IsTriple ι x m) :
    ∃ p ∈ upperHalfPlaneSet, ∃ r ∈ upperHalfPlaneSet, (S p r).det ≠ 0 ∧
      (∀ w ∈ differentials ι, w p = 0 → w r = 0 → w = 0) ∧
      (∀ i, ∀ y ∈ ({p, r} : Finset ℂ), ∀ γ, moebius (ι γ) y ≠ x i) ∧
      m 0 p * m 1 r + m 1 p * m 0 r ≠ 0 ∧ m 0 p * m 1 r - m 1 p * m 0 r ≠ 0 := by
  have hne : ∀ i, (m i (x (i + 1)) ≠ 0) ∧ m i (x (i + 2)) ≠ 0 := fun i =>
    ⟨left_ne_zero_of_mul_eq_one (hx.apply_mul i), right_ne_zero_of_mul_eq_one (hx.apply_mul i)⟩
  have hV := hx.mem_differentials
  have hA : (⋃ i, {v ∈ upperHalfPlaneSet | (S (x i) v).det = 0}).Countable := countable_iUnion
    fun i => countable_zeros fun v hv => eventually_det_ne_zero hS h (hx.mem i) hv
  have hex : ∀ {M : Set ℂ}, M.Countable → ∃ v ∈ upperHalfPlaneSet, v ∉ M := fun {M} hM => by
    obtain ⟨v, hv, hvU⟩ := (hM.dense_compl ℝ).exists_mem_open isOpen_upperHalfPlaneSet
      ⟨I, by simp [upperHalfPlaneSet]⟩
    exact ⟨v, hvU, hv⟩
  obtain ⟨p, hp, hpA⟩ := hex (hA.union (countable_zeros_of_mem (hV 0) fun h0 =>
    (hne 0).1 (by rw [h0, Pi.zero_apply])))
  rw [mem_union, not_or] at hpA
  have hp0 : m 0 p ≠ 0 := fun h0 => hpA.2 ⟨hp, h0⟩
  obtain ⟨N, hN, hbase⟩ := exists_countable_base hdim ⟨m 0, hV 0, hp0⟩
  have hw : ∀ c : ℂ, (m 0 p • m 1 + (c * m 1 p) • m 0) ∈ differentials ι ∧
      m 0 p • m 1 + (c * m 1 p) • m 0 ≠ 0 := fun c =>
    ⟨add_mem (Submodule.smul_mem _ _ (hV 1)) (Submodule.smul_mem _ _ (hV 0)), fun h0 => by
      have h1 := congrFun h0 (x 0)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx.apply_self, mul_zero, add_zero,
        Pi.zero_apply] at h1
      exact mul_ne_zero hp0 (hne 1).2 h1⟩
  obtain ⟨r, hr, hrA⟩ := hex ((((hA.union hN).union
    (countable_zeros fun v hv => eventually_det_ne_zero hS h hp hv)).union
      (countable_zeros_of_mem (hw 1).1 (hw 1).2)).union
        (countable_zeros_of_mem (hw (-1)).1 (hw (-1)).2))
  simp only [mem_union, not_or] at hrA
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hrA
  have horb : ∀ y ∈ upperHalfPlaneSet, (y ∉ ⋃ i, {v ∈ upperHalfPlaneSet | (S (x i) v).det = 0}) →
      ∀ i γ, moebius (ι γ) y ≠ x i := fun y hy hyA i γ he =>
    hyA (mem_iUnion.2 ⟨i, hy, by rw [← he, hS.orbit γ y hy]; simp⟩)
  refine ⟨p, hp, r, hr, fun h0 => h3 ⟨hr, h0⟩, hbase r hr h2, fun i y hy => ?_, fun h0 =>
    h4 ⟨hr, ?_⟩, fun h0 => h5 ⟨hr, ?_⟩⟩
  · rcases Finset.mem_insert.1 hy with rfl | hy
    · exact horb _ hp hpA.1 i
    · obtain rfl := Finset.mem_singleton.1 hy
      exact horb _ hr h1 i
  · simpa using h0
  · simpa [sub_eq_add_neg] using h0

/-- **The values of the determinants of the Szegő kernels of reducible representations satisfy a
polynomial equation.** -/
theorem exists_equation (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    (hdim : Module.finrank ℂ (differentials ι) = 2) (hx : IsTriple ι x m) :
    ∃ P : MvPolynomial (Fin 4) ℂ, P ≠ 0 ∧ P.IsHomogeneous 6 ∧
      ∀ (ρ : Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ) (S : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ)
        (N : Matrix (Fin 2) (Fin 2) ℂ), IsSzegoKernel ι ρ S → N.trace = 0 → N.det ≠ 0 →
          (∀ γ, (ρ γ).1 * N = N * (ρ γ).1) → eval (Matrix.vecCons 1 (values x S)) P = 0 := by
  by_cases hex : ∃ (ρ : Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ)
      (S : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ), IsSzegoKernel ι ρ S
  swap
  · exact ⟨X 0 ^ 6, pow_ne_zero 6 (X_ne_zero 0),
      by simpa using (isHomogeneous_X ℂ (0 : Fin 4)).pow 6, fun ρ S N hS => absurd ⟨ρ, S, hS⟩ hex⟩
  obtain ⟨ρ', S', hS'⟩ := hex
  obtain ⟨p, hp, r, hr, hne, hbase, hpr, hw1, hw2⟩ := exists_pair_of_isTriple hS' h hdim hx
  have hpr' : ∀ γ, moebius (ι γ) r ≠ p := fun γ he => hne (by rw [← he, hS'.orbit γ r hr]; simp)
  obtain ⟨T, hT⟩ := exists_trace_eq_add_sum hS' h hfree hdim hx hp hr hne hbase
  obtain ⟨e, he, f, hf, e1, e2, f1, f2, hef⟩ := exists_dualBasis hdim (hx.eq_zero 0 1 (by decide))
  let lin : ℂ → (Fin 3 → ℂ) → MvPolynomial (Fin 4) ℂ := fun a c =>
    C (a - ∑ k, values x S' k * c k) * X 0 + ∑ k : Fin 3, C (c k) * X k.succ
  have hCX : ∀ (a : ℂ) (j : Fin 4), (C a * X j : MvPolynomial (Fin 4) ℂ).IsHomogeneous 1 :=
    fun a j => by simpa using (isHomogeneous_C (Fin 4) a).mul (isHomogeneous_X ℂ j)
  have hlin : ∀ a c, (lin a c).IsHomogeneous 1 := fun a c =>
    (hCX _ 0).add (IsHomogeneous.sum _ _ _ fun k _ => hCX _ _)
  have hlin1 : ∀ a c (v : Fin 3 → ℂ), eval (Matrix.vecCons 1 v) (lin a c) =
      a + ∑ k, (v k - values x S' k) * c k := fun a c v => by
    simp [lin, Fin.sum_univ_three]
    ring
  have hlin0 : ∀ a c (v : Fin 3 → ℂ), eval (Matrix.vecCons 0 v) (lin a c) = ∑ k, v k * c k :=
    fun a c v => by
      simp [lin, Fin.sum_univ_three]
      ring
  let G : ℂ → ℂ → MvPolynomial (Fin 4) ℂ := fun z w => lin (S' z w).det fun k => m k z * m k w
  let D : Fin 3 → MvPolynomial (Fin 4) ℂ := fun i =>
    X 0 * lin (triangle S' p r (x i)).trace (fun k => T k (x i)) ^ 2 -
      C 4 * (G p (x i) * G (x i) r * G r p)
  have hC : ∀ {n : ℕ} (a : ℂ) {P : MvPolynomial (Fin 4) ℂ}, P.IsHomogeneous n →
      (C a * P).IsHomogeneous n := fun {n} a P hP => by
    simpa using (isHomogeneous_C (Fin 4) a).mul hP
  have hD : ∀ i, (D i).IsHomogeneous 3 := fun i =>
    ((isHomogeneous_X ℂ 0).mul ((hlin _ _).pow 2)).sub
      (hC 4 (((hlin _ _).mul (hlin _ _)).mul (hlin _ _)))
  refine ⟨(D 2 - C (e (x 2) ^ 2) * D 0 - C (f (x 2) ^ 2) * D 1) ^ 2 -
    C (4 * e (x 2) ^ 2 * f (x 2) ^ 2) * (D 0 * D 1), fun h0 => ?_, ?_,
    fun ρ S N hS hN0 hNd hN => ?_⟩
  · have a0 : m 0 (x 1) * m 0 (x 2) = 1 := hx.apply_mul 0
    have a1 : m 1 (x 2) * m 1 (x 0) = 1 := hx.apply_mul 1
    have a2 : m 2 (x 0) * m 2 (x 1) = 1 := hx.apply_mul 2
    have b0 := left_ne_zero_of_mul_eq_one a0
    have b1 := right_ne_zero_of_mul_eq_one a1
    have m0 : ∀ z, m 0 z = m 0 (x 1) * f z := fun z => by
      rw [hef _ (hx.mem_differentials 0) z, hx.apply_self, zero_mul, zero_add]
    have m1 : ∀ z, m 1 z = m 1 (x 0) * e z := fun z => by
      rw [hef _ (hx.mem_differentials 1) z, hx.apply_self, zero_mul, add_zero]
    have m2 := hef _ (hx.mem_differentials 2)
    set y : Fin 3 → ℂ := ![-(m 2 (x 1) / m 0 (x 1)) ^ 2, -(m 2 (x 0) / m 1 (x 0)) ^ 2, 1] with hy
    have hG : ∀ z w, eval (Matrix.vecCons 0 y) (G z w) = e z * f w + f z * e w := fun z w => by
      rw [hlin0, Fin.sum_univ_three, m0 z, m0 w, m1 z, m1 w, m2 z, m2 w]
      simp only [hy, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp
      linear_combination (e z * f w + f z * e w) * a2
    have hD0 : ∀ i, eval (Matrix.vecCons 0 y) (D i) = -4 * ((e p * f (x i) + f p * e (x i)) *
        (e (x i) * f r + f (x i) * e r) * (e r * f p + f r * e p)) := fun i => by
      rw [← hG, ← hG, ← hG]
      simp [D]
    have key := congrArg (eval (Matrix.vecCons 0 y)) h0
    simp only [map_sub, map_mul, map_pow, hD0, eval_C, e1, e2, f1, f2, map_zero] at key
    have k2 : e (x 2) ≠ 0 := fun h => by
      rw [m1 (x 2), h] at a1
      simp at a1
    have k3 : f (x 2) ≠ 0 := fun h => by
      rw [m0 (x 2), h] at a0
      simp at a0
    rw [m0 p, m1 r, m1 p, m0 r] at hw1 hw2
    have k4 : e r * f p + f r * e p ≠ 0 := fun h => hw1 (by
      linear_combination m 0 (x 1) * m 1 (x 0) * h)
    have k5 : e r * f p - f r * e p ≠ 0 := fun h => hw2 (by
      linear_combination m 0 (x 1) * m 1 (x 0) * h)
    have k6 : 16 * e (x 2) ^ 2 * f (x 2) ^ 2 * (e r * f p + f r * e p) ^ 2 *
        (e r * f p - f r * e p) ^ 2 = 0 := by
      linear_combination key
    simp [k2, k3, k4, k5] at k6
  · exact ((((hD 2).sub (hC _ (hD 0))).sub (hC _ (hD 1))).pow 2).sub (hC _ ((hD 0).mul (hD 1)))
  · obtain ⟨v, hv, hv'⟩ := exists_discriminant_eq_sq hS h hfree hN0 hNd hN hp hr hpr'
    have hG : ∀ z ∈ upperHalfPlaneSet, ∀ w ∈ upperHalfPlaneSet, (∀ γ, moebius (ι γ) z ≠ w) →
        eval (Matrix.vecCons 1 (values x S)) (G z w) = (S z w).det := fun z hz w hw hn => by
      rw [hlin1, det_eq_add_sum hS hS' h hfree hx hz hw hn]
    have hDv : ∀ i, eval (Matrix.vecCons 1 (values x S)) (D i) = v (x i) ^ 2 := fun i => by
      have hxi := hx.mem i
      rw [← hv' _ hxi (hpr i), discriminant_eq, det_triangle, hT ρ S hS _ hxi (hpr i), ← hlin1,
        ← hG p hp _ hxi (hpr i p (by simp)), ← hG _ hxi r hr
          (forall_moebius_ne_comm hxi (hpr i r (by simp))), ← hG r hr p hp hpr']
      simp [D]
    have h2 := hef v hv (x 2)
    simp only [map_sub, map_mul, map_pow, hDv, eval_C, h2]
    ring

end FurtherTheory.Faithful.Szego
