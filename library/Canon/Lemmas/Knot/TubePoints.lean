/-
Copies of a knot at different points of the disc of a tube.
-/
import Canon.Lemmas.Knot.ParallelExistence
import Mathlib.Analysis.Complex.Basic

/-!
# Parallels at moving points

Distinct points of the plane can be moved, staying distinct, to equally spaced points of a line
in a general direction.  So a tube carries any two configurations of `k` points to isotopic
parallels of the core.

## Main results

* `Complex.exists_direction`: a direction parallel to none of finitely many vectors.
* `Knot.Tube.isotopic_constLinks`: parallels at any two configurations are isotopic.
-/

open Metric
open scoped Manifold ContDiff

noncomputable section

/-- A direction parallel to none of finitely many nonzero complex numbers. -/
theorem Complex.exists_direction {ι : Type*} [Finite ι] (v : ι → ℂ) :
    ∃ s : ℂ, ∀ i, v i ≠ 0 → ∀ a b : ℝ, a • v i + b • s = 0 → a = 0 ∧ b = 0 := by
  obtain ⟨x, hx⟩ := (Set.finite_range fun i => (v i).im / (v i).re).exists_notMem
  refine ⟨⟨1, x⟩, fun i hi a b h => ?_⟩
  have hre : a * (v i).re + b = 0 := by simpa using congrArg Complex.re h
  have him : a * (v i).im + b * x = 0 := by simpa using congrArg Complex.im h
  have hb : b = -(a * (v i).re) := by linarith
  have ha : a * ((v i).im - x * (v i).re) = 0 := by
    rw [hb] at him
    linarith
  rcases mul_eq_zero.1 ha with h0 | h0
  · exact ⟨h0, by rw [hb, h0, zero_mul, neg_zero]⟩
  exfalso
  by_cases hr : (v i).re = 0
  · rw [hr, mul_zero, sub_zero] at h0
    exact hi (Complex.ext hr h0)
  · exact hx ⟨i, (div_eq_iff hr).2 (by linarith)⟩

namespace Knot.Tube

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Tube K) {k : ℕ}

/-- Parallels at two configurations whose segments keep the points apart are isotopic. -/
theorem isotopic_of_segments {a b : Fin k → ℂ} {D D' : Link (𝓡 3)
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    (hD : ∀ j t, D j t = T 0 (t, a j)) (hD' : ∀ j t, D' j t = T 0 (t, b j))
    (hab : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → Function.Injective fun j => (1 - u) • a j + u • b j) :
    D.IsotopicB D' := by
  have hinj : ∀ u : ℝ, Function.Injective fun j =>
      (1 - Real.smoothTransition u) • a j + Real.smoothTransition u • b j := fun u =>
    hab _ (Real.smoothTransition.nonneg u) (Real.smoothTransition.le_one u)
  choose F hF using fun u => T.exists_constLink _ (hinj u)
  have hFs : Link.IsSmoothFamily F := by
    intro c
    have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
        (1 - Real.smoothTransition p.1) • a c + Real.smoothTransition p.1 • b c :=
      ((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).smul
        contDiff_const).add
        ((Real.smoothTransition.contDiff.comp contDiff_fst).smul contDiff_const)
    exact ((T.contMDiff 0).comp ((Link.contMDiff_prod_iff_contDiff.2 contDiff_snd).prodMk
      (Link.contMDiff_prod_iff_contDiff.2 hc))).congr fun p => hF p.1 c p.2
  have h0 : F 0 = D := Link.ext fun c t => by
    rw [hF, hD]
    simp [Real.smoothTransition.zero]
  have h1 : F 1 = D' := Link.ext fun c t => by
    rw [hF, hD']
    simp [Real.smoothTransition.one]
  exact h0 ▸ h1 ▸ Link.isotopic_of_isSmoothFamily hFs 0 1

/-- **Moving the points.**  Parallels at any two configurations of distinct points are
isotopic. -/
theorem isotopic_constLinks {a b : Fin k → ℂ} (ha : Function.Injective a)
    (hb : Function.Injective b) {D D' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    (hD : ∀ j t, D j t = T 0 (t, a j)) (hD' : ∀ j t, D' j t = T 0 (t, b j)) :
    D.IsotopicB D' := by
  obtain ⟨s, hs⟩ := Complex.exists_direction fun p : Option ((Fin k × Fin k) ⊕ (Fin k × Fin k)) =>
    p.elim 1 (Sum.elim (fun q => a q.1 - a q.2) fun q => b q.1 - b q.2)
  have hs0 : s ≠ 0 := fun h => by simpa using (hs none one_ne_zero 0 1 (by simp [h])).2
  let c : Fin k → ℂ := fun j => ((j : ℕ) : ℝ) • s
  have hc : Function.Injective c := fun i j h =>
    Fin.ext (Nat.cast_injective (R := ℝ) (smul_left_injective ℝ hs0 h))
  obtain ⟨E, hE⟩ := T.exists_constLink c hc
  have key : ∀ d : Fin k → ℂ, (∀ i j, i ≠ j → ∀ x y : ℝ,
      x • (d i - d j) + y • s = 0 → x = 0 ∧ y = 0) →
      ∀ u : ℝ, 0 ≤ u → u ≤ 1 → Function.Injective fun j => (1 - u) • d j + u • c j := by
    intro d hd u _ _ i j h
    by_contra hij
    have he : (1 - u) • (d i - d j) + (u * (((i : ℕ) : ℝ) - (j : ℕ))) • s = 0 := by
      rw [← sub_eq_zero.2 h]
      simp only [c, smul_sub, sub_smul, mul_smul]
      abel
    obtain ⟨h1, h2⟩ := hd i j hij _ _ he
    rw [show u = 1 by linarith, one_mul] at h2
    exact hij (Fin.ext (Nat.cast_injective (R := ℝ) (sub_eq_zero.1 h2)))
  exact (T.isotopic_of_segments hD hE (key a fun i j hij =>
      hs (some (Sum.inl (i, j))) (sub_ne_zero.2 (ha.ne hij)))).trans
    (T.isotopic_of_segments hD' hE (key b fun i j hij =>
      hs (some (Sum.inr (i, j))) (sub_ne_zero.2 (hb.ne hij)))).symm

end Knot.Tube
