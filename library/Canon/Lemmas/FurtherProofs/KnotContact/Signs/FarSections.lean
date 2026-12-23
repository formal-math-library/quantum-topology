/-
Sections of the half plane that vanish far out.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.HasSignRule
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.SpanningLists
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Sections that vanish far out

The sections of the half plane that vanish far out form a space of infinite dimension, and a
Cauchy-Riemann operator maps them to right-hand sides that vanish far out.

## Main definitions

* `KnotContact.vanishingFar`: the maps that vanish far out.

## Main results

* `KnotContact.dbarOperator_mem_vanishingFar`: their images.
* `KnotContact.not_finiteDimensional_sections`: the dimension is infinite.
-/

open FloerAnalysis.Orientation Module Set SingularInstanton Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

/-- The maps that vanish far out in the half plane. -/
def vanishingFar : Submodule ℝ (ℂ → Vec) where
  carrier := {ξ | ∃ ρ : ℝ, ∀ z ∈ upperHalf, ρ ≤ ‖z‖ → ξ z = 0}
  add_mem' := by
    rintro ξ η ⟨ρ, h⟩ ⟨ρ', h'⟩
    exact ⟨max ρ ρ', fun z hz hm => by
      rw [Pi.add_apply, h z hz ((le_max_left _ _).trans hm), h' z hz ((le_max_right _ _).trans hm),
        add_zero]⟩
  zero_mem' := ⟨0, fun _ _ _ => rfl⟩
  smul_mem' c ξ := fun ⟨ρ, h⟩ => ⟨ρ, fun z hz hm => by rw [Pi.smul_apply, h z hz hm, smul_zero]⟩

/-- A radius outside of which all members of a list vanish. -/
theorem exists_radius {m : ℕ} {ψ : Fin m → ℂ → Vec} (h : ∀ j, ψ j ∈ vanishingFar) :
    ∃ ρ : ℝ, ∀ j, ∀ z ∈ upperHalf, ρ ≤ ‖z‖ → ψ j z = 0 := by
  choose ρ hρ using h
  obtain ⟨M, hM⟩ := (finite_range ρ).bddAbove
  exact ⟨M, fun j z hz hm => hρ j z hz ((hM (mem_range_self j)).trans hm)⟩

/-- Lists of maps that vanish far out, one after the other. -/
theorem append_mem_vanishingFar {m n : ℕ} {ψ : Fin m → ℂ → Vec} {χ : Fin n → ℂ → Vec}
    (hψ : ∀ j, ψ j ∈ vanishingFar) (hχ : ∀ j, χ j ∈ vanishingFar) (j : Fin (m + n)) :
    Fin.append ψ χ j ∈ vanishingFar := by
  induction j using Fin.addCases with
  | left j => exact (Fin.append_left ψ χ j).symm ▸ hψ j
  | right j => exact (Fin.append_right ψ χ j).symm ▸ hχ j

/-- The image of a section that vanishes far out vanishes far out. -/
theorem dbarOperator_mem_vanishingFar (B : ℂ → Vec →L[ℝ] Vec) {ξ : ℂ → Vec}
    (hξ : ξ ∈ vanishingFar) : dbarOperator (Fin.elim0 : Fin 0 → ℝ) B ξ ∈ vanishingFar := by
  obtain ⟨ρ, h⟩ := hξ
  exact ⟨ρ + 1, fun z hz hm => EndProblem.dbarOperator_eq_zero h hz hm⟩

variable {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {top : EndOperator} {r : Vec}

omit [CompleteSpace W] [CompleteSpace E] in
/-- The sections that vanish far out have infinite dimension. -/
theorem not_finiteDimensional_sections (R : EndRealisation top r W E) :
    ¬ FiniteDimensional ℝ (R.source ⊓ vanishingFar : Submodule ℝ (ℂ → Vec)) := by
  intro hfin
  let p : ℕ → ℂ := fun k => 3 * k + 2 * Complex.I
  let β (k : ℕ) : ContDiffBump (p k) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let ξ (k : ℕ) (z : ℂ) : Vec := β k z • fun _ => 1
  have h0 (k : ℕ) {z : ℂ} (hz : 1 ≤ dist z (p k)) : ξ k z = 0 := by
    simp only [ξ, (β k).zero_of_le_dist hz, zero_smul]
  have him (k : ℕ) {z : ℂ} (hz : z.im ≤ 1) : 1 ≤ dist z (p k) := by
    rw [Complex.dist_eq]
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    have h : (z - p k).im = z.im - 2 := by simp [p]
    rw [h, abs_of_nonpos (by linarith)]
    linarith
  have hmem (k : ℕ) : ξ k ∈ R.source ⊓ vanishingFar := by
    have hfar : ∀ z, ‖p k‖ + 1 ≤ ‖z‖ → ξ k z = 0 := fun z hz => h0 k (by
      have := norm_sub_norm_le z (p k)
      rw [dist_eq_norm]
      linarith)
    refine ⟨?_, _, fun z _ => hfar z⟩
    rw [R.coe_source]
    refine ⟨fun z hz => h0 k (him k ?_), ((β k).contDiff.smul contDiff_const).contDiffOn,
      fun s _ => ⟨0, ?_⟩, fun i => i.elim0, 0, ?_⟩
    · rw [puncturedHalf_elim0] at hz
      have : z.im < 0 := not_le.1 hz
      linarith
    · rw [map_zero, h0 k (him k (by simp))]
    · refine IsExpDecaying.congr_of_lt (g := fun _ => 0) (R := ‖p k‖ + 1)
        (fun n => ⟨1, one_pos, 0, 0, fun w _ _ => by simp⟩) fun w _ h => ?_
      rw [zero_smul, sub_zero, hfar _ (by
        rw [Complex.norm_exp]
        linarith [Real.add_one_le_exp w.re])]
  have hval (i j : ℕ) : ξ j (p i) = if i = j then (fun _ => 1 : Vec) else 0 := by
    split_ifs with h
    · subst h
      simp only [ξ, (β i).one_of_mem_closedBall (Metric.mem_closedBall_self (β i).rIn_pos.le),
        one_smul]
    · refine h0 j ?_
      have h1 : p i - p j = ((3 * ((i : ℤ) - j) : ℤ) : ℂ) := by
        simp [p]
        ring
      have h2 : (1 : ℤ) ≤ |3 * ((i : ℤ) - j)| := Int.one_le_abs (by omega)
      rw [dist_eq_norm, h1, Complex.norm_intCast]
      exact_mod_cast h2
  have hli : LinearIndependent ℝ fun k =>
      (⟨ξ k, hmem k⟩ : (R.source ⊓ vanishingFar : Submodule ℝ (ℂ → Vec))) := by
    refine linearIndependent_iff'.2 fun s g h i hi => ?_
    have h1 := congrFun (congrFun (congrArg Subtype.val h) (p i)) 0
    simpa [hval, hi, ite_apply] using h1
  exact not_finite_iff_infinite.2 inferInstance hli.finite

end KnotContact

end
