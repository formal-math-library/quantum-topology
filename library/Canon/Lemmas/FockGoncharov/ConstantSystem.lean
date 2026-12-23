/-
Framed local systems with trivial transport, and points near the corners of the ideal triangle.
-/
import Canon.FockGoncharov.HigherTeichmuller.FramedLocalSystem
import Canon.Surface.IdealTriangulation
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Framed local systems with trivial transport

## Main definitions and statements

* `FockGoncharov.constantSystem Φ`: trivial transport and the flag `Φ p` at the puncture `p`.
* `FockGoncharov.neBot_corner`: the ideal triangle has points near each of its corners.
-/

open CategoryTheory Filter Topology Matrix
open scoped MatrixGroups

namespace FockGoncharov

universe u v

variable {K : Type v} [Field K] {m : ℕ} {M : Type u} [TopologicalSpace M] {P : Finset M}

/-- The trivial local system with a constant flag at each puncture. -/
noncomputable def constantSystem (Φ : P → Flag K m) : FramedLocalSystem K m P where
  localSystem := (Functor.const _).obj (SingleObj.star _)
  flag p _ := Φ p
  flag_flat _ := ⟨Set.univ, univ_mem, fun _ _ _ _ => (one_smul _ _).symm⟩

@[simp] theorem transport_constantSystem (Φ : P → Flag K m) {x y : ↥((P : Set M)ᶜ)}
    (γ : Path x y) : transport (constantSystem Φ).localSystem γ = 1 :=
  rfl

/-- There are points of the ideal triangle as near a vertex as one likes. -/
theorem neBot_corner (i : Fin 3) :
    NeBot (comap (Subtype.val : Surface.idealTriangle → Fin 3 → ℝ)
      (𝓝 (Pi.single i 1 : Fin 3 → ℝ))) := by
  refine mem_closure_iff_comap_neBot.1 ?_
  refine mem_closure_of_tendsto (b := atTop) (f := fun n : ℕ =>
    (1 - 1 / ((n : ℝ) + 1)) • (Pi.single i 1 : Fin 3 → ℝ) +
      (1 / ((n : ℝ) + 1)) • (fun _ => (1 : ℝ) / 3)) ?_ (Eventually.of_forall fun n => ?_)
  · have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub ht).smul_const (Pi.single i 1 : Fin 3 → ℝ)).add
      (ht.smul_const (fun _ : Fin 3 => (1 : ℝ) / 3))
  · have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hn1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [n.cast_nonneg (α := ℝ)]
    generalize 1 / ((n : ℝ) + 1) = t at hn hn1 ⊢
    refine ⟨⟨fun j => ?_, ?_⟩, fun j => ?_⟩
    · rcases eq_or_ne j i with rfl | h <;> simp [*] <;> nlinarith
    · rw [Fin.sum_univ_three]
      fin_cases i <;> simp <;> ring
    · rcases eq_or_ne j i with rfl | h <;> simp [*] <;> intro e <;> nlinarith

end FockGoncharov
