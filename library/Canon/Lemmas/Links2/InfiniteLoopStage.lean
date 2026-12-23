/-
The sequence of loop spaces of a spectrum, and a spectrum whose spaces are lines.
-/
import Canon.CobordismProgram.InfiniteLoop

/-!
# The loop spaces of a spectrum of lines

For the spectrum whose spaces are real lines and whose structure maps are `(t, x) ↦ 4 t (1 - t) x` a
loop keeps its value at the centre of the cube when it is suspended.
-/

namespace Published2.InfiniteLoopStage

open CategoryTheory Limits CobordismProgram
open scoped unitInterval Topology

/-- A functor takes the composites of a sequence of morphisms to those of its image. -/
theorem map_ofSequence_map {C D : Type*} [Category C] [Category D] (F : C ⥤ D) {X : ℕ → C}
    (f : ∀ n, X n ⟶ X (n + 1)) (p n : ℕ) (h : p ≤ n) :
    Functor.OfSequence.map (fun n => F.map (f n)) p n h =
      F.map (Functor.OfSequence.map f p n h) := by
  induction n, h using Nat.le_induction with
  | base => rw [Functor.OfSequence.map_id, Functor.OfSequence.map_id, F.map_id]
  | succ n h ih =>
    rw [Functor.OfSequence.map_comp _ p n (n + 1) h n.le_succ, ih,
      Functor.OfSequence.map_comp f p n (n + 1) h n.le_succ, F.map_comp,
      Functor.OfSequence.map_le_succ, Functor.OfSequence.map_le_succ]

/-- The spectrum of real lines with the structure maps `(t, x) ↦ 4 t (1 - t) x`. -/
noncomputable def line : SequentialSpectrum.{0} where
  space _ := ℝ
  base _ := 0
  structMap _ := ⟨fun p => 4 * p.1 * (1 - p.1) * p.2, by fun_prop⟩
  structMap_zero _ _ := by simp
  structMap_one _ _ := by simp
  structMap_base _ _ := by simp

/-- The centre of a cube. -/
noncomputable def centre (n : ℕ) : Fin n → I := fun _ => ⟨1 / 2, by norm_num, by norm_num⟩

/-- Suspending keeps the value at the centre. -/
theorem ofSequence_map_line_centre {p n : ℕ} (h : p ≤ n) (γ : loopStage line p) :
    (Functor.OfSequence.map (loopStageSucc line) p n h γ).1 (centre n) = γ.1 (centre p) := by
  induction n, h using Nat.le_induction with
  | base => rw [Functor.OfSequence.map_id]; rfl
  | succ n h ih =>
    rw [Functor.OfSequence.map_comp _ p n (n + 1) h n.le_succ, Functor.OfSequence.map_le_succ, ← ih]
    exact (congrArg (· * _) (by norm_num : 4 * (1 / 2 : ℝ) * (1 - 1 / 2) = 1)).trans (one_mul _)

end Published2.InfiniteLoopStage
