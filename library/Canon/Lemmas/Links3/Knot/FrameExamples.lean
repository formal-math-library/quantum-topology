/-
Frames of links without crossings, and of a circle with a kink.
-/
import Canon.Knot.Movie
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.Knot.Cobordism.KinkFamily

/-!
# Frames of links without crossings

A frame of a movie is a link above its diagram, with a code placed on the diagram.

## Main definitions and results

* `Knot.loopsFrame`: the frame of a link whose diagram has no crossings.
* `Knot.exists_frame_with_crossing`: a frame whose code has darts.
-/

open Diagram Diagram.Witness

open scoped Manifold

noncomputable section

namespace Knot

variable {n : ℕ}

/-- The oriented code without crossings and with `n` free loops. -/
def loopsCode (n : ℕ) : Σ P : PD, P.Orientation :=
  ⟨⟨0, fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0,
    PD.overOfOdd (fun c => c.elim0), PD.overOfOdd_rot _, n⟩,
    ⟨fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0, fun _ => true⟩⟩

/-- The code without crossings is placed on a diagram without crossings. -/
theorem isMarking_loopsCode {D : PlaneDiagram n} (h : D.crossings = ∅) :
    (loopsCode n).1.IsMarking (loopsCode n).2 D (fun d => d.1.elim0) (fun d => d.1.elim0) := by
  refine ⟨fun d => d.1.elim0, fun c => c.elim0, fun c => c.elim0, fun c => c.elim0, ?_,
    fun d => d.1.elim0, ?_⟩
  · rw [h]
    exact ⟨fun c _ => c.elim0, fun c _ => c.elim0, fun p hp => hp.elim⟩
  · show n = Nat.card {i : Fin n // ∀ t, D i t ∉ D.crossings}
    rw [h]
    simp

/-- The frame of a link whose diagram has no crossings. -/
def loopsFrame (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (D : PlaneDiagram n) (hD : D.IsProjectionOf L) (h : D.crossings = ∅) : Frame (loopsCode n) :=
  ⟨n, L, D, hD, fun d => d.1.elim0, fun d => d.1.elim0, isMarking_loopsCode h,
    (Equiv.subtypeUnivEquiv fun i θ => by rw [h]; exact Set.notMem_empty _).symm⟩

/-- The projection of the circle without a kink has no crossings. -/
theorem crossings_kinkDiagram_false : (kinkDiagram false false true true).crossings = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 ?_
  rintro _ ⟨i, j, s, t, rfl, h, hne⟩
  rw [kinkDiagram_false_false_apply, kinkDiagram_false_false_apply] at h
  have h0 : Real.cos t = Real.cos s := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : Real.sin t = Real.sin s := congrFun (congrArg WithLp.ofLp h) 1
  exact hne ⟨Subsingleton.elim i j, (sameParam_of_sin_eq_of_cos_eq h1.symm h0.symm).2⟩

/-- A frame whose code has a crossing. -/
theorem exists_frame_with_crossing :
    ∃ (X : Σ P : PD, P.Orientation) (_ : Frame X), Nonempty X.1.Dart := by
  obtain ⟨P, o, comp, par, hm⟩ := PD.exists_presents (kinkDiagram true false true true)
  refine ⟨⟨P, o⟩, ⟨1, kinkLink 1, kinkDiagram true false true true,
    isProjectionOf_kinkLink true kinkMix_one, comp, par, hm,
    (finCongr hm.2.2.2.2.2.2).trans (Finite.equivFin _).symm⟩, ?_⟩
  have hcr : kinkDiagram true false true true 0 (Real.pi / 6) ∈
      (kinkDiagram true false true true).crossings := by
    refine ⟨0, 0, Real.pi / 6, 5 * Real.pi / 6, rfl, ?_, ?_⟩
    · rw [kinkDiagram_five_pi_div_six, kinkDiagram_pi_div_six]
    · rintro ⟨-, k, hk⟩
      have h1 : (3 * k : ℝ) = -1 := by
        have := Real.pi_pos
        field_simp at hk
        linarith
      have h2 : 3 * k = -1 := by exact_mod_cast h1
      omega
  obtain ⟨c, -, -⟩ := hm.2.2.2.2.1.surjOn hcr
  exact ⟨(c, 0)⟩

end Knot
