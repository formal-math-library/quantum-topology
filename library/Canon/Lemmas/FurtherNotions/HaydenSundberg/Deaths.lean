/-
Two round circles side by side die one after the other.
-/
import Canon.Lemmas.Diagram.BlackboardWitness
import Canon.Lemmas.Knot.Cobordism.StillFrame
import Canon.Lemmas.FurtherProofs.DiscPair.CappingMovies
import Canon.Lemmas.FurtherProofs.DiscPair.CircleDeath

/-!
# Two circles die one after the other

A diagram of two circles without crossings has a frame whose circles are round and lie side by
side.  This frame is capped off by a movie of two deaths.

## Main definitions

* `FurtherNotions.HaydenSundberg.circleFrame`: the circles of the trivial link as a frame of a code
  without crossings.

## Main results

* `FurtherNotions.HaydenSundberg.exists_isShownBy_death`: one of the circles dies.
* `FurtherNotions.HaydenSundberg.exists_isCappingMovie`: two circles die one after the other.
-/

open Diagram Knot Knot.HaydenSundberg Set
open scoped Manifold

noncomputable section

namespace FurtherNotions.HaydenSundberg

variable {X Y : Σ P : PD, P.Orientation}

/-- The circles of the standard trivial link, counted from the last to the first, as a frame of a
code without crossings. -/
def circleFrame (X : Σ P : PD, P.Orientation) (hX : X.1.numCrossings = 0) : Frame X :=
  let L := (trivialLink X.1.loops).sublink Fin.revPerm.toEmbedding
  have hflat : ∀ i t, L i t 2 = 0 := fun _ _ => rfl
  let D : PlaneDiagram X.1.loops := PlaneDiagram.ofLinkInjective L
    (vertProj_deriv_ne_zero_of_flat L hflat) (sameParam_of_vertProj_eq_of_flat L hflat)
  have hD : D.crossings = ∅ := PlaneDiagram.crossings_ofLinkInjective _ _ _
  have hc : ∀ c : X.1.Crossing, False := fun c => (Fin.cast hX c).elim0
  { n := X.1.loops
    link := L
    diagram := D
    isProjectionOf := PlaneDiagram.isProjectionOf_ofLinkInjective _ _ _
    comp := fun d => (hc d.1).elim
    par := fun d => (hc d.1).elim
    isMarking := by
      refine ⟨fun d => (hc d.1).elim, fun c => (hc c).elim, fun c => (hc c).elim,
        fun c => (hc c).elim, ?_, fun d => (hc d.1).elim, ?_⟩
      · rw [hD]
        exact ⟨fun c _ => (hc c).elim, fun c _ => (hc c).elim, fun p hp => hp.elim⟩
      · simp [hD]
    loop := (Equiv.subtypeUnivEquiv fun i θ => by rw [hD]; exact notMem_empty _).symm }

/-- One of the circles of a code without crossings dies, and the others stay. -/
theorem exists_isShownBy_death (hX : X.1.numCrossings = 0) (hY : Y.1.numCrossings = 0)
    (h : X.1.loops = Y.1.loops + 1) :
    ∃ (s : MovieStep X Y) (S : LinkCobordism (circleFrame X hX).link (circleFrame Y hY).link),
      s.kind = .death ∧ s.IsShownBy (circleFrame X hX) (circleFrame Y hY) S := by
  have hdist : ∀ i j : Fin X.1.loops, i ≠ j →
      4 * (1 / 4) ≤ |(!₂[(i.rev : ℝ), 0, 0] : EuclideanSpace ℝ (Fin 3)) 0 -
        (!₂[(j.rev : ℝ), 0, 0] : EuclideanSpace ℝ (Fin 3)) 0| := fun i j hij => by
    have hne : ((i.rev : ℕ) : ℤ) - (j.rev : ℕ) ≠ 0 := by
      have := Fin.rev_injective.ne hij
      omega
    have := Int.one_le_abs hne
    show (4 * (1 / 4) : ℝ) ≤ |((i.rev : ℕ) : ℝ) - (j.rev : ℕ)|
    exact_mod_cast (by norm_num : (4 * (1 / 4) : ℝ) ≤ 1).trans (by exact_mod_cast this)
  have hround : ∀ (i : Fin X.1.loops) t, (circleFrame X hX).link i t =
      FarFloer.HaydenSundberg.roundCircle !₂[(i.rev : ℝ), 0, 0] (1 / 4) 1 t := fun i t => by
    show latticeCircle i.rev t = _
    ext k
    fin_cases k <;> simp [latticeCircle, FarFloer.HaydenSundberg.roundCircle, div_eq_inv_mul]
  have hrest : ∀ (i : Fin Y.1.loops) t, (circleFrame Y hY).link i t =
      (circleFrame X hX).link ((finCongr h).symm (Equiv.refl _ i).succ) t := fun i t => by
    show latticeCircle i.rev t = latticeCircle ((finCongr h).symm i.succ).rev t
    congr 1
    simp [Fin.val_rev]
    omega
  obtain ⟨-, -, S, s, -, -, -, hs, hS⟩ := FarFloer.HaydenSundberg.exists_circleDeath
    (circleFrame X hX) (circleFrame Y hY) h _ (fun _ => 1) (by norm_num) (fun _ => .inl rfl)
    hdist hround (Equiv.refl _) hrest
  refine ⟨s, S, hs, _, _, _, S, _, isPlanarIsotopy_cylinder_of_numCrossings_eq_zero hX _, ?_,
    isPlanarIsotopy_cylinder_of_numCrossings_eq_zero hY _, FurtherTheory.isotopicB_compose
      (LinkCobordism.isotopic_cylinder_stack S) (LinkCobordism.isotopic_stack_cylinder _)⟩
  rw [MovieStep.IsRealizedBy, hs]
  exact hS

/-- **Two round circles side by side are capped off by two deaths.** -/
theorem exists_isCappingMovie (hX : X.1.numCrossings = 0) (h : X.1.loops = 2) :
    ∃ (G : Frame X) (Z : Frame emptyCode) (J : List (Σ Y : Σ P : PD, P.Orientation, Frame Y))
      (m : Knot.Movie X emptyCode) (S : LinkCobordism G.link Z.link),
      IsCappingMovie m ∧ m.Represents G J Z S := by
  let Y : Σ P : PD, P.Orientation := ⟨{ emptyCode.1 with loops := 1 },
    { emptyCode.2 with loopDir := fun _ => true }⟩
  obtain ⟨s, S, hs, hS⟩ := exists_isShownBy_death (Y := Y) hX rfl h
  obtain ⟨s', S', hs', hS'⟩ := exists_isShownBy_death (X := Y) (Y := emptyCode) rfl rfl rfl
  refine ⟨_, _, _, ((Movie.nil _).snoc s).snoc s', S.stack S', ?_,
    (Movie.represents_snoc_snoc _ s s' _ _ _ _).2 ⟨[], _, S, S', rfl,
      (Movie.represents_single s _ _ _ _).2 ⟨rfl, hS⟩, hS', FurtherTheory.isotopicB_self _⟩⟩
  rw [IsCappingMovie]
  exact ⟨FurtherProofs.DiscPair.isCappingMovie_single (.inr (.inr hs)), .inr (.inr hs')⟩

end FurtherNotions.HaydenSundberg

end
