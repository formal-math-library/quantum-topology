/-
The strand code of a reversed diagram is the strand code read backwards.
-/
import Canon.Lemmas.SharedLemmasB.Proofs.PlaneDiagram.Basic
import Canon.Lemmas.FloerLinks.GrigsbyNi.Seam.CodeReverse
import Canon.Lemmas.FloerLinks.GrigsbyNi.Seam.RayCircles
import Canon.Topology.Knot.Diagram.Basic

/-!
# Strand codes read backwards and reversed diagrams

A strand code records, for the passages through the crossings of a plane diagram and its meetings
with a ray, which of them follows which along the curves, and at every crossing the smoothing that
respects the directions.  `FloerLinks.GrigsbyNi.Seam.StrandCode.reverse` reads the code
backwards.  It is the code of the official reversed diagram, `KnotDiagram.reverse` for knots and
`Diagram.PlaneDiagram.reverse` for any number of components: a code belongs to a diagram exactly
when the reversed code belongs to the reversed diagram, for the same points of the curves.

## Main results

* `Published3.Links.ReversedStrandCode.isCode_reverse_iff`: plane diagrams of links.
* `Published3.Links.ReversedStrandCode.isCode_knotDiagram_reverse_iff`: knot diagrams.
-/

open Real SharedLemmasB.PlaneDiagram Diagram Reidemeister
open FloerLinks.GrigsbyNi.Seam

noncomputable section

namespace Published3.Links.ReversedStrandCode

variable {k n m : ℕ}

/-- The parameter point that is the same point of a curve run through backwards. -/
def back (p : Fin k × ℝ) : Fin k × ℝ := (p.1, -p.2)

/-- Run through backwards, the passage that follows another one comes before it. -/
theorem isNextPassage_back {Q : Type*} {T : Fin k → ℝ} {p : Q → Fin k × ℝ} {a b : Q}
    (h : IsNextPassage T p a b) : IsNextPassage T (fun q => back (p q)) b a := by
  obtain ⟨h1, j, h2, h3, h4⟩ := h
  refine ⟨h1.symm, j, ?_, ?_, fun c l hc hlt => h4 c (j - l) (hc.trans h1) ?_⟩
  all_goals simp only [back, h1] at *
  · linarith
  · linarith
  · push_cast
    constructor <;> linarith [hlt.1, hlt.2]

/-- Passages are in the reversed order exactly when the diagram is run through backwards. -/
theorem isNextPassage_back_iff {Q : Type*} {T : Fin k → ℝ} {p : Q → Fin k × ℝ} {a b : Q} :
    IsNextPassage T (fun q => back (p q)) b a ↔ IsNextPassage T p a b := by
  refine ⟨fun h => ?_, isNextPassage_back⟩
  have := isNextPassage_back h
  simpa only [back, neg_neg] using this

/-- **Codes of reversed link diagrams**: a strand code is the code of a plane diagram exactly when
the code read backwards is the code of the reversed diagram, at the same points of the curves. -/
theorem isCode_reverse_iff (P : PlaneDiagram k) (x : Fin n → Fin k × ℝ)
    (pt : Fin m → Bool → Fin k × ℝ) (S : StrandCode n m) :
    IsCode P.reverse (fun j => back (x j)) (fun c b => back (pt c b)) S.reverse ↔
      IsCode P x pt S := by
  have hpos : pos (fun j => back (x j)) (fun c b => back (pt c b)) =
      fun q => back (pos x pt q) := by
    funext q
    rcases q with j | c <;> rfl
  have hd : ∀ (i : Fin k) (t : ℝ), deriv (P.reverse i) (-t) = -deriv (P i) t := fun i t => by
    have h := PlaneDiagram.deriv_comp_flipParam (P i) true (-t)
    simp only [PlaneDiagram.flipParam, cond_true, neg_neg, neg_smul, one_smul] at h
    exact h
  have hdet : ∀ c, planeDet (deriv (P.reverse (back (pt c false)).1) (back (pt c false)).2)
      (deriv (P.reverse (back (pt c true)).1) (back (pt c true)).2) =
      planeDet (deriv (P (pt c false).1) (pt c false).2)
        (deriv (P (pt c true).1) (pt c true).2) := fun c => by
    rw [back, back, hd, hd]
    simp [planeDet]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun q => ?_, fun c => (h2 c).trans (by rw [hdet])⟩
    have h := h1 (S.succ q)
    rw [hpos, show S.reverse.succ (S.succ q) = q from S.succ.symm_apply_apply q] at h
    exact isNextPassage_back_iff.1 h
  · rintro ⟨h1, h2⟩
    refine ⟨fun q => ?_, fun c => (h2 c).trans (by rw [hdet])⟩
    have h := h1 (S.succ.symm q)
    rw [Equiv.apply_symm_apply] at h
    rw [hpos]
    exact isNextPassage_back_iff.2 h

/-- Two parameters are the same point of the circle when they have the same value there. -/
theorem sameParam_iff (i j : Fin 1) (s t : ℝ) :
    SameParam i j s t ↔ Circle.exp s = Circle.exp t := by
  rw [Circle.exp_eq_exp]
  exact ⟨fun h => h.2.imp fun _ h => by linarith,
    fun h => ⟨Subsingleton.elim _ _, h.imp fun _ h => by linarith⟩⟩

/-- The velocity of the curve of a knot diagram, read in the Euclidean plane. -/
theorem deriv_curve (D : KnotDiagram) (t : ℝ) :
    deriv (fun t => coordPair.symm (D.toFun (Circle.exp t))) t =
      coordPair.symm (deriv (fun t => D.toFun (Circle.exp t)) t) :=
  (coordPair.symm.hasFDerivAt.comp_hasDerivAt t
    (D.contDiff'.differentiable (by simp) t).hasDerivAt).deriv

/-- A knot diagram as a plane diagram with one component. -/
def planeDiagram (D : KnotDiagram) : PlaneDiagram 1 where
  toFun _ t := coordPair.symm (D.toFun (Circle.exp t))
  contDiff' _ := coordPair.symm.contDiff.comp D.contDiff'
  periodic' _ t := congrArg (fun z => coordPair.symm (D.toFun z)) (Circle.exp_add_two_pi t)
  deriv_ne_zero' _ t := by
    rw [deriv_curve]
    exact (map_ne_zero_iff _ coordPair.symm.injective).2 (D.deriv_ne_zero' t)
  transversal' i j s t h hne := by
    refine linearIndependent_of_planeDet_ne_zero ?_
    rw [deriv_curve, deriv_curve, planeDet_coordPair_symm]
    exact D.transversal' s t (fun e => hne ((sameParam_iff i j s t).2 e))
      (coordPair.symm.injective h)
  no_triple' i j k s t u h h' := by
    simp only [sameParam_iff]
    have h := coordPair.symm.injective h
    rcases D.double' _ _ _ h (h.trans (coordPair.symm.injective h')) with e | e | e
    exacts [.inl e, .inr (.inr e), .inr (.inl e)]
  IsOver _ t := Circle.exp t ∈ D.over
  isOver_periodic' _ t := by rw [Circle.exp_add_two_pi]
  isOver_crossing' i s h := by
    obtain ⟨w, hw, he⟩ := D.over_subset' _ h
    obtain ⟨t, rfl⟩ : ∃ t, Circle.exp t = w := ⟨_, Circle.exp_arg w⟩
    exact ⟨i, t, congrArg coordPair.symm he.symm, fun h' => hw ((sameParam_iff i i s t).1 h').symm⟩
  isOver_xor' i j s t h hne :=
    D.over_iff' _ _ (fun e => hne ((sameParam_iff i j s t).2 e)) (coordPair.symm.injective h)

/-- The reversed knot diagram, read as a plane diagram, is the reversed plane diagram. -/
theorem planeDiagram_reverse (D : KnotDiagram) :
    planeDiagram D.reverse = (planeDiagram D).reverse :=
  PlaneDiagram.ext
    (fun _ t => congrArg (fun z => coordPair.symm (D.toFun z)) (Circle.exp_neg t).symm)
    fun _ t => iff_of_eq (congrArg (· ∈ D.over) (Circle.exp_neg t).symm)

/-- **Codes of reversed knot diagrams**: a strand code is the code of a knot diagram exactly when
the code read backwards is the code of the reversed knot diagram, at the same points of the knot. -/
theorem isCode_knotDiagram_reverse_iff (D : KnotDiagram) (x : Fin n → Fin 1 × ℝ)
    (pt : Fin m → Bool → Fin 1 × ℝ) (S : StrandCode n m) :
    IsCode (planeDiagram D.reverse) (fun j => back (x j)) (fun c b => back (pt c b)) S.reverse ↔
      IsCode (planeDiagram D) x pt S := by
  rw [planeDiagram_reverse, isCode_reverse_iff]

end Published3.Links.ReversedStrandCode
