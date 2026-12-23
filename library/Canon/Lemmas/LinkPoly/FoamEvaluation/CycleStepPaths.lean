/-
The circles of a coloured cycle step from the pairing of the crossings of its two webs.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.CycleStepFar
import Canon.Lemmas.LinkPoly.FoamEvaluation.OpenPaths
import Canon.Lemmas.LinkPoly.FoamEvaluation.PlaneCrossings

/-!
# Circles of a cycle step by paths

A circle of a coloured cycle step rises from the lower plane to the cycle, runs along sides of it
and leads out to one of the planes.  So the circles with references are given by the references
and by the pairs of crossings of the two coloured webs that are joined along the cycle.

* `GlFoam.SlabFoam.eqvGen_stepArc_lower_upper`, `GlFoam.SlabFoam.eqvGen_stepArc_lower_lower`,
  `GlFoam.SlabFoam.eqvGen_stepArc_upper_upper`: the three kinds of paths.
* `GlFoam.IsCycleStep.openCircleCount_eq_paths`: the count.
-/

namespace GlFoam

namespace SlabFoam

variable {A A' : ℝ × ℝ → Prop} {B : ℝ × ℝ → ℝ × ℝ → Prop} {p q : ℝ × ℝ}

/-- Points joined along the cycle are joined in the middle plane. -/
theorem eqvGen_stepArc_side (h : Relation.EqvGen B p q) :
    Relation.EqvGen (StepArc A A' B) (p, 1 / 2) (q, 1 / 2) := by
  induction h with
  | rel p q h => exact .rel _ _ (.side p q h)
  | refl p => exact .refl _
  | symm p q _ ih => exact ih.symm _ _
  | trans p q r _ _ ih₁ ih₂ => exact ih₁.trans _ _ _ ih₂

/-- A path from the lower plane to the upper one. -/
theorem eqvGen_stepArc_lower_upper (hp : A p) (hq : A' q) (h : Relation.EqvGen B p q) :
    Relation.EqvGen (StepArc A A' B) (p, 0) (q, 1) :=
  (Relation.EqvGen.rel _ _ (.lower p hp)).trans _ _ _
    ((eqvGen_stepArc_side h).trans _ _ _ (.rel _ _ (.upper q hq)))

/-- A path between two points of the lower plane. -/
theorem eqvGen_stepArc_lower_lower (hp : A p) (hq : A q) (h : Relation.EqvGen B p q) :
    Relation.EqvGen (StepArc A A' B) (p, 0) (q, 0) :=
  (Relation.EqvGen.rel _ _ (.lower p hp)).trans _ _ _ ((eqvGen_stepArc_side h).trans _ _ _
    ((Relation.EqvGen.rel _ _ (.lower q hq)).symm _ _))

/-- A path between two points of the upper plane. -/
theorem eqvGen_stepArc_upper_upper (hp : A' p) (hq : A' q) (h : Relation.EqvGen B p q) :
    Relation.EqvGen (StepArc A A' B) (p, 1) (q, 1) :=
  ((Relation.EqvGen.rel _ _ (.upper p hp)).symm _ _).trans _ _ _
    ((eqvGen_stepArc_side h).trans _ _ _ (.rel _ _ (.upper q hq)))

/-- If every side of the cycle leads out, every arc leads to a plane. -/
theorem exists_plane_of_stepArc (exit : ∀ p q, B p q → ∃ r, (A r ∨ A' r) ∧ Relation.EqvGen B p r)
    {a b : (ℝ × ℝ) × ℝ} (h : StepArc A A' B a b) :
    ∃ w, (w.2 = 0 ∨ w.2 = 1) ∧ Relation.EqvGen (StepArc A A' B) a w := by
  cases h with
  | lower p hp => exact ⟨(p, 0), Or.inl rfl, .refl _⟩
  | upper p hp => exact ⟨(p, 1), Or.inr rfl, .rel _ _ (.upper p hp)⟩
  | side p q hpq =>
    obtain ⟨r, hr | hr, hpr⟩ := exit p q hpq
    · exact ⟨(r, 0), Or.inl rfl,
        (eqvGen_stepArc_side hpr).trans _ _ _ ((Relation.EqvGen.rel _ _ (.lower r hr)).symm _ _)⟩
    · exact ⟨(r, 1), Or.inr rfl,
        (eqvGen_stepArc_side hpr).trans _ _ _ (.rel _ _ (.upper r hr))⟩

end SlabFoam

namespace IsCycleStep

variable {n : ℕ} [NeZero n] {N m : ℕ} {Γ Γ' : PlaneWeb} {P : Fin n → ℝ × ℝ} {a : Bool}
  {R₀ R₁ : Finset ((ℝ × ℝ) × (ℝ × ℝ))} {i j : Fin N}

/-- **Circles of a cycle step.**  If `sP` and `tP` are the crossings through which positive arcs
come in and go out, paired as they are joined by the cycle, the circles with references are those
of these pairs and the references. -/
theorem openCircleCount_eq_paths (hs : IsCycleStep Γ Γ' m P a)
    (D : MvPolynomial.symmetricSubalgebra (Fin m) ℤ) (e : HasExits Γ Γ' P)
    (y : Colouring N hs.foam)
    (hb : FoamBetween.IsFillable ((hs.slab D).bottomPigments y))
    (ht : FoamBetween.IsFillable ((hs.slab D).topPigments y))
    (h₀ : IsLevelReference R₀ (Γ.upCrossings ((hs.slab D).bottomPigments y) i j)
      (Γ.downCrossings ((hs.slab D).bottomPigments y) i j))
    (h₁ : IsLevelReference R₁ (Γ'.upCrossings ((hs.slab D).topPigments y) i j)
      (Γ'.downCrossings ((hs.slab D).topPigments y) i j))
    {ι : Type} {sP tP : ι → (ℝ × ℝ) × ℝ} (hinj : Function.Injective sP)
    (hconn : ∀ x, Relation.EqvGen (SlabFoam.StepArc
      (fun p => Parted (Γ.coloursAt ((hs.slab D).bottomPigments y) p) i j)
      (fun p => Parted (Γ'.coloursAt ((hs.slab D).topPigments y) p) i j)
      fun p q => Parted (rimColours P ((hs.slab D).bottomPigments y)
        ((hs.slab D).topPigments y) (y.1 hs.membraneFacet) p q) i j) (sP x) (tP x))
    (hstarts : ∀ v : (ℝ × ℝ) × ℝ, (∃ x, sP x = v) ↔
      (v.2 = 0 ∧ v.1 ∈ Γ.upCrossings ((hs.slab D).bottomPigments y) i j) ∨
        (v.2 = 1 ∧ v.1 ∈ Γ'.downCrossings ((hs.slab D).topPigments y) i j))
    (hends : ∀ v : (ℝ × ℝ) × ℝ, (∃ x, tP x = v) ↔
      (v.2 = 0 ∧ v.1 ∈ Γ.downCrossings ((hs.slab D).bottomPigments y) i j) ∨
        (v.2 = 1 ∧ v.1 ∈ Γ'.upCrossings ((hs.slab D).topPigments y) i j)) :
    y.openCircleCount i j R₀ R₁ =
      arcCircleCount
        (Sum.elim sP (Sum.elim (fun r : ↥R₀ => (r.1.2, 0)) fun r : ↥R₁ => (r.1.1, 1)))
        (Sum.elim tP (Sum.elim (fun r : ↥R₀ => (r.1.1, 0)) fun r : ↥R₁ => (r.1.2, 1))) := by
  obtain ⟨b₀, b₁⟩ := (hs.slab D).startsAt_endsAt_bottom y (i := i) (j := j)
  obtain ⟨t₀, t₁⟩ := (hs.slab D).endsAt_startsAt_top y (i := i) (j := j)
  refine SlabFoam.openCircleCount_eq_paths hb ht (R₀ := R₀) (R₁ := R₁) (by rwa [b₀, b₁])
    (by rwa [t₀, t₁]) (SlabFoam.hasArcs_cycleStep (W := hs.slab D) (Equiv.refl _) (fun _ => rfl)
      hs.flowStep.isFanTriangulation y (fun t => congrFun (hs.pigments_eq D y) t) i j)
    (fun _ _ hab => SlabFoam.exists_plane_of_stepArc (fun p q hpq =>
      exists_exit_of_parted_rimColours hs.injective hs.three_le
        ((hs.slab D).isColouring_bottomPigments y) ((hs.slab D).isColouring_topPigments y)
        (hs.isPigmentStep D y) e.first e.second e.both hpq) hab)
    hinj hconn (fun v => ?_) fun v => ?_
  · rw [b₀, t₁]
    exact hstarts v
  · rw [b₁, t₀]
    exact hends v

end IsCycleStep

end GlFoam
