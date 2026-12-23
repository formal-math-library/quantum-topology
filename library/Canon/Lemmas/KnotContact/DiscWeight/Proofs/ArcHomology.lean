/-
The boundary arcs of a punctured disc as loops, and their classes in homology.
-/
import Canon.Lemmas.KnotContact.DiscWeight.BoundaryArcs
import Canon.Lemmas.KnotContact.DiscWeight.Proofs.TorusHomology

/-!
# The homology classes of the boundary arcs

Ekholm, Etnyre, Ng and Sullivan (*Knot contact homology*) complete each boundary arc of a punctured
disc to a loop on the conormal lift `Λ_K`, by the endpoint paths of its two ends, and take the class
of the loop in `H₁(Λ_K; ℤ)`.  `KnotContact.ConeDisc.HasArcClasses` counts the turns of coordinates
instead.  The two agree.

## Main definitions

* `KnotContact.ConeDisc.arcLoop`: a boundary arc completed to a loop.

## Main results

* `KnotContact.ConeDisc.hasArcClasses_iff_cls`: the classes are those of the loops.
-/

open Set Filter Topology FirstHomology
open KnotContact.ConormalTorus (longitude meridian cls_eq_of_changesBy eq_of_cls_eq)

noncomputable section

namespace KnotContact

variable {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase} {N : ℝ → Space} {b : unitConormal K}

namespace ConeDisc

variable (D : ConeDisc K J) (path : ∀ c, CappingPath b c) (j : Fin (D.arity + 1))

/-- The point where the boundary arc number `j` starts, when the arcs are run from `+∞` to `-∞`,
with its endpoint path: the beginning of the positive chord for the first arc, and then the end of
the negative chord before the arc. -/
def arcSource : Σ x : unitConormal K, Path x b :=
  (Fin.cons ⟨_, (path D.positive).start⟩ fun i => ⟨_, (path (D.negative i.rev)).finish⟩ :
    Fin (D.arity + 1) → Σ x : unitConormal K, Path x b) j

/-- The point where the arc stops, with its endpoint path: the beginning of the negative chord after
the arc, and the end of the positive chord for the last arc. -/
def arcTarget : Σ x : unitConormal K, Path x b :=
  (Fin.snoc (fun i => ⟨_, (path (D.negative i.rev)).start⟩) ⟨_, (path D.positive).finish⟩ :
    Fin (D.arity + 1) → Σ x : unitConormal K, Path x b) j

variable {D path j}

/-- A path from the first to the last point of the arc, completed to a loop by the endpoint
paths. -/
def arcLoop (γ : Path (D.arcSource path j).1 (D.arcTarget path j).1) : Path b b :=
  (D.arcSource path j).2.symm.trans (γ.trans (D.arcTarget path j).2)

/-- The loop of an arc turns as the definition of the classes says. -/
theorem HasArcClasses.cls_arcLoop {hN : IsSeifertNormal K N} {A : Fin (D.arity + 1) → Fin 2 → ℤ}
    (h : D.HasArcClasses hN path A) {γ : Path (D.arcSource path j).1 (D.arcTarget path j).1}
    (hγ : RunsAlong D.toFun (arcBetween D.puncture j.rev) γ.symm) :
    cls ℤ (arcLoop γ) = A j 0 • cls ℤ (longitude hN) + A j 1 • cls ℤ (meridian hN) := by
  obtain ⟨L, top, bot, left, right, start, finish, hL, htop, hbot, hlr, hch, hturn⟩ := h
  -- the coordinates at the two ends of an arc
  have hup (j : Fin (D.arity + 1)) : ∃ v w, Tendsto L (upperEnd D.puncture j.rev) (𝓝 v) ∧
      ChangesBy N (D.arcSource path j).2 w ∧ v + w = (Fin.cons (top + start D.positive) fun i =>
        left i.rev + finish (D.negative i.rev) : Fin (D.arity + 1) → Fin 2 → ℝ) j := by
    induction j using Fin.cases with
    | zero => exact ⟨top, _, by simpa [upperEnd] using htop, (hch _).1, rfl⟩
    | succ i =>
      exact ⟨left i.rev, _, by simpa [upperEnd, Fin.rev_succ] using (hlr i.rev).1, (hch _).2, rfl⟩
  have hlow (j : Fin (D.arity + 1)) : ∃ v w, Tendsto L (lowerEnd D.puncture j.rev) (𝓝 v) ∧
      ChangesBy N (D.arcTarget path j).2 w ∧ v + w = (Fin.snoc (fun i => right i.rev +
        start (D.negative i.rev)) (bot + finish D.positive) : Fin (D.arity + 1) → Fin 2 → ℝ) j := by
    induction j using Fin.lastCases with
    | last =>
      refine ⟨bot, finish D.positive, by simpa [lowerEnd] using hbot, ?_, by simp⟩
      rw [arcTarget, Fin.snoc_last]
      exact (hch _).2
    | cast i =>
      refine ⟨right i.rev, start (D.negative i.rev),
        by simpa [lowerEnd, Fin.rev_castSucc] using (hlr i.rev).2, ?_, by simp⟩
      rw [arcTarget, Fin.snoc_castSucc]
      exact (hch _).1
  obtain ⟨v, v', hv, hv', hv''⟩ := hup j
  obtain ⟨w, w', hw, hw', hw''⟩ := hlow j
  have hs {s : ℝ} (h : s ∈ arcBetween D.puncture j.rev) (i : Fin D.arity) : s ≠ D.puncture i :=
    (lt_or_ge (i : ℕ) j.rev).elim (fun hi => ((h i).1 hi).ne') fun hi => ((h i).2 hi).ne
  have h1 := (hγ.changesBy hN (isOpen_arcBetween _ _)
    (fun U hU => exists_inter_Iio_subset D.puncture_strictMono hU)
    (fun U hU => exists_inter_Ioi_subset D.puncture_strictMono hU)
    (fun s h => (hL s (hs h)).1.continuousWithinAt) (fun s h => (hL s (hs h)).2) hw hv).symm
  rw [Path.symm_symm] at h1
  have e : -v' + (-(v - w) + w') = fun l => 2 * Real.pi * A j l := by
    funext l
    rw [← hturn j l, ← hv'', ← hw'']
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
    ring
  exact cls_eq_of_changesBy hN (e ▸ hv'.symm.trans hN (h1.trans hN hw'))

variable (D path j) in
/-- **Every boundary arc is run along by a path** between its two ends. -/
theorem exists_runsAlong : ∃ γ : Path (D.arcSource path j).1 (D.arcTarget path j).1,
    RunsAlong D.toFun (arcBetween D.puncture j.rev) γ.symm := by
  have hs {s : ℝ} (h : s ∈ arcBetween D.puncture j.rev) (i : Fin D.arity) : s ≠ D.puncture i :=
    (lt_or_ge (i : ℕ) j.rev).elim (fun hi => ((h i).1 hi).ne') fun hi => ((h i).2 hi).ne
  obtain ⟨htop, hbot, hlr⟩ := D.tendsto_boundary_lift
  set f : ℝ → Phase := fun t => ((D.toFun t).1, direction (D.toFun t))
  have hup : Tendsto f (upperEnd D.puncture j.rev) (𝓝 (D.arcSource path j).1) := by
    induction j using Fin.cases with
    | zero => simpa [upperEnd, arcSource] using htop
    | succ i => simpa [upperEnd, Fin.rev_succ, arcSource] using (hlr i.rev).1
  have hlow : Tendsto f (lowerEnd D.puncture j.rev) (𝓝 (D.arcTarget path j).1) := by
    induction j using Fin.lastCases with
    | last => simpa [lowerEnd, arcTarget] using hbot
    | cast i => simpa [lowerEnd, Fin.rev_castSucc, arcTarget] using (hlr i.rev).2
  obtain ⟨s, hs', -⟩ := exists_inter_Iio_subset D.puncture_strictMono (j := j.rev) univ_mem
  obtain ⟨γ, hγ⟩ := KnotContact.exists_runsAlong (u := D.toFun) (isOpen_arcBetween _ j.rev)
    (ordConnected_arcBetween _ _) ⟨s, hs'⟩
    (fun U hU => exists_inter_Iio_subset D.puncture_strictMono hU)
    (fun U hU => exists_inter_Ioi_subset D.puncture_strictMono hU) (f := f) (fun _ => rfl)
    (fun s h => (D.continuousAt_boundary_lift (hs h)).1.continuousWithinAt)
    (fun s h => (D.continuousAt_boundary_lift (hs h)).2) hlow hup
  exact ⟨γ.symm, by rwa [Path.symm_symm]⟩

/-- **The classes of the boundary arcs are homology classes.**  The arcs have the classes `A`
exactly if each arc, run from `+∞` towards `-∞` and completed to a loop by the endpoint paths,
represents `A j 0 λ + A j 1 μ` in `H₁(Λ_K; ℤ)`, for the longitude `λ` and the meridian `μ`. -/
theorem hasArcClasses_iff_cls {hN : IsSeifertNormal K N} {A : Fin (D.arity + 1) → Fin 2 → ℤ} :
    D.HasArcClasses hN path A ↔ ∀ j (γ : Path (D.arcSource path j).1 (D.arcTarget path j).1),
      RunsAlong D.toFun (arcBetween D.puncture j.rev) γ.symm →
        cls ℤ (arcLoop γ) = A j 0 • cls ℤ (longitude hN) + A j 1 • cls ℤ (meridian hN) := by
  refine ⟨fun h j γ hγ => h.cls_arcLoop hγ, fun h => ?_⟩
  obtain ⟨B, hB, -⟩ := D.existsUnique_hasArcClasses hN path
  suffices A = B from this ▸ hB
  funext j
  obtain ⟨γ, hγ⟩ := D.exists_runsAlong path j
  exact eq_of_cls_eq hN ((h j γ hγ).symm.trans (hB.cls_arcLoop hγ))

end ConeDisc

end KnotContact
