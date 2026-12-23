/-
Loops of points of the plane as closed braids in the solid torus.
-/
import Canon.Lemmas.Links2.ClosedGeometricBraid.Word
import Canon.PlaneCurve.OblomkovShende.Proofs.KnotSide.PlaneLoop

/-!
# Loops of points of the plane and closed braids

A loop of `n` distinct points of the complex plane, drawn over the circle of angles, is a closed
braid in the solid torus.  Its braid has been read off from the crossings of a homotopic loop, and
by the isomorphism of the braid group with the fundamental group of a configuration space.

## Main results

* `Published2.Links.Braid.isPlaneLoop_iff`: loops of `n` points are closed braids on `n` strands.
* `Published2.Links.Braid.isPlaneLoop_rat`: the proofs' notion of a loop also admits infinitely many
  points, and this is the only difference.
* `Published2.Links.Braid.hasPlaneBraid_iff_represents`: the braids of a loop are those in the
  conjugacy class of the closed braid.
-/

open Braid SkeinStructure.PlaneCurve Published2.ClosedGeometricBraid

namespace Published2.Links.Braid

/-- **A smooth loop of `n` distinct points of the plane** is the same thing as a closed braid on `n`
strands.  Let `e` number the points.  The points `Y a` form a loop with the monodromy `π` if and
only if they are the strands of a closed braid, which permutes them by `π` after one turn. -/
theorem isPlaneLoop_iff {A : Type*} {n : ℕ} (e : A ≃ Fin n) (π : Equiv.Perm A) (Y : A → ℝ → ℂ) :
    IsPlaneLoop π Y ↔ ∃ B : Published3.ClosedBraid n, B.perm = e.permCongr π ∧
      ∀ a, B.strand (e a) = Y a := by
  constructor
  · intro h
    exact ⟨{ perm := e.permCongr π
             strand := fun k => Y (e.symm k)
             contDiff_strand := fun k => h.contDiff _
             injective_strand := fun θ _ _ hab => e.symm.injective (h.injective θ _ _ hab)
             strand_add_two_pi := fun k θ => by
              rw [h.shift, Equiv.permCongr_apply, Equiv.symm_apply_apply] },
      rfl, fun a => by simp only [Equiv.symm_apply_apply]⟩
  · rintro ⟨B, hB, hY⟩
    refine ⟨fun a => hY a ▸ B.contDiff_strand _, fun θ a b hab => ?_, fun a θ => ?_⟩
    · exact e.injective (B.injective_strand θ (by simpa only [hY] using hab))
    · rw [← hY, ← hY, B.strand_add_two_pi, hB, Equiv.permCongr_apply, Equiv.symm_apply_apply]

/-- The proofs state loops for points numbered by any type, and use finite ones.  An infinite loop
is no closed braid: an example are the rational points of the line, which stay where they are. -/
theorem isPlaneLoop_rat : IsPlaneLoop 1 fun (q : ℚ) (_ : ℝ) => (q : ℂ) :=
  ⟨fun _ => contDiff_const, fun _ _ _ h => Rat.cast_injective h, fun _ _ => rfl⟩

/-- Points of the plane whose drawings on the page form a loop of configurations form a loop. -/
theorem isPlaneLoop_of_isConfLoop {A : Type*} {π : Equiv.Perm A} {Y : A → ℝ → ℂ}
    (h : IsConfLoop π (pageRadius Y) (pageHeight Y)) : IsPlaneLoop π Y where
  contDiff a := by
    have h1 := (h.contDiff_r a).log fun θ => (h.pos a θ).ne'
    simp only [pageRadius, Real.log_exp] at h1
    rw [show Y a = fun θ => ((Y a θ).re : ℂ) + (Y a θ).im * Complex.I from
      funext fun θ => (Complex.re_add_im (Y a θ)).symm]
    exact (Complex.ofRealCLM.contDiff.comp (h.contDiff_z a)).add
      ((Complex.ofRealCLM.contDiff.comp h1).mul contDiff_const)
  injective θ a b hab := h.inj θ a b (congrArg (fun y : ℂ => Real.exp y.im) hab)
    (congrArg Complex.re hab)
  shift a θ := Complex.ext (h.shift_z a θ) (Real.exp_injective (h.shift_r a θ))

/-- **The braids of a loop of points of the plane**, for all strands `Y`, permutations `π` and
braids `β`: a word for a conjugate of `β` can be read off from the crossings of a loop of points
homotopic to `Y` with the monodromy `π` if and only if `Y` are the strands of a closed braid with
the permutation `π` and `β` is in its conjugacy class, by the isomorphism of the braid group with
the fundamental group of the space of `n` points of the plane. -/
theorem hasPlaneBraid_iff_represents {n : ℕ} (π : Equiv.Perm (Fin n)) (Y : Fin n → ℝ → ℂ)
    (β : BraidGroup n) : HasPlaneBraid π Y β ↔
      ∃ B : Published3.ClosedBraid n, B.perm = π ∧ B.strand = Y ∧ Represents B.strand β := by
  have key (B : Published3.ClosedBraid n) :
      HasPlaneBraid B.perm B.strand β ↔ Represents B.strand β := by
    obtain ⟨g, w, hw, hh, hr⟩ := exists_word B
    have h0 : HasPlaneBraid B.perm B.strand (BraidGroup.mk n (FreeGroup.mk w)) := by
      have h1 := hh.relabel g.symm
      have h2 := (ClosedBraid.readsOn_strandPos w).relabel g.symm
      have h3 : (g.symm.symm.trans (strandPerm w)).trans g.symm = B.perm := by
        rw [← hw]
        ext a
        simp
      rw [h3] at h1
      simp only [Equiv.symm_symm, Equiv.symm_apply_apply] at h1 h2
      exact ⟨_, w, _, _, h1, h2, IsConj.refl _⟩
    rw [hr.iff_isConj]
    exact ⟨h0.isConj, h0.of_isConj⟩
  constructor
  · intro h
    have ⟨_, _, _, _, hh, _⟩ := h
    obtain ⟨B, hB, hY⟩ := (isPlaneLoop_iff (.refl _) π Y).1
      (isPlaneLoop_of_isConfLoop (ConfHomotopic.symm hh).isConfLoop_right)
    obtain rfl : B.perm = π := hB
    obtain rfl : B.strand = Y := funext hY
    exact ⟨B, rfl, rfl, (key B).1 h⟩
  · rintro ⟨B, rfl, rfl, h⟩
    exact (key B).2 h

end Published2.Links.Braid
