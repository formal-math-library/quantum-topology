import Canon.Lemmas.GJS.Tower
import Canon.Lemmas.Links.Proofs.PlanarAlgebra.LevelBoxes

/-!
# Closing the last string of a box

The conditional expectation `Published.PlanarAlgebra.gradedExpectation` joins the lowest strands on
the two sides of a box and divides by the value of a loop. On the boxes of a presented planar
algebra, which are lists of slices, the map `PlanarAlgebraB.GJS.closeL` joins the same two strands
and does not divide.

## Main results

* `Published.Links.CloseString.gradedBox_closeL`: the two maps agree, up to the value of a loop.
-/

noncomputable section

namespace Published.Links.CloseString

open PlanarAlgebraB PlanarAlgebraB.GJS SharedLemmas.PresentedBoxes
open Published.PlanarAlgebra Published.Links.GradedBoxes

universe u v

variable {L : ℕ → Type u} {P : ℕ → Type v} [∀ k, Ring (P k)] [∀ k, Algebra ℂ (P k)]
  {incl : ∀ k, P k →ₐ[ℂ] P (k + 1)} {Φ : Presentation ℂ L P incl}
  [∀ k, InvolutiveStar (L k)] [∀ k, StarRing (P k)] [∀ k, StarModule ℂ (P k)] {δ : ℝ}

/-- The conditional expectation commutes with scalars. -/
theorem gradedExpectation_smul (h : Std Φ δ) {k : ℕ} (c : ℂ) (a : GradedBoxes (Space Φ) (k + 1)) :
    gradedExpectation (planarAlgebra h) (c • a) = c • gradedExpectation (planarAlgebra h) a := by
  have hs := isSubfactor_planarAlgebra h
  induction a using DirectSum.induction_on with
  | zero => rw [smul_zero, gradedExpectation_zero, smul_zero]
  | add a b ha hb =>
    rw [smul_add, gradedExpectation_add hs, gradedExpectation_add hs, smul_add, ha, hb]
  | of n x =>
    obtain ⟨f, hf⟩ := hs.multilinear (closePicture k n)
    have e : (planarAlgebra h).act (closePicture k n) (fun _ => c • x) =
        c • (planarAlgebra h).act (closePicture k n) fun _ => x := by
      rw [← hf, ← hf]
      have := f.map_smul_univ (fun _ => c) fun _ => x
      rwa [Fintype.prod_unique] at this
    have e₁ : c • DirectSum.of (fun n => Space Φ (false, n + (k + 1))) n x =
        DirectSum.of (fun n => Space Φ (false, n + (k + 1))) n (c • x) :=
      ((DirectSum.lof ℂ ℕ (fun n => Space Φ (false, n + (k + 1))) n).map_smul c x).symm
    rw [e₁, gradedExpectation_of hs, gradedExpectation_of hs, e, smul_comm]
    exact (DirectSum.lof ℂ ℕ (fun n => Space Φ (false, n + k)) n).map_smul c _

/-- **`PlanarAlgebraB.GJS.closeL` agrees with `Published.PlanarAlgebra.gradedExpectation`**, up to
the value `δ` of a loop, by which only the conditional expectation divides. Here a combination of
boxes of level `k`, which are lists of slices, is read as an element of the graded space of the
planar algebra of the presentation `Φ` by `gradedBox Φ k`, and every element of the graded space is
of this form (`LevelBoxes.map_gradedBox`). Lists of slices which are not boxes of level `k + 1`
stand for no element, and the values of `closeL k` on them have no meaning. -/
theorem gradedBox_closeL (h : Std Φ δ) (k : ℕ) {a : V L} (ha : a ∈ boxes (k + 1)) :
    gradedBox Φ k (closeL k a) =
      (δ : ℂ) • gradedExpectation (planarAlgebra h) (gradedBox Φ (k + 1) a) := by
  have hs := isSubfactor_planarAlgebra h
  induction ha using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨w, hw, rfl⟩ := hv
    obtain ⟨hc, hd⟩ := isAt_closeW hw
    have h2 := Nat.div_mul_cancel (even_deg w).two_dvd
    have ht : ∀ _ : Unit, Valid false 0 (nestCaps (k + 1) ++ w) (2 * (deg w / 2 + (k + 1))) :=
      fun _ => valid_nestCaps_append hw
    have hl : GradedBoxes.fill (fun _ : Unit => nestCaps (k + 1) ++ w)
        (closePicture k (deg w / 2)).word = nestCaps k ++ closeW k w := by
      rw [nestCaps_succ, closeW]
      simp [GradedBoxes.fill, closePicture, map_shift_zero, Slice.shift_cap, Nat.mul_comm 2, h2]
    have e := act_box (Φ := Φ) h (closePicture k (deg w / 2)) ht
    rw [closeL_wd, gradedBox_wd Φ hw, gradedExpectation_of hs, e,
      (planarAlgebra h).loopParameter_of_isSubfactor hs,
      gradedBox_eq h hc (hd.trans (by omega)) (hl ▸ Relation.EqvGen.refl _)
        (valid_fill ht (closePicture k (deg w / 2)).valid)]
    refine Eq.trans (congrArg _ (smul_inv_smul₀ (delta_ne_zero h) _).symm)
      ((DirectSum.lof ℂ ℕ (fun n => Space Φ (false, n + k)) (deg w / 2)).map_smul _ _)
  | zero => rw [map_zero, map_zero, map_zero, gradedExpectation_zero, smul_zero]
  | add a b _ _ ha hb =>
    rw [map_add, map_add, map_add, gradedExpectation_add hs, smul_add, ha, hb]
  | smul c a _ ha =>
    rw [map_smul, map_smul, map_smul, gradedExpectation_smul, ha, smul_comm]

end Published.Links.CloseString
