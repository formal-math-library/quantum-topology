import Canon.Lemmas.FurtherProofs.SeidelSmith.Mirror.Joined
import Canon.Lemmas.FurtherProofs.SeidelSmith.Mirror.Nested
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.LinkInverse
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.MirrorSphere
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Fold.Points

/-!
# The nested matching is made of arcs

The Lagrangian submanifold of the nested matching of the symmetric points is that for two points
less with a small arc in the middle.

## Main results

* `SeidelSmith.exists_isArc_of_isNested`
-/

open EmbeddedKahler Filter FurtherTheory.SymplecticKhovanov Function Set SymplecticKhovanov Topology
open scoped ComplexConjugate ContDiff

namespace SeidelSmith

variable {n : ℕ}

/-- The points of the middle arc. -/
theorem arcPoints_self (n : ℕ) (η : ℝ) :
    arcPoints n n η = insertPair (symmetricPoints n) (-η) η := by
  funext k
  have h : gap n n = 0 := by simp [gap]
  unfold insertPair
  split_ifs with h1 h2 h3
  · rw [arcPoints_of_lt (by omega) h1, h, sub_zero]
  · simp [arcPoints, h2]
  · simp [arcPoints, h3]
  · rw [arcPoints_of_gt (by omega), h, sub_zero]

/-- They are symmetric. -/
theorem insertPair_symmetricPoints_rev (n : ℕ) (η : ℝ) (k : Fin (2 * (n + 1))) :
    insertPair (symmetricPoints n) (-η) η k.rev = -insertPair (symmetricPoints n) (-η) η k := by
  have h := Fin.val_rev k
  unfold insertPair
  split_ifs <;> first | omega | simp
  all_goals
    rw [← symmetricPoints_rev]
    exact congrArg _ (Fin.ext (by simp only [Fin.val_rev]; omega))

/-- The Lagrangian submanifold of the nested matching consists of the points that are their own
mirror images, and its gradings are constant. -/
theorem GradedSubmanifold.eq_of_isNested (hn : 1 ≤ n) {A : GradedSubmanifold n}
    (hA : IsNestedMatchingLagrangian n (symmetricPoints n) A.carrier) :
    A.carrier = {y | y ∈ fibre n (fun k => (symmetricPoints n k : ℂ)) ∧ mirror n y = y} ∧
      ∃ t, ∀ y ∈ A.carrier, A.grading y = t := by
  have hs := strictMono_symmetricPoints n
  have h := FurtherTheory.SymplecticKhovanov.eq_of_isNested hn hs symmetricPoints_rev hA
  refine ⟨h, ?_⟩
  have h1 := A.isGrading
  rw [h] at h1 ⊢
  refine exists_eq_of_isGrading_mirror (μ := fun k => (symmetricPoints n k : ℂ)) hn
    (Complex.ofReal_injective.comp hs.injective) ?_ (fun k => ?_) (fun k => ?_) h1
  · exact_mod_cast sum_eq_zero_of_symmetric symmetricPoints_rev
  · rw [symmetricPoints_rev, Complex.conj_ofReal, Complex.ofReal_neg]
  · exact ne_zero_of_symmetric hs symmetricPoints_rev k

/-- **The nested matching** is made of arcs. -/
theorem exists_isArc_of_isNested (hn : 1 ≤ n) {A : GradedSubmanifold n}
    {L : GradedSubmanifold (n + 1)}
    (hA : IsNestedMatchingLagrangian n (symmetricPoints n) A.carrier)
    (hL : IsNestedMatchingLagrangian (n + 1) (symmetricPoints (n + 1)) L.carrier) :
    ∃ m, IsArc n A (L.shift m) := by
  obtain ⟨hA, t, ht⟩ := GradedSubmanifold.eq_of_isNested hn hA
  obtain ⟨hL, l, hl⟩ := GradedSubmanifold.eq_of_isNested (by omega) hL
  refine ⟨-⌊l - t⌋, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with η hη x y p hp
  -- the motion of the points
  have h1 := strictMono_arcPoints (n := n) (i := n) (by omega) hη
  have h2 := strictMono_symmetricPoints (n + 1)
  let c : ℝ → Fin (2 * (n + 1)) → ℝ := fun s k =>
    (1 - s) * arcPoints n n η k + s * symmetricPoints (n + 1) k
  have hc : ContDiff ℝ ∞ fun s k => (c s k : ℂ) := contDiff_pi.2 fun k =>
    Complex.ofRealCLM.contDiff.comp (((contDiff_const.sub contDiff_id).mul contDiff_const).add
      (contDiff_id.mul contDiff_const))
  have hs : ∀ s k, c s k.rev = -c s k := fun s k => by
    simp only [c, arcPoints_self, insertPair_symmetricPoints_rev, symmetricPoints_rev]
    ring
  have hc' : ∀ s ∈ Icc (0 : ℝ) 1, StrictMono (c s) := fun s hs k l hkl => by
    have h3 := h1 hkl
    have h4 := h2 hkl
    simp only [c]
    rcases hs.1.eq_or_lt with rfl | hs'
    · linarith
    · nlinarith [hs.2, hs.1]
  have h0 : c 0 = arcPoints n n η := funext fun k => by simp [c]
  have h1 : c 1 = symmetricPoints (n + 1) := funext fun k => by simp [c]
  have h3 := (areJoined_mirror (c := fun s k => (c (1 - s) k : ℂ)) (t := l - ⌊l - t⌋)
    (show 1 ≤ n + 1 by omega) (hc.comp (contDiff_const.sub contDiff_id)) (fun s hs' =>
      ⟨Complex.ofReal_injective.comp (hc' _ ⟨by linarith [hs'.2], by linarith [hs'.1]⟩).injective,
        by exact_mod_cast sum_eq_zero_of_symmetric (hs (1 - s))⟩)
    (fun s k => by rw [hs, Complex.conj_ofReal, Complex.ofReal_neg]) (by
      rw [sub_zero, h1, ← hL]
      refine ⟨continuousOn_const, fun y hy => ?_⟩
      have h4 := (L.shift (-⌊l - t⌋)).isGrading.2 y hy
      simpa [GradedSubmanifold.shift, hl y hy, sub_eq_add_neg] using h4)).symm
  have hK : productSphere (fun k => (symmetricPoints n k - gap n n : ℝ)) η A.carrier =
      {y | y ∈ fibre (n + 1) (fun k => (c 0 k : ℂ)) ∧ mirror (n + 1) y = y} := by
    rw [h0, arcPoints_self, mirror_eq_productSphere_symmetricPoints hn hη.1.ne', hA]
    simp [gap]
  simp only [sub_self, sub_sub_cancel, sub_zero, ← hK, h1, ← hL] at h3
  refine ⟨Int.fract (l - t), ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, fun _ => l - ⌊l - t⌋,
    ⟨h3.symm.isGrading_right, fun Q hQ N _ _ _ => ?_⟩, JoinedAlong.linkedAlong ?_⟩
  · rw [ht Q hQ, Int.fract]
    ring
  · obtain ⟨f, θ, hf, h4, h5, h6⟩ := h3
    refine ⟨_, p, hc, hp, .refl p, f, θ, hf, h4, h5, fun y hy => ?_⟩
    rw [← h6 y hy]
    simp [GradedSubmanifold.shift, hl _ (h5 ▸ mem_image_of_mem _ hy), sub_eq_add_neg]

end SeidelSmith
