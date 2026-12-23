import Canon.Lemmas.GJS.CentralOps
import Canon.Lemmas.Links.Proofs.PlanarAlgebra.LevelBoxes

/-!
# Joining the last two strands on top of a box

The map `Published.PlanarAlgebra.capTop` joins the last two strands on top of a box of a planar
algebra. On the boxes of a presented planar algebra, which are lists of slices, this is the map
`PlanarAlgebraB.GJS.capR`.

## Main results

* `Published.Links.CapTop.gradedBox_capR`: the two maps agree.
* `Published.Links.CapTop.capR_of_not_isGJS`: lists of slices that are not boxes are sent to zero.
-/

noncomputable section

namespace Published.Links.CapTop

open PlanarAlgebraB PlanarAlgebraB.GJS SharedLemmas.PresentedBoxes
open Published.PlanarAlgebra Published.Links.GradedBoxes
open ShadedPlanar (Colour Operations IsSubfactor)
open PlanarEmbedding (towerSingle_injective)

universe u v

/-! ### Linearity -/

section Linear

variable {P : Colour → Type u} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)] {O : Operations P}
  {δ : ℝ} {k : ℕ}

omit [∀ c, Module ℂ (P c)] in
/-- Joining the last two strands on top of zero gives zero. -/
theorem capTop_zero : capTop O (0 : GradedBoxes P k) = 0 := by
  classical
  exact DFinsupp.sum_zero_index

/-- Joining the last two strands on top is additive. -/
theorem capTop_add (hO : IsSubfactor O δ) (a b : GradedBoxes P k) :
    capTop O (a + b) = capTop O a + capTop O b := by
  classical
  unfold capTop
  refine DFinsupp.sum_add_index (fun n => ?_) fun n x y => ?_
  · cases n with
    | zero => rfl
    | succ n =>
      refine (congrArg _ (towerSingle_injective ?_)).trans (map_zero _)
      rw [towerSingle_capPicture hO]
      simp
  · cases n with
    | zero => exact (add_zero _).symm
    | succ n =>
      dsimp only
      rw [← map_add]
      refine congrArg _ (towerSingle_injective ?_)
      rw [map_add]
      iterate 3 rw [towerSingle_capPicture hO]
      simp

/-- Joining the last two strands on top commutes with scalars. -/
theorem capTop_smul (hO : IsSubfactor O δ) (c : ℂ) (a : GradedBoxes P k) :
    capTop O (c • a) = c • capTop O a := by
  induction a using DirectSum.induction_on with
  | zero => rw [smul_zero, capTop_zero, smul_zero]
  | add a b ha hb => rw [smul_add, capTop_add hO, capTop_add hO, smul_add, ha, hb]
  | of n x =>
    have e : c • DirectSum.of (fun n => P (false, n + k)) n x =
        DirectSum.of (fun n => P (false, n + k)) n (c • x) :=
      ((DirectSum.lof ℂ ℕ (fun n => P (false, n + k)) n).map_smul c x).symm
    rw [e]
    cases n with
    | zero => rw [capTop_of_zero, capTop_of_zero, smul_zero]
    | succ n =>
      rw [capTop_of_succ hO, capTop_of_succ hO]
      refine Eq.trans (congrArg _ (towerSingle_injective ?_))
        ((DirectSum.lof ℂ ℕ (fun n => P (false, n + k)) n).map_smul c _)
      rw [map_smul, towerSingle_capPicture hO, towerSingle_capPicture hO]
      simp

end Linear

variable {L : ℕ → Type u} {P : ℕ → Type v} [∀ k, Ring (P k)] [∀ k, Algebra ℂ (P k)]
  {incl : ∀ k, P k →ₐ[ℂ] P (k + 1)} {Φ : Presentation ℂ L P incl}

/-- `PlanarAlgebraB.GJS.capR` sends the lists of slices that are not boxes of any level to zero. -/
theorem capR_of_not_isGJS {w : List (Slice L)} (hw : ¬ IsGJS w) :
    capR (WordCalc.wd w : V L) = 0 := by
  classical
  exact (ofWords_wd _ _).trans (if_neg fun h => hw h.1)

variable [∀ k, InvolutiveStar (L k)] [∀ k, StarRing (P k)] [∀ k, StarModule ℂ (P k)] {δ : ℝ}

/-- **`PlanarAlgebraB.GJS.capR` agrees with `Published.PlanarAlgebra.capTop`** on the boxes of every
level `k`. Here a combination of boxes of level `k`, which are lists of slices, is read as an
element of the graded space of the planar algebra of the presentation `Φ` by `gradedBox Φ k`, and
every element of the graded space is of this form (`LevelBoxes.map_gradedBox`). -/
theorem gradedBox_capR (h : Std Φ δ) {k : ℕ} {a : V L} (ha : a ∈ boxes k) :
    gradedBox Φ k (capR a) = capTop (planarAlgebra h) (gradedBox Φ k a) := by
  classical
  have hs := isSubfactor_planarAlgebra h
  induction ha using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨w, hw, rfl⟩ := hv
    obtain ⟨n, hn⟩ := (even_deg w).two_dvd
    have hb := valid_nestCaps_append hw
    rw [hn, Nat.mul_div_cancel_left n two_pos] at hb
    rw [gradedBox_eq h hw hn (Relation.EqvGen.refl _) hb, capR, ofWords_wd]
    cases n with
    | zero => rw [if_neg (fun hc => by omega), map_zero, capTop_of_zero]
    | succ n =>
      have hv : Valid false k (w ++ [Slice.cup (2 * n)]) (2 * n + k) := by
        unfold IsAt at hw
        refine hw.append ⟨?_, ?_⟩
        · show 2 * n + 2 ≤ deg w + k
          omega
        · show deg w + k - 2 + 0 = 2 * n + k
          omega
      have hl : GradedBoxes.fill (fun _ : Unit => nestCaps k ++ w) (capPicture k n).word =
          nestCaps k ++ (w ++ [Slice.cup (2 * n)]) := by
        simp [GradedBoxes.fill, capPicture, map_shift_zero]
      have ht : ∀ _ : Unit, Valid false 0 (nestCaps k ++ w) (2 * (n + 1 + k)) := fun _ => hb
      rw [if_pos ⟨⟨k, hw⟩, by omega⟩, capTop_of_succ hs, act_box h (capPicture k n) ht,
        show deg w - 2 = 2 * n by omega]
      exact gradedBox_eq h (isAt_of_valid hv (by omega)) ((deg_of_valid hv).trans (by omega))
        (hl ▸ Relation.EqvGen.refl _) (valid_fill ht (capPicture k n).valid)
  | zero => rw [map_zero, map_zero, capTop_zero]
  | add a b _ _ ha hb => rw [map_add, map_add, map_add, capTop_add hs, ha, hb]
  | smul c a _ ha => rw [map_smul, map_smul, map_smul, capTop_smul hs, ha]

end Published.Links.CapTop
