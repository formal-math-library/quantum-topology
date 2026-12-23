/-
Maximal markings of a connected surface of negative Euler characteristic are joined.
-/
import Canon.Lemmas.FurtherTheory.GraphMarking.SeamMoves
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Image
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Proofs.Fusion
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Proofs.OneHoled
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Proofs.Pants
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Proofs.SameCuts
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.TwistFixing
import Canon.Surface.LegoTeichmuller.Proofs.Connectivity

/-!
# Decompositions into pairs of pants

Twist, braiding, fusion and S-moves connect the decompositions of a connected surface into pairs of
pants with seams.  Along such a path maximal markings with the same cuts are joined.

## Main results

* `FurtherTheorems.MaximalMarkings.isJoined_of_isPants`
-/

open scoped Manifold ContDiff
open Metric Set Surface.Planar FurtherTheory BordismPresentation
open BordismPresentation.Markings hiding IsJoined
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {M N : Marking X} [FiniteDimensional ℝ E] [T2Space S]

/-- **Elementary moves between decompositions into pairs of pants with seams** lead to joined
maximal markings. -/
theorem isJoined_of_seamMove {A B : Surface.Marking X}
    (h : A.IsTwistMove B ∨ A.IsBraidingMove B ∨ A.IsFusionMove B ∨ A.IsSMove B)
    (hM : IsMaximal M) (hN : IsMaximal N) (hA : M.curves = A.curves) (hB : N.curves = B.curves) :
    IsJoined M N := by
  have hJ := isMoveRelation_isJoined (X := X)
  obtain ⟨M', hM', hc', hp'⟩ := exists_marking_of_seams A
  rcases h with ⟨c, t, hc, ht, hi⟩ | ⟨φ, -, hc, -⟩ | ⟨c, hc, φ, hφ, hφc, hφp, -, hcB, -⟩ |
    ⟨c, hc, φ, hφ, hφc, tc, tb, k, htc, htb, hk, hi⟩
  · obtain ⟨F, hF, hFx⟩ := exists_rep_fixing X (isCutSystem M) (hA ▸ hc) ht
    have h1 : (image F M).curves = M.curves := by
      rw [curves_image]
      refine (image_congr fun c hc => ?_).trans (image_id _)
      exact (image_congr fun x hx => hFx x ⟨c, hc, hx⟩).trans (image_id c)
    refine hJ.trans (isJoined_of_curves hM (hM.image F) h1.symm)
      (hJ.trans (isJoined_image_of_mk_eq hM hF) (isJoined_of_curves (hM.image t) hN ?_))
    rw [curves_image, hA, hB, hi.1]
  · exact isJoined_of_curves hM hN (hA.trans (hc.trans hB.symm))
  · obtain ⟨L, hL, hLc, hML⟩ := exists_fusion (fun _ _ => isJoined_of_curves_points) hM'
      (hc'.symm ▸ hc) (isCutSystem M') (hc'.symm ▸ hp'.symm ▸ hφ) hφc (hp'.symm ▸ hφp)
    refine hJ.trans (isJoined_of_curves hM hM' (hA.trans hc'.symm))
      (hJ.trans hML (isJoined_of_curves hL hN ?_))
    rw [hLc, hB, hcB, hc', fusionCurve, Marking.mirror_spec.2.2]
  · obtain ⟨L, hL, hLc, hLp, G, D, hφL⟩ := exists_isPantsChart hM' (hc'.symm ▸ hp'.symm ▸ hφ.1)
    have hs : L.IsSMove (image (tc * tb * tc)⁻¹ L) :=
      ⟨c, hLc.symm ▸ hc'.symm ▸ hc, G, D, φ, hφL, hφc (-1) (by simp [pantsHoles]),
        hφc 1 (by simp [pantsHoles]), tc, tb, htc, htb, by
          simpa using (isImage_image (tc * tb * tc)⁻¹ L).symm⟩
    refine hJ.trans (isJoined_of_curves hM hL (hA.trans (hc'.symm.trans hLc.symm)))
      (hJ.trans (hJ.sMove hL (hL.image _) hs) (hJ.trans (isJoined_image_of_mk_eq hL (k := k⁻¹) ?_)
        (isJoined_of_curves (hL.image _) hN ?_)))
    · rw [HomeoMod.mk, HomeoMod.mk, QuotientGroup.mk_inv, QuotientGroup.mk_inv]
      exact congrArg _ hk.symm
    · rw [curves_image, hB, hLc, hc']
      exact hi.symm.1.symm

/-- **Maximal markings with pairs of pants as pieces are joined** on a connected surface. -/
theorem isJoined_of_isPants {g n : ℕ} (hS : IsOfType S g n 0) (hM : IsMaximal M)
    (hN : IsMaximal N)
    (hMp : ∀ U, IsCutComponent I M.curves U → IsOfType U 0 0 3)
    (hNp : ∀ U, IsCutComponent I N.curves U → IsOfType U 0 0 3) : IsJoined M N := by
  have hJ := isMoveRelation_isJoined (X := X)
  obtain ⟨A, hA, hAM⟩ := exists_isStandard_curves hM hMp
  obtain ⟨B, hB, hBN⟩ := exists_isStandard_curves hN hNp
  have key : ∀ a b : StandardMarkingClass X, (legoGraph X).Reachable a b →
      ∀ {A B : Surface.Marking X} {M N : Marking X}, A.toClass = a.1 → B.toClass = b.1 →
        IsMaximal M → IsMaximal N → M.curves = A.curves → N.curves = B.curves →
          IsJoined M N := by
    have h0 : ∀ {A B : Surface.Marking X} {M N : Marking X}, A.toClass = B.toClass →
        IsMaximal M → IsMaximal N → M.curves = A.curves → N.curves = B.curves →
          IsJoined M N := fun {A B M N} e hM hN hA hB => by
      obtain ⟨h, hh, hi⟩ := Quotient.exact e
      let k : homeoGroup X.orientation (∅ : Set S) :=
        ⟨h, mem_homeoGroup_of_isotopic (Homeomorph.mem_isotopicToOne.1 hh)⟩
      refine hJ.trans (hM.isJoined_image (h := k) (Homeomorph.mem_isotopicToOne.1 hh))
        (isJoined_of_curves (hM.image k) hN ?_)
      rw [curves_image, hA, hB, hi.1]
    rintro a b ⟨w⟩
    induction w with
    | nil => exact fun eA eB => h0 (eA.trans eB.symm)
    | @cons a b c hab w ih =>
      intro A B M N eA eB hM hN hA hB
      obtain ⟨L, hL, hLc, -⟩ := exists_marking_of_seams (Quotient.out b.1)
      refine hJ.trans ?_ (ih (Quotient.out_eq b.1) eB hL hN hLc hB)
      rcases hab.2 with ⟨A', B', eA', eB', h⟩ | ⟨B', A', eB', eA', h⟩
      all_goals
        obtain ⟨M', hM', hMc', -⟩ := exists_marking_of_seams A'
        obtain ⟨N', hN', hNc', -⟩ := exists_marking_of_seams B'
        refine hJ.trans (h0 (eA.trans eA'.symm) hM hM' hA hMc') (hJ.trans ?_
          (h0 (eB'.trans (Quotient.out_eq b.1).symm) hN' hL hNc' hLc))
      · exact isJoined_of_seamMove h hM' hN' hMc' hNc'
      · exact hJ.symm (isJoined_of_seamMove h hN' hM' hNc' hMc')
  exact key _ _ (reachable_legoGraph X hS hA hB) rfl rfl hM hN hAM hBN

end FurtherTheorems.MaximalMarkings
