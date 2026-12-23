/-
The Kontsevich integral along a family of Morse links.
-/
import Canon.Lemmas.Kontsevich.Link.BridgeMorse
import Canon.Lemmas.Kontsevich.Link.FamilyBasic
import Canon.Lemmas.Kontsevich.Link.FamilyBlocks
import Canon.Lemmas.Kontsevich.Link.FamilyMono
import Canon.Lemmas.Kontsevich.Link.MorseStep
import Canon.Lemmas.Kontsevich.Link.PictureInvariance
import Canon.Lemmas.Kontsevich.Invariance.MorseFamily
import Canon.Lemmas.Kontsevich.Invariance.PictureFamilyOfKnots

/-!
# The Kontsevich integral does not change along a family of Morse links

Along a smooth family of Morse links whose critical points lie on pairwise different levels,
except at finitely many times, the Kontsevich integral is constant.  Near every time the family
is presented by a family of link pictures: the families of pictures of the knots of the
components (`Kontsevich.Invariance.exists_pictureFamily_presentsOn`), restricted to a common
interval of times and put together (`LinkPictureFamily.ofBlocks`).  Each part of the integral,
seen through a linear functional, is then a continuous function of the time which is constant
on the intervals without exceptional times; such a function on a compact interval is constant
(`Kontsevich.Invariance.eq_of_continuousOn_of_forall_exists_eq`).

## Main results

* `Kontsevich.LinkInvariance.LinkPicture.Presents.injective_tipLevel`: the critical levels of a
  link picture that presents a link with pairwise different critical values are pairwise
  different.
* `Kontsevich.LinkInvariance.exists_linkPictureFamily_presentsOn`: near a time at which it is a
  Morse link, a smooth family of links is presented by a family of link pictures.
* `Kontsevich.LinkInvariance.integral_eq_of_isMorse_family`: the Kontsevich integral is constant
  along a family of Morse links.
-/

open scoped Topology
open ChordDiagram Set

namespace Kontsevich

namespace LinkInvariance

open Invariance

variable {k : ℕ}

/-! ### The critical levels of the picture of a link -/

/-- The critical levels of a link picture that presents a link with pairwise different critical
values are pairwise different.  The level of a critical point is the height of its component at
a critical parameter; two critical points on one level lie on one component, and there the
critical levels of the picture of the knot of the component are pairwise different. -/
theorem LinkPicture.Presents.injective_tipLevel {L : Link3 k} {M : LinkPicture k}
    (hP : M.Presents L) (hL : HasDistinctCriticalValues L) : Function.Injective M.tipLevel := by
  obtain ⟨P, φ, hA, hPK⟩ := hP
  choose s hs using fun i => Picture.presents_iff.1 (hPK i)
  have hcr : ∀ x : Σ i, Fin (P i).c, deriv (L.height x.1) (s x.1 x.2.succ) = 0 := by
    rintro ⟨i, e⟩
    refine ((hs i).crit _).2 ?_
    by_cases he : (e : ℕ) + 1 < (P i).c
    · refine ⟨⟨e + 1, he⟩, 0, ?_⟩
      rw [show (⟨e + 1, he⟩ : Fin (P i).c).castSucc = e.succ from Fin.ext rfl]
      simp
    · have he' : e.succ = Fin.last (P i).c :=
        Fin.ext (by simp only [Fin.val_succ, Fin.val_last]; omega)
      refine ⟨⟨0, e.pos⟩, 1, ?_⟩
      rw [he', (hs i).last, show (⟨0, e.pos⟩ : Fin (P i).c).castSucc = 0 from Fin.ext rfl]
      simp
  intro e e' h
  obtain ⟨⟨i, a⟩, rfl⟩ := φ.surjective e
  obtain ⟨⟨j, b⟩, rfl⟩ := φ.surjective e'
  rw [hA.tipLevel_apply, hA.tipLevel_apply] at h
  have h' : L.height i (s i a.succ) = L.height j (s j b.succ) := by
    have h1 := (hs i).tipLevel_eq a
    have h2 := (hs j).tipLevel_eq b
    exact h1.symm.trans (h.trans h2)
  obtain rfl : i = j := (hL i j _ _ (hcr ⟨i, a⟩) (hcr ⟨j, b⟩) h').1
  have hab : a = b := (hPK i).injective_tipLevel (hL.component i) h
  rw [hab]

/-! ### The family of link pictures of a family of links -/

/-- **The family of link pictures of a family of links.**  Near a time at which it is a Morse
link, a smooth family of links is presented by a family of link pictures with the properties of
the families of pictures of Morse links. -/
theorem exists_linkPictureFamily_presentsOn {F : ℝ → Link3 k} (hF : IsSmoothFamily F) {u₀ : ℝ}
    (hM : (F u₀).IsMorse) :
    ∃ (Q : LinkPictureFamily k) (ε : ℝ), 0 < ε ∧ Q.IsMorseLikeOn (Ioo (u₀ - ε) (u₀ + ε)) ∧
      Q.PresentsOn F (Ioo (u₀ - ε) (u₀ + ε)) := by
  choose P ε hε hPM hPP _ using fun i =>
    exists_pictureFamily_presentsOn (hF.component i) (isMorse_component hM i)
  -- one interval of times for all components
  obtain ⟨ε₀, hε₀, hε₀le⟩ : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ i, ε₀ ≤ ε i := by
    rcases isEmpty_or_nonempty (Fin k) with hk | hk
    · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
    · exact ⟨Finset.univ.inf' Finset.univ_nonempty ε,
        (Finset.lt_inf'_iff _).2 fun i _ => hε i, fun i => Finset.inf'_le _ (Finset.mem_univ i)⟩
  have hsub : ∀ i, Ioo (u₀ - ε₀) (u₀ + ε₀) ⊆ Ioo (u₀ - ε i) (u₀ + ε i) := fun i =>
    Ioo_subset_Ioo (by linarith [hε₀le i]) (by linarith [hε₀le i])
  have hPP' : ∀ i, (P i).PresentsOn (fun u => (F u).component i) (Ioo (u₀ - ε₀) (u₀ + ε₀)) :=
    fun i => (hPP i).mono (hsub i)
  exact ⟨LinkPictureFamily.ofBlocks P, ε₀, hε₀,
    LinkPictureFamily.ofBlocks_isMorseLikeOn P (fun i => (hPM i).mono (hsub i)) hPP',
    LinkPictureFamily.ofBlocks_presentsOn P hPP'⟩

/-! ### The integral along a family of Morse links -/

/-- **The Kontsevich integral along a family of Morse links.**  The Kontsevich integral is
constant along a smooth family of Morse links whose critical values are pairwise different
except at finitely many times. -/
theorem integral_eq_of_isMorse_family {F : ℝ → Link3 k} (hF : IsSmoothFamily F) {a b : ℝ}
    (hab : a ≤ b) (hM : ∀ u ∈ Icc a b, (F u).IsMorse) (S : Finset ℝ)
    (hS : ∀ u ∈ Icc a b, u ∉ S → HasDistinctCriticalValues (F u)) :
    integral (F a) = integral (F b) := by
  funext m
  refine Subtype.ext ?_
  change integral.term (F a) m = integral.term (F b) m
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro ℓ
  rw [map_sub, sub_eq_zero]
  -- near each time the part of the integral is continuous and constant between exceptional times
  have hlocal : ∀ u₀ ∈ Icc a b, ∃ ε > 0,
      ContinuousOn (fun u => ℓ (integral.term (F u) m)) (Ioo (u₀ - ε) (u₀ + ε)) ∧
      ∀ c d, c ≤ d → Icc c d ⊆ Ioo (u₀ - ε) (u₀ + ε) → Icc c d ⊆ Icc a b →
        (∀ u ∈ Icc c d, u ∉ S) → ℓ (integral.term (F c) m) = ℓ (integral.term (F d) m) := by
    intro u₀ hu₀
    obtain ⟨Q, ε, hε, hQM, hQP⟩ := exists_linkPictureFamily_presentsOn hF (hM u₀ hu₀)
    have hbridge : ∀ u ∈ Ioo (u₀ - ε) (u₀ + ε), integral.term (F u) m = (Q.pic u).term m :=
      fun u hu => (hQP u hu).integral_term_eq (hQM.pic hu) m
    refine ⟨ε, hε, ?_, ?_⟩
    · exact (hQM.continuousOn_term isOpen_Ioo m ℓ).congr fun u hu => by rw [hbridge u hu]
    · intro c d hcd hsub hsub' hcdS
      rw [hbridge c (hsub (left_mem_Icc.2 hcd)), hbridge d (hsub (right_mem_Icc.2 hcd)),
        hQM.term_eq_of_isStrictAt isOpen_Ioo hcd hsub (fun u hu =>
          (hQP u (hsub hu)).injective_tipLevel (hS u (hsub' hu) (hcdS u hu))) m]
  refine eq_of_continuousOn_of_forall_exists_eq (φ := fun u => ℓ (integral.term (F u) m)) hab
    (fun u hu => ?_) S fun u₀ hu₀ => ?_
  · obtain ⟨ε, hε, hcont, -⟩ := hlocal u hu
    exact (hcont.continuousAt (Ioo_mem_nhds (by linarith) (by linarith))).continuousWithinAt
  · obtain ⟨ε, hε, -, h⟩ := hlocal u₀ hu₀
    exact ⟨ε, hε, h⟩

end LinkInvariance

end Kontsevich
