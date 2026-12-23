/-
The maxima of the height on the strings of a presented tangle.
-/
import Canon.Lemmas.Kontsevich.Milnor.BridgeArcs
import Canon.Lemmas.Kontsevich.Milnor.StringPictureEdges
import Canon.Lemmas.StrandChord.ClosedPlat.InsertTangle

/-!
# The maxima of the height on the strings of a presented tangle

The maxima of the height inside a string are the ends of its ascending edges, and a string has
one edge more than twice as many ascending edges, as it starts and ends descending.

* `StringPicture.PresentsBy.isLocalMax_iff`: the maxima inside a string.
* `StringPicture.IsMorseLike.card_strand_eq`: the edges of a string and its ascending edges.
* `StringPicture.IsMorseLike.card_strand_eq_numMaxima`,
  `StringPicture.IsMorseLike.length_strandList_eq_numMaxima`: the edges of a string and the
  maxima of the height inside it.
-/

open Set

noncomputable section

namespace Kontsevich

namespace Milnor

namespace StringPicture

variable {m : ℕ} {M : StringPicture m} {h : ℝ} {p : Fin m → ℂ} {T : TangleB m 0}
  {a b : Fin M.c → ℝ}

namespace PresentsBy

/-- The height has a local maximum at the end of an ascending edge followed by another. -/
theorem isLocalMax_of_up (hM : M.IsMorseLike h p) (hP : M.PresentsBy T a b) {e : Fin M.c}
    (hu : M.up e = true) : IsLocalMax (T.arcHeight (M.strand e)) (b e) := by
  have he := hM.isTip_of_up hu
  have hd : M.up (M.next e) = false := by rw [hM.up_next e he, hu]; rfl
  have hab := (hP.tip e he).1
  have hanti := hP.strictAntiOn_arcHeight hd
  rw [he.strand_next, hab] at hanti
  have hne : a e < b e := (hP.mem e).2.1
  have hne' : b e < b (M.next e) := hab ▸ (hP.mem (M.next e)).2.1
  filter_upwards [Ioo_mem_nhds hne hne'] with y hy
  rcases le_total y (b e) with h | h
  · exact (hP.strictMonoOn_arcHeight hu).monotoneOn ⟨hy.1.le, h⟩ (right_mem_Icc.2 hne.le) h
  · exact hanti.antitoneOn (left_mem_Icc.2 hne'.le) ⟨h, hy.2.le⟩ h

/-- **The maxima inside a string are the ends of its ascending edges.** -/
theorem isLocalMax_iff (hM : M.IsMorseLike h p) (hP : M.PresentsBy T a b) (i : Fin m) (s : ℝ) :
    (s ∈ Ioo (0 : ℝ) 1 ∧ IsLocalMax (T.arcHeight i) s) ↔
      ∃ e, (M.strand e = i ∧ M.up e = true) ∧ b e = s := by
  constructor
  · rintro ⟨hs, hmax⟩
    obtain ⟨e, hei, hin | ⟨he, rfl⟩⟩ := hP.exists_mem_Ioo_or_tip hM.strand_surj i hs
    · exact absurd (hei.symm ▸ hmax.deriv_eq_zero) (hP.deriv_ne e s hin)
    · refine ⟨e, ⟨hei, ?_⟩, rfl⟩
      by_contra hu
      rw [Bool.not_eq_true] at hu
      have hlt : a e < b e := (hP.mem e).2.1
      have hanti := hP.strictAntiOn_arcHeight hu
      rw [hei] at hanti
      obtain ⟨y, hy, hyb⟩ := ((hmax.filter_mono nhdsWithin_le_nhds).and
        (Ioo_mem_nhdsLT hlt)).exists
      exact absurd hy (not_le.2 (hanti ⟨hyb.1.le, hyb.2.le⟩ (right_mem_Icc.2 hlt.le) hyb.2))
  · rintro ⟨e, ⟨rfl, hu⟩, rfl⟩
    have he := hM.isTip_of_up hu
    exact ⟨⟨(hP.mem e).1.trans_lt (hP.mem e).2.1, (hP.tip e he).1 ▸
      (hP.mem (M.next e)).2.1.trans_le (hP.mem (M.next e)).2.2⟩, hP.isLocalMax_of_up hM hu⟩

/-- There are as many maxima inside a string as ascending edges on it. -/
theorem numMaxima_eq_card (hM : M.IsMorseLike h p) (hP : M.PresentsBy T a b) (i : Fin m) :
    stringLinkIntegral.numMaxima T i =
      (Finset.univ.filter fun e => M.strand e = i ∧ M.up e = true).card := by
  rw [stringLinkIntegral.numMaxima]
  have himage : {s : ℝ | s ∈ Ioo (0 : ℝ) 1 ∧ IsLocalMax (T.arcHeight i) s} =
      b '' (Finset.univ.filter fun e => M.strand e = i ∧ M.up e = true : Finset (Fin M.c)) := by
    ext s
    simpa using hP.isLocalMax_iff hM i s
  rw [himage, InjOn.ncard_image, Set.ncard_coe_finset]
  intro e he f hf hef
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq] at he hf
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · linarith [hP.le_of_lt hM.strand_mono hlt (he.1.trans hf.1.symm), (hP.mem f).2.1]
  · linarith [hP.le_of_lt hM.strand_mono hlt (hf.1.trans he.1.symm), (hP.mem e).2.1]

end PresentsBy

open Classical in
/-- A string has one edge more than twice as many ascending edges. -/
theorem IsMorseLike.card_strand_eq (hM : M.IsMorseLike h p) (i : Fin m) :
    (Finset.univ.filter fun e => M.strand e = i).card =
      2 * (Finset.univ.filter fun e => M.strand e = i ∧ M.up e = true).card + 1 := by
  have key := hM.sum_eq_sum_isTip_up fun e => if M.strand e = i then 1 else 0
  have h1 : ∀ e, (if M.IsTip e ∧ M.up e = true then (if M.strand e = i then (1 : ℂ) else 0) +
      (if M.strand (M.next e) = i then (1 : ℂ) else 0) else 0) =
        2 * (if M.strand e = i ∧ M.up e = true then 1 else 0) := by
    intro e
    by_cases hu : M.up e = true
    · rw [if_pos ⟨hM.isTip_of_up hu, hu⟩, (hM.isTip_of_up hu).strand_next]
      simp only [hu, and_true]
      ring
    · simp [hu]
  rw [Finset.sum_congr rfl fun e _ => h1 e, ← Finset.mul_sum,
    hM.sum_isFirst fun j => if j = i then 1 else 0, Finset.sum_boole, Finset.sum_boole,
    Finset.sum_ite_eq'] at key
  simp only [Finset.mem_univ, if_true] at key
  exact_mod_cast key

/-- **A string has one edge more than twice as many maxima.** -/
theorem IsMorseLike.card_strand_eq_numMaxima (hM : M.IsMorseLike h p) (hP : M.Presents T)
    (i : Fin m) : (Finset.univ.filter fun e => M.strand e = i).card =
      2 * stringLinkIntegral.numMaxima T i + 1 := by
  obtain ⟨a, b, hab⟩ := StringPicture.presents_iff.1 hP
  rw [hM.card_strand_eq i, hab.numMaxima_eq_card hM i]

/-- The list of the edges of a string is one longer than twice the number of its maxima. -/
theorem IsMorseLike.length_strandList_eq_numMaxima (hM : M.IsMorseLike h p) (hP : M.Presents T)
    (i : Fin m) : (StrandChord.ClosedPlat.strandList M.strand i).length =
      2 * stringLinkIntegral.numMaxima T i + 1 := by
  rw [← hM.card_strand_eq_numMaxima hP i, StrandChord.ClosedPlat.strandList,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
  congr 1
  ext e
  simp

end StringPicture

end Milnor

end Kontsevich

end
