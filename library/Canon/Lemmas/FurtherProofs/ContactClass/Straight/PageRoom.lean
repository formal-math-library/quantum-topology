/-
The room of a page off its curves.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Page
import Canon.Lemmas.FurtherProofs.ContactClass.Straight.OffStrips
import Canon.Lemmas.FurtherProofs.ContactClass.Windows.Frame

/-!
# The room of a page

On a page of a surface the room is the part of the basepoint when the curves are taken out, and
boxes about the middles of the ends of the strips.  It holds the wide sectors of the strips off
the boxes, and so the first and the third quarter of a positive crossing chart at the middle of a
strip in which the lower curve is the real axis.

## Main definitions

* `FurtherProofs.ContactClass.endBox`: the boxes at the two ends of a strip.
* `FurtherProofs.ContactClass.pageRoom`: the room of a page.

## Main results

* `FurtherProofs.ContactClass.IsPage.mem_pageRoom`: the wide sectors lie in the room.
* `FurtherProofs.ContactClass.IsPage.corner_mem_pageRoom`: two quarters lie in the room.
-/

open Set Function Filter Metric FloerAnalysis FloerAnalysis.Contact HeegaardFloer
open Complex (I)
open scoped Topology

noncomputable section

namespace FurtherProofs.ContactClass

/-- The boxes about the middles of the two ends of a strip. -/
def endBox : Set ℂ := {w ∈ closedStrip | |w.im| ≤ 1 / 2 ∧ (w.re ≤ 1 / 4 ∨ 3 / 4 ≤ w.re)}

/-- The narrow sectors of a strip and the boxes at its ends. -/
private def narrow : Set ℂ := {w ∈ closedStrip | (0 ≤ w.im ∧ w.im ≤ 2 * w.re - 1) ∨
  (2 * w.re - 1 ≤ w.im ∧ w.im ≤ 0)} ∪ endBox

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}

/-- The part of the page `Q` that is joined to `z` off the curves `a` and `b` and off the boxes at
the ends of the strips `G`. -/
def pageRoom (a b : Fin d → Set S) (z : S) (Q : Set S) (G : Fin d → ℂ → S) : Set S :=
  connectedComponentIn (Q \ ((⋃ k, a k) ∪ (⋃ k, b k) ∪ ⋃ k, G k '' endBox)) z

variable {a b : Fin d → Set S} {z : S} {Q : Set S} {G : Fin d → ℂ → S}

omit [ChartedSpace ℂ S] in
/-- The room lies in the page, off the curves and the boxes. -/
theorem pageRoom_subset :
    pageRoom a b z Q G ⊆ Q \ ((⋃ k, a k) ∪ (⋃ k, b k) ∪ ⋃ k, G k '' endBox) :=
  connectedComponentIn_subset _ _

/-- The middle part of a strip lies in the page, off the boxes. -/
theorem IsPage.image_middle_subset (h : IsPage a b z univ Q G) (i : Fin d) :
    G i '' {w ∈ openStrip | w.re ∈ Ioo (1 / 4 : ℝ) (3 / 4)} ⊆ Q \ ⋃ k, G k '' endBox := by
  rintro _ ⟨w, ⟨hw, hre⟩, rfl⟩
  have hwc := openStrip_subset_closedStrip hw
  refine ⟨(h.mem_iff i (mem_univ i) w hwc).2 hw.1, fun hx => ?_⟩
  obtain ⟨k, v, hv, hvw⟩ := mem_iUnion.1 hx
  obtain rfl : k = i := h.disjoint.elim_set (mem_univ k) (mem_univ i) _ ⟨v, hv.1, rfl⟩
    ⟨w, hwc, hvw.symm⟩
  obtain rfl := h.injOn k (mem_univ k) hv.1 hwc hvw
  exact hv.2.2.elim (fun h1 => h1.not_gt hre.1) fun h1 => h1.not_gt hre.2

variable [T2Space S]

/-- **The wide sectors of the strips lie in the room**, off the boxes. -/
theorem IsPage.mem_pageRoom (h : IsPage a b z univ Q G) (i : Fin d) {w : ℂ} (hw : w ∈ closedStrip)
    (hre : w.re ∈ Ioo (0 : ℝ) 1) (hwb : w ∉ endBox)
    (hwide : (0 < w.im ∧ 2 * w.re - 1 < w.im) ∨ (w.im < 0 ∧ w.im < 2 * w.re - 1)) :
    z ∈ pageRoom a b z Q G ∧ G i w ∈ pageRoom a b z Q G := by
  have hns : narrow ⊆ closedStrip := union_subset (fun w hw => hw.1) fun w hw => hw.1
  have hbox : endBox ⊆ narrow := subset_union_right
  have hdisj : Pairwise fun i j => Disjoint (G i '' closedStrip) (G j '' closedStrip) :=
    fun i j hij => h.disjoint (mem_univ i) (mem_univ j) hij
  -- the page without the narrow sectors and the boxes is connected
  have hX : IsPreconnected (Q \ ⋃ i, G i '' narrow) := by
    refine isPreconnected_sdiff_strips (fun i => h.continuousOn i (mem_univ i))
      (fun i => h.injOn i (mem_univ i)) hdisj (fun i => isOpen_image_plane isOpen_openStrip
        ((h.continuousOn i (mem_univ i)).mono openStrip_subset_closedStrip)
        ((h.injOn i (mem_univ i)).mono openStrip_subset_closedStrip))
      (fun i => h.mem_iff i (mem_univ i)) (by simpa using h.isPreconnected) (fun _ => hns)
      (fun _ w hw hre => ⟨hre, ?_⟩) fun _ w hw hwn => ?_
    · rcases hw with ⟨-, hw | hw⟩ | ⟨-, hw, -⟩
      · exact ⟨by linarith [hw.1], by linarith [hw.2, hre.2]⟩
      · exact ⟨by linarith [hw.1, hre.1], by linarith [hw.2]⟩
      · exact abs_lt.1 (hw.trans_lt (by norm_num))
    · have hwc := openStrip_subset_closedStrip hw
      have hwb : w ∉ endBox := fun h => hwn (hbox h)
      have hbox' : ∀ t : ℝ, |w.im| ≤ |t| → |t| ≤ 1 → (⟨w.re, t⟩ : ℂ) ∉ endBox := fun t ht ht1 hb =>
        hwb ⟨hwc, ht.trans hb.2.1, hb.2.2⟩
      rcases lt_or_ge (max 0 (2 * w.re - 1)) w.im with h1 | h1
      · obtain ⟨h0, h2⟩ := max_lt_iff.1 h1
        refine Or.inl fun t ht hb => ?_
        rcases hb with ⟨-, hb | hb⟩ | hb
        · exact absurd hb.2 (not_le.2 (h2.trans_le ht.1))
        · exact absurd hb.2 (not_le.2 (h0.trans_le ht.1))
        · exact hbox' t (by rw [abs_of_pos h0, abs_of_pos (h0.trans_le ht.1)]; exact ht.1)
            (by rw [abs_of_pos (h0.trans_le ht.1)]; exact ht.2) hb
      · have h3 : w.im < min 0 (2 * w.re - 1) := by
          by_contra hge
          rw [not_lt] at hge
          refine hwn (Or.inl ⟨hwc, ?_⟩)
          rcases le_total 0 (2 * w.re - 1) with h4 | h4
          · rw [min_eq_left h4] at hge
            rw [max_eq_right h4] at h1
            exact Or.inl ⟨hge, h1⟩
          · rw [min_eq_right h4] at hge
            rw [max_eq_left h4] at h1
            exact Or.inr ⟨hge, h1⟩
        obtain ⟨h0, h2⟩ := lt_min_iff.1 h3
        refine Or.inr fun t ht hb => ?_
        rcases hb with ⟨-, hb | hb⟩ | hb
        · exact absurd hb.1 (not_le.2 (ht.2.trans_lt h0))
        · exact absurd hb.1 (not_le.2 (ht.2.trans_lt h2))
        · exact hbox' t (by rw [abs_of_neg h0, abs_of_neg (ht.2.trans_lt h0)]; linarith [ht.2])
            (by rw [abs_of_neg (ht.2.trans_lt h0)]; linarith [ht.1]) hb
  have hsub : Q \ ⋃ i, G i '' narrow ⊆
      Q \ ((⋃ k, a k) ∪ (⋃ k, b k) ∪ ⋃ k, G k '' endBox) := by
    rintro x ⟨hxQ, hx⟩
    refine ⟨hxQ, fun hx' => hx ?_⟩
    rcases hx' with (hx' | hx') | hx' <;> obtain ⟨k, hk⟩ := mem_iUnion.1 hx'
    · obtain ⟨⟨v, ⟨hv, hv'⟩, rfl⟩, -⟩ := (h.lower k (mem_univ k)).subset ⟨hk, hxQ⟩
      refine mem_iUnion.2 ⟨k, v, Or.inl ⟨hv, ?_⟩, rfl⟩
      exact (le_total 0 v.im).imp (fun h0 => ⟨h0, hv'.le⟩) fun h0 => ⟨hv'.ge, h0⟩
    · obtain ⟨⟨v, ⟨hv, hv'⟩, rfl⟩, -⟩ := (h.upper k (mem_univ k)).subset ⟨hk, hxQ⟩
      refine mem_iUnion.2 ⟨k, v, Or.inl ⟨hv, ?_⟩, rfl⟩
      rw [hv']
      exact (le_total 0 (2 * v.re - 1)).imp (fun h0 => ⟨le_rfl, h0⟩) fun h0 => ⟨h0, le_rfl⟩
    · obtain ⟨v, hv, rfl⟩ := hk
      exact mem_iUnion.2 ⟨k, v, hbox hv, rfl⟩
  have hz : z ∈ Q \ ⋃ i, G i '' narrow := ⟨h.basepoint_mem, fun hz => by
    obtain ⟨k, v, hv, hvz⟩ := mem_iUnion.1 hz
    exact h.basepoint_notMem k (mem_univ k) ⟨v, hns hv, hvz⟩⟩
  have hG : G i w ∈ Q \ ⋃ i, G i '' narrow := by
    refine ⟨(h.mem_iff i (mem_univ i) w hw).2 hre, fun hx => ?_⟩
    obtain ⟨k, v, hv, hvw⟩ := mem_iUnion.1 hx
    obtain rfl : k = i := by
      by_contra hne
      exact Set.disjoint_left.1 (hdisj hne) ⟨v, hns hv, rfl⟩ ⟨w, hw, hvw.symm⟩
    obtain rfl := h.injOn k (mem_univ k) (hns hv) hw hvw
    rcases hv with ⟨-, hv | hv⟩ | hv
    · rcases hwide with h1 | h1 <;> linarith [h1.1, h1.2, hv.1, hv.2]
    · rcases hwide with h1 | h1 <;> linarith [h1.1, h1.2, hv.1, hv.2]
    · exact hwb hv
  exact ⟨mem_connectedComponentIn (hsub hz), hX.subset_connectedComponentIn hz hsub hG⟩

/-- **Two quarters at the middle of a strip lie in the room.**  They are the first and the third
quarter of a positive chart in which the lower curve is the real and the upper curve the imaginary
axis. -/
theorem IsPage.corner_mem_pageRoom (h : IsPage a b z univ Q G) (i : Fin d)
    {Ψ : OpenPartialHomeomorph S ℂ} {n : ℕ∞} (hn : n ≠ 0) (hΨ : IsStraightening n (G i (1 / 2)) Ψ)
    (hax : ∀ x ∈ Ψ.source, (x ∈ ⋃ k, a k ↔ (Ψ x).im = 0) ∧ (x ∈ ⋃ k, b k ↔ (Ψ x).re = 0))
    (hsrc : Ψ.source ⊆ Q \ ⋃ k, G k '' endBox) :
    corner Ψ 1 ∈ pageRoom a b z Q G ∧ corner Ψ (-1) ∈ pageRoom a b z Q G := by
  classical
  set R := Q \ ((⋃ k, a k) ∪ (⋃ k, b k) ∪ ⋃ k, G k '' endBox) with hR
  set A := Qᶜ ∪ (⋃ k, a k) ∪ ⋃ k, G k '' endBox with hA
  have hAR : (A ∪ ⋃ k, b k)ᶜ = R := by
    ext x
    simp only [hA, hR, mem_compl_iff, mem_union, Set.mem_sdiff, not_or, not_not]
    tauto
  set U : Set ℂ := {w ∈ openStrip | w.re ∈ Ioo (1 / 4 : ℝ) (3 / 4)} with hU
  have hUs : U ⊆ closedStrip := fun w hw => openStrip_subset_closedStrip hw.1
  have hUb : ∀ w ∈ U, w ∉ endBox := fun w hw hb =>
    hb.2.2.elim (fun h1 => h1.not_gt hw.2.1) fun h1 => h1.not_gt hw.2.2
  have hUQ : ∀ w ∈ U, G i w ∈ Q \ ⋃ k, G k '' endBox := fun w hw =>
    h.image_middle_subset i ⟨w, hw, rfl⟩
  have hax' : ∀ x ∈ Ψ.source, (x ∈ A ↔ (Ψ x).im = 0) ∧ (x ∈ ⋃ k, b k ↔ (Ψ x).re = 0) :=
    fun x hx => ⟨by
      rw [← (hax x hx).1]
      exact ⟨fun h1 => h1.elim (fun h1 => h1.resolve_left fun h2 => h2 (hsrc hx).1) fun h1 =>
        absurd h1 (hsrc hx).2, fun h1 => Or.inl (Or.inr h1)⟩, (hax x hx).2⟩
  have hGA : ∀ w ∈ U, G i w ∈ A ↔ w.im = 2 * w.re - 1 := fun w hw => by
    rw [← h.mem_lower_iff (mem_univ i) hw.1]
    exact ⟨fun h1 => h1.elim (fun h1 => h1.resolve_left fun h2 => h2 (hUQ w hw).1) fun h1 =>
      absurd h1 (hUQ w hw).2, fun h1 => Or.inl (Or.inr h1)⟩
  have hzero : ∀ w ∈ U, (0 < w.im ∧ 2 * w.re - 1 < w.im) ∨ (w.im < 0 ∧ w.im < 2 * w.re - 1) →
      G i w ∈ connectedComponentIn R z := fun w hw hwide =>
    (h.mem_pageRoom i (hUs hw) hw.1.1 (hUb w hw) hwide).2
  have hconst : ∀ x ∉ A ∪ ⋃ k, b k, ∀ y ∈ connectedComponentIn (A ∪ ⋃ k, b k)ᶜ x,
      (if y ∈ connectedComponentIn R z then (0 : ℤ) else 1) =
        if x ∈ connectedComponentIn R z then 0 else 1 := fun x hx y hy => by
    rw [hAR] at hy
    have hxR : x ∈ R := hAR ▸ hx
    have h1 : y ∈ connectedComponentIn R z ↔ x ∈ connectedComponentIn R z := by
      refine ⟨fun h2 => ?_, fun h2 => ?_⟩
      · rw [connectedComponentIn_eq h2, ← connectedComponentIn_eq hy]
        exact mem_connectedComponentIn hxR
      · rwa [connectedComponentIn_eq h2]
    simp only [h1]
  obtain ⟨h0, h2⟩ := quarters_eq_zero (G := G i) (U := U) (A := A) (B := ⋃ k, b k)
    (f := fun x => if x ∈ connectedComponentIn R z then 0 else 1)
    (isOpen_openStrip.inter (isOpen_Ioo.preimage Complex.continuous_re))
    ((h.continuousOn i (mem_univ i)).mono hUs) ((h.injOn i (mem_univ i)).mono hUs)
    ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩ hn hΨ hax' hconst hGA
    (fun w hw => h.mem_upper_iff (mem_univ i) hw.1) (h.hasLocalDegree i (mem_univ i))
    fun w hw hwide => if_pos (hzero w hw hwide)
  have hcor : ∀ {j : ZMod 4} {ω : ℂ}, (1 + I) / 2 * I ^ j.val = ω * ((1 + I) / 2) →
      (if (quadrantPoint (CornerChart.onUniv Ψ) j : S) ∈ connectedComponentIn R z then (0 : ℤ)
        else 1) = 0 → corner Ψ ω ∈ connectedComponentIn R z := fun {j ω} hj hf => by
    by_contra hne
    rw [if_neg fun h3 => hne ?_] at hf
    · exact one_ne_zero hf
    · rwa [corner, ← hj]
  refine ⟨hcor (by simp) h0, hcor (j := 2) ?_ h2⟩
  rw [show (2 : ZMod 4).val = 2 from rfl, Complex.I_sq]
  ring

end FurtherProofs.ContactClass
