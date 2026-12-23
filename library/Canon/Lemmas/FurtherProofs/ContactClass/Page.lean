/-
Pages on Heegaard surfaces.
-/
import Canon.HeegaardFloer.Contact
import Canon.Lemmas.FloerAnalysis.Contact.PageRegion
import Canon.Lemmas.FloerAnalysis.Contact.StripQuarters
import Canon.Lemmas.FloerAnalysis.HS.DomainCorners

/-!
# Pages on Heegaard surfaces

The Heegaard surface of a contact diagram contains a page, on which the upper circles are the arcs
of a basis and the lower ones their pushes.  Here a page is a part of any pointed surface with two
families of curves, of which some, those of a set `J` of indices, cross it in this way and the
others miss it; nothing is asked off the page.

At the middle of a strip of the page the basepoint is in the two quarters through which a disc
would leave the crossing.  So a domain without negative coefficients and with coefficient zero at
the basepoint has its second end at the crossing whenever its first end is there.

## Main definitions

* `FurtherProofs.ContactClass.IsPage`: a page, with the strips about its arcs.

## Main results

* `FurtherProofs.ContactClass.IsPage.apply_eq`: the wide sectors lie in the basepoint's region.
* `FurtherProofs.ContactClass.IsPage.count_le`: domains do not leave the middle of a strip.
-/

open Set Function Filter FloerAnalysis FloerAnalysis.Contact HeegaardFloer
open scoped Topology

namespace FurtherProofs.ContactClass

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}

/-- The open set `Q` is a *page* for the curves `a` and `b` with the indices in `J`, with
basepoint `z` and strips `G i`.  The disjoint strips cross `Q` from boundary to boundary; the
curve `b i` meets `Q` in the middle line of the strip and `a i` in the diagonal from `(0, -1)` to
`(1, 1)`; the other curves miss `Q`.  The middle lines do not disconnect `Q`, and the basepoint is
on `Q` off the strips.  The coordinates `s + i u` of a strip are positive. -/
structure IsPage (a b : Fin d → Set S) (z : S) (J : Set (Fin d)) (Q : Set S)
    (G : Fin d → ℂ → S) : Prop where
  isOpen : IsOpen Q
  continuousOn : ∀ i ∈ J, ContinuousOn (G i) closedStrip
  injOn : ∀ i ∈ J, InjOn (G i) closedStrip
  disjoint : J.PairwiseDisjoint fun i => G i '' closedStrip
  mem_iff : ∀ i ∈ J, ∀ w ∈ closedStrip, G i w ∈ Q ↔ w.re ∈ Ioo (0 : ℝ) 1
  hasLocalDegree : ∀ i ∈ J, HasLocalDegree (G i) (1 / 2) 1
  isPreconnected : IsPreconnected (Q \ ⋃ i ∈ J, G i '' midLine)
  lower : ∀ i ∈ J, a i ∩ Q = G i '' {w ∈ closedStrip | w.im = 2 * w.re - 1} ∩ Q
  upper : ∀ i ∈ J, b i ∩ Q = G i '' midLine ∩ Q
  other : ∀ i ∉ J, Disjoint (a i ∪ b i) Q
  basepoint_mem : z ∈ Q
  basepoint_notMem : ∀ i ∈ J, z ∉ G i '' closedStrip

namespace IsPage

variable {a b : Fin d → Set S} {z : S} {J : Set (Fin d)} {Q : Set S} {G : Fin d → ℂ → S}

/-- In a strip the lower curves are the diagonal. -/
theorem mem_lower_iff (h : IsPage a b z J Q G) {i : Fin d} (hi : i ∈ J) {w : ℂ}
    (hw : w ∈ openStrip) : G i w ∈ ⋃ k, a k ↔ w.im = 2 * w.re - 1 := by
  have hwc := openStrip_subset_closedStrip hw
  have hQ : G i w ∈ Q := (h.mem_iff i hi w hwc).2 hw.1
  refine ⟨fun hk => ?_, fun he => mem_iUnion.2 ⟨i, ((h.lower i hi).symm.subset
    ⟨⟨w, ⟨hwc, he⟩, rfl⟩, hQ⟩).1⟩⟩
  obtain ⟨k, hk⟩ := mem_iUnion.1 hk
  by_cases hkJ : k ∈ J
  · obtain ⟨⟨w', ⟨hw', he⟩, hG⟩, -⟩ := (h.lower k hkJ).subset ⟨hk, hQ⟩
    obtain rfl : k = i := h.disjoint.elim_set hkJ hi _ ⟨w', hw', hG⟩ ⟨w, hwc, rfl⟩
    rwa [← h.injOn k hi hw' hwc hG]
  · exact absurd hQ (disjoint_left.1 (h.other k hkJ) (Or.inl hk))

/-- In a strip the upper curves are the middle line. -/
theorem mem_upper_iff (h : IsPage a b z J Q G) {i : Fin d} (hi : i ∈ J) {w : ℂ}
    (hw : w ∈ openStrip) : G i w ∈ ⋃ k, b k ↔ w.im = 0 := by
  have hwc := openStrip_subset_closedStrip hw
  have hQ : G i w ∈ Q := (h.mem_iff i hi w hwc).2 hw.1
  refine ⟨fun hk => ?_, fun he => mem_iUnion.2 ⟨i, ((h.upper i hi).symm.subset
    ⟨⟨w, ⟨hwc, he⟩, rfl⟩, hQ⟩).1⟩⟩
  obtain ⟨k, hk⟩ := mem_iUnion.1 hk
  by_cases hkJ : k ∈ J
  · obtain ⟨⟨w', ⟨hw', he⟩, hG⟩, -⟩ := (h.upper k hkJ).subset ⟨hk, hQ⟩
    obtain rfl : k = i := h.disjoint.elim_set hkJ hi _ ⟨w', hw', hG⟩ ⟨w, hwc, rfl⟩
    rwa [← h.injOn k hi hw' hwc hG]
  · exact absurd hQ (disjoint_left.1 (h.other k hkJ) (Or.inr hk))

variable [T2Space S]

/-- **The wide sectors of the strips lie in the region of the basepoint.** -/
theorem apply_eq (h : IsPage a b z J Q G) {X : Type*} {f : S → X}
    (hf : ∀ x ∉ (⋃ k, a k) ∪ ⋃ k, b k,
      ∀ y ∈ connectedComponentIn ((⋃ k, a k) ∪ ⋃ k, b k)ᶜ x, f y = f x)
    {i : Fin d} (hi : i ∈ J) {w : ℂ} (hw : w ∈ wideSectors) : f (G i w) = f z := by
  obtain ⟨C, hC, hCQ, hCarc, hCoff, hCwide⟩ := exists_isPreconnected_wide (ι := J)
    (G := fun i => G i) (P := Q) (fun i => h.continuousOn i i.2) (fun i => h.injOn i i.2)
    (fun i j hij => h.disjoint i.2 j.2 (Subtype.coe_injective.ne hij))
    (fun i => isOpen_image_plane isOpen_openStrip
      ((h.continuousOn i i.2).mono openStrip_subset_closedStrip)
      ((h.injOn i i.2).mono openStrip_subset_closedStrip))
    (fun i => h.mem_iff i i.2) (by simpa only [iUnion_subtype] using h.isPreconnected)
  have hCoffcurves : C ⊆ ((⋃ k, a k) ∪ ⋃ k, b k)ᶜ := by
    intro q hq hq'
    rcases hq' with hq' | hq' <;> obtain ⟨k, hk⟩ := mem_iUnion.1 hq' <;>
      by_cases hkJ : k ∈ J
    · obtain ⟨⟨w', ⟨hw', he⟩, hG⟩, -⟩ := (h.lower k hkJ).subset ⟨hk, hCQ hq⟩
      exact disjoint_left.1 (hCarc ⟨k, hkJ⟩) hq ⟨w', ⟨hw', Or.inr he⟩, hG⟩
    · exact disjoint_left.1 (h.other k hkJ) (Or.inl hk) (hCQ hq)
    · obtain ⟨⟨w', ⟨hw', he⟩, hG⟩, -⟩ := (h.upper k hkJ).subset ⟨hk, hCQ hq⟩
      exact disjoint_left.1 (hCarc ⟨k, hkJ⟩) hq ⟨w', ⟨hw', Or.inl he⟩, hG⟩
    · exact disjoint_left.1 (h.other k hkJ) (Or.inr hk) (hCQ hq)
  have hbase : z ∈ C := hCoff z h.basepoint_mem fun i => h.basepoint_notMem i i.2
  exact hf z (hCoffcurves hbase) _ (hC.subset_connectedComponentIn hbase hCoffcurves
    (hCwide ⟨i, hi⟩ ⟨w, hw, rfl⟩))

/-- The strips of a page are strip coordinates at their middles, in the sense of
`HeegaardFloer.IsContactDiagram.exists_stripCoordinates`. -/
theorem stripCoordinates (h : IsPage a b z J Q G) {i : Fin d} (hi : i ∈ J) :
    ContinuousOn (G i) openStrip ∧ InjOn (G i) openStrip ∧ HasLocalDegree (G i) (1 / 2) 1 ∧
      (∀ w ∈ openStrip, G i w ∈ ⋃ k, a k ↔ w.im = 2 * w.re - 1) ∧
      (∀ w ∈ openStrip, G i w ∈ ⋃ k, b k ↔ w.im = 0) ∧
      ∀ f : S → ℤ,
        (∀ p ∉ (⋃ k, a k) ∪ ⋃ k, b k,
          ∀ q ∈ connectedComponentIn ((⋃ k, a k) ∪ ⋃ k, b k)ᶜ p, f q = f p) →
        ∀ w ∈ openStrip, (0 < w.im ∧ 2 * w.re - 1 < w.im) ∨ (w.im < 0 ∧ w.im < 2 * w.re - 1) →
          f (G i w) = f z :=
  ⟨(h.continuousOn i hi).mono openStrip_subset_closedStrip,
    (h.injOn i hi).mono openStrip_subset_closedStrip, h.hasLocalDegree i hi,
    fun _ => h.mem_lower_iff hi, fun _ => h.mem_upper_iff hi,
    fun _ hf _ hw hw' => h.apply_eq hf hi ⟨openStrip_subset_closedStrip hw, hw.1, hw'⟩⟩

open Classical in
/-- **Domains do not leave the middle of a strip.**  A function on the regions without negative
values, with value zero at the basepoint and with corners from `x` to `y` has at the middle of a
strip no fewer points of `y` than of `x`. -/
theorem count_le (h : IsPage a b z J Q G) {n : ℕ} {x y : SymmetricProductSpace S n} {f : S → ℤ}
    (hf : ∀ p ∉ (⋃ k, a k) ∪ ⋃ k, b k,
      ∀ q ∈ connectedComponentIn ((⋃ k, a k) ∪ ⋃ k, b k)ᶜ p, f q = f p)
    (hcor : DomainBoundary.HasCorners (⋃ k, a k) (⋃ k, b k) f x y)
    (h0 : ∀ p ∉ (⋃ k, a k) ∪ ⋃ k, b k, 0 ≤ f p) (hz : f z = 0) {i : Fin d} (hi : i ∈ J) :
    (SymmetricProductSpace.points x).count (G i (1 / 2)) ≤
      (SymmetricProductSpace.points y).count (G i (1 / 2)) := by
  have hhalf : (1 / 2 : ℂ) ∈ openStrip := by norm_num [openStrip]
  obtain ⟨Ψ, hΨ, hax, hsum⟩ := hcor (G i (1 / 2))
    ⟨(h.mem_lower_iff hi hhalf).2 (by norm_num), (h.mem_upper_iff hi hhalf).2 (by norm_num)⟩
  obtain ⟨h0', h2'⟩ := quarters_eq_zero isOpen_openStrip
    ((h.continuousOn i hi).mono openStrip_subset_closedStrip)
    ((h.injOn i hi).mono openStrip_subset_closedStrip) hhalf one_ne_zero hΨ hax hf
    (fun w hw => h.mem_lower_iff hi hw) (fun w hw => h.mem_upper_iff hi hw)
    (h.hasLocalDegree i hi) fun w hw hw' =>
      (h.apply_eq hf hi ⟨openStrip_subset_closedStrip hw, hw.1, hw'⟩).trans hz
  have hchart := CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax
  have hq : ∀ j, 0 ≤ f (quadrantPoint (CornerChart.onUniv Ψ) j) := fun j => h0 _ (by
    have h := hchart.cornerSet_subset j
    rw [← compl_eq_univ_sdiff] at h
    exact h ⟨_, CornerChart.middle_mem_sector j, rfl⟩)
  have h1 := hq 1
  have h3 := hq 3
  simp only [CornerChart.alternatingSum, h0', h2'] at hsum
  omega

end IsPage

end FurtherProofs.ContactClass
