/-
Diagrams in which the region of the basepoint marks the distinguished generator.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.PageAdmissible

/-!
# Diagrams with one distinguished generator

At the middle of a strip of a page the region of the basepoint lies on both sides of the upper
circle.  So if it lies on one side at all other crossings of a diagram, the diagram has only one
distinguished generator, whatever the open book.

## Main definitions

* `FurtherProofs.ContactClass.IsOneSidedAt c R p`: near `p` the set `R` is on one side of `c`.

## Main results

* `FurtherProofs.ContactClass.IsPage.not_isOneSidedAt`: the region at the middle of a strip.
* `FurtherProofs.ContactClass.eq_mk_of_isContactDiagram`: the distinguished generator.
-/

open Set Function Filter HeegaardFloer FloerAnalysis FloerAnalysis.Contact
open scoped Topology Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

/-- Near the point `p` the set `R` lies on one side of the set `c`: in a connected set off `c`,
which is as small as one likes. -/
def IsOneSidedAt {S : Type*} [TopologicalSpace S] (c R : Set S) (p : S) : Prop :=
  ∀ N ∈ 𝓝 p, ∃ W ⊆ N, IsPreconnected W ∧ Disjoint W c ∧ ∀ᶠ y in 𝓝 p, y ∈ R → y ∈ W

section Page

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} {a b : Fin d → Set S} {z : S}
  {J : Set (Fin d)} {Q : Set S} {G : Fin d → ℂ → S}

/-- The basepoint of a page is off the curves. -/
theorem IsPage.basepoint_notMem_curves (h : IsPage a b z J Q G) : z ∉ (⋃ k, a k) ∪ ⋃ k, b k := by
  rintro (hz | hz) <;> obtain ⟨k, hk⟩ := mem_iUnion.1 hz <;> by_cases hkJ : k ∈ J
  · obtain ⟨⟨w, ⟨hw, -⟩, hG⟩, -⟩ := (h.lower k hkJ).subset ⟨hk, h.basepoint_mem⟩
    exact h.basepoint_notMem k hkJ ⟨w, hw, hG⟩
  · exact disjoint_left.1 (h.other k hkJ) (Or.inl hk) h.basepoint_mem
  · obtain ⟨⟨w, ⟨hw, -⟩, hG⟩, -⟩ := (h.upper k hkJ).subset ⟨hk, h.basepoint_mem⟩
    exact h.basepoint_notMem k hkJ ⟨w, hw, hG⟩
  · exact disjoint_left.1 (h.other k hkJ) (Or.inr hk) h.basepoint_mem

variable [T2Space S]

/-- The wide sectors of the strips of a page are in the region of the basepoint. -/
theorem IsPage.mem_region (h : IsPage a b z J Q G) {i : Fin d} (hi : i ∈ J) {w : ℂ}
    (hw : w ∈ wideSectors) : G i w ∈ connectedComponentIn ((⋃ k, a k) ∪ ⋃ k, b k)ᶜ z := by
  have h1 := h.apply_eq (f := fun y => y ∈ connectedComponentIn ((⋃ k, a k) ∪ ⋃ k, b k)ᶜ z)
    (fun x hx y hy => propext ?_) hi hw
  · exact h1 ▸ mem_connectedComponentIn h.basepoint_notMem_curves
  · have hxy := connectedComponentIn_eq hy
    exact ⟨fun h => connectedComponentIn_eq h ▸ hxy ▸ mem_connectedComponentIn hx,
      fun h => connectedComponentIn_eq h ▸ hy⟩

/-- **The region of the basepoint at the middle of a strip** lies on both sides of the upper
circles. -/
theorem IsPage.not_isOneSidedAt (h : IsPage a b z J Q G) {i : Fin d} (hi : i ∈ J) :
    ¬IsOneSidedAt (⋃ k, b k) (connectedComponentIn ((⋃ k, a k) ∪ ⋃ k, b k)ᶜ z) (G i (1 / 2)) := by
  intro h1
  have hc := (h.continuousOn i hi).mono openStrip_subset_closedStrip
  have hinj := (h.injOn i hi).mono openStrip_subset_closedStrip
  have hhalf : (1 / 2 : ℂ) ∈ openStrip := by norm_num [openStrip]
  obtain ⟨W, hWN, hW, hWb, hR⟩ := h1 _ ((isOpen_image_plane isOpen_openStrip hc hinj).mem_nhds
    (mem_image_of_mem _ hhalf))
  -- the two sides of the middle line
  have hopen : ∀ {U : Set ℂ}, IsOpen U → IsOpen (G i '' (openStrip ∩ U)) := fun hU =>
    isOpen_image_plane (isOpen_openStrip.inter hU) (hc.mono inter_subset_left)
      (hinj.mono inter_subset_left)
  have hU := hopen (isOpen_lt continuous_const Complex.continuous_im : IsOpen {w : ℂ | 0 < w.im})
  have hV := hopen (isOpen_lt Complex.continuous_im continuous_const : IsOpen {w : ℂ | w.im < 0})
  have hcov : W ⊆ G i '' (openStrip ∩ {w | 0 < w.im}) ∪ G i '' (openStrip ∩ {w | w.im < 0}) := by
    intro y hy
    obtain ⟨w, hw, rfl⟩ := hWN hy
    rcases lt_trichotomy w.im 0 with h2 | h2 | h2
    · exact Or.inr ⟨w, ⟨hw, h2⟩, rfl⟩
    · exact absurd ((h.mem_upper_iff hi hw).2 h2) (disjoint_left.1 hWb hy)
    · exact Or.inl ⟨w, ⟨hw, h2⟩, rfl⟩
  -- points of the region on both sides
  have hline : Tendsto (fun t : ℝ => G i (1 / 2 + t * Complex.I)) (𝓝 0) (𝓝 (G i (1 / 2))) := by
    have h2 : Tendsto (fun t : ℝ => (1 / 2 + t * Complex.I : ℂ)) (𝓝 0) (𝓝 (1 / 2)) := by
      have : Continuous fun t : ℝ => (1 / 2 + t * Complex.I : ℂ) := by fun_prop
      simpa using this.tendsto 0
    exact ((hc.continuousAt (isOpen_openStrip.mem_nhds hhalf)).tendsto.comp h2)
  have hsmall : ∀ᶠ t : ℝ in 𝓝 0, t ∈ Ioo (-1 : ℝ) 1 := Ioo_mem_nhds (by norm_num) (by norm_num)
  have hmem : ∀ᶠ t : ℝ in 𝓝[≠] 0, G i (1 / 2 + t * Complex.I) ∈ W ∧ t ∈ Ioo (-1 : ℝ) 1 := by
    filter_upwards [nhdsWithin_le_nhds (hline.eventually hR), nhdsWithin_le_nhds hsmall,
      self_mem_nhdsWithin] with t h2 h3 h4
    refine ⟨h2 (h.mem_region hi ⟨⟨?_, ?_⟩, ?_, ?_⟩), h3⟩
    · norm_num
    · simpa using ⟨h3.1.le, h3.2.le⟩
    · norm_num
    · rcases lt_or_gt_of_ne h4 with h5 | h5
      · exact Or.inr (by simpa using h5)
      · exact Or.inl (by simpa using h5)
  obtain ⟨t, ht, ht0⟩ := ((hmem.filter_mono (nhdsGT_le_nhdsNE 0)).and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  obtain ⟨s, hs, hs0⟩ := ((hmem.filter_mono (nhdsLT_le_nhdsNE 0)).and
    (self_mem_nhdsWithin (s := Iio (0 : ℝ)))).exists
  have hstrip : ∀ {t : ℝ}, t ∈ Ioo (-1 : ℝ) 1 → (1 / 2 + t * Complex.I : ℂ) ∈ openStrip := fun ht =>
    ⟨by norm_num, by simpa using ht⟩
  obtain ⟨y, -, ⟨w, hw, rfl⟩, w', hw', he⟩ := hW _ _ hU hV hcov
    ⟨_, ht.1, _, ⟨hstrip ht.2, by simpa using ht0⟩, rfl⟩
    ⟨_, hs.1, _, ⟨hstrip hs.2, by simpa using hs0⟩, rfl⟩
  have h5 : w'.im < 0 := hw'.2
  rw [hinj hw'.1 hw.1 he] at h5
  exact h5.not_gt hw.2

end Page

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {D : AnalyticDiagram (-o)}

/-- **Diagrams with one distinguished generator.**  If the region of the basepoint lies on one side
of the upper circles at all crossings of circles with one index but the points `p i`, the points
`p i` are the distinguished generator of every open book from which the diagram comes. -/
theorem eq_mk_of_isContactDiagram {p : Fin (D.genus + 1 - 1) → D.Surface}
    (hside : ∀ i, ∀ q ∈ range (D.lower i) ∩ range (D.upper i), q ≠ p i →
      IsOneSidedAt (⋃ k, range (D.upper k))
        (connectedComponentIn ((⋃ k, range (D.lower k)) ∪ ⋃ k, range (D.upper k))ᶜ D.basepoint) q)
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {x : D.Generator}
    (hx : IsContactDiagram o α D x) : x.1 = SymmetricProductSpace.mk p := by
  obtain ⟨n, L, π, F, -, -, -, -, h, -, hx⟩ := exists_isPage hx
  rw [← hx]
  refine congrArg _ (funext fun i => ?_)
  by_contra hne
  exact h.not_isOneSidedAt (mem_univ i) (hside i _ (h.apply_half_mem (mem_univ i)) hne)

end FurtherProofs.ContactClass

end
