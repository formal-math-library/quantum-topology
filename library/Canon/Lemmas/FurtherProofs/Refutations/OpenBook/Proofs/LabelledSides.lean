/-
The two sides of the meridian of a frame are joined off other families.
-/
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.Proofs.LabelledTops

/-!
# The sides of the meridian

The two points beside the meridian of a frame for the surgery triangle are joined by paths off the
lower, the middle and the longitude circles, and by paths off the meridian and the middle circles.
So the discs and triangles of these families have no label.

## Main results

* `FurtherProofs.OpenBook.exists_isPreconnected_last`,
  `FurtherProofs.OpenBook.exists_isPreconnected_first`: the two paths.
-/

open Function Set FloerAnalysis FloerAnalysis.Weighted FloerAnalysis.Degeneration HeegaardFloer
open HeegaardFloer.CurveFamily Manifold3 FloerTheory.RectangleSigns
open FloerAnalysis.Surgery FloerAnalysis.Surgery.TriangleFrame
open scoped Manifold

noncomputable section

namespace FurtherProofs.OpenBook

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} (F : TriangleFrame S t) {ε : ℝ}
  (hε : 0 < ε) (hε' : ε ≤ 1) (hε2 : ε < 1 / 2) (hr : ε ≤ F.radius)
include hε hε2 hr

/-- A segment of the bands off the lines of some families joins its ends off these families. -/
theorem isPreconnected_image_segment {A : Set (Fin 4)} {a b : ℝ × ℝ}
    (hb : ∀ z ∈ segment ℝ a b, z ∈ TorusModel.bands (1 / 8))
    (h : ∀ z ∈ segment ℝ a b, ∀ k ∈ A, ∀ m : ℤ,
      auxAlong k * z.1 + auxAcross k * z.2 ≠ auxOffset k + m) :
    IsPreconnected (F.squeezedTorus ε '' segment ℝ a b) ∧
      F.squeezedTorus ε '' segment ℝ a b ⊆ (⋃ k ∈ A, circleSet (F.auxFamilies hε hε' k))ᶜ := by
  refine ⟨(convex_segment a b).isPreconnected.image _ fun z hz => (F.squeezedTorus_pos hε hε'
    (squeezePair_mem_cross hε (by linarith) (hb z hz))).1.contMDiffAt.continuousAt
      |>.continuousWithinAt, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact F.squeezedTorus_notMem_of_lines hε hε' hε2 hr (hb z hz) (h z hz)

/-- **The two sides of the meridian** are joined off the lower circles, the middle family and the
third one. -/
theorem exists_isPreconnected_last : ∃ Z : Set S, IsPreconnected Z ∧
    Z ⊆ (circleSet F.lower ∪ circleSet (F.middleSystem hε hε') ∪
      circleSet (F.longitudeSystem ε))ᶜ ∧ labelPoints F ε 1 ∈ Z ∧ labelPoints F ε 2 ∈ Z := by
  have hs : ∀ z ∈ segment ℝ ((1 / 20, 3 / 20) : ℝ × ℝ) (-(1 / 20), 3 / 20),
      z.1 ∈ Icc (-(1 / 20) : ℝ) (1 / 20) ∧ z.2 = 3 / 20 := by
    rintro _ ⟨x, y, hx, hy, hxy, rfl⟩
    obtain rfl : y = 1 - x := by linarith
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mem_Icc]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> linarith
  obtain ⟨h1, h2⟩ := isPreconnected_image_segment F hε hε' hε2 hr (A := {2, 3})
    (a := (1 / 20, 3 / 20)) (b := (-(1 / 20), 3 / 20)) (fun z hz => mem_bands_of_coord
      (Or.inr (hs z hz).2)) fun z hz k hk => by
    obtain ⟨⟨h1, h1'⟩, h2⟩ := hs z hz
    obtain rfl | rfl := hk
    · change ∀ m : ℤ, 1 * z.1 + 1 * z.2 ≠ 3 / 10 + m
      exact ne_add_intCast_of_mem_Ioo (-1) ⟨by push_cast; linarith, by push_cast; linarith⟩
    · change ∀ m : ℤ, 0 * z.1 + 1 * z.2 ≠ 0 + m
      exact ne_add_intCast_of_mem_Ioo 0 ⟨by push_cast; linarith, by push_cast; linarith⟩
  refine ⟨_, h1, ?_, ⟨_, left_mem_segment ℝ _ _, rfl⟩, ⟨_, right_mem_segment ℝ _ _, rfl⟩⟩
  rintro p hp ((hl | hm) | hn)
  · obtain ⟨⟨u, v⟩, hz, rfl⟩ := hp
    obtain ⟨h1, rfl : v = 3 / 20⟩ := hs _ hz
    exact squeezedTorus_notMem_lower F hε hr (abs_le.2 h1) hl
  · exact h2 hp (mem_iUnion₂.2 ⟨2, Or.inl rfl, hm⟩)
  · exact h2 hp (mem_iUnion₂.2 ⟨3, Or.inr rfl, hn⟩)

/-- **The two sides of the meridian** are joined off the cores with the meridian and the middle
family. -/
theorem exists_isPreconnected_first : ∃ Z : Set S, IsPreconnected Z ∧
    Z ⊆ (circleSet F.meridianSystem ∪ circleSet (F.middleSystem hε hε'))ᶜ ∧
      labelPoints F ε 1 ∈ Z ∧ labelPoints F ε 2 ∈ Z := by
  have hs : ∀ z ∈ segment ℝ ((1 / 20, 3 / 20) : ℝ × ℝ) (13 / 20, -(9 / 25)),
      z.1 ∈ Icc (1 / 20 : ℝ) (13 / 20) ∧ z.2 ∈ Icc (-(9 / 25) : ℝ) (3 / 20) ∧
        z.1 + z.2 ∈ Icc (1 / 5 : ℝ) (29 / 100) := by
    rintro _ ⟨x, y, hx, hy, hxy, rfl⟩
    obtain rfl : y = 1 - x := by linarith
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mem_Icc]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have hs' : ∀ z ∈ segment ℝ ((13 / 20, -(9 / 25)) : ℝ × ℝ) (19 / 20, -(17 / 20)),
      z.1 ∈ Icc (13 / 20 : ℝ) (19 / 20) ∧ z.1 + z.2 ∈ Icc (1 / 10 : ℝ) (29 / 100) := by
    rintro _ ⟨x, y, hx, hy, hxy, rfl⟩
    obtain rfl : y = 1 - x := by linarith
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mem_Icc]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have key : ∀ z : ℝ × ℝ, z.1 ∈ Icc (1 / 20 : ℝ) (19 / 20) →
      z.1 + z.2 ∈ Icc (1 / 10 : ℝ) (29 / 100) → ∀ k ∈ ({1, 2} : Set (Fin 4)), ∀ m : ℤ,
        auxAlong k * z.1 + auxAcross k * z.2 ≠ auxOffset k + m := by
    rintro z ⟨h1, h1'⟩ ⟨h2, h2'⟩ k (rfl | rfl)
    · change ∀ m : ℤ, 1 * z.1 + 0 * z.2 ≠ 0 + m
      exact ne_add_intCast_of_mem_Ioo 0 ⟨by push_cast; linarith, by push_cast; linarith⟩
    · change ∀ m : ℤ, 1 * z.1 + 1 * z.2 ≠ 3 / 10 + m
      exact ne_add_intCast_of_mem_Ioo (-1) ⟨by push_cast; linarith, by push_cast; linarith⟩
  obtain ⟨h1, h1'⟩ := isPreconnected_image_segment F hε hε' hε2 hr (A := {1, 2})
    (a := (1 / 20, 3 / 20)) (b := (13 / 20, -(9 / 25)))
    (fun z hz => Or.inr ⟨0, abs_lt.2 ⟨by norm_num; linarith [(hs z hz).2.1.1],
      by norm_num; linarith [(hs z hz).2.1.2]⟩⟩) fun z hz => key z
        ⟨(hs z hz).1.1, (hs z hz).1.2.trans (by norm_num)⟩
        ⟨(by norm_num : (1 / 10 : ℝ) ≤ 1 / 5).trans (hs z hz).2.2.1, (hs z hz).2.2.2⟩
  obtain ⟨h2, h2'⟩ := isPreconnected_image_segment F hε hε' hε2 hr (A := {1, 2})
    (a := (13 / 20, -(9 / 25))) (b := (19 / 20, -(17 / 20)))
    (fun z hz => Or.inl ⟨1, abs_lt.2 ⟨by norm_num; linarith [(hs' z hz).1.1],
      by norm_num; linarith [(hs' z hz).1.2]⟩⟩) fun z hz => key z
        ⟨(by norm_num : (1 / 20 : ℝ) ≤ 13 / 20).trans (hs' z hz).1.1, (hs' z hz).1.2⟩ (hs' z hz).2
  refine ⟨_, h1.union _ (mem_image_of_mem _ (right_mem_segment ℝ _ _))
    (mem_image_of_mem _ (left_mem_segment ℝ _ _)) h2, ?_,
    Or.inl ⟨_, left_mem_segment ℝ _ _, rfl⟩, Or.inr ⟨_, right_mem_segment ℝ _ _, ?_⟩⟩
  · rintro p hp (hm | hn)
    · exact union_subset h1' h2' hp (mem_iUnion₂.2 ⟨1, Or.inl rfl, hm⟩)
    · exact union_subset h1' h2' hp (mem_iUnion₂.2 ⟨2, Or.inr rfl, hn⟩)
  · refine Eq.trans ?_ (F.squeezedTorus_periodic (ε := ε) (-(1 / 20), 3 / 20) 1 (-1))
    norm_num

end FurtherProofs.OpenBook

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
