/-
The two sides of a plane of a chart as balls.
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.UnitInterval

/-!
# The two sides of a plane of a chart

The images under a chart of space of the two open half spaces `x < 1/2` and `1/2 < x` are two
disjoint open balls: each is the image of space under an open embedding.  A flat rectangle that
lies across the plane `x = 1/2` meets it in an arc.
-/

open Set Topology

namespace Knot.KTG

/-- The open half space `x < 1/2` of space is the range of an open embedding of space. -/
theorem exists_isOpenEmbedding_range_eq_lt :
    ∃ φ : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ, IsOpenEmbedding φ ∧ range φ = {p | p.1.1 < 1 / 2} := by
  have hg : IsOpenEmbedding fun t : ℝ => 1 / 2 - Real.exp t :=
    (Homeomorph.subLeft (1 / 2 : ℝ)).isOpenEmbedding.comp Real.isOpenEmbedding_exp
  have hr : range (fun t : ℝ => 1 / 2 - Real.exp t) = Iio (1 / 2) := by
    have : (fun t : ℝ => 1 / 2 - Real.exp t) = (fun x : ℝ => 1 / 2 - x) ∘ Real.exp := rfl
    rw [this, range_comp, Real.range_exp, image_const_sub_Ioi, sub_zero]
  refine ⟨Prod.map (Prod.map (fun t : ℝ => 1 / 2 - Real.exp t) id) id,
    (hg.prodMap IsOpenEmbedding.id).prodMap IsOpenEmbedding.id, ?_⟩
  rw [range_prodMap, range_prodMap, hr]
  ext p
  simp

/-- The open half space `1/2 < x` of space is the range of an open embedding of space. -/
theorem exists_isOpenEmbedding_range_eq_gt :
    ∃ φ : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ, IsOpenEmbedding φ ∧ range φ = {p | 1 / 2 < p.1.1} := by
  have hg : IsOpenEmbedding fun t : ℝ => 1 / 2 + Real.exp t :=
    (Homeomorph.addLeft (1 / 2 : ℝ)).isOpenEmbedding.comp Real.isOpenEmbedding_exp
  have hr : range (fun t : ℝ => 1 / 2 + Real.exp t) = Ioi (1 / 2) := by
    have : (fun t : ℝ => 1 / 2 + Real.exp t) = (fun x : ℝ => 1 / 2 + x) ∘ Real.exp := rfl
    rw [this, range_comp, Real.range_exp, image_const_add_Ioi, add_zero]
  refine ⟨Prod.map (Prod.map (fun t : ℝ => 1 / 2 + Real.exp t) id) id,
    (hg.prodMap IsOpenEmbedding.id).prodMap IsOpenEmbedding.id, ?_⟩
  rw [range_prodMap, range_prodMap, hr]
  ext p
  simp

/-- The two sides of the plane `x = 1/2` in the image of an open embedding `e` of space are two
disjoint open balls: the ranges of two open embeddings of space, which are disjoint and whose
union is the image of the complement of the plane. -/
theorem exists_isOpenEmbedding_sides {Z : Type*} [TopologicalSpace Z] {e : (ℝ × ℝ) × ℝ → Z}
    (he : IsOpenEmbedding e) :
    ∃ u v : (ℝ × ℝ) × ℝ → Z, IsOpenEmbedding u ∧ IsOpenEmbedding v ∧
      Disjoint (range u) (range v) ∧ range u = e '' {p | p.1.1 < 1 / 2} ∧
      range v = e '' {p | 1 / 2 < p.1.1} ∧ range u ∪ range v = e '' {p | p.1.1 ≠ 1 / 2} := by
  obtain ⟨φ, hφ, hφr⟩ := exists_isOpenEmbedding_range_eq_lt
  obtain ⟨ψ, hψ, hψr⟩ := exists_isOpenEmbedding_range_eq_gt
  have hu : range (e ∘ φ) = e '' {p | p.1.1 < 1 / 2} := by rw [range_comp, hφr]
  have hv : range (e ∘ ψ) = e '' {p | 1 / 2 < p.1.1} := by rw [range_comp, hψr]
  refine ⟨e ∘ φ, e ∘ ψ, he.comp hφ, he.comp hψ, ?_, hu, hv, ?_⟩
  · rw [hu, hv]
    refine disjoint_left.2 ?_
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    rw [he.injective hab] at hb
    exact lt_asymm (show a.1.1 < 1 / 2 from ha) (show 1 / 2 < a.1.1 from hb)
  · rw [hu, hv, ← image_union]
    congr 1
    ext p
    exact (lt_or_lt_iff_ne (a := p.1.1) (b := (1 / 2 : ℝ)))

/-- A flat rectangle `[a, b] × [c, d]` across the plane `x = 1/2`, in the image of an open
embedding `e` of space, meets the image of this plane in an arc: its part off the two sides of
the plane is the range of a continuous injective map of the unit interval. -/
theorem exists_arc_image_rectangle_diff {Z : Type*} [TopologicalSpace Z] {e : (ℝ × ℝ) × ℝ → Z}
    (he : IsOpenEmbedding e) {a b c d : ℝ} (ha : a ≤ 1 / 2) (hb : 1 / 2 ≤ b) (hcd : c < d) :
    ∃ γ : unitInterval → Z, Continuous γ ∧ Function.Injective γ ∧
      e '' ((Icc a b ×ˢ Icc c d) ×ˢ {0}) \ e '' {p | p.1.1 ≠ 1 / 2} = range γ := by
  have hdc : 0 < d - c := sub_pos.2 hcd
  refine ⟨fun s => e ((1 / 2, c + s * (d - c)), 0), he.continuous.comp (by fun_prop), ?_, ?_⟩
  · intro s s' hss
    have h1 : c + (s : ℝ) * (d - c) = c + s' * (d - c) := by
      have := he.injective hss
      simpa using this
    exact Subtype.ext (mul_right_cancel₀ hdc.ne' (add_left_cancel h1))
  · ext z
    constructor
    · rintro ⟨⟨⟨⟨x, y⟩, t⟩, ⟨⟨hx, hy⟩, ht⟩, rfl⟩, hz⟩
      have hx' : x = 1 / 2 := by
        by_contra hne
        exact hz ⟨_, hne, rfl⟩
      have ht' : t = 0 := ht
      refine ⟨⟨(y - c) / (d - c), div_nonneg (sub_nonneg.2 hy.1) hdc.le,
        (div_le_one hdc).2 (by linarith [hy.2])⟩, ?_⟩
      show e ((1 / 2, c + (y - c) / (d - c) * (d - c)), 0) = e ((x, y), t)
      rw [div_mul_cancel₀ _ hdc.ne', hx', ht', add_sub_cancel]
    · rintro ⟨s, rfl⟩
      refine ⟨⟨_, ⟨⟨⟨ha, hb⟩, ?_, ?_⟩, mem_singleton _⟩, rfl⟩, ?_⟩
      · nlinarith [s.2.1]
      · nlinarith [s.2.2]
      · rintro ⟨q, hq, hqe⟩
        rw [he.injective hqe] at hq
        exact hq rfl

end Knot.KTG
