/-
Sets of the plane between two graphs over an interval.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Convex.PathConnected

/-!
# Between two graphs

For continuous `l < r` on an interval the points of the plane over it strictly between the two
graphs are an open disc.  The pieces of a twisted collar are sets of this kind, in either order of
the coordinates.

## Main results

* `FloerTheory.BorderedUniqueness.FingerDrawing.isPreconnected_between`: they are connected.
* `FloerTheory.BorderedUniqueness.FingerDrawing.nonempty_homeomorph_between`: they are discs.
-/

open Set Metric

noncomputable section

namespace FloerTheory.BorderedUniqueness.FingerDrawing

/-- The points over `(a, b)` strictly between the graphs of `l` and `r`. -/
def between (a b : ℝ) (l r : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Ioo a b ∧ l p.1 < p.2 ∧ p.2 < r p.1}

variable {a b : ℝ} {l r : ℝ → ℝ}

theorem isOpen_between (hl : Continuous l) (hr : Continuous r) : IsOpen (between a b l r) :=
  (isOpen_Ioo.preimage continuous_fst).inter
    ((isOpen_lt (hl.comp continuous_fst) continuous_snd).inter
      (isOpen_lt continuous_snd (hr.comp continuous_fst)))

/-- The set is the product of two intervals, moved along the second coordinate. -/
def betweenHomeomorph (hl : Continuous l) (hr : Continuous r)
    (h : ∀ x ∈ Ioo a b, l x < r x) :
    (Ioo a b ×ˢ Ioo (0 : ℝ) 1 : Set (ℝ × ℝ)) ≃ₜ between a b l r where
  toFun p := ⟨(p.1.1, l p.1.1 + p.1.2 * (r p.1.1 - l p.1.1)), p.2.1, by
    obtain ⟨⟨x, v⟩, hx, hv⟩ := p
    have := mul_pos hv.1 (sub_pos.2 (h x hx))
    have := mul_lt_mul_of_pos_right hv.2 (sub_pos.2 (h x hx))
    constructor <;> simp only <;> linarith⟩
  invFun p := ⟨(p.1.1, (p.1.2 - l p.1.1) / (r p.1.1 - l p.1.1)), p.2.1, by
    obtain ⟨⟨x, v⟩, hx, hv⟩ := p
    have hd := sub_pos.2 (h x hx)
    constructor <;> simp only
    · exact div_pos (sub_pos.2 hv.1) hd
    · rw [div_lt_one hd]
      linarith [hv.2]⟩
  left_inv p := by
    obtain ⟨⟨x, v⟩, hx, hv⟩ := p
    have hd := (sub_pos.2 (h x hx)).ne'
    refine Subtype.ext (Prod.ext rfl ?_)
    simp only
    field_simp
    ring
  right_inv p := by
    obtain ⟨⟨x, v⟩, hx, hv⟩ := p
    have hd := (sub_pos.2 (h x hx)).ne'
    refine Subtype.ext (Prod.ext rfl ?_)
    simp only
    field_simp
    ring
  continuous_toFun := by fun_prop
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_subtype_val.fst.prodMk
      (Continuous.div (by fun_prop) (by fun_prop) fun p => ?_)) _
    exact (sub_pos.2 (h _ p.2.1)).ne'

theorem isPreconnected_between (hl : Continuous l) (hr : Continuous r)
    (h : ∀ x ∈ Ioo a b, l x < r x) : IsPreconnected (between a b l r) := by
  have : PreconnectedSpace (Ioo a b ×ˢ Ioo (0 : ℝ) 1 : Set (ℝ × ℝ)) :=
    isPreconnected_iff_preconnectedSpace.1 (isPreconnected_Ioo.prod isPreconnected_Ioo)
  have := (betweenHomeomorph hl hr h).surjective.denseRange.preconnectedSpace
    (betweenHomeomorph hl hr h).continuous
  exact isPreconnected_iff_preconnectedSpace.2 this

theorem nonempty_homeomorph_between (hab : a < b) (hl : Continuous l) (hr : Continuous r)
    (h : ∀ x ∈ Ioo a b, l x < r x) :
    Nonempty (between a b l r ≃ₜ ball (0 : ℂ) 1) := by
  have hc : Convex ℝ (Ioo a b ×ℂ Ioo (0 : ℝ) 1) :=
    ((convex_Ioo a b).linear_preimage Complex.reLm).inter
      ((convex_Ioo (0 : ℝ) 1).linear_preimage Complex.imLm)
  have ho : IsOpen (Ioo a b ×ℂ Ioo (0 : ℝ) 1) := IsOpen.reProdIm isOpen_Ioo isOpen_Ioo
  have hne : (interior (Ioo a b ×ℂ Ioo (0 : ℝ) 1)).Nonempty :=
    ho.interior_eq.symm ▸ ⟨⟨(a + b) / 2, 1 / 2⟩, ⟨by simp only; linarith, by simp only; linarith⟩,
      by norm_num, by norm_num⟩
  obtain ⟨e, he, -, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc hne
    (Bornology.IsBounded.reProdIm (Metric.isBounded_Ioo a b) (Metric.isBounded_Ioo 0 1))
  rw [ho.interior_eq] at he
  have hP : (Ioo a b ×ˢ Ioo (0 : ℝ) 1 : Set (ℝ × ℝ)) =
      Complex.equivRealProdCLM.toHomeomorph '' (Ioo a b ×ℂ Ioo (0 : ℝ) 1) := by
    ext p
    constructor
    · exact fun hp => ⟨⟨p.1, p.2⟩, hp, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact hz
  exact ⟨(betweenHomeomorph hl hr h).symm.trans <| (Homeomorph.setCongr hP).trans <|
    (Complex.equivRealProdCLM.toHomeomorph.image _).symm.trans <|
      (e.image _).trans (Homeomorph.setCongr he)⟩

end FloerTheory.BorderedUniqueness.FingerDrawing

end
