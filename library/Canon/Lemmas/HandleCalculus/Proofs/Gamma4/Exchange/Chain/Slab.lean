/-
Pieces of the slab of two saddles, and shifts which translate near them.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Exchange.Chain.Bands
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Exchange.Vocabulary

/-!
# Pieces of the slab

A piece of the slab lies over a set of the plane between two relative heights. Vertical
diffeomorphisms resting outside the slab carry the region off some pieces to that off their
images. Shifts of columns translate near pieces in those columns.

## Main definitions and results

* `HandleCalculus.Gamma4.SaddlePair.piece`, `HandleCalculus.Gamma4.SaddlePair.band`
* `HandleCalculus.Gamma4.SaddlePair.exists_shift`
* `HandleCalculus.Gamma4.SaddlePair.isConstantOn_image`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4.SaddlePair

variable (X : SaddlePair)

/-- The points over a set of the plane with relative height between two bounds. -/
def piece (K : Set ℂ) (a b : ℝ) : Set (ℂ × ℝ) :=
  {p | p.1 ∈ K ∧ X.relHeight p ∈ Icc a b}

/-- The open slab of relative half width seven halves. -/
def band : Set (ℂ × ℝ) :=
  {p | |X.relHeight p| < 7 / 2}

/-- Pieces over closed sets are closed. -/
theorem isClosed_piece {K : Set ℂ} (hK : IsClosed K) (a b : ℝ) : IsClosed (X.piece K a b) :=
  (hK.preimage continuous_fst).inter (isClosed_Icc.preimage X.contDiff_relHeight.continuous)

/-- The band is open. -/
theorem isOpen_band : IsOpen X.band :=
  isOpen_lt X.contDiff_relHeight.continuous.abs continuous_const

/-- Heights of a segment lie between those of its ends. -/
theorem relHeight_mem_uIcc {v : ℂ} {z z' u : ℝ} (hu : u ∈ uIcc z z') :
    X.relHeight (v, u) ∈ uIcc (X.relHeight (v, z)) (X.relHeight (v, z')) := by
  simp only [relHeight]
  rcases mem_uIcc.1 hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases X.unit_ne_zero.lt_or_gt with h | h
  · exact mem_uIcc.2 (.inr ⟨div_le_div_of_nonpos_of_le h.le (by linarith),
      div_le_div_of_nonpos_of_le h.le (by linarith)⟩)
  · exact mem_uIcc.2 (.inl ⟨div_le_div_of_nonneg_right (by linarith) h.le,
      div_le_div_of_nonneg_right (by linarith) h.le⟩)
  · exact mem_uIcc.2 (.inl ⟨div_le_div_of_nonpos_of_le h.le (by linarith),
      div_le_div_of_nonpos_of_le h.le (by linarith)⟩)
  · exact mem_uIcc.2 (.inr ⟨div_le_div_of_nonneg_right (by linarith) h.le,
      div_le_div_of_nonneg_right (by linarith) h.le⟩)

/-- The absolute relative height in units of length. -/
theorem abs_sub_level (p : ℂ × ℝ) : |p.2 - X.level| = |X.relHeight p| * |X.unit| := by
  rw [← abs_mul, relHeight, div_mul_cancel₀ _ X.unit_ne_zero]

/-- Heights in a slab. -/
theorem le_abs_sub_level_iff {k : ℝ} {p : ℂ × ℝ} :
    k * |X.unit| ≤ |p.2 - X.level| ↔ k ≤ |X.relHeight p| := by
  rw [X.abs_sub_level]
  exact mul_le_mul_iff_of_pos_right (abs_pos.2 X.unit_ne_zero)

/-- Translating in height by a multiple of the unit. -/
theorem relHeight_add (p : ℂ × ℝ) (d : ℝ) :
    X.relHeight (p + (0, X.unit * d)) = X.relHeight p + d := by
  have := X.unit_ne_zero
  simp only [relHeight, Prod.snd_add]
  field_simp
  ring

variable {X}
variable {M : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}

/-- A diffeomorphism resting outside a narrower slab keeps the band. -/
theorem mem_band_iff {h : ℝ} (hh : h ≤ 7 / 2) (hM : ∀ p, h ≤ |X.relHeight p| → M p = p)
    (q : ℂ × ℝ) : M q ∈ X.band ↔ q ∈ X.band := by
  by_cases hfix : M q = q
  · rw [hfix]
  have h1 : |X.relHeight q| < h := not_le.1 fun hle => hfix (hM q hle)
  have h2 : |X.relHeight (M q)| < h := not_le.1 fun hle => hfix (M.injective (hM _ hle))
  exact iff_of_true (lt_of_lt_of_le h2 hh) (lt_of_lt_of_le h1 hh)

/-- The region off a set in the band goes to that off the image. -/
theorem image_band_diff {h : ℝ} (hh : h ≤ 7 / 2) (hM : ∀ p, h ≤ |X.relHeight p| → M p = p)
    (R : Set (ℂ × ℝ)) : M '' (X.band \ R) = X.band \ M '' R := by
  rw [image_sdiff (EquivLike.injective M)]
  congr 1
  refine Set.ext fun p => ?_
  obtain ⟨q, rfl⟩ := M.surjective p
  exact ((EquivLike.injective M).mem_set_image).trans (X.mem_band_iff hh hM q).symm

/-- A vertical diffeomorphism carries regions of constancy in the band along. -/
theorem isConstantOn_image {h : ℝ} (hh : h ≤ 7 / 2) (hM : ∀ p, h ≤ |X.relHeight p| → M p = p)
    (hv : IsVertical M) {B R : Set (ℂ × ℝ)} (hc : IsConstantOn B (X.band \ R)) :
    IsConstantOn (M '' B) (X.band \ M '' R) :=
  X.image_band_diff hh hM R ▸ hc.image hv

variable (X) in
/-- **Shifts which translate near a piece**, linearly in time. -/
theorem exists_shift {K U : Set ℂ} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    {l a b u : ℝ} (hla : l < a) (hbu : b < u) (d : ℝ) :
    ∃ T : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), IsDiffeoPath T ∧ (∀ p, T 0 p = p) ∧
      (∀ t, IsVertical (T t)) ∧ (∀ t p, p.1 ∉ U ∨ X.relHeight p ∉ Ioo l u → T t p = p) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ q, q.1 ∈ K → X.relHeight q ∈ Ioo a b →
        X.relHeight q + t * d ∈ Ioo a b → ∀ᶠ p in 𝓝 q, T t p = p + (0, X.unit * (t * d)) := by
  obtain ⟨K', hK', hKK', hK'U⟩ := exists_compact_between hK hU hKU
  obtain ⟨T, hT, hT0, hT1, hTm, hTf, hTs⟩ :=
    exists_columnShift hK' hU hK'U hla hbu d X.level X.unit_ne_zero
  refine ⟨T, hT, hT0, fun t => ⟨hT1 t, hTm t⟩, hTf, fun t ht q hq hqa hqb => ?_⟩
  have hr := X.contDiff_relHeight.continuous
  filter_upwards [(isOpen_interior.preimage continuous_fst).mem_nhds (hKK' hq),
    (isOpen_Ioo.preimage hr).mem_nhds hqa,
    (isOpen_Ioo.preimage (hr.add continuous_const)).mem_nhds hqb] with p h1 h2 h3
  have e : p = (p.1, X.level + X.unit * X.relHeight p) := by
    refine Prod.ext rfl ?_
    show p.2 = _
    rw [relHeight, mul_div_cancel₀ _ X.unit_ne_zero]
    ring
  conv_lhs => rw [e, hTs t ht p.1 (interior_subset h1) _ (Ioo_subset_Icc_self h2)
    (Ioo_subset_Icc_self h3)]
  conv_rhs => rw [e]
  ext <;> simp
  ring

end HandleCalculus.Gamma4.SaddlePair

end
