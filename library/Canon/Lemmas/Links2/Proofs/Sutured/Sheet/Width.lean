import Canon.Bridge.Proofs.Sutured.PieceBridge.Copy
import Canon.Lemmas.Manifold.SurjectiveMFDerivOpen
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece

/-!
# The parts of the boundary of a copy of a piece

The official sutured manifold that is a copy of a sutured piece has annuli of some width. The suture
function of the piece tells the annuli and the parts `R₊` and `R₋` from each other.

## Main definitions

* `Published2.Links.Sutured.IsWidth`: the width of the annuli.

## Main results

* `Published2.Links.Sutured.IsWidth.mem_rPlus_iff`, `IsWidth.mem_rMinus_iff`,
  `IsWidth.mem_annuli_iff`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff
open Canon Canon.Sutured

namespace Published2.Links.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡∂ 3) M} {γ : _root_.Sutured.SuturedManifold o}
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o₀ : Manifold.Orientation (𝓡 3) N} {h s : N → ℝ} {e : M → N} {δ : ℝ}

/-- The number `δ` is the width of the annuli of a sutured manifold for the function `s`: across
the annuli it runs from `-δ` to `δ`, and on `R₊` and `R₋` it is beyond these values. -/
structure IsWidth (γ : _root_.Sutured.SuturedManifold o) (s : N → ℝ) (e : M → N) (δ : ℝ) :
    Prop where
  /-- The width is positive. -/
  pos : 0 < δ
  /-- The width is at most one. -/
  le_one : δ ≤ 1
  /-- The function is proportional to the coordinate across the annuli. -/
  apply_collar : ∀ i z, ∀ t ∈ Icc (-1 : ℝ) 1, s (e (γ.collar i (z, t))) = δ * t
  /-- It is beyond the width on `R₊`. -/
  le_apply : ∀ x ∈ γ.rPlus, δ ≤ s (e x)
  /-- It is beyond the width on `R₋`. -/
  apply_le : ∀ x ∈ γ.rMinus, s (e x) ≤ -δ

/-- A copy of a side has a width. -/
theorem exists_isWidth (hc : γ.IsSideCopy o₀ h s e) : ∃ δ, IsWidth γ s e δ := by
  obtain ⟨δ, hδ, h1, h2, h3⟩ := hc.exists_width
  exact ⟨δ, hδ.1, hδ.2, h1, h2, h3⟩

namespace IsWidth

variable (hw : IsWidth γ s e δ) (hc : γ.IsSideCopy o₀ h s e)
include hw hc

/-- A boundary point lies in `R₊`, in `R₋`, or inside an annulus. -/
theorem cases {x : M} (hx : x ∈ (𝓡∂ 3).boundary M) :
    x ∈ γ.rPlus ∧ δ ≤ s (e x) ∨ x ∈ γ.rMinus ∧ s (e x) ≤ -δ ∨
      x ∈ γ.annuli ∧ |s (e x)| < δ := by
  have hb := γ.boundary_eq.subset hx
  rw [hc.tori_eq, union_empty] at hb
  rcases hb with (hb | hb) | hb
  · exact Or.inl ⟨hb, hw.le_apply x hb⟩
  · exact Or.inr (Or.inl ⟨hb, hw.apply_le x hb⟩)
  · obtain ⟨i, ⟨z, t⟩, ht, rfl⟩ := mem_iUnion.1 hb
    refine Or.inr (Or.inr ⟨mem_iUnion.2 ⟨i, (z, t), Ioo_subset_Icc_self ht, rfl⟩, ?_⟩)
    rw [hw.apply_collar i z t (Ioo_subset_Icc_self ht), abs_mul, abs_of_pos hw.pos]
    exact mul_lt_of_lt_one_right hw.pos (abs_lt.2 ht)

/-- The part `R₊` is where the function is at least the width. -/
theorem mem_rPlus_iff {x : M} (hx : x ∈ (𝓡∂ 3).boundary M) : x ∈ γ.rPlus ↔ δ ≤ s (e x) := by
  refine ⟨hw.le_apply x, fun h => ?_⟩
  have := hw.pos
  rcases hw.cases hc hx with h' | h' | h'
  · exact h'.1
  · linarith [h'.2]
  · linarith [(abs_lt.1 h'.2).2]

/-- The part `R₋` is where the function is at most minus the width. -/
theorem mem_rMinus_iff {x : M} (hx : x ∈ (𝓡∂ 3).boundary M) : x ∈ γ.rMinus ↔ s (e x) ≤ -δ := by
  refine ⟨hw.apply_le x, fun h => ?_⟩
  have := hw.pos
  rcases hw.cases hc hx with h' | h' | h'
  · linarith [h'.2]
  · exact h'.1
  · linarith [(abs_lt.1 h'.2).1]

end IsWidth

/-- In a copy of a piece the annuli are where the suture function is at most the width. -/
theorem IsWidth.mem_annuli_iff {P : Piece N} (hw : IsWidth γ P.sign e δ)
    (hc : γ.IsSideCopy o₀ P.height P.sign e) {x : M} (hx : x ∈ (𝓡∂ 3).boundary M) :
    x ∈ γ.annuli ↔ |P.sign (e x)| ≤ δ := by
  have hδ := hw.pos
  constructor
  · rintro h
    obtain ⟨i, ⟨z, t⟩, ht, rfl⟩ := mem_iUnion.1 h
    rw [hw.apply_collar i z t ht, abs_mul, abs_of_pos hδ]
    exact mul_le_of_le_one_right hδ.le (abs_le.2 ht)
  intro hle
  by_contra hn
  have hann : IsClosed γ.annuli := by
    refine isClosed_iUnion_of_finite fun i => (IsCompact.image ?_
      (γ.collar i).contMDiff.continuous).isClosed
    rw [show {p : Circle × ℝ | p.2 ∈ Icc (-1 : ℝ) 1} = univ ×ˢ Icc (-1) 1 by ext; simp]
    exact isCompact_univ.prod isCompact_Icc
  -- the function takes all values near its value at the point, on the boundary near the point
  have h0 : P.height (e x) = 0 := hc.image_boundary.subset (mem_image_of_mem e hx)
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℝ) ∞ fun y => (P.height y, P.sign y) :=
    P.isCompactSide.contMDiff.prodMk_space P.contMDiff_sign
  have key : ∀ U : Set M, IsOpen U → x ∈ U →
      ∀ᶠ r in 𝓝 (P.sign (e x)), ∃ y ∈ (𝓡∂ 3).boundary M, y ∈ U ∧ P.sign (e y) = r := by
    intro U hU hxU
    obtain ⟨W, hW, rfl⟩ := hc.isEmbedding.isOpen_iff.1 hU
    have h1 : (fun y => (P.height y, P.sign y)) '' W ∈ 𝓝 (P.height (e x), P.sign (e x)) := by
      rw [← Manifold.map_nhds_eq_of_surjective_mfderiv ((hf (e x)).of_le (by simp))
        (P.transverse _ h0 (hle.trans hw.le_one)) BoundarylessManifold.isInteriorPoint]
      exact Filter.image_mem_map (hW.mem_nhds hxU)
    have h2 : ContinuousAt (fun r : ℝ => (P.height (e x), r)) (P.sign (e x)) := by fun_prop
    filter_upwards [h2.preimage_mem_nhds h1] with r hr
    obtain ⟨y, hy, hyr⟩ := hr
    obtain ⟨hy0, rfl⟩ := Prod.mk.inj hyr
    obtain ⟨y, hyb, rfl⟩ := hc.image_boundary.superset (hy0.trans h0)
    exact ⟨y, hyb, hy, rfl⟩
  rcases hw.cases hc hx with h | h | h
  · obtain ⟨r, ⟨y, hyb, hy, rfl⟩, hr⟩ := ((key _ (hann.union γ.isClosed_rMinus).isOpen_compl
      fun h' => h'.elim hn (γ.disjoint_rPlus_rMinus.le_bot ⟨h.1, ·⟩)).and_frequently
        (frequently_lt_nhds (P.sign (e x)))).exists
    rcases hw.cases hc hyb with h' | h' | h'
    · linarith [h'.2, (abs_le.1 hle).2]
    · exact hy (Or.inr h'.1)
    · exact hy (Or.inl h'.1)
  · obtain ⟨r, ⟨y, hyb, hy, rfl⟩, hr⟩ := ((key _ (hann.union γ.isClosed_rPlus).isOpen_compl
      fun h' => h'.elim hn (γ.disjoint_rPlus_rMinus.le_bot ⟨·, h.1⟩)).and_frequently
        (frequently_gt_nhds (P.sign (e x)))).exists
    rcases hw.cases hc hyb with h' | h' | h'
    · exact hy (Or.inr h'.1)
    · linarith [h'.2, (abs_le.1 hle).1]
    · exact hy (Or.inl h'.1)
  · exact hn h.1

end Published2.Links.Sutured

end
