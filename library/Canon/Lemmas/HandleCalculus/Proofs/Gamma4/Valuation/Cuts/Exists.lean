/-
Straight balls with admissible levels have values.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Push.Exists
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Star.Existence
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Basic
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Cuts.Circles
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Cuts.Right
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Cuts.Star

/-!
# Existence of values

A straight ball with admissible levels is cut along a circle with an empty disc into two straight
balls with admissible levels and fewer circles, and without circles it is star-like, so it has
a star value. So straight balls with admissible levels have values.

## Main results

* `HandleCalculus.Gamma4.IsStraight.exists_splits`
* `HandleCalculus.Gamma4.exists_isValue`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

open Canon.Alexander (cylinder capBelow cutBox)

variable {A : Finset ℝ} {B B₁ B₂ : Set (ℂ × ℝ)}

/-- The points of the boundary on the levels. -/
def levelPart (A : Finset ℝ) (B : Set (ℂ × ℝ)) : Set (ℂ × ℝ) :=
  frontier B ∩ {p | p.2 ∈ A}

/-- A finite family of connected sets on the levels covering them all. -/
def IsCircleFamily (A : Finset ℝ) (B : Set (ℂ × ℝ)) (F : Finset (Set (ℂ × ℝ))) : Prop :=
  (∀ T ∈ F, IsConnected T ∧ T ⊆ levelPart A B) ∧ levelPart A B ⊆ ⋃₀ ↑F

/-- A straight ball has finitely many circles on the levels. -/
theorem IsStraight.exists_circleFamily (hB : IsBall B) (hs : IsStraight A B) :
    ∃ F, IsCircleFamily A B F := by
  classical
  choose n ψ _ hK using fun a : A => hs.exists_circles hB a.2
  let C : (Σ a : A, Fin (n a)) → Set (ℂ × ℝ) := fun i =>
    (fun x : ℂ => (x, (i.1 : ℝ))) '' (ψ i.1 i.2 '' sphere 0 1)
  refine ⟨Finset.univ.image C, fun T hT => ?_, fun p hp => ?_⟩
  · obtain ⟨⟨a, i⟩, -, rfl⟩ := Finset.mem_image.1 hT
    refine ⟨((isConnected_sphere (by rw [Complex.rank_real_complex]; norm_num) (0 : ℂ)
      zero_le_one).image _ (ψ a i).continuous.continuousOn).image _
      (Continuous.continuousOn (by fun_prop)), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨(hK a).subset (mem_iUnion_of_mem i hx), a.2⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 ((hK ⟨p.2, hp.2⟩).symm.subset (show (p.1, p.2) ∈ _ from hp.1))
    exact ⟨C ⟨⟨p.2, hp.2⟩, i⟩, by simp, p.1, hi, rfl⟩

/-- A straight ball with a point on a level has a cut which splits it. -/
theorem IsStraight.exists_splits (hB : IsBall B) (hs : IsStraight A B)
    (hne : (levelPart A B).Nonempty) : ∃ (c : Cut) (B₁ B₂ : Set (ℂ × ℝ)),
      c.IsAt A ∧ c.Splits B B₁ B₂ := by
  obtain ⟨⟨x, a⟩, hx, ha⟩ := hne
  obtain ⟨n, ψ, hd, hK⟩ := hs.exists_circles hB (a := a) ha
  obtain ⟨i₀, -⟩ := mem_iUnion.1 (hK.symm.subset hx)
  obtain ⟨i, hi⟩ := exists_innermost ψ hd i₀
  obtain ⟨c, κ, hc, -, -, -, hκ, hbox⟩ := hs.exists_cut (a := a) ha (ψ := ψ i)
    (K' := ⋃ (j) (_ : j ≠ i), ψ j '' sphere 0 1)
    (isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun _ =>
      ((isCompact_sphere (0 : ℂ) 1).image (ψ j).continuous).isClosed)
    (disjoint_iUnion₂_left.2 hi) (by rw [← hK]; exact iSup_split_single _ i) one_pos
  obtain ⟨B₁, B₂, hdiv⟩ := Cut.exists_divides hB hκ hbox
  rcases hdiv.splits_or with h | h
  · exact ⟨c, B₁, B₂, hc, h⟩
  · exact ⟨c.flip, B₂, B₁, hc.flip, h⟩

/-- **Cutting removes a circle.** -/
theorem Cut.Divides.exists_circleFamily {c : Cut} (h : c.Divides B B₁ B₂) (hc : c.IsAt A)
    {F : Finset (Set (ℂ × ℝ))} (hF : IsCircleFamily A B F) :
    ∃ F₂, IsCircleFamily A B₂ F₂ ∧ F₂.card < F.card := by
  classical
  obtain ⟨κ, P, Q, hs⟩ := h.exists_sides
  set C := c.map '' cylinder (Icc 0 0) with hC
  have hlev : ∀ q : ℂ × ℝ, |q.2| ≤ 10 → (c.map q).2 ∈ A → q.2 = 0 := fun q hq hA => by
    by_contra hq0
    have hne : (c.map q).2 ≠ c.height := fun e => hq0 (by simpa [c.scale_ne_zero] using e)
    have := hc.2 _ hA hne
    simp only [Cut.map_apply, add_sub_cancel_left, abs_mul] at this
    nlinarith [abs_nonneg c.scale, abs_nonneg q.2]
  have hPA : ∀ p ∈ P, p ∉ C := fun p hp hpC => by
    obtain ⟨q, ⟨h1, h2⟩, rfl⟩ := hpC
    obtain ⟨r, hr, e⟩ : c.map q ∈ c.wall (Icc 2 5) := hs.upper_inter_box.subset
      ⟨hp, q, cylinder_subset_cutBox hs.pos.le
        (Icc_subset_Icc (by norm_num) (by norm_num)) ⟨h1, h2⟩, rfl⟩
    rw [c.map.injective e] at hr
    linarith [hr.2.1, h2.2]
  have hcov : levelPart A B ⊆ (P ∪ Q) ∪ C := fun p hp => by
    rcases hs.frontier_eq.subset hp.1 with (h' | h') | h'
    · exact Or.inl (Or.inl h')
    · obtain ⟨q, hq, rfl⟩ := h'
      have h0 := hlev q (abs_le.2 ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩) hp.2
      exact Or.inr ⟨q, ⟨hq.1, h0.ge, h0.le⟩, rfl⟩
    · exact Or.inl (Or.inr h')
  have hside : ∀ T ∈ F, (T ∩ P).Nonempty → T ⊆ P := fun T hT ⟨p, hpT, hpP⟩ => by
    obtain ⟨hTc, hTsub⟩ := hF.1 T hT
    have hCP : Disjoint P (Q ∪ C) := disjoint_union_right.2 ⟨hs.disjoint, disjoint_left.2 hPA⟩
    refine (Cut.subset_or_subset_of_isClosed hTc.isPreconnected hs.isCompact_upper.isClosed
      (hs.isCompact_lower.isClosed.union ((isCompact_cylinder 0 0).image c.map.continuous).isClosed)
      hCP fun q hq => ?_).resolve_right fun hsub => disjoint_left.1 hCP hpP (hsub hpT)
    rcases hcov (hTsub hq) with (h' | h') | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr h')
  refine ⟨F.filter fun T => (T ∩ P).Nonempty, ⟨fun T hT => ?_, fun p hp => ?_⟩, ?_⟩
  · obtain ⟨hT, hTP⟩ := Finset.mem_filter.1 hT
    exact ⟨(hF.1 T hT).1, fun q hq => ⟨hs.frontier_eq₂ ▸ Or.inl (hside T hT hTP hq),
      ((hF.1 T hT).2 hq).2⟩⟩
  · rcases hs.frontier_eq₂.subset hp.1 with hpP | hpC
    · obtain ⟨T, hT, hpT⟩ := hF.2 ⟨hs.frontier_eq ▸ Or.inl (Or.inl hpP), hp.2⟩
      exact ⟨T, Finset.mem_filter.2 ⟨hT, p, hpT, hpP⟩, hpT⟩
    · exfalso
      obtain ⟨q, hq, rfl⟩ := hpC
      obtain ⟨hz, -⟩ := Canon.Alexander.mem_capBelow_bounds hq
      norm_num at hz
      linarith [hlev q (abs_le.2 ⟨by linarith, by linarith⟩) hp.2, hz.1]
  · have hp₀ : c.map (1, 0) ∈ levelPart A B :=
      ⟨(hs.frontier_inter_box.symm.subset ⟨(1, 0), ⟨by simp, by norm_num⟩, rfl⟩).1,
        by simpa using hc.1⟩
    obtain ⟨T₀, hT₀, hp₀T⟩ := hF.2 hp₀
    exact Finset.card_lt_card (Finset.filter_ssubset.2 ⟨T₀, hT₀, fun hne =>
      hPA _ (hside T₀ hT₀ hne hp₀T) ⟨(1, 0), ⟨by simp, le_rfl, le_rfl⟩, rfl⟩⟩)

/-- **Straight balls with admissible levels have values.** -/
theorem exists_isValue (hB : IsBall B) (hs : IsStraight A B) (hadm : IsAdmissible A B) :
    ∃ φ, IsPositive φ ∧ IsValue A B φ := by
  obtain ⟨F, hF⟩ := hs.exists_circleFamily hB
  induction hn : F.card using Nat.strong_induction_on generalizing B F with
  | _ n ih =>
    by_cases hne : (levelPart A B).Nonempty
    · obtain ⟨c, B₁, B₂, hc, hsp⟩ := hs.exists_splits hB hne
      obtain ⟨hd, -⟩ := Cut.splits_iff.1 hsp
      obtain ⟨F₂, hF₂, hlt₂⟩ := hd.exists_circleFamily hc hF
      obtain ⟨F₁, hF₁, hlt₁⟩ := hd.flip.exists_circleFamily hc.flip hF
      obtain ⟨φ₁, hpos₁, h₁⟩ := ih _ (hn ▸ hlt₁) hd.2.1 (hd.isStraight_left hc hs)
        (hd.isAdmissible_left hc hs hadm) F₁ hF₁ rfl
      obtain ⟨φ₂, hpos₂, h₂⟩ := ih _ (hn ▸ hlt₂) hd.2.2.1 (hd.isStraight_right hc hs)
        (hd.isAdmissible_right hc hs hadm) F₂ hF₂ rfl
      obtain ⟨n₁, hN₁⟩ := isValue_iff.1 h₁
      obtain ⟨n₂, hN₂⟩ := isValue_iff.1 h₂
      obtain ⟨R, hR⟩ := exists_isPush hsp hpos₁ hN₁.image_eq
      refine ⟨φ₂.trans R, hpos₂.trans hR.isPositive,
        .push c hc hsp h₁ h₂ hR ?_ (MarkingEquiv.refl _)⟩
      rw [image_trans, hN₂.image_eq]
      exact hR.image_eq hsp hN₁.image_eq
    · have hA : ∀ a ∈ A, Disjoint (frontier B) (Prod.snd ⁻¹' {a}) := fun a ha =>
        disjoint_left.2 fun p hp (hpa : p.2 = a) => hne ⟨p, hp, show p.2 ∈ A from hpa ▸ ha⟩
      obtain ⟨φ, hpos, hφ⟩ := (isStar_of_disjoint_levels hB hadm hA).exists_isStarValue
      exact ⟨φ, hpos, .star hφ hA⟩

end HandleCalculus.Gamma4

end
