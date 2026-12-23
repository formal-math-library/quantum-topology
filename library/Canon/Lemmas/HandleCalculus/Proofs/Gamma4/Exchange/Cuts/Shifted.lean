/-
Values of the two sides of a cut under a shift exchanging the saddles.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Exchange.Chain.Vertical
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Exchange.Cuts.Sides
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Move
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Unique

/-!
# Shifting the sides of a cut

A shift exchanging the saddles rests near a cut outside the inner heights, so a value is carried
by it if the values of both sides are. The side without the core has no boundary where the shift
moves, so its marking class is kept.

## Main results

* `HandleCalculus.Gamma4.SaddlePair.IsExchangeShift.markingEquiv_trans`
* `HandleCalculus.Gamma4.SaddlePair.IsSlabBall.isValue_trans`
-/

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff

namespace HandleCalculus.Gamma4

open Canon.Alexander (cylinder capAbove cutBox)

variable {X : SaddlePair} {V : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} {A : Finset ℝ} {c : Cut} {a h : ℝ}
  {B B₁ B₂ P Q : Set (ℂ × ℝ)} {κ : ℝ} {φ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}

/-- A value passes through a diffeomorphism fixing the box of a cut, if the values of both sides
do. -/
theorem IsValue.trans_of_sides (hφ : IsValue A B φ) (hs : IsStraight A B) (ha : IsAdmissible A B)
    (hc : c.IsAt A) (hd : c.Sides B B₁ B₂ κ P Q) (K : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ))
    (hK : ∀ w : ℂ × ℝ, |w.2| ≤ 5 → K (c.map w) = c.map w)
    (h₁ : ∀ φ₁, IsValue A B₁ φ₁ → IsValue A (K '' B₁) (φ₁.trans K))
    (h₂ : ∀ φ₂, IsValue A B₂ φ₂ → IsValue A (K '' B₂) (φ₂.trans K)) :
    IsValue A (K '' B) (φ.trans K) := by
  obtain ⟨n, hn⟩ := isValue_iff.1 hφ
  obtain ⟨n₁, n₂, φ₁, φ₂, -, hv₁, hv₂, hg⟩ := hn.exists_isGlue hs ha hc hd.divides
  obtain ⟨m₁, hm₁⟩ := isValue_iff.1 (h₁ φ₁ (isValue_iff.2 ⟨n₁, hv₁⟩))
  obtain ⟨m₂, hm₂⟩ := isValue_iff.1 (h₂ φ₂ (isValue_iff.2 ⟨n₂, hv₂⟩))
  have hcore : ∀ w ∈ Cut.core κ, K (c.map w) = c.map w := fun w hw =>
    hK w ((abs_le.2 hw.2).trans (by norm_num))
  have hbox : frontier (K '' B) ∩ c.box κ = c.wall (Icc (-5) 5) := by
    have hfix : ∀ q ∈ c.box κ, K q = q := by
      rintro _ ⟨w, hw, rfl⟩
      exact hK w (abs_le.2 hw.2)
    rw [← hd.frontier_inter_box, show frontier (K '' B) = K '' frontier B from
      (K.toHomeomorph.image_frontier B).symm]
    refine Set.ext fun q => ⟨fun ⟨⟨x, hx, e⟩, hq⟩ => ?_, fun ⟨hq, hqb⟩ =>
      ⟨⟨q, hq, hfix q hqb⟩, hqb⟩⟩
    rw [K.injective (e.trans (hfix q hq).symm)] at hx
    exact ⟨hx, hq⟩
  exact isValue_iff.2 ⟨_, (hg.map K hd.pos hcore).isValueN hc
    (hd.map K hd.pos hcore hbox).divides hm₁ hm₂⟩

namespace SaddlePair

/-- A ball without boundary where the shift moves keeps its marking class. -/
theorem IsExchangeShift.markingEquiv_trans (hV : X.IsExchangeShift V) (hB : IsBall B)
    (hoff : ∀ i, ∀ p : ℂ × ℝ, p.1 ∈ X.chart i '' ball 0 2 → |X.relHeight p| < 14 / 5 →
      p ∉ frontier B) (hφ : φ '' unitBall = B) :
    MarkingEquiv φ (φ.trans (V 1)) ∧ V 1 '' B = B := by
  set S : Set ℝ := {z | |(z - X.level) / X.unit| < 14 / 5}
  set R : Set (ℂ × ℝ) := {p | ∀ i, p.1 ∉ X.chart i '' ball 0 2}
  have hS : S.OrdConnected := ⟨fun x hx y hy z hz => by
    simp only [S, mem_ofPred_eq, abs_div, div_lt_iff₀ (abs_pos.2 X.unit_ne_zero), abs_lt] at hx hy ⊢
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩⟩
  have hconst : IsConstantOn B (Prod.snd ⁻¹' S \ R) := fun v z z' hs => by
    rcases hB.subset_interior_or_compl (Y := (fun u => (v, u)) '' uIcc z z')
      (isPreconnected_uIcc.image _ (by fun_prop)) (disjoint_left.2 fun p hp hpf => by
        obtain ⟨u, hu, rfl⟩ := hp
        obtain ⟨hu', hR⟩ := hs u hu
        simp only [R, mem_ofPred_eq, not_forall, not_not] at hR
        obtain ⟨i, hi⟩ := hR
        exact hoff i _ hi hu' hpf) with hin | hout
    · exact iff_of_true (interior_subset (hin (mem_image_of_mem _ left_mem_uIcc)))
        (interior_subset (hin (mem_image_of_mem _ right_mem_uIcc)))
    · exact iff_of_false (hout (mem_image_of_mem _ left_mem_uIcc))
        (hout (mem_image_of_mem _ right_mem_uIcc))
  have hout : ∀ p : ℂ × ℝ, p.2 ∉ S → V 1 p = p := fun p hp =>
    hV.eq_self 1 p (.inr (not_lt.1 hp))
  have hR : ∀ p ∈ R, V 1 p = p := fun p hp => hV.eq_self 1 p (.inl hp)
  have hvert : IsVertical (V 1) := ⟨hV.fst_eq 1, hV.strictMono 1⟩
  exact ⟨hconst.markingEquiv_trans hφ hS hvert hout hR, hconst.image_eq hS hvert hout hR⟩

/-- **The side without the core**: a value passes through the shift if it does on the side of
the core. -/
theorem IsSlabBall.isValue_trans (hB : X.IsSlabBall h (3 / 2) (-(3 / 2)) B) (hh : 14 / 5 ≤ h)
    (hV : X.IsExchangeShift V) (hφ : IsValue A B φ) (hst : IsStraight A B)
    (hadm : IsAdmissible A B) (hc : c.IsAt A) (hat : X.IsCutAt c a) (ha : 29 / 10 ≤ |a|)
    (hs : c.Sides B B₁ B₂ κ P Q) (hcore : X.core ⊆ P) {ψ : ℂ ≃ₘ[ℝ] ℂ} (hL : X.IsLoop ψ)
    (h₂ : ∀ φ₂, IsValue A B₂ φ₂ → IsValue A (V 1 '' B₂) (φ₂.trans (V 1))) :
    IsValue A (V 1 '' B) (φ.trans (V 1)) := by
  refine hφ.trans_of_sides hst hadm hc hs (V 1) (fun w hw => hV.eq_self 1 _ (.inr ?_))
    (fun φ₁ h₁ => ?_) h₂
  · linarith [hat.le_abs_relHeight hw]
  obtain ⟨n, hn⟩ := isValue_iff.1 h₁
  suffices hoff : ∀ i, ∀ p : ℂ × ℝ, p.1 ∈ X.chart i '' ball 0 2 → |X.relHeight p| < 14 / 5 →
      p ∉ frontier B₁ by
    obtain ⟨he, hi⟩ := hV.markingEquiv_trans hs.isBall₁ hoff hn.image_eq
    rw [hi]
    exact h₁.congr he
  intro i p hv hp hpf
  rcases (hs.frontier_eq₁ ▸ hpf : p ∈ Q ∪ c.map '' capAbove (-2)) with hQ | hcap
  · refine disjoint_left.1 hs.disjoint ?_ hQ
    have hpB : p ∈ frontier B := hs.frontier_eq ▸ .inr hQ
    exact hB.mem_upper_of_core (by linarith) hat ha hs hcore hL (hp.trans_le hh)
      ((hB.mem_frontier_iff (hp.trans_le hh)).1 hpB)
      (.inl (.inr (mem_iUnion.2 ⟨i, image_mono ball_subset_closedBall hv⟩))) (.inr hp.le)
  · obtain ⟨w, hw, rfl⟩ := hcap
    obtain ⟨hb, -⟩ := Canon.Alexander.mem_capAbove_bounds hw
    have hw2 : |w.2| ≤ 5 := abs_le.2 ⟨by linarith [hb.1], by linarith [hb.2]⟩
    linarith [hat.le_abs_relHeight hw2]

end SaddlePair

end HandleCalculus.Gamma4

end
