/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.CompositeIso
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Choices
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.CutEnds
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Same
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.SeamStrips
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.TrimTiles
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.SeamPart

/-!
# Composites whose strips are cut

Every composite of coloured cobordisms has boxes whose strips the surface between both parts cuts in
the middles of the inserted coupons.  These boxes end in the tiles of given frames.

## Main results

* `FurtherTheory.GraphHQFT.ColouredCobordism.Composite.exists_isCut`: these boxes.
-/

open Set CategoryTheory MonoidalCategory TensorCat HQFT RibbonGraphB

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

open FurtherTheorems.GraphHQFT.Thickening

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]

namespace ColouredCobordism

section

variable [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {L M N : ColouredSurface S φ}

/-- The coloured cobordism `P` in other boxes. -/
theorem exists_boxes (P : ColouredCobordism M N) {Γ : RibbonGraph P.space}
    (h : SameStrata P.graph Γ) :
    ∃ (c : _) (s : M.EndIso ⟨P.toXGraph.withBoxes h.support_eq, c⟩ false)
      (t : N.EndIso ⟨P.toXGraph.withBoxes h.support_eq, c⟩ true)
      (f : P.toColouredXGraph.Iso ⟨P.toXGraph.withBoxes h.support_eq, c⟩),
      (∀ w, f.toDiffeomorph w = w) ∧ (∀ r, f.arc r = h.arc r) ∧ (∀ c, f.coupon c = h.coupon c) ∧
        P.CarriesEnds ⟨_, s, t⟩ f.toDiffeomorph
          fun _ _ _ _ τ τ' g => ∃ hr h, g = f.colourIso hr τ τ' h := by
  obtain ⟨⟨⟨G, c⟩, s, t⟩, hQ, f, h₁, h₂, h₃, h₄⟩ := P.exists_withBoxes h
  subst hQ
  exact ⟨c, s, t, f, fun w => eq_of_heq (h₁ w), fun r => eq_of_heq (h₂ r),
    fun r => eq_of_heq (h₃ r), h₄⟩

namespace Composite.Trim

variable {P : ColouredCobordism L M} {R : ColouredCobordism M N} {Q : ColouredCobordism L N}
  {K : P.Composite R Q} (T : K.Trim) (a : M.marks)

/-- The middle line of an inserted coupon has the framing of the old one. -/
theorem sameRay_coupon {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {d : ℝ → Q.space.W}
    (h₀ : Q.graph.rise (.inr (K.junction a).coupon) (1 / 2, t) 0 = d 0)
    (h₁ : SameRay ℝ (velocity (Q.graph.rise (.inr (K.junction a).coupon) (1 / 2, t)))
      (velocity d)) :
    T.whole.graph.rise (.inr (K.junction a).coupon) (1 / 2, t) 0 = d 0 ∧
      SameRay ℝ (velocity (T.whole.graph.rise (.inr (K.junction a).coupon) (1 / 2, t)))
        (velocity d) := by
  have hc : T.whole.graph.rise (.inr (K.junction a).coupon) (1 / 2, t) =
      fun z => (T.box a).coupon (1 / 2, t, z) := by
    rw [← T.coupon_junction]
    rfl
  obtain ⟨h₂, h₃⟩ := (T.box a).coupon_square (1 / 2) (by norm_num) t ht
  rw [(T.box a).place_half] at h₂ h₃
  rw [hc]
  exact ⟨h₂.trans h₀, h₃.symm.trans h₁ fun h =>
    (Q.graph.velocity_rise_ne_zero (.inr (K.junction a).coupon) (a := (1 / 2, t))
      ⟨by norm_num, ht⟩ h).elim⟩

theorem bottom_eq {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 2)) : ∃ t' ∈ Icc (0 : ℝ) 1,
    let c := T.whole.graph.rise (.inr (K.junction a).coupon) (1 / 2, t)
    let d z := K.j₀ (T.left.graph.rise (.inl (P.target.tip a).1) (1 / 2, t') z)
    c 0 = d 0 ∧ SameRay ℝ (velocity c) (velocity d) := by
  obtain ⟨t', ht', h₀, h₁⟩ := (K.junction a).bottom_eq t ht
  obtain ⟨h₂, h₃⟩ := T.sameRay_coupon a ⟨ht.1, ht.2.trans (by norm_num)⟩ h₀ h₁
  exact T.isSeam_left.exists_sameRay ht' h₂ h₃

theorem top_eq {t : ℝ} (ht : t ∈ Icc (1 / 2 : ℝ) 1) : ∃ t' ∈ Icc (0 : ℝ) 1,
    let c := T.whole.graph.rise (.inr (K.junction a).coupon) (1 / 2, t)
    let d z := K.j₁ (T.right.graph.rise (.inl (R.source.tip a).1) (1 / 2, t') z)
    c 0 = d 0 ∧ SameRay ℝ (velocity c) (velocity d) := by
  obtain ⟨t', ht', h₀, h₁⟩ := (K.junction a).top_eq t ht
  obtain ⟨h₂, h₃⟩ := T.sameRay_coupon a ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans ht.1, ht.2⟩ h₀ h₁
  exact T.isSeam_right.exists_sameRay ht' h₂ h₃

/-- The strips are cut. -/
theorem exists_isCut {c₀ c₁ c₂} {s₀ : L.EndIso ⟨T.left, c₀⟩ false} {t₀ : M.EndIso ⟨T.left, c₀⟩ true}
    {s₁ : M.EndIso ⟨T.right, c₁⟩ false} {t₁ : N.EndIso ⟨T.right, c₁⟩ true}
    {s : L.EndIso ⟨T.whole, c₂⟩ false} {t : N.EndIso ⟨T.whole, c₂⟩ true}
    (K₁ : Composite (P := ⟨_, s₀, t₀⟩) (R := ⟨_, s₁, t₁⟩) ⟨_, s, t⟩) (h₀ : K₁.j₀ = K.j₀)
    (h₁ : K₁.j₁ = K.j₁) (h₀' : K₁.part₀.arc = K.part₀.arc) (h₁' : K₁.part₁.arc = K.part₁.arc) :
    ∃ (A : T.left.graph.StripMap) (A' : T.right.graph.StripMap),
      (∀ a, ∀ ζ ∈ Icc (-1 : ℝ) 1, A.map a (1, ζ) = (1, ζ)) ∧
      (∀ a, ∀ ζ ∈ Icc (-1 : ℝ) 1, A'.map a (1, ζ) = (1, ζ)) ∧ K₁.IsCut A A' (.refl _) := by
  obtain ⟨A, hA, hAB⟩ := T.isSeam_left.exists_stripMap
  obtain ⟨A', hA', hAB'⟩ := T.isSeam_right.exists_stripMap
  refine ⟨A, A', hA, hA', fun h p hp => ?_, fun h p hp => ?_⟩
  · exact (congrArg (fun r => (RibbonGraph.StripMap.refl T.whole.graph).point (r, h.2) p)
      (congrFun h₀' h.1)).trans ((hAB h p hp).trans (congrFun h₀ _).symm)
  · exact (congrArg (fun r => (RibbonGraph.StripMap.refl T.whole.graph).point (r, h.2) p)
      (congrFun h₁' h.1)).trans ((hAB' h p hp).trans (congrFun h₁ _).symm)

end Composite.Trim

end

variable [MonoidalPreadditive C] [MonoidalLinear k C] {γ : Grading G C}
  [RightRigidCategory γ.GCentre] {S : BraidedGCrossed k G γ.GCentre}
  {φ : FundamentalGroup.Concat X x ≃* G} {L M N : ColouredSurface S φ} {P : ColouredCobordism L M}
  {R : ColouredCobordism M N} {Q : ColouredCobordism L N}

/-- **The boxes of a composite can be chosen such that its strips are those of both parts**, cut in
the middles of the inserted coupons, and such that they end in the tiles of given frames. -/
theorem Composite.exists_isCut (K : P.Composite R Q) (a : Frame L) (b : Frame M) (c : Frame N) :
    ∃ (P₁ : ColouredCobordism L M) (R₁ : ColouredCobordism M N) (Q₁ : ColouredCobordism L N)
      (K₁ : P₁.Composite R₁ Q₁) (A : P₁.graph.StripMap) (A' : R₁.graph.StripMap)
      (B : Q₁.graph.StripMap), P.Same P₁ ∧ R.Same R₁ ∧ Q.Same Q₁ ∧
        P₁.source.Fits a ∧ P₁.target.Fits b ∧ R₁.source.Fits b ∧ R₁.target.Fits c ∧
        Q₁.source.Fits a ∧ Q₁.target.Fits c ∧
        (∀ m, ∀ ζ ∈ Icc (-1 : ℝ) 1, A.map (P₁.tip m) (1, ζ) = (1, ζ)) ∧
        (∀ m, ∀ ζ ∈ Icc (-1 : ℝ) 1, A'.map (R₁.tip m) (1, ζ) = (1, ζ)) ∧
        (∀ m, ∀ ζ ∈ Icc (-1 : ℝ) 1, B.map (Q₁.tip m) (1, ζ) = (1, ζ)) ∧ K₁.IsCut A A' B := by
  obtain ⟨T⟩ := K.nonempty_trim
  obtain ⟨c₀, s₀, t₀, f, hf, hfa, hfc, hf'⟩ := P.exists_boxes T.isSeam_left.sameStrata
  obtain ⟨c₁, s₁, t₁, r, hr, hra, hrc, hr'⟩ := R.exists_boxes T.isSeam_right.sameStrata
  obtain ⟨c₂, s, t, g, hg, hga, hgc, hg'⟩ := Q.exists_boxes T.narrowing.rebox.sameStrata
  have H₀ := K.part₀.matches_graph T.narrowing T.isSeam_left hf hfa hfc hg hga hgc
  have H₁ := K.part₁.matches_graph T.narrowing T.isSeam_right hr hra hrc hg hga hgc
  let K₁ := K.congr hf' hr' hg' H₀ H₁ (fun a t ht => by rw [hgc, hfa]; exact T.bottom_eq a ht)
    fun a t ht => by rw [hgc, hra]; exact T.top_eq a ht
  obtain ⟨A, A', hA, hA', hK⟩ := T.exists_isCut K₁ rfl rfl
    (funext fun i => (hga _).trans (congrArg K.part₀.arc (f.arc.symm_apply_eq.2 (hfa i).symm)))
    (funext fun i => (hga _).trans (congrArg K.part₁.arc (r.arc.symm_apply_eq.2 (hra i).symm)))
  obtain ⟨T₀, T₁, T₂, h₁, h₂, h₃, h₄, h₅, h₆⟩ := T.exists_fitsTiles
    (fun m => (hf'.1.1 m).trans (hf _))
    (funext fun i => (P.source.tip_eq_map s₀ f.toGraphIso hf'.1.1 i).trans (Prod.ext (hfa _) rfl))
    (fun m => (hf'.2.1 m).trans (hf _))
    (funext fun i => (P.target.tip_eq_map t₀ f.toGraphIso hf'.2.1 i).trans (Prod.ext (hfa _) rfl))
    (fun m => (hr'.1.1 m).trans (hr _))
    (funext fun i => (R.source.tip_eq_map s₁ r.toGraphIso hr'.1.1 i).trans (Prod.ext (hra _) rfl))
    (fun m => (hr'.2.1 m).trans (hr _))
    (funext fun i => (R.target.tip_eq_map t₁ r.toGraphIso hr'.2.1 i).trans (Prod.ext (hra _) rfl))
    (fun m => (hg'.1.1 m).trans (hg _))
    (funext fun i => (Q.source.tip_eq_map s g.toGraphIso hg'.1.1 i).trans (Prod.ext (hga _) rfl))
    (fun m => (hg'.2.1 m).trans (hg _))
    (funext fun i => (Q.target.tip_eq_map t g.toGraphIso hg'.2.1 i).trans (Prod.ext (hga _) rfl))
  obtain ⟨P₁, R₁, Q₁, K₂, A, A', B, hP, hR, hQ, h⟩ := hK.exists_fits (fun m => hA _)
    (fun m => hA' _) (fun _ _ _ => rfl) h₁ h₂ h₃ h₄ h₅ h₆ a b c
  exact ⟨P₁, R₁, Q₁, K₂, A, A', B, .trans ⟨f, hf'⟩ hP, .trans ⟨r, hr'⟩ hR, .trans ⟨g, hg'⟩ hQ, h⟩

end ColouredCobordism

end FurtherTheory.GraphHQFT

end
