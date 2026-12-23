/-
Comparison of a side with a generic one.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Proofs.BasedSides.Composites

/-!
# Comparison with a generic side

An ordered function with a low core inside and a high core outside its level, both through the
basepoint, is compared with a second one which is in general position to it: some side has the
low and the high cores of both, and steps off the cores of the one lead to it, steps off those of
the other from it. When the loops off a parallel copy of a side are trivial, the resulting
isomorphism is natural for the steps off a high core.

## Main definitions and results

* `FurtherTheory.FloerNaturality.IsCored`: ordered functions with cores;
* `FurtherTheory.FloerNaturality.SideFunctor.IsPotential`: the comparisons;
* `FurtherTheory.FloerNaturality.SideFunctor.exists_isPotential`: existence;
* `FurtherTheory.FloerNaturality.SideFunctor.IsPotential.trans_eq`: naturality.
-/

noncomputable section

open CategoryTheory Set Filter Function FloerAnalysis
open scoped Manifold ContDiff Topology

universe u v

namespace FurtherTheory.FloerNaturality

open Canon HandleCalculus

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The ordered function `f` has cuts `a` and `b` of its field which touch its level in `w` from
below and from above. -/
structure IsCored {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
    (f : M → ℝ) (Z : M → E3) (a b : M → ℝ) (w : M) : Prop where
  ordered : IsOrdered f Z
  low : IsSplitting f Z a
  high : IsSplitting f Z b
  apply_eq : f w = 0
  low_apply : a w = 0
  high_apply : b w = 0
  neg_of_low : ∀ x, a x ≤ 0 → x ≠ w → f x < 0
  pos_of_high : ∀ x, 0 ≤ b x → x ≠ w → 0 < f x

/-- The part below the lower cut and the part above the upper one. -/
def cores {M : Type*} (a b : M → ℝ) : Set M := {x | a x ≤ 0} ∪ {x | 0 ≤ b x}

namespace IsCored

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {f f' g a b a' b' : M → ℝ} {Z Z' : M → E3} {w : M}

/-- The part below the lower cut is a low core. -/
theorem isLowCore (h : IsCored f Z a b w) : IsLowCore f Z {x | a x = 0} {x | a x ≤ 0} w :=
  isLowCore_of_cut h.ordered.morse h.low.pseudoGradient h.low.cut h.low_apply
    (fun x hx hxw => (h.neg_of_low x hx hxw).trans_eq h.apply_eq.symm) fun p hp h0 =>
      (h.low.neg_iff p hp).1 h0

/-- The part above the upper cut is a high core. -/
theorem isHighCore (h : IsCored f Z a b w) : IsHighCore f Z {x | b x = 0} {x | 0 ≤ b x} w :=
  isHighCore_of_cut h.ordered.morse h.high.pseudoGradient h.high.cut h.high_apply
    (fun x hx hxw => h.apply_eq.trans_lt (h.pos_of_high x hx hxw)) fun p hp h0 hl =>
      h0.asymm ((h.high.neg_iff p hp).2 hl)

/-- The field is smooth. -/
theorem contMDiff_field (h : IsCored f Z a b w) :
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, Z x⟩ : TangentBundle (𝓡 3) M) :=
  h.low.pseudoGradient.contMDiff_field

/-- The sublevel is a side between the cores, for every function with their germ. -/
theorem isSideOfGerm (h : IsCored f Z a b w) (hg : ∀ x ∈ cores a b, g =ᶠ[𝓝 x] f) :
    IsSideOfGerm g {x | a x ≤ 0} {x | 0 ≤ b x} w {x | f x < 0} :=
  ⟨f, h.ordered.morse, fun x hx => (hg x hx).symm,
    ⟨_, f, h.ordered.splitting, rfl⟩, fun x hx hxw => h.neg_of_low x hx hxw,
    fun x hx hxw hc => (h.pos_of_high x hx hxw).not_ge
      (closure_minimal (fun y (hy : f y < 0) => hy.le)
        (isClosed_le h.ordered.morse.1.continuous continuous_const) hc),
    Eventually.of_forall fun x => by rw [h.apply_eq]; exact Iff.rfl⟩

/-- The cores are closed. -/
theorem isClosed_cores (h : IsCored f Z a b w) : IsClosed (cores a b) :=
  h.isLowCore.isClosed.union h.isHighCore.isClosed

/-- The level of a cut lies in the cores. -/
theorem seam_subset (h : IsCored f Z a b w) : {x | a x = 0} ⊆ cores a b ∧ {x | b x = 0} ⊆ cores a b :=
  ⟨h.isLowCore.seam_subset.trans subset_union_left, h.isHighCore.seam_subset.trans subset_union_right⟩

end IsCored

/-- A side in a frame is one in every smaller frame, for every function with the germ. -/
theorem IsSideOfGerm.mono {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M]
    [IsManifold (𝓡 3) ∞ M] {g g' : M → ℝ} {A A' B B' U : Set M} {w : M}
    (h : IsSideOfGerm g A B w U) (hA : A' ⊆ A) (hB : B' ⊆ B) (hg : ∀ x ∈ A' ∪ B', g' =ᶠ[𝓝 x] g) :
    IsSideOfGerm g' A' B' w U := by
  obtain ⟨f, hf, hfg, h1, h2, h3, h4⟩ := h
  exact ⟨f, hf, fun x hx => (hfg x (union_subset_union hA hB hx)).trans (hg x hx).symm, h1,
    fun x hx => h2 x (hA hx), fun x hx => h3 x (hB hx), h4⟩

namespace SideFunctor

variable {X : BasedThreeManifold} {C : Type u} [Category.{v} C] {S : SideFunctor X C}
  {f₀ a₀ b₀ f a b f' a' b' f₂ : X.carrier → ℝ} {Z₀ Z Z' Z₂ : X.carrier → E3} {Y U U' : BasedSide X}

variable (S) in
/-- The isomorphism is a composite of steps off the cores through sides between them. -/
def IsCompositeOffCores (f a b : X.carrier → ℝ) (c : S.obj Y ≅ S.obj U) : Prop :=
  S.IsCompositeOff (fun W => IsSideOfGerm f {x | a x ≤ 0} {x | 0 ≤ b x} X.basepoint W.carrier)
    (cores a b) c

variable (S) in
/-- The isomorphism `c` leads by steps off the first cores to a side with all four cores, and from
there by steps off the second ones. -/
def IsPotential (f₀ a₀ b₀ f a b : X.carrier → ℝ) (c : S.obj Y ≅ S.obj U) : Prop :=
  ∃ (g : X.carrier → ℝ) (V : BasedSide X) (p : S.obj Y ≅ S.obj V) (q : S.obj V ≅ S.obj U),
    (∀ x ∈ cores a₀ b₀, g =ᶠ[𝓝 x] f₀) ∧ (∀ x ∈ cores a b, g =ᶠ[𝓝 x] f) ∧
    IsSideOfGerm g ({x | a₀ x ≤ 0} ∪ {x | a x ≤ 0}) ({x | 0 ≤ b₀ x} ∪ {x | 0 ≤ b x}) X.basepoint
      V.carrier ∧
    S.IsCompositeOffCores f₀ a₀ b₀ p ∧ S.IsCompositeOffCores f a b q ∧ c = p ≪≫ q

/-- **Comparisons exist** when the functions and fields agree near the common points of the
cores. -/
theorem exists_isPotential (h₀ : IsCored f₀ Z₀ a₀ b₀ X.basepoint) (h : IsCored f Z a b X.basepoint)
    (hY : Y.carrier = {x | f₀ x < 0}) (hU : U.carrier = {x | f x < 0})
    (hpos : ∀ x ∈ cores a₀ b₀, x ∈ cores a b → f₀ =ᶠ[𝓝 x] f ∧ Z₀ =ᶠ[𝓝 x] Z) :
    ∃ c : S.obj Y ≅ S.obj U, S.IsPotential f₀ a₀ b₀ f a b c := by
  obtain ⟨g, W, hg, hW, hgf₀, hgf⟩ := exists_common_germ h₀.isClosed_cores h.isClosed_cores
    h₀.ordered.morse.1 h.ordered.morse.1 h₀.contMDiff_field h.contMDiff_field hpos
  have hA₀ := h₀.isLowCore.congr (fun x hx => (hgf₀ x (.inl hx)).1)
    fun x hx => (hgf₀ x (h₀.seam_subset.1 hx)).2
  have hB₀ := h₀.isHighCore.congr (fun x hx => (hgf₀ x (.inr hx)).1)
    fun x hx => (hgf₀ x (h₀.seam_subset.2 hx)).2
  have hA := h.isLowCore.congr (fun x hx => (hgf x (.inl hx)).1)
    fun x hx => (hgf x (h.seam_subset.1 hx)).2
  have hB := h.isHighCore.congr (fun x hx => (hgf x (.inr hx)).1)
    fun x hx => (hgf x (h.seam_subset.2 hx)).2
  have hF := (hA₀.union hA).isFrame (hB₀.union hB) hW
  obtain ⟨V, hV⟩ := hF.exists_isSideOfGerm hg
  obtain ⟨V, rfl⟩ := hV.exists_basedSide hF
  obtain ⟨p, hp⟩ := (hA₀.isFrame hB₀ hW).exists_isCompositeOff S (U := Y) (V := V)
    (hY ▸ h₀.isSideOfGerm fun x hx => (hgf₀ x hx).1)
    (hV.mono subset_union_left subset_union_left fun _ _ => .rfl)
  obtain ⟨q, hq⟩ := (hA.isFrame hB hW).exists_isCompositeOff S (U := V) (V := U)
    (hV.mono subset_union_right subset_union_right fun _ _ => .rfl)
    (hU ▸ h.isSideOfGerm fun x hx => (hgf x hx).1)
  exact ⟨p ≪≫ q, g, V, p, q, fun x hx => (hgf₀ x hx).1, fun x hx => (hgf x hx).1, hV,
    hp.mono (fun W hW => hW.mono subset_rfl subset_rfl fun x hx => (hgf₀ x hx).1.symm) subset_rfl,
    hq.mono (fun W hW => hW.mono subset_rfl subset_rfl fun x hx => (hgf x hx).1.symm) subset_rfl, rfl⟩

/-- **Comparisons are natural** for the steps off the high core of the first side. -/
theorem IsPotential.trans_eq (hS : S.IsSimpleOffParallels)
    (h₀ : IsCored f₀ Z₀ a₀ b₀ X.basepoint) (h : IsCored f Z a b X.basepoint)
    (h' : IsCored f' Z' a' b' X.basepoint) (hY : Y.carrier = {x | f₀ x < 0})
    (hU : U.carrier = {x | f x < 0}) (hU' : U'.carrier = {x | f' x < 0})
    (hpos : ∀ x ∈ cores a₀ b₀, x ∈ cores a b → f₀ =ᶠ[𝓝 x] f ∧ Z₀ =ᶠ[𝓝 x] Z)
    (hpos' : ∀ x ∈ cores a₀ b₀, x ∈ cores a' b' → f₀ =ᶠ[𝓝 x] f' ∧ Z₀ =ᶠ[𝓝 x] Z')
    {φ : S.obj U ≅ S.obj U'} (hφ : S.IsCompositeOff (BasedSide.IsBelow f {x | 0 ≤ b x})
      {x | 0 ≤ b x} φ) (h₂ : IsOrdered f₂ Z₂)
    (hf₂ : ∀ x, f₂ x < 0 ↔ f' x < 0) (hf₂f : ∀ x, 0 ≤ b x → f₂ =ᶠ[𝓝 x] f)
    {c : S.obj Y ≅ S.obj U} {c' : S.obj Y ≅ S.obj U'} (hc : S.IsPotential f₀ a₀ b₀ f a b c)
    (hc' : S.IsPotential f₀ a₀ b₀ f' a' b' c') : c ≪≫ φ = c' := by
  obtain ⟨g₁, V₁, p₁, q₁, h1₀, h1, hV₁, hp₁, hq₁, rfl⟩ := hc
  obtain ⟨g₃, V₃, p₃, q₃, h3₀, h3, hV₃, hp₃, hq₃, rfl⟩ := hc'
  have hw₀ : X.basepoint ∈ cores a₀ b₀ := .inl h₀.low_apply.le
  have hwf := hpos _ hw₀ (.inl h.low_apply.le)
  have hwf' := hpos' _ hw₀ (.inl h'.low_apply.le)
  -- the germ of the second function inside and of the first one outside
  obtain ⟨g, W, hg, hW, hgf', hgf⟩ := exists_common_germ h'.isLowCore.isClosed h.isHighCore.isClosed
    h'.ordered.morse.1 h.ordered.morse.1 h'.contMDiff_field h.contMDiff_field fun x hx hx' => by
      by_cases hxw : x = X.basepoint
      · exact hxw ▸ ⟨hwf'.1.symm.trans hwf.1, hwf'.2.symm.trans hwf.2⟩
      · have h1 := (hf₂ x).2 (h'.neg_of_low x hx hxw)
        rw [(hf₂f x hx').eq_of_nhds] at h1
        exact (h1.asymm (h.pos_of_high x hx' hxw)).elim
  obtain ⟨g₂, W₂, hg₂, hW₂, h2₀, h2⟩ := exists_common_germ h₀.isClosed_cores
    (h'.isLowCore.isClosed.union h.isHighCore.isClosed) h₀.ordered.morse.1 hg h₀.contMDiff_field hW
    fun x hx hx' => hx'.elim
      (fun hx' => ⟨(hpos' x hx (.inl hx')).1.trans (hgf' x hx').1.symm,
        (hpos' x hx (.inl hx')).2.trans (hgf' x hx').2.symm⟩)
      fun hx' => ⟨(hpos x hx (.inr hx')).1.trans (hgf x hx').1.symm,
        (hpos x hx (.inr hx')).2.trans (hgf x hx').2.symm⟩
  have h2A : ∀ x, a' x ≤ 0 → g₂ =ᶠ[𝓝 x] f' ∧ W₂ =ᶠ[𝓝 x] Z' := fun x hx =>
    ⟨(h2 x (.inl hx)).1.trans (hgf' x hx).1, (h2 x (.inl hx)).2.trans (hgf' x hx).2⟩
  have h2B : ∀ x, 0 ≤ b x → g₂ =ᶠ[𝓝 x] f ∧ W₂ =ᶠ[𝓝 x] Z := fun x hx =>
    ⟨(h2 x (.inr hx)).1.trans (hgf x hx).1, (h2 x (.inr hx)).2.trans (hgf x hx).2⟩
  have hA₀ := h₀.isLowCore.congr (fun x hx => (h2₀ x (.inl hx)).1)
    fun x hx => (h2₀ x (h₀.seam_subset.1 hx)).2
  have hB₀ := h₀.isHighCore.congr (fun x hx => (h2₀ x (.inr hx)).1)
    fun x hx => (h2₀ x (h₀.seam_subset.2 hx)).2
  have hA := h'.isLowCore.congr (fun x hx => (h2A x hx).1)
    fun x hx => (h2A x (h'.isLowCore.seam_subset hx)).2
  have hB := h.isHighCore.congr (fun x hx => (h2B x hx).1)
    fun x hx => (h2B x (h.isHighCore.seam_subset hx)).2
  have hF := (hA₀.union hA).isFrame (hB₀.union hB) hW₂
  obtain ⟨V₂, hV₂⟩ := hF.exists_isSideOfGerm hg₂
  obtain ⟨V₂, rfl⟩ := hV₂.exists_basedSide hF
  -- the second side between the cores of this germ
  have hUg : IsSideOfGerm g₂ {x | a' x ≤ 0} {x | 0 ≤ b x} X.basepoint U'.carrier := by
    obtain ⟨F, hF, hFA, hFB, hFU⟩ := h'.ordered.exists_inside_outside h₂ (fun x => (hf₂ x).symm)
      (w := X.basepoint) (hwf'.1.symm.trans (hwf.1.trans (hf₂f _ h.high_apply.ge).symm))
      h'.isLowCore.isClosed h.isHighCore.isClosed (fun x hx => h'.neg_of_low x hx)
      fun x hx hxw => by rw [(hf₂f x hx).eq_of_nhds]; exact h.pos_of_high x hx hxw
    have hFw := hFA _ h'.low_apply.le
    refine ⟨F, hF, fun x hx => hx.elim (fun hx => (hFA x hx).trans (h2A x hx).1.symm)
      fun hx => (hFB x hx).trans ((hf₂f x hx).trans (h2B x hx).1.symm), hU' ▸ hFU,
      fun x hx hxw => hU' ▸ h'.neg_of_low x hx hxw, fun x hx hxw hc => ?_, ?_⟩
    · have h1 : f₂ x ≤ 0 := closure_minimal (fun y hy => ((hf₂ y).2 (hU'.subset hy)).le)
        (isClosed_le h₂.morse.1.continuous continuous_const) hc
      rw [(hf₂f x hx).eq_of_nhds] at h1
      exact h1.not_gt (h.pos_of_high x hx hxw)
    · filter_upwards [hFw] with x hx
      rw [hx, hFw.eq_of_nhds, h'.apply_eq, hU']
      exact Iff.rfl
  obtain ⟨r, hr⟩ := (hA₀.isFrame (hB₀.union hB) hW₂).exists_isCompositeOff S (U := V₁) (V := V₂)
    (hV₁.mono subset_union_left subset_rfl fun x hx => by
      rcases hx with hx | hx | hx
      · exact (h2₀ x (.inl hx)).1.trans (h1₀ x (.inl hx)).symm
      · exact (h2₀ x (.inr hx)).1.trans (h1₀ x (.inr hx)).symm
      · exact (h2B x hx).1.trans (h1 x (.inr hx)).symm)
    (hV₂.mono subset_union_left subset_rfl fun _ _ => .rfl)
  obtain ⟨r', hr'⟩ := ((hA₀.union hA).isFrame hB₀ hW₂).exists_isCompositeOff S (U := V₂) (V := V₃)
    (hV₂.mono subset_rfl subset_union_left fun _ _ => .rfl)
    (hV₃.mono subset_rfl subset_union_left fun x hx => by
      rcases hx with (hx | hx) | hx
      · exact (h2₀ x (.inl hx)).1.trans (h3₀ x (.inl hx)).symm
      · exact (h2A x hx).1.trans (h3 x (.inl hx)).symm
      · exact (h2₀ x (.inr hx)).1.trans (h3₀ x (.inr hx)).symm)
  obtain ⟨q, hq⟩ := (hA.isFrame hB hW₂).exists_isCompositeOff S (U := V₂) (V := U')
    (hV₂.mono subset_union_right subset_union_right fun _ _ => .rfl) hUg
  -- the three loops
  have hsB := hS.high h.ordered.morse h.high h.ordered.splitting h.high_apply h.apply_eq
    (fun x hxw hx => not_le.1 fun hb => hx.not_gt (h.pos_of_high x hb hxw)) hU
  have hsA := hS.low h'.ordered.morse h'.low h'.ordered.splitting h'.low_apply h'.apply_eq
    (fun x hxw hx => h'.neg_of_low x hx hxw) hU'
  have hsY := hS.low h₀.ordered.morse h₀.low h₀.ordered.splitting h₀.low_apply h₀.apply_eq
    (fun x hxw hx => h₀.neg_of_low x hx hxw) hY
  have e1 : q₁ ≪≫ φ = r ≪≫ q := by
    have hq₁B := hq₁.mono (fun W hW => hW.isBelow subset_rfl fun _ _ => .rfl)
      (subset_union_right : {x | 0 ≤ b x} ⊆ cores a b)
    exact (hsB.of_composite hq₁B.symm).unique (hq₁B.trans hφ)
      ((hr.mono (fun W hW => hW.isBelow subset_union_right fun x hx => (h2B x hx).1)
        (subset_union_right.trans subset_union_right)).trans
        (hq.mono (fun W hW => hW.isBelow subset_rfl fun x hx => (h2B x hx).1) subset_union_right))
  have e2 : q = r' ≪≫ q₃ := by
    have hqA := hq.mono (fun W hW => hW.isAbove subset_rfl fun x hx => (h2A x hx).1)
      (subset_union_left : {x | a' x ≤ 0} ⊆ _)
    exact (hsA.of_composite hqA.symm).unique hqA
      ((hr'.mono (fun W hW => hW.isAbove subset_union_right fun x hx => (h2A x hx).1)
        (subset_union_right.trans subset_union_left)).trans
        (hq₃.mono (fun W hW => hW.isAbove subset_rfl fun _ _ => .rfl) subset_union_left))
  have e3 : (p₁ ≪≫ r) ≪≫ r' = p₃ := hsY.unique
    (((hp₁.mono (fun W hW => hW.isAbove subset_rfl fun _ _ => .rfl) subset_union_left).trans
      (hr.mono (fun W hW => hW.isAbove subset_rfl fun x hx => (h2₀ x (.inl hx)).1)
        subset_union_left)).trans
      (hr'.mono (fun W hW => hW.isAbove subset_union_left fun x hx => (h2₀ x (.inl hx)).1)
        (subset_union_left.trans subset_union_left)))
    (hp₃.mono (fun W hW => hW.isAbove subset_rfl fun _ _ => .rfl) subset_union_left)
  rw [Iso.trans_assoc, e1, e2, ← e3]
  simp only [Iso.trans_assoc]

end SideFunctor

end FurtherTheory.FloerNaturality

end
