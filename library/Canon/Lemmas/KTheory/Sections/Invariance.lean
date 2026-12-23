/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.InnerRestrict
import Canon.Lemmas.KTheory.Sections.MapsAlong

/-!
# The classes of a twisting are invariant under its group

Pull-back along the translation by an element of the group is the identity of the suspended
groups.  So, for a map from a smaller group and space, a translation that lies over the
translation by an element moves the restriction of a class to one part to its restriction to the
other.

## Main results

* `KTheory.CompactOperatorBundle.isBundleMapAlong_smul`: the translations.
* `KTheory.CompactOperatorBundle.IsBundleMapAlong.pullK_pullK_eq`: restricted classes are
  invariant.
-/

open Topology
open scoped ZeroAtInfty
open ZeroAtInftyContinuousMap

noncomputable section

namespace KTheory.CompactOperatorBundle.IsBundleMapAlong

variable {G K X X' H P P' : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace X'] [MulAction K X'] [ContinuousSMul K X']
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace P'] [MulAction K P']
  {τ : CompactOperatorBundle G X H P} {τ' : CompactOperatorBundle K X' H P'}

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- The translation by an element of the group is a map along conjugation. -/
theorem _root_.KTheory.CompactOperatorBundle.isBundleMapAlong_smul
    (τ : CompactOperatorBundle G X H P) {g : G} {φ : G →* G} (hφg : ∀ h, φ h = g * h * g⁻¹) :
    IsBundleMapAlong φ τ τ (g • ·) (g • ·) :=
  ⟨τ.continuous_smul.comp (continuous_const.prodMk continuous_id), τ.proj_smul g,
    τ.smul_act g, fun k p => by rw [smul_smul, hφg, smul_smul, inv_mul_cancel_right]⟩

/-- Restriction to a smaller part after a pull-back is the pull-back to that part. -/
theorem pullK_id_pullK {φ : K →* G} {f : X' → X} {F : P' → P}
    (hb : IsBundleMapAlong φ τ' τ f F) (hφ : Continuous φ) {S : SubMulAction G X}
    {S' S'' : SubMulAction K X'} (h : Set.MapsTo f S' S) (hp : IsProperMap (h.restrict f S' S))
    (h' : (S'' : Set X') ⊆ S') (hp' : IsProperMap (Set.inclusion h'))
    (h'' : Set.MapsTo f S'' S) (hp'' : IsProperMap (h''.restrict f S'' S)) (j : ℕ)
    (x : τ.PartK S j) :
    τ'.isBundleMap_id.pullK (show Set.MapsTo id (S'' : Set X') S' from h') hp' j
        (hb.pullK hφ h hp j x) =
      hb.pullK hφ h'' hp'' j x := by
  refine (congrArg (τ'.isBundleMap_id.pullK _ _ j) (hb.pullK_apply hφ h hp j x)).trans
    (Eq.trans ?_ (hb.pullK_apply hφ h'' hp'' j x).symm)
  exact (AlgAction.k0Map_k0Map _ _ _).trans
    (AlgAction.k0Map_congr _ _ (fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl) _)

/-- **Translation by an element of the group acts trivially on the suspended groups.** -/
private theorem pullK_smul_eq {g : G} {φ : G →* G} (hφg : ∀ h, φ h = g * h * g⁻¹) {fg : X → X}
    {Fg : P → P} (hb : IsBundleMapAlong φ τ τ fg Fg) (hF : ∀ p, Fg p = g • p)
    (hφ : Continuous φ) {S : SubMulAction G X} (h : Set.MapsTo fg S S)
    (hp : IsProperMap (h.restrict fg S S)) (j : ℕ) (x : τ.PartK S j) :
    hb.pullK hφ h hp j x = x := by
  refine (hb.pullK_apply hφ h hp j x).trans (AlgAction.k0Map_k0Restrict_conj
    ((τ.restrict S).sectionsAction.zeroAtInfty (EuclideanSpace ℝ (Fin j))) hφg hφ _
    (fun s => ZeroAtInftyContinuousMap.ext fun y => Sections.ext fun p => ?_) x)
  show s y ⟨Fg p.1, _⟩ = s y ((g⁻¹)⁻¹ • p)
  exact congrArg (s y) (Subtype.ext (by rw [inv_inv]; exact hF p.1))

/-- **Restricted classes are invariant**: when a translation of the base of the smaller twisting
lies over the translation by `g` of the larger one and maps a part to another, it moves the
restrictions of all classes to those on the first part. -/
theorem pullK_pullK_eq {ι : K →* G} {f : X' → X} {F : P' → P}
    (hb : IsBundleMapAlong ι τ' τ f F) (hι : Continuous ι) {ψ : K →* K} {f' : X' → X'}
    {F' : P' → P'} (hb' : IsBundleMapAlong ψ τ' τ' f' F') (hψ : Continuous ψ) {g : G}
    {φ : G →* G} (hφg : ∀ h, φ h = g * h * g⁻¹) (hφ : Continuous φ) {fg : X → X} {Fg : P → P}
    (hbg : IsBundleMapAlong φ τ τ fg Fg) (hFg : ∀ p, Fg p = g • p)
    (hcomm : ι.comp ψ = φ.comp ι) (hff : f ∘ f' = fg ∘ f) (hFF : F ∘ F' = Fg ∘ F)
    {S : SubMulAction G X} {S' S'' : SubMulAction K X'} (h : Set.MapsTo f S' S)
    (hp : IsProperMap (h.restrict f S' S)) (h'' : Set.MapsTo f S'' S)
    (hp'' : IsProperMap (h''.restrict f S'' S)) (h' : Set.MapsTo f' S'' S')
    (hp' : IsProperMap (h'.restrict f' S'' S')) (hg : Set.MapsTo fg S S)
    (hpg : IsProperMap (hg.restrict fg S S)) (j : ℕ) (x : τ.PartK S j) :
    hb'.pullK hψ h' hp' j (hb.pullK hι h hp j x) = hb.pullK hι h'' hp'' j x := by
  have hp₁ : IsProperMap ((h.comp h').restrict (f ∘ f') S'' S) := hp.comp hp'
  have hp₂ : IsProperMap ((hg.comp h'').restrict (fg ∘ f) S'' S) := hpg.comp hp''
  have key : ∀ {χ₁ χ₂ : K →* G} (_ : χ₁ = χ₂) {f₁ f₂ : X' → X} (_ : f₁ = f₂) {F₁ F₂ : P' → P}
      (_ : F₁ = F₂) (hb₁ : IsBundleMapAlong χ₁ τ' τ f₁ F₁) (hb₂ : IsBundleMapAlong χ₂ τ' τ f₂ F₂)
      (hc₁ : Continuous χ₁) (hc₂ : Continuous χ₂) (h₁ : Set.MapsTo f₁ S'' S)
      (h₂ : Set.MapsTo f₂ S'' S) (hq₁ : IsProperMap (h₁.restrict f₁ S'' S))
      (hq₂ : IsProperMap (h₂.restrict f₂ S'' S)),
      hb₁.pullK hc₁ h₁ hq₁ j x = hb₂.pullK hc₂ h₂ hq₂ j x := by
    intro χ₁ χ₂ e₁ f₁ f₂ e₂ F₁ F₂ e₃ hb₁ hb₂ hc₁ hc₂ h₁ h₂ hq₁ hq₂
    subst e₁ e₂ e₃
    rfl
  refine (hb.pullK_pullK hb' hι hψ h hp h' hp' hp₁ j x).trans ?_
  refine (key hcomm hff hFF (hb.comp hb') (hbg.comp hb) (hι.comp hψ) (hφ.comp hι) _ _ hp₁
    hp₂).trans ?_
  exact (hbg.pullK_pullK hb hφ hι hg hpg h'' hp'' hp₂ j x).symm.trans
    (congrArg _ (pullK_smul_eq hφg hbg hFg hφ hg hpg j x))

end KTheory.CompactOperatorBundle.IsBundleMapAlong
