/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.FrameSection
import Canon.Lemmas.KTheory.FHT.PushforwardUnique

/-!
# Push-forwards from the identity exist

A pairing followed by a map of twistings over the identity is a pairing, and its products are
the images of the products.  A section of frames near the unit gives a map from the constant
twisting along a small standard tube, so every continuous representation has a push-forward from
the identity element: the image of the product of its class with the Thom class.

## Main results

* `KTheory.CompactOperatorBundle.Pairing.exists_isProduct_push`: the composite pairing.
* `KTheory.ConjugationTwisting.IsFrameSection.exists_isPushforwardOfSplitClass`: existence of the
  push-forward, with its value.
-/

open Topology Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace KTheory

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

namespace CompactOperatorBundle

variable {G X₁ X₂ X H₁ H₂ H P₁ P₂ P P' : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁] [T2Space X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂] [T2Space X₂]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [T2Space X]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace P'] [MulAction G P']
  {τ₁ : CompactOperatorBundle G X₁ H₁ P₁} {τ₂ : CompactOperatorBundle G X₂ H₂ P₂}
  {τ : CompactOperatorBundle G X H P} {τ' : CompactOperatorBundle G X H P'}

omit [CompactSpace G] [IsTopologicalGroup G] [T2Space X] in
/-- Extension by zero along the identity does nothing. -/
theorem extendSection_id [T2Space X] (h : IsBundleMap τ τ id id) :
    h.extendSection IsOpenEmbedding.id = NonUnitalAlgHom.id ℂ τ.sectionAlgebra :=
  NonUnitalAlgHom.ext fun s => Subtype.ext (funext fun p => by
    rw [h.extendSection_val]
    exact Function.injective_id.extend_apply s.1 0 p)

/-- The push-forward along the identity is the identity. -/
theorem push_id (h : IsBundleMap τ τ id id) (z : equivariantK0 τ.action) :
    h.push IsOpenEmbedding.id z = z :=
  (k0_map_congr (congrArg sectionUnitMap (extendSection_id h))
    (sectionUnitMap_action _ (h.extendSection_translate _))
    (sectionUnitMap_action _ fun _ _ => rfl) z).trans (map_sectionUnitMap_id _ z)

/-- **A pairing followed by a map of twistings over the identity is a pairing**, and the images
of products are its products. -/
theorem Pairing.exists_isProduct_push {f : EquivariantMap G (X₁ × X₂) X} (μ : Pairing τ₁ τ₂ τ f)
    {F : P → P'} (hF : IsBundleMap τ τ' id F)
    {x : equivariantK0 τ₁.action} {y : equivariantK0 τ₂.action} {z : equivariantK0 τ.action}
    (h : μ.IsProduct x y z) :
    ∃ μ' : Pairing τ₁ τ₂ τ' f, μ'.IsProduct x y (hF.push IsOpenEmbedding.id z) := by
  let μ' : Pairing τ₁ τ₂ τ' f :=
    { tensor := μ.tensor
      inner_tensor := μ.inner_tensor
      dense_tensor := μ.dense_tensor
      left := μ.left
      left_tensor := μ.left_tensor
      right := μ.right
      right_tensor := μ.right_tensor
      frame := fun p q => F (μ.frame p q)
      continuous_frame := hF.continuous_map.comp μ.continuous_frame
      proj_frame := fun p q => (hF.proj_map _).trans (μ.proj_frame p q)
      frame_smul := fun g p q => (congrArg F (μ.frame_smul g p q)).trans (hF.map_smul g _)
      frame_act_left := fun p q u => by
        obtain ⟨w, hw, h⟩ := μ.frame_act_left p q u
        exact ⟨w, hw, (congrArg F h).trans (hF.map_act _ w)⟩
      frame_act_right := fun p q v => by
        obtain ⟨w, hw, h⟩ := μ.frame_act_right p q v
        exact ⟨w, hw, (congrArg F h).trans (hF.map_act _ w)⟩ }
  have h₁ : IsBundleMap τ₁ τ₁ id id :=
    ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have h₂ : IsBundleMap τ₂ τ₂ id id :=
    ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have h' := Pairing.IsProduct.push (μ' := μ') h₁ h₂ hF IsOpenEmbedding.id IsOpenEmbedding.id
    IsOpenEmbedding.id rfl rfl (fun _ _ => rfl) h.isHomeomorph (fun _ => rfl) h
  rw [push_id, push_id] at h'
  exact ⟨μ', h'⟩

end CompactOperatorBundle

namespace ConjugationTwisting

open CompactOperatorBundle

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G] {d : ℕ} {H P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G (Conjugation G) H P} {r : ℝ} {p : P}
  {π : G →* unitary (H →L[ℂ] H)} {s : lieSubmodule G → P}

-- The frames of the pull-backs carry their actions through several layers of products.
set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1000000 in
/-- **A continuous representation has a push-forward from the identity element** when the
twisting has a section of frames near the unit: the image, under the map of twistings of the
section along a standard tube of small radius, of the product of its class with the Thom
class. -/
theorem IsFrameSection.exists_isPushforwardOfSplitClass (hs : IsFrameSection τ r p π s) (hr : 0 < r)
    (hchar : ∀ χ : G →* Circle, Continuous χ → χ = 1)
    (hπc : ∀ v : H, Continuous fun g => (π g : H →L[ℂ] H) v)
    (hinj : InjOn (expGroup : lieSubmodule G → G) (Metric.ball 0 r)) {ε : ℝ} (hε : 0 < ε)
    (hεr : ε ≤ r) (S : SpinOrientation G d) {k : ℕ} (V : G →* Matrix (Fin k) (Fin k) ℂ)
    (hV : Continuous V) :
    ∃ (c : equivariantK0 (fibreTwisting τ).action)
      (je : EquivariantMap G (FixedPoint G × ThomSpace G d) (Suspended G (Conjugation G) d))
      (hje : IsOpenEmbedding je.1)
      (F : τ.PullbackFrames (Conjugation.oneMap (FixedPoint G × ThomSpace G d)) →
        τ.PullbackFrames (EquivariantMap.fst :
          EquivariantMap G (Suspended G (Conjugation G) d) (Conjugation G)))
      (hF : IsBundleMap (τ.pullback (Conjugation.oneMap (FixedPoint G × ThomSpace G d)))
        (τ.suspension d) je.1 F)
      (zc : equivariantK0 (τ.pullback (Conjugation.oneMap (FixedPoint G × ThomSpace G d))).action)
      (x : τ.TwistedKDegree d),
      (fibreTwisting τ).IsSplitRepresentationClass V c ∧
      (∀ y, je.1 y = (Conjugation.mk (expGroup (squeeze ε (liePoint y.2.1))), y.2.2)) ∧
      (∀ (q : τ.PullbackFrames (Conjugation.oneMap (FixedPoint G × ThomSpace G d)))
          (u : unitary (H →L[ℂ] H)), q.1.2 = τ.act p u →
        (F q).1 = (je.1 q.1.1, τ.act (s (squeeze ε (liePoint q.1.1.2.1))) u)) ∧
      (constScalar τ (FixedPoint G) (ThomSpace G d)).IsProduct c S.lie.thomClass zc ∧
      x.val = hF.push hje zc ∧ IsPushforwardOfSplitClass τ S V x := by
  obtain ⟨je, hje, hjeq, hf⟩ := exists_expEmbedding_of_injOn (d := d) hε
    (hinj.mono (Metric.ball_subset_ball hεr))
  let b : EquivariantMap G (Suspended G (Conjugation G) d) (Conjugation G) := EquivariantMap.fst
  let a : EquivariantMap G (FixedPoint G × ThomSpace G d) (Conjugation G) :=
    ⟨b.1.comp je.1, fun g y => (congrArg b.1 (je.2 g y)).trans (b.2 g (je.1 y))⟩
  let w : FixedPoint G × ThomSpace G d → lieSubmodule G := fun y => squeeze ε (liePoint y.2.1)
  have hwc : Continuous w := continuous_squeeze.comp (continuous_fst.comp continuous_snd)
  have hwn : ∀ y, ‖w y‖ < r := fun y => (norm_squeeze_lt hε _).trans_le hεr
  have hwg : ∀ (g : G) y, w (g • y) = adjointLinear g (w y) := fun g y => by
    exact congrArg liePoint (adjointPoint_squeeze_smul ε g y.2.1)
  have hwk : ∀ y, a.1 y = Conjugation.mk (expGroup (w y)) := fun y => congrArg Prod.fst (hjeq y)
  have hex := hs.exists_bundleMap (b := a) hr
    (⟨ContinuousMap.id _, fun _ _ => rfl⟩ :
      EquivariantMap G (FixedPoint G × ThomSpace G d) (FixedPoint G × ThomSpace G d))
    w hwc hwn hwg hwk
  refine hex.elim fun F₀ hF₀' => ?_
  refine hF₀'.elim fun hF₀ hF₀v => ?_
  let p₀ : τ.PullbackFrames (Conjugation.oneMap (FixedPoint G)) :=
    ⟨(WithTrivialAction.mk PUnit.unit, p), (hs.proj_base hr).symm⟩
  refine Exists.elim (CompactOperatorBundle.exists_isSplitRepresentationClass
    (σ := fibreTwisting τ) (p := p₀) hπc
    (fun g => Subtype.ext (Prod.ext rfl (hs.smul_base g))) V hV) fun c hc => ?_
  have hid : IsHomeomorph (id : FixedPoint G × ThomSpace G d → FixedPoint G × ThomSpace G d) :=
    IsHomeomorph.id
  refine Exists.elim ((constScalar τ (FixedPoint G) (ThomSpace G d)).existsUnique_isProduct hid
    hc.augmentation_eq_zero S.lie.augmentation_thomClass_eq_zero).exists fun zc hzc => ?_
  refine Exists.elim (Pairing.exists_isProduct_push (constScalar τ (FixedPoint G) (ThomSpace G d))
    hF₀ hzc) fun μ hμ => ?_
  have hz₀ : hF₀.push IsOpenEmbedding.id zc ∈ (τ.pullback a).twistedK := hμ.augmentation_product
  have hb := τ.isBundleMap_frameMap a b je fun _ => rfl
  have hpush : τ.pushOpen a b je (fun _ => rfl) hje (hF₀.push IsOpenEmbedding.id zc) =
      (hb.comp hF₀).push hje zc :=
    (τ.pushOpen_eq_push a b je (fun _ => rfl) hje _).trans
      (hb.push_push hje hF₀ IsOpenEmbedding.id zc)
  have hx := τ.pushOpen_mem_twistedK a b je (fun _ => rfl) hje hz₀
  refine ⟨c, je, hje, _, hb.comp hF₀, zc,
    ⟨τ.pushOpen a b je (fun _ => rfl) hje (hF₀.push IsOpenEmbedding.id zc), hx⟩, hc, hjeq,
    fun q u hq => ?_, hzc, hpush, ?_⟩
  · show (je.1 (F₀ q).1.1, (F₀ q).1.2) = _
    rw [hF₀v q u hq]
    rfl
  · refine ⟨hchar, je, hje, c, hf, hc, ?_⟩
    exact ⟨μ, _, hμ, rfl⟩

end ConjugationTwisting

end KTheory

end
