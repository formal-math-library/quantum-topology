/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ConjugationTwisting.PushforwardFromOne
import Canon.Lemmas.KTheory.FHT.FibreProduct
import Canon.Lemmas.KTheory.FHT.PushforwardExists
import Canon.Lemmas.KTheory.FHT.TwistedRepresentation
import Canon.Lemmas.KTheory.FHT.ZeroSection
import Canon.Lemmas.FurtherNotions.RepresentationClass.AtOne

/-!
# The push-forward from the identity element and splittings

A splitting of a twisting at the identity element makes a representation of the group a twisted
one, and each trivialisation of the twisting along a tube becomes the identity over the origin
after an automorphism of the twisting there.  For a group without non-trivial continuous
characters the splitting is the one that the isomorphism over the multiplication gives, and the
automorphisms fix the classes of representations; so the push-forward from the identity element is
the push-forward of a class of the representation for any splitting and any trivialisation.

## Main results

* `KTheory.CompactOperatorBundle.exists_pairing_origin`: trivialisations that are the identity over
  the origin.
* `KTheory.ConjugationTwisting.isPushforwardFromOne_iff`: the two descriptions of push-forwards.
-/

noncomputable section

open Topology
open scoped Matrix.Norms.L2Operator

namespace KTheory

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

namespace CompactOperatorBundle

section origin

variable {G X Y V H P P' : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  [AddCommGroup V] [TopologicalSpace V] [MulAction G V] [ContinuousSMul G V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace P'] [MulAction G P']
  {τ : CompactOperatorBundle G X H P} {a : EquivariantMap G (Y × V) X} {b : EquivariantMap G Y X}

/-- A map of twistings over the identity has an inverse. -/
theorem IsBundleMap.exists_inverse {τ' : CompactOperatorBundle G X H P'} {F : P' → P}
    (hF : IsBundleMap τ' τ id F) : ∃ D : P → P', IsBundleMap τ τ' id D ∧ ∀ p, F (D p) = p := by
  have hFo := hF.isOpenEmbedding IsOpenEmbedding.id
  have hr : ∀ p, p ∈ Set.range F := fun p => hF.range_eq ▸ ⟨τ.proj p, rfl⟩
  choose D hD using hr
  exact ⟨D, {
    continuous_map := hFo.isInducing.continuous_iff.2 (continuous_id.congr fun p => (hD p).symm)
    proj_map := fun p => (hF.proj_map (D p)).symm.trans (congrArg τ.proj (hD p))
    map_act := fun p u => hFo.injective (by rw [hD, hF.map_act, hD])
    map_smul := fun g p => hFo.injective (by rw [hD, hF.map_smul, hD]) }, hD⟩

/-- A map of twistings along a tube gives an automorphism of the twisting over the origin. -/
theorem exists_isBundleMap_origin (h0 : ∀ g : G, g • (0 : V) = 0)
    (hab : ∀ y, a.1 (y, 0) = b.1 y) {F : τ.PullbackFrames b × V → τ.PullbackFrames a}
    (hF : IsBundleMap ((τ.pullback b).prodSpace V) (τ.pullback a) id F) :
    ∃ A : τ.PullbackFrames b → τ.PullbackFrames b, IsBundleMap (τ.pullback b) (τ.pullback b) id A ∧
      ∀ p, (A p).1.2 = (F (p, 0)).1.2 := by
  have hp : ∀ p : τ.PullbackFrames b, (F (p, 0)).1.1 = (p.1.1, 0) := fun p => hF.proj_map (p, 0)
  refine ⟨fun p => ⟨(p.1.1, (F (p, 0)).1.2), ?_⟩, ⟨?_, fun _ => rfl, fun p u => ?_, fun g p => ?_⟩,
    fun _ => rfl⟩
  · exact (hab _).symm.trans ((congrArg a.1 (hp p).symm).trans (F (p, 0)).2)
  · refine Continuous.subtype_mk ?_ _
    exact (continuous_fst.comp continuous_subtype_val).prodMk (continuous_snd.comp
      (continuous_subtype_val.comp (hF.continuous_map.comp
        (continuous_id.prodMk continuous_const))))
  · exact Subtype.ext (Prod.ext rfl (congrArg (fun q => q.1.2) (hF.map_act (p, 0) u)))
  · refine Subtype.ext (Prod.ext rfl ?_)
    have h := congrArg (fun q => q.1.2) (hF.map_smul g (p, 0))
    rw [show g • ((p, 0) : τ.PullbackFrames b × V) = (g • p, 0) from Prod.ext rfl (h0 g)] at h
    exact h

/-- **A trivialisation along a tube becomes the identity over the origin** after an automorphism
of the twisting there. -/
theorem exists_pairing_origin [IsTopologicalGroup G] [CompactSpace G] [T2Space Y] [T2Space V]
    (h0 : ∀ g : G, g • (0 : V) = 0) (hab : ∀ y, a.1 (y, 0) = b.1 y)
    (μ : Pairing (τ.pullback b) (trivialTwisting G V ℂ) (τ.pullback a)
      (⟨ContinuousMap.id _, fun _ _ => rfl⟩ : EquivariantMap G (Y × V) (Y × V))) :
    ∃ (κ : Pairing (τ.pullback b) (trivialTwisting G V ℂ) (τ.pullback a)
        (⟨ContinuousMap.id _, fun _ _ => rfl⟩ : EquivariantMap G (Y × V) (Y × V)))
      (A : τ.PullbackFrames b → τ.PullbackFrames b)
      (hA : IsBundleMap (τ.pullback b) (τ.pullback b) id A),
      (∀ p r, r.1 = 0 → ∃ w : unitary (H →L[ℂ] H), (∀ v, (w : H →L[ℂ] H) (κ.tensor v 1) = v) ∧
        (κ.frame p r).1.2 = τ.act p.1.2 w) ∧
      ∀ {x y z}, μ.IsProduct x y z → κ.IsProduct (hA.push IsOpenEmbedding.id x) y z := by
  obtain ⟨F, W, hF, hfr, -, -, hW⟩ := exists_isBundleMap_of_pairing τ (τ.pullback b) μ
  obtain ⟨A, hA, hAF⟩ := exists_isBundleMap_origin h0 hab hF
  obtain ⟨D, hD, hAD⟩ := hA.exists_inverse
  let κ : Pairing (τ.pullback b) (trivialTwisting G V ℂ) (τ.pullback a)
      (⟨ContinuousMap.id _, fun _ _ => rfl⟩ : EquivariantMap G (Y × V) (Y × V)) :=
    { μ with
      frame := fun p r => μ.frame (D p) r
      continuous_frame := μ.continuous_frame.comp (hD.continuous_map.prodMap continuous_id)
      proj_frame := fun p r => (μ.proj_frame _ r).trans (congrArg (fun y => (y, _)) (hD.proj_map p))
      frame_smul := fun g p r => (congrArg (fun q => μ.frame q (g • r)) (hD.map_smul g p)).trans
        (μ.frame_smul g _ r)
      frame_act_left := fun p r u => by
        rw [hD.map_act]
        exact μ.frame_act_left _ r u
      frame_act_right := fun p r v => μ.frame_act_right _ r v }
  refine ⟨κ, A, hA, fun p r hr => ⟨star W, fun v => ?_, ?_⟩, fun {x y z} h => ?_⟩
  · show (star W : H →L[ℂ] H) (μ.tensor v 1) = v
    rw [hW, star_apply_apply]
  · show (μ.frame (D p) r).1.2 = _
    rw [hfr, hr]
    show τ.act (F (D p, 0)).1.2 (star W) = _
    rw [← hAF, hAD]
  · have hDA : ∀ p, D (A p) = p := fun p => hA.injective Function.injective_id (hAD (A p))
    have h₂ : IsBundleMap (trivialTwisting G V ℂ) (trivialTwisting G V ℂ) id id :=
      ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
    have h₃ : IsBundleMap (τ.pullback a) (τ.pullback a) id id :=
      ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
    have h' := Pairing.IsProduct.push (μ := μ) (μ' := κ) hA h₂ h₃ IsOpenEmbedding.id
      IsOpenEmbedding.id IsOpenEmbedding.id rfl rfl
      (fun p q => congrArg (fun q' => μ.frame q' q) (hDA p)) IsHomeomorph.id (fun _ => rfl) h
    rwa [push_id, push_id] at h'

end origin

end CompactOperatorBundle

namespace ConjugationTwisting

open CompactOperatorBundle

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)} {d : ℕ}
  {H P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G (Conjugation G) H P}
  {k : ℕ} {V : G →* Matrix (Fin k) (Fin k) ℂ}

/-- **A splitting at the identity is the one that the isomorphism over the multiplication gives**,
if the group has no non-trivial continuous characters. -/
theorem splitting_mul_eq (hchar : ∀ χ : G →* Circle, Continuous χ → χ = 1)
    (μ : MultiplicationIso τ) {p : P} {π : G →* unitary (H →L[ℂ] H)} {w : unitary (H →L[ℂ] H)}
    (hπc : ∀ v : H, Continuous fun g => (π g : H →L[ℂ] H) v) (hπ : ∀ g, g • p = τ.act p (π g))
    (hw : μ.frame p p = τ.act p w) (g : G) :
    (π g : H →L[ℂ] H) * w = w * (μ.left (π g) * μ.right (π g)) := by
  let π' : G →* unitary (H →L[ℂ] H) := (MulAut.conj w).toMonoidHom.comp (μ.tensorSplitting π π)
  have hπ' : ∀ g, g • p = τ.act p (π' g) := fun g => by
    have h := congrArg (fun q => τ.act q w⁻¹) (μ.smul_frame_eq hπ hπ g)
    simp only [hw, τ.smul_act, τ.act_mul, mul_inv_cancel, τ.act_one] at h
    exact h
  have h := eq_of_smul_eq_act hchar hπc (fun v =>
    (w : H →L[ℂ] H).continuous.comp (μ.continuous_tensorSplitting hπc hπc _)) hπ hπ'
  have hg : π g * w = w * μ.tensorSplitting π π g := by
    conv_lhs => rw [h]
    exact inv_mul_cancel_right _ _
  exact congrArg Subtype.val hg

variable [CompactSpace G] {μ : MultiplicationIso τ} {c : (fibreTwisting τ).twistedK}
  {S : SpinOrientation G d} {x : τ.TwistedKDegree d}

set_option synthInstance.maxHeartbeats 100000 in
-- the frames of the pull-backs carry their actions through several layers of products
/-- The class at the identity is a class of the representation for a splitting. -/
theorem IsFibreClass.isSplitRepresentationClass (h : IsFibreClass μ V c) :
    (fibreTwisting τ).IsSplitRepresentationClass V c.1 :=
  h.elim fun _ h => h.elim fun _ h => h.elim fun _ h => h.elim fun _ h =>
    h.2.2.2.2.2.isSplitRepresentationClass h.1 h.2.1 h.2.2.2.2.1

set_option synthInstance.maxHeartbeats 100000 in
-- the frames of the pull-backs carry their actions through several layers of products
/-- A class of the representation for a splitting is its class at the identity, if the group has no
non-trivial continuous characters. -/
theorem isFibreClass_of_isSplitRepresentationClass
    (hchar : ∀ χ : G →* Circle, Continuous χ → χ = 1) (μ : MultiplicationIso τ)
    (hc : (fibreTwisting τ).IsSplitRepresentationClass V c.1) : IsFibreClass μ V c := by
  refine hc.exists_isRepresentationClass.elim fun p h => h.elim fun π h => h.elim fun W h => ?_
  have hp : Conjugation.mk 1 = τ.proj p.1.2 := p.2
  have hpp : τ.proj p.1.2 = τ.proj (μ.frame p.1.2 p.1.2) := by
    rw [μ.proj_frame, ← hp]
    exact (mul_one (1 : G)).symm
  obtain ⟨w, hw⟩ := τ.exists_act_eq p.1.2 (μ.frame p.1.2 p.1.2) hpp
  exact ⟨p, π, w, W, h.1, h.2.1, hw.symm, splitting_mul_eq hchar μ h.1
    (fun g => congrArg (fun q => q.1.2) (h.2.1 g)) hw.symm, h.2.2.1, h.2.2.2⟩

set_option synthInstance.maxHeartbeats 100000 in
-- the frames of the pull-backs carry their actions through several layers of products
/-- **The push-forward of a representation from the identity element is that of its class for any
splitting** of the twisting there and any trivialisation along a tube, if the group has no
non-trivial continuous characters. -/
theorem isPushforwardFromOne_iff (hchar : ∀ χ : G →* Circle, Continuous χ → χ = 1)
    (μ : MultiplicationIso τ) :
    IsPushforwardFromOne μ S V x ↔ IsPushforwardOfSplitClass τ S V x := by
  refine FurtherNotions.RepresentationClass.isPushforwardFromOne_iff_isFibreClass.trans
    ⟨fun h => ?_, fun h => ?_⟩
  · refine h.elim fun c h => h.2.elim fun j h' => h'.elim fun hj h' => h'.elim fun κ h' => ?_
    exact ⟨hchar, j, hj, c.1, h'.1, h.1.isSplitRepresentationClass, κ,
      isTubularPushforward_of_eq h'.2.2⟩
  · refine h.2.elim fun j h' => h'.elim fun hj h' => h'.elim fun c h' => ?_
    refine h'.2.2.elim fun ν hν => hν.elim fun z hz => ?_
    have hc := h'.2.1
    let b : EquivariantMap G (Suspended G (Conjugation G) d) (Conjugation G) := EquivariantMap.fst
    let a : EquivariantMap G (FixedPoint G × ThomSpace G d) (Conjugation G) :=
      ⟨b.1.comp j.1, fun g y => (congrArg b.1 (j.2 g y)).trans (b.2 g (j.1 y))⟩
    have hab : ∀ y, a.1 (y, 0) = (Conjugation.oneMap (FixedPoint G)).1 y := fun y => by
      refine h'.1.elim fun f hf => injective_toMatrix ((hf.2 (y, 0)).2.2.trans ?_)
      show NormedSpace.exp (f 0 • (0 : Matrix n n ℂ)) = 1
      rw [smul_zero, NormedSpace.exp_zero]
    have h0 : ∀ g : G, g • (0 : ThomSpace G d) = 0 := fun g => Prod.ext (by
      have h := adjoint_smul_comm 0 g (0 : AdjointSpace G)
      rw [zero_smul, zero_smul] at h
      exact h.symm) rfl
    refine (exists_pairing_origin (a := a) h0 hab ν).elim fun κ hκ => hκ.elim fun A hκ =>
      hκ.elim fun hA hκ => ?_
    have hcA : hA.push IsOpenEmbedding.id c = c := (hc.map_extend hA).unique hchar hc
    let c' : (fibreTwisting τ).twistedK := ⟨c, hc.augmentation_eq_zero⟩
    have hprod : κ.IsProduct c'.1 S.lie.thomClass z := by
      rw [show c'.1 = hA.push IsOpenEmbedding.id c from hcA.symm]
      exact hκ.2 hz.1
    exact ⟨c', isFibreClass_of_isSplitRepresentationClass hchar μ hc, j, hj, κ, h'.1, hκ.1,
      Subtype.ext ((tubularPushforward_eq (τ := τ) (σ := fibreTwisting τ) (b := b) (j := j) hj κ
        S.lie c' hprod).trans hz.2)⟩

end ConjugationTwisting

end KTheory

end
