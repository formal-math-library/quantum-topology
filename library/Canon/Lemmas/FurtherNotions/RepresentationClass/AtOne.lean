/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ConjugationTwisting.PushforwardFromOne
import Canon.Lemmas.FurtherNotions.MultiplicationIso.CompactSplitting
import Canon.Lemmas.FurtherNotions.RepresentationClass.FibreClass
import Canon.Lemmas.FurtherNotions.RepresentationClass.PointClass
import Canon.Lemmas.FurtherNotions.RepresentationClass.Untwisted

/-!
# The class of a representation at the identity of a group

An isomorphism over the multiplication trivialises a twisting of a compact group at the identity,
and so gives each continuous representation of the group one class there.  The push-forward of the
representation is that of this class.

## Main results

* `FurtherNotions.RepresentationClass.isPushforwardFromOne_iff_isFibreClass`: its push-forward.
* `FurtherNotions.RepresentationClass.exists_addEquiv_isFibreClass`: the isomorphism of the
  representation ring with the twisted group at the identity.
* `FurtherNotions.RepresentationClass.existsUnique_isFibreClass`: the class exists and is unique.
* `FurtherNotions.RepresentationClass.trace_eq_character_restrictPoint`: its value without a twisting.
-/

noncomputable section

open KTheory KTheory.CompactOperatorBundle KTheory.ConjugationTwisting
open FurtherNotions.MultiplicationIso

namespace FurtherNotions.RepresentationClass

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G] {H P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G (Conjugation G) H P} {μ : MultiplicationIso τ} {k : ℕ}
  {V : G →* Matrix (Fin k) (Fin k) ℂ}

omit [CompactSpace G] in
/-- Compatibility of an operator with its square, on tensors of vectors. -/
theorem apply_tensor_iff (μ : MultiplicationIso τ) (u w : unitary (H →L[ℂ] H)) :
    (u : H →L[ℂ] H) * w = w * (μ.left u * μ.right u) ↔
      ∀ x y, (u : H →L[ℂ] H) ((w : H →L[ℂ] H) (μ.tensor x y)) =
        (w : H →L[ℂ] H) (μ.tensor ((u : H →L[ℂ] H) x) ((u : H →L[ℂ] H) y)) := by
  have h : ∀ x y, μ.tensor ((u : H →L[ℂ] H) x) ((u : H →L[ℂ] H) y) =
      μ.left u (μ.right u (μ.tensor x y)) := fun x y => by
    rw [μ.right_tensor, μ.left_tensor]
  simp only [h]
  exact ⟨fun e x y => congrArg (fun T : H →L[ℂ] H => T (μ.tensor x y)) e, fun e =>
    μ.ext_of_tensor e⟩

/-- **The push-forward of a representation** is that of its class at the identity. -/
theorem isPushforwardFromOne_iff_isFibreClass {d : ℕ} {S : SpinOrientation G d}
    {x : τ.TwistedKDegree d} : IsPushforwardFromOne μ S V x ↔
      ∃ c, IsFibreClass μ V c ∧ IsFibrePushforward S.lie c x := by
  constructor
  · rintro ⟨p, w, s, W, c, hw, hs, hm, hW, hc, hx⟩
    refine ⟨c, ⟨p, ((fibreTwisting τ).frameUnitary p).comp s.toMonoidHom, w, W, fun v => ?_,
      fun g => ?_, hw, fun g => (apply_tensor_iff μ _ w).2 (hm g), fun z hz => ?_, hc⟩, hx⟩
    · exact ((fibreTwisting τ).continuous_frameRep_apply p v).comp s.continuous_toFun
    · have h := (fibreTwisting τ).frameHom_smul p (s g)
      rwa [hs] at h
    · have h : z = s ((fibreTwisting τ).frameHom p z) :=
        (fibreTwisting τ).frameExtension_ext p (hs _).symm (congrArg Subtype.val hz)
      exact (congrArg W h).trans (hW _)
  · rintro ⟨c, ⟨p, π, w, W, hπc, hπ, hw, hm, hW, hc⟩, hx⟩
    exact ⟨p, w, ⟨splittingHom hπ, continuous_splittingHom hπc hπ⟩, W, c, hw, fun _ => rfl,
      fun g => (apply_tensor_iff μ (π g) w).1 (hm g), fun g => hW (splittingHom hπ g) rfl, hc, hx⟩

/-- **The class at the identity** is a class for each splitting of the twisting there that the
isomorphism over the multiplication gives. -/
theorem isClassFor_of_isFibreClass {c : (fibreTwisting τ).twistedK} (h : IsFibreClass μ V c)
    {p : τ.PullbackFrames (Conjugation.oneMap (FixedPoint G))} {π : G →* unitary (H →L[ℂ] H)}
    {w : unitary (H →L[ℂ] H)} (hπc : ∀ v : H, Continuous fun g => (π g : H →L[ℂ] H) v)
    (hπ : ∀ g, g • p = (fibreTwisting τ).act p (π g)) (hw : μ.frame p.1.2 p.1.2 = τ.act p.1.2 w)
    (hs : ∀ g, (π g : H →L[ℂ] H) * w = w * (μ.left (π g) * μ.right (π g))) :
    IsClassFor (fibreTwisting τ) p π V c.1 := by
  obtain ⟨q, π₁, w₁, W₁, hπc₁, hπ₁, hw₁, hs₁, hW₁, h⟩ := h
  have h := isClassFor_of_isRepresentationClass hπ₁ hW₁ h
  have hq := (fibreTwisting τ).exists_act_eq p q (Subsingleton.elim _ _)
  obtain ⟨u, rfl⟩ := hq
  have hχ := exists_character hπc hπ hπc₁ hπ₁
  obtain ⟨χ, -, hχ⟩ := hχ
  have h := h.smulRep hχ
  rwa [show χ = 1 from MonoidHom.ext fun g => Subtype.ext (eq_one_of_apply_tensor μ hw hw₁
        ((apply_tensor_iff μ (π g) w).1 (hs g)) ((apply_tensor_iff μ (π₁ g) w₁).1 (hs₁ g)) (hχ g)),
    show smulRep 1 V = V from MonoidHom.ext fun g => one_smul Circle (V g)] at h

/-- **The classes at the identity** of a compact group are the classes for one splitting of the
twisting there. -/
theorem exists_isFibreClass_iff (μ : MultiplicationIso τ) :
    ∃ (p : τ.PullbackFrames (Conjugation.oneMap (FixedPoint G))) (π : G →* unitary (H →L[ℂ] H)),
      (∀ v : H, Continuous fun g => (π g : H →L[ℂ] H) v) ∧
      (∀ g, g • p = (fibreTwisting τ).act p (π g)) ∧
      ∀ {k : ℕ} (V : G →* Matrix (Fin k) (Fin k) ℂ) (c : (fibreTwisting τ).twistedK),
        IsFibreClass μ V c ↔ IsClassFor (fibreTwisting τ) p π V c.1 := by
  have h := (fibreTwisting τ).surjective_proj default
  obtain ⟨p, -⟩ := h
  have hp : τ.proj p.1.2 = Conjugation.mk 1 := p.2.symm
  have h : τ.proj p.1.2 = τ.proj (μ.frame p.1.2 p.1.2) := by
    rw [μ.proj_frame, hp]
    exact (mul_one (1 : G)).symm
  have h := τ.exists_act_eq p.1.2 (μ.frame p.1.2 p.1.2) h
  obtain ⟨w, hw⟩ := h
  have h := exists_splitting_tensor μ hp hw.symm
  obtain ⟨π, hπc, hπ, hs⟩ := h
  have hπ' : ∀ g, g • p = (fibreTwisting τ).act p (π g) := fun g =>
    Subtype.ext (Prod.ext rfl (hπ g))
  have hs' := fun g => (apply_tensor_iff μ (π g) w).2 (hs g)
  refine ⟨p, π, hπc, hπ', fun V c =>
    ⟨fun h => isClassFor_of_isFibreClass h hπc hπ' hw.symm hs', fun h => ?_⟩⟩
  have h := exists_isRepresentationClass_of_isClassFor hπc hπ' (h.continuous hπc) h
  obtain ⟨W, hW, h⟩ := h
  exact ⟨p, π, w, W, hπc, hπ', hw.symm, hs', hW, h⟩

/-- **The twisted group at the identity is the representation ring** of a compact group, through an
isomorphism over the multiplication: the class at the identity of a representation is its image. -/
theorem exists_addEquiv_isFibreClass (μ : MultiplicationIso τ) :
    ∃ Φ : equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ)) ≃+ (fibreTwisting τ).twistedK,
      ∀ {k : ℕ} (V : G →* Matrix (Fin k) (Fin k) ℂ) (hV : Continuous V)
        (c : (fibreTwisting τ).twistedK), IsFibreClass μ V c ↔
          c = Φ (equivariantK0.of (EquivariantIdempotent.ofRep 1 V hV)) := by
  have h := exists_isFibreClass_iff μ
  obtain ⟨p, π, hπc, hπ, h⟩ := h
  have hΦ := exists_addEquiv_isClassFor hπc hπ
  obtain ⟨Φ, hΦ⟩ := hΦ
  exact ⟨Φ, fun V hV c => (h V c).trans ((hΦ V hV _).trans Subtype.ext_iff.symm)⟩

/-- **Each continuous representation of a compact group has exactly one class at the identity** of
the group for an isomorphism over the multiplication. -/
theorem existsUnique_isFibreClass (μ : MultiplicationIso τ) (hV : Continuous V) :
    ∃! c, IsFibreClass μ V c := by
  have h := exists_addEquiv_isFibreClass μ
  obtain ⟨Φ, h⟩ := h
  exact ⟨_, (h V hV _).2 rfl, fun c hc => (h V hV c).1 hc⟩

/-- A representation that has a class at the identity is continuous. -/
theorem continuous_of_isFibreClass {c : (fibreTwisting τ).twistedK} (h : IsFibreClass μ V c) :
    Continuous V := by
  have h' := exists_isFibreClass_iff μ
  obtain ⟨p, π, hπc, -, h'⟩ := h'
  exact ((h' V c).1 h).continuous hπc

/-- **At the identity of an untwisted group the class of a representation is the
representation.** -/
theorem trace_eq_character_restrictPoint {τ : CompactOperatorBundle G (Conjugation G) ℂ P}
    {μ : MultiplicationIso τ} {c : (fibreTwisting τ).twistedK} (h : IsFibreClass μ V c)
    (q : τ.PullbackFrames (Conjugation.oneMap (FixedPoint G))) (g : G) :
    (V g).trace = equivariantK0.character g
      ((fibreTwisting τ).restrictPoint q (fun _ => Subsingleton.elim _ _) c.1) := by
  obtain ⟨p, π, w, W, -, hπ, hw, hs, hW, h⟩ := h
  have hs := (apply_tensor_iff μ (π g) w).1 (hs g)
  have hw' : μ.frame (τ.act p.1.2 1) (τ.act p.1.2 1) = τ.act (τ.act p.1.2 1) w := by
    rwa [τ.act_one]
  have h1 : (π g : ℂ →L[ℂ] ℂ) 1 = 1 := eq_one_of_apply_tensor μ (v' := 1) hw hw' hs
    (fun _ _ => rfl) (clm_apply_eq_mul _)
  have h := isClassFor_of_isRepresentationClass hπ hW h
  have h := h.mul_character_restrictPoint q g
  rw [h1, one_mul] at h
  exact h.symm

end FurtherNotions.RepresentationClass
