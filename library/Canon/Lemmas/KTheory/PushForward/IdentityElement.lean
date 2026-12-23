/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.PushforwardOrigin
import Canon.Lemmas.KTheory.PushForward.DegreeZero

/-!
# Push-forwards from the identity element

The inclusion of the identity element in a compact group is `K`-oriented by spinors of its normal
space, and the push-forward of a class is that of this `K`-orientation.

## Main definitions

* `KTheory.ConjugationTwisting.OneTube`: the tubes of the identity element.
* `KTheory.ConjugationTwisting.OneTube.Frames`: identifications of the twistings along a tube.

## Main results

* `KTheory.ConjugationTwisting.isFibrePushforward_iff_pushforward`: the push-forward of a class.
-/

noncomputable section

open Topology
open scoped Matrix.Norms.L2Operator

namespace KTheory.ConjugationTwisting

open CompactOperatorBundle KOrientation FurtherNotions.RepresentationClass

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction
-- The action on a fixed point has to be the one of `FixedPoint`.
attribute [local instance 1] Action.FintypeCat.instMulActionObjFiniteOf
-- The actions on products of these spaces are found much faster in this order.
attribute [local instance 2000] SemigroupAction.toSMul MulAction.toSemigroupAction Prod.mulAction
  Prod.continuousSMul Conjugation.instContinuousSMulOfIsTopologicalGroup Conjugation.instMulAction
  MatrixConj.instMulActionSubtypeMatrixComplexMemSubmonoidUnitaryGroupSubgroup
  AdjointSpace.instMulActionSubtypeMatrixComplexMemSubmonoidUnitaryGroupSubgroup Subgroup.toGroup

variable {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)} {d : ℕ}

/-- The normal space of the identity element is a topological group. -/
theorem isTopologicalAddGroup_thomSpace : IsTopologicalAddGroup (ThomSpace G d) :=
  have : IsTopologicalAddGroup (MatrixConj G) :=
    inferInstanceAs (IsTopologicalAddGroup (Matrix n n ℂ))
  inferInstanceAs (IsTopologicalAddGroup (adjointSubspace G × EuclideanSpace ℝ (Fin d)))

/-- It is a topological vector space. -/
theorem continuousSMul_thomSpace : ContinuousSMul ℝ (ThomSpace G d) :=
  have : ContinuousSMul ℝ (MatrixConj G) := inferInstanceAs (ContinuousSMul ℝ (Matrix n n ℂ))
  inferInstanceAs (ContinuousSMul ℝ (adjointSubspace G × EuclideanSpace ℝ (Fin d)))

attribute [local instance] isTopologicalAddGroup_thomSpace continuousSMul_thomSpace

variable (G d) in
/-- A **tube** of the identity element: an equivariant open embedding of its normal space of the
form `(A, t) ↦ (exp (f(A) • A), t)` with `f` continuous and positive. -/
structure OneTube where
  /-- The embedding. -/
  map : TubeMap G (ThomSpace G d) (FixedPoint G) (Conjugation G) d
  /-- It is an open embedding. -/
  isOpenEmbedding : IsOpenEmbedding map.1
  /-- It is given by the exponential map. -/
  exists_exp : ∃ f : AdjointSpace G → ℝ, Continuous f ∧ ∀ y, 0 < f y.2.1 ∧
    (map.1 y).2 = y.2.2 ∧ toMatrix G (map.1 y).1.out = NormedSpace.exp (f y.2.1 • y.2.1.out.out)

namespace OneTube

variable (J : OneTube G d)

/-- A tube starts at the identity element. -/
theorem fst_eq (x : FixedPoint G) :
    (J.map.1 (x, 0)).1 = (Conjugation.oneMap (G := G) (FixedPoint G)).1 x := by
  obtain ⟨f, -, hf⟩ := J.exists_exp
  refine injective_toMatrix ((hf (x, 0)).2.2.trans ?_)
  show NormedSpace.exp (f 0 • (0 : Matrix n n ℂ)) = 1
  rw [smul_zero, NormedSpace.exp_zero]

variable [CompactSpace G] {H P : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  (τ : CompactOperatorBundle G (Conjugation G) H P)

/-- The identifications, along a tube, of a twisting with its fibre at the identity element, that
are the identity at this element. -/
structure Frames where
  /-- The map of the frames. -/
  map : τ.PullbackFrames (Conjugation.oneMap (FixedPoint G)) × ThomSpace G d →
    τ.PullbackFrames (EquivariantMap.fst :
      EquivariantMap G (Suspended G (Conjugation G) d) (Conjugation G))
  /-- It is a map of twistings. -/
  isBundleMap : IsBundleMap ((fibreTwisting τ).prodSpace (ThomSpace G d)) (τ.suspension d) J.map.1
    map
  /-- It is the identity over the origin. -/
  map_zero : ∀ p, (map (p, 0)).1.2 = p.1.2

end OneTube

variable [CompactSpace G] {H P : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G (Conjugation G) H P} (S : SpinorModule G (ThomSpace G d) thomForm)

/-- The push-forward of a class at the identity element for a given tube and identification. -/
private theorem isFibrePushforward_iff {J : OneTube G d} (F : J.Frames τ)
    {c : (fibreTwisting τ).twistedK} {x : τ.TwistedKDegree d} :
    IsFibrePushforward S c x ↔ (ofZeroTube S J.isOpenEmbedding J.fst_eq).pushforward
      (fibreTwisting τ) τ (zeroTwisting F.isBundleMap S J.isOpenEmbedding J.fst_eq)
        ((fibreTwisting τ).toDegreeZero c) = x := by
  obtain ⟨w, hw⟩ := (((fibreTwisting τ).prodPairing (ThomSpace G d)).existsUnique_isProduct
    IsHomeomorph.id c.2 S.augmentation_thomClass_eq_zero).exists
  let b : EquivariantMap G (Suspended G (Conjugation G) d) (Conjugation G) := EquivariantMap.fst
  let a : EquivariantMap G (FixedPoint G × ThomSpace G d) (Conjugation G) :=
    ⟨b.1.comp J.map.1, fun g y => (congrArg b.1 (J.map.2 g y)).trans (b.2 g (J.map.1 y))⟩
  let E (x : τ.PullbackFrames (Conjugation.oneMap (FixedPoint G)) × ThomSpace G d) :
      τ.PullbackFrames a := ⟨(((fibreTwisting τ).proj x.1, x.2), (F.map x).1.2),
    (congrArg b.1 (F.isBundleMap.proj_map x).symm).trans (F.map x).2⟩
  have hE : IsBundleMap ((fibreTwisting τ).prodSpace (ThomSpace G d)) (τ.pullback a) id E :=
    { continuous_map := (((fibreTwisting τ).prodSpace (ThomSpace G d)).continuous_proj.prodMk
        (continuous_snd.comp (continuous_subtype_val.comp
          F.isBundleMap.continuous_map))).subtype_mk _
      proj_map := fun _ => rfl
      map_act := fun x u => Subtype.ext (Prod.ext rfl
        (congrArg (fun e => e.1.2) (F.isBundleMap.map_act x u)))
      map_smul := fun g x => Subtype.ext (Prod.ext
        (((fibreTwisting τ).prodSpace (ThomSpace G d)).proj_smul g x)
          (congrArg (fun e => e.1.2) (F.isBundleMap.map_smul g x))) }
  have hb := τ.isBundleMap_frameMap a b J.map fun _ => rfl
  let κ : FibreIso τ J.map :=
    ((fibreTwisting τ).prodPairing (ThomSpace G d)).mapTarget hE fun _ => rfl
  have h₁ : τ.pushOpen a b J.map (fun _ => rfl) J.isOpenEmbedding
      (hE.push IsOpenEmbedding.id w) = (hb.comp hE).push J.isOpenEmbedding w :=
    (τ.pushOpen_eq_push a b J.map (fun _ => rfl) J.isOpenEmbedding _).trans
      (hb.push_push J.isOpenEmbedding hE IsOpenEmbedding.id w)
  have h₂ : (hb.comp hE).push J.isOpenEmbedding w = F.isBundleMap.push J.isOpenEmbedding w :=
    (hb.comp hE).push_congr J.isOpenEmbedding F.isBundleMap J.isOpenEmbedding
      (fun x => Subtype.ext (Prod.ext (F.isBundleMap.proj_map x).symm rfl)) w
  have key {y : τ.TwistedKDegree d} (hy : y.1 = F.isBundleMap.push J.isOpenEmbedding w) :
      IsFibrePushforward S c y :=
    ⟨J.map, J.isOpenEmbedding, κ, J.exists_exp, fun p r hr => ⟨1, fun v => one_smul ℂ v,
      (congrArg (fun v => (F.map (p, v)).1.2) hr).trans
        ((F.map_zero p).trans (τ.act_one p.1.2).symm)⟩,
      Subtype.ext ((tubularPushforward_eq J.isOpenEmbedding κ S c (hw.mapTarget hE (fun _ => rfl)
        IsOpenEmbedding.id IsHomeomorph.id)).trans (h₁.trans (h₂.trans hy.symm)))⟩
  have h := key (pushforward_ofZeroTube F.isBundleMap S J.isOpenEmbedding J.fst_eq c hw)
  exact ⟨fun h' => h.unique h', fun h' => h' ▸ h⟩

/-- **The push-forward of a class at the identity element is that of a `K`-orientation** of the
inclusion of this element, by spinors of its normal space. -/
theorem isFibrePushforward_iff_pushforward {c : (fibreTwisting τ).twistedK}
    {x : τ.TwistedKDegree d} : IsFibrePushforward S c x ↔ ∃ (J : OneTube G d) (F : J.Frames τ),
      (ofZeroTube S J.isOpenEmbedding J.fst_eq).pushforward (fibreTwisting τ) τ
        (zeroTwisting F.isBundleMap S J.isOpenEmbedding J.fst_eq)
          ((fibreTwisting τ).toDegreeZero c) = x := by
  refine ⟨fun h => ?_, fun h => h.elim fun _ h => h.elim fun F h =>
    (isFibrePushforward_iff S F).2 h⟩
  refine h.elim fun j h₁ => h₁.elim fun hj h₁ => h₁.elim fun κ h₁ => ?_
  refine (((fibreTwisting τ).prodPairing (ThomSpace G d)).existsUnique_isProduct IsHomeomorph.id
    c.2 S.augmentation_thomClass_eq_zero).exists.elim fun w hw => ?_
  refine (exists_push_eq_tubularPushforward hj κ h₁.2.1 S c hw).elim fun E h₂ =>
    h₂.elim fun hE h₂ => ?_
  let J : OneTube G d := ⟨j, hj, h₁.1⟩
  let F : J.Frames τ := ⟨E, hE, h₂.1⟩
  exact ⟨J, F, (isFibrePushforward_iff S F).1 h⟩

end KTheory.ConjugationTwisting
