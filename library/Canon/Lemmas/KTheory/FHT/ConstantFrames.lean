/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.BundlePush
import Canon.Lemmas.KTheory.FHT.SectionFrames
import Canon.KTheory.ConjugationTwisting

/-!
# Constant twistings and maps out of them

A twisting of a group acting on itself by conjugation pulls back to a constant twisting along the
map of a space to the unit.  A multiplicative structure pairs two constant twistings with a
third, and continuous families of equivariant sections of frames over families of maps give
families of maps of twistings out of a constant one.

## Main definitions

* `KTheory.ConjugationTwisting.constSquare`: the pairing of two constant twistings.
* `KTheory.ConjugationTwisting.constScalar`: the pairing of a constant twisting with no twisting.

## Main results

* `KTheory.CompactOperatorBundle.exists_bundleMap_family`: families of maps of twistings.
-/

open Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace KTheory

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

namespace CompactOperatorBundle

variable {G X Y Z T H P : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z] [TopologicalSpace T]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G X H P)

/-- **A continuous family of sections over a family of maps gives a family of maps of
twistings** out of the constant twisting. -/
theorem exists_bundleMap_family {c : EquivariantMap G Y X} {b : EquivariantMap G Z X} {p : P}
    {π : G → unitary (H →L[ℂ] H)} (hc : ∀ y, c.1 y = τ.proj p)
    (hp : ∀ g, g • p = τ.act p (π g)) (k : EquivariantMap G (Y × WithTrivialAction G T) Z)
    {σ : Y × WithTrivialAction G T → P} (hσc : Continuous σ)
    (hσ : ∀ w, τ.proj (σ w) = b.1 (k.1 w))
    (hσg : ∀ g w, g • σ w = τ.act (σ (g • w)) (π g)) :
    ∃ F : T → τ.PullbackFrames c → τ.PullbackFrames b,
      (∀ t, IsBundleMap (τ.pullback c) (τ.pullback b)
        (fun y => k.1 (y, WithTrivialAction.mk t)) (F t)) ∧
      Continuous (fun q : τ.PullbackFrames c × T => F q.2 q.1) ∧
      ∀ (t : T) (q : τ.PullbackFrames c) (u : unitary (H →L[ℂ] H)), q.1.2 = τ.act p u →
        (F t q).1 = (k.1 (q.1.1, WithTrivialAction.mk t),
          τ.act (σ (q.1.1, WithTrivialAction.mk t)) u) := by
  obtain ⟨Φ, hΦ, hΦv⟩ := τ.exists_isBundleMap_of_section hσc
    (x := (⟨b.1.comp k.1, fun g w => (congrArg b.1 (k.2 g w)).trans (b.2 g _)⟩ :
      EquivariantMap G (Y × WithTrivialAction G T) X))
    (c := compFst c) hσ (fun w => hc w.1) hp hσg
  let lift : τ.PullbackFrames c × T → τ.PullbackFrames (compFst (V := WithTrivialAction G T) c) :=
    fun q => ⟨((q.1.1.1, WithTrivialAction.mk q.2), q.1.1.2), q.1.2⟩
  have hlift : Continuous lift :=
    ((((continuous_fst.comp continuous_subtype_val).comp continuous_fst).prodMk
      continuous_snd).prodMk
      ((continuous_snd.comp continuous_subtype_val).comp continuous_fst)).subtype_mk _
  have h1 : ∀ r, (Φ r).1.1 = r.1.1 := fun r => hΦ.proj_map r
  have hmem : ∀ q : τ.PullbackFrames c × T,
      (k.1 (q.1.1.1, WithTrivialAction.mk q.2), (Φ (lift q)).1.2) ∈ τ.pullbackSet b := fun q => by
    have h := (Φ (lift q)).2
    change b.1 (k.1 (Φ (lift q)).1.1) = τ.proj (Φ (lift q)).1.2 at h
    rwa [h1] at h
  have hc' : Continuous fun q : τ.PullbackFrames c × T =>
      (⟨_, hmem q⟩ : τ.PullbackFrames b) :=
    ((k.1.continuous.comp (((continuous_fst.comp continuous_subtype_val).comp
      continuous_fst).prodMk continuous_snd)).prodMk
        ((continuous_snd.comp continuous_subtype_val).comp
          (hΦ.continuous_map.comp hlift))).subtype_mk _
  refine ⟨fun t q => ⟨_, hmem (q, t)⟩, fun t => ⟨hc'.comp (continuous_id.prodMk continuous_const),
    fun _ => rfl, fun q u => ?_, fun g q => ?_⟩, hc', fun t q u h => ?_⟩
  · have h := congrArg Prod.snd (congrArg Subtype.val (hΦ.map_act (lift (q, t)) u))
    exact Subtype.ext (Prod.ext rfl h)
  · have h := congrArg Prod.snd (congrArg Subtype.val (hΦ.map_smul g (lift (q, t))))
    exact Subtype.ext (Prod.ext (k.2 g (q.1.1, WithTrivialAction.mk t)) h)
  · have h' := congrArg Prod.snd (hΦv (lift (q, t)) u h)
    exact Prod.ext rfl h'

end CompactOperatorBundle

namespace ConjugationTwisting

open CompactOperatorBundle

variable {G H P : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G (Conjugation G) H P}
  (Y Y' : Type*) [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  [TopologicalSpace Y'] [MulAction G Y'] [ContinuousSMul G Y']

/-- The pairing of two constant twistings that a multiplicative structure gives. -/
def constSquare (μ : MultiplicationIso τ) :
    Pairing (τ.pullback (Conjugation.oneMap Y)) (τ.pullback (Conjugation.oneMap Y'))
      (τ.pullback (Conjugation.oneMap (Y × Y')))
      (⟨ContinuousMap.id _, fun _ _ => rfl⟩ : EquivariantMap G (Y × Y') (Y × Y')) where
  tensor := μ.tensor
  inner_tensor := μ.inner_tensor
  dense_tensor := μ.dense_tensor
  left := μ.left
  left_tensor := μ.left_tensor
  right := μ.right
  right_tensor := μ.right_tensor
  frame p q := ⟨((p.1.1, q.1.1), μ.frame p.1.2 q.1.2), by
    change Conjugation.mk 1 = τ.proj (μ.frame p.1.2 q.1.2)
    rw [μ.proj_frame, show τ.proj p.1.2 = Conjugation.mk 1 from p.2.symm,
      show τ.proj q.1.2 = Conjugation.mk 1 from q.2.symm]
    exact (one_mul (1 : G)).symm⟩
  continuous_frame := by
    refine Continuous.subtype_mk (Continuous.prodMk (by fun_prop) ?_) _
    exact μ.continuous_frame.comp
      (((continuous_snd.comp continuous_subtype_val).comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_subtype_val).comp continuous_snd))
  proj_frame _ _ := rfl
  frame_smul g p q := Subtype.ext (Prod.ext rfl (μ.frame_smul g p.1.2 q.1.2))
  frame_act_left p q u := by
    obtain ⟨w, hw, h⟩ := μ.frame_act_left p.1.2 q.1.2 u
    exact ⟨w, hw, Subtype.ext (Prod.ext rfl h)⟩
  frame_act_right p q v := by
    obtain ⟨w, hw, h⟩ := μ.frame_act_right p.1.2 q.1.2 v
    exact ⟨w, hw, Subtype.ext (Prod.ext rfl h)⟩

variable (τ) in
/-- The pairing of a constant twisting with no twisting: its target is constant again. -/
abbrev constScalar : Pairing (τ.pullback (Conjugation.oneMap Y)) (trivialTwisting G Y' ℂ)
    (τ.pullback (Conjugation.oneMap (Y × Y')))
    (⟨ContinuousMap.id _, fun _ _ => rfl⟩ : EquivariantMap G (Y × Y') (Y × Y')) :=
  τ.scalarPairing (Conjugation.oneMap Y)

end ConjugationTwisting

end KTheory
