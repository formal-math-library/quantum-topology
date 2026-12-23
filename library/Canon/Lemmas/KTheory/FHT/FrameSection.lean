/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.ConstantFrames
import Canon.Lemmas.KTheory.FHT.RingIsotopy

/-!
# Maps of twistings from a section of frames near the unit

A section of frames over the exponential of a ball of the Lie algebra, equivariant up to a
splitting at its value at `0`, gives maps of twistings out of constant ones over all maps into
that neighbourhood of the unit, and continuous families of them over continuous families.

## Main definitions

* `KTheory.ConjugationTwisting.IsFrameSection`: equivariant sections of frames near the unit.

## Main results

* `KTheory.ConjugationTwisting.IsFrameSection.exists_bundleMap`: maps of twistings.
* `KTheory.ConjugationTwisting.IsFrameSection.exists_family`: families of maps of twistings.
-/

open Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace KTheory.ConjugationTwisting

open CompactOperatorBundle

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G] {H P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P]

/-- A **section of frames near the unit**: a continuous map `s` of the ball of radius `r` of the
Lie algebra to the frames, over the exponential, through a frame `p` with splitting `π` and
equivariant up to it. -/
structure IsFrameSection (τ : CompactOperatorBundle G (Conjugation G) H P) (r : ℝ) (p : P)
    (π : G →* unitary (H →L[ℂ] H)) (s : lieSubmodule G → P) : Prop where
  /-- It is continuous on the ball. -/
  continuousOn : ContinuousOn s (ball 0 r)
  /-- It lies over the exponential. -/
  proj_eq : ∀ X, ‖X‖ < r → τ.proj (s X) = Conjugation.mk (expGroup X)
  /-- At `0` it is the base frame. -/
  map_zero : s 0 = p
  /-- `π` moves the base frame as the group does. -/
  smul_base : ∀ g, g • p = τ.act p (π g)
  /-- It is equivariant up to `π`. -/
  smul_eq : ∀ (g : G) X, ‖X‖ < r → g • s X = τ.act (s (adjointLinear g X)) (π g)

namespace IsFrameSection

variable {τ : CompactOperatorBundle G (Conjugation G) H P} {r : ℝ} {p : P}
  {π : G →* unitary (H →L[ℂ] H)} {s : lieSubmodule G → P}

/-- The base frame lies over the unit. -/
theorem proj_base (hs : IsFrameSection τ r p π s) (hr : 0 < r) :
    τ.proj p = Conjugation.mk 1 := by
  rw [← hs.map_zero, hs.proj_eq 0 (by simpa using hr)]
  refine congrArg Conjugation.mk (injective_toMatrix ?_)
  rw [toMatrix_expGroup]
  exact (by simp : NormedSpace.exp ((0 : lieSubmodule G) : Matrix n n ℂ) = 1)

variable {Y Z : Type*} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z] {b : EquivariantMap G Z (Conjugation G)}

/-- **A continuous family of maps to the neighbourhood of the unit gives a family of maps of
twistings** out of the constant twisting: `(y, p u) ↦ (k t y, s (w t y) u)`. -/
theorem exists_family {T : Type*} [TopologicalSpace T] (hs : IsFrameSection τ r p π s) (hr : 0 < r)
    (k : EquivariantMap G (Y × WithTrivialAction G T) Z)
    (w : Y × WithTrivialAction G T → lieSubmodule G) (hwc : Continuous w)
    (hw : ∀ x, ‖w x‖ < r) (hwg : ∀ (g : G) x, w (g • x) = adjointLinear g (w x))
    (hwk : ∀ x, b.1 (k.1 x) = Conjugation.mk (expGroup (w x))) :
    ∃ F : T → τ.PullbackFrames (Conjugation.oneMap Y) → τ.PullbackFrames b,
      (∀ t, IsBundleMap (τ.pullback (Conjugation.oneMap Y)) (τ.pullback b)
        (fun y => k.1 (y, WithTrivialAction.mk t)) (F t)) ∧
      Continuous (fun q : τ.PullbackFrames (Conjugation.oneMap Y) × T => F q.2 q.1) ∧
      ∀ (t : T) (q : τ.PullbackFrames (Conjugation.oneMap Y)) (u : unitary (H →L[ℂ] H)),
        q.1.2 = τ.act p u → (F t q).1 = (k.1 (q.1.1, WithTrivialAction.mk t),
          τ.act (s (w (q.1.1, WithTrivialAction.mk t))) u) :=
  τ.exists_bundleMap_family (fun _ => (hs.proj_base hr).symm) hs.smul_base k
    (σ := fun x => s (w x))
    (hs.continuousOn.comp_continuous hwc fun x => mem_ball_zero_iff.2 (hw x))
    (fun x => (hs.proj_eq _ (hw x)).trans (hwk x).symm)
    fun g x => by rw [hs.smul_eq g _ (hw x), hwg]

/-- **A map to the neighbourhood of the unit gives a map of twistings.** -/
theorem exists_bundleMap (hs : IsFrameSection τ r p π s) (hr : 0 < r) (k : EquivariantMap G Y Z)
    (w : Y → lieSubmodule G) (hwc : Continuous w) (hw : ∀ x, ‖w x‖ < r)
    (hwg : ∀ (g : G) x, w (g • x) = adjointLinear g (w x))
    (hwk : ∀ x, b.1 (k.1 x) = Conjugation.mk (expGroup (w x))) :
    ∃ F : τ.PullbackFrames (Conjugation.oneMap Y) → τ.PullbackFrames b,
      IsBundleMap (τ.pullback (Conjugation.oneMap Y)) (τ.pullback b) k.1 F ∧
      ∀ (q : τ.PullbackFrames (Conjugation.oneMap Y)) (u : unitary (H →L[ℂ] H)),
        q.1.2 = τ.act p u → (F q).1 = (k.1 q.1.1, τ.act (s (w q.1.1)) u) := by
  obtain ⟨F, hF, -, hFv⟩ := hs.exists_family (T := PUnit.{1}) hr
    ⟨k.1.comp ⟨Prod.fst, continuous_fst⟩, fun g x => k.2 g x.1⟩ (fun x => w x.1)
    (hwc.comp continuous_fst) (fun x => hw x.1) (fun g x => hwg g x.1) fun x => hwk x.1
  exact ⟨F PUnit.unit, hF PUnit.unit, hFv PUnit.unit⟩

omit [ContinuousSMul G Y] [ContinuousSMul G Z] in
/-- A map of twistings out of a constant one is determined by its values at the base frame. -/
theorem bundleMap_ext (hs : IsFrameSection τ r p π s) (hr : 0 < r)
    {F F' : τ.PullbackFrames (Conjugation.oneMap Y) → τ.PullbackFrames b}
    (h : ∀ (q : τ.PullbackFrames (Conjugation.oneMap Y)) (u : unitary (H →L[ℂ] H)),
      q.1.2 = τ.act p u → (F q).1 = (F' q).1)
    (q : τ.PullbackFrames (Conjugation.oneMap Y)) : F q = F' q := by
  obtain ⟨u, hu⟩ := τ.exists_act_eq p q.1.2 ((hs.proj_base hr).trans q.2)
  exact Subtype.ext (h q u hu.symm)

end IsFrameSection

end KTheory.ConjugationTwisting
