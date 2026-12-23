/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.GarsideBaxter.DualArtin.LiftProd
import Canon.Published3.Coxeter.DualArtinLift

/-!
# The universal property of the dual Artin group, twice

The proofs on dual Artin groups take maps `F` from the whole Coxeter group to a group that are
multiplicative on an interval `[1, w]`.

## Main results

* `Published3.Links.DualArtinLift.isIntervalMul_iff`: this is the official condition on the
  restriction of `F` to the interval.
* `Published3.Links.DualArtinLift.dualArtinLift_eq`: the homomorphism of the dual Artin group is the
  official one of the restriction.
-/

namespace Published3.Links.DualArtinLift

variable {B W G : Type*} [Group W] [Group G] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {w : W}
  {F : W → G}

/-- A map is multiplicative on an interval when its restriction is, in the official sense. -/
theorem isIntervalMul_iff :
    GarsideBaxter.IsIntervalMul cs w F ↔
      Coxeter.IsIntervalMul cs fun u : GarsideBaxter.reflectionInterval cs w => F u := by
  refine ⟨fun h u v x hx hl => ?_, fun h a ha b hb hab hl => h ⟨a, ha⟩ ⟨b, hb⟩ ⟨_, hab⟩ rfl hl⟩
  have h1 := h u u.2 v v.2 (hx ▸ x.2) (hx ▸ hl)
  rwa [← hx] at h1

/-- The homomorphism of the dual Artin group that a map gives is the official one of its
restriction. -/
theorem dualArtinLift_eq (hF : GarsideBaxter.IsIntervalMul cs w F) :
    GarsideBaxter.dualArtinLift hF = Coxeter.dualArtinLift _ (isIntervalMul_iff.1 hF) :=
  rfl

end Published3.Links.DualArtinLift
