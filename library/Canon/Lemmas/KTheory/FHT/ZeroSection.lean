/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ThomClass.ThomHomomorphism
import Canon.Lemmas.KTheory.ExteriorProduct

/-!
# Push-forwards along zero sections and exterior products

The push-forward along the zero section of a trivialised tubular neighbourhood is the extension by
zero of any exterior product with the Thom class.

## Main results

* `KTheory.CompactOperatorBundle.isTubularPushforward_tubularPushforward`: it is such an extension.
* `KTheory.CompactOperatorBundle.tubularPushforward_eq`: its value from a product.
-/

noncomputable section

open Topology

namespace KTheory.CompactOperatorBundle

variable {G X Y Z V H H' P Q : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  [TopologicalSpace Z] [T2Space Z] [MulAction G Z] [ContinuousSMul G Z]
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [MulAction G V] [ContinuousSMul G V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H'] [Nontrivial H']
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace Q] [MulAction G Q]
  {τ : CompactOperatorBundle G X H P} {σ : CompactOperatorBundle G Y H' Q} {q : V → ℝ}
  {b : EquivariantMap G Z X} {j : EquivariantMap G (Y × V) Z} (hj : IsOpenEmbedding j.1)
  (κ : Pairing σ (trivialTwisting G V ℂ)
    (τ.pullback (⟨b.1.comp j.1, fun g y => (congrArg b.1 (j.2 g y)).trans (b.2 g (j.1 y))⟩ :
      EquivariantMap G (Y × V) X))
    (⟨ContinuousMap.id _, fun _ _ => rfl⟩ : EquivariantMap G (Y × V) (Y × V)))
  (S : SpinorModule G V q) (c : σ.twistedK)

/-- The push-forward along a zero section is a push-forward. -/
theorem isTubularPushforward_tubularPushforward :
    τ.IsTubularPushforward b j hj κ S c.1 (τ.tubularPushforward b j hj κ S c).1 :=
  ⟨_, κ.isProduct_exteriorProduct IsHomeomorph.id c S.compactThomClass, rfl⟩

variable {hj κ S c} in
/-- A class that is the push-forward along a zero section is a push-forward. -/
theorem isTubularPushforward_of_eq {x : (τ.pullback b).twistedK}
    (hx : τ.tubularPushforward b j hj κ S c = x) : τ.IsTubularPushforward b j hj κ S c.1 x.1 :=
  hx ▸ isTubularPushforward_tubularPushforward hj κ S c

/-- The push-forward along a zero section from a product with the Thom class. -/
theorem tubularPushforward_eq {z} (hz : κ.IsProduct c.1 S.thomClass z) :
    (τ.tubularPushforward b j hj κ S c).1 = τ.pushOpen _ b j (fun _ => rfl) hj z :=
  congrArg (τ.pushOpen _ b j (fun _ => rfl) hj) ((κ.existsUnique_isProduct IsHomeomorph.id c.2
    S.augmentation_thomClass_eq_zero).unique
      (κ.isProduct_exteriorProduct IsHomeomorph.id c S.compactThomClass) hz)

end KTheory.CompactOperatorBundle
