/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.ConjugationContinuity
import Canon.Lemmas.KTheory.ProjectiveTwisting

/-!
# The twisting of a family of representations

A group that fixes a space pointwise and acts on a Hilbert space by a family of unitary
representations, one over each point, gives a twisting of the space.

## Main definitions

* `KTheory.FamilyRep`: a family of representations over a space that is fixed pointwise.
* `KTheory.FamilyRep.twisting`: its twisting.
-/

noncomputable section

open Topology

namespace KTheory

/-- A family of representations of a group on a Hilbert space over a space that it fixes
pointwise, moving the frames continuously. -/
structure FamilyRep (G X H : Type*) [Group G] [TopologicalSpace G] [TopologicalSpace X]
    [MulAction G X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  /-- The representation over each point. -/
  op : X → G →* unitary (H →L[ℂ] H)
  /-- The points are fixed. -/
  smul_eq : ∀ (g : G) (x : X), g • x = x
  /-- The frames move continuously. -/
  continuous_conj : Continuous fun q : G × (X × Frame H) => q.2.2.conj (op q.2.1 q.1)

namespace FamilyRep

variable {G X H : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H]

/-- The frames of the twisting of a family of representations. -/
def Frames (_s : FamilyRep G X H) : Type _ :=
  X × Frame H

variable (s : FamilyRep G X H)

instance : TopologicalSpace s.Frames :=
  inferInstanceAs (TopologicalSpace (X × Frame H))

instance : MulAction G s.Frames where
  smul g p := (p.1, p.2.conj (s.op p.1 g))
  one_smul := fun (x, f) => congrArg (Prod.mk x) (Subtype.ext (funext fun T => by
    change f.1 (star ((s.op x 1 : unitary (H →L[ℂ] H)) : H →L[ℂ] H) * T *
      ((s.op x 1 : unitary (H →L[ℂ] H)) : H →L[ℂ] H)) = f.1 T
    simp))
  mul_smul g g' := fun (x, f) => congrArg (Prod.mk x) (Subtype.ext (funext fun T => by
    change f.1 (star ((s.op x (g * g') : unitary (H →L[ℂ] H)) : H →L[ℂ] H) * T *
        ((s.op x (g * g') : unitary (H →L[ℂ] H)) : H →L[ℂ] H)) =
      f.1 (star ((s.op x g' : unitary (H →L[ℂ] H)) : H →L[ℂ] H) *
        (star ((s.op x g : unitary (H →L[ℂ] H)) : H →L[ℂ] H) * T *
          ((s.op x g : unitary (H →L[ℂ] H)) : H →L[ℂ] H)) *
          ((s.op x g' : unitary (H →L[ℂ] H)) : H →L[ℂ] H))
    simp only [map_mul, Submonoid.coe_mul, star_mul, mul_assoc]))

/-- The twisting of a family of representations: the product bundle, the group acting on the
fibre over each point by conjugation with its representation. -/
def twisting : CompactOperatorBundle G X H s.Frames where
  proj p := p.1
  continuous_proj := continuous_fst
  act p u := (p.1, p.2.act u)
  act_one p := Prod.ext rfl (Frame.act_one p.2)
  act_mul p u v := Prod.ext rfl (Frame.act_mul p.2 u v)
  proj_act _ _ := rfl
  exists_trivialization x := by
    refine ⟨Set.univ, isOpen_univ, Set.mem_univ x, Homeomorph.trans
      (Homeomorph.setCongr Set.preimage_univ) ((Homeomorph.Set.univ (X × Frame H)).trans
        ((Homeomorph.Set.univ X).symm.prodCongr (Homeomorph.refl (Frame H)))),
      fun p => rfl, fun p u h => rfl⟩
  proj_smul g p := (s.smul_eq g p.1).symm
  smul_act _ _ _ := rfl
  continuous_smul := (continuous_fst.comp continuous_snd).prodMk s.continuous_conj

end FamilyRep

end KTheory

end
