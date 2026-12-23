/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.GraphHQFT.SurgeryTheory
import Canon.Lemmas.FurtherTheory.GraphHQFT.FillingCobordism
import Canon.Lemmas.FurtherTheory.GraphHQFT.Uniqueness

/-!
# The vectors of a surgery theory

## Main definitions

* `FurtherTheory.GraphHQFT.fillingVector`: the vectors of a surgery theory, for graphs that fill a
  surface.

## Main results

* `FurtherTheory.GraphHQFT.exists_hom_bijective_of_presentations`: two surgery HQFTs of a crossed
  category are isomorphic, if all coloured graphs in closed connected manifolds have surgery
  presentations.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT
open scoped TensorProduct

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

section Fillings

variable {H : HQFT.{0} X x 2 k}
  (v : ∀ {M : XManifold.{0} X x 2} (P : Filling S φ M), P.graph.IsUpright → H.space M)

/-- The vectors of a surgery theory, for graphs that fill a surface. -/
def fillingVector {M : XManifold.{0} X x 2} (P : ColouredFilling S φ M) : H.space M :=
  v (P.cobordism (L := Model.emptyX X x 2) inferInstance) P.isFilling.2

variable {v}

/-- The vector of a graph that fills a surface is that of the coloured cobordism. -/
theorem fillingVector_filling {M : XManifold.{0} X x 2} (P : Filling S φ M)
    (hP : P.graph.IsUpright) : fillingVector v (P.filling inferInstance hP) = v P hP := by
  have key : ∀ {P Q : Filling S φ M}, P = Q → ∀ hP hQ, v P hP = v Q hQ := by
    rintro P _ rfl _ _
    rfl
  exact key (P.cobordism_filling _ hP) _ _

/-- They span the spaces and are respected by disjoint unions. -/
theorem isSpanning_fillingVector (hspan : ∀ M : XManifold.{0} X x 2,
      Submodule.span k {y | ∃ (P : Filling S φ M) (hP : P.graph.IsUpright), y = v P hP} = ⊤)
    (hunion : ∀ {M N L : XManifold.{0} X x 2} (U : M.DisjointUnion N L) (P : Filling S φ M)
      (hP : P.graph.IsUpright) (P' : Filling S φ N) (hP' : P'.graph.IsUpright)
      (Q : Filling S φ L) (hQ : Q.graph.IsUpright),
      (∃ U₀, Nonempty (ColouredCobordism.DisjointUnion U₀ (.ofXManifold U) P P' Q)) →
        H.tensorIso U (v Q hQ) = v P hP ⊗ₜ v P' hP') : IsSpanning H (fillingVector v) where
  span M := by
    refine le_antisymm le_top ((hspan M).ge.trans (Submodule.span_mono ?_))
    rintro _ ⟨P, hP, rfl⟩
    exact ⟨P.filling inferInstance hP, fillingVector_filling P hP⟩
  union U P P' Q D := hunion U _ _ _ _ _ _
    ⟨.ofXManifold (FieldTheoryResults.HQFTUnique.emptyUnion inferInstance inferInstance inferInstance),
      ⟨D.disjointUnion _ _ _ _⟩⟩

end Fillings

variable [PivotalCategoryB C] {D : k}

/-- **Two surgery HQFTs of a crossed category are isomorphic**, if all coloured graphs in closed
connected manifolds have surgery presentations. -/
theorem exists_hom_bijective_of_presentations {H H' : HQFT.{0} X x 2 k}
    (hQ : ∀ P : Filling S φ (Model.emptyX X x 2), P.graph.IsUpright → ConnectedSpace P.space.W →
      ∃ Q : SurgeryPresentation P.toXGraph, Nonempty (Q.Drawing φ))
    (hH : IsSurgeryHQFT S D φ H) (hH' : IsSurgeryHQFT S D φ H') :
    ∃ f : HQFT.Hom H H', ∀ M, Function.Bijective (f.app M) := by
  obtain ⟨-, hS, -, v, hspan, hpush, hunion, hclosed⟩ := hH
  obtain ⟨-, hS', -, v', hspan', hpush', hunion', hclosed'⟩ := hH'
  obtain ⟨N, J, hJ⟩ := hS.isModularGraded.isFusionGraded.exists_representativeSet
  refine (isSpanning_fillingVector hspan hunion).exists_hom_bijective
    (isSpanning_fillingVector hspan' hunion') (N := Model.emptyX X x 2) inferInstance
    (fun P hc => ?_) (fun W P Q D => hpush W _ _ _ _ ⟨D.composite _⟩)
    fun W P Q D => hpush' W _ _ _ _ ⟨D.composite _⟩
  obtain ⟨Q, ⟨D⟩⟩ := hQ (P.cobordism inferInstance) P.isFilling.2 hc
  exact (hclosed (P.cobordism _) P.isFilling.2 Q D N J hJ).trans
    (hclosed' (P.cobordism _) P.isFilling.2 Q D N J hJ).symm

end FurtherTheory.GraphHQFT

end
