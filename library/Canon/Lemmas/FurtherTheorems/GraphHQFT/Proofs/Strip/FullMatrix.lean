/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.MarkedSurface.ExistsCylinder
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Bead.Entry
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.CompositeMat
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Identity.CylinderComposites
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Identity.CylinderSame
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Lone.Same
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Lone.Weight
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Tied.Composite
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Tied.Conjugate
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Tied.Stabilise

/-!
# The matrix of any coloured cobordism

Coupons without arcs are taken out of a coloured cobordism; their colours are scalars.

## Main definitions

* `FurtherTheory.GraphHQFT.ColouredCobordism.fullMat`: the matrix with these scalars.

## Main results

* `FurtherTheory.GraphHQFT.ColouredCobordism.fullMat_eq_of_sameMorphism`
* `FurtherTheory.GraphHQFT.ColouredCobordism.Composite.fullMat_eq`
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT HQFT.StateSum Matrix
open TopologicalSpace (Clopens)
open scoped Manifold

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsAdditiveSpherical k C] {γ : Grading G C} [RightRigidCategory γ.GCentre]
  [PivotalCategoryB γ.GCentre] {S : BraidedGCrossed k G γ.GCentre}
  {T : PointedEilenbergMacLaneOne G X x} {L M N : ColouredSurface S T.fundamentalGroupEquiv}
  (hS : IsGCentreConstruction γ S) (R : Reps k γ) [Nonempty R.Label]

namespace ColouredCobordism

/-- **The matrix of a coloured cobordism**, in which coupons without arcs are scalars. -/
def fullMat (P : ColouredCobordism M N) (a : Frame M) (b : Frame N) :
    Matrix (b.State R) (a.State R) k :=
  (Weight.scalar S T.fundamentalGroupEquiv).total P.toColouredXGraph • P.tied.mat hS R a b

omit [PivotalCategoryB C] [IsAdditiveSpherical k C] [RightRigidCategory C]
  [PivotalCategoryB γ.GCentre] in
/-- Every coupon that is left has an arc. -/
theorem isTied_tied (P : ColouredCobordism M N) : P.tied.graph.IsTied := fun c =>
  not_forall.1 (P.graph.not_isLone_dropLone c)

variable {hS R} (hR : IsStandard hS R)

include hR

/-- If every coupon has an arc, this is the matrix of the cobordism. -/
theorem fullMat_eq_mat {P : ColouredCobordism M N} (hP : P.graph.IsTied) (a b) :
    P.fullMat hS R a b = P.mat hS R a b := by
  have h : (Weight.scalar S T.fundamentalGroupEquiv).total P.toColouredXGraph = 1 :=
    Finset.prod_eq_one fun c _ => dif_neg fun hc => by
      obtain ⟨top, h⟩ := hP c
      exact h (hc top)
  rw [fullMat, h, one_smul]
  exact ((tied_same hP).mat_eq hR P.isTied_tied).symm

section

variable {P : ColouredCobordism M N} {a : Frame M} {b : Frame N}

/-- Stabilisation, if coupons without arcs are taken out. -/
theorem mat_tied_stabilise {Γ : RibbonGraph P.space} (J : P.graph.Insertion Γ)
    (h : Disjoint P.points Γ.support) {s t}
    (hst : P.CarriesEnds ⟨P.toColouredXGraph.stabilise J h, s, t⟩ id
      fun _ _ _ _ _ _ g => ∃ e, g = eqToIso e) :
    (ColouredCobordism.mk (P.toColouredXGraph.stabilise J h) s t).tied.mat hS R a b =
      P.tied.mat hS R a b := by
  have H := P.exists_tied_stabilise J h hst
  generalize (ColouredCobordism.mk (P.toColouredXGraph.stabilise J h) s t).tied = Q at H ⊢
  obtain ⟨h', s', t', rfl, hst'⟩ := H
  exact (mat_stabilise (P := P.tied) hR J.dropLone h' s' t' hst' P.isTied_tied :)

/-- Conjugation, if coupons without arcs are taken out. -/
theorem mat_tied_conjugateOn {κ : G} {D : Clopens P.space.W}
    (hD : Disjoint (D : Set P.space.W) ((𝓡∂ (2 + 1)).boundary P.space.W)) {s t}
    (hst : P.CarriesEnds ⟨P.toColouredXGraph.conjugateOn κ D, s, t⟩ id
      fun _ _ _ _ _ _ g => ∃ e, g = eqToIso e) :
    (ColouredCobordism.mk (P.toColouredXGraph.conjugateOn κ D) s t).tied.mat hS R a b =
      P.tied.mat hS R a b := by
  have H := exists_tied_conjugateOn κ P hst
  generalize (ColouredCobordism.mk (P.toColouredXGraph.conjugateOn κ D) s t).tied = Q at H ⊢
  obtain ⟨s', t', rfl, hst'⟩ := H
  rw [eq_conjugateOn κ hD (P := P.tied) hst']
  exact mat_conjugateOn (P := P.tied) hR κ hD P.isTied_tied

end

/-- **Coloured cobordisms that represent the same morphism have the same matrix.** -/
theorem fullMat_eq_of_sameMorphism {P Q : ColouredCobordism M N} (h : P.SameMorphism Q) (a b) :
    Q.fullMat hS R a b = P.fullMat hS R a b := by
  refine congrArg₂ (· • ·) ((Weight.scalar S _).total_eq_of_sameMorphism h).symm ?_
  induction h with
  | rel P Q h =>
    obtain ⟨f, h⟩ | ⟨Γ, J, h, s, t, rfl, hst⟩ | ⟨κ, D, s, t, -, hD, rfl, hst⟩ := h
    exacts [(Same.tied ⟨f, h⟩).mat_eq hR P.isTied_tied, mat_tied_stabilise hR J h hst,
      mat_tied_conjugateOn hR hD hst]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih'.trans ih

/-- **The matrix of a composite** is the product of those of both parts. -/
theorem Composite.fullMat_eq {P : ColouredCobordism L M} {P' : ColouredCobordism M N}
    {Q : ColouredCobordism L N} (D : P.Composite P' Q) (a : Frame L) (b : Frame M) (c : Frame N) :
    Q.fullMat hS R a c = P'.fullMat hS R b c * P.fullMat hS R a b := by
  obtain ⟨D'⟩ := D.nonempty_tied
  rw [fullMat, D'.mat_eq hR P.isTied_tied P'.isTied_tied a b c,
    (Weight.scalar S _).total_composite D, fullMat, fullMat, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, mul_comm (Weight.total _ _)]

end ColouredCobordism

namespace ColouredSurface

/-- A cylinder over a coloured surface. -/
def chosenCylinder (M : ColouredSurface S T.fundamentalGroupEquiv) : ColouredCobordism M M :=
  M.exists_cylinder.choose

omit [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C]
  [PivotalCategoryB γ.GCentre] in
theorem nonempty_chosenCylinder (M : ColouredSurface S T.fundamentalGroupEquiv) :
    Nonempty M.chosenCylinder.Cylinder :=
  M.exists_cylinder.choose_spec

end ColouredSurface

namespace ColouredCobordism

variable {hS R} (hR : IsStandard hS R)

include hR

/-- All cylinders have the same matrix. -/
theorem fullMat_cylinder {W : ColouredCobordism M M} (h : W.Cylinder) (a b) :
    W.fullMat hS R a b = M.chosenCylinder.fullMat hS R a b := by
  obtain ⟨h'⟩ := M.nonempty_chosenCylinder
  obtain ⟨f, e⟩ := h'.same h
  exact fullMat_eq_of_sameMorphism hR (.isomorphism f e) a b

/-- The matrix of a cylinder does nothing on the incoming side. -/
theorem fullMat_mul_cylinder (P : ColouredCobordism M N) (a a' b) :
    P.fullMat hS R a' b * M.chosenCylinder.fullMat hS R a a' = P.fullMat hS R a b := by
  obtain ⟨P', W, Q, h, ⟨hW⟩, ⟨D⟩, h'⟩ := P.exists_cylinder_composite
  rw [← fullMat_eq_of_sameMorphism hR h, ← fullMat_eq_of_sameMorphism hR h,
    ← fullMat_eq_of_sameMorphism hR h' a b, D.fullMat_eq hR a a' b, fullMat_cylinder hR hW]

/-- The matrix of a cylinder does nothing on the outgoing side. -/
theorem cylinder_mul_fullMat (P : ColouredCobordism M N) (a b b') :
    N.chosenCylinder.fullMat hS R b b' * P.fullMat hS R a b = P.fullMat hS R a b' := by
  obtain ⟨P', W, Q, h, ⟨hW⟩, ⟨D⟩, h'⟩ := P.exists_composite_cylinder
  rw [← fullMat_eq_of_sameMorphism hR h, ← fullMat_eq_of_sameMorphism hR h,
    ← fullMat_eq_of_sameMorphism hR h' a b', D.fullMat_eq hR a b b', fullMat_cylinder hR hW]

end ColouredCobordism

end FurtherTheory.GraphHQFT

end
