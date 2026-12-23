/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.GCobordism.Proofs.Cylinders
import Canon.Topology.EilenbergMacLane.Pointed
import Mathlib.CategoryTheory.Iso

/-!
# The category of `G`-surfaces and `G`-cobordisms

Let `X` be a `K(G, 1)` with a base point.  The objects of the category `Cob^G` are the `G`-surfaces,
its morphisms are the equivalence classes of `G`-cobordisms, the composition is the gluing, and the
identities are the cylinders.

## Main definitions and results

* `HQFT.GCob E`: the category.
* `HQFT.GCob.hom_eq_hom_iff`, `HQFT.GCob.hom_comp_hom`, `HQFT.GCob.cyl_refl`: its morphisms, its
  composition and its identities.

## See more

* V. Turaev, A. Virelizier, *On 3-dimensional homotopy quantum field theory III*, §4.1.
-/

open scoped Manifold ContDiff
open Set CategoryTheory

universe v w

noncomputable section

namespace HQFT

variable {X : Type v} [TopologicalSpace X] {x : X} {G : Type w} [Group G]

namespace HomotopyXManifold

variable {n : ℕ} (S : HomotopyXManifold.{0} X x n)

/-- A homotopy X-manifold is that of each of its representatives. -/
def toRep (g : S.charClass.Rep) : S.XHomeomorph (S.rep g).toHomotopy where
  toDiffeomorph := Diffeomorph.refl (𝓡 n) S.M ∞
  isPreserving := ManifoldOrientation.isPreserving_id S.orientation
  image_basepoints := image_id _
  charClass_comp := (BasedMap.HomotopyClass.comap_of_eq_id _ (fun _ => rfl) _).trans g.2

/-- A representative of the class of a homotopy X-manifold. -/
def out : S.charClass.Rep :=
  ⟨_, (Quotient.exists_rep S.charClass).choose_spec⟩

/-- A homotopy X-manifold with a map in its class. -/
def strict : XManifold.{0} X x n :=
  S.rep S.out

/-- A homotopy X-manifold is that of its map. -/
def toStrict : S.XHomeomorph S.strict.toHomotopy :=
  S.toRep S.out

end HomotopyXManifold

/-- The **category `Cob^G`** of `G`-surfaces and `G`-cobordisms. -/
def GCob (_ : PointedEilenbergMacLaneOne G X x) : Type (max 1 v) :=
  HomotopyXManifold.{0} X x 2

namespace GCob

variable {E : PointedEilenbergMacLaneOne G X x} {R S T U : HomotopyXManifold.{0} X x 2}

/-- A `G`-surface as an object of the category. -/
def of (S : HomotopyXManifold.{0} X x 2) : GCob E :=
  S

/-- The equivalence of `G`-cobordisms. -/
instance setoid (S T : HomotopyXManifold.{0} X x 2) : Setoid (GCobordism S T) where
  r := GCobordism.IsEquivalent
  iseqv := ⟨.refl, .symm, .trans⟩

/-- The class of the gluings of two classes of `G`-cobordisms. -/
def comp (E : PointedEilenbergMacLaneOne G X x) : Quotient (setoid S T) → Quotient (setoid T U) →
    Quotient (setoid S U) :=
  Quotient.lift₂ (fun M N => ⟦(M.exists_isGluing N).choose⟧) fun M N M' N' h h' =>
    Quotient.sound ((M.exists_isGluing N).choose_spec.isEquivalent E.isEilenbergMacLaneOne
      (M'.exists_isGluing N').choose_spec h h')

/-- A gluing represents the composite. -/
theorem comp_mk {M : GCobordism S T} {N : GCobordism T U} {P : GCobordism S U}
    (h : M.IsGluing N P) : comp E ⟦M⟧ ⟦N⟧ = ⟦P⟧ :=
  Quotient.sound ((M.exists_isGluing N).choose_spec.isEquivalent E.isEilenbergMacLaneOne h
    (.refl M) (.refl N))

/-- The mapping cylinder of an isomorphism of `G`-surfaces. -/
def mappingCylinder (e : S.XHomeomorph T) : GCobordism S T :=
  .cylinder (e.trans T.toStrict) T.toStrict

/-- Every cylinder with identifications of its ends is a mapping cylinder. -/
theorem isEquivalent_mappingCylinder {M : XManifold.{0} X x 2} {a : S.XHomeomorph M.toHomotopy}
    {b : T.XHomeomorph M.toHomotopy} {e : S.XHomeomorph T}
    (h : ∀ s, b.toDiffeomorph (e.toDiffeomorph s) = a.toDiffeomorph s) :
    (mappingCylinder e).IsEquivalent (.cylinder a b) :=
  GCobordism.isEquivalent_cylinder fun s =>
    (T.toStrict.toDiffeomorph.symm_apply_apply _).trans (b.toDiffeomorph.toEquiv.symm_apply_eq.2
      (h s).symm).symm

/-- The composite with a mapping cylinder at the source. -/
theorem comp_mappingCylinder_left (e : R.XHomeomorph S) {W : XCobordism.{0} X x 2}
    (s : S.XHomeomorph W.xBase₀.toHomotopy) (t : T.XHomeomorph W.xBase₁.toHomotopy) :
    comp E ⟦mappingCylinder e⟧ ⟦.ofX W s t⟧ = ⟦.ofX W (e.trans s) t⟧ := by
  obtain ⟨P, hP, h⟩ := GCobordism.exists_isGluing_cylinder_left W (e.trans s) s t
  exact (congrArg (comp E · _) (Quotient.sound (isEquivalent_mappingCylinder fun _ => rfl))).trans
    ((comp_mk hP).trans (Quotient.sound h))

/-- The composite with a mapping cylinder at the target. -/
theorem comp_mappingCylinder_right (e : T.XHomeomorph U) {W : XCobordism.{0} X x 2}
    (s : S.XHomeomorph W.xBase₀.toHomotopy) (t : T.XHomeomorph W.xBase₁.toHomotopy) :
    comp E ⟦.ofX W s t⟧ ⟦mappingCylinder e⟧ = ⟦.ofX W s (e.symm.trans t)⟧ := by
  obtain ⟨P, hP, h⟩ := GCobordism.exists_isGluing_cylinder_right W (e.symm.trans t) s t
  exact (congrArg (comp E _) (Quotient.sound (isEquivalent_mappingCylinder (b := e.symm.trans t)
    fun s => congrArg t.toDiffeomorph (e.toDiffeomorph.symm_apply_apply s)))).trans
      ((comp_mk hP).trans (Quotient.sound h))

/-- Morphisms are classes of `G`-cobordisms, composites are gluings, identities are cylinders. -/
instance : Category (GCob E) where
  Hom S T := Quotient (setoid S T)
  id S := ⟦mappingCylinder (.refl S)⟧
  comp := comp E
  id_comp := by
    rintro S T ⟨M⟩
    obtain ⟨W, s, t, rfl⟩ := M.exists_ofX
    exact comp_mappingCylinder_left _ s t
  comp_id := by
    rintro S T ⟨M⟩
    obtain ⟨W, s, t, rfl⟩ := M.exists_ofX
    exact comp_mappingCylinder_right _ s t
  assoc := by
    rintro S T U V ⟨M⟩ ⟨N⟩ ⟨P⟩
    obtain ⟨A, B, Q, Q', h₁, h₂, h₃, h₄, h⟩ := GCobordism.exists_isGluing_assoc M N P
    exact ((congrArg (comp E · ⟦P⟧) (comp_mk h₁)).trans (comp_mk h₂)).trans
      ((congrArg (comp E ⟦M⟧) (comp_mk h₃)).trans ((comp_mk h₄).trans (Quotient.sound h))).symm

/-- The morphism that a `G`-cobordism represents. -/
def hom (M : GCobordism S T) : (of S : GCob E) ⟶ of T :=
  Quotient.mk _ M

/-- Every morphism is represented by a `G`-cobordism. -/
theorem exists_hom (f : (of S : GCob E) ⟶ of T) : ∃ M, hom M = f :=
  Quotient.exists_rep f

/-- `G`-cobordisms represent the same morphism exactly when they are equivalent. -/
theorem hom_eq_hom_iff {M M' : GCobordism S T} :
    (hom M : (of S : GCob E) ⟶ of T) = hom M' ↔ M.IsEquivalent M' :=
  Quotient.eq

/-- **The composition is the gluing.** -/
theorem hom_comp_hom {M : GCobordism S T} {N : GCobordism T U} {P : GCobordism S U}
    (h : M.IsGluing N P) : (hom M : (of S : GCob E) ⟶ of T) ≫ hom N = hom P :=
  comp_mk h

/-- The morphism of an isomorphism of `G`-surfaces. -/
def cyl (e : S.XHomeomorph T) : (of S : GCob E) ⟶ of T :=
  hom (mappingCylinder e)

/-- **The identities are the cylinders.** -/
theorem cyl_refl (S : HomotopyXManifold.{0} X x 2) : cyl (.refl S) = 𝟙 (of S : GCob E) :=
  rfl

end GCob

end HQFT

end
