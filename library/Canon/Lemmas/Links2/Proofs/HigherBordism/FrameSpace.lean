/-
The frame spaces of tangential structures on bordisms.
-/
import Canon.Other.Proofs.HigherCategory.Bordism.Structured

/-!
# Tangential structures of homeomorphic frame spaces

In the proofs a tangential structure on bordisms is given by a space of frames with an action of the
orthogonal group.  Frame spaces with an equivariant homeomorphism between them give the same
structured bordisms.

## Main definitions

* `Published2.Links.HigherBordism.gammaSpaceMap`: a map of kinds of structures gives a map of the
  spaces of bordisms with such structures.
* `Published2.Links.HigherBordism.pBordStructuredIso`: the isomorphism of the spaces of structured
  bordisms given by an equivariant homeomorphism of the frame spaces.
-/

open CategoryTheory Opposite Canon Canon.Bordism

noncomputable section

namespace Published2.Links.HigherBordism

variable {n : ℕ}

/-- The effect of a map of kinds of structures on a family of bordisms with a structure. -/
def mapStr {S S' : FamilyPresheaf n} (α : S ⟶ S') {m : ℕ} {k : Fin n → ℕ} {a : SimplexCategory}
    (σ : StructuredFamily S m k a) : StructuredFamily S' m k a :=
  ⟨σ.family, α.app _ σ.str⟩

/-- Maps of kinds of structures commute with reindexing. -/
theorem mapStr_reindex {S S' : FamilyPresheaf n} (α : S ⟶ S') {m m' : ℕ} {k k' : Fin n → ℕ}
    {a b : SimplexCategory} (σ : StructuredFamily S m k b) (φ : Fin m → Option (Fin m'))
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b) :
    mapStr α (σ.reindex φ g f) = (mapStr α σ).reindex φ g f :=
  congrArg (Sigma.mk (σ.family.reindex φ g f)) (NatTrans.naturality_apply α _ σ.str)

/-- An isomorphism of kinds of structures and its inverse. -/
theorem mapStr_mapStr {S S' : FamilyPresheaf n} (α : S ≅ S') {m : ℕ} {k : Fin n → ℕ}
    {a : SimplexCategory} (σ : StructuredFamily S m k a) : mapStr α.inv (mapStr α.hom σ) = σ :=
  congrArg (Sigma.mk σ.family) (α.hom_inv_id_app_apply _ σ.str)

/-- A map of kinds of structures on families of manifolds gives a map of the spaces of bordisms with
such structures. -/
def gammaSpaceMap {S S' : FamilyPresheaf n} (α : S ⟶ S') :
    StructuredFamily.gammaSpace S ⟶ StructuredFamily.gammaSpace S' where
  app _ :=
    { app := fun _ => ↾fun σ => mapStr α σ
      naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun σ => mapStr_reindex α σ _ _ _ }
  naturality _ _ _ := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun σ =>
    mapStr_reindex α σ _ _ _)

/-- An isomorphism of kinds of structures gives an isomorphism of the spaces of bordisms. -/
def gammaSpaceIso {S S' : FamilyPresheaf n} (α : S ≅ S') :
    StructuredFamily.gammaSpace S ≅ StructuredFamily.gammaSpace S' where
  hom := gammaSpaceMap α.hom
  inv := gammaSpaceMap α.inv
  hom_inv_id := NatTrans.ext (funext fun _ => NatTrans.ext (funext fun _ =>
    ConcreteCategory.hom_ext _ _ fun σ => mapStr_mapStr α σ))
  inv_hom_id := NatTrans.ext (funext fun _ => NatTrans.ext (funext fun _ =>
    ConcreteCategory.hom_ext _ _ fun σ => mapStr_mapStr α.symm σ))

section Frames

variable {P Q : Type} [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) P]
  [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) Q]

/-- The effect of an equivariant map of frame spaces on the classes of frames and bases. -/
def classMap (e : P → Q) (he : ∀ (g : Matrix.orthogonalGroup (Fin n) ℝ) u, e (g • u) = g • e u) :
    Quotient (structureClassSetoid (n := n) P) → Quotient (structureClassSetoid (n := n) Q) :=
  Quotient.map (fun x => (e x.1, x.2)) fun _ _ ⟨g, h₁, h₂⟩ => ⟨g, by rw [← he, h₁], h₂⟩

variable [TopologicalSpace P] [TopologicalSpace Q]

/-- The tangential structure given by an equivariant homeomorphism of the frame spaces. -/
def mapStructure (e : P ≃ₜ Q)
    (he : ∀ (g : Matrix.orthogonalGroup (Fin n) ℝ) u, e (g • u) = g • e u)
    {a : SimplexCategory} {T : Set (Point n a.len)} (σ : TangentialStructure P T) :
    TangentialStructure Q T := by
  have hcls : ∀ p u v, classMap e he (σ.cls p) = Quotient.mk _ (u, v) →
      ∃ w, σ.cls p = Quotient.mk _ (w, v) := fun p u v h => by
    obtain ⟨⟨w, v'⟩, hw⟩ := Quotient.exists_rep (σ.cls p)
    rw [← hw] at h
    obtain ⟨g, h₁, h₂⟩ := Quotient.exact h
    exact ⟨g • w, hw.symm.trans (Quotient.sound ⟨g, rfl, h₂⟩)⟩
  exact
    { cls := fun p => classMap e he (σ.cls p)
      continuous_cls := (continuous_quot_lift _ (continuous_quot_mk.comp
        ((e.continuous.comp continuous_fst).prodMk continuous_snd))).comp σ.continuous_cls
      linearIndependent := fun p u v h => by
        obtain ⟨w, hw⟩ := hcls p u v h
        exact σ.linearIndependent p w v hw
      span_eq := fun p u v h => by
        obtain ⟨w, hw⟩ := hcls p u v h
        exact σ.span_eq p w v hw }

/-- Going to another frame space and back changes nothing. -/
theorem mapStructure_mapStructure (e : P ≃ₜ Q)
    (he : ∀ (g : Matrix.orthogonalGroup (Fin n) ℝ) u, e (g • u) = g • e u)
    (he' : ∀ (g : Matrix.orthogonalGroup (Fin n) ℝ) u, e.symm (g • u) = g • e.symm u)
    {a : SimplexCategory} {T : Set (Point n a.len)} (σ : TangentialStructure P T) :
    mapStructure e.symm he' (mapStructure e he σ) = σ :=
  TangentialStructure.ext <| funext fun p => by
    show classMap e.symm he' (classMap e he (σ.cls p)) = σ.cls p
    induction σ.cls p using Quotient.inductionOn with | _ x =>
    exact congrArg (Quotient.mk _) (Prod.ext (e.symm_apply_apply x.1) rfl)

/-- An equivariant homeomorphism of the frame spaces gives isomorphic kinds of tangential
structures. -/
def tangentialStructureIso (e : P ≃ₜ Q)
    (he : ∀ (g : Matrix.orthogonalGroup (Fin n) ℝ) u, e (g • u) = g • e u) :
    tangentialStructure (n := n) P ≅ tangentialStructure Q :=
  have he' : ∀ (g : Matrix.orthogonalGroup (Fin n) ℝ) u, e.symm (g • u) = g • e.symm u :=
    fun g u => e.injective (by rw [he, e.apply_symm_apply, e.apply_symm_apply])
  { hom := { app := fun T => ↾fun σ : TangentialStructure P T.unop.2 => mapStructure e he σ }
    inv := { app := fun T => ↾fun σ : TangentialStructure Q T.unop.2 => mapStructure e.symm he' σ }
    hom_inv_id := NatTrans.ext (funext fun T => ConcreteCategory.hom_ext _ _
      fun σ : TangentialStructure P T.unop.2 => mapStructure_mapStructure e he he' σ)
    inv_hom_id := NatTrans.ext (funext fun T => ConcreteCategory.hom_ext _ _
      fun σ : TangentialStructure Q T.unop.2 => mapStructure_mapStructure e.symm he' he σ) }

/-- **Frame spaces.**  An equivariant homeomorphism of two frame spaces gives an isomorphism of the
spaces of bordisms with the tangential structures. -/
def pBordStructuredIso (e : P ≃ₜ Q)
    (he : ∀ (g : Matrix.orthogonalGroup (Fin n) ℝ) u, e (g • u) = g • e u) :
    PBordStructured n P ≅ PBordStructured n Q :=
  gammaSpaceIso (tangentialStructureIso e he)

end Frames

end Published2.Links.HigherBordism

end
