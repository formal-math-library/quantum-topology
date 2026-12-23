/-
The monoidal category of linked bordisms.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.SpinIso
import Canon.Other.Proofs.Lemmas.TQFT.LinkedBordism.Join

/-!
# The monoidal category of linked bordisms

The proofs of the Kauffman bracket field theory compose linked bordisms and put them side by side,
and compare the results up to equivalence.  So surfaces with a Lagrangian subspace and equivalence
classes of linked bordisms form a monoidal category under disjoint union.

## Main definitions

* `Published2.Links.LinkedSurface`: the objects, with the instances `Category` and
  `MonoidalCategory`.
* `Published2.Links.LinkedSurface.homMk M`: the morphism of a linked bordism.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory Canon

noncomputable section

namespace Published2.Links

/-- The surfaces of the proofs with a Lagrangian subspace, as the objects of the category of linked
bordisms. -/
def LinkedSurface : Type _ := ExtendedSurface

namespace LinkedSurface

/-- A diffeomorphism that preserves the orientations and the Lagrangian subspaces. -/
structure SurfaceIso (S T : ExtendedSurface) where
  /-- The diffeomorphism. -/
  toDiffeomorph : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier
  isOrientationPreserving :
    IsOrientationPreserving S.surface.orientation T.surface.orientation toDiffeomorph
  preservesLagrangian : ExtendedSurface.PreservesLagrangian toDiffeomorph

namespace SurfaceIso

variable {S T U S' T' : ExtendedSurface}

@[ext]
theorem ext {g h : SurfaceIso S T} (e : ∀ x, g.toDiffeomorph x = h.toDiffeomorph x) : g = h := by
  obtain ⟨φ, _, _⟩ := g
  obtain ⟨ψ, _, _⟩ := h
  obtain rfl : φ = ψ := Diffeomorph.ext e
  rfl

/-- The identity. -/
def refl (S : ExtendedSurface) : SurfaceIso S S :=
  ⟨Diffeomorph.refl _ _ _, isOrientationPreserving_id _, LinkedBordism.preservesLagrangian_refl S⟩

/-- The composite. -/
def trans (g : SurfaceIso S T) (h : SurfaceIso T U) : SurfaceIso S U :=
  ⟨g.toDiffeomorph.trans h.toDiffeomorph,
    g.isOrientationPreserving.trans_diffeomorph h.isOrientationPreserving,
    ExtendedSurface.preservesLagrangian_trans g.preservesLagrangian h.preservesLagrangian⟩

/-- The inverse. -/
def symm (g : SurfaceIso S T) : SurfaceIso T S :=
  ⟨g.toDiffeomorph.symm, g.isOrientationPreserving.symm_diffeomorph, g.preservesLagrangian.symm⟩

/-- The disjoint union. -/
def sumCongr (g : SurfaceIso S T) (h : SurfaceIso S' T') :
    SurfaceIso (S.disjointUnion S') (T.disjointUnion T') :=
  ⟨g.toDiffeomorph.sumCongr h.toDiffeomorph,
    g.isOrientationPreserving.sumMap h.isOrientationPreserving
      (g.toDiffeomorph.mdifferentiable (by simp)) (h.toDiffeomorph.mdifferentiable (by simp)),
    ExtendedSurface.preservesLagrangian_sumCongr g.preservesLagrangian h.preservesLagrangian⟩

/-- The exchange of two surfaces. -/
def sumComm (S T : ExtendedSurface) : SurfaceIso (S.disjointUnion T) (T.disjointUnion S) :=
  ⟨Diffeomorph.sumComm (𝓡 2) _ ∞ _, isOrientationPreserving_sumComm _ _ (n := ∞),
    ExtendedSurface.preservesLagrangian_sumComm S T⟩

/-- The change of brackets. -/
def sumAssoc (S T U : ExtendedSurface) :
    SurfaceIso ((S.disjointUnion T).disjointUnion U) (S.disjointUnion (T.disjointUnion U)) :=
  ⟨Diffeomorph.sumAssoc (𝓡 2) _ ∞ _ _, isOrientationPreserving_sumAssoc _ _ _ (n := ∞) (by simp),
    ExtendedSurface.preservesLagrangian_sumAssoc S T U⟩

/-- The removal of an empty surface on the right. -/
def sumEmpty (S : ExtendedSurface) : SurfaceIso (S.disjointUnion ExtendedSurface.empty) S :=
  ⟨Diffeomorph.sumEmpty (𝓡 2) S.surface.carrier
      (M' := ExtendedSurface.empty.surface.carrier) ∞,
    isOrientationPreserving_sumEmpty _ _ (n := ∞) (by simp),
    ExtendedSurface.preservesLagrangian_sumEmpty S⟩

/-- The removal of an empty surface on the left. -/
def emptySum (S : ExtendedSurface) : SurfaceIso (ExtendedSurface.empty.disjointUnion S) S :=
  (sumComm _ S).trans (sumEmpty S)

end SurfaceIso

/-- Equivalence of linked bordisms. -/
def bordismSetoid (S T : ExtendedSurface) : Setoid (LinkedBordism S T) where
  r := LinkedBordism.IsEquivalent
  iseqv := ⟨.refl, .symm, .trans⟩

/-- The cylinder of a diffeomorphism. -/
def cylinder {S T : ExtendedSurface} (g : SurfaceIso S T) : LinkedBordism S T :=
  LinkedBordism.cylinder g.toDiffeomorph g.isOrientationPreserving

instance category : Category LinkedSurface where
  Hom S T := Quotient (bordismSetoid S T)
  id S := Quotient.mk _ (cylinder (SurfaceIso.refl S))
  comp f g := Quotient.map₂ LinkedBordism.comp
    (fun _ _ h _ _ h' => LinkedBordism.IsEquivalent.comp h h') f g
  id_comp := by rintro S T ⟨M⟩; exact Quotient.sound (LinkedBordism.cylinder_refl_comp M)
  comp_id := by rintro S T ⟨M⟩; exact Quotient.sound (LinkedBordism.comp_cylinder_refl M)
  assoc := by
    rintro S T U R ⟨M⟩ ⟨N⟩ ⟨P⟩
    exact Quotient.sound (LinkedBordism.comp_assoc M N P)

/-- A surface as an object. -/
def of (S : ExtendedSurface) : LinkedSurface := S

variable {S T U S' T' U' : ExtendedSurface}

/-- The morphism of a linked bordism. -/
def homMk (M : LinkedBordism S T) : of S ⟶ of T :=
  Quotient.mk (bordismSetoid S T) M

theorem homMk_surjective : Function.Surjective (homMk : LinkedBordism S T → (of S ⟶ of T)) :=
  Quotient.mk_surjective

/-- The morphism of a diffeomorphism. -/
def ofIso (g : SurfaceIso S T) : of S ⟶ of T :=
  homMk (cylinder g)

@[simp]
theorem ofIso_refl (S : ExtendedSurface) : ofIso (SurfaceIso.refl S) = 𝟙 (of S) :=
  rfl

theorem ofIso_comp_ofIso (g : SurfaceIso S T) (h : SurfaceIso T U) :
    ofIso g ≫ ofIso h = ofIso (g.trans h) :=
  Quotient.sound (LinkedBordism.cylinder_comp_cylinder _ _ _ _ h.preservesLagrangian)

/-- The isomorphism of a diffeomorphism. -/
@[simps]
def isoMk (g : SurfaceIso S T) : of S ≅ of T where
  hom := ofIso g
  inv := ofIso g.symm
  hom_inv_id := by
    rw [ofIso_comp_ofIso, ← ofIso_refl]
    exact congrArg ofIso (SurfaceIso.ext fun x => g.toDiffeomorph.symm_apply_apply x)
  inv_hom_id := by
    rw [ofIso_comp_ofIso, ← ofIso_refl]
    exact congrArg ofIso (SurfaceIso.ext fun x => g.toDiffeomorph.apply_symm_apply x)

/-- The disjoint union of two morphisms. -/
def sumHom (f : of S ⟶ of T) (g : of S' ⟶ of T') :
    of (S.disjointUnion S') ⟶ of (T.disjointUnion T') :=
  Quotient.map₂ LinkedBordism.sum
    (fun _ _ h _ _ h' => LinkedBordism.IsEquivalent.sum h h') f g

theorem sumHom_ofIso (g : SurfaceIso S T) (h : SurfaceIso S' T') :
    sumHom (ofIso g) (ofIso h) = ofIso (g.sumCongr h) :=
  (Quotient.sound (LinkedBordism.cylinder_sum_cylinder _ _ _ _
    (g.sumCongr h).isOrientationPreserving)).symm

theorem sumHom_id (S T : ExtendedSurface) :
    sumHom (𝟙 (of S)) (𝟙 (of T)) = 𝟙 (of (S.disjointUnion T)) := by
  rw [← ofIso_refl, ← ofIso_refl, sumHom_ofIso, ← ofIso_refl]
  refine congrArg ofIso (SurfaceIso.ext ?_)
  rintro (x | x) <;> rfl

theorem sumHom_comp (f : of S ⟶ of T) (g : of T ⟶ of U) (f' : of S' ⟶ of T') (g' : of T' ⟶ of U') :
    sumHom (f ≫ g) (f' ≫ g') = sumHom f f' ≫ sumHom g g' := by
  obtain ⟨M, rfl⟩ := homMk_surjective f
  obtain ⟨N, rfl⟩ := homMk_surjective g
  obtain ⟨M', rfl⟩ := homMk_surjective f'
  obtain ⟨N', rfl⟩ := homMk_surjective g'
  exact Quotient.sound (LinkedBordism.sum_comp_sum M N M' N')

theorem sumHom_comm (f : of S ⟶ of T) (g : of S' ⟶ of T') :
    sumHom f g ≫ ofIso (SurfaceIso.sumComm T T') =
      ofIso (SurfaceIso.sumComm S S') ≫ sumHom g f := by
  obtain ⟨M, rfl⟩ := homMk_surjective f
  obtain ⟨N, rfl⟩ := homMk_surjective g
  exact Quotient.sound (LinkedBordism.sum_comp_cylinder_sumComm M N)

theorem sumHom_sumEmpty (f : of S ⟶ of T) :
    sumHom f (𝟙 (of ExtendedSurface.empty)) ≫ ofIso (SurfaceIso.sumEmpty T) =
      ofIso (SurfaceIso.sumEmpty S) ≫ f := by
  obtain ⟨M, rfl⟩ := homMk_surjective f
  exact Quotient.sound (LinkedBordism.sum_comp_cylinder_sumEmpty M)

theorem sumHom_emptySum (f : of S ⟶ of T) :
    sumHom (𝟙 (of ExtendedSurface.empty)) f ≫ ofIso (SurfaceIso.emptySum T) =
      ofIso (SurfaceIso.emptySum S) ≫ f := by
  rw [SurfaceIso.emptySum, SurfaceIso.emptySum, ← ofIso_comp_ofIso, ← ofIso_comp_ofIso,
    ← Category.assoc, sumHom_comm, Category.assoc, sumHom_sumEmpty, Category.assoc]

theorem ofIso_sumAssoc_pentagon (W X Y Z : ExtendedSurface) :
    sumHom (ofIso (SurfaceIso.sumAssoc W X Y)) (𝟙 (of Z)) ≫
        ofIso (SurfaceIso.sumAssoc W (X.disjointUnion Y) Z) ≫
          sumHom (𝟙 (of W)) (ofIso (SurfaceIso.sumAssoc X Y Z)) =
      ofIso (SurfaceIso.sumAssoc (W.disjointUnion X) Y Z) ≫
        ofIso (SurfaceIso.sumAssoc W X (Y.disjointUnion Z)) := by
  rw [← ofIso_refl, ← ofIso_refl]
  simp only [sumHom_ofIso, ofIso_comp_ofIso]
  refine congrArg ofIso (SurfaceIso.ext ?_)
  rintro (((x | x) | x) | x) <;> rfl

theorem ofIso_sumAssoc_triangle (X Y : ExtendedSurface) :
    ofIso (SurfaceIso.sumAssoc X ExtendedSurface.empty Y) ≫
        sumHom (𝟙 (of X)) (ofIso (SurfaceIso.emptySum Y)) =
      sumHom (ofIso (SurfaceIso.sumEmpty X)) (𝟙 (of Y)) := by
  rw [← ofIso_refl, ← ofIso_refl]
  simp only [sumHom_ofIso, ofIso_comp_ofIso]
  refine congrArg ofIso (SurfaceIso.ext ?_)
  rintro ((x | x) | x)
  · rfl
  · exact isEmptyElim (α := ExtendedSurface.empty.surface.carrier) x
  · rfl

instance monoidalCategoryStruct : MonoidalCategoryStruct LinkedSurface where
  tensorObj S T := ExtendedSurface.disjointUnion S T
  whiskerLeft S _ _ g := sumHom (𝟙 S) g
  whiskerRight f T := sumHom f (𝟙 T)
  tensorHom f g := sumHom f g
  tensorUnit := ExtendedSurface.empty
  associator S T U := isoMk (SurfaceIso.sumAssoc S T U)
  leftUnitor S := isoMk (SurfaceIso.emptySum S)
  rightUnitor S := isoMk (SurfaceIso.sumEmpty S)

instance monoidalCategory : MonoidalCategory LinkedSurface :=
  .ofTensorHom
    (id_tensorHom_id := sumHom_id)
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ => (sumHom_comp f₁ g₁ f₂ g₂).symm)
    (associator_naturality := fun f g h => by
      obtain ⟨M, rfl⟩ := homMk_surjective f
      obtain ⟨N, rfl⟩ := homMk_surjective g
      obtain ⟨P, rfl⟩ := homMk_surjective h
      exact Quotient.sound (LinkedBordism.sum_comp_cylinder_sumAssoc M N P))
    (leftUnitor_naturality := sumHom_emptySum)
    (rightUnitor_naturality := sumHom_sumEmpty)
    (pentagon := ofIso_sumAssoc_pentagon)
    (triangle := ofIso_sumAssoc_triangle)

end LinkedSurface

end Published2.Links

end
