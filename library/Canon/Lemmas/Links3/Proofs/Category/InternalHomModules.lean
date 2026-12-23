import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory.InternalHom.Rigid
import Canon.Other.Proofs.Lemmas.Category.InternalEnd.Algebra
import Canon.Published3.ModuleCategory.InternalHomComparison
import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# The functor to modules over the internal endomorphisms: two versions that agree

Let a rigid monoidal category `C` act on a category `M`, and let `U` be a right adjoint of the
functor `X ↦ X ⊙ₗ m`.  A proof in the library makes each `U n` a right module over the algebra
`U m`, and makes `U` a module functor.  Any such `U` is isomorphic to the official functor
`Hom(m, -)`, by one isomorphism that carries the evaluations to the evaluations.  Along it the
proof's algebra, modules and structure maps are the official ones.
-/

universe v v₁ u u₁

open CategoryTheory MonoidalCategory MonoidalLeftAction Functor.LaxLeftLinear

open scoped MonObj RightMod

noncomputable section

namespace Published3.Links.InternalHomModules

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {M : Type u₁} [Category.{v₁} M]
  [MonoidalLeftAction C M] {m : M} {U : M ⥤ C} (adj : actionRight C m ⊣ U)

/-- The internal Homs out of `m` that a right adjoint of `X ↦ X ⊙ₗ m` gives. -/
def internalHoms (n : M) : TensorCat.InternalHom C m n where
  obj := U.obj n
  homEquiv Z := adj.homEquiv Z n
  homEquiv_naturality f g := adj.homEquiv_naturality_left f g

/-- The proof's structure maps are the official comparison maps of the internal Homs that the
adjunction gives. -/
theorem lineator_hom_eq [RigidCategory C] (c : C) (n : M) :
    (Canon.InternalEnd.lineator adj c n).hom = internalHomComparison (internalHoms adj) c n := by
  have h (k : M) : (internalHoms adj k).ev = Canon.InternalEnd.ev adj k := by
    change (adj.homEquiv (U.obj k) k).symm (𝟙 (U.obj k)) = adj.counit.app k
    simp [Adjunction.homEquiv_counit]
  refine Canon.InternalEnd.ext adj ((Canon.InternalEnd.lineator_ev adj c n).trans ?_)
  have h' := TensorCat.Ostrik.tau_ev (internalHoms adj) c n
  rw [h, h] at h'
  exact h'.symm

variable [HasInternalHom C M]

/-- The isomorphism between a right adjoint of `X ↦ X ⊙ₗ m` and the official `Hom(m, -)`. -/
def homIso : U ≅ internalHomFunctor C m :=
  adj.rightAdjointUniq (internalHomAdjunction C m)

/-- The isomorphism carries the evaluation to the evaluation. -/
theorem homIso_ev (n : M) :
    (homIso adj).hom.app n ⊵ₗ m ≫ Canon.InternalEnd.ev (internalHomAdjunction C m) n =
      Canon.InternalEnd.ev adj n :=
  adj.rightAdjointUniq_hom_app_counit (internalHomAdjunction C m) n

/-- Two morphisms into `Hom(m, n)` agree if they agree after the evaluation. -/
theorem hom_eq {X : C} {n : M} {f g : X ⟶ (internalHomFunctor C m).obj n}
    (h : f ⊵ₗ m ≫ Canon.InternalEnd.ev (internalHomAdjunction C m) n =
      g ⊵ₗ m ≫ Canon.InternalEnd.ev (internalHomAdjunction C m) n) : f = g :=
  Canon.InternalEnd.ext (internalHomAdjunction C m) h

/-- The isomorphism carries the unit of the proof's algebra to the official unit. -/
theorem one_homIso :
    Canon.InternalEnd.one adj ≫ (homIso adj).hom.app m = internalHomOne C m := by
  refine hom_eq ?_
  rw [comp_actionHomLeft, Category.assoc, homIso_ev, Canon.InternalEnd.one_ev]
  exact (Canon.InternalEnd.transpose_ev (internalHomAdjunction C m) _).symm

/-- The isomorphism carries the proof's composition to the official composition. -/
theorem act_homIso (n : M) :
    Canon.InternalEnd.act adj n ≫ (homIso adj).hom.app n =
      ((homIso adj).hom.app n ⊗ₘ (homIso adj).hom.app m) ≫ internalHomMul C m m n := by
  have h : internalHomMul C m m n ⊵ₗ m ≫ Canon.InternalEnd.ev (internalHomAdjunction C m) n =
      (αₗ _ _ m).hom ≫ (internalHomFunctor C m).obj n ⊴ₗ
        Canon.InternalEnd.ev (internalHomAdjunction C m) m ≫
          Canon.InternalEnd.ev (internalHomAdjunction C m) n :=
    Canon.InternalEnd.transpose_ev (internalHomAdjunction C m) _
  refine hom_eq ?_
  rw [comp_actionHomLeft, Category.assoc, homIso_ev, comp_actionHomLeft, Category.assoc, h,
    MonoidalCategory.tensorHom_def, comp_actionHomLeft, Category.assoc, whiskerLeft_actionHomLeft,
    whiskerRight_actionHomLeft]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← actionHomRight_comp_assoc, homIso_ev, ← action_exchange_assoc, homIso_ev]
  exact Canon.InternalEnd.act_ev adj n

/-- The proof's functor to modules is the official one: the isomorphism of the right adjoints, an
isomorphism of the algebras `U m` and `Hom(m, m)`, is for each `n` one of the modules that the two
functors attach to `n`, and it commutes with the maps that they attach to a morphism. -/
theorem toModules_homIso :
    Canon.InternalEnd.one adj ≫ (homIso adj).hom.app m = internalHomOne C m ∧
    (∀ n : M, ((Canon.InternalEnd.toModules adj).obj n).act ≫ (homIso adj).hom.app n =
      ((homIso adj).hom.app n ⊗ₘ (homIso adj).hom.app m) ≫
        ((internalHomModFunctor C m).obj n).act) ∧
    ∀ {n n' : M} (f : n ⟶ n'),
      ((Canon.InternalEnd.toModules adj).map f).hom ≫ (homIso adj).hom.app n' =
        (homIso adj).hom.app n ≫ ((internalHomModFunctor C m).map f).hom :=
  ⟨one_homIso adj, act_homIso adj, fun f => (homIso adj).hom.naturality f⟩

/-- The isomorphism carries the proof's structure maps to those of the official functor
`Hom(m, -)`. -/
theorem lineator_homIso [RigidCategory C] (c : C) (n : M) :
    (Canon.InternalEnd.lineator adj c n).hom ≫ (homIso adj).hom.app (c ⊙ₗ n) =
      c ◁ (homIso adj).hom.app n ≫ μₗ (internalHomFunctor C m) c n := by
  have h : μₗ (internalHomFunctor C m) c n ⊵ₗ m ≫
      Canon.InternalEnd.ev (internalHomAdjunction C m) (c ⊙ₗ n) =
        (αₗ c ((internalHomFunctor C m).obj n) m).hom ≫
          c ⊴ₗ Canon.InternalEnd.ev (internalHomAdjunction C m) n :=
    Canon.InternalEnd.transpose_ev (internalHomAdjunction C m) _
  refine hom_eq ?_
  rw [comp_actionHomLeft, Category.assoc, homIso_ev, Canon.InternalEnd.lineator_ev]
  refine Eq.trans ?_ (congrArg ((c ◁ (homIso adj).hom.app n) ⊵ₗ m ≫ ·) h.symm |>.trans ?_)
  · simp only [whiskerLeft_actionHomLeft, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← actionHomRight_comp, homIso_ev]
  · rw [← Category.assoc]
    exact congrArg (· ≫ _) (comp_actionHomLeft _ _ _).symm

/-- The proof's functor to modules and the official one have the same structure maps, along the
isomorphism of the right adjoints. -/
theorem toModulesμIso_homIso [RigidCategory C] (c : C) (n : M) :
    (Canon.InternalEnd.toModulesμIso adj c n).hom.hom ≫ (homIso adj).hom.app (c ⊙ₗ n) =
      c ◁ (homIso adj).hom.app n ≫ ((internalHomModFunctorLeftLinear C m).μₗ c n).hom :=
  lineator_homIso adj c n

end Published3.Links.InternalHomModules

end
