/-
Induced modules over the algebra of functions on a group in the proofs and officially.
-/
import Canon.Lemmas.Links2.Proofs.Equivariantization.InductionFunctor
import Canon.Lemmas.TensorCat.Gauging.Recovery.InducedModule
import Canon.Published2.DeEquivariantization.Induced

/-!
# Induced modules over the algebra of functions on a group

A finite group `G` acts on a linear monoidal category `C`. In the equivariantization of `C` the sum
of the translates of an object of `C` is a module over the algebra of functions on `G`. The proofs
describe its action by points of the algebra, one for each element of `G`; officially a function
acts on a translate by its value. The two agree when the points are the delta functions.

## Main definition

* `Published2.Links.EquivariantInduction.indModuleFunctorIso`: the two functors from `C` to the
  modules over the algebra of functions are isomorphic, by the identities of the sums of the
  translates.

## Main result

* `Published2.Links.EquivariantInduction.forall_indActHom_eq_iff`: the actions of the algebra of
  functions on the sums of translates agree exactly when the points are the delta functions.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat TensorCat.Gauging

universe v u w

noncomputable section

namespace Published2.Links.EquivariantInduction

private theorem comp_id_eq {C : Type u} [Category.{v} C] [MonoidalCategory C] {A M : C}
    {s s' : A ⊗ M ⟶ M} (h : s = s') : s ≫ 𝟙 M = A ◁ 𝟙 M ≫ s' := by
  simp [h]

/-- The action of `A` on a direct sum of objects that are isomorphic to the unit object determines
the morphisms from `A` to the unit object that describe it. -/
private theorem eq_of_sum_eq_diagonalAction {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [Preadditive C] {J : Type w} [DecidableEq J] [Fintype J] {P : J → C} [HasBiproduct P] {A : C}
    {v w : J → (A ⟶ 𝟙_ C)} (i : ∀ j, P j ≅ 𝟙_ C)
    (h : ∑ x, v x ▷ (⨁ P) ≫ (λ_ _).hom ≫ biproduct.π P x ≫ biproduct.ι P x =
      DeEquivariantization.diagonalAction P w) (j : J) : v j = w j := by
  have h1 : v j ▷ (⨁ P) ≫ (λ_ _).hom ≫ biproduct.π P j =
      (w j ⊗ₘ biproduct.π P j) ≫ (λ_ (P j)).hom := by
    have := congrArg (· ≫ biproduct.π P j) h
    simp only [DeEquivariantization.diagonalAction, biproduct.lift_π] at this
    rw [← this, Preadditive.sum_comp, Finset.sum_eq_single j]
    · simp
    · intro x _ hx
      simp only [Category.assoc, biproduct.ι_π_ne _ hx, comp_zero]
    · exact fun h => absurd (Finset.mem_univ j) h
  have h2 : v j ▷ P j = w j ▷ P j := by
    have := congrArg (A ◁ biproduct.ι P j ≫ · ≫ (λ_ (P j)).inv) h1
    simpa [MonoidalCategory.tensorHom_def, whisker_exchange_assoc] using this
  have key (v : A ⟶ 𝟙_ C) :
      v = (ρ_ A).inv ≫ A ◁ (i j).inv ≫ v ▷ P j ≫ 𝟙_ C ◁ (i j).hom ≫ (ρ_ _).hom := by
    rw [← whisker_exchange_assoc]
    simp
  rw [key (v j), h2, ← key (w j)]

variable {k : Type w} [Field k] {G : Type w} [Group G] [Fintype G] [DecidableEq G]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {a : GroupAction G C} {T : CentralFunctor (Rep.FinDim k G) (Equivariant a)}
  {e : ∀ V : Rep.FinDim k G, V.obj.V →ₗ[k]
    (𝟙_ C ⟶ ((T.toFunctor ⋙ Center.forget (Equivariant a)).obj V).obj)}
  (he : Equivariant.IsRepEmbeddingVia (T.toFunctor ⋙ Center.forget (Equivariant a)) e)
  {P : RegularPoints T}
  (hP : ∀ x, P.point x = e (Rep.FinDim.regularAlgebraMon k G).X (Pi.single x (1 : k) : G → k))

include hP in
/-- When the points are the delta functions, the coordinate of the algebra of functions at a group
element is the official evaluation at this element. -/
theorem copoint_eq_value (g : G) : P.copoint g = DeEquivariantization.value he g := by
  have key (x : G) : P.point x ≫ P.copoint g = P.point x ≫ DeEquivariantization.value he g := by
    refine (P.point_copoint x g).trans (Eq.trans ?_ ((congrArg (· ≫ _) (hP x)).trans
      (DeEquivariantization.comp_value he g (Pi.single x (1 : k) : G → k))).symm)
    change _ = (Pi.single x (1 : k) : G → k) g • 𝟙 (𝟙_ C)
    obtain rfl | h := eq_or_ne x g
    · rw [if_pos rfl, Pi.single_eq_same, one_smul]
    · rw [if_neg h, Pi.single_eq_of_ne' h, zero_smul]
  have h (f : T.regularAlgebra.X.obj ⟶ 𝟙_ C) : f = ∑ x, P.copoint x ≫ P.point x ≫ f := by
    simp only [← Category.assoc, ← Preadditive.sum_comp, P.sum_copoint_point, Category.id_comp]
  rw [h (P.copoint g), h (DeEquivariantization.value he g)]
  exact Finset.sum_congr rfl fun x _ => by rw [key]

variable [HasFiniteBiproducts C]

include hP in
/-- When the points are the delta functions, the action of the algebra of functions on the sum of
the translates of an object is the official one. -/
theorem indActHom_eq_diagonalAction (X : C) : P.indActHom X =
    DeEquivariantization.diagonalAction (Equivariant.indFamily a X)
      (DeEquivariantization.value he) := by
  refine biproduct.hom_ext _ _ fun g => Eq.trans ?_ (biproduct.lift_π _ _).symm
  refine Eq.trans ?_ (congrArg (fun v => (v ⊗ₘ biproduct.π (Equivariant.indFamily a X) g) ≫ _)
    (copoint_eq_value he hP g))
  rw [RegularPoints.indActHom, Preadditive.sum_comp, Finset.sum_eq_single g]
  · simp [MonoidalCategory.tensorHom_def]
  · intro x _ hx
    simp only [Category.assoc, biproduct.ι_π_ne _ hx, comp_zero]
  · exact fun h => absurd (Finset.mem_univ g) h

/-- **The actions agree exactly when the points are the delta functions.**  The action of the
algebra of functions in the proofs on the sum of the translates of each object is the official one
if and only if the chosen points of the algebra are the delta functions. -/
theorem forall_indActHom_eq_iff :
    (∀ X : C, P.indActHom X = DeEquivariantization.diagonalAction (Equivariant.indFamily a X)
        (DeEquivariantization.value he)) ↔
      ∀ x, P.point x = e (Rep.FinDim.regularAlgebraMon k G).X (Pi.single x (1 : k) : G → k) := by
  refine ⟨fun h x => ?_, fun hP => indActHom_eq_diagonalAction he hP⟩
  have hv : ∀ g, P.copoint g = DeEquivariantization.value he g :=
    eq_of_sum_eq_diagonalAction (fun g => (Functor.Monoidal.εIso (a.F g)).symm) (h (𝟙_ C))
  have h2 (f : 𝟙_ C ⟶ T.regularAlgebra.X.obj) : f = ∑ y, (f ≫ P.copoint y) ≫ P.point y := by
    simp only [Category.assoc, ← Preadditive.comp_sum, P.sum_copoint_point, Category.comp_id]
  have h3 (y : G) (f : G → k) : (e (Rep.FinDim.regularAlgebraMon k G).X f ≫ P.copoint y) ≫
      P.point y = f y • P.point y := by
    refine (congrArg (fun v => (_ ≫ v) ≫ P.point y) (hv y)).trans
      ((congrArg (· ≫ P.point y) (DeEquivariantization.comp_value he y f)).trans ?_)
    exact (Linear.smul_comp _ _ _ _ _ _).trans (congrArg _ (Category.id_comp _))
  refine Eq.symm ((h2 _).trans ((Finset.sum_congr rfl fun y _ => h3 y _).trans ?_))
  rw [Finset.sum_eq_single x]
  · rw [Pi.single_eq_same, one_smul]
  · intro y _ hy
    rw [Pi.single_eq_of_ne hy, zero_smul]
  · exact fun h => absurd (Finset.mem_univ x) h

variable [MonoidalPreadditive C] [∀ g, (a.F g).Linear k] [∀ g, (a.F g).Additive]

/-- **The functor to the modules over the algebra of functions.** Let a finite group `G` act by
linear functors on a linear monoidal category `C` with finite sums, and let `T` be a central functor
from the representations of `G` to the equivariantization of `C` whose underlying functor is
`V ↦ V ⊗ 𝟙`. The proofs choose points of the algebra of functions on `G`. If these are the delta
functions, as those of `TensorCat.Gauging.exists_regularPoints`, then the functor of the proofs from
`C` to the modules over this algebra is isomorphic to the official one. In particular, the induced
module of each object is the same in the proofs and officially. -/
def indModuleFunctorIso : P.indModuleFunctor ≅ DeEquivariantization.inducedFunctor he :=
  have h := indActHom_eq_diagonalAction he hP
  NatIso.ofComponents (fun X =>
    { hom := Mod.Hom.mk' (M := P.indModule X) (N := DeEquivariantization.inducedModule he X)
        ((EquivariantObject.equivalenceEquivariant a).inverse.map ((indFunctorIso a).hom.app X))
        (Equivariant.hom_ext (comp_id_eq (h X)))
      inv := Mod.Hom.mk' (M := DeEquivariantization.inducedModule he X) (N := P.indModule X)
        ((EquivariantObject.equivalenceEquivariant a).inverse.map ((indFunctorIso a).inv.app X))
        (Equivariant.hom_ext (comp_id_eq (h X).symm))
      hom_inv_id := Mod.hom_ext _ _ (Equivariant.hom_ext (Category.id_comp _))
      inv_hom_id := Mod.hom_ext _ _ (Equivariant.hom_ext (Category.id_comp _)) }) fun _ =>
    Mod.hom_ext _ _ (Equivariant.hom_ext ((Category.comp_id _).trans (Category.id_comp _).symm))

/-- On each object the isomorphism is the identity of the sum of the translates. -/
theorem indModuleFunctorIso_hom_app (X : C) : ((indModuleFunctorIso he hP).hom.app X).hom.1 =
    𝟙 (⨁ Equivariant.indFamily a X) :=
  rfl

end Published2.Links.EquivariantInduction
