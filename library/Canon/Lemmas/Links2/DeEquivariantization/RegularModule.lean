/-
The regular module over the algebra of functions on a group is induced.
-/
import Canon.Lemmas.Links2.DeEquivariantization.InducedTensor

/-!
# The regular module over the algebra of functions

Let a finite group `G` act on a linear monoidal category `C`. The algebra of functions on `G` in the
equivariantization of `C`, as a module over itself, is induced from the unit object of `C`.

* `Published2.DeEquivariantization.ofElement M x`: the morphism from the regular module to `M` that
  belongs to the element `x` of `M`.
* `Published2.DeEquivariantization.regularHom he`: the morphism that sends a function to its values.
* `Published2.DeEquivariantization.isIso_regularHom`: it is an isomorphism.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

universe w v u

noncomputable section

namespace Published2.DeEquivariantization

section Element

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] {A : D} [MonObj A]

open MonObj in
private theorem mul_ofElement (M : Mod D A) (x : 𝟙_ D ⟶ M.X) :
    μ[A] ≫ (ρ_ A).inv ≫ A ◁ x ≫ ModObj.smul (M := A) (X := M.X) =
      A ◁ ((ρ_ A).inv ≫ A ◁ x ≫ ModObj.smul (M := A) (X := M.X)) ≫
        ModObj.smul (M := A) (X := M.X) := by
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, ModObj.mul_smul_self,
    associator_naturality_right_assoc, rightUnitor_tensor_inv_assoc, Iso.inv_hom_id_assoc,
    whiskerLeft_comp, whiskerLeft_comp, Category.assoc, Category.assoc]

/-- The morphism of modules from the regular module to `M` that sends the unit of `A` to the element
`x` of `M`. -/
def ofElement (M : Mod D A) (x : 𝟙_ D ⟶ M.X) : Mod.regular A ⟶ M :=
  Mod.Hom.mk' ((ρ_ A).inv ≫ A ◁ x ≫ ModObj.smul (M := A) (X := M.X)) (mul_ofElement M x)

open MonObj in
/-- The morphism sends the unit of `A` to the element. -/
theorem one_comp_ofElement (M : Mod D A) (x : 𝟙_ D ⟶ M.X) : η[A] ≫ (ofElement M x).hom = x := by
  change η[A] ≫ (ρ_ A).inv ≫ A ◁ x ≫ ModObj.smul (M := A) (X := M.X) = x
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, ModObj.one_smul_self,
    leftUnitor_naturality, unitors_equal, Iso.inv_hom_id_assoc]

open MonObj in
/-- A morphism from the regular module is determined by the image of the unit of `A`. -/
theorem eq_ofElement {M : Mod D A} (f : Mod.regular A ⟶ M) : f = ofElement M (η[A] ≫ f.hom) := by
  have key (g : A ⟶ M.X) (h : μ[A] ≫ g = A ◁ g ≫ ModObj.smul (M := A) (X := M.X)) :
      g = (ρ_ A).inv ≫ A ◁ (η[A] ≫ g) ≫ ModObj.smul (M := A) (X := M.X) := by
    rw [whiskerLeft_comp_assoc, ← h, MonObj.mul_one_assoc, Iso.inv_hom_id_assoc]
  exact Mod.hom_ext _ _ (key f.hom f.isModHom.smul_hom)

end Element

section Regular

variable {k : Type w} [Field k] {G : Type w} [Group G] [Finite G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [Preadditive C] [Linear k C] [HasFiniteBiproducts C] {a : GroupAction G C}
  [∀ g, (a.F g).Linear k] {F : Rep.FinDim k G ⥤ Equivariant a} [F.Monoidal]
  {e : ∀ V : Rep.FinDim k G, V.obj.V →ₗ[k] (𝟙_ C ⟶ (F.obj V).obj)}
  (he : Equivariant.IsRepEmbeddingVia F e)

/-- The morphism of modules that sends a function `f` on the group to the family of its values. -/
def regularHom : Mod.regular (F.mapMon.obj (Rep.FinDim.regularAlgebraMon k G)).X ⟶
    inducedModule he (𝟙_ C) :=
  ofElement (inducedModule he (𝟙_ C)) (Functor.LaxMonoidal.ε (Induction.toEquivariant a))

omit [∀ g, (a.F g).Linear k] in
private theorem whiskerLeft_unitMap_diagonalAction_π (g : G) :
    ((ρ_ (F.obj (Rep.FinDim.regularAlgebraMon k G).X).obj).inv ≫ _ ◁ Induction.unitMap a ≫
        diagonalAction (fun g => (a.F g).obj (𝟙_ C)) (value he)) ≫
          biproduct.π (fun g => (a.F g).obj (𝟙_ C)) g =
      value he g ≫ Functor.LaxMonoidal.ε (a.F g) := by
  rw [Category.assoc, Category.assoc, diagonalAction, biproduct.lift_π,
    whiskerLeft_comp_tensorHom_assoc, Induction.unitMap_π, MonoidalCategory.tensorHom_def,
    Category.assoc, leftUnitor_naturality, unitors_equal, rightUnitor_naturality_assoc,
    Iso.inv_hom_id_assoc]

/-- The component of the morphism at `g` is the value at `g`. -/
theorem regularHom_π (g : G) :
    (regularHom he).hom.1 ≫ biproduct.π (fun g => (a.F g).obj (𝟙_ C)) g =
      value he g ≫ Functor.LaxMonoidal.ε (a.F g) :=
  whiskerLeft_unitMap_diagonalAction_π he g

omit [∀ g, (a.F g).Linear k] in
/-- A morphism from the algebra of functions to the sum of the translates of the unit object that is
given by the values of the functions has an inverse. -/
private theorem exists_inverse
    {f : (F.obj (Rep.FinDim.regularAlgebraMon k G).X).obj ⟶ ⨁ fun g => (a.F g).obj (𝟙_ C)}
    (hf : ∀ g, f ≫ biproduct.π (fun g => (a.F g).obj (𝟙_ C)) g =
      value he g ≫ Functor.LaxMonoidal.ε (a.F g)) : ∃ i, f ≫ i = 𝟙 _ ∧ i ≫ f = 𝟙 _ := by
  have := Fintype.ofFinite G
  refine ⟨biproduct.desc fun g => Functor.OplaxMonoidal.η (a.F g) ≫ point e g, ?_, ?_⟩
  · rw [← Category.comp_id f, ← IsBilimit.total (biproduct.isBilimit _), Preadditive.comp_sum,
      Preadditive.sum_comp, ← sum_value_point he]
    refine Finset.sum_congr rfl fun g _ => ?_
    refine (congrArg (· ≫ _) ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (hf g)))).trans ?_
    refine (Category.assoc _ _ _).trans ((congrArg
      ((value he g ≫ Functor.LaxMonoidal.ε (a.F g)) ≫ ·) (biproduct.ι_desc _ g)).trans ?_)
    simp
  · refine biproduct.hom_ext' _ _ fun g => biproduct.hom_ext _ _ fun h => ?_
    rw [biproduct.ι_desc_assoc, Category.assoc, Category.assoc, hf, Category.comp_id]
    obtain rfl | hg := eq_or_ne g h
    · simp [point_value_self_assoc]
    · simp [point_value_of_ne_assoc he hg, biproduct.ι_π_ne _ hg]

/-- Every function on the group is given by its values: the morphism is an isomorphism. -/
theorem isIso_regularHom : IsIso (regularHom he) := by
  obtain ⟨i, h₁, h₂⟩ := exists_inverse he (regularHom_π he)
  have : IsIso (regularHom he).hom :=
    (Equivariant.isoMk ⟨(regularHom he).hom.1, i, h₁, h₂⟩ (regularHom he).hom.2).isIso_hom
  exact isIso_of_isIso_hom _

end Regular

end Published2.DeEquivariantization

end
