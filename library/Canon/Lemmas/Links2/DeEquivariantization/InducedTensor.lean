/-
Tensor products of induced modules over the algebra of functions on a group.
-/
import Canon.Lemmas.Links2.DeEquivariantization.FreeTensor
import Canon.Published2.DeEquivariantization.Induced
import Canon.Published2.Induction.LaxMonoidal
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# Tensor products of induced modules

Let a finite group `G` act on a linear monoidal category `C`, and let `A` be the algebra of
functions on `G` in the equivariantization of `C`. The tensor product over `A` of the modules
induced from `X` and `Y` is the module induced from `X ⊗ Y`.

* `Published2.DeEquivariantization.diagonalHom a X Y`: the morphism from the induced object of `X ⊗
  Y` to the tensor product of the induced objects.
* `Published2.DeEquivariantization.diagonalClass he X Y`: its class in the tensor product over `A`.
* `Published2.DeEquivariantization.isIso_diagonalClass`: the latter is an isomorphism.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

universe w v u

noncomputable section

namespace Published2.DeEquivariantization

variable {k : Type w} [Field k] {G : Type w} [Group G] [Finite G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [Preadditive C] [Linear k C] {a : GroupAction G C}
  {F : Rep.FinDim k G ⥤ Equivariant a} [F.Monoidal]
  {e : ∀ V : Rep.FinDim k G, V.obj.V →ₗ[k] (𝟙_ C ⟶ (F.obj V).obj)}

section Point

open Classical in
variable (e) in
/-- The element of the algebra of functions that belongs to the function with the value one at `x`
and zero elsewhere. -/
def point (x : G) : 𝟙_ C ⟶ (F.obj (Rep.FinDim.regularAlgebraMon k G).X).obj :=
  e (Rep.FinDim.regularAlgebraMon k G).X (Pi.single x (1 : k) : G → k)

variable (he : Equivariant.IsRepEmbeddingVia F e)

/-- The function with the value one at `x` and zero elsewhere has the value one at `x`. -/
@[reassoc]
theorem point_value_self (x : G) : point e x ≫ value he x = 𝟙 _ := by
  classical
  refine (comp_value he x _).trans ((congrArg (· • 𝟙 (𝟙_ C)) ?_).trans (one_smul k _))
  exact Pi.single_eq_same (M := fun _ : G => k) x 1

/-- The function with the value one at `x` and zero elsewhere has the value zero at `y ≠ x`. -/
@[reassoc]
theorem point_value_of_ne {x y : G} (h : x ≠ y) : point e x ≫ value he y = 0 := by
  classical
  refine (comp_value he y _).trans ((congrArg (· • 𝟙 (𝟙_ C)) ?_).trans (zero_smul k _))
  exact Pi.single_eq_of_ne (M := fun _ : G => k) h.symm 1

/-- Every function is the sum of its values times the functions that are one at a single point. -/
theorem sum_value_point [Fintype G] : ∑ x, value he x ≫ point e x = 𝟙 _ := by
  classical
  refine (he.2.1 _ _).1 (LinearMap.pi_ext' (R := k) (φ := fun _ : G => k) fun y =>
    LinearMap.ext_ring ?_)
  change point e y ≫ _ = point e y ≫ _
  rw [Preadditive.comp_sum, Category.comp_id, Finset.sum_eq_single y, point_value_self_assoc]
  · exact fun x _ hx => by rw [point_value_of_ne_assoc he hx.symm, zero_comp]
  · exact fun h => (h (Finset.mem_univ y)).elim

variable [MonoidalPreadditive C]

include he in
/-- Two morphisms out of the tensor product of the algebra of functions with an object agree if they
agree on the functions that are one at a single point. -/
theorem hom_ext_point {X Y : C} {f g : (F.obj (Rep.FinDim.regularAlgebraMon k G).X).obj ⊗ X ⟶ Y}
    (h : ∀ x, point e x ▷ X ≫ f = point e x ▷ X ≫ g) : f = g := by
  have := Fintype.ofFinite G
  rw [← Category.id_comp f, ← Category.id_comp g, ← id_whiskerRight, ← sum_value_point he,
    sum_whiskerRight, Preadditive.sum_comp, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [comp_whiskerRight_assoc, h, comp_whiskerRight_assoc]

include he in
/-- Two morphisms out of a tensor product with the algebra of functions in the middle agree if they
agree on the functions that are one at a single point. -/
theorem hom_ext_point_middle {X Y Z : C}
    {f g : (X ⊗ (F.obj (Rep.FinDim.regularAlgebraMon k G).X).obj) ⊗ Y ⟶ Z}
    (h : ∀ x, (X ◁ point e x) ▷ Y ≫ f = (X ◁ point e x) ▷ Y ≫ g) : f = g := by
  have := Fintype.ofFinite G
  rw [← Category.id_comp f, ← Category.id_comp g, ← id_whiskerRight, ← whiskerLeft_id,
    ← sum_value_point he, whiskerLeft_sum, sum_whiskerRight, Preadditive.sum_comp,
    Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [whiskerLeft_comp, comp_whiskerRight_assoc, h, comp_whiskerRight_assoc]

end Point

section Act

variable (he : Equivariant.IsRepEmbeddingVia F e) [MonoidalPreadditive C]

/-- The function that is one at `x` and zero elsewhere acts on a direct sum over the group as the
projection to the summand of `x`. -/
theorem point_diagonalAction (P : G → C) [HasBiproduct P] (x : G) :
    point e x ▷ (⨁ P) ≫ diagonalAction P (value he) =
      (λ_ (⨁ P)).hom ≫ biproduct.π P x ≫ biproduct.ι P x := by
  refine biproduct.hom_ext _ _ fun g => ?_
  rw [Category.assoc, diagonalAction, biproduct.lift_π, Category.assoc, Category.assoc,
    whiskerRight_comp_tensorHom_assoc]
  obtain rfl | hg := eq_or_ne x g
  · rw [point_value_self, biproduct.ι_π_self, Category.comp_id, id_tensorHom, leftUnitor_naturality]
  · rw [point_value_of_ne he hg, biproduct.ι_π_ne _ hg, MonoidalPreadditive.zero_tensor, zero_comp,
      comp_zero, comp_zero]

include he in
/-- Let the functions that are one at a single point `x` act on `P` from the right as `p x` and on
`Q` from the left as `q x`. Then a morphism out of `P ⊗ Q` does not distinguish the two actions of
the algebra exactly if it does not distinguish `p x` and `q x`. -/
theorem balanced_iff_point {P Q Z : C}
    {r : P ⊗ (F.obj (Rep.FinDim.regularAlgebraMon k G).X).obj ⟶ P}
    {s : (F.obj (Rep.FinDim.regularAlgebraMon k G).X).obj ⊗ Q ⟶ Q} {p : G → (P ⟶ P)}
    {q : G → (Q ⟶ Q)} (hr : ∀ x, P ◁ point e x ≫ r = (ρ_ P).hom ≫ p x)
    (hs : ∀ x, point e x ▷ Q ≫ s = (λ_ Q).hom ≫ q x) (f : P ⊗ Q ⟶ Z) :
    r ▷ Q ≫ f = (α_ _ _ _).hom ≫ P ◁ s ≫ f ↔ ∀ x, p x ▷ Q ≫ f = P ◁ q x ≫ f := by
  have h₁ (x : G) : (P ◁ point e x) ▷ Q ≫ r ▷ Q ≫ f = (ρ_ P).hom ▷ Q ≫ p x ▷ Q ≫ f := by
    rw [← comp_whiskerRight_assoc, hr, comp_whiskerRight_assoc]
  have h₂ (x : G) : (P ◁ point e x) ▷ Q ≫ (α_ _ _ _).hom ≫ P ◁ s ≫ f =
      (ρ_ P).hom ▷ Q ≫ P ◁ q x ≫ f := by
    rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, hs, whiskerLeft_comp_assoc,
      triangle_assoc]
  refine ⟨fun h x => ?_, fun h => hom_ext_point_middle he fun x => ?_⟩
  · rw [← cancel_epi ((ρ_ P).hom ▷ Q), ← h₁, ← h₂, h]
  · rw [h₁, h₂, h]

end Act

section Diagonal

open Functor.LaxMonoidal (ε μ)
open Functor.OplaxMonoidal (η δ)
open Induction (permuteIso tensorMap tensorMap_π)

variable {G : Type w} [Group G] [Finite G] {C : Type u} [Category.{v} C] [Preadditive C]
  [MonoidalCategory C] [HasFiniteBiproducts C] (T : GroupAction G C) (X Y : C)

/-- The isomorphism for `h` that permutes the summands, on the summand of `g`. -/
theorem map_ι_permuteIso (h g : G) :
    (T.F h).map (biproduct.ι (fun g => (T.F g).obj X) g) ≫ (permuteIso T X h).hom =
      (T.γ h g).hom.app X ≫ biproduct.ι (fun g => (T.F g).obj X) (h * g) :=
  Induction.map_ι_structureIso T.toCategoryGroupAction X h g

/-- The morphism from the induced object of a tensor product to the tensor product of the induced
objects that is given on the summand of `g` by the monoidal structure of `T_g`. -/
def diagonalMap :
    (⨁ fun g => (T.F g).obj (X ⊗ Y)) ⟶ (⨁ fun g => (T.F g).obj X) ⊗ ⨁ fun g => (T.F g).obj Y :=
  biproduct.desc fun g => δ (T.F g) X Y ≫
    (biproduct.ι (fun g => (T.F g).obj X) g ⊗ₘ biproduct.ι (fun g => (T.F g).obj Y) g)

@[reassoc]
theorem ι_diagonalMap (g : G) :
    biproduct.ι (fun g => (T.F g).obj (X ⊗ Y)) g ≫ diagonalMap T X Y = δ (T.F g) X Y ≫
      (biproduct.ι (fun g => (T.F g).obj X) g ⊗ₘ biproduct.ι (fun g => (T.F g).obj Y) g) :=
  biproduct.ι_desc _ _

/-- This morphism commutes with the isomorphisms that permute the summands. -/
theorem map_diagonalMap (h : G) :
    (T.F h).map (diagonalMap T X Y) ≫
        δ (T.F h) _ _ ≫ ((permuteIso T X h).hom ⊗ₘ (permuteIso T Y h).hom) =
      (permuteIso T (X ⊗ Y) h).hom ≫ diagonalMap T X Y := by
  refine Induction.hom_ext_map (F := T.F h) fun g => ?_
  rw [← Functor.map_comp_assoc, ι_diagonalMap, reassoc_of% map_ι_permuteIso, ι_diagonalMap,
    Functor.map_comp_assoc, reassoc_of% T.γ_app_tensor h g, ← Functor.OplaxMonoidal.δ_natural_assoc,
    tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, map_ι_permuteIso, map_ι_permuteIso]

/-- The two morphisms between the induced object of the tensor product and the tensor product of the
induced objects compose to the identity of the former. -/
theorem diagonalMap_tensorMap [MonoidalPreadditive C] :
    diagonalMap T X Y ≫ tensorMap T X Y = 𝟙 _ := by
  refine biproduct.hom_ext' _ _ fun g => biproduct.hom_ext _ _ fun h => ?_
  rw [ι_diagonalMap_assoc, Category.assoc, Category.assoc, Category.comp_id, tensorMap_π,
    tensorHom_comp_tensorHom_assoc]
  obtain rfl | hg := eq_or_ne g h
  · simp
  · simp [biproduct.ι_π_ne _ hg]

variable {X Y} [MonoidalPreadditive C]

/-- The diagonal morphism commutes with the projection to the summand of `x`. -/
theorem diagonalMap_whiskerRight (x : G) :
    diagonalMap T X Y ≫ (biproduct.π (fun g => (T.F g).obj X) x ≫
        biproduct.ι (fun g => (T.F g).obj X) x) ▷ (⨁ fun g => (T.F g).obj Y) =
      (biproduct.π (fun g => (T.F g).obj (X ⊗ Y)) x ≫
        biproduct.ι (fun g => (T.F g).obj (X ⊗ Y)) x) ≫ diagonalMap T X Y := by
  refine biproduct.hom_ext' _ _ fun g => ?_
  rw [ι_diagonalMap_assoc, ← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
  obtain rfl | hg := eq_or_ne g x
  · simp [ι_diagonalMap]
  · simp [biproduct.ι_π_ne_assoc _ hg]

/-- The morphism to the induced object of the tensor product does not distinguish the projections of
the two factors to the summands of `x`. -/
theorem whiskerRight_tensorMap (x : G) :
    (biproduct.π (fun g => (T.F g).obj X) x ≫ biproduct.ι (fun g => (T.F g).obj X) x) ▷
        (⨁ fun g => (T.F g).obj Y) ≫ tensorMap T X Y =
      (⨁ fun g => (T.F g).obj X) ◁ (biproduct.π (fun g => (T.F g).obj Y) x ≫
        biproduct.ι (fun g => (T.F g).obj Y) x) ≫ tensorMap T X Y := by
  refine biproduct.hom_ext _ _ fun g => ?_
  rw [Category.assoc, Category.assoc, tensorMap_π, ← tensorHom_id, ← id_tensorHom,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, Category.id_comp,
    Category.id_comp, Category.assoc, Category.assoc]
  obtain rfl | hg := eq_or_ne x g
  · simp
  · simp [biproduct.ι_π_ne _ hg]

/-- A morphism that does not distinguish the projections of the two factors to the summands factors
through the induced object of the tensor product. -/
theorem tensorMap_diagonalMap_comp {Z : C}
    {f : (⨁ fun g => (T.F g).obj X) ⊗ (⨁ fun g => (T.F g).obj Y) ⟶ Z}
    (h : ∀ x, (biproduct.π (fun g => (T.F g).obj X) x ≫ biproduct.ι (fun g => (T.F g).obj X) x) ▷
        (⨁ fun g => (T.F g).obj Y) ≫ f =
      (⨁ fun g => (T.F g).obj X) ◁ (biproduct.π (fun g => (T.F g).obj Y) x ≫
        biproduct.ι (fun g => (T.F g).obj Y) x) ≫ f) :
    tensorMap T X Y ≫ diagonalMap T X Y ≫ f = f := by
  have := Fintype.ofFinite G
  have h₁ : (𝟙 (⨁ fun g => (T.F g).obj X)) = ∑ x, biproduct.π (fun g => (T.F g).obj X) x ≫
      biproduct.ι (fun g => (T.F g).obj X) x := (IsBilimit.total (biproduct.isBilimit _)).symm
  have h₂ : tensorMap T X Y ≫ diagonalMap T X Y = ∑ x,
      ((biproduct.π (fun g => (T.F g).obj X) x ≫ biproduct.ι (fun g => (T.F g).obj X) x) ⊗ₘ
        (biproduct.π (fun g => (T.F g).obj Y) x ≫ biproduct.ι (fun g => (T.F g).obj Y) x)) := by
    rw [← Category.id_comp (diagonalMap T X Y), ← IsBilimit.total (biproduct.isBilimit _),
      Preadditive.sum_comp, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    refine (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans
      ((Induction.tensorMap_π_assoc T X Y x _).trans ?_)
    refine (congrArg (_ ≫ _ ≫ ·) (ι_diagonalMap T X Y x)).trans ?_
    simp
  rw [reassoc_of% h₂, Preadditive.sum_comp]
  refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) (?_ : ∑ x,
    (biproduct.π (fun g => (T.F g).obj X) x ≫ biproduct.ι (fun g => (T.F g).obj X) x) ▷
        (⨁ fun g => (T.F g).obj Y) ≫ f = f)
  · rw [MonoidalCategory.tensorHom_def, Category.assoc, ← h, ← comp_whiskerRight_assoc]
    simp
  · rw [← Preadditive.sum_comp, ← sum_whiskerRight, ← h₁, id_whiskerRight, Category.id_comp]

end Diagonal

section Tensor

open Induction (toEquivariant tensorMap)

variable [MonoidalPreadditive C] [HasFiniteBiproducts C]

/-- The diagonal morphism commutes with the actions of the algebra of functions. -/
theorem diagonalMap_smul (he : Equivariant.IsRepEmbeddingVia F e) (X Y : C) :
    (F.obj (Rep.FinDim.regularAlgebraMon k G).X).obj ◁ diagonalMap a X Y ≫ (α_ _ _ _).inv ≫
        diagonalAction (fun g => (a.F g).obj X) (value he) ▷ (⨁ fun g => (a.F g).obj Y) =
      diagonalAction (fun g => (a.F g).obj (X ⊗ Y)) (value he) ≫ diagonalMap a X Y := by
  refine hom_ext_point he fun x => ?_
  rw [← whisker_exchange_assoc, associator_inv_naturality_left_assoc, ← comp_whiskerRight,
    point_diagonalAction, reassoc_of% point_diagonalAction he, comp_whiskerRight]
  have h := diagonalMap_whiskerRight a (X := X) (Y := Y) x
  rw [Category.assoc] at h
  rw [← h, ← leftUnitor_naturality_assoc, leftUnitor_tensor_hom_assoc]

variable [∀ g, (a.F g).Linear k]

variable (a) in
/-- The diagonal morphism as a morphism of equivariant objects. -/
def diagonalHom (X Y : C) :
    (toEquivariant a).obj (X ⊗ Y) ⟶ (toEquivariant a).obj X ⊗ (toEquivariant a).obj Y :=
  ⟨diagonalMap a X Y, map_diagonalMap a X Y⟩

/-- The diagonal morphism commutes with the actions of the algebra of functions, which acts on the
first factor of the tensor product. -/
theorem diagonalHom_smul (he : Equivariant.IsRepEmbeddingVia F e) (X Y : C) :
    (F.mapMon.obj (Rep.FinDim.regularAlgebraMon k G)).X ◁ diagonalHom a X Y ≫ (α_ _ _ _).inv ≫
        ModObj.smul (M := (F.mapMon.obj (Rep.FinDim.regularAlgebraMon k G)).X)
          (X := (inducedModule he X).X) ▷ (inducedModule he Y).X =
      ModObj.smul (M := (F.mapMon.obj (Rep.FinDim.regularAlgebraMon k G)).X)
        (X := (inducedModule he (X ⊗ Y)).X) ≫ diagonalHom a X Y :=
  Equivariant.hom_ext (diagonalMap_smul he X Y)

end Tensor

section Relative

open Induction (toEquivariant tensorMap)

/-- Let an exchange of `A` and `P` move the element `p` of `A` past `P`. If `p` acts on `P` from the
left as `q`, then it acts in the same way from the right. -/
theorem whiskerLeft_exchange_act {C : Type u} [Category.{v} C] [MonoidalCategory C] {A P : C}
    {b : A ⊗ P ⟶ P ⊗ A} {b' : P ⊗ A ⟶ A ⊗ P} (h : b ≫ b' = 𝟙 _) {p : 𝟙_ C ⟶ A}
    (hp : p ▷ P ≫ b = (λ_ P).hom ≫ (ρ_ P).inv ≫ P ◁ p) {s : A ⊗ P ⟶ P} {q : P ⟶ P}
    (hs : p ▷ P ≫ s = (λ_ P).hom ≫ q) : P ◁ p ≫ b' ≫ s = (ρ_ P).hom ≫ q := by
  have h₁ : P ◁ p = (ρ_ P).hom ≫ (λ_ P).inv ≫ p ▷ P ≫ b := by
    rw [hp, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
  rw [h₁, Category.assoc, Category.assoc, Category.assoc, reassoc_of% h, hs, Iso.inv_hom_id_assoc]

/-- A morphism to `M ⊗ N` that commutes with the action of `A` on `M` still does so after a
projection. -/
theorem act_comp_eq {C : Type u} [Category.{v} C] [MonoidalCategory C] {A P M N Q : C}
    {f : P ⟶ M ⊗ N} {p : M ⊗ N ⟶ Q} {sP : A ⊗ P ⟶ P} {sM : A ⊗ M ⟶ M} {sQ : A ⊗ Q ⟶ Q}
    (hf : A ◁ f ≫ (α_ _ _ _).inv ≫ sM ▷ N = sP ≫ f)
    (hp : A ◁ p ≫ sQ = (α_ _ _ _).inv ≫ sM ▷ N ≫ p) : sP ≫ f ≫ p = A ◁ (f ≫ p) ≫ sQ := by
  rw [whiskerLeft_comp, Category.assoc, hp, ← reassoc_of% hf]

variable [MonoidalPreadditive C] [HasFiniteBiproducts C] [∀ g, (a.F g).Linear k]
  {T : CentralFunctor (Rep.FinDim k G) (Equivariant a)}
  {e : ∀ V : Rep.FinDim k G, V.obj.V →ₗ[k]
    (𝟙_ C ⟶ ((T.toFunctor ⋙ Center.forget (Equivariant a)).obj V).obj)}
  (he : Equivariant.IsRepEmbeddingVia (T.toFunctor ⋙ Center.forget (Equivariant a)) e)
  (hβ : ∀ (Y : Equivariant a) f, e (Rep.FinDim.regularAlgebraMon k G).X f ▷ Y.obj ≫
    (T.regularBraiding Y).hom.1 = (λ_ Y.obj).hom ≫ (ρ_ Y.obj).inv ≫ Y.obj ◁ e _ f)

include hβ in
/-- The right action of the function that is one at `x` and zero elsewhere is the projection to the
summand of `x`. -/
theorem point_regularRightAction (X : C) (x : G) :
    (⨁ fun g => (a.F g).obj X) ◁ point e x ≫ (T.regularRightAction (inducedModule he X)).1 =
      (ρ_ (⨁ fun g => (a.F g).obj X)).hom ≫ biproduct.π (fun g => (a.F g).obj X) x ≫
        biproduct.ι (fun g => (a.F g).obj X) x :=
  whiskerLeft_exchange_act
    (congrArg Subtype.val (T.regularBraiding (inducedModule he X).X).hom_inv_id)
    (hβ (inducedModule he X).X _) (point_diagonalAction he (fun g => (a.F g).obj X) x)

include he hβ in
/-- A morphism out of the tensor product of two induced modules is balanced exactly if it does not
distinguish the projections of the two factors to the summands. -/
theorem balanced_iff {X Y Z : C} (f : (⨁ fun g => (a.F g).obj X) ⊗ (⨁ fun g => (a.F g).obj Y) ⟶ Z) :
    (T.regularRightAction (inducedModule he X)).1 ▷ (⨁ fun g => (a.F g).obj Y) ≫ f =
        (α_ _ _ _).hom ≫ (⨁ fun g => (a.F g).obj X) ◁
          diagonalAction (fun g => (a.F g).obj Y) (value he) ≫ f ↔
      ∀ x, (biproduct.π (fun g => (a.F g).obj X) x ≫ biproduct.ι (fun g => (a.F g).obj X) x) ▷
          (⨁ fun g => (a.F g).obj Y) ≫ f =
        (⨁ fun g => (a.F g).obj X) ◁ (biproduct.π (fun g => (a.F g).obj Y) x ≫
          biproduct.ι (fun g => (a.F g).obj Y) x) ≫ f :=
  balanced_iff_point he (point_regularRightAction he hβ X)
    (point_diagonalAction he fun g => (a.F g).obj Y) f

/-- The induced module as an object of the de-equivariantization. -/
abbrev inducedObject (X : C) : Mod (Equivariant a) T.regularAlgebra.X :=
  inducedModule he X

variable [m : MonoidalCategory (Mod (Equivariant a) T.regularAlgebra.X)]
  [L : (Mod.forget (D := Equivariant a) T.regularAlgebra.X).LaxMonoidal]

/-- The class of the diagonal in the tensor product of two induced modules over the algebra of
functions. -/
def diagonalClass (X Y : C) :
    (inducedObject he (X ⊗ Y)).X ⟶ (inducedObject he X ⊗ inducedObject he Y).X :=
  diagonalHom a X Y ≫ Functor.LaxMonoidal.μ (Mod.forget (D := Equivariant a) T.regularAlgebra.X)
    (inducedObject he X) (inducedObject he Y)

variable (h : T.IsRelativeTensor m L)

include h in
/-- The class of the diagonal is a morphism of modules. -/
theorem smul_diagonalClass (X Y : C) :
    ModObj.smul (M := T.regularAlgebra.X) (X := (inducedObject he (X ⊗ Y)).X) ≫
        diagonalClass he X Y =
      T.regularAlgebra.X ◁ diagonalClass he X Y ≫ ModObj.smul (M := T.regularAlgebra.X)
        (X := (inducedObject he X ⊗ inducedObject he Y).X) :=
  act_comp_eq (diagonalHom_smul he X Y) (h.2.1 (inducedObject he X) (inducedObject he Y))

variable (a) in
/-- The morphism from the tensor product of two induced objects to the induced object of the tensor
product. -/
def tensorHom (X Y : C) :
    (toEquivariant a).obj X ⊗ (toEquivariant a).obj Y ⟶ (toEquivariant a).obj (X ⊗ Y) :=
  ⟨tensorMap a X Y, Induction.map_tensorMap a X Y⟩

include hβ h in
/-- The projection to the tensor product over the algebra of functions factors through the induced
object of the tensor product. -/
theorem tensorHom_diagonalClass (X Y : C) : tensorHom a X Y ≫ diagonalClass he X Y =
    Functor.LaxMonoidal.μ (Mod.forget (D := Equivariant a) T.regularAlgebra.X) (inducedObject he X)
      (inducedObject he Y) := by
  obtain ⟨w, -⟩ := h.2.2 (inducedObject he X) (inducedObject he Y)
  exact Equivariant.hom_ext (tensorMap_diagonalMap_comp a ((balanced_iff he hβ _).1
    ((congrArg Subtype.val w).trans (Category.assoc _ _ _))))

include hβ h in
/-- The class of the diagonal is an isomorphism. -/
theorem isIso_diagonalClass (X Y : C) : IsIso (diagonalClass he X Y) := by
  obtain ⟨w, ⟨hc⟩⟩ := h.2.2 (inducedObject he X) (inducedObject he Y)
  obtain ⟨d, hd⟩ := Cofork.IsColimit.desc' hc (tensorHom a X Y)
    (Equivariant.hom_ext (((balanced_iff he hβ (tensorMap a X Y)).2
      (whiskerRight_tensorMap a)).trans (Category.assoc _ _ _).symm))
  refine ⟨d, ?_, Cofork.IsColimit.hom_ext hc ?_⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (diagonalHom a X Y ≫ ·) hd).trans
      (Equivariant.hom_ext (diagonalMap_tensorMap a X Y)))
  · exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ diagonalClass he X Y) hd)).trans
      ((tensorHom_diagonalClass he hβ h X Y).trans (Category.comp_id _).symm)

end Relative

end Published2.DeEquivariantization

end
