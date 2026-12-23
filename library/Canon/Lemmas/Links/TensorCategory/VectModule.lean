/-
Linear functors between module categories over finite-dimensional vector spaces.
-/
import Canon.CategoryTheory.Monoidal.Action.Linear
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Linear functors between module categories over finite-dimensional vector spaces

Let the monoidal category of finite-dimensional vector spaces over `k` act on two `k`-linear
categories, linearly in each variable. Then a `k`-linear functor between them is a module functor in
exactly one way. In particular two such actions on one category are isomorphic, by one isomorphism
only.

* `Published.TensorCategory.nonempty_unique_leftLinear`: the statement for left actions.
* `Published.TensorCategory.nonempty_unique_rightLinear`: the statement for right actions.
-/

noncomputable section

namespace Published.TensorCategory

open CategoryTheory MonoidalCategory Module TensorProduct

universe w

section Extensionality

variable {A M N : Type*} [Category* A] [MonoidalCategory A] [Category* M] [Category* N] {F : M ⥤ N}

theorem leftLinear_ext [MonoidalLeftAction A M] [MonoidalLeftAction A N] {L L' : F.LeftLinear A}
    (h : ∀ a X, L.μₗ a X = L'.μₗ a X) : L = L' := by
  have hδ : ∀ a X, L.δₗ a X = L'.δₗ a X := fun a X => by
    rw [← Category.id_comp (L.δₗ a X), ← L'.δₗ_comp_μₗ, Category.assoc, ← h, L.μₗ_comp_δₗ,
      Category.comp_id]
  obtain @⟨⟨μ, _, _, _, _⟩, ⟨δ, _, _, _, _⟩, _, _⟩ := L
  obtain @⟨⟨μ', _, _, _, _⟩, ⟨δ', _, _, _, _⟩, _, _⟩ := L'
  obtain rfl : μ = μ' := funext fun a => funext (h a)
  obtain rfl : δ = δ' := funext fun a => funext (hδ a)
  rfl

theorem rightLinear_ext [MonoidalRightAction A M] [MonoidalRightAction A N]
    {L L' : F.RightLinear A} (h : ∀ X a, L.μᵣ X a = L'.μᵣ X a) : L = L' := by
  have hδ : ∀ X a, L.δᵣ X a = L'.δᵣ X a := fun X a => by
    rw [← Category.id_comp (L.δᵣ X a), ← L'.δᵣ_comp_μᵣ, Category.assoc, ← h, L.μᵣ_comp_δᵣ,
      Category.comp_id]
  obtain @⟨⟨μ, _, _, _, _⟩, ⟨δ, _, _, _, _⟩, _, _⟩ := L
  obtain @⟨⟨μ', _, _, _, _⟩, ⟨δ', _, _, _, _⟩, _, _⟩ := L'
  obtain rfl : μ = μ' := funext fun X => funext (h X)
  obtain rfl : δ = δ' := funext fun X => funext (hδ X)
  rfl

end Extensionality

variable {k : Type w} [Field k]

/-- The morphism `k ⟶ V` that sends `1` to the vector `v`. -/
def vectorHom (V : FGModuleCat.{w} k) (v : V) : 𝟙_ (FGModuleCat.{w} k) ⟶ V :=
  ⟨ModuleCat.ofHom (LinearMap.toSpanSingleton k V v)⟩

theorem vect_unit_hom_ext {V : FGModuleCat.{w} k} {a b : 𝟙_ (FGModuleCat.{w} k) ⟶ V}
    (h : a.hom.hom (1 : k) = b.hom.hom (1 : k)) : a = b := by
  ext : 1
  exact LinearMap.ext_ring h

theorem vectorHom_apply_one {V : FGModuleCat.{w} k} (v : V) :
    (vectorHom V v).hom.hom (1 : k) = v :=
  one_smul k v

@[reassoc]
theorem vectorHom_comp {V W : FGModuleCat.{w} k} (v : V) (a : V ⟶ W) :
    vectorHom V v ≫ a = vectorHom W (a.hom.hom v) :=
  vect_unit_hom_ext ((congrArg a.hom.hom (vectorHom_apply_one v)).trans (vectorHom_apply_one _).symm)

theorem vectorHom_add {V : FGModuleCat.{w} k} (v v' : V) :
    vectorHom V (v + v') = vectorHom V v + vectorHom V v' :=
  vect_unit_hom_ext (smul_add _ _ _)

theorem vectorHom_smul {V : FGModuleCat.{w} k} (c : k) (v : V) :
    vectorHom V (c • v) = c • vectorHom V v :=
  vect_unit_hom_ext (smul_comm _ _ _)

theorem vectorHom_unit (c : k) : vectorHom (𝟙_ (FGModuleCat.{w} k)) c = c • 𝟙 _ :=
  vect_unit_hom_ext ((vectorHom_apply_one _).trans (mul_one c).symm)

theorem vectorHom_tmul_left {V W : FGModuleCat.{w} k} (v : V) (w : W) :
    vectorHom (V ⊗ W) (v ⊗ₜ[k] w) = vectorHom W w ≫ (λ_ W).inv ≫ vectorHom V v ▷ W := by
  rw [vectorHom_comp_assoc, vectorHom_comp]
  exact congrArg (vectorHom (V ⊗ W)) (congrArg (· ⊗ₜ[k] w) (vectorHom_apply_one v).symm)

theorem vectorHom_tmul_right {V W : FGModuleCat.{w} k} (v : V) (w : W) :
    vectorHom (V ⊗ W) (v ⊗ₜ[k] w) = vectorHom V v ≫ (ρ_ V).inv ≫ V ◁ vectorHom W w := by
  rw [vectorHom_comp_assoc, vectorHom_comp]
  exact congrArg (vectorHom (V ⊗ W)) (congrArg (v ⊗ₜ[k] ·) (vectorHom_apply_one w).symm)

/-- The coordinate of the vectors of `V` with a given index, as a morphism to the unit object. -/
def coordinateHom (V : FGModuleCat.{w} k) (i : Fin (finrank k V)) : V ⟶ 𝟙_ (FGModuleCat.{w} k) :=
  ⟨ModuleCat.ofHom ((finBasis k V).coord i)⟩

theorem sum_coordinateHom_vectorHom (V : FGModuleCat.{w} k) :
    ∑ i, coordinateHom V i ≫ vectorHom V (finBasis k V i) = 𝟙 V := by
  ext v
  let φ : (V ⟶ V) →+ V :=
    { toFun f := f.hom.hom v
      map_zero' := rfl
      map_add' _ _ := rfl }
  change φ (∑ i, _) = v
  rw [map_sum]
  exact (finBasis k V).sum_repr v

section Left

open MonoidalLeftAction

variable {M : Type*} [Category* M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction (FGModuleCat.{w} k) M] [IsLinearLeftAction k (FGModuleCat.{w} k) M]

/-- The morphism `v ⊙ X : X ⟶ V ⊙ X` of a linear left module category over the category of
finite-dimensional vector spaces that is given by a vector `v` of `V`. -/
def leftInsert (V : FGModuleCat.{w} k) (X : M) : V →ₗ[k] (X ⟶ V ⊙ₗ X) where
  toFun v := (λₗ X).inv ≫ vectorHom V v ⊵ₗ X
  map_add' v v' := by
    rw [vectorHom_add, IsLinearLeftAction.add_actionHomLeft k, Preadditive.comp_add]
  map_smul' c v := by
    rw [vectorHom_smul, IsLinearLeftAction.smul_actionHomLeft, Linear.comp_smul, RingHom.id_apply]

theorem leftInsert_apply (V : FGModuleCat.{w} k) (X : M) (v : V) :
    leftInsert V X v = (λₗ X).inv ≫ vectorHom V v ⊵ₗ X :=
  rfl

@[reassoc]
theorem leftInsert_naturality (V : FGModuleCat.{w} k) {X Y : M} (f : X ⟶ Y) (v : V) :
    leftInsert V X v ≫ V ⊴ₗ f = f ≫ leftInsert V Y v := by
  rw [leftInsert_apply, Category.assoc, ← action_exchange, actionUnitIso_inv_naturality_assoc,
    leftInsert_apply]

@[reassoc]
theorem leftInsert_map {V W : FGModuleCat.{w} k} (a : V ⟶ W) (X : M) (v : V) :
    leftInsert V X v ≫ a ⊵ₗ X = leftInsert W X (a.hom.hom v) := by
  rw [leftInsert_apply, Category.assoc, ← comp_actionHomLeft, vectorHom_comp, leftInsert_apply]

@[reassoc]
theorem leftInsert_assoc (V W : FGModuleCat.{w} k) (X : M) (v : V) (w : W) :
    leftInsert (V ⊗ W) X (v ⊗ₜ[k] w) ≫ (αₗ V W X).hom =
      leftInsert W X w ≫ leftInsert V (W ⊙ₗ X) v := by
  have h : (λ_ W).inv ⊵ₗ X ≫ (αₗ (𝟙_ (FGModuleCat.{w} k)) W X).hom = (λₗ (W ⊙ₗ X)).inv := by
    rw [← cancel_mono (λₗ (W ⊙ₗ X)).hom, Category.assoc, ← leftUnitor_actionHom,
      inv_hom_actionHomLeft, Iso.inv_hom_id]
  rw [leftInsert_apply, vectorHom_tmul_left, comp_actionHomLeft, comp_actionHomLeft,
    whiskerRight_actionHomLeft]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, reassoc_of% h, leftInsert_apply]

@[reassoc]
theorem leftInsert_unit (X : M) (c : k) :
    leftInsert (𝟙_ (FGModuleCat.{w} k)) X c ≫ (λₗ X).hom = c • 𝟙 X := by
  rw [leftInsert_apply, vectorHom_unit, IsLinearLeftAction.smul_actionHomLeft, id_actionHomLeft,
    Linear.comp_smul, Category.comp_id, Linear.smul_comp, Iso.inv_hom_id]

theorem leftInsert_one (X : M) :
    leftInsert (𝟙_ (FGModuleCat.{w} k)) X (1 : k) = (λₗ X).inv := by
  rw [← cancel_mono (λₗ X).hom, leftInsert_unit, Iso.inv_hom_id, one_smul]

/-- The coordinate `V ⊙ X ⟶ X` with a given index. -/
def leftCoordinate (V : FGModuleCat.{w} k) (X : M) (i : Fin (finrank k V)) : V ⊙ₗ X ⟶ X :=
  coordinateHom V i ⊵ₗ X ≫ (λₗ X).hom

@[reassoc]
theorem leftInsert_coordinate (V : FGModuleCat.{w} k) (X : M) (v : V) (i : Fin (finrank k V)) :
    leftInsert V X v ≫ leftCoordinate V X i = (finBasis k V).coord i v • 𝟙 X :=
  (leftInsert_map_assoc _ _ _ _).trans (leftInsert_unit _ _)

theorem sum_leftCoordinate_insert (V : FGModuleCat.{w} k) (X : M) :
    ∑ i, leftCoordinate V X i ≫ leftInsert V X (finBasis k V i) = 𝟙 (V ⊙ₗ X) := by
  let φ : (V ⟶ V) →+ (V ⊙ₗ X ⟶ V ⊙ₗ X) :=
    .mk' (· ⊵ₗ X) fun f g => IsLinearLeftAction.add_actionHomLeft k f g X
  rw [← id_actionHomLeft, ← sum_coordinateHom_vectorHom]
  refine .trans (Finset.sum_congr rfl fun i _ => ?_) (map_sum φ _ _).symm
  rw [leftInsert_apply, leftCoordinate, Category.assoc, Iso.hom_inv_id_assoc, ← comp_actionHomLeft]
  rfl

variable {N : Type*} [Category* N] [Preadditive N] [Linear k N] (F : M ⥤ N) [F.Additive] [F.Linear k]

omit [Linear k N] [F.Linear k] in
/-- Two morphisms out of `F (V ⊙ X)` agree if their composites with every `F (v ⊙ X)` do. -/
theorem map_leftAction_hom_ext {V : FGModuleCat.{w} k} {X : M} {Y : N} {f g : F.obj (V ⊙ₗ X) ⟶ Y}
    (h : ∀ v : V, F.map (leftInsert V X v) ≫ f = F.map (leftInsert V X v) ≫ g) : f = g := by
  rw [← Category.id_comp f, ← Category.id_comp g, ← F.map_id, ← sum_leftCoordinate_insert,
    F.map_sum, Preadditive.sum_comp, Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun i _ => by rw [F.map_comp, Category.assoc, Category.assoc, h]

/-- Two morphisms out of `F ((V ⊗ W) ⊙ X)` agree if they do on pure tensors. -/
theorem map_leftAction_hom_ext₂ {V W : FGModuleCat.{w} k} {X : M} {Y : N}
    {f g : F.obj ((V ⊗ W : FGModuleCat.{w} k) ⊙ₗ X) ⟶ Y}
    (h : ∀ (v : V) (w : W), F.map (leftInsert (V ⊗ W) X (v ⊗ₜ[k] w)) ≫ f =
      F.map (leftInsert (V ⊗ W) X (v ⊗ₜ[k] w)) ≫ g) : f = g :=
  map_leftAction_hom_ext F <| LinearMap.congr_fun <|
    show Linear.rightComp k _ f ∘ₗ F.mapLinearMap k ∘ₗ leftInsert (V ⊗ W) X =
      Linear.rightComp k _ g ∘ₗ F.mapLinearMap k ∘ₗ leftInsert (V ⊗ W) X from TensorProduct.ext' h

/-- Two morphisms out of `V ⊙ X` agree if their composites with every `v ⊙ X` do. -/
theorem leftAction_hom_ext {V : FGModuleCat.{w} k} {X Y : M} {f g : V ⊙ₗ X ⟶ Y}
    (h : ∀ v : V, leftInsert V X v ≫ f = leftInsert V X v ≫ g) : f = g :=
  map_leftAction_hom_ext (𝟭 M) h

/-- Two morphisms out of `(V ⊗ W) ⊙ X` agree if they do on pure tensors. -/
theorem leftAction_hom_ext₂ {V W : FGModuleCat.{w} k} {X Y : M}
    {f g : (V ⊗ W : FGModuleCat.{w} k) ⊙ₗ X ⟶ Y}
    (h : ∀ (v : V) (w : W), leftInsert (V ⊗ W) X (v ⊗ₜ[k] w) ≫ f =
      leftInsert (V ⊗ W) X (v ⊗ₜ[k] w) ≫ g) : f = g :=
  map_leftAction_hom_ext₂ (𝟭 M) h

variable [MonoidalLeftAction (FGModuleCat.{w} k) N] [IsLinearLeftAction k (FGModuleCat.{w} k) N]

/-- The morphism `V ⊙ F X ⟶ F (V ⊙ X)` for a linear functor `F` between linear module categories. -/
def leftComparison (V : FGModuleCat.{w} k) (X : M) : V ⊙ₗ F.obj X ⟶ F.obj (V ⊙ₗ X) :=
  ∑ i, leftCoordinate V (F.obj X) i ≫ F.map (leftInsert V X (finBasis k V i))

@[reassoc]
theorem leftInsert_comparison (V : FGModuleCat.{w} k) (X : M) (v : V) :
    leftInsert V (F.obj X) v ≫ leftComparison F V X = F.map (leftInsert V X v) := by
  simp only [leftComparison, Preadditive.comp_sum, leftInsert_coordinate_assoc, Linear.smul_comp,
    Category.id_comp, ← F.map_smul, ← F.map_sum, ← map_smul, ← map_sum]
  exact congrArg (fun x => F.map (leftInsert V X x)) ((finBasis k V).sum_repr v)

/-- The inverse of `leftComparison`. -/
def leftComparisonInv (V : FGModuleCat.{w} k) (X : M) : F.obj (V ⊙ₗ X) ⟶ V ⊙ₗ F.obj X :=
  ∑ i, F.map (leftCoordinate V X i) ≫ leftInsert V (F.obj X) (finBasis k V i)

omit [F.Additive] in
@[reassoc]
theorem map_leftInsert_comparisonInv (V : FGModuleCat.{w} k) (X : M) (v : V) :
    F.map (leftInsert V X v) ≫ leftComparisonInv F V X = leftInsert V (F.obj X) v := by
  simp only [leftComparisonInv, Preadditive.comp_sum, ← F.map_comp_assoc, leftInsert_coordinate,
    F.map_smul, F.map_id, Linear.smul_comp, Category.id_comp, ← map_smul, ← map_sum]
  exact congrArg (leftInsert V (F.obj X)) ((finBasis k V).sum_repr v)

/-- A linear functor between linear module categories is a module functor. -/
@[instance_reducible]
def vectLeftLinear : F.LeftLinear (FGModuleCat.{w} k) where
  μₗ := leftComparison F
  μₗ_naturality_left a X := leftAction_hom_ext fun v => by
    rw [leftInsert_map_assoc, leftInsert_comparison, leftInsert_comparison_assoc, ← F.map_comp,
      leftInsert_map]
  μₗ_naturality_right V _ _ f := leftAction_hom_ext fun v => by
    rw [leftInsert_naturality_assoc, leftInsert_comparison, leftInsert_comparison_assoc,
      ← F.map_comp, ← F.map_comp, leftInsert_naturality]
  μₗ_associativity V W X := leftAction_hom_ext₂ fun v w => by
    rw [leftInsert_comparison_assoc, leftInsert_assoc_assoc, leftInsert_naturality_assoc,
      leftInsert_comparison, leftInsert_comparison_assoc, ← F.map_comp, ← F.map_comp,
      leftInsert_assoc]
  μₗ_unitality X := leftAction_hom_ext fun (c : k) => by
    rw [leftInsert_unit, leftInsert_comparison_assoc, ← F.map_comp, leftInsert_unit, F.map_smul,
      F.map_id]
  δₗ := leftComparisonInv F
  δₗ_naturality_left a X := map_leftAction_hom_ext F fun v => by
    rw [map_leftInsert_comparisonInv_assoc, leftInsert_map, ← F.map_comp_assoc, leftInsert_map,
      map_leftInsert_comparisonInv]
  δₗ_naturality_right V _ _ f := map_leftAction_hom_ext F fun v => by
    rw [map_leftInsert_comparisonInv_assoc, leftInsert_naturality, ← F.map_comp_assoc,
      leftInsert_naturality, F.map_comp_assoc, map_leftInsert_comparisonInv]
  δₗ_associativity V W X := map_leftAction_hom_ext₂ F fun v w => by
    rw [map_leftInsert_comparisonInv_assoc, leftInsert_assoc, ← F.map_comp_assoc,
      leftInsert_assoc, F.map_comp_assoc, map_leftInsert_comparisonInv_assoc,
      leftInsert_naturality, map_leftInsert_comparisonInv_assoc]
  δₗ_unitality_inv X := by
    rw [← leftInsert_one, ← leftInsert_one, map_leftInsert_comparisonInv]
  μₗ_comp_δₗ V X := leftAction_hom_ext fun v => by
    rw [leftInsert_comparison_assoc, map_leftInsert_comparisonInv, Category.comp_id]
  δₗ_comp_μₗ V X := map_leftAction_hom_ext F fun v => by
    rw [map_leftInsert_comparisonInv_assoc, leftInsert_comparison, Category.comp_id]

omit [F.Additive] [F.Linear k] in
open Functor.LaxLeftLinear in
/-- The structure isomorphism of a linear module functor takes `v ⊙ F X` to the image of `v ⊙ X`. -/
theorem leftInsert_μₗ [F.LaxLeftLinear (FGModuleCat.{w} k)] (V : FGModuleCat.{w} k) (X : M)
    (v : V) : leftInsert V (F.obj X) v ≫ μₗ F V X = F.map (leftInsert V X v) := by
  rw [leftInsert_apply, Category.assoc, μₗ_naturality_left, μₗ_unitality_inv_assoc, ← F.map_comp,
    leftInsert_apply]

/-- A linear functor between linear left module categories over the category of finite-dimensional
vector spaces is a module functor in exactly one way. -/
theorem nonempty_unique_leftLinear : Nonempty (Unique (F.LeftLinear (FGModuleCat.{w} k))) :=
  ⟨⟨⟨vectLeftLinear F⟩, fun _ => leftLinear_ext fun V X => leftAction_hom_ext fun v =>
    (leftInsert_μₗ F V X v).trans (leftInsert_comparison F V X v).symm⟩⟩

end Left

section Right

open MonoidalRightAction

variable {M : Type*} [Category* M] [Preadditive M] [Linear k M]
  [MonoidalRightAction (FGModuleCat.{w} k) M] [IsLinearRightAction k (FGModuleCat.{w} k) M]

/-- The morphism `X ⊙ v : X ⟶ X ⊙ V` of a linear right module category over the category of
finite-dimensional vector spaces that is given by a vector `v` of `V`. -/
def rightInsert (X : M) (V : FGModuleCat.{w} k) : V →ₗ[k] (X ⟶ X ⊙ᵣ V) where
  toFun v := (ρᵣ X).inv ≫ X ⊴ᵣ vectorHom V v
  map_add' v v' := by
    rw [vectorHom_add, IsLinearRightAction.actionHomRight_add k, Preadditive.comp_add]
  map_smul' c v := by
    rw [vectorHom_smul, IsLinearRightAction.actionHomRight_smul, Linear.comp_smul,
      RingHom.id_apply]

theorem rightInsert_apply (X : M) (V : FGModuleCat.{w} k) (v : V) :
    rightInsert X V v = (ρᵣ X).inv ≫ X ⊴ᵣ vectorHom V v :=
  rfl

@[reassoc]
theorem rightInsert_naturality {X Y : M} (f : X ⟶ Y) (V : FGModuleCat.{w} k) (v : V) :
    rightInsert X V v ≫ f ⊵ᵣ V = f ≫ rightInsert Y V v := by
  rw [rightInsert_apply, Category.assoc, action_exchange, actionUnitIso_inv_naturality_assoc,
    rightInsert_apply]

@[reassoc]
theorem rightInsert_map (X : M) {V W : FGModuleCat.{w} k} (a : V ⟶ W) (v : V) :
    rightInsert X V v ≫ X ⊴ᵣ a = rightInsert X W (a.hom.hom v) := by
  rw [rightInsert_apply, Category.assoc, ← actionHomRight_comp, vectorHom_comp, rightInsert_apply]

@[reassoc]
theorem rightInsert_assoc (X : M) (V W : FGModuleCat.{w} k) (v : V) (w : W) :
    rightInsert X (V ⊗ W) (v ⊗ₜ[k] w) ≫ (αᵣ X V W).hom =
      rightInsert X V v ≫ rightInsert (X ⊙ᵣ V) W w := by
  have h : X ⊴ᵣ (ρ_ V).inv ≫ (αᵣ X V (𝟙_ (FGModuleCat.{w} k))).hom = (ρᵣ (X ⊙ᵣ V)).inv := by
    rw [← cancel_mono (ρᵣ (X ⊙ᵣ V)).hom, Category.assoc, ← actionHom_rightUnitor,
      actionHomRight_inv_hom, Iso.inv_hom_id]
  rw [rightInsert_apply, vectorHom_tmul_right, actionHomRight_comp, actionHomRight_comp,
    whiskerRight_actionHomLeft]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, reassoc_of% h, rightInsert_apply]

@[reassoc]
theorem rightInsert_unit (X : M) (c : k) :
    rightInsert X (𝟙_ (FGModuleCat.{w} k)) c ≫ (ρᵣ X).hom = c • 𝟙 X := by
  rw [rightInsert_apply, vectorHom_unit, IsLinearRightAction.actionHomRight_smul,
    actionHomRight_id, Linear.comp_smul, Category.comp_id, Linear.smul_comp, Iso.inv_hom_id]

theorem rightInsert_one (X : M) :
    rightInsert X (𝟙_ (FGModuleCat.{w} k)) (1 : k) = (ρᵣ X).inv := by
  rw [← cancel_mono (ρᵣ X).hom, rightInsert_unit, Iso.inv_hom_id, one_smul]

/-- The coordinate `X ⊙ V ⟶ X` with a given index. -/
def rightCoordinate (X : M) (V : FGModuleCat.{w} k) (i : Fin (finrank k V)) : X ⊙ᵣ V ⟶ X :=
  X ⊴ᵣ coordinateHom V i ≫ (ρᵣ X).hom

@[reassoc]
theorem rightInsert_coordinate (X : M) (V : FGModuleCat.{w} k) (v : V) (i : Fin (finrank k V)) :
    rightInsert X V v ≫ rightCoordinate X V i = (finBasis k V).coord i v • 𝟙 X :=
  (rightInsert_map_assoc _ _ _ _).trans (rightInsert_unit _ _)

theorem sum_rightCoordinate_insert (X : M) (V : FGModuleCat.{w} k) :
    ∑ i, rightCoordinate X V i ≫ rightInsert X V (finBasis k V i) = 𝟙 (X ⊙ᵣ V) := by
  let φ : (V ⟶ V) →+ (X ⊙ᵣ V ⟶ X ⊙ᵣ V) :=
    .mk' (X ⊴ᵣ ·) fun f g => IsLinearRightAction.actionHomRight_add k X f g
  rw [← actionHomRight_id, ← sum_coordinateHom_vectorHom]
  refine .trans (Finset.sum_congr rfl fun i _ => ?_) (map_sum φ _ _).symm
  rw [rightInsert_apply, rightCoordinate, Category.assoc, Iso.hom_inv_id_assoc,
    ← actionHomRight_comp]
  rfl

variable {N : Type*} [Category* N] [Preadditive N] [Linear k N] (F : M ⥤ N) [F.Additive] [F.Linear k]

omit [Linear k N] [F.Linear k] in
/-- Two morphisms out of `F (X ⊙ V)` agree if their composites with every `F (X ⊙ v)` do. -/
theorem map_rightAction_hom_ext {X : M} {V : FGModuleCat.{w} k} {Y : N} {f g : F.obj (X ⊙ᵣ V) ⟶ Y}
    (h : ∀ v : V, F.map (rightInsert X V v) ≫ f = F.map (rightInsert X V v) ≫ g) : f = g := by
  rw [← Category.id_comp f, ← Category.id_comp g, ← F.map_id, ← sum_rightCoordinate_insert,
    F.map_sum, Preadditive.sum_comp, Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun i _ => by rw [F.map_comp, Category.assoc, Category.assoc, h]

/-- Two morphisms out of `F (X ⊙ (V ⊗ W))` agree if they do on pure tensors. -/
theorem map_rightAction_hom_ext₂ {X : M} {V W : FGModuleCat.{w} k} {Y : N}
    {f g : F.obj (X ⊙ᵣ (V ⊗ W : FGModuleCat.{w} k)) ⟶ Y}
    (h : ∀ (v : V) (w : W), F.map (rightInsert X (V ⊗ W) (v ⊗ₜ[k] w)) ≫ f =
      F.map (rightInsert X (V ⊗ W) (v ⊗ₜ[k] w)) ≫ g) : f = g :=
  map_rightAction_hom_ext F <| LinearMap.congr_fun <|
    show Linear.rightComp k _ f ∘ₗ F.mapLinearMap k ∘ₗ rightInsert X (V ⊗ W) =
      Linear.rightComp k _ g ∘ₗ F.mapLinearMap k ∘ₗ rightInsert X (V ⊗ W) from
        TensorProduct.ext' h

/-- Two morphisms out of `X ⊙ V` agree if their composites with every `X ⊙ v` do. -/
theorem rightAction_hom_ext {X Y : M} {V : FGModuleCat.{w} k} {f g : X ⊙ᵣ V ⟶ Y}
    (h : ∀ v : V, rightInsert X V v ≫ f = rightInsert X V v ≫ g) : f = g :=
  map_rightAction_hom_ext (𝟭 M) h

/-- Two morphisms out of `X ⊙ (V ⊗ W)` agree if they do on pure tensors. -/
theorem rightAction_hom_ext₂ {X Y : M} {V W : FGModuleCat.{w} k}
    {f g : X ⊙ᵣ (V ⊗ W : FGModuleCat.{w} k) ⟶ Y}
    (h : ∀ (v : V) (w : W), rightInsert X (V ⊗ W) (v ⊗ₜ[k] w) ≫ f =
      rightInsert X (V ⊗ W) (v ⊗ₜ[k] w) ≫ g) : f = g :=
  map_rightAction_hom_ext₂ (𝟭 M) h

variable [MonoidalRightAction (FGModuleCat.{w} k) N] [IsLinearRightAction k (FGModuleCat.{w} k) N]

/-- The morphism `F X ⊙ V ⟶ F (X ⊙ V)` for a linear functor `F` between linear module categories. -/
def rightComparison (X : M) (V : FGModuleCat.{w} k) : F.obj X ⊙ᵣ V ⟶ F.obj (X ⊙ᵣ V) :=
  ∑ i, rightCoordinate (F.obj X) V i ≫ F.map (rightInsert X V (finBasis k V i))

@[reassoc]
theorem rightInsert_comparison (X : M) (V : FGModuleCat.{w} k) (v : V) :
    rightInsert (F.obj X) V v ≫ rightComparison F X V = F.map (rightInsert X V v) := by
  simp only [rightComparison, Preadditive.comp_sum, rightInsert_coordinate_assoc, Linear.smul_comp,
    Category.id_comp, ← F.map_smul, ← F.map_sum, ← map_smul, ← map_sum]
  exact congrArg (fun x => F.map (rightInsert X V x)) ((finBasis k V).sum_repr v)

/-- The inverse of `rightComparison`. -/
def rightComparisonInv (X : M) (V : FGModuleCat.{w} k) : F.obj (X ⊙ᵣ V) ⟶ F.obj X ⊙ᵣ V :=
  ∑ i, F.map (rightCoordinate X V i) ≫ rightInsert (F.obj X) V (finBasis k V i)

omit [F.Additive] in
@[reassoc]
theorem map_rightInsert_comparisonInv (X : M) (V : FGModuleCat.{w} k) (v : V) :
    F.map (rightInsert X V v) ≫ rightComparisonInv F X V = rightInsert (F.obj X) V v := by
  simp only [rightComparisonInv, Preadditive.comp_sum, ← F.map_comp_assoc, rightInsert_coordinate,
    F.map_smul, F.map_id, Linear.smul_comp, Category.id_comp, ← map_smul, ← map_sum]
  exact congrArg (rightInsert (F.obj X) V) ((finBasis k V).sum_repr v)

/-- A linear functor between linear module categories is a module functor. -/
@[instance_reducible]
def vectRightLinear : F.RightLinear (FGModuleCat.{w} k) where
  μᵣ := rightComparison F
  μᵣ_naturality_right X _ _ a := rightAction_hom_ext fun v => by
    rw [rightInsert_map_assoc, rightInsert_comparison, rightInsert_comparison_assoc, ← F.map_comp,
      rightInsert_map]
  μᵣ_naturality_left f V := rightAction_hom_ext fun v => by
    rw [rightInsert_naturality_assoc, rightInsert_comparison, rightInsert_comparison_assoc,
      ← F.map_comp, ← F.map_comp, rightInsert_naturality]
  μᵣ_associativity X V W := rightAction_hom_ext₂ fun v w => by
    rw [rightInsert_comparison_assoc, rightInsert_assoc_assoc, rightInsert_naturality_assoc,
      rightInsert_comparison, rightInsert_comparison_assoc, ← F.map_comp, ← F.map_comp,
      rightInsert_assoc]
  μᵣ_unitality X := rightAction_hom_ext fun (c : k) => by
    rw [rightInsert_unit, rightInsert_comparison_assoc, ← F.map_comp, rightInsert_unit, F.map_smul,
      F.map_id]
  δᵣ := rightComparisonInv F
  δᵣ_naturality_right X _ _ a := map_rightAction_hom_ext F fun v => by
    rw [map_rightInsert_comparisonInv_assoc, rightInsert_map, ← F.map_comp_assoc, rightInsert_map,
      map_rightInsert_comparisonInv]
  δᵣ_naturality_left f V := map_rightAction_hom_ext F fun v => by
    rw [map_rightInsert_comparisonInv_assoc, rightInsert_naturality, ← F.map_comp_assoc,
      rightInsert_naturality, F.map_comp_assoc, map_rightInsert_comparisonInv]
  δᵣ_associativity X V W := map_rightAction_hom_ext₂ F fun v w => by
    rw [map_rightInsert_comparisonInv_assoc, rightInsert_assoc, ← F.map_comp_assoc,
      rightInsert_assoc, F.map_comp_assoc, map_rightInsert_comparisonInv_assoc,
      rightInsert_naturality, map_rightInsert_comparisonInv_assoc]
  δᵣ_unitality_inv X := by
    rw [← rightInsert_one, ← rightInsert_one, map_rightInsert_comparisonInv]
  μᵣ_comp_δᵣ X V := rightAction_hom_ext fun v => by
    rw [rightInsert_comparison_assoc, map_rightInsert_comparisonInv, Category.comp_id]
  δᵣ_comp_μᵣ X V := map_rightAction_hom_ext F fun v => by
    rw [map_rightInsert_comparisonInv_assoc, rightInsert_comparison, Category.comp_id]

omit [F.Additive] [F.Linear k] in
open Functor.LaxRightLinear in
/-- The structure isomorphism of a linear module functor takes `F X ⊙ v` to the image of `X ⊙ v`. -/
theorem rightInsert_μᵣ [F.LaxRightLinear (FGModuleCat.{w} k)] (X : M) (V : FGModuleCat.{w} k)
    (v : V) : rightInsert (F.obj X) V v ≫ μᵣ F X V = F.map (rightInsert X V v) := by
  rw [rightInsert_apply, Category.assoc, μᵣ_naturality_right, μᵣ_unitality_inv_assoc, ← F.map_comp,
    rightInsert_apply]

/-- A linear functor between linear right module categories over the category of finite-dimensional
vector spaces is a module functor in exactly one way. -/
theorem nonempty_unique_rightLinear : Nonempty (Unique (F.RightLinear (FGModuleCat.{w} k))) :=
  ⟨⟨⟨vectRightLinear F⟩, fun _ => rightLinear_ext fun X V => rightAction_hom_ext fun v =>
    (rightInsert_μᵣ F X V v).trans (rightInsert_comparison F X V v).symm⟩⟩

end Right

end Published.TensorCategory
