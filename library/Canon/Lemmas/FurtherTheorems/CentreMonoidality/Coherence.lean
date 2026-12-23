/-
The functor of pairs of central objects is coherent.
-/
import Canon.BraidedDualizability.Product
import Canon.Lemmas.DeligneProduct.SemisimpleTensor
import Canon.Lemmas.FurtherTheorems.CentreMonoidality.CentreProduct
import Canon.Lemmas.TensorCat.Dual.ProductSwap

/-!
# Coherence of the functor of pairs of central objects

Let monoidal functors exhibit Deligne products of monoidal categories. The associated functors
between the Drinfeld centres inherit the associativity, unit and symmetry constraints.

* `FurtherTheorems.CentreMonoidality.isAssociatedProduct_pairFunctor`
* `FurtherTheorems.CentreMonoidality.isLeftUnitProduct_pairFunctor`
* `FurtherTheorems.CentreMonoidality.exists_iso_pairFunctor_swap`
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat BraidedDualizability
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v u

namespace FurtherTheorems.CentreMonoidality

open DrinfeldCenter (pairFunctor forget halfBraiding halfBraiding_naturality)

variable {k : Type w} [Field k]

section Centre

variable {E : Type u} [Category.{v} E] [MonoidalCategory E]

/-- An isomorphism of objects that commutes with their half-braidings, as an isomorphism in the
centre. -/
def centreIso {X Y : DrinfeldCenter E} (e : (forget E).obj X ≅ (forget E).obj Y)
    (h : ∀ U, e.hom ▷ U ≫ (halfBraiding Y U).hom = (halfBraiding X U).hom ≫ U ◁ e.hom) : X ≅ Y :=
  haveI : IsIso ((forget E).map (DrinfeldCenter.homMk e.hom h)) := inferInstanceAs (IsIso e.hom)
  haveI := isIso_of_reflects_iso (DrinfeldCenter.homMk e.hom h) (forget E)
  asIso (DrinfeldCenter.homMk e.hom h)

omit [Category.{v} E] [MonoidalCategory E] in
/-- A morphism `f` commutes with two half-braidings at `u` when the pair of `f` and an isomorphism
`u ≅ v` carries the half-braiding at `u` to the half-braiding at `v`. -/
theorem halfBraiding_comm_of_iso [Category.{v} E] [MonoidalCategory E] {x y u w : E} {f : x ⟶ y}
    (g : u ≅ w) {β : x ⊗ u ⟶ u ⊗ x} {β₁ : y ⊗ u ⟶ u ⊗ y} {β₂ : y ⊗ w ⟶ w ⊗ y}
    (hg : y ◁ g.hom ≫ β₂ = β₁ ≫ g.hom ▷ y) (h : (f ⊗ₘ g.hom) ≫ β₂ = β ≫ (g.hom ⊗ₘ f)) :
    f ▷ u ≫ β₁ = β ≫ u ◁ f := by
  rw [← cancel_mono (g.hom ▷ y), Category.assoc, Category.assoc, ← hg, ← tensorHom_def_assoc,
    ← tensorHom_def', h]

variable [Preadditive E] [MonoidalPreadditive E]

/-- A morphism that commutes with two half-braidings at some objects does so at every sum of
retracts of these objects. -/
theorem halfBraiding_comm_of_sum {Z Z' : DrinfeldCenter E}
    {f : (forget E).obj Z ⟶ (forget E).obj Z'} {U : E} {n : ℕ} {V : Fin n → E}
    (p : ∀ a, U ⟶ V a) (i : ∀ a, V a ⟶ U)
    (hs : ∑ a, p a ≫ i a = 𝟙 U)
    (h : ∀ a, f ▷ V a ≫ (halfBraiding Z' (V a)).hom = (halfBraiding Z (V a)).hom ≫ V a ◁ f) :
    f ▷ U ≫ (halfBraiding Z' U).hom = (halfBraiding Z U).hom ≫ U ◁ f := by
  have hid : 𝟙 ((forget E).obj Z ⊗ U) =
      ∑ a, (forget E).obj Z ◁ p a ≫ (forget E).obj Z ◁ i a := by
    rw [← MonoidalCategory.whiskerLeft_id, ← hs, whiskerLeft_sum]
    simp only [MonoidalCategory.whiskerLeft_comp]
  rw [← Category.id_comp (f ▷ U ≫ _), ← Category.id_comp ((halfBraiding Z U).hom ≫ _), hid]
  simp only [Preadditive.sum_comp, Category.assoc]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [whisker_exchange_assoc, halfBraiding_naturality, reassoc_of% (h a), whisker_exchange,
    ← DrinfeldCenter.halfBraiding_naturality_assoc]

end Centre

/-- The half-braiding of a pair of central objects at an object `T (a, b)` is the image of the pair
of half-braidings. -/
theorem halfBraiding_pairFunctor {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A]
    [MonoidalCategory A] {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B]
    [MonoidalCategory B] {E : Type u} [Category.{v} E] [Preadditive E] [Linear k E]
    [MonoidalCategory E] [MonoidalPreadditive E] {T : A × B ⥤ E} [T.Monoidal]
    (hT : IsDeligneProduct k T) (X : DrinfeldCenter A) (Y : DrinfeldCenter B) {a : A} {b : B}
    {f : (forget A).obj X ⊗ a ⟶ a ⊗ (forget A).obj X}
    {g : (forget B).obj Y ⊗ b ⟶ b ⊗ (forget B).obj Y} (hf : (halfBraiding X a).hom = f)
    (hg : (halfBraiding Y b).hom = g) :
    (halfBraiding ((pairFunctor hT).obj (X, Y)) (T.obj (a, b))).hom =
      μ T ((forget A).obj X, (forget B).obj Y) (a, b) ≫ T.map (Prod.mkHom f g) ≫
        δ T (a, b) ((forget A).obj X, (forget B).obj Y) := by
  subst hf hg
  exact DrinfeldCenter.halfBraiding_pairObj_obj hT X Y (a, b)

section Associativity

variable {C₁ : Type u} [Category.{v} C₁] [MonoidalCategory C₁]
  {C₂ : Type u} [Category.{v} C₂] [MonoidalCategory C₂]
  {C₃ : Type u} [Category.{v} C₃] [MonoidalCategory C₃]
  {C₁₂ : Type u} [Category.{v} C₁₂] [MonoidalCategory C₁₂]
  {C₂₃ : Type u} [Category.{v} C₂₃] [MonoidalCategory C₂₃]
  {E : Type u} [Category.{v} E] [MonoidalCategory E]
  {T₁₂ : C₁ × C₂ ⥤ C₁₂} [T₁₂.Monoidal] {T₂₃ : C₂ × C₃ ⥤ C₂₃} [T₂₃.Monoidal]
  {T : C₁ × C₂₃ ⥤ E} [T.Monoidal] {T' : C₁₂ × C₃ ⥤ E} [T'.Monoidal]

/-- The images of three morphisms `x ⊗ c ⟶ c ⊗ x` under the two bracketings of a triple product
agree through the associativity constraint. -/
theorem associated_push {φ : ∀ (c₁ : C₁) (c₂ : C₂) (c₃ : C₃),
      T.obj (c₁, T₂₃.obj (c₂, c₃)) ≅ T'.obj (T₁₂.obj (c₁, c₂), c₃)}
    (hφ : ∀ {c₁ c₁' : C₁} {c₂ c₂' : C₂} {c₃ c₃' : C₃} (f₁ : c₁ ⟶ c₁') (f₂ : c₂ ⟶ c₂')
      (f₃ : c₃ ⟶ c₃'), T.map (Prod.mkHom f₁ (T₂₃.map (Prod.mkHom f₂ f₃))) ≫ (φ c₁' c₂' c₃').hom =
        (φ c₁ c₂ c₃).hom ≫ T'.map (Prod.mkHom (T₁₂.map (Prod.mkHom f₁ f₂)) f₃))
    (hμ : ∀ (c₁ c₁' : C₁) (c₂ c₂' : C₂) (c₃ c₃' : C₃),
      μ T (c₁, T₂₃.obj (c₂, c₃)) (c₁', T₂₃.obj (c₂', c₃')) ≫
          T.map (Prod.mkHom (𝟙 (c₁ ⊗ c₁')) (μ T₂₃ (c₂, c₃) (c₂', c₃'))) ≫
            (φ (c₁ ⊗ c₁') (c₂ ⊗ c₂') (c₃ ⊗ c₃')).hom =
        ((φ c₁ c₂ c₃).hom ⊗ₘ (φ c₁' c₂' c₃').hom) ≫
          μ T' (T₁₂.obj (c₁, c₂), c₃) (T₁₂.obj (c₁', c₂'), c₃') ≫
            T'.map (Prod.mkHom (μ T₁₂ (c₁, c₂) (c₁', c₂')) (𝟙 (c₃ ⊗ c₃'))))
    {x₁ c₁ : C₁} {x₂ c₂ : C₂} {x₃ c₃ : C₃} (b₁ : x₁ ⊗ c₁ ⟶ c₁ ⊗ x₁) (b₂ : x₂ ⊗ c₂ ⟶ c₂ ⊗ x₂)
    (b₃ : x₃ ⊗ c₃ ⟶ c₃ ⊗ x₃) :
    ((φ x₁ x₂ x₃).hom ⊗ₘ (φ c₁ c₂ c₃).hom) ≫
        μ T' (T₁₂.obj (x₁, x₂), x₃) (T₁₂.obj (c₁, c₂), c₃) ≫
          T'.map (Prod.mkHom (μ T₁₂ (x₁, x₂) (c₁, c₂) ≫ T₁₂.map (Prod.mkHom b₁ b₂) ≫
            δ T₁₂ (c₁, c₂) (x₁, x₂)) b₃) ≫
              δ T' (T₁₂.obj (c₁, c₂), c₃) (T₁₂.obj (x₁, x₂), x₃) =
      (μ T (x₁, T₂₃.obj (x₂, x₃)) (c₁, T₂₃.obj (c₂, c₃)) ≫
          T.map (Prod.mkHom b₁ (μ T₂₃ (x₂, x₃) (c₂, c₃) ≫ T₂₃.map (Prod.mkHom b₂ b₃) ≫
            δ T₂₃ (c₂, c₃) (x₂, x₃))) ≫
              δ T (c₁, T₂₃.obj (c₂, c₃)) (x₁, T₂₃.obj (x₂, x₃))) ≫
        ((φ c₁ c₂ c₃).hom ⊗ₘ (φ x₁ x₂ x₃).hom) := by
  have h1 : T'.map (Prod.mkHom (μ T₁₂ (x₁, x₂) (c₁, c₂) ≫ T₁₂.map (Prod.mkHom b₁ b₂) ≫
      δ T₁₂ (c₁, c₂) (x₁, x₂)) b₃) =
      T'.map (Prod.mkHom (μ T₁₂ (x₁, x₂) (c₁, c₂)) (𝟙 _)) ≫
        T'.map (Prod.mkHom (T₁₂.map (Prod.mkHom b₁ b₂)) b₃) ≫
          T'.map (Prod.mkHom (δ T₁₂ (c₁, c₂) (x₁, x₂)) (𝟙 _)) := by
    rw [← T'.map_comp, ← T'.map_comp]
    exact congrArg T'.map (Prod.ext rfl (by simp))
  have h2 : T.map (Prod.mkHom b₁ (μ T₂₃ (x₂, x₃) (c₂, c₃) ≫ T₂₃.map (Prod.mkHom b₂ b₃) ≫
      δ T₂₃ (c₂, c₃) (x₂, x₃))) =
      T.map (Prod.mkHom (𝟙 _) (μ T₂₃ (x₂, x₃) (c₂, c₃))) ≫
        T.map (Prod.mkHom b₁ (T₂₃.map (Prod.mkHom b₂ b₃))) ≫
          T.map (Prod.mkHom (𝟙 _) (δ T₂₃ (c₂, c₃) (x₂, x₃))) := by
    rw [← T.map_comp, ← T.map_comp]
    exact congrArg T.map (Prod.ext (by simp) rfl)
  have h3 : T.map (Prod.mkHom (𝟙 (c₁ ⊗ x₁)) (δ T₂₃ (c₂, c₃) (x₂, x₃))) ≫
      δ T (c₁, T₂₃.obj (c₂, c₃)) (x₁, T₂₃.obj (x₂, x₃)) ≫
        ((φ c₁ c₂ c₃).hom ⊗ₘ (φ x₁ x₂ x₃).hom) =
      (φ (c₁ ⊗ x₁) (c₂ ⊗ x₂) (c₃ ⊗ x₃)).hom ≫
        T'.map (Prod.mkHom (δ T₁₂ (c₁, c₂) (x₁, x₂)) (𝟙 (c₃ ⊗ x₃))) ≫
          δ T' (T₁₂.obj (c₁, c₂), c₃) (T₁₂.obj (x₁, x₂), x₃) := by
    have h4 : T'.map (Prod.mkHom (μ T₁₂ (c₁, c₂) (x₁, x₂)) (𝟙 (c₃ ⊗ x₃))) ≫
        T'.map (Prod.mkHom (δ T₁₂ (c₁, c₂) (x₁, x₂)) (𝟙 (c₃ ⊗ x₃))) = 𝟙 _ := by
      rw [← T'.map_comp, ← T'.map_id]
      exact congrArg T'.map (Prod.ext (Functor.Monoidal.μ_δ _ _ _) (Category.comp_id _))
    have h5 : T.map (Prod.mkHom (𝟙 (c₁ ⊗ x₁)) (δ T₂₃ (c₂, c₃) (x₂, x₃))) ≫
        T.map (Prod.mkHom (𝟙 (c₁ ⊗ x₁)) (μ T₂₃ (c₂, c₃) (x₂, x₃))) = 𝟙 _ := by
      rw [← T.map_comp, ← T.map_id]
      exact congrArg T.map (Prod.ext (Category.comp_id _) (Functor.Monoidal.δ_μ _ _ _))
    have h6 : ((φ c₁ c₂ c₃).hom ⊗ₘ (φ x₁ x₂ x₃).hom) =
        μ T (c₁, T₂₃.obj (c₂, c₃)) (x₁, T₂₃.obj (x₂, x₃)) ≫
          T.map (Prod.mkHom (𝟙 (c₁ ⊗ x₁)) (μ T₂₃ (c₂, c₃) (x₂, x₃))) ≫
            (φ (c₁ ⊗ x₁) (c₂ ⊗ x₂) (c₃ ⊗ x₃)).hom ≫
              T'.map (Prod.mkHom (δ T₁₂ (c₁, c₂) (x₁, x₂)) (𝟙 (c₃ ⊗ x₃))) ≫
                δ T' (T₁₂.obj (c₁, c₂), c₃) (T₁₂.obj (x₁, x₂), x₃) := by
      rw [reassoc_of% (hμ c₁ x₁ c₂ x₂ c₃ x₃), reassoc_of% h4, Functor.Monoidal.μ_δ,
        Category.comp_id]
    rw [h6, Functor.Monoidal.δ_μ_assoc, reassoc_of% h5]
  rw [h1, h2]
  simp only [Category.assoc]
  rw [h3, reassoc_of% (hφ b₁ b₂ b₃), reassoc_of% (hμ x₁ c₁ x₂ c₂ x₃ c₃)]

variable [Preadditive C₁] [Linear k C₁] [Preadditive C₂] [Linear k C₂] [Preadditive C₃]
  [Linear k C₃] [Preadditive C₁₂] [Linear k C₁₂] [MonoidalPreadditive C₁₂] [Preadditive C₂₃]
  [Linear k C₂₃] [MonoidalPreadditive C₂₃] [Preadditive E] [Linear k E] [MonoidalPreadditive E]

/-- The functors of pairs of central objects of two bracketings of a triple Deligne product are
two bracketings of one product, through the same associativity constraint. -/
theorem isAssociatedProduct_pairFunctor (h₁₂ : IsDeligneProduct k T₁₂)
    (h₂₃ : IsDeligneProduct k T₂₃) (h : IsDeligneProduct k T) (h' : IsDeligneProduct k T')
    (hφ : IsAssociatedProduct T₁₂ T₂₃ T T') :
    IsAssociatedProduct (pairFunctor h₁₂) (pairFunctor h₂₃) (pairFunctor h) (pairFunctor h') := by
  obtain ⟨φ, hn, hμ, hε⟩ := hφ
  have key : ∀ (X₁ : DrinfeldCenter C₁) (X₂ : DrinfeldCenter C₂) (X₃ : DrinfeldCenter C₃) (U : E),
      (φ ((forget C₁).obj X₁) ((forget C₂).obj X₂) ((forget C₃).obj X₃)).hom ▷ U ≫
          (halfBraiding ((pairFunctor h').obj ((pairFunctor h₁₂).obj (X₁, X₂), X₃)) U).hom =
        (halfBraiding ((pairFunctor h).obj (X₁, (pairFunctor h₂₃).obj (X₂, X₃))) U).hom ≫
          U ◁ (φ ((forget C₁).obj X₁) ((forget C₂).obj X₂) ((forget C₃).obj X₃)).hom := by
    intro X₁ X₂ X₃ U
    let Z := (pairFunctor h).obj (X₁, (pairFunctor h₂₃).obj (X₂, X₃))
    let Z' := (pairFunctor h').obj ((pairFunctor h₁₂).obj (X₁, X₂), X₃)
    refine DrinfeldCenter.comm_of_forall_obj h (Z := Z) (Z' := Z') ?_ U
    rintro ⟨c₁, d⟩
    obtain ⟨n, V₂, V₃, p, i, hs⟩ := h₂₃.exists_sum_comp_eq_id d
    refine halfBraiding_comm_of_sum (Z := Z) (Z' := Z')
      (V := fun a => T.obj (c₁, T₂₃.obj (V₂ a, V₃ a)))
      (fun a => T.map (Prod.mkHom (𝟙 c₁) (p a))) (fun a => T.map (Prod.mkHom (𝟙 c₁) (i a)))
      ?_ fun a => ?_
    · have := h.isBilinearCurried
      have : ((Functor.curry.obj T).obj c₁).Additive :=
        IsBilinearCurried.additive_obj (k := k) _ _
      refine Eq.trans ?_ (((Functor.curry.obj T).obj c₁).map_id d)
      rw [← hs, Functor.map_sum]
      exact Finset.sum_congr rfl fun a _ => (((Functor.curry.obj T).obj c₁).map_comp _ _).symm
    · refine halfBraiding_comm_of_iso (φ c₁ (V₂ a) (V₃ a))
        (halfBraiding_naturality Z' (φ c₁ (V₂ a) (V₃ a)).hom) ?_
      refine (congrArg (fun t => _ ≫ t) (halfBraiding_pairFunctor h'
        ((pairFunctor h₁₂).obj (X₁, X₂)) X₃ (halfBraiding_pairFunctor h₁₂ X₁ X₂ rfl rfl)
          rfl)).trans ?_
      refine Eq.trans ?_ (congrArg (fun t => t ≫ _) (halfBraiding_pairFunctor h X₁
        ((pairFunctor h₂₃).obj (X₂, X₃)) rfl (halfBraiding_pairFunctor h₂₃ X₂ X₃ rfl rfl))).symm
      exact associated_push hn hμ _ _ _
  refine ⟨fun X₁ X₂ X₃ => centreIso (φ ((forget C₁).obj X₁) ((forget C₂).obj X₂)
    ((forget C₃).obj X₃)) (key X₁ X₂ X₃), fun f₁ f₂ f₃ => DrinfeldCenter.hom_ext
      (hn ((forget C₁).map f₁) ((forget C₂).map f₂) ((forget C₃).map f₃)),
    fun X₁ Y₁ X₂ Y₂ X₃ Y₃ => DrinfeldCenter.hom_ext (hμ _ _ _ _ _ _), DrinfeldCenter.hom_ext hε⟩

end Associativity

section Unit

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] {U : V × C ⥤ C} [U.Monoidal]

/-- The image of a morphism `x ⊗ c ⟶ c ⊗ x` under a product with a unit is that morphism, through
the unit constraint. -/
theorem leftUnit_push {ψ : ∀ c : C, U.obj (𝟙_ V, c) ≅ c}
    (hψ : ∀ {c c' : C} (f : c ⟶ c'),
      U.map (Prod.mkHom (𝟙 (𝟙_ V)) f) ≫ (ψ c').hom = (ψ c).hom ≫ f)
    (hμ : ∀ c c' : C, μ U (𝟙_ V, c) (𝟙_ V, c') ≫
      U.map (Prod.mkHom (λ_ (𝟙_ V)).hom (𝟙 (c ⊗ c'))) ≫ (ψ (c ⊗ c')).hom =
        (ψ c).hom ⊗ₘ (ψ c').hom)
    {x c : C} (b : x ⊗ c ⟶ c ⊗ x) :
    ((ψ x).hom ⊗ₘ (ψ c).hom) ≫ b =
      (μ U (𝟙_ V, x) (𝟙_ V, c) ≫ U.map (Prod.mkHom ((λ_ (𝟙_ V)).hom ≫ (ρ_ (𝟙_ V)).inv) b) ≫
        δ U (𝟙_ V, c) (𝟙_ V, x)) ≫ ((ψ c).hom ⊗ₘ (ψ x).hom) := by
  have h1 : U.map (Prod.mkHom ((λ_ (𝟙_ V)).hom ≫ (ρ_ (𝟙_ V)).inv) b) ≫
      U.map (Prod.mkHom (λ_ (𝟙_ V)).hom (𝟙 (c ⊗ x))) =
      U.map (Prod.mkHom (λ_ (𝟙_ V)).hom (𝟙 (x ⊗ c))) ≫ U.map (Prod.mkHom (𝟙 (𝟙_ V)) b) := by
    rw [← U.map_comp, ← U.map_comp]
    refine congrArg U.map (Prod.ext ?_ ?_)
    · simp [unitors_equal]
    · simp
  rw [← hμ x c, ← hμ c x]
  simp only [Category.assoc]
  rw [Functor.Monoidal.δ_μ_assoc, reassoc_of% h1, hψ]

variable [Preadditive V] [Linear k V] [Preadditive C] [Linear k C] [MonoidalPreadditive C]

/-- The functor of pairs of central objects of a product with a unit, the vector spaces, is a
product with a unit, through the same unit constraint. -/
theorem isLeftUnitProduct_pairFunctor (hU : IsDeligneProduct k U)
    (hV : ∀ x : V, ∃ (n : ℕ) (p : Fin n → (x ⟶ 𝟙_ V)) (i : Fin n → (𝟙_ V ⟶ x)),
      ∑ a, p a ≫ i a = 𝟙 x) (h : IsLeftUnitProduct U) : IsLeftUnitProduct (pairFunctor hU) := by
  obtain ⟨ψ, hψ, hμ, hε⟩ := h
  have key : ∀ (X : DrinfeldCenter C) (u : C),
      (ψ ((forget C).obj X)).hom ▷ u ≫ (halfBraiding X u).hom =
        (halfBraiding ((pairFunctor hU).obj (𝟙_ (DrinfeldCenter V), X)) u).hom ≫
          u ◁ (ψ ((forget C).obj X)).hom := by
    intro X u
    let Z := (pairFunctor hU).obj (𝟙_ (DrinfeldCenter V), X)
    refine DrinfeldCenter.comm_of_forall_obj hU (Z := Z) (Z' := X) ?_ u
    rintro ⟨v, c⟩
    obtain ⟨n, p, i, hs⟩ := hV v
    refine halfBraiding_comm_of_sum (Z := Z) (Z' := X) (V := fun _ => U.obj (𝟙_ V, c))
      (fun a => U.map (Prod.mkHom (p a) (𝟙 c))) (fun a => U.map (Prod.mkHom (i a) (𝟙 c)))
      ?_ fun a => ?_
    · have := hU.isBilinearCurried
      have : ((Functor.curry.obj U).flip.obj c).Additive :=
        IsBilinearCurried.additive_obj (k := k) _ _
      refine Eq.trans ?_ (((Functor.curry.obj U).flip.obj c).map_id v)
      rw [← hs, Functor.map_sum]
      exact Finset.sum_congr rfl fun a _ =>
        (((Functor.curry.obj U).flip.obj c).map_comp _ _).symm
    · refine halfBraiding_comm_of_iso (ψ c) (halfBraiding_naturality X (ψ c).hom) ?_
      refine Eq.trans ?_ (congrArg (fun t => t ≫ _) (halfBraiding_pairFunctor hU
        (𝟙_ (DrinfeldCenter V)) X (congrArg Iso.hom (DrinfeldCenter.halfBraiding_unit (𝟙_ V)))
          rfl)).symm
      exact leftUnit_push hψ hμ _
  exact ⟨fun X => centreIso (ψ ((forget C).obj X)) (key X),
    fun f => DrinfeldCenter.hom_ext (hψ ((forget C).map f)),
    fun X Y => DrinfeldCenter.hom_ext (hμ _ _), DrinfeldCenter.hom_ext hε⟩

end Unit

section Symmetry

attribute [local instance] monoidalProdSwap

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {D : Type u} [Category.{v} D]
  [MonoidalCategory D] {E : Type u} [Category.{v} E] [MonoidalCategory E] {T : C × D ⥤ E}
  [T.Monoidal]

/-- The tensorator of a functor of two variables after an exchange of the variables. -/
theorem swap_μ (p q : D × C) :
    μ (CategoryTheory.Prod.swap D C ⋙ T) p q = μ T (p.2, p.1) (q.2, q.1) :=
  (congrArg (fun t => μ T (p.2, p.1) (q.2, q.1) ≫ t) (T.map_id _)).trans (Category.comp_id _)

/-- The inverse of the tensorator of a functor of two variables after an exchange of the
variables. -/
theorem swap_δ (p q : D × C) :
    δ (CategoryTheory.Prod.swap D C ⋙ T) p q = δ T (p.2, p.1) (q.2, q.1) :=
  (congrArg (fun t => t ≫ δ T (p.2, p.1) (q.2, q.1)) (T.map_id _)).trans (Category.id_comp _)

variable [Preadditive C] [Linear k C] [Preadditive D] [Linear k D] [Preadditive E] [Linear k E]
  [MonoidalPreadditive E]

/-- The functor of pairs of central objects of a product with its factors exchanged is that of the
product, after an exchange of the variables. -/
theorem exists_iso_pairFunctor_swap (hT : IsDeligneProduct k T)
    (hT' : IsDeligneProduct k (CategoryTheory.Prod.swap D C ⋙ T)) :
    ∃ e : CategoryTheory.Prod.swap (DrinfeldCenter D) (DrinfeldCenter C) ⋙ pairFunctor hT ≅
      pairFunctor hT', NatTrans.IsMonoidal e.hom := by
  have key : ∀ (X : DrinfeldCenter C) (Y : DrinfeldCenter D) (U : E),
      𝟙 (T.obj ((forget C).obj X, (forget D).obj Y)) ▷ U ≫
          (halfBraiding ((pairFunctor hT').obj (Y, X)) U).hom =
        (halfBraiding ((pairFunctor hT).obj (X, Y)) U).hom ≫
          U ◁ 𝟙 (T.obj ((forget C).obj X, (forget D).obj Y)) := by
    intro X Y U
    refine DrinfeldCenter.comm_of_forall_obj hT (Z := (pairFunctor hT).obj (X, Y))
      (Z' := (pairFunctor hT').obj (Y, X)) ?_ U
    rintro ⟨c, d⟩
    have h1 := halfBraiding_pairFunctor hT X Y (a := c) (b := d) rfl rfl
    have h2 := halfBraiding_pairFunctor hT' Y X (a := d) (b := c) rfl rfl
    rw [swap_μ, swap_δ] at h2
    have h3 : (halfBraiding ((pairFunctor hT').obj (Y, X)) (T.obj (c, d))).hom =
      (halfBraiding ((pairFunctor hT).obj (X, Y)) (T.obj (c, d))).hom := h2.trans h1.symm
    exact ((congrArg (fun t => t ≫ _) (id_whiskerRight _ _)).trans (Category.id_comp _)).trans
      (h3.trans ((congrArg (fun t => _ ≫ t) (MonoidalCategory.whiskerLeft_id _ _)).trans
        (Category.comp_id _)).symm)
  refine ⟨NatIso.ofComponents (fun p => centreIso (Iso.refl _) (key p.2 p.1)) fun {p q} f =>
    DrinfeldCenter.hom_ext ((Category.comp_id _).trans (Category.id_comp _).symm),
      { unit := DrinfeldCenter.hom_ext (Category.comp_id _)
        tensor := fun p q => DrinfeldCenter.hom_ext ((Category.comp_id _).trans
          ((congrArg (fun t => t ≫ _) (id_tensorHom_id _ _)).trans (Category.id_comp _)).symm) }⟩

end Symmetry

end FurtherTheorems.CentreMonoidality
