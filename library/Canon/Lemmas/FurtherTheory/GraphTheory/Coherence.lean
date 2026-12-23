/-
Coherence of the multiplication of a universal construction.
-/
import Canon.Lemmas.DGGPR.Universal.GraphCategory
import Canon.Lemmas.SkeinStructure.Interface.UniversalConstruction
import Canon.Lemmas.StatementNotions.DGGPR.GluingTarget
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# Coherence of the multiplication of a universal construction

The universal construction on an invariant of closed cobordisms is a functor, and isomorphisms
`V(S) ⊗ V(T) ≅ V(S ⊔ T)` that are natural and respect the empty surface on the left make it a
symmetric monoidal functor: the classes of cobordisms span, and on them every coherence condition
is an equation between cobordisms.

## Main results

* `FurtherTheory.GraphTheory.isGraphFunctor_of_natural`.
-/

open CategoryTheory MonoidalCategory DGGPR DGGPR.DecoratedCobordism SkeinStructure.GraphBasis
open BordismB ReshetikhinTuraev
open scoped TensorProduct

noncomputable section

universe w v u

namespace FurtherTheory.GraphTheory

section Points

universe v₁ v₂ u₁ u₂

variable {𝒞 : Type u₁} [Category.{v₁} 𝒞] [MonoidalCategory 𝒞] {V : Type u₂} [Category.{v₂} V]
  [MonoidalCategory V] (F : 𝒞 ⥤ V) (ε : 𝟙_ V ≅ F.obj (𝟙_ 𝒞))
  (μ : ∀ X Y : 𝒞, F.obj X ⊗ F.obj Y ≅ F.obj (X ⊗ Y))

/-- The image of a point `𝟙 ⟶ X` under a functor with a unit isomorphism. -/
def point {X : 𝒞} (f : 𝟙_ 𝒞 ⟶ X) : 𝟙_ V ⟶ F.obj X :=
  ε.hom ≫ F.map f

/-- A point followed by a morphism. -/
theorem point_comp {X Y : 𝒞} (f : 𝟙_ 𝒞 ⟶ X) (g : X ⟶ Y) :
    point F ε f ≫ F.map g = point F ε (f ≫ g) := by
  simp [point]

variable {F ε μ}

/-- The multiplication of two points. -/
theorem point_tensor
    (hμ : ∀ {X Y X' Y' : 𝒞} (f : X ⟶ Y) (g : X' ⟶ Y'),
      (F.map f ⊗ₘ F.map g) ≫ (μ Y Y').hom = (μ X X').hom ≫ F.map (f ⊗ₘ g))
    (hl : ∀ X, (λ_ (F.obj X)).hom =
      ε.hom ▷ F.obj X ≫ (μ (𝟙_ 𝒞) X).hom ≫ F.map (λ_ X).hom)
    {X Y : 𝒞} (f : 𝟙_ 𝒞 ⟶ X) (g : 𝟙_ 𝒞 ⟶ Y) :
    (point F ε f ⊗ₘ point F ε g) ≫ (μ X Y).hom =
      (λ_ (𝟙_ V)).hom ≫ point F ε ((λ_ (𝟙_ 𝒞)).inv ≫ (f ⊗ₘ g)) := by
  have h1 : (ε.hom ▷ F.obj (𝟙_ 𝒞)) ≫ (μ (𝟙_ 𝒞) (𝟙_ 𝒞)).hom =
      (λ_ (F.obj (𝟙_ 𝒞))).hom ≫ F.map (λ_ (𝟙_ 𝒞)).inv := by
    rw [hl, Category.assoc, Category.assoc, ← F.map_comp, Iso.hom_inv_id, F.map_id, Category.comp_id]
  have h2 : (ε.hom ⊗ₘ ε.hom) ≫ (μ (𝟙_ 𝒞) (𝟙_ 𝒞)).hom =
      (λ_ (𝟙_ V)).hom ≫ ε.hom ≫ F.map (λ_ (𝟙_ 𝒞)).inv := by
    rw [tensorHom_def', Category.assoc, h1, leftUnitor_naturality_assoc]
  rw [point, point, ← tensorHom_comp_tensorHom, Category.assoc, hμ, reassoc_of% h2, point,
    F.map_comp]

/-- On points the multiplication is associative. -/
theorem point_associativity
    (hμ : ∀ {X Y X' Y' : 𝒞} (f : X ⟶ Y) (g : X' ⟶ Y'),
      (F.map f ⊗ₘ F.map g) ≫ (μ Y Y').hom = (μ X X').hom ≫ F.map (f ⊗ₘ g))
    (hl : ∀ X, (λ_ (F.obj X)).hom =
      ε.hom ▷ F.obj X ≫ (μ (𝟙_ 𝒞) X).hom ≫ F.map (λ_ X).hom)
    {X Y Z : 𝒞} (f : 𝟙_ 𝒞 ⟶ X) (g : 𝟙_ 𝒞 ⟶ Y) (h : 𝟙_ 𝒞 ⟶ Z) :
    ((point F ε f ⊗ₘ point F ε g) ⊗ₘ point F ε h) ≫ ((μ X Y).hom ▷ F.obj Z) ≫
        (μ (X ⊗ Y) Z).hom ≫ F.map (α_ X Y Z).hom =
      ((point F ε f ⊗ₘ point F ε g) ⊗ₘ point F ε h) ≫ (α_ _ _ _).hom ≫
        (F.obj X ◁ (μ Y Z).hom) ≫ (μ X (Y ⊗ Z)).hom := by
  have e1 : ((point F ε f ⊗ₘ point F ε g) ⊗ₘ point F ε h) ≫ ((μ X Y).hom ▷ F.obj Z) =
      ((λ_ (𝟙_ V)).hom ▷ 𝟙_ V) ≫
        (point F ε ((λ_ (𝟙_ 𝒞)).inv ≫ (f ⊗ₘ g)) ⊗ₘ point F ε h) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, point_tensor hμ hl, Category.comp_id,
      ← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
  have e2 : (point F ε f ⊗ₘ point F ε g ⊗ₘ point F ε h) ≫ (F.obj X ◁ (μ Y Z).hom) =
      (𝟙_ V ◁ (λ_ (𝟙_ V)).hom) ≫
        (point F ε f ⊗ₘ point F ε ((λ_ (𝟙_ 𝒞)).inv ≫ (g ⊗ₘ h))) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, point_tensor hμ hl, Category.comp_id,
      ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
  rw [reassoc_of% e1, associator_naturality_assoc, reassoc_of% e2, ← Category.assoc (_ ⊗ₘ _),
    point_tensor hμ hl, point_tensor hμ hl, Category.assoc, point_comp]
  have e3 : (λ_ (𝟙_ 𝒞)).inv ≫ ((λ_ (𝟙_ 𝒞)).inv ≫ (f ⊗ₘ g) ⊗ₘ h) ≫ (α_ X Y Z).hom =
      (λ_ (𝟙_ 𝒞)).inv ≫ (f ⊗ₘ (λ_ (𝟙_ 𝒞)).inv ≫ (g ⊗ₘ h)) := by
    have a : ((λ_ (𝟙_ 𝒞)).inv ≫ (f ⊗ₘ g) ⊗ₘ h) =
        ((λ_ (𝟙_ 𝒞)).inv ▷ 𝟙_ 𝒞) ≫ ((f ⊗ₘ g) ⊗ₘ h) := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
    have b : (f ⊗ₘ (λ_ (𝟙_ 𝒞)).inv ≫ (g ⊗ₘ h)) =
        (𝟙_ 𝒞 ◁ (λ_ (𝟙_ 𝒞)).inv) ≫ (f ⊗ₘ g ⊗ₘ h) := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
    have c : (λ_ (𝟙_ 𝒞)).inv ≫ (λ_ (𝟙_ 𝒞)).inv ▷ 𝟙_ 𝒞 ≫ (α_ (𝟙_ 𝒞) (𝟙_ 𝒞) (𝟙_ 𝒞)).hom =
        (λ_ (𝟙_ 𝒞)).inv ≫ 𝟙_ 𝒞 ◁ (λ_ (𝟙_ 𝒞)).inv := by
      monoidal
    rw [a, b, Category.assoc, associator_naturality, reassoc_of% c]
  have e4 : (λ_ (𝟙_ V)).hom ▷ 𝟙_ V ≫ (λ_ (𝟙_ V)).hom =
      (α_ (𝟙_ V) (𝟙_ V) (𝟙_ V)).hom ≫ 𝟙_ V ◁ (λ_ (𝟙_ V)).hom ≫ (λ_ (𝟙_ V)).hom := by
    monoidal
  rw [Category.assoc, e3, reassoc_of% e4]

/-- On points the multiplication respects the unit on the right. -/
theorem point_right_unitality
    (hμ : ∀ {X Y X' Y' : 𝒞} (f : X ⟶ Y) (g : X' ⟶ Y'),
      (F.map f ⊗ₘ F.map g) ≫ (μ Y Y').hom = (μ X X').hom ≫ F.map (f ⊗ₘ g))
    (hl : ∀ X, (λ_ (F.obj X)).hom =
      ε.hom ▷ F.obj X ≫ (μ (𝟙_ 𝒞) X).hom ≫ F.map (λ_ X).hom)
    {X : 𝒞} (f : 𝟙_ 𝒞 ⟶ X) :
    point F ε f ≫ (ρ_ (F.obj X)).inv ≫ (F.obj X ◁ ε.hom) ≫ (μ X (𝟙_ 𝒞)).hom ≫ F.map (ρ_ X).hom =
      point F ε f := by
  have h0 : ε.hom = point F ε (𝟙 (𝟙_ 𝒞)) := by simp [point]
  have e1 : point F ε f ≫ (ρ_ (F.obj X)).inv ≫ (F.obj X ◁ ε.hom) =
      (ρ_ (𝟙_ V)).inv ≫ (point F ε f ⊗ₘ point F ε (𝟙 (𝟙_ 𝒞))) := by
    rw [← h0, rightUnitor_inv_naturality_assoc, MonoidalCategory.tensorHom_def]
  have e2 : (λ_ (𝟙_ 𝒞)).inv ≫ (f ⊗ₘ 𝟙 (𝟙_ 𝒞)) ≫ (ρ_ X).hom = f := by
    rw [tensorHom_id, rightUnitor_naturality, ← unitors_equal, Iso.inv_hom_id_assoc]
  rw [reassoc_of% e1, ← Category.assoc (_ ⊗ₘ _), point_tensor hμ hl, Category.assoc, point_comp,
    Category.assoc, e2, unitors_equal, Iso.inv_hom_id_assoc]

/-- On points the multiplication respects the symmetry. -/
theorem point_braided [BraidedCategory 𝒞] [BraidedCategory V]
    (hμ : ∀ {X Y X' Y' : 𝒞} (f : X ⟶ Y) (g : X' ⟶ Y'),
      (F.map f ⊗ₘ F.map g) ≫ (μ Y Y').hom = (μ X X').hom ≫ F.map (f ⊗ₘ g))
    (hl : ∀ X, (λ_ (F.obj X)).hom =
      ε.hom ▷ F.obj X ≫ (μ (𝟙_ 𝒞) X).hom ≫ F.map (λ_ X).hom)
    {X Y : 𝒞} (f : 𝟙_ 𝒞 ⟶ X) (g : 𝟙_ 𝒞 ⟶ Y) :
    (point F ε f ⊗ₘ point F ε g) ≫ (μ X Y).hom ≫ F.map (β_ X Y).hom =
      (point F ε f ⊗ₘ point F ε g) ≫ (β_ (F.obj X) (F.obj Y)).hom ≫ (μ Y X).hom := by
  have e1 : (λ_ (𝟙_ 𝒞)).inv ≫ (f ⊗ₘ g) ≫ (β_ X Y).hom = (λ_ (𝟙_ 𝒞)).inv ≫ (g ⊗ₘ f) := by
    rw [BraidedCategory.braiding_naturality, braiding_tensorUnit_left, Category.assoc,
      Iso.inv_hom_id_assoc, unitors_inv_equal]
  have e2 : (β_ (𝟙_ V) (𝟙_ V)).hom ≫ (λ_ (𝟙_ V)).hom = (λ_ (𝟙_ V)).hom := by
    rw [braiding_tensorUnit_left, Category.assoc, ← unitors_inv_equal, Iso.inv_hom_id, Category.comp_id]
  rw [← Category.assoc, point_tensor hμ hl, Category.assoc, point_comp, Category.assoc, e1,
    BraidedCategory.braiding_naturality_assoc, point_tensor hμ hl, reassoc_of% e2]

end Points

variable {k : Type w} [Field k]

/-- Maps from the line whose values at `1` span a vector space. -/
def Spans {I : Type*} {A : ModuleCat.{w} k} (a : I → (𝟙_ (ModuleCat.{w} k) ⟶ A)) : Prop :=
  Submodule.span k (Set.range fun i => (a i).hom (1 : k)) = ⊤

/-- Two maps agree when they agree on vectors that span. -/
theorem Spans.ext {A Z : ModuleCat.{w} k} {I : Type*} {a : I → (𝟙_ (ModuleCat.{w} k) ⟶ A)}
    (ha : Spans a) {f g : A ⟶ Z} (h : ∀ i, a i ≫ f = a i ≫ g) : f = g :=
  ModuleCat.hom_ext (LinearMap.ext_on_range ha fun i =>
    congrArg (fun φ : 𝟙_ (ModuleCat.{w} k) ⟶ Z => φ.hom (1 : k)) (h i))

/-- The products of vectors that span two spaces span the tensor product. -/
theorem Spans.tensor {A B : ModuleCat.{w} k} {I J : Type*} {a : I → (𝟙_ (ModuleCat.{w} k) ⟶ A)}
    {b : J → (𝟙_ (ModuleCat.{w} k) ⟶ B)} (ha : Spans a) (hb : Spans b) :
    Spans fun p : I × J => (λ_ (𝟙_ (ModuleCat.{w} k))).inv ≫ (a p.1 ⊗ₘ b p.2) := by
  have hval : ∀ p : I × J, ((λ_ (𝟙_ (ModuleCat.{w} k))).inv ≫ (a p.1 ⊗ₘ b p.2)).hom (1 : k) =
      (a p.1).hom (1 : k) ⊗ₜ[k] (b p.2).hom (1 : k) := fun _ => rfl
  rw [Spans, eq_top_iff, ← TensorProduct.map₂_mk_top_top_eq_top k A B, ← ha, ← hb,
    Submodule.map₂_span_span]
  refine Submodule.span_mono ?_
  rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
  exact ⟨(i, j), hval (i, j)⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {obj : DecoratedSurface C → ModuleCat.{w} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {u : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty}
  {τ : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty → k}

/-- The classes of the fillings span. -/
theorem spans_fillings (h : IsUniversalConstruction k τ obj map u) (S : DecoratedSurface C) :
    Spans fun H : DecoratedCobordism DecoratedSurface.empty S => u.hom ≫ map H :=
  IsUniversalConstruction.span_fillings h S

/-- Two maps out of a space agree when they agree on the classes of fillings. -/
theorem hom_ext_fillings (h : IsUniversalConstruction k τ obj map u) {S : DecoratedSurface C}
    {Z : ModuleCat.{w} k} {f g : obj S ⟶ Z}
    (hfg : ∀ H : DecoratedCobordism DecoratedSurface.empty S, u.hom ≫ map H ≫ f = u.hom ≫ map H ≫ g) :
    f = g :=
  (spans_fillings h S).ext fun H => by simpa using hfg H

/-- A cobordism takes the class of a filling to that of every composite. -/
theorem fill_comp (h : IsUniversalConstruction k τ obj map u) {S T : DecoratedSurface C}
    {H : DecoratedCobordism DecoratedSurface.empty S} {M : DecoratedCobordism S T}
    {X : DecoratedCobordism DecoratedSurface.empty T} (hX : H.IsGluing M X) :
    u.hom ≫ map H ≫ map M = u.hom ≫ map X :=
  ModuleCat.hom_ext (LinearMap.ext_ring (h.map_vector H M X hX))

/-- Diffeomorphic fillings have the same class. -/
theorem fill_congr (h : IsUniversalConstruction k τ obj map u) {S : DecoratedSurface C}
    {X X' : DecoratedCobordism DecoratedSurface.empty S} (e : X.IsDiffeomorphic X') :
    u.hom ≫ map X = u.hom ≫ map X' := by
  obtain ⟨I, -, hI⟩ := exists_isMappingCylinder
    (SurfaceIso.refl (DecoratedSurface.empty : DecoratedSurface C))
  obtain ⟨Y, hY⟩ := exists_isGluing I X
  have hYX : Y.IsDiffeomorphic X := (cobordismLaws C).refl_gluing I X Y hI hY
  exact (fill_comp h (StatementNotions.DGGPR.isGluing_of_isDiffeomorphic hY hYX)).symm.trans
    (fill_comp h (StatementNotions.DGGPR.isGluing_of_isDiffeomorphic hY (hYX.trans e)))

/-- Diffeomorphic cobordisms act in the same way. -/
theorem map_congr_of_isUniversalConstruction (h : IsUniversalConstruction k τ obj map u)
    {S T : DecoratedSurface C} {M M' : DecoratedCobordism S T} (e : M.IsDiffeomorphic M') :
    map M = map M' := hom_ext_fillings h fun H => by
  obtain ⟨X, hX⟩ := exists_isGluing H M
  obtain ⟨X', hX'⟩ := exists_isGluing H M'
  rw [fill_comp h hX, fill_comp h hX']
  exact fill_congr h (hX.isDiffeomorphic_congr (isDiffeomorphic_refl H) e hX')

/-- Composites act by composition. -/
theorem map_comp_of_isUniversalConstruction (h : IsUniversalConstruction k τ obj map u)
    {R S T : DecoratedSurface C} {M : DecoratedCobordism R S} {N : DecoratedCobordism S T}
    {X : DecoratedCobordism R T} (hX : M.IsGluing N X) : map X = map M ≫ map N :=
  hom_ext_fillings h fun H => by
    obtain ⟨Y, hY⟩ := exists_isGluing H M
    obtain ⟨Z, hZ⟩ := exists_isGluing Y N
    obtain ⟨Z', hZ'⟩ := exists_isGluing H X
    rw [fill_comp h hZ', ← Category.assoc (map H), ← Category.assoc u.hom, fill_comp h hY,
      Category.assoc, fill_comp h hZ]
    exact (fill_congr h ((cobordismLaws C).gluing_assoc H M N Y X Z Z' hY hX hZ hZ')).symm

/-- Identity cylinders act as identities. -/
theorem map_id_of_isUniversalConstruction (h : IsUniversalConstruction k τ obj map u)
    {S : DecoratedSurface C} {I : DecoratedCobordism S S}
    (hI : I.IsMappingCylinder (SurfaceIso.refl S).toDiffeomorph) : map I = 𝟙 (obj S) :=
  hom_ext_fillings h fun H => by
    obtain ⟨Y, hY⟩ := exists_isGluing H I
    rw [fill_comp h hY, Category.comp_id]
    exact fill_congr h ((cobordismLaws C).gluing_refl I H Y hI hY)

/-- The action on classes of cobordisms. -/
def homMap (h : IsUniversalConstruction k τ obj map u) {S T : GraphCob C} (f : S ⟶ T) :
    obj S.surface ⟶ obj T.surface :=
  Quotient.lift map (fun _ _ e => map_congr_of_isUniversalConstruction h e) f

/-- The action of the class of a cobordism. -/
theorem homMap_homMk (h : IsUniversalConstruction k τ obj map u) {S T : GraphCob C}
    (M : DecoratedCobordism S.surface T.surface) :
    homMap h (GraphCob.homMk M : S ⟶ T) = map M :=
  rfl

/-- The action respects composition. -/
theorem homMap_comp (h : IsUniversalConstruction k τ obj map u) {R S T : GraphCob C} (f : R ⟶ S)
    (g : S ⟶ T) : homMap h (f ≫ g) = homMap h f ≫ homMap h g := by
  obtain ⟨M, rfl⟩ := GraphCob.exists_homMk f
  obtain ⟨N, rfl⟩ := GraphCob.exists_homMk g
  obtain ⟨X, hX⟩ := exists_isGluing M N
  rw [GraphCob.homMk_comp hX]
  exact map_comp_of_isUniversalConstruction h hX

/-- The action respects identities. -/
theorem homMap_id (h : IsUniversalConstruction k τ obj map u) (S : GraphCob C) :
    homMap h (𝟙 S) = 𝟙 (obj S.surface) := by
  obtain ⟨I, -, hI⟩ := exists_isMappingCylinder (SurfaceIso.refl S.surface)
  rw [← GraphCob.ofIso_refl, GraphCob.ofIso_eq_homMk _ hI]
  exact map_id_of_isUniversalConstruction h hI

/-- The universal construction as a functor on the category of decorated cobordisms. -/
@[simps]
def functorOf (h : IsUniversalConstruction k τ obj map u) : GraphCob C ⥤ ModuleCat.{w} k where
  obj S := obj S.surface
  map f := homMap h f
  map_id := homMap_id h
  map_comp := homMap_comp h

/-- **Coherence is automatic.**  On a universal construction, isomorphisms `V(S) ⊗ V(T) ≅ V(S ⊔ T)`
that are natural and respect the empty surface on the left make a symmetric monoidal functor. -/
theorem isGraphFunctor_of_natural (h : IsUniversalConstruction k τ obj map u)
    (hμ : ∀ {S T S' T' : DecoratedSurface C} (M : DecoratedCobordism S T)
      (M' : DecoratedCobordism S' T') (X : DecoratedCobordism (S.sum S') (T.sum T')),
      M.IsDisjointUnion M' X → (map M ⊗ₘ map M') ≫ (μ T T').hom = (μ S S').hom ≫ map X)
    (hu : ∀ (S : DecoratedSurface C) (L : DecoratedCobordism (DecoratedSurface.empty.sum S) S),
      L.IsMappingCylinder (ClosedOrientedManifold.emptySum S.surface) →
        (λ_ (obj S)).hom = (u.hom ▷ obj S) ≫ (μ DecoratedSurface.empty S).hom ≫ map L) :
    IsGraphFunctor obj map μ u := by
  let F := functorOf h
  let ε : 𝟙_ (ModuleCat.{w} k) ≅ F.obj (𝟙_ (GraphCob C)) := u
  let m : ∀ X Y : GraphCob C, F.obj X ⊗ F.obj Y ≅ F.obj (X ⊗ Y) := fun X Y => μ X.surface Y.surface
  have hm : ∀ {X Y X' Y' : GraphCob C} (f : X ⟶ Y) (g : X' ⟶ Y'),
      (F.map f ⊗ₘ F.map g) ≫ (m Y Y').hom = (m X X').hom ≫ F.map (f ⊗ₘ g) := by
    intro X Y X' Y' f g
    obtain ⟨M, rfl⟩ := GraphCob.exists_homMk f
    obtain ⟨N, rfl⟩ := GraphCob.exists_homMk g
    obtain ⟨W, -, hW⟩ := exists_isDisjointUnion M N
    rw [GraphCob.homMk_tensor hW]
    exact hμ M N W hW
  have hl : ∀ X, (λ_ (F.obj X)).hom =
      ε.hom ▷ F.obj X ≫ (m (𝟙_ (GraphCob C)) X).hom ≫ F.map (λ_ X).hom := by
    intro X
    obtain ⟨L, -, hL⟩ := exists_isMappingCylinder (SurfaceIso.emptySum X.surface)
    have e : (λ_ X).hom = GraphCob.homMk (S := 𝟙_ _ ⊗ X) (T := X) L :=
      GraphCob.ofIso_eq_homMk _ hL
    rw [e]
    exact hu X.surface L hL
  have hs := spans_fillings h
  refine ⟨fun _ _ _ hX => map_comp_of_isUniversalConstruction h hX, hμ,
    fun _ _ e => map_congr_of_isUniversalConstruction h e,
    fun S I hI => map_id_of_isUniversalConstruction h hI, fun S T U A hA => ?_, hu, fun S R hR => ?_,
    fun S T B hB => ?_⟩
  · have eA : map A = F.map (α_ (⟨S⟩ : GraphCob C) ⟨T⟩ ⟨U⟩).hom :=
      (congrArg (homMap h) (GraphCob.ofIso_eq_homMk (S := (⟨S⟩ ⊗ ⟨T⟩) ⊗ ⟨U⟩)
        (T := ⟨S⟩ ⊗ ⟨T⟩ ⊗ ⟨U⟩) (SurfaceIso.sumAssoc S T U) hA)).symm
    refine (((hs S).tensor (hs T)).tensor (hs U)).ext fun p => ?_
    have key := point_associativity (μ := m) hm hl (X := ⟨S⟩) (Y := ⟨T⟩) (Z := ⟨U⟩)
      (GraphCob.homMk p.1.1) (GraphCob.homMk p.1.2) (GraphCob.homMk p.2)
    have split : ((λ_ (𝟙_ (ModuleCat.{w} k))).inv ≫ ((u.hom ≫ map p.1.1) ⊗ₘ (u.hom ≫ map p.1.2)) ⊗ₘ
        (u.hom ≫ map p.2)) = ((λ_ (𝟙_ (ModuleCat.{w} k))).inv ▷ 𝟙_ (ModuleCat.{w} k)) ≫
          (((u.hom ≫ map p.1.1) ⊗ₘ (u.hom ≫ map p.1.2)) ⊗ₘ (u.hom ≫ map p.2)) := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
    rw [Category.assoc, Category.assoc, split, Category.assoc, Category.assoc, eA]
    exact congrArg (fun f => _ ≫ _ ≫ f) key
  · have eR : map R = F.map (ρ_ (⟨S⟩ : GraphCob C)).hom :=
      (congrArg (homMap h) (GraphCob.ofIso_eq_homMk (S := ⟨S⟩ ⊗ 𝟙_ _) (T := ⟨S⟩)
        (SurfaceIso.sumEmpty S) hR)).symm
    refine ((Iso.inv_comp_eq_id _).1 ((hs S).ext fun H => ?_)).symm
    rw [eR]
    exact (point_right_unitality (μ := m) hm hl (X := ⟨S⟩) (GraphCob.homMk H)).trans
      (Category.comp_id _).symm
  · have eB : map B = F.map (β_ (⟨S⟩ : GraphCob C) ⟨T⟩).hom :=
      (congrArg (homMap h) (GraphCob.ofIso_eq_homMk (S := ⟨S⟩ ⊗ ⟨T⟩) (T := ⟨T⟩ ⊗ ⟨S⟩)
        (SurfaceIso.sumComm S T) hB)).symm
    refine ((hs S).tensor (hs T)).ext fun p => ?_
    rw [Category.assoc, Category.assoc, eB]
    exact congrArg (fun f => _ ≫ f) (point_braided (μ := m) hm hl (X := ⟨S⟩) (Y := ⟨T⟩)
      (GraphCob.homMk p.1) (GraphCob.homMk p.2))

end FurtherTheory.GraphTheory

end
