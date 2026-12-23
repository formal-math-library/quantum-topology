/-
Every endofunctor of the evaluation is the translation by an object of the centre.
-/
import Canon.Lemmas.FusionFieldTheory.Boundary.GraphEndo
import Canon.Lemmas.FusionFieldTheory.Boundary.ShiftLineator
import Canon.Lemmas.FusionFieldTheory.Converse.CentreAction
import Canon.Lemmas.FusionFieldTheory.Dualizable.Reading

/-!
# Endofunctors of the evaluation

A bimodule endofunctor of the evaluation of the duality between `C` and its opposite commutes with
the two-sided translations, so it is tensoring by its value at the unit, which its lineators make
an object of the centre: it is the translation by that object. Hence the units of the adjunctions
with the evaluation differ by such translations.

## Main results

* `FusionFieldTheory.Boundary.evaluationShiftLineator`: the two-sided lineator.
* `FusionFieldTheory.Boundary.exists_iso_actCenter_centerLift`: the endofunctors.
* `FusionFieldTheory.Boundary.exists_unit_eq_actCenter_centerLift`: the units.
-/

namespace FusionFieldTheory.Boundary

open CategoryTheory Bicategory

/-- Every 2-morphism out of the identity factors through the unit of an adjunction. -/
private theorem unit_comp_whiskerLeft {B : Type*} [Bicategory B] {a b : B} {f : a ⟶ b}
    {g h : b ⟶ a} (adj : Bicategory.Adjunction f g) (u : 𝟙 a ⟶ f ≫ h) :
    adj.unit ≫ f ◁ ((ρ_ g).inv ≫ g ◁ u ≫ (α_ g f h).inv ≫ adj.counit ▷ h ≫ (λ_ h).hom) = u := by
  have t : adj.unit ▷ f ⊗≫ f ◁ adj.counit = (λ_ f).hom ≫ (ρ_ f).inv := adj.left_triangle
  calc
    _ = 𝟙 (𝟙 a) ⊗≫ (adj.unit ▷ 𝟙 a ≫ (f ≫ g) ◁ u) ⊗≫ f ◁ adj.counit ▷ h ⊗≫ 𝟙 (f ≫ h) := by
      bicategory
    _ = u ⊗≫ (adj.unit ▷ f ⊗≫ f ◁ adj.counit) ▷ h ⊗≫ 𝟙 (f ≫ h) := by
      rw [← Bicategory.whisker_exchange]
      bicategory
    _ = u := by
      rw [t]
      bicategory

/-- A 2-morphism out of a right adjoint is recovered from its composite with the unit. -/
private theorem whiskerLeft_unit_comp {B : Type*} [Bicategory B] {a b : B} {f : a ⟶ b}
    {g h : b ⟶ a} (adj : Bicategory.Adjunction f g) (φ : g ⟶ h) :
    (ρ_ g).inv ≫ g ◁ (adj.unit ≫ f ◁ φ) ≫ (α_ g f h).inv ≫ adj.counit ▷ h ≫ (λ_ h).hom = φ := by
  have t : g ◁ adj.unit ⊗≫ adj.counit ▷ g = (ρ_ g).hom ≫ (λ_ g).inv := adj.right_triangle
  calc
    _ = 𝟙 g ⊗≫ g ◁ adj.unit ⊗≫ ((g ≫ f) ◁ φ ≫ adj.counit ▷ h) ⊗≫ 𝟙 h := by
      bicategory
    _ = 𝟙 g ⊗≫ (g ◁ adj.unit ⊗≫ adj.counit ▷ g) ⊗≫ φ := by
      rw [Bicategory.whisker_exchange]
      bicategory
    _ = φ := by
      rw [t]
      bicategory

/-- 2-morphisms out of a right adjoint agree when their composites with the unit do. -/
private theorem unit_hom_ext {B : Type*} [Bicategory B] {a b : B} {f : a ⟶ b}
    {g h : b ⟶ a} (adj : Bicategory.Adjunction f g) {φ ψ : g ⟶ h}
    (e : adj.unit ≫ f ◁ φ = adj.unit ≫ f ◁ ψ) : φ = ψ := by
  have h₁ := whiskerLeft_unit_comp adj φ
  rw [e] at h₁
  exact h₁.symm.trans (whiskerLeft_unit_comp adj ψ)

/-- The units of two adjunctions differ by an invertible 2-morphism. -/
private theorem exists_isIso_unit_eq {B : Type*} [Bicategory B] {a b : B} {f : a ⟶ b}
    {g : b ⟶ a} (adj adj' : Bicategory.Adjunction f g) :
    ∃ φ : g ⟶ g, IsIso φ ∧ adj.unit ≫ f ◁ φ = adj'.unit := by
  obtain ⟨φ, hφ⟩ : ∃ φ : g ⟶ g, adj.unit ≫ f ◁ φ = adj'.unit :=
    ⟨_, unit_comp_whiskerLeft adj adj'.unit⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : g ⟶ g, adj'.unit ≫ f ◁ ψ = adj.unit :=
    ⟨_, unit_comp_whiskerLeft adj' adj.unit⟩
  refine ⟨φ, ⟨⟨ψ, ?_, ?_⟩⟩, hφ⟩
  · exact unit_hom_ext adj (by
      rw [Bicategory.whiskerLeft_comp, reassoc_of% hφ, hψ, Bicategory.whiskerLeft_id,
        Category.comp_id])
  · exact unit_hom_ext adj' (by
      rw [Bicategory.whiskerLeft_comp, reassoc_of% hψ, hφ, Bicategory.whiskerLeft_id,
        Category.comp_id])

end FusionFieldTheory.Boundary

open CategoryTheory MonoidalCategory MonoidalOpposite TensorCat TensorCat.FinBimodCat
open TensorCat.FinTensorCat (vect)
open scoped MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.OplaxLeftLinear Functor.OplaxRightLinear

namespace FusionFieldTheory.Boundary

universe w w₁ v₁ u₁

variable {k : Type w} [Field k] {C E : FinTensorCat.{w, w, w + 1} k}
  (P : FinTensorCat.Product C C.mop E) (g : P.evaluation ⟶ P.evaluation)

/-- An endofunctor of the evaluation as an endofunctor of `C`. -/
noncomputable abbrev evalEndoFunctor : C.carrier ⥤ C.carrier := g.toFunctor

/-- The lineator of an endofunctor of the evaluation at a pair, as a morphism of `C`. -/
noncomputable def evalLinear (x : C.carrier × C.mop.carrier) (m : C.carrier) :
    (evalEndoFunctor P g).obj ((x.1 ⊗ m) ⊗ x.2.unmop) ⟶
      (x.1 ⊗ (evalEndoFunctor P g).obj m) ⊗ x.2.unmop :=
  let m' : P.evaluation.carrier := m
  g.toFunctor.map (P.evaluationIso x m').inv ≫ δₗ g.toFunctor (P.functor.obj x) m' ≫
    (P.evaluationIso x (g.toFunctor.obj m')).hom

/-- A square conjugated by isomorphisms. -/
private theorem conj_natural {D : Type*} [Category D] {A A' B B' F₁ F₁' G₁ G₁' : D}
    {e : F₁ ⟶ A} {e' : F₁' ⟶ A'} {d : A ⟶ B} {d' : A' ⟶ B'} {i : B ⟶ G₁} {i' : B' ⟶ G₁'}
    {u : F₁ ⟶ F₁'} {v : A ⟶ A'} {w : B ⟶ B'} {z : G₁ ⟶ G₁'} (h₁ : u ≫ e' = e ≫ v)
    (h₂ : v ≫ d' = d ≫ w) (h₃ : w ≫ i' = i ≫ z) :
    u ≫ e' ≫ d' ≫ i' = (e ≫ d ≫ i) ≫ z := by
  rw [reassoc_of% h₁, reassoc_of% h₂, h₃]
  simp only [Category.assoc]

/-- A square with two isomorphisms read backwards. -/
private theorem inv_square {D : Type*} [Category D] {A A' F₁ F₁' : D} (i : A ≅ F₁) (i' : A' ≅ F₁')
    {v : A ⟶ A'} {u : F₁ ⟶ F₁'} (h : v ≫ i'.hom = i.hom ≫ u) : u ≫ i'.inv = i.inv ≫ v := by
  rw [Iso.eq_inv_comp, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Two commuting squares side by side. -/
private theorem conj_natural' {D : Type*} [Category D] {A A' B B' F F' : D} {d : A ⟶ B}
    {d' : A' ⟶ B'} {i : B ⟶ F} {i' : B' ⟶ F'} {v : A ⟶ A'} {w : B ⟶ B'} {z : F ⟶ F'}
    (h₂ : v ≫ d' = d ≫ w) (h₃ : w ≫ i' = i ≫ z) : v ≫ d' ≫ i' = (d ≫ i) ≫ z := by
  rw [reassoc_of% h₂, h₃, Category.assoc]

/-- The lineator is natural in the acting pair. -/
theorem evalLinear_naturality_left {x x' : C.carrier × C.mop.carrier} (f : x ⟶ x')
    (m : C.carrier) :
    (evalEndoFunctor P g).map ((f.1 ▷ m) ⊗ₘ f.2.unmop) ≫ evalLinear P g x' m =
      evalLinear P g x m ≫ ((f.1 ▷ (evalEndoFunctor P g).obj m) ⊗ₘ f.2.unmop) := by
  let m' : P.evaluation.carrier := m
  have h₁ := inv_square (P.evaluationIso x m') (P.evaluationIso x' m')
    (P.evaluationIso_naturality_left f m')
  exact conj_natural (((evalEndoFunctor P g).map_comp _ _).symm.trans
      ((congrArg _ h₁).trans (g.toFunctor.map_comp _ _)))
    (δₗ_naturality_left (F := g.toFunctor) (P.functor.map f) m')
    (P.evaluationIso_naturality_left f (g.toFunctor.obj m'))

/-- The lineator is natural in the object acted on. -/
theorem evalLinear_naturality_right (x : C.carrier × C.mop.carrier) {m n : C.carrier}
    (h : m ⟶ n) :
    (evalEndoFunctor P g).map ((x.1 ◁ h) ▷ x.2.unmop) ≫ evalLinear P g x n =
      evalLinear P g x m ≫ (x.1 ◁ (evalEndoFunctor P g).map h) ▷ x.2.unmop := by
  let h' : (show P.evaluation.carrier from m) ⟶ (show P.evaluation.carrier from n) := h
  have h₁ := inv_square (P.evaluationIso x _) (P.evaluationIso x _)
    (P.evaluationIso_naturality_right x h')
  exact conj_natural (((evalEndoFunctor P g).map_comp _ _).symm.trans
      ((congrArg _ h₁).trans (g.toFunctor.map_comp _ _)))
    (δₗ_naturality_right (F := g.toFunctor) (P.functor.obj x) h')
    (P.evaluationIso_naturality_right x (g.toFunctor.map h'))

/-- The pasting of two lineators. -/
private theorem lineator_tensor_paste {V W : Type*} [Category V] [Category W] (G : V ⥤ W)
    {X₀ X₁ X₂ X₃ X₄ X₅ : V} {Y₁ Y₂ Y₃ Y₄ Y₅ Z₁ Z₂ T T₀ : W}
    {A : X₀ ⟶ X₅} {exy : X₀ ⟶ X₁} {dl : X₁ ⟶ X₂} {al : X₂ ⟶ X₃} {ey : X₃ ⟶ X₄}
    {ex : X₅ ⟶ X₄} (hA : A ≫ ex = exy ≫ dl ≫ al ≫ ey)
    {δxy : G.obj X₁ ⟶ Y₁} {δxy' : G.obj X₂ ⟶ Y₂} {dl' : Y₁ ⟶ Y₂}
    (hl : G.map dl ≫ δxy' = δxy ≫ dl')
    {δx : G.obj X₄ ⟶ Y₄} {δx' : G.obj X₃ ⟶ Y₃} {ey' : Y₃ ⟶ Y₄}
    (hy : G.map ey ≫ δx = δx' ≫ ey')
    {al' : Y₂ ⟶ Y₅} {δy : Y₃ ⟶ Y₅} (hass : δxy' ≫ al' = G.map al ≫ δx' ≫ δy)
    {ix : Y₄ ⟶ Z₁} {ly : Z₁ ⟶ T} {ly' : Y₄ ⟶ Z₂} {ix' : Z₂ ⟶ T}
    (hi : ix ≫ ly = ly' ≫ ix') {iy : Y₅ ⟶ Z₂} (hly : ey' ≫ ly' = δy ≫ iy)
    {ixy : Y₁ ⟶ T₀} {A' : T₀ ⟶ T} (hA' : dl' ≫ al' ≫ iy ≫ ix' = ixy ≫ A') :
    G.map A ≫ (G.map ex ≫ δx ≫ ix) ≫ ly = (G.map exy ≫ δxy ≫ ixy) ≫ A' := by
  simp only [Category.assoc]
  rw [← G.map_comp_assoc, hA, G.map_comp_assoc, G.map_comp_assoc, G.map_comp_assoc, hi,
    reassoc_of% hy, reassoc_of% hly, ← reassoc_of% hass, reassoc_of% hl, hA']

/-- A whiskering of a lineator after the image of an isomorphism. -/
private theorem whisker_cancel {V W U : Type*} [Category V] [Category W] [Category U] (G : V ⥤ W)
    (F : W ⥤ U) {A B : V} (i : A ≅ B) {Y Z : W} (d : G.obj A ⟶ Y) (j : Y ⟶ Z) :
    F.map (G.map i.hom) ≫ F.map (G.map i.inv ≫ d ≫ j) = F.map d ≫ F.map j := by
  rw [← F.map_comp, ← F.map_comp, ← G.map_comp_assoc, i.hom_inv_id, G.map_id, Category.id_comp]

/-- A pasting of the comparisons read backwards. -/
private theorem unit_square {D : Type*} [Category D] {A₁ A₂ A₄ B₁ B₅ : D} {p : A₁ ⟶ A₂}
    {q : A₂ ⟶ A₁} (hpq : p ≫ q = 𝟙 _) {al : A₂ ⟶ A₄} {ex : A₄ ⟶ B₅} {exy : A₁ ⟶ B₁} {A : B₁ ⟶ B₅}
    (h : al ≫ ex = q ≫ exy ≫ A) : p ≫ al ≫ ex = exy ≫ A := by
  rw [h, reassoc_of% hpq]

/-- A pasting of the comparisons with two of them inverted. -/
private theorem inv_paste {D : Type*} [Category D] {A₁ A₂ A₃ A₄ B₁ B₅ : D} {p : A₁ ⟶ A₂}
    {q : A₂ ⟶ A₁} (hpq : p ≫ q = 𝟙 _) {al : A₂ ⟶ A₃} {ey : A₃ ⟶ A₄} (ex : A₄ ≅ B₅) (exy : A₁ ≅ B₁)
    {A : B₁ ⟶ B₅} (h : al ≫ ey ≫ ex.hom = q ≫ exy.hom ≫ A) :
    A ≫ ex.inv = exy.inv ≫ p ≫ al ≫ ey := by
  rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
  simp only [Category.assoc]
  rw [h, reassoc_of% hpq]

/-- **The lineator of a product** is the composite of the two lineators. -/
theorem evalLinear_tensor (x y : C.carrier × C.mop.carrier) (m : C.carrier) :
    (evalEndoFunctor P g).map ((α_ ((x.1 ⊗ y.1) ⊗ m) y.2.unmop x.2.unmop).inv ≫
          ((α_ x.1 y.1 m).hom ▷ y.2.unmop ≫ (α_ x.1 (y.1 ⊗ m) y.2.unmop).hom) ▷ x.2.unmop) ≫
        evalLinear P g x ((y.1 ⊗ m) ⊗ y.2.unmop) ≫
          (x.1 ◁ evalLinear P g y m) ▷ x.2.unmop =
      evalLinear P g (x ⊗ y) m ≫
        ((α_ ((x.1 ⊗ y.1) ⊗ (evalEndoFunctor P g).obj m) y.2.unmop x.2.unmop).inv ≫
          ((α_ x.1 y.1 _).hom ▷ y.2.unmop ≫ (α_ x.1 (y.1 ⊗ _) y.2.unmop).hom) ▷ x.2.unmop) := by
  let m' : P.evaluation.carrier := m
  let G := g.toFunctor
  have hd : ∀ n : P.evaluation.carrier, δ P.functor x y ⊵ₗ n ≫ μ P.functor x y ⊵ₗ n = 𝟙 _ :=
    fun n => by
      rw [← MonoidalLeftAction.comp_actionHomLeft, Functor.Monoidal.δ_μ,
        MonoidalLeftAction.id_actionHomLeft]
  change G.map _ ≫ (G.map _ ≫ _ ≫ _) ≫ _ = (G.map _ ≫ _ ≫ _) ≫ _
  exact lineator_tensor_paste G
    (iy := P.functor.obj x ⊴ₗ (P.evaluationIso y (G.obj m')).hom)
    (inv_paste (hd m') (P.evaluationIso x _) (P.evaluationIso (x ⊗ y) m')
      (P.evaluationIso_associativity x y m'))
    (δₗ_naturality_left (F := G) (δ P.functor x y) m')
    (δₗ_naturality_right (F := G) (P.functor.obj x) (P.evaluationIso y m').hom)
    (δₗ_associativity (F := G) (P.functor.obj x) (P.functor.obj y) m')
    (P.evaluationIso_naturality_right x
      (m' := (((y.1 ⊗ (evalEndoFunctor P g).obj m) ⊗ y.2.unmop : C.carrier) : P.evaluation.carrier))
      (evalLinear P g y m)).symm
    (whisker_cancel G (MonoidalLeftAction.actionLeft P.evaluation.carrier (P.functor.obj x))
      (P.evaluationIso y m') (δₗ G (P.functor.obj y) m') (P.evaluationIso y (G.obj m')).hom)
    (unit_square (hd (G.obj m')) (P.evaluationIso_associativity x y (G.obj m')))

/-- The lineator at a pair is invertible. -/
instance isIso_evalLinear (x : C.carrier × C.mop.carrier) (m : C.carrier) :
    IsIso (evalLinear P g x m) :=
  ((g.toFunctor.mapIso (P.evaluationIso x (show P.evaluation.carrier from m))).symm ≪≫
    (Functor.LeftLinear.μₗIso g.toFunctor (P.functor.obj x) _).symm ≪≫
    P.evaluationIso x (g.toFunctor.obj _)).isIso_hom

/-- An endofunctor of the evaluation commutes with the two-sided translations. -/
noncomputable def evaluationShiftLineator : ShiftLineator (evalEndoFunctor P g) where
  app a b m := asIso (evalLinear P g (a, mop b) m)
  naturality_pair {a a' b b'} f h m :=
    evalLinear_naturality_left P g (x := (a, mop b)) (x' := (a', mop b')) (Prod.mkHom f h.mop) m
  naturality a b {_ _} f := evalLinear_naturality_right P g (a, mop b) f
  app_tensor a a' b b' m := evalLinear_tensor P g (a, mop b) (a', mop b') m

/-- The identity functor is right exact and linear. -/
theorem isRightExactLinear_identity : IsRightExactLinear k (𝟭 C.carrier) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

section OfLax

variable {A : Type*} [Category A] [MonoidalCategory A] {M N : Type*} [Category M] [Category N]

/-- A left linear structure from invertible lax lineators. -/
@[instance_reducible]
private def leftLinearOfLaxLineator [MonoidalLeftAction A M] [MonoidalLeftAction A N] (F : M ⥤ N)
    (e : ∀ (c : A) (m : M), c ⊙ₗ F.obj m ≅ F.obj (c ⊙ₗ m))
    (hl : ∀ {c c' : A} (f : c ⟶ c') (m : M),
      f ⊵ₗ F.obj m ≫ (e c' m).hom = (e c m).hom ≫ F.map (f ⊵ₗ m))
    (hr : ∀ (c : A) {m m' : M} (f : m ⟶ m'),
      c ⊴ₗ F.map f ≫ (e c m').hom = (e c m).hom ≫ F.map (c ⊴ₗ f))
    (ha : ∀ (c c' : A) (m : M), (e (c ⊗ c') m).hom ≫ F.map (αₗ c c' m).hom =
      (αₗ c c' (F.obj m)).hom ≫ c ⊴ₗ (e c' m).hom ≫ (e c (c' ⊙ₗ m)).hom)
    (hu : ∀ m : M, (λₗ (F.obj m)).hom = (e (𝟙_ A) m).hom ≫ F.map (λₗ m).hom) :
    F.LeftLinear A where
  μₗ c m := (e c m).hom
  μₗ_naturality_left f m := hl f m
  μₗ_naturality_right c {_ _} f := hr c f
  μₗ_associativity c c' m := ha c c' m
  μₗ_unitality m := hu m
  δₗ c m := (e c m).inv
  δₗ_naturality_left f m := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, hl]
  δₗ_naturality_right c {_ _} f := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, hr]
  δₗ_associativity c c' m := by
    rw [Iso.inv_comp_eq, reassoc_of% ha c c' m, Iso.hom_inv_id_assoc,
      ← MonoidalLeftAction.actionHomRight_comp, Iso.hom_inv_id,
      MonoidalLeftAction.actionHomRight_id, Category.comp_id]
  δₗ_unitality_inv m := by
    rw [Iso.eq_comp_inv, Iso.inv_comp_eq, hu, Category.assoc, ← F.map_comp, Iso.hom_inv_id,
      F.map_id, Category.comp_id]
  μₗ_comp_δₗ c m := (e c m).hom_inv_id
  δₗ_comp_μₗ c m := (e c m).inv_hom_id

/-- A right linear structure from invertible lax lineators. -/
@[instance_reducible]
private def rightLinearOfLaxLineator [MonoidalRightAction A M] [MonoidalRightAction A N]
    (F : M ⥤ N) (e : ∀ (m : M) (c : A), F.obj m ⊙ᵣ c ≅ F.obj (m ⊙ᵣ c))
    (hr : ∀ (m : M) {c c' : A} (f : c ⟶ c'),
      F.obj m ⊴ᵣ f ≫ (e m c').hom = (e m c).hom ≫ F.map (m ⊴ᵣ f))
    (hl : ∀ {m m' : M} (f : m ⟶ m') (c : A),
      F.map f ⊵ᵣ c ≫ (e m' c).hom = (e m c).hom ≫ F.map (f ⊵ᵣ c))
    (ha : ∀ (m : M) (c c' : A), (e m (c ⊗ c')).hom ≫ F.map (αᵣ m c c').hom =
      (αᵣ (F.obj m) c c').hom ≫ (e m c).hom ⊵ᵣ c' ≫ (e (m ⊙ᵣ c) c').hom)
    (hu : ∀ m : M, (ρᵣ[A] (F.obj m)).hom = (e m (𝟙_ A)).hom ≫ F.map (ρᵣ[A] m).hom) :
    F.RightLinear A where
  μᵣ m c := (e m c).hom
  μᵣ_naturality_right m {_ _} f := hr m f
  μᵣ_naturality_left f c := hl f c
  μᵣ_associativity m c c' := ha m c c'
  μᵣ_unitality m := hu m
  δᵣ m c := (e m c).inv
  δᵣ_naturality_right m {_ _} f := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, hr]
  δᵣ_naturality_left f c := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, hl]
  δᵣ_associativity m c c' := by
    have h : (e m c).hom ⊵ᵣ c' ≫ (e m c).inv ⊵ᵣ c' = 𝟙 _ :=
      (((MonoidalRightAction.curriedAction A N).obj c').mapIso (e m c)).hom_inv_id
    rw [Iso.inv_comp_eq, reassoc_of% ha m c c', Iso.hom_inv_id_assoc, h, Category.comp_id]
  δᵣ_unitality_inv m := by
    rw [Iso.eq_comp_inv, Iso.inv_comp_eq, hu, Category.assoc, ← F.map_comp, Iso.hom_inv_id,
      F.map_id, Category.comp_id]
  μᵣ_comp_δᵣ m c := (e m c).hom_inv_id
  δᵣ_comp_μᵣ m c := (e m c).inv_hom_id

end OfLax

section OfOplax

variable {A : Type*} [Category A] [MonoidalCategory A] {M N : Type*} [Category M] [Category N]
  [MonoidalLeftAction A M] [MonoidalLeftAction A N] (F : M ⥤ N)
  (e : ∀ (c : A) (m : M), F.obj (c ⊙ₗ m) ≅ c ⊙ₗ F.obj m)

/-- A left linear structure from the inverses of its lineators. -/
@[instance_reducible]
def leftLinearOfOplaxLineator
    (hl : ∀ {c c' : A} (f : c ⟶ c') (m : M),
      F.map (f ⊵ₗ m) ≫ (e c' m).hom = (e c m).hom ≫ f ⊵ₗ F.obj m)
    (hr : ∀ (c : A) {m m' : M} (f : m ⟶ m'),
      F.map (c ⊴ₗ f) ≫ (e c m').hom = (e c m).hom ≫ c ⊴ₗ F.map f)
    (ha : ∀ (c c' : A) (m : M), (e (c ⊗ c') m).hom ≫ (αₗ c c' (F.obj m)).hom =
      F.map (αₗ c c' m).hom ≫ (e c (c' ⊙ₗ m)).hom ≫ c ⊴ₗ (e c' m).hom)
    (hu : ∀ m : M, (λₗ (F.obj m)).inv = F.map (λₗ m).inv ≫ (e (𝟙_ A) m).hom) :
    F.LeftLinear A :=
  leftLinearOfLaxLineator F (fun c m => (e c m).symm)
    (fun f m => by
      simp only [Iso.symm_hom]
      rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, hl])
    (fun c {_ _} f => by
      simp only [Iso.symm_hom]
      rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, hr])
    (fun c c' m => by
      simp only [Iso.symm_hom]
      rw [Iso.inv_comp_eq, reassoc_of% ha c c' m, ← MonoidalLeftAction.actionHomRight_comp_assoc,
        Iso.hom_inv_id, MonoidalLeftAction.actionHomRight_id, Category.id_comp, Iso.hom_inv_id,
        Category.comp_id])
    fun m => by
      simp only [Iso.symm_hom]
      rw [← cancel_epi (λₗ (F.obj m)).inv, Iso.inv_hom_id, hu, Category.assoc, Iso.hom_inv_id_assoc,
        ← F.map_comp, Iso.inv_hom_id, F.map_id]

end OfOplax

/-- An endofunctor of the evaluation as a left linear endofunctor of `C`. -/
@[instance_reducible]
noncomputable def evalLeftLinear :
    letI : MonoidalLeftAction C.carrier (GraphBimodule (𝟭 C.carrier)) :=
      RestrictAlong.restrictAction
    (show GraphBimodule (𝟭 C.carrier) ⥤ GraphBimodule (𝟭 C.carrier) from
      evalEndoFunctor P g).LeftLinear C.carrier :=
  letI : MonoidalLeftAction C.carrier (GraphBimodule (𝟭 C.carrier)) :=
    RestrictAlong.restrictAction
  leftLinearOfOplaxLineator _ (fun c (m : C.carrier) => (evaluationShiftLineator P g).left c m)
    (fun f (m : C.carrier) => (evaluationShiftLineator P g).left_naturality_left f m)
    (fun c {m n : C.carrier} f => (evaluationShiftLineator P g).left_naturality c f)
    (fun c c' (m : C.carrier) => by
      change ((evaluationShiftLineator P g).left (c ⊗ c') m).hom ≫
          𝟙 (c ⊗ c') ▷ (evalEndoFunctor P g).obj m ≫ (α_ c c' _).hom =
        (evalEndoFunctor P g).map (𝟙 (c ⊗ c') ▷ m ≫ (α_ c c' m).hom) ≫
          ((evaluationShiftLineator P g).left c (c' ⊗ m)).hom ≫
            c ◁ ((evaluationShiftLineator P g).left c' m).hom
      rw [id_whiskerRight, id_whiskerRight, Category.id_comp, Category.id_comp]
      exact (evaluationShiftLineator P g).left_assoc c c' m)
    (fun (m : C.carrier) => by
      change (λ_ ((evalEndoFunctor P g).obj m)).inv ≫ 𝟙 (𝟙_ C.carrier) ▷ _ =
        (evalEndoFunctor P g).map ((λ_ m).inv ≫ 𝟙 (𝟙_ C.carrier) ▷ m) ≫
          ((evaluationShiftLineator P g).left (𝟙_ C.carrier) m).hom
      rw [id_whiskerRight, id_whiskerRight, Category.comp_id, Category.comp_id]
      exact (evaluationShiftLineator P g).left_unit m)

/-- An endofunctor of the evaluation as a right linear endofunctor of `C`. -/
@[instance_reducible]
noncomputable def evalRightLinear :
    letI : MonoidalRightAction C.carrier (GraphBimodule (𝟭 C.carrier)) := graphRightAction _
    (show GraphBimodule (𝟭 C.carrier) ⥤ GraphBimodule (𝟭 C.carrier) from
      evalEndoFunctor P g).RightLinear C.carrier :=
  letI : MonoidalRightAction C.carrier (GraphBimodule (𝟭 C.carrier)) := graphRightAction _
  rightLinearOfLaxLineator _
    (fun (m : C.carrier) d => ((evaluationShiftLineator P g).right m d).symm)
    (fun (m : C.carrier) {d d'} h => by
      have e := (evaluationShiftLineator P g).right_naturality m h
      change (evalEndoFunctor P g).obj m ◁ h ≫ ((evaluationShiftLineator P g).right m d').inv =
        ((evaluationShiftLineator P g).right m d).inv ≫ (evalEndoFunctor P g).map (m ◁ h)
      rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, e])
    (fun {m n : C.carrier} (f : m ⟶ n) d => by
      have e := (evaluationShiftLineator P g).right_naturality_left f d
      change (evalEndoFunctor P g).map f ▷ d ≫ ((evaluationShiftLineator P g).right n d).inv =
        ((evaluationShiftLineator P g).right m d).inv ≫ (evalEndoFunctor P g).map (f ▷ d)
      rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, e])
    (fun (m : C.carrier) d d' => by
      have e := (evaluationShiftLineator P g).right_assoc m d d'
      change ((evaluationShiftLineator P g).right m (d ⊗ d')).inv ≫
          (evalEndoFunctor P g).map (α_ m d d').inv =
        (α_ ((evalEndoFunctor P g).obj m) d d').inv ≫
          ((evaluationShiftLineator P g).right m d).inv ▷ d' ≫
          ((evaluationShiftLineator P g).right (m ⊗ d) d').inv
      rw [Iso.inv_comp_eq, reassoc_of% e, hom_inv_whiskerRight_assoc, Iso.hom_inv_id,
        Category.comp_id])
    (fun (m : C.carrier) => by
      have e := (evaluationShiftLineator P g).right_unit m
      change (ρ_ ((evalEndoFunctor P g).obj m)).hom =
        ((evaluationShiftLineator P g).right m (𝟙_ C.carrier)).inv ≫
          (evalEndoFunctor P g).map (ρ_ m).hom
      rw [Iso.eq_inv_comp, ← Iso.eq_comp_inv, e, ← Category.assoc, ← Functor.map_comp,
        Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp])

/-- The endofunctor of the graph of the identity of an endofunctor of the evaluation. -/
noncomputable def evalGraphEndo :
    graphBimod (𝟭 C.carrier) (isRightExactLinear_identity (k := k)) ⟶
      graphBimod (𝟭 C.carrier) (isRightExactLinear_identity (k := k)) where
  toFunctor := evalEndoFunctor P g
  leftLinear := evalLeftLinear P g
  rightLinear := evalRightLinear P g
  isRightExactLinear := g.isRightExactLinear
  middle c (m : C.carrier) d := (evaluationShiftLineator P g).middle c m d

/-- Two composites into the target of a lineator agree when they agree after comparing with a
two-sided translation. -/
private theorem hom_ext_of_paste {T : Type*} [Category T] (F : T ⥤ T)
    {A₀ A₁ B₀ B₁ Q R S N M Q₀ H : T} {e₁ : A₀ ≅ A₁} {δg : A₀ ⟶ F.obj N} {shm : N ⟶ Q}
    {eU : H ≅ Q} {ix : F.obj N ⟶ B₀} (jx : F.obj Q ≅ B₁) {w : B₀ ⟶ B₁}
    {shx : A₀ ⟶ R} {eUx : Q₀ ≅ R} {δ' : Q₀ ⟶ F.obj H} {u : Q₀ ⟶ M} {v : M ⟶ S}
    {u' : R ⟶ S} {K : S ⟶ B₁} {shy : A₁ ⟶ S}
    (hix : F.map shm ≫ jx.hom = ix ≫ w)
    (hK : δ' ≫ F.map eU.hom ≫ jx.hom = u ≫ v ≫ K) (hu : u ≫ v = eUx.hom ≫ u')
    (hn : e₁.hom ≫ shy = shx ≫ u') (key : (e₁.inv ≫ δg ≫ ix) ≫ w = shy ≫ K) :
    δg ≫ F.map (shm ≫ eU.inv) = (shx ≫ eUx.inv) ≫ δ' := by
  rw [← cancel_mono (F.map eU.hom ≫ jx.hom)]
  simp only [Category.assoc]
  rw [← F.map_comp_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, hix, hK,
    reassoc_of% hu, Iso.inv_hom_id_assoc, ← reassoc_of% hn, ← key]
  simp

/-- The identity of a finite-dimensional vector space is a sum of maps through the unit. -/
private theorem exists_sum_eq_id (c : FGModuleCat.{w} k) :
    ∃ (n : ℕ) (p : Fin n → (c ⟶ 𝟙_ (FGModuleCat.{w} k)))
      (i : Fin n → (𝟙_ (FGModuleCat.{w} k) ⟶ c)), ∑ j, p j ≫ i j = 𝟙 c := by
  let b := Module.finBasis k c
  let p : Fin (Module.finrank k c) → (c ⟶ 𝟙_ (FGModuleCat.{w} k)) :=
    fun j => (FGModuleCat.ofHom (b.coord j) :)
  let i : Fin (Module.finrank k c) → (𝟙_ (FGModuleCat.{w} k) ⟶ c) :=
    fun j => (FGModuleCat.ofHom (LinearMap.toSpanSingleton k c (b j)) :)
  let L : (c ⟶ c) →+ (c →ₗ[k] c) :=
    { toFun := fun f => (ConcreteCategory.hom f :)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have h : L (∑ j, p j ≫ i j) = L (𝟙 c) := by
    rw [map_sum]
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.sum_apply]
    exact b.sum_repr x
  exact ⟨_, p, i, ConcreteCategory.hom_ext _ _ fun x => LinearMap.congr_fun h x⟩

/-- Natural families out of a linear functor on `Vect` agree when they agree at the unit. -/
private theorem eq_of_naturality_vect {T : Type (w + 1)} [Category.{w} T] [Preadditive T]
    [CategoryTheory.Linear k T] {G G' : (vect k).carrier ⥤ T} (hG : IsRightExactLinear k G)
    {a b : ∀ c, G.obj c ⟶ G'.obj c}
    (ha : ∀ {c c' : (vect k).carrier} (h : c ⟶ c'), G.map h ≫ a c' = a c ≫ G'.map h)
    (hb : ∀ {c c' : (vect k).carrier} (h : c ⟶ c'), G.map h ≫ b c' = b c ≫ G'.map h)
    (h : a (𝟙_ (vect k).carrier) = b (𝟙_ (vect k).carrier)) (c : (vect k).carrier) :
    a c = b c := by
  obtain ⟨h₁, h₂, h₃⟩ := hG
  obtain ⟨n, p, i, e⟩ : ∃ (n : ℕ) (p : Fin n → (c ⟶ 𝟙_ (vect k).carrier))
      (i : Fin n → (𝟙_ (vect k).carrier ⟶ c)), ∑ j, p j ≫ i j = 𝟙 c := exists_sum_eq_id c
  rw [← Category.id_comp (a c), ← Category.id_comp (b c), ← G.map_id, ← e, G.map_sum,
    Preadditive.sum_comp, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [G.map_comp, Category.assoc, Category.assoc, ha (i j), hb (i j), h]

/-- A natural transformation between functors of bimodule categories into `Vect` commutes with the
action of vector spaces on the right. -/
theorem δᵣ_natTrans_vect {D : FinTensorCat.{w, w, w + 1} k} {N M : FinBimodCat k D (vect k)}
    {f f' : N ⟶ M} (θ : f.toFunctor ⟶ f'.toFunctor) (m : N.carrier) (c : (vect k).carrier) :
    δᵣ f.toFunctor m c ≫ θ.app m ⊵ᵣ c = θ.app (m ⊙ᵣ c) ≫ δᵣ f'.toFunctor m c := by
  refine eq_of_naturality_vect
    (G := (MonoidalRightAction.curriedAction (vect k).carrier N.carrier).flip.obj m ⋙
      f.toFunctor)
    (G' := (MonoidalRightAction.curriedAction (vect k).carrier M.carrier).flip.obj
      (f'.toFunctor.obj m))
    ((N.rightAction_bilinear.2 m).comp f.isRightExactLinear)
    (a := fun c => δᵣ f.toFunctor m c ≫ θ.app m ⊵ᵣ c)
    (b := fun c => θ.app (m ⊙ᵣ c) ≫ δᵣ f'.toFunctor m c)
    (fun {c c'} h => ?_) (fun {c c'} h => ?_) ?_ c
  · change f.toFunctor.map (m ⊴ᵣ h) ≫ δᵣ f.toFunctor m c' ≫ θ.app m ⊵ᵣ c' =
      (δᵣ f.toFunctor m c ≫ θ.app m ⊵ᵣ c) ≫ f'.toFunctor.obj m ⊴ᵣ h
    rw [δᵣ_naturality_right_assoc, MonoidalRightAction.action_exchange, Category.assoc]
  · change f.toFunctor.map (m ⊴ᵣ h) ≫ θ.app (m ⊙ᵣ c') ≫ δᵣ f'.toFunctor m c' =
      (θ.app (m ⊙ᵣ c) ≫ δᵣ f'.toFunctor m c) ≫ f'.toFunctor.obj m ⊴ᵣ h
    rw [θ.naturality_assoc, δᵣ_naturality_right, Category.assoc]
  · change δᵣ f.toFunctor m (𝟙_ (vect k).carrier) ≫
          θ.app m ⊵ᵣ (𝟙_ (vect k).carrier) =
        θ.app (m ⊙ᵣ 𝟙_ (vect k).carrier) ≫ δᵣ f'.toFunctor m (𝟙_ (vect k).carrier)
    rw [← cancel_mono (ρᵣ[(vect k).carrier] (f'.toFunctor.obj m)).hom]
    simp

/-- Two squares, one whiskered, one after the other. -/
private theorem whisker_paste {D : Type*} [Category D] [MonoidalCategory D]
    {A A₁ B B' A₂ Q₁ Q₂ Q₃ d : D}
    {R : A ⟶ A₁ ⊗ d} {L : A₁ ⟶ B} {f : B ⟶ B'} {sh₁ : A₁ ⟶ A₂} {p : A₂ ⟶ Q₁} {q : Q₁ ⟶ Q₂}
    {r : Q₂ ⟶ B'} {sh : A ⟶ Q₃} {u : Q₃ ⟶ A₂ ⊗ d}
    (hL : L ≫ f = sh₁ ≫ p ≫ q ≫ r) (hR : R ≫ sh₁ ▷ d = sh ≫ u) :
    (R ≫ L ▷ d) ≫ f ▷ d = sh ≫ u ≫ p ▷ d ≫ q ▷ d ≫ r ▷ d := by
  rw [Category.assoc, ← comp_whiskerRight, hL, comp_whiskerRight, comp_whiskerRight,
    comp_whiskerRight, reassoc_of% hR]

/-- The two lineators of an endofunctor, composed with its shift, are the exchange of its value at
the unit. -/
theorem evalLinear_shift (c d m : C.carrier) :
    ((evaluationShiftLineator P g).app c d m).hom ≫
        (c ◁ (graphShift (evalGraphEndo P g) m).hom) ▷ d =
      (graphShift (evalGraphEndo P g) ((c ⊗ m) ⊗ d : C.carrier)).hom ≫
        (α_ (graphObj (evalGraphEndo P g) (𝟙_ C.carrier)) (c ⊗ m) d).inv ≫
          (α_ (graphObj (evalGraphEndo P g) (𝟙_ C.carrier)) c m).inv ▷ d ≫
            ((graphExchange (evalGraphEndo P g) c).hom ▷ m) ▷ d ≫
              (α_ c (graphObj (evalGraphEndo P g) (𝟙_ C.carrier)) m).hom ▷ d := by
  let a := evalGraphEndo P g
  let X := graphObj a (𝟙_ C.carrier)
  have hL : ((evaluationShiftLineator P g).left c m).hom ≫ c ◁ (graphShift a m).hom =
      (graphShift a (c ⊗ m : C.carrier)).hom ≫ (α_ X c m).inv ≫
        (graphExchange a c).hom ▷ m ≫ (α_ c X m).hom := graphLeft_shift a c m
  have hR : ((evaluationShiftLineator P g).right (c ⊗ m) d).hom ≫
        (graphShift a (c ⊗ m : C.carrier)).hom ▷ d =
      (graphShift a ((c ⊗ m) ⊗ d : C.carrier)).hom ≫ (α_ X (c ⊗ m) d).inv :=
    graphShift_tensor a (c ⊗ m) d
  rw [ShiftLineator.app_eq]
  exact whisker_paste hL hR

/-- The right unitor moved through a whiskered square. -/
private theorem unitor_paste {D : Type*} [Category D] [MonoidalCategory D]
    {A Q B T₁ T₂ T₃ T₄ c d : D} {l : A ⟶ (c ⊗ Q) ⊗ d} {s : Q ⟶ B} {t : A ⟶ T₁} {a : T₁ ⟶ T₂}
    {b : T₂ ⟶ T₃} {e : T₃ ⟶ T₄} {f : T₄ ⟶ (c ⊗ B) ⊗ d}
    (h : l ≫ (c ◁ s) ▷ d = t ≫ a ≫ b ≫ e ≫ f) :
    l ≫ (c ◁ (s ≫ (ρ_ B).inv)) ▷ d = (t ≫ (ρ_ T₁).inv) ≫ (a ≫ b ≫ e ≫ f) ▷ 𝟙_ D ≫
      (ρ_ ((c ⊗ B) ⊗ d)).hom ≫ (c ◁ (ρ_ B).inv) ▷ d := by
  rw [rightUnitor_naturality_assoc, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight,
    reassoc_of% h]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- The shifted lineator in the form of the comparison with a translation by a central object. -/
theorem evalLinear_shift_paste (c d m : C.carrier) :
    evalLinear P g (c, mop d) m ≫
        (c ◁ (graphShift (evalGraphEndo P g) m ≪≫ (ρ_ (_ ⊗ m)).symm).hom) ▷ d =
      (graphShift (evalGraphEndo P g) ((c ⊗ m) ⊗ d : C.carrier) ≪≫ (ρ_ _).symm).hom ≫
        ((α_ _ (c ⊗ m) d).inv ≫ (α_ _ c m).inv ▷ d ≫
          ((graphExchange (evalGraphEndo P g) c).hom ▷ m) ▷ d ≫ (α_ c _ m).hom ▷ d) ▷
            𝟙_ C.carrier ≫ (ρ_ _).hom ≫ (c ◁ (ρ_ _).inv) ▷ d := by
  exact unitor_paste (evalLinear_shift P g c d m)

/-- **Endofunctors of the evaluation.** Every bimodule endofunctor of the evaluation is the
translation by an object of the centre over its value at the unit. -/
theorem exists_iso_actCenter_centerLift :
    ∃ Z : DrinfeldCenter C.carrier,
      Nonempty ((DrinfeldCenter.forget C.carrier).obj Z ≅
        (evalEndoFunctor P g).obj (𝟙_ C.carrier)) ∧
      Nonempty (g ≅ P.evaluation.actCenter.obj (P.centerLift.obj Z)) := by
  let a := evalGraphEndo P g
  let G := evalEndoFunctor P g
  let X : C.carrier := graphObj a (𝟙_ C.carrier)
  let b : HalfBraiding X :=
    { β := fun c => graphExchange a c
      monoidal := fun c c' => by
        have h : X ◁ 𝟙 (c ⊗ c') ≫ (graphExchange a (c ⊗ c')).hom =
            ((α_ X c c').inv ≫ (graphExchange a c).hom ▷ c' ≫ (α_ c X c').hom ≫
              c ◁ (graphExchange a c').hom ≫ (α_ c c' X).inv) ≫ 𝟙 (c ⊗ c') ▷ X :=
          graphExchange_μ a c c'
        rw [MonoidalCategory.whiskerLeft_id, id_whiskerRight, Category.id_comp,
          Category.comp_id] at h
        exact h
      naturality := fun f => graphExchange_naturality a f }
  let Z : DrinfeldCenter C.carrier := DrinfeldCenter.mk X b
  refine ⟨Z, ⟨Iso.refl X⟩, ?_⟩
  let g' : P.evaluation ⟶ P.evaluation := P.evaluation.actCenter.obj (P.centerLift.obj Z)
  let eU (m : P.evaluation.carrier) := P.evaluationIso (X, 𝟙_ C.mop.carrier) m
  let sh (m : C.carrier) : G.obj m ≅ (X ⊗ m) ⊗ 𝟙_ C.carrier :=
    graphShift a m ≪≫ (ρ_ (X ⊗ m)).symm
  have sh_nat : ∀ {m n : C.carrier} (f : m ⟶ n),
      G.map f ≫ (sh n).hom = (sh m).hom ≫ (X ◁ f) ▷ 𝟙_ C.carrier := fun {m n} f =>
    conj_natural' (graphShift_naturality a f) (rightUnitor_inv_naturality (X ◁ f))
  let θ : g.toFunctor ≅ g'.toFunctor :=
    NatIso.ofComponents (fun m => sh m ≪≫ (eU m).symm) fun {m n} f => by
      have h₁ := inv_square (eU m) (eU n) (P.evaluationIso_naturality_right
        (X, 𝟙_ C.mop.carrier) f)
      exact conj_natural' (sh_nat f) h₁
  suffices h : IsBimoduleTransformation E.carrier (vect k).carrier θ.hom by
    exact ⟨{ hom := ⟨θ.hom, h⟩
             inv := ⟨θ.inv, ⟨fun e m => inv_square (θ.app (e ⊙ₗ m))
               ((MonoidalLeftAction.actionLeft P.evaluation.carrier e).mapIso (θ.app m))
               (h.1 e m), fun m v => δᵣ_natTrans_vect θ.inv m v⟩⟩
             hom_inv_id := BimoduleFunctor.hom_ext θ.hom_inv_id
             inv_hom_id := BimoduleFunctor.hom_ext θ.inv_hom_id }⟩
  refine ⟨fun e m => ?_, fun m v => δᵣ_natTrans_vect θ.hom m v⟩
  -- both sides are natural in `e`, so it suffices to compare them at the pairs
  let act := MonoidalLeftAction.curriedAction E.carrier P.evaluation.carrier
  let F₁ : E.carrier ⥤ P.evaluation.carrier := act.flip.obj m ⋙ g.toFunctor
  let F₂ : E.carrier ⥤ P.evaluation.carrier := act.flip.obj (g'.toFunctor.obj m)
  let γ : F₁ ⟶ F₂ :=
    { app := fun e => δₗ g.toFunctor e m ≫ e ⊴ₗ θ.hom.app m
      naturality := fun e e' h => by
        change g.toFunctor.map (h ⊵ₗ m) ≫ δₗ g.toFunctor e' m ≫ e' ⊴ₗ θ.hom.app m =
          (δₗ g.toFunctor e m ≫ e ⊴ₗ θ.hom.app m) ≫ h ⊵ₗ g'.toFunctor.obj m
        rw [δₗ_naturality_left_assoc, ← MonoidalLeftAction.action_exchange, Category.assoc] }
  let γ' : F₁ ⟶ F₂ :=
    { app := fun e => θ.hom.app (e ⊙ₗ m) ≫ δₗ g'.toFunctor e m
      naturality := fun e e' h => by
        change g.toFunctor.map (h ⊵ₗ m) ≫ θ.hom.app (e' ⊙ₗ m) ≫ δₗ g'.toFunctor e' m =
          (θ.hom.app (e ⊙ₗ m) ≫ δₗ g'.toFunctor e m) ≫ h ⊵ₗ g'.toFunctor.obj m
        rw [θ.hom.naturality_assoc, δₗ_naturality_left, Category.assoc] }
  have : F₁.PreservesEpimorphisms :=
    ((P.evaluation.leftAction_bilinear.2 m).comp g.isRightExactLinear).preservesEpimorphisms
  suffices hγ : γ = γ' from congrArg (fun t : F₁ ⟶ F₂ => t.app e) hγ
  refine P.isRexDense.natTrans_ext fun x => ?_
  obtain ⟨c, d⟩ := x
  let m' : C.carrier := m
  have hK := δₗ_actCenter_evaluation P Z c d m
  have hn : G.map (P.evaluationIso (c, d) m).hom ≫ (sh ((c ⊗ m') ⊗ d.unmop)).hom =
      (sh (P.functor.obj (c, d) ⊙ₗ m : P.evaluation.carrier)).hom ≫
        (X ◁ (P.evaluationIso (c, d) m).hom) ▷ 𝟙_ C.carrier :=
    sh_nat (P.evaluationIso (c, d) m).hom
  refine hom_ext_of_paste (T := P.evaluation.carrier)
    (MonoidalLeftAction.actionLeft P.evaluation.carrier (P.functor.obj (c, d)))
    (e₁ := g.toFunctor.mapIso (P.evaluationIso (c, d) m)) (eU := eU m)
    (P.evaluationIso (c, d) _) (eUx := eU (P.functor.obj (c, d) ⊙ₗ m))
    (P.evaluationIso_naturality_right (c, d) (sh m').hom) hK
    (P.evaluationIso_naturality_right (X, 𝟙_ C.mop.carrier) (P.evaluationIso (c, d) m).hom) hn ?_
  change evalLinear P g (c, d) m' ≫ (c ◁ (sh m').hom) ▷ d.unmop = _
  refine evalLinear_shift_paste P g c d.unmop m'
  

/-- An invertible endofunctor of the evaluation is the translation by an invertible object of the
centre. -/
theorem exists_inverse_centre_of_inverse {h : P.evaluation ⟶ P.evaluation}
    (hgh : Nonempty (g ≫ h ≅ 𝟙 _)) (hhg : Nonempty (h ≫ g ≅ 𝟙 _)) :
    ∃ (Z : DrinfeldCenter C.carrier) (y : C.carrier),
      Nonempty (g ≅ P.evaluation.actCenter.obj (P.centerLift.obj Z)) ∧
      Nonempty ((DrinfeldCenter.forget C.carrier).obj Z ⊗ y ≅ 𝟙_ C.carrier) ∧
      Nonempty (y ⊗ (DrinfeldCenter.forget C.carrier).obj Z ≅ 𝟙_ C.carrier) := by
  obtain ⟨Z, ⟨eZ⟩, i⟩ := exists_iso_actCenter_centerLift P g
  obtain ⟨Y, ⟨eY⟩, -⟩ := exists_iso_actCenter_centerLift P h
  obtain ⟨u⟩ := hgh
  obtain ⟨v⟩ := hhg
  let o : P.evaluation.carrier := 𝟙_ C.carrier
  let u₀ : (evalEndoFunctor P h).obj ((evalEndoFunctor P g).obj (𝟙_ C.carrier)) ≅ 𝟙_ C.carrier :=
    { hom := u.hom.1.app o
      inv := u.inv.1.app o
      hom_inv_id := congrArg (fun m => m.1.app o) u.hom_inv_id
      inv_hom_id := congrArg (fun m => m.1.app o) u.inv_hom_id }
  let v₀ : (evalEndoFunctor P g).obj ((evalEndoFunctor P h).obj (𝟙_ C.carrier)) ≅ 𝟙_ C.carrier :=
    { hom := v.hom.1.app o
      inv := v.inv.1.app o
      hom_inv_id := congrArg (fun m => m.1.app o) v.hom_inv_id
      inv_hom_id := congrArg (fun m => m.1.app o) v.inv_hom_id }
  exact ⟨Z, (DrinfeldCenter.forget C.carrier).obj Y, i,
    ⟨(eZ ⊗ᵢ eY) ≪≫ (graphShift (evalGraphEndo P g)
      ((evalEndoFunctor P h).obj (𝟙_ C.carrier))).symm ≪≫ v₀⟩,
    ⟨(eY ⊗ᵢ eZ) ≪≫ (graphShift (evalGraphEndo P h)
      ((evalEndoFunctor P g).obj (𝟙_ C.carrier))).symm ≪≫ u₀⟩⟩

omit g in
/-- **Units of the duality.** The unit of every adjunction of a 1-morphism with the evaluation is
that of a given one moved by an invertible object of the centre. -/
theorem exists_unit_eq_actCenter_centerLift {B : Type u₁} [Bicategory.{w₁, v₁} B]
    (R : Dualizable.TCReading k B) {c : FinBimodCat k (vect k) E}
    (adj adj' : Bicategory.Adjunction (R.one c) (R.one P.evaluation)) :
    ∃ (Z : DrinfeldCenter C.carrier) (y : C.carrier),
      adj'.unit = adj.unit ≫
          Bicategory.whiskerLeft (R.one c)
            (R.two (P.evaluation.actCenter.obj (P.centerLift.obj Z))) ∧
      Nonempty ((DrinfeldCenter.forget C.carrier).obj Z ⊗ y ≅ 𝟙_ C.carrier) ∧
      Nonempty (y ⊗ (DrinfeldCenter.forget C.carrier).obj Z ≅ 𝟙_ C.carrier) := by
  obtain ⟨φ, hφ, e⟩ := exists_isIso_unit_eq adj adj'
  obtain ⟨f, rfl⟩ := R.exists_two φ
  obtain ⟨h, h₁, h₂⟩ := (R.isIso_two_iff f).1 hφ
  obtain ⟨Z, y, hf, hy⟩ := exists_inverse_centre_of_inverse P f h₁ h₂
  exact ⟨Z, y, by rw [← R.two_eq_iff.2 hf, e], hy⟩

end FusionFieldTheory.Boundary
