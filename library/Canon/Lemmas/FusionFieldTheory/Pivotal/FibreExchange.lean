/-
A bimodule category that fixes a faithful module category is regular.
-/
import Canon.Lemmas.FusionFieldTheory.Pivotal.CentralGenerator
import Canon.TensorCat.TC.Composite

/-!
# Bimodule categories that fix a module category

Let `Z` be a bimodule category over `C` on both sides, `N` a left module category over `C` with a
presentation of `N'` as the composite of `Z` and `N`, and `Φ : N' ⥤ N` a left linear functor under
which an object `m` of `Z` acts as the identity, by `θ`. The balancing and `θ` read `m ⊙ᵣ x` at
`n : N` as `x ⊙ₗ n`, the left lineators and `θ` do the same for `x ⊙ₗ m`. A fibre exchange is a
morphism `m ⊙ᵣ x ⟶ x ⊙ₗ m` compatible with these readings.

* `FusionFieldTheory.IsFibreExchange`: fibre exchanges.
* `FusionFieldTheory.IsFibreExchange.comp`, `FusionFieldTheory.isFibreExchange_unit`: they
  multiply, and the unitors give one at the unit.
* `FusionFieldTheory.exists_isFibreExchange`: exchanges exist for sums of objects whose values
  at a generator `n₀` of `N` have scalar endomorphisms, once the classes agree.
* `FusionFieldTheory.nonempty_equivalence_regular_of_fibreExchange`: if the readings are
  faithful, `m` is a free generator and exchanges exist, then `Z` is regular.
-/

namespace FusionFieldTheory

open CategoryTheory MonoidalCategory TensorCat TensorCat.FinBimodCat BimoduleCategory
open scoped MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear

universe w v u

variable {k : Type w} [Field k] {C E : FinTensorCat.{w, v, u} k} {Z : FinBimodCat k C C}
  {N N' : FinBimodCat k C E} (c : Composite Z N N') (Φ : N'.carrier ⥤ N.carrier)
  [Φ.LeftLinear C.carrier] (m : Z.carrier) (θ :
    c.functor.functor.obj m ⋙ Φ ≅ 𝟭 N.carrier)

/-- The value at an object of `N` of a morphism of `Z`. -/
noncomputable def fibreMap {z z' : Z.carrier} (f : z ⟶ z') (n : N.carrier) :
    Φ.obj ((c.functor.functor.obj z).obj n) ⟶
      Φ.obj ((c.functor.functor.obj z').obj n) :=
  Φ.map ((c.functor.functor.map f).app n)

/-- The value of `x ⊙ₗ m` at `n` is `x ⊙ₗ n`, by the left lineators and `θ`. -/
noncomputable def fibreLeft (x : C.carrier) (n : N.carrier) :
    Φ.obj ((c.functor.functor.obj (x ⊙ₗ m)).obj n) ⟶ x ⊙ₗ n :=
  Φ.map (δₗ (c.functor.functor.flip.obj n) x m) ≫
    δₗ Φ x ((c.functor.functor.obj m).obj n) ≫ x ⊴ₗ θ.hom.app n

/-- The value of `m ⊙ᵣ x` at `n` is `x ⊙ₗ n`, by the balancing and `θ`. -/
noncomputable def fibreRight (x : C.carrier) (n : N.carrier) :
    Φ.obj ((c.functor.functor.obj (m ⊙ᵣ x)).obj n) ⟶ x ⊙ₗ n :=
  Φ.map (c.functor.balancing m x n).hom ≫ θ.hom.app (x ⊙ₗ n)

/-- A morphism `m ⊙ᵣ x ⟶ x ⊙ₗ m` that commutes with the two readings at every object of `N`. -/
def IsFibreExchange {x : C.carrier} (a : m ⊙ᵣ x ⟶ x ⊙ₗ m) : Prop :=
  ∀ n : N.carrier, fibreMap c Φ a n ≫ fibreLeft c Φ m θ x n = fibreRight c Φ m θ x n

instance isIso_fibreLeft (x : C.carrier) (n : N.carrier) :
    IsIso (fibreLeft c Φ m θ x n) := by
  unfold fibreLeft
  infer_instance

omit [Φ.LeftLinear C.carrier] in
theorem fibreMap_comp {z z' z'' : Z.carrier} (f : z ⟶ z') (g : z' ⟶ z'') (n : N.carrier) :
    fibreMap c Φ (f ≫ g) n = fibreMap c Φ f n ≫ fibreMap c Φ g n := by
  simp [fibreMap]

/-- The reading of `x ⊙ₗ m` is natural in `x`. -/
theorem fibreLeft_naturality {x x' : C.carrier} (g : x ⟶ x') (n : N.carrier) :
    fibreMap c Φ (g ⊵ₗ m) n ≫ fibreLeft c Φ m θ x' n =
      fibreLeft c Φ m θ x n ≫ g ⊵ₗ n := by
  have h : (c.functor.functor.map (g ⊵ₗ m)).app n ≫ δₗ (c.functor.functor.flip.obj n) x' m =
      δₗ (c.functor.functor.flip.obj n) x m ≫ g ⊵ₗ (c.functor.functor.obj m).obj n :=
    δₗ_naturality_left (c.functor.functor.flip.obj n) g m
  have e := MonoidalLeftAction.action_exchange g (θ.hom.app n)
  simp only [Functor.id_obj] at e
  simp only [fibreMap, fibreLeft, ← Functor.map_comp_assoc, h]
  simp only [Functor.map_comp, Category.assoc, δₗ_naturality_left_assoc]
  rw [e]
  rfl

omit [Φ.LeftLinear C.carrier] in
/-- The reading of `m ⊙ᵣ x` is natural in `x`. -/
theorem fibreRight_naturality {x x' : C.carrier} (g : x ⟶ x') (n : N.carrier) :
    fibreMap c Φ (m ⊴ᵣ g) n ≫ fibreRight c Φ m θ x' n =
      fibreRight c Φ m θ x n ≫ g ⊵ₗ n := by
  have h := c.functor.balancing_naturality (𝟙 m) g (𝟙 n)
  have hθ := θ.hom.naturality (g ⊵ₗ n)
  simp only [MonoidalRightAction.id_actionHom, MonoidalLeftAction.actionHom_id,
    CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at h
  simp only [fibreMap, fibreRight, ← Functor.map_comp_assoc, h]
  simp only [Functor.map_comp, Category.assoc]
  exact congrArg _ hθ

/-- Fibre exchanges multiply: the exchange of a product is that of the two factors in turn. -/
theorem IsFibreExchange.comp {x y : C.carrier} {a : m ⊙ᵣ x ⟶ x ⊙ₗ m} {b : m ⊙ᵣ y ⟶ y ⊙ₗ m}
    (ha : IsFibreExchange c Φ m θ a) (hb : IsFibreExchange c Φ m θ b) :
    IsFibreExchange c Φ m θ ((αᵣ m x y).hom ≫ a ⊵ᵣ y ≫ (middleAssocIso x m y).hom ≫
      x ⊴ₗ b ≫ (αₗ x y m).inv) := by
  intro n
  -- the reading of a product on the left, by associativity of the two lineators
  have hL : fibreMap c Φ (αₗ x y m).inv n ≫ fibreLeft c Φ m θ (x ⊗ y) n ≫ (αₗ x y n).hom =
      Φ.map (δₗ (c.functor.functor.flip.obj n) x (y ⊙ₗ m)) ≫
        δₗ Φ x ((c.functor.functor.obj (y ⊙ₗ m)).obj n) ≫ x ⊴ₗ fibreLeft c Φ m θ y n := by
    have h₁ : δₗ (c.functor.functor.flip.obj n) (x ⊗ y) m ≫
        (αₗ x y ((c.functor.functor.obj m).obj n)).hom =
      (c.functor.functor.map (αₗ x y m).hom).app n ≫
        δₗ (c.functor.functor.flip.obj n) x (y ⊙ₗ m) ≫ x ⊴ₗ δₗ (c.functor.functor.flip.obj n) y m :=
      δₗ_associativity (c.functor.functor.flip.obj n) x y m
    have h₂ := δₗ_associativity Φ x y ((c.functor.functor.obj m).obj n)
    have h₃ : (x ⊗ y) ⊴ₗ θ.hom.app n ≫ (αₗ x y n).hom =
        (αₗ x y (Φ.obj ((c.functor.functor.obj m).obj n))).hom ≫ x ⊴ₗ y ⊴ₗ θ.hom.app n := by simp
    simp only [fibreMap, fibreLeft, Category.assoc]
    rw [h₃, reassoc_of% h₂, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, Category.assoc,
      h₁, ← NatTrans.comp_app_assoc, ← Functor.map_comp]
    simp
  -- the middle associator turns it into the reading of the first factor
  have hM : Φ.map (c.functor.balancing (x ⊙ₗ m) y n).hom ≫
      fibreLeft c Φ m θ x (y ⊙ₗ n) =
      fibreMap c Φ (middleAssocIso x m y).hom n ≫
        Φ.map (δₗ (c.functor.functor.flip.obj n) x (m ⊙ᵣ y)) ≫
          δₗ Φ x ((c.functor.functor.obj (m ⊙ᵣ y)).obj n) ≫ x ⊴ₗ fibreRight c Φ m θ y n := by
    have h₁ := c.isBimoduleBalanced.2.2.2.1 x m y n
    simp only [fibreMap, fibreLeft, fibreRight, MonoidalLeftAction.actionHomRight_comp,
      ← Functor.map_comp_assoc, h₁]
    simp
  -- the second factor
  have hb' : fibreMap c Φ (x ⊴ₗ b) n ≫ Φ.map (δₗ (c.functor.functor.flip.obj n) x (y ⊙ₗ m)) ≫
      δₗ Φ x ((c.functor.functor.obj (y ⊙ₗ m)).obj n) ≫ x ⊴ₗ fibreLeft c Φ m θ y n =
      Φ.map (δₗ (c.functor.functor.flip.obj n) x (m ⊙ᵣ y)) ≫
        δₗ Φ x ((c.functor.functor.obj (m ⊙ᵣ y)).obj n) ≫ x ⊴ₗ fibreRight c Φ m θ y n := by
    have h₁ : (c.functor.functor.map (x ⊴ₗ b)).app n ≫
          δₗ (c.functor.functor.flip.obj n) x (y ⊙ₗ m) =
        δₗ (c.functor.functor.flip.obj n) x (m ⊙ᵣ y) ≫ x ⊴ₗ (c.functor.functor.map b).app n :=
      δₗ_naturality_right (c.functor.functor.flip.obj n) x b
    rw [fibreMap, ← Functor.map_comp_assoc, h₁, ← hb n]
    simp [fibreMap]
  -- the first factor, across the balancing
  have ha' : fibreMap c Φ (a ⊵ᵣ y) n ≫ Φ.map (c.functor.balancing (x ⊙ₗ m) y n).hom ≫
      fibreLeft c Φ m θ x (y ⊙ₗ n) =
      Φ.map (c.functor.balancing (m ⊙ᵣ x) y n).hom ≫ fibreRight c Φ m θ x (y ⊙ₗ n) := by
    have h₁ := c.functor.balancing_naturality a (𝟙 y) (𝟙 n)
    simp only [MonoidalRightAction.actionHom_id, MonoidalLeftAction.actionHom_id,
      CategoryTheory.Functor.map_id, Category.id_comp] at h₁
    rw [fibreMap, ← Functor.map_comp_assoc, h₁, ← ha]
    simp [fibreMap]
  -- the associator of the right action, by the pentagon of the balancing
  have hR : fibreMap c Φ (αᵣ m x y).hom n ≫
      Φ.map (c.functor.balancing (m ⊙ᵣ x) y n).hom ≫ fibreRight c Φ m θ x (y ⊙ₗ n) =
      fibreRight c Φ m θ (x ⊗ y) n ≫ (αₗ x y n).hom := by
    have hθ := θ.hom.naturality (αₗ x y n).hom
    simp only [fibreMap, fibreRight, ← Functor.map_comp_assoc, Category.assoc,
      c.functor.pentagon]
    simp only [Functor.map_comp, Category.assoc]
    exact congrArg _ hθ
  rw [← cancel_mono (αₗ x y n).hom, ← hR, ← ha', hM, ← hb', ← hL]
  simp only [fibreMap_comp, Category.assoc]

/-- The unitors give the fibre exchange at the unit. -/
theorem isFibreExchange_unit :
    IsFibreExchange c Φ m θ ((ρᵣ m).hom ≫ (λₗ m).inv) := by
  intro n
  have h₁ : δₗ (c.functor.functor.flip.obj n) (𝟙_ C.carrier) m ≫
      (λₗ ((c.functor.functor.obj m).obj n)).hom = (c.functor.functor.map (λₗ m).hom).app n :=
    δₗ_unitality_hom (c.functor.functor.flip.obj n) m
  have h₂ : δₗ Φ (𝟙_ C.carrier) ((c.functor.functor.obj m).obj n) ≫
      (λₗ (Φ.obj ((c.functor.functor.obj m).obj n))).hom =
        Φ.map (λₗ ((c.functor.functor.obj m).obj n)).hom :=
    δₗ_unitality_hom Φ _
  have hθ := θ.hom.naturality (λₗ n : 𝟙_ C.carrier ⊙ₗ n ≅ n).hom
  have hL : fibreLeft c Φ m θ (𝟙_ C.carrier) n ≫ (λₗ n).hom =
      fibreMap c Φ (λₗ m).hom n ≫ θ.hom.app n := by
    simp only [fibreLeft, fibreMap, Category.assoc]
    have h₃ : (𝟙_ C.carrier) ⊴ₗ θ.hom.app n ≫ (λₗ n).hom =
        (λₗ (Φ.obj ((c.functor.functor.obj m).obj n))).hom ≫ θ.hom.app n := by simp
    rw [h₃, reassoc_of% h₂, ← Functor.map_comp_assoc, h₁]
  have hR : fibreRight c Φ m θ (𝟙_ C.carrier) n ≫ (λₗ n).hom =
      fibreMap c Φ (ρᵣ m).hom n ≫ θ.hom.app n := by
    simp only [fibreRight, fibreMap, Category.assoc, ← c.functor.triangle, Functor.map_comp]
    exact (congrArg _ hθ).symm
  rw [← cancel_mono (λₗ n).hom, hR, Category.assoc, hL, ← Category.assoc, ← fibreMap_comp]
  simp

/-- The reading of `x ⊙ₗ m` is natural in the object of `N`. -/
theorem fibreLeft_naturality_right (x : C.carrier) {n n' : N.carrier} (g : n ⟶ n') :
    Φ.map ((c.functor.functor.obj (x ⊙ₗ m)).map g) ≫ fibreLeft c Φ m θ x n' =
      fibreLeft c Φ m θ x n ≫ x ⊴ₗ g := by
  have h := c.isBimoduleBalanced.1 x m g
  have hθ := θ.hom.naturality g
  simp only [Functor.comp_map, Functor.id_map] at hθ
  simp only [fibreLeft, Category.assoc, ← Functor.map_comp_assoc, h]
  simp only [Functor.map_comp, Category.assoc, δₗ_naturality_right_assoc,
    ← MonoidalLeftAction.actionHomRight_comp, hθ]
  rfl

omit [Φ.LeftLinear C.carrier] in
/-- The reading of `m ⊙ᵣ x` is natural in the object of `N`. -/
theorem fibreRight_naturality_right (x : C.carrier) {n n' : N.carrier} (g : n ⟶ n') :
    Φ.map ((c.functor.functor.obj (m ⊙ᵣ x)).map g) ≫ fibreRight c Φ m θ x n' =
      fibreRight c Φ m θ x n ≫ x ⊴ₗ g := by
  have h := c.functor.balancing_naturality (𝟙 m) (𝟙 x) g
  have hθ := θ.hom.naturality (x ⊴ₗ g)
  simp only [MonoidalRightAction.actionHom_id, MonoidalRightAction.id_actionHomLeft,
    MonoidalLeftAction.id_actionHom, CategoryTheory.Functor.map_id, NatTrans.id_app,
    Category.id_comp] at h
  simp only [fibreRight, ← Functor.map_comp_assoc, h]
  simp only [Functor.map_comp, Category.assoc]
  exact congrArg _ hθ

/-- Compatibility with the readings at `n₀` is enough when the objects of `N` are retracts of sums
of copies of `n₀`. -/
theorem isFibreExchange_of_generator (n₀ : N.carrier)
    (hgen : ∀ n : N.carrier, ∃ (ι : Type) (_ : Fintype ι) (p : ι → (n ⟶ n₀))
      (q : ι → (n₀ ⟶ n)), ∑ i, p i ≫ q i = 𝟙 n)
    {x : C.carrier} {a : m ⊙ᵣ x ⟶ x ⊙ₗ m}
    (ha : fibreMap c Φ a n₀ ≫ fibreLeft c Φ m θ x n₀ = fibreRight c Φ m θ x n₀) :
    IsFibreExchange c Φ m θ a := by
  intro n
  obtain ⟨ι, _, p, q, hpq⟩ := hgen n
  have : ((MonoidalLeftAction.curriedAction C.carrier N.carrier).obj x).Additive :=
    (N.leftAction_bilinear.1 x).1
  have hx : ∀ {T : N.carrier} (f : T ⟶ x ⊙ₗ n),
      f = ∑ i, f ≫ x ⊴ₗ (p i) ≫ x ⊴ₗ (q i) := fun f => by
    have e := congrArg ((MonoidalLeftAction.curriedAction C.carrier N.carrier).obj x).map hpq
    simp only [Functor.map_sum, Functor.map_comp, CategoryTheory.Functor.map_id] at e
    have e' : ∑ i, x ⊴ₗ (p i) ≫ x ⊴ₗ (q i) = 𝟙 (x ⊙ₗ n) := e
    rw [← Preadditive.comp_sum, e', Category.comp_id]
  rw [hx (fibreMap c Φ a n ≫ _), hx (fibreRight c Φ m θ x n)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : Φ.map ((c.functor.functor.obj (m ⊙ᵣ x)).map (p i)) ≫ fibreMap c Φ a n₀ =
      fibreMap c Φ a n ≫ Φ.map ((c.functor.functor.obj (x ⊙ₗ m)).map (p i)) := by
    simp only [fibreMap, ← Functor.map_comp, NatTrans.naturality]
  rw [Category.assoc, ← reassoc_of% (fibreLeft_naturality_right c Φ m θ x (p i)),
    ← reassoc_of% (fibreRight_naturality_right c Φ m θ x (p i)), ← reassoc_of% e,
    reassoc_of% ha]

/-- If the readings are faithful at some object of `N`, `m` generates `Z` freely on the right and
fibre exchanges exist at all objects of `C`, then `Z` is the regular bimodule. -/
theorem nonempty_equivalence_regular_of_fibreExchange (n₀ : N.carrier)
    [(c.functor.functor.flip.obj n₀ ⋙ Φ).Faithful]
    (hex : ∀ x : C.carrier, ∃ a : m ⊙ᵣ x ≅ x ⊙ₗ m, IsFibreExchange c Φ m θ a.hom)
    (hfree : (MonoidalRightAction.actionLeft C.carrier m).IsEquivalence) :
    Nonempty (Bicategory.Equivalence (regular C) Z) := by
  choose U hU using hex
  have huniq : ∀ {z : Z.carrier} {x : C.carrier} (a b : z ⟶ x ⊙ₗ m),
      fibreMap c Φ a n₀ ≫ fibreLeft c Φ m θ x n₀ = fibreMap c Φ b n₀ ≫ fibreLeft c Φ m θ x n₀ →
        a = b := fun a b h =>
    (c.functor.functor.flip.obj n₀ ⋙ Φ).map_injective ((cancel_mono _).1 h)
  refine nonempty_equivalence_regular_of_generator m U (fun {x y} g => ?_) (fun x y => ?_) ?_
    hfree
  · apply huniq
    rw [fibreMap_comp, fibreMap_comp, Category.assoc, Category.assoc, hU y n₀,
      fibreRight_naturality, fibreLeft_naturality, reassoc_of% (hU x n₀)]
  · have h := (IsFibreExchange.comp c Φ m θ (hU x) (hU y)) n₀
    apply huniq
    rw [hU (x ⊗ y) n₀, ← h]
    simp [generatorLineator]
  · have e : (U (𝟙_ C.carrier)).hom = (ρᵣ m).hom ≫ (λₗ m).inv :=
      huniq _ _ ((hU _ n₀).trans (isFibreExchange_unit c Φ m θ n₀).symm)
    simp [e]

variable [Φ.Additive] [Φ.Linear k]

/-- Fibre exchanges exist for a sum of objects `d i` when the classes of `m ⊙ᵣ d i` and
`d i ⊙ₗ m` agree and the endomorphisms of `d i ⊙ₗ n₀` are scalars, for a generator `n₀` of `N` at
which the readings are faithful. -/
theorem exists_isFibreExchange (n₀ : N.carrier)
    [(c.functor.functor.flip.obj n₀ ⋙ Φ).Faithful]
    (hgen : ∀ n : N.carrier, ∃ (ι : Type) (_ : Fintype ι) (p : ι → (n ⟶ n₀))
      (q : ι → (n₀ ⟶ n)), ∑ i, p i ≫ q i = 𝟙 n)
    {x : C.carrier} {ι : Type} [Fintype ι] (d : ι → C.carrier) (p : ∀ i, x ⟶ d i)
    (q : ∀ i, d i ⟶ x) (hsum : ∑ i, p i ≫ q i = 𝟙 x)
    (hclass : ∀ i, Nonempty (m ⊙ᵣ d i ≅ d i ⊙ₗ m))
    (hscalar : ∀ i (f : d i ⊙ₗ n₀ ⟶ d i ⊙ₗ n₀), ∃ t : k, t • 𝟙 (d i ⊙ₗ n₀) = f) :
    ∃ a : m ⊙ᵣ x ≅ x ⊙ₗ m, IsFibreExchange c Φ m θ a.hom := by
  let G := c.functor.functor.flip.obj n₀ ⋙ Φ
  have : (c.functor.functor.flip.obj n₀).Additive :=
    (c.functor.isRightExactBilinear.2 n₀).1
  have : (c.functor.functor.flip.obj n₀).Linear k :=
    (c.functor.isRightExactBilinear.2 n₀).2.1
  have hG : ∀ {z z' : Z.carrier} (f : z ⟶ z'), fibreMap c Φ f n₀ = G.map f := fun f => rfl
  -- rescaling an isomorphism of classes
  have hsingle : ∀ i, ∃ s : m ⊙ᵣ d i ≅ d i ⊙ₗ m,
      G.map s.hom ≫ fibreLeft c Φ m θ (d i) n₀ = fibreRight c Φ m θ (d i) n₀ := fun i => by
    obtain ⟨s⟩ := hclass i
    have : IsIso (fibreRight c Φ m θ (d i) n₀) := by
      unfold fibreRight
      infer_instance
    obtain ⟨t, ht⟩ := hscalar i
      (inv (fibreRight c Φ m θ (d i) n₀) ≫ G.map s.hom ≫ fibreLeft c Φ m θ (d i) n₀)
    have ht' : G.map s.hom ≫ fibreLeft c Φ m θ (d i) n₀ =
        t • fibreRight c Φ m θ (d i) n₀ := by
      have e := (IsIso.inv_comp_eq _).1 ht.symm
      rw [Linear.comp_smul, Category.comp_id] at e
      exact e
    by_cases ht0 : t = 0
    · refine ⟨s, ?_⟩
      rw [ht0, zero_smul] at ht'
      rw [ht']
      have h0 : 𝟙 (d i ⊙ₗ n₀) = 0 := by
        rw [← cancel_epi (G.map s.hom ≫ fibreLeft c Φ m θ (d i) n₀), ht']
        simp
      rw [← Category.comp_id (fibreRight c Φ m θ (d i) n₀), h0, Limits.comp_zero]
    · refine ⟨⟨t⁻¹ • s.hom, t • s.inv, by simp [smul_smul, ht0], by simp [smul_smul, ht0]⟩, ?_⟩
      rw [Functor.map_smul, Linear.smul_comp, ht', smul_smul, inv_mul_cancel₀ ht0, one_smul]
  choose s hs using hsingle
  have : ((MonoidalRightAction.curriedAction C.carrier Z.carrier).flip.obj m).Additive :=
    (Z.rightAction_bilinear.2 m).1
  let a : m ⊙ᵣ x ⟶ x ⊙ₗ m := ∑ i, m ⊴ᵣ (p i) ≫ (s i).hom ≫ (q i) ⊵ₗ m
  let b : x ⊙ₗ m ⟶ m ⊙ᵣ x := ∑ i, (p i) ⊵ₗ m ≫ (s i).inv ≫ m ⊴ᵣ (q i)
  have hn : ∑ i, (p i) ⊵ₗ n₀ ≫ (q i) ⊵ₗ n₀ = 𝟙 (x ⊙ₗ n₀) := by
    have : ((MonoidalLeftAction.curriedAction C.carrier N.carrier).flip.obj n₀).Additive :=
      (N.leftAction_bilinear.2 n₀).1
    have e := congrArg
      ((MonoidalLeftAction.curriedAction C.carrier N.carrier).flip.obj n₀).map hsum
    simp only [Functor.map_sum, Functor.map_comp, CategoryTheory.Functor.map_id] at e
    exact e
  have hcomp : ∀ {n' : N.carrier} (f : n' ⟶ x ⊙ₗ n₀),
      f = ∑ i, f ≫ (p i) ⊵ₗ n₀ ≫ (q i) ⊵ₗ n₀ := fun f => by
    rw [← Preadditive.comp_sum, hn, Category.comp_id]
  have ha : fibreMap c Φ a n₀ ≫ fibreLeft c Φ m θ x n₀ = fibreRight c Φ m θ x n₀ := by
    rw [hG, G.map_sum, Preadditive.sum_comp, hcomp (fibreRight c Φ m θ x n₀)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e₁ : G.map ((q i) ⊵ₗ m) ≫ _ = _ := fibreLeft_naturality c Φ m θ (q i) n₀
    have e₂ : G.map (m ⊴ᵣ (p i)) ≫ _ = _ := fibreRight_naturality c Φ m θ (p i) n₀
    simp only [Functor.map_comp, Category.assoc, e₁]
    rw [reassoc_of% (hs i), reassoc_of% e₂]
  have hb : fibreMap c Φ b n₀ ≫ fibreRight c Φ m θ x n₀ = fibreLeft c Φ m θ x n₀ := by
    rw [hG, G.map_sum, Preadditive.sum_comp, hcomp (fibreLeft c Φ m θ x n₀)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e₁ : G.map (m ⊴ᵣ (q i)) ≫ _ = _ := fibreRight_naturality c Φ m θ (q i) n₀
    have e₂ : G.map ((p i) ⊵ₗ m) ≫ _ = _ := fibreLeft_naturality c Φ m θ (p i) n₀
    simp only [Functor.map_comp, Category.assoc, e₁]
    rw [← reassoc_of% (hs i)]
    simp only [Iso.map_inv_hom_id_assoc]
    rw [reassoc_of% e₂]
  have : IsIso (fibreRight c Φ m θ x n₀) := by
    unfold fibreRight
    infer_instance
  refine ⟨⟨a, b, ?_, ?_⟩, isFibreExchange_of_generator c Φ m θ n₀ hgen ha⟩
  · refine G.map_injective ((cancel_mono (fibreRight c Φ m θ x n₀)).1 ?_)
    rw [← hG, ← hG, fibreMap_comp, Category.assoc, hb, ha]
    simp [fibreMap]
    exact (Category.id_comp _).symm
  · refine G.map_injective ((cancel_mono (fibreLeft c Φ m θ x n₀)).1 ?_)
    rw [← hG, ← hG, fibreMap_comp, Category.assoc, ha, hb]
    simp [fibreMap]
    exact (Category.id_comp _).symm

end FusionFieldTheory
