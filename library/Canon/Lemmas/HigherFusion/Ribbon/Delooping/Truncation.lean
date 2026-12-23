import Canon.Lemmas.HigherFusion.Ribbon.AlongComparisons
import Canon.Lemmas.HigherFusion.Ribbon.Delooping.GridSegal
import Canon.Lemmas.HigherFusion.Ribbon.Delooping.Reading
import Canon.Lemmas.HigherFusion.Ribbon.FreeTransport
import Canon.Lemmas.HigherFusion.Ribbon.StackAssociator

/-!
# The truncation of the grid delooping

The products of adjacent intervals of a chain compare the tensor product with the composite
edges in both directions of the grid delooping.  The chains of the first direction being
multiplied with the reversed braiding, the interchange of the two products is the exchange of
middle factors by the braiding.  So the truncation carries the braided monoidal structure induced
by the delooping, and the reading in the braided category is a braided equivalence.

## Main definitions

* `HigherFusion.gridAlong E`: the comparisons along the reading in `E`.

## Main results

* `HigherFusion.exists_tensor_iso_firstDirection`: the edges composed in the first direction are the
  tensor products.
* `HigherFusion.exists_braided_gridValue`: the truncation is braided equivalent to `E`.
* `HigherFusion.exists_ribbon_gridValue`: for a ribbon category so is it as ribbon categories.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace

noncomputable section

namespace HigherFusion

variable (E : Type) [SmallCategory E] [MonoidalCategory E] [BraidedCategory E]

/-- The product of two adjacent steps in the first direction. -/
def gridTensorAlong : ProductAlong (X := firstDirection (gridDelooping E) ⦋1⦌) (gridValue E) :=
  NatIso.ofComponents
    (fun t => ((Grid.row (Fin.zero_le (1 : Fin 2))).obj ((gridReading E ⦋2⦌ ⦋1⦌).obj t)).mul
      (show (0 : Fin 3) ≤ 1 by decide) (show (1 : Fin 3) ≤ 2 by decide))
    fun {t t'} f => by
      have h := fun i => eq_of_heq (Functor.hcongr_hom
        (gridReading_first E (b := ⦋1⦌) (SimplexCategory.δ (n := 1) i)) f)
      refine (congrArg₂ (fun u v => u ≫ v) (congrArg₂ (fun u v => u ⊗ₘ v)
        (congrArg (Grid.value _ _).map (h 2)) (congrArg (Grid.value _ _).map (h 0))) rfl).trans
          (Eq.trans ?_ (congrArg (_ ≫ ·) (congrArg (Grid.value _ _).map (h 1))).symm)
      exact (((Grid.row (Fin.zero_le (1 : Fin 2))).map
        ((gridReading E ⦋2⦌ ⦋1⦌).map f)).mul_app _ _).symm

/-- The product of two adjacent steps in the second direction. -/
def gridStackAlong : ProductAlong (X := secondDirection (gridDelooping E) ⦋1⦌) (gridValue E) :=
  NatIso.ofComponents
    (fun t => Grid.stack ((gridReading E ⦋1⦌ ⦋2⦌).obj t)
      (show (0 : Fin 3) ≤ 1 by decide) (show (1 : Fin 3) ≤ 2 by decide) (Fin.zero_le (1 : Fin 2)))
    fun {t t'} f => by
      have h := fun i => eq_of_heq (Functor.hcongr_hom
        (gridReading_second E (a := ⦋1⦌) (SimplexCategory.δ (n := 1) i)) f)
      refine (congrArg₂ (fun u v => u ≫ v) (congrArg₂ (fun u v => u ⊗ₘ v)
        (congrArg (Grid.value _ _).map (h 2)) (congrArg (Grid.value _ _).map (h 0))) rfl).trans
          (Eq.trans ?_ (congrArg (_ ≫ ·) (congrArg (Grid.value _ _).map (h 1))).symm)
      exact Grid.stack_naturality ((gridReading E ⦋1⦌ ⦋2⦌).map f) _ _ _

/-- The unit in the first direction. -/
def gridUnitAlong : UnitAlong (X := firstDirection (gridDelooping E) ⦋1⦌) (gridValue E) :=
  NatIso.ofComponents
    (fun t => ((Grid.row (Fin.zero_le (1 : Fin 2))).obj ((gridReading E ⦋0⦌ ⦋1⦌).obj t)).unit 0)
    fun {t t'} f => by
      have h := eq_of_heq (Functor.hcongr_hom
        (gridReading_first E (b := ⦋1⦌) (SimplexCategory.σ (n := 0) 0)) f)
      refine (Category.id_comp _).trans
        (Eq.trans ?_ (congrArg (_ ≫ ·) (congrArg (Grid.value _ _).map h)).symm)
      exact (((Grid.row (Fin.zero_le (1 : Fin 2))).map
        ((gridReading E ⦋0⦌ ⦋1⦌).map f)).unit_app 0).symm

/-- The unit in the second direction. -/
def gridStackUnitAlong : UnitAlong (X := secondDirection (gridDelooping E) ⦋1⦌) (gridValue E) :=
  NatIso.ofComponents
    (fun t => Grid.stackUnit ((gridReading E ⦋1⦌ ⦋0⦌).obj t) 0 (Fin.zero_le (1 : Fin 2)))
    fun {t t'} f => by
      have h := eq_of_heq (Functor.hcongr_hom
        (gridReading_second E (a := ⦋1⦌) (SimplexCategory.σ (n := 0) 0)) f)
      refine (Category.id_comp _).trans
        (Eq.trans ?_ (congrArg (_ ≫ ·) (congrArg (Grid.value _ _).map h)).symm)
      exact Grid.stackUnit_naturality ((gridReading E ⦋1⦌ ⦋0⦌).map f) _ _

variable {E}

omit [BraidedCategory E] in
/-- A component read between equal objects is the component. -/
theorem productAlong_at_heq {X : SimplicialObject (NUpleSimplicialSpace.{0} 1)}
    {G : hoCat (X _⦋1⦌) ⥤ E} (τ : ProductAlong G) (t : hoCat (X _⦋2⦌)) {a b c : hoCat (X _⦋1⦌)}
    (ha : a = (hoCat.map (X.δ 2)).obj t) (hb : b = (hoCat.map (X.δ 0)).obj t)
    (hc : (hoCat.map (X.δ 1)).obj t = c) : HEq (τ.at t ha hb hc) (τ.hom.app t) := by
  subst ha hb hc
  simp only [ProductAlong.at, eqToHom_refl, CategoryTheory.Functor.map_id]
  exact heq_of_eq ((congrArg (fun u => u ≫ _) (id_tensorHom_id _ _)).trans
    ((Category.id_comp _).trans (Category.comp_id _)))

omit [BraidedCategory E] in
/-- A component read between equal objects is any morphism that it is up to those equalities. -/
theorem productAlong_at_eq {X : SimplicialObject (NUpleSimplicialSpace.{0} 1)}
    {G : hoCat (X _⦋1⦌) ⥤ E} (τ : ProductAlong G) (t : hoCat (X _⦋2⦌)) {a b c : hoCat (X _⦋1⦌)}
    {ha : a = (hoCat.map (X.δ 2)).obj t} {hb : b = (hoCat.map (X.δ 0)).obj t}
    {hc : (hoCat.map (X.δ 1)).obj t = c} {m : G.obj a ⊗ G.obj b ⟶ G.obj c}
    (h : HEq (τ.hom.app t) m) : τ.at t ha hb hc = m :=
  eq_of_heq ((productAlong_at_heq τ t ha hb hc).trans h)

section Transfer

variable {X : SimplicialObject (NUpleSimplicialSpace.{0} 1)} {G : hoCat (X _⦋1⦌) ⥤ E}
  (τ : ProductAlong G)

omit [BraidedCategory E] in
/-- An associativity of morphisms that are the components up to equalities. -/
theorem associatorAt_of_heq (t : hoCat (X _⦋3⦌)) {A B C AB BC D : E} {u : B ⊗ C ⟶ BC}
    {z : A ⊗ BC ⟶ D} {v : A ⊗ B ⟶ AB} {y : AB ⊗ C ⟶ D}
    (hA : G.obj ((hoCat.map (X.δ 2)).obj ((hoCat.map (X.δ 3)).obj t)) = A)
    (hB : G.obj ((hoCat.map (X.δ 0)).obj ((hoCat.map (X.δ 3)).obj t)) = B)
    (hC : G.obj ((hoCat.map (X.δ 0)).obj ((hoCat.map (X.δ 1)).obj t)) = C)
    (hAB : G.obj ((hoCat.map (X.δ 1)).obj ((hoCat.map (X.δ 3)).obj t)) = AB)
    (hBC : G.obj ((hoCat.map (X.δ 0)).obj ((hoCat.map (X.δ 2)).obj t)) = BC)
    (hD : G.obj ((hoCat.map (X.δ 1)).obj ((hoCat.map (X.δ 2)).obj t)) = D)
    (hu : HEq (τ.hom.app ((hoCat.map (X.δ 0)).obj t)) u)
    (hz : HEq (τ.hom.app ((hoCat.map (X.δ 2)).obj t)) z)
    (hv : HEq (τ.hom.app ((hoCat.map (X.δ 3)).obj t)) v)
    (hy : HEq (τ.hom.app ((hoCat.map (X.δ 1)).obj t)) y)
    (h : (α_ A B C).hom ≫ (A ◁ u) ≫ z = (v ▷ C) ≫ y) : τ.AssociatorAt t := by
  subst hA hB hC hAB hBC hD
  exact (congrArg₂ (fun u v => (α_ _ _ _).hom ≫ (_ ◁ u) ≫ v) (productAlong_at_eq τ _ hu)
    (productAlong_at_eq τ _ hz)).trans (h.trans (congrArg₂ (fun u v => (u ▷ _) ≫ v)
      (productAlong_at_eq τ _ hv) (productAlong_at_eq τ _ hy)).symm)

omit [BraidedCategory E] in
/-- A left unit law of morphisms that are the components up to equalities. -/
theorem leftUnitorAt_of_heq (ε : UnitAlong G) (w : hoCat (X _⦋1⦌)) {D W : E} {e : 𝟙_ E ⟶ D}
    {m : D ⊗ W ⟶ W}
    (hD : G.obj ((hoCat.map (X.σ 0)).obj ((hoCat.map (X.δ 1)).obj w)) = D) (hW : G.obj w = W)
    (he : HEq (ε.hom.app ((hoCat.map (X.δ 1)).obj w)) e)
    (hm : HEq (τ.hom.app ((hoCat.map (X.σ 0)).obj w)) m)
    (h : (e ⊗ₘ 𝟙 W) ≫ m = (λ_ W).hom) : τ.LeftUnitorAt ε w := by
  subst hD hW
  obtain rfl := eq_of_heq he
  exact h.symm.trans (congrArg (fun u => (ε.hom.app _ ⊗ₘ 𝟙 _) ≫ u) (productAlong_at_eq τ _ hm)).symm

omit [BraidedCategory E] in
/-- A right unit law of morphisms that are the components up to equalities. -/
theorem rightUnitorAt_of_heq (ε : UnitAlong G) (w : hoCat (X _⦋1⦌)) {D W : E} {e : 𝟙_ E ⟶ D}
    {m : W ⊗ D ⟶ W}
    (hD : G.obj ((hoCat.map (X.σ 0)).obj ((hoCat.map (X.δ 0)).obj w)) = D) (hW : G.obj w = W)
    (he : HEq (ε.hom.app ((hoCat.map (X.δ 0)).obj w)) e)
    (hm : HEq (τ.hom.app ((hoCat.map (X.σ 1)).obj w)) m)
    (h : (𝟙 W ⊗ₘ e) ≫ m = (ρ_ W).hom) : τ.RightUnitorAt ε w := by
  subst hD hW
  obtain rfl := eq_of_heq he
  exact h.symm.trans (congrArg (fun u => (𝟙 _ ⊗ₘ ε.hom.app _) ≫ u) (productAlong_at_eq τ _ hm)).symm

end Transfer

/-- An interchange of morphisms that are the components up to equalities. -/
theorem interchangeAlongAt_of_heq {Y : NUpleSimplicialSpace.{0} (2 + 1)}
    {G : BraidedTruncation Y ⥤ E} (τ : ProductAlong (X := firstDirection Y ⦋1⦌) G)
    (υ : ProductAlong (X := secondDirection Y ⦋1⦌) G)
    (t : hoCat ((firstDirection Y ⦋2⦌).obj (op ⦋2⦌))) :
    let row : Fin 3 → hoCat ((firstDirection Y ⦋1⦌).obj (op ⦋2⦌)) := fun i =>
      (hoCat.map ((secondDirection Y ⦋2⦌).map (SimplexCategory.δ i).op)).obj t
    let column : Fin 3 → hoCat ((secondDirection Y ⦋1⦌).obj (op ⦋2⦌)) := fun i =>
      (hoCat.map ((firstDirection Y ⦋2⦌).map (SimplexCategory.δ i).op)).obj t
    let edge : Fin 3 → Fin 3 → BraidedTruncation Y := fun i j =>
      (hoCat.map ((firstDirection Y ⦋1⦌).δ i)).obj (row j)
    ∀ {A B C D AB CD AC BD Z : E} {t₁ : A ⊗ B ⟶ AB} {t₂ : C ⊗ D ⟶ CD} {s : AB ⊗ CD ⟶ Z}
      {s₁ : A ⊗ C ⟶ AC} {s₂ : B ⊗ D ⟶ BD} {t₀ : AC ⊗ BD ⟶ Z},
      G.obj (edge 2 2) = A → G.obj (edge 0 2) = B → G.obj (edge 2 0) = C →
      G.obj (edge 0 0) = D → G.obj (edge 1 2) = AB → G.obj (edge 1 0) = CD →
      G.obj (edge 2 1) = AC → G.obj (edge 0 1) = BD →
      G.obj ((hoCat.map ((secondDirection Y ⦋1⦌).δ 1)).obj (column 1)) = Z →
      HEq (τ.hom.app (row 2)) t₁ → HEq (τ.hom.app (row 0)) t₂ →
      HEq (υ.hom.app (column 1)) s → HEq (υ.hom.app (column 2)) s₁ →
      HEq (υ.hom.app (column 0)) s₂ → HEq (τ.hom.app (row 1)) t₀ →
      (t₁ ⊗ₘ t₂) ≫ s = tensorμ A B C D ≫ (s₁ ⊗ₘ s₂) ≫ t₀ →
      InterchangeAlongAt τ υ t := by
  intro row column edge A B C D AB CD AC BD Z t₁ t₂ s s₁ s₂ t₀ hA hB hC hD hAB hCD hAC hBD hZ
    h₁ h₂ hs hs₁ hs₂ h₀ h
  subst hA hB hC hD hAB hCD hAC hBD hZ
  refine (congrArg₂ (fun u v => u ≫ v) (congrArg₂ (fun u v => u ⊗ₘ v)
    (productAlong_at_eq τ _ h₁) (productAlong_at_eq τ _ h₂)) (productAlong_at_eq υ _ hs)).trans
      (h.trans (congrArg₂ (fun u v => tensorμ _ _ _ _ ≫ u ≫ v) (congrArg₂ (fun u v => u ⊗ₘ v)
        (productAlong_at_eq υ _ hs₁) (productAlong_at_eq υ _ hs₂))
          (productAlong_at_eq τ _ h₀)).symm)

/-- The associator is that of the chains. -/
theorem isAssociator_gridTensorAlong : (gridTensorAlong E).IsAssociator := fun t =>
  let X := (Grid.row (Fin.zero_le (1 : Fin 2))).obj ((gridReading E ⦋3⦌ ⦋1⦌).obj t)
  have o : (0 : Fin 4) ≤ 1 := by decide
  have o' : (1 : Fin 4) ≤ 2 := by decide
  have o'' : (2 : Fin 4) ≤ 3 := by decide
  associatorAt_of_heq (gridTensorAlong E) t
    (u := (X.mul o' o'').hom) (z := (X.mul o (o'.trans o'')).hom) (v := (X.mul o o').hom)
    (y := (X.mul (o.trans o') o'').hom) rfl rfl rfl rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl
    (X.assoc o o' o'').symm

/-- The left unitor is that of the chains. -/
theorem isLeftUnitor_gridTensorAlong :
    (gridTensorAlong E).IsLeftUnitor (gridUnitAlong E) := fun w =>
  let X := (Grid.row (Fin.zero_le (1 : Fin 2))).obj ((gridReading E ⦋1⦌ ⦋1⦌).obj w)
  leftUnitorAt_of_heq (gridTensorAlong E) (gridUnitAlong E) w (e := (X.unit 0).hom)
    (m := (X.mul le_rfl (Fin.zero_le (1 : Fin 2))).hom) rfl rfl HEq.rfl HEq.rfl
    (((congrArg (· ≫ _) (tensorHom_id _ _))).trans (X.left_unit _))

/-- The left unitor of the second direction is that of the chains. -/
theorem isLeftUnitor_gridStackAlong :
    (gridStackAlong E).IsLeftUnitor (gridStackUnitAlong E) := fun w =>
  let X := (gridReading E ⦋1⦌ ⦋1⦌).obj w
  leftUnitorAt_of_heq (gridStackAlong E) (gridStackUnitAlong E) w
    (e := (Grid.stackUnit X 0 (Fin.zero_le (1 : Fin 2))).hom)
    (m := (Grid.stack X le_rfl (Fin.zero_le (1 : Fin 2)) _).hom) rfl rfl HEq.rfl HEq.rfl
    (Grid.stack_left_unit X _ _)

/-- The right unitor of the second direction is that of the chains. -/
theorem isRightUnitor_gridStackAlong :
    (gridStackAlong E).IsRightUnitor (gridStackUnitAlong E) := fun w =>
  let X := (gridReading E ⦋1⦌ ⦋1⦌).obj w
  rightUnitorAt_of_heq (gridStackAlong E) (gridStackUnitAlong E) w
    (e := (Grid.stackUnit X 1 (Fin.zero_le (1 : Fin 2))).hom)
    (m := (Grid.stack X (Fin.zero_le (1 : Fin 2)) le_rfl _).hom) rfl rfl HEq.rfl HEq.rfl
    (Grid.stack_right_unit X _ _)

variable (E) in
/-- The comparisons of the two products of the grid delooping, read in `E`. -/
def gridAlong : AlongComparisons (gridValue E) where
  tensorIso := gridTensorAlong E
  unitIso := gridUnitAlong E
  stackIso := gridStackAlong E
  stackUnitIso := gridStackUnitAlong E
  associator_eq := isAssociator_gridTensorAlong
  leftUnitor_eq := isLeftUnitor_gridTensorAlong
  stackLeftUnitor_eq := isLeftUnitor_gridStackAlong
  stackRightUnitor_eq := isRightUnitor_gridStackAlong
  interchange_eq t :=
    let X := (gridReading E ⦋2⦌ ⦋2⦌).obj t
    have o : (0 : Fin 3) ≤ 1 := by decide
    have o' : (1 : Fin 3) ≤ 2 := by decide
    interchangeAlongAt_of_heq (gridTensorAlong E) (gridStackAlong E) t
      (t₁ := (((Grid.row o).obj X).mul o o').hom) (t₂ := (((Grid.row o').obj X).mul o o').hom)
      (s := (Grid.stack X o o' (o.trans o')).hom) (s₁ := (Grid.stack X o o' o).hom)
      (s₂ := (Grid.stack X o o' o').hom)
      (t₀ := (((Grid.row (o.trans o')).obj X).mul o o').hom)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl
      (Grid.interchange X o o' o o')

variable (E)

/-- The second product of the grid delooping is associative. -/
theorem isAssociator_gridStackAlong :
    ProductAlong.IsAssociator (X := secondDirection (gridDelooping E) ⦋1⦌)
      (gridAlong E).stackIso :=
  (gridAlong E).isAssociator_stackIso (isKMonoidal_gridDelooping E).1.1
    ((isKMonoidal_gridDelooping E).2 1 rfl)

/-- **The first direction is that of the tensor product.** For a braided monoidal category `E`
delooped twice, the edges of the first direction are the objects of `E` up to equivalence, and the
edge composed from the first and the last edge of a triangle is their tensor product, naturally. -/
theorem exists_tensor_iso_firstDirection :
    ∃ G : hoCat ((firstDirection (gridDelooping E) ⦋1⦌) _⦋1⦌) ⥤ E, G.IsEquivalence ∧
      Nonempty ((hoCat.map ((firstDirection (gridDelooping E) ⦋1⦌).δ (2 : Fin 3))).prod'
          (hoCat.map ((firstDirection (gridDelooping E) ⦋1⦌).δ 0)) ⋙ G.prod G ⋙ tensor E ≅
        hoCat.map ((firstDirection (gridDelooping E) ⦋1⦌).δ 1) ⋙ G) :=
  ⟨gridValue E, inferInstance, ⟨gridTensorAlong E⟩⟩

/-- **The truncation of the grid delooping is `E`, as braided monoidal categories.** -/
theorem exists_braided_gridValue :
    ∃ (_ : MonoidalCategory (BraidedTruncation (gridDelooping E)))
      (_ : BraidedCategory (BraidedTruncation (gridDelooping E)))
      (_ : (gridValue E).Braided) (F : E ⥤ BraidedTruncation (gridDelooping E)) (_ : F.Braided),
      F.IsEquivalence ∧ Nonempty (F ⋙ gridValue E ≅ 𝟭 E) ∧
        Nonempty (BraidedTruncationComparisons (gridDelooping E)) := by
  let e : E ≌ BraidedTruncation (gridDelooping E) := (gridValue E).asEquivalence.symm
  let m : MonoidalCategory (BraidedTruncation (gridDelooping E)) :=
    (inferInstance : MonoidalCategory (Monoidal.Transported e))
  let b : BraidedCategory (BraidedTruncation (gridDelooping E)) :=
    (inferInstance : BraidedCategory (Monoidal.Transported e))
  let hG : (gridValue E).Braided :=
    (inferInstance : (Monoidal.equivalenceTransported e).inverse.Braided)
  let e' : BraidedTruncation (gridDelooping E) ≌ E := (gridValue E).asEquivalence
  let : e'.functor.Braided := hG
  let hF : e'.inverse.Braided := TensorCat.inverseBraided e'
  exact ⟨m, b, hG, e'.inverse, hF, inferInstance, ⟨e'.counitIso⟩,
    (gridAlong E).nonempty_comparisons (isAssociator_gridStackAlong E)⟩

/-- **For a ribbon category the truncation of the grid delooping is it, as ribbon categories.** -/
theorem exists_ribbon_gridValue [RigidCategory E] (θ : 𝟭 E ≅ 𝟭 E) (hθ : TensorCat.IsRibbon θ) :
    ∃ (_ : MonoidalCategory (BraidedTruncation (gridDelooping E)))
      (_ : BraidedCategory (BraidedTruncation (gridDelooping E)))
      (_ : RigidCategory (BraidedTruncation (gridDelooping E)))
      (θ' : 𝟭 (BraidedTruncation (gridDelooping E)) ≅ 𝟭 (BraidedTruncation (gridDelooping E)))
      (_ : (gridValue E).Braided) (F : E ⥤ BraidedTruncation (gridDelooping E)) (_ : F.Braided),
      F.IsEquivalence ∧ TensorCat.IsRibbon θ' ∧ TensorCat.PreservesTwist (gridValue E) θ' θ ∧
        TensorCat.PreservesTwist F θ θ' ∧ Nonempty (F ⋙ gridValue E ≅ 𝟭 E) ∧
        Nonempty (BraidedTruncationComparisons (gridDelooping E)) := by
  obtain ⟨m, b, r, θ', hG, F, hF, h⟩ := exists_ribbon_transport θ hθ (gridValue E)
  exact ⟨m, b, r, θ', hG, F, hF, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2,
    (gridAlong E).nonempty_comparisons (isAssociator_gridStackAlong E)⟩

end HigherFusion

end
