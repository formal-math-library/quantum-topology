/-
Words of 2-morphisms of monomial matrices.
-/
import Canon.HigherFusion.FusionTwo.Classification.UnitMap
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.Monomial
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.BoxCells

/-!
# 2-morphisms of monomial matrices

A family of 2-morphisms is a 2-morphism of monomial matrices, and the products of such 2-morphisms
are computed entry by entry.

## Main definitions

* `Monomial.hom f`, `Monomial.twoHom θ`, `Monomial.twoIso e`: families of 1-morphisms, of
  2-morphisms and of isomorphisms.

## Main results

* `Monomial.word_twoHom`: the element of a family of vertical composites in the universal monoid.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.GrayCategories

section

variable {B : Type*} [Bicategory B] {x y x' y' x'' y'' : B} {f g : x ⟶ y} {f' g' : x' ⟶ y'}
  {f'' g'' : x'' ⟶ y''} {θ : f ⟶ g} {η : f' ⟶ g'} {ρ : f'' ⟶ g''}

/-- 2-morphisms with a vertical composite can be composed. -/
theorem composable_of_cell (h : cell ρ = cell θ ++ cell η) : x = x' ∧ y = y' ∧ g ≍ f' := by
  have : (⟨x'', y'', f'', g'', ρ⟩ : TotalCell B) ∈ cell θ ++ cell η := h ▸ rfl
  generalize (⟨x'', y'', f'', g'', ρ⟩ : TotalCell B) = c at this
  obtain ⟨θ, κ, hθ, hκ⟩ := this
  cases hθ
  cases hκ
  exact ⟨rfl, rfl, HEq.rfl⟩

/-- The element of a vertical composite. -/
theorem word_of_cell (h : cell ρ = cell θ ++ cell η) :
    Cells.cell ρ = Cells.cell θ * Cells.cell η := by
  obtain ⟨rfl, rfl, h₁⟩ := composable_of_cell h
  obtain rfl := eq_of_heq h₁
  rw [← cell_comp] at h
  exact (Cells.cell_of_cell h).trans (Cells.cell_comp _ _)

end

section

variable {k : Type w} [Field k]

/-- An identification of the endomorphisms of equal objects does not change a 2-morphism. -/
theorem cell_castEnd {B : LinearTwoCat.{w, u} k} {a b : B} (h : a = b) {p q : a ⟶ a} (η : p ⟶ q) :
    cell ((LinearTwoCat.castEnd h).map η) = cell η := by
  subst h; rfl

/-- A moved square is the square. -/
theorem cell_castSquare {B : LinearTwoCat.{w, u} k} {a b a' b' : B} (ha : a = a') (hb : b = b')
    {p : a ⟶ a} {q : a ⟶ b} {r : b ⟶ b} (e : p ≫ q ≅ q ≫ r) {f : a' ⟶ b'} (hf : HEq q f) :
    cell (LinearTwoCat.castSquare ha hb e hf).hom = cell e.hom := by
  subst ha hb; obtain rfl := eq_of_heq hf; rfl

variable {ι : Type} {D : LinearGrayCat.{w, u} k ι} {i : ι}

/-- The braiding of two endomorphisms of a unit is an inverse interchange. -/
theorem cell_braiding (z z' : D.EndUnit i) :
    cell (f := z ≫ z') (g := z' ≫ z) (β_ z z').hom = cell (D.interchange z' z).inv := by
  have hR (z : D.EndUnit i) : ((D.right (D.unit i)).map (D.unit i) (D.unit i)).obj z ≍ z :=
    LinearTwoCat.heq_obj (D.tensor_unit _) (D.tensor_unit _) (D.right_unit _ _) z
  have hL (z : D.EndUnit i) : ((D.left (D.unit i)).map (D.unit i) (D.unit i)).obj z ≍ z :=
    LinearTwoCat.heq_obj (D.unit_tensor _) (D.unit_tensor _) (D.left_unit _ _) z
  have h := (D.tensor_unit (D.unit i)).symm
  exact cell_eq_iff.2 ⟨h, h, LinearTwoCat.heq_comp h h h (hL z).symm (hR z').symm,
    LinearTwoCat.heq_comp h h h (hR z').symm (hL z).symm, (D.grayMonoid i).endUnitBraiding_inv z' z⟩

end

namespace Monomial

variable {k : Type w} [Field k] {ι : Type} [Finite ι] {S : Submonoid (Function.End ι)}
  {D : LinearGrayCat.{w, u} k ι} {σ : S} {x y : ∀ i, D.hom i (σ.1 i)}

/-- A family of 1-morphisms as a 1-morphism of matrices. -/
abbrev hom (f : ∀ i, x i ⟶ y i) : inObj (shape S D) σ x ⟶ inObj (shape S D) σ y :=
  UnionObj.Hom.of f

/-- A family of 2-morphisms as a 2-morphism of matrices. -/
def twoHom {f g : ∀ i, x i ⟶ y i} (θ : ∀ i, f i ⟶ g i) : hom (S := S) f ⟶ hom g := θ

/-- Matrices of 2-morphisms with equal entries are equal. -/
theorem cell_twoHom {x' y' : ∀ i, D.hom i (σ.1 i)} {f g : ∀ i, x i ⟶ y i} {f' g' : ∀ i, x' i ⟶ y' i}
    {θ : ∀ i, f i ⟶ g i} {θ' : ∀ i, f' i ⟶ g' i} (h : ∀ i, cell (θ i) = cell (θ' i)) :
    cell (twoHom (S := S) θ) = cell (twoHom (S := S) θ') :=
  cell_inclusion (B := shape S D) (cell_families h)

/-- Matrices of vertical composites are vertical composites. -/
theorem cell_twoHom_comp {x' y' x'' y'' : ∀ i, D.hom i (σ.1 i)} {f g : ∀ i, x i ⟶ y i}
    {f' g' : ∀ i, x' i ⟶ y' i} {f'' g'' : ∀ i, x'' i ⟶ y'' i} {θ : ∀ i, f i ⟶ g i}
    {η : ∀ i, f' i ⟶ g' i} {ρ : ∀ i, f'' i ⟶ g'' i}
    (h : ∀ i, cell (ρ i) = cell (θ i) ++ cell (η i)) :
    cell (twoHom (S := S) ρ) = cell (twoHom (S := S) θ) ++ cell (twoHom (S := S) η) := by
  obtain rfl : x = x' := funext fun i => (composable_of_cell (h i)).1
  obtain rfl : y = y' := funext fun i => (composable_of_cell (h i)).2.1
  obtain rfl : g = f' := funext fun i => eq_of_heq (composable_of_cell (h i)).2.2
  exact (cell_twoHom fun i => (h i).trans (cell_comp _ _).symm).trans
    (cell_comp (twoHom (S := S) θ) (twoHom η))

/-- The element of a matrix of vertical composites. -/
theorem word_twoHom {x' y' x'' y'' : ∀ i, D.hom i (σ.1 i)} {f g : ∀ i, x i ⟶ y i}
    {f' g' : ∀ i, x' i ⟶ y' i} {f'' g'' : ∀ i, x'' i ⟶ y'' i} {θ : ∀ i, f i ⟶ g i}
    {η : ∀ i, f' i ⟶ g' i} {ρ : ∀ i, f'' i ⟶ g'' i}
    (h : ∀ i, cell (ρ i) = cell (θ i) ++ cell (η i)) :
    Cells.cell (twoHom (S := S) ρ) =
      Cells.cell (twoHom (S := S) θ) * Cells.cell (twoHom (S := S) η) :=
  word_of_cell (cell_twoHom_comp h)

/-- A matrix of isomorphisms as an isomorphism. -/
def twoIso {f g : ∀ i, x i ⟶ y i} (e : ∀ i, f i ≅ g i) : hom (S := S) f ≅ hom g where
  hom := twoHom fun i => (e i).hom
  inv := twoHom fun i => (e i).inv
  hom_inv_id := congrArg twoHom (funext fun i => (e i).hom_inv_id)
  inv_hom_id := congrArg twoHom (funext fun i => (e i).inv_hom_id)

/-- Composites with the zero 1-morphism are zero. -/
theorem comp_zeroHom {a b c : matrices S D} (F : a ⟶ b) : F ≫ zeroHom b c = zeroHom a c := by
  cases F <;> rfl

/-- 2-morphisms between zero 1-morphisms are trivial. -/
theorem word_zeroHom {a b : matrices S D} {F G : a ⟶ b} (θ : F ⟶ G) (hF : F = zeroHom a b)
    (hG : G = zeroHom a b) : Cells.cell θ = 1 := by
  subst hF hG
  exact Cells.cell_id (zeroHom a b)

/-- Identifications of the endomorphisms of equal matrices. -/
theorem castEnd_hom {x' : ∀ i, D.hom i (σ.1 i)} (h : x = x') (f : ∀ i, x i ⟶ x i) :
    (LinearTwoCat.castEnd (congrArg (Sigma.mk σ) h : inObj (shape S D) σ x = ⟨σ, x'⟩)).obj (hom f) =
      hom fun i => (LinearTwoCat.castEnd (congrFun h i)).obj (f i) := by
  subst h; rfl

end Monomial

end FurtherProofs.GrayCategories
