/-
Braided categories of double loops, with both compositions.
-/
import Canon.HigherFusion.GappedBoundary.LoopCategory

/-!
# Double loops compared in both directions

The endomorphisms of the identity of an object `x` have two compositions, along `x` and along its
identity.  Here a braided monoidal category `B` is compared with both at once, on grids of such
endomorphisms.

* `HigherFusion.GridComparisons X x B`: the comparisons.
-/

universe u v w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace

noncomputable section

namespace HigherFusion

open SimplexCategory (δ σ)

variable {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 3)) (x : X.Obj)
variable {B : Type w} [Category.{v} B]

variable [MonoidalCategory B]

/-- The comparison of composition along `x` with the tensor product, at the triangle `φ` and the
row `g` of a grid. -/
def horizontalIsoAt (G : hoCat ((X.homSpace x x).homSpace (X.idHom x) (X.idHom x)) ⥤ B)
    (η : (cellFunctor X x G (δ (2 : Fin 3)) (𝟙 ⦋1⦌)).prod'
        (cellFunctor X x G (δ (0 : Fin 3)) (𝟙 ⦋1⦌)) ⋙ tensor B ≅
      cellFunctor X x G (δ (1 : Fin 3)) (𝟙 ⦋1⦌))
    {a b : SimplexCategory} (φ : ⦋2⦌ ⟶ a) (g : ⦋1⦌ ⟶ b) {p q r : ⦋1⦌ ⟶ a}
    (hp : δ (2 : Fin 3) ≫ φ = p) (hq : δ (0 : Fin 3) ≫ φ = q)
    (hr : δ (1 : Fin 3) ≫ φ = r) (T : hoCat (gridSpace X x a b)) :
    (cellFunctor X x G p g).obj T ⊗ (cellFunctor X x G q g).obj T ≅
      (cellFunctor X x G r g).obj T :=
  (cellCompIso X x G φ g hp (Category.id_comp g) T ⊗ᵢ
      cellCompIso X x G φ g hq (Category.id_comp g) T) ≪≫
    η.app ((hoCat.map (gridMap X x φ g)).obj T) ≪≫
      (cellCompIso X x G φ g hr (Category.id_comp g) T).symm

variable (B) in
/-- The comparisons that exhibit a braided monoidal category `B` as the category of endomorphisms of
the identity of an object `x`, in both directions.  Composition along the identity of `x` is the
tensor product.  Composition along `x`, the first factor first along `x`, is compared with it too,
and it is monoidal for the first, with its unit: the composites of a grid by rows and by columns
agree, on every two by two grid up to the interchange `(a ⊗ c) ⊗ (b ⊗ d) ⟶ (a ⊗ b) ⊗ (c ⊗ d)`,
`a`, `c` being composed last and `a`, `b` coming first along `x`. -/
structure GridComparisons [MonoidalCategory B] [BraidedCategory B] extends
    EndComparisons (X.homSpace x x) (X.idHom x) B where
  /-- The tensor product is also composition along `x`. -/
  horizontalIso : (cellFunctor X x realize (δ (2 : Fin 3)) (𝟙 ⦋1⦌)).prod'
      (cellFunctor X x realize (δ (0 : Fin 3)) (𝟙 ⦋1⦌)) ⋙ tensor B ≅
    cellFunctor X x realize (δ (1 : Fin 3)) (𝟙 ⦋1⦌)
  /-- The unit is also the identity for composition along `x`. -/
  horizontalUnitIso : (Functor.const (hoCat (gridSpace X x ⦋0⦌ ⦋1⦌))).obj (𝟙_ B) ≅
    cellFunctor X x realize (σ (0 : Fin 1)) (𝟙 ⦋1⦌)
  /-- The left unitor comes from composition along `x` with the identity. -/
  horizontalLeftUnitor_eq : ∀ T : hoCat (gridSpace X x ⦋1⦌ ⦋1⦌),
    (λ_ ((cellFunctor X x realize (𝟙 ⦋1⦌) (𝟙 ⦋1⦌)).obj T)).hom =
      ((horizontalUnitIso.hom.app ((hoCat.map (gridMap X x (δ (1 : Fin 2)) (𝟙 ⦋1⦌))).obj T) ≫
          (cellCompIso X x realize (δ (1 : Fin 2)) (𝟙 ⦋1⦌) rfl (Category.id_comp _) T).inv) ▷ _) ≫
        (horizontalIsoAt X x realize horizontalIso (σ (0 : Fin 2)) (𝟙 ⦋1⦌)
          (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
          (by ext i; fin_cases i <;> rfl) T).hom
  /-- The right unitor comes from composition along `x` with the identity. -/
  horizontalRightUnitor_eq : ∀ T : hoCat (gridSpace X x ⦋1⦌ ⦋1⦌),
    (ρ_ ((cellFunctor X x realize (𝟙 ⦋1⦌) (𝟙 ⦋1⦌)).obj T)).hom =
      (_ ◁ (horizontalUnitIso.hom.app ((hoCat.map (gridMap X x (δ (0 : Fin 2)) (𝟙 ⦋1⦌))).obj T) ≫
          (cellCompIso X x realize (δ (0 : Fin 2)) (𝟙 ⦋1⦌) rfl (Category.id_comp _) T).inv)) ≫
        (horizontalIsoAt X x realize horizontalIso (σ (1 : Fin 2)) (𝟙 ⦋1⦌)
          (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
          (by ext i; fin_cases i <;> rfl) T).hom
  /-- The associator compares the two ways to compose three cells along `x`. -/
  horizontalAssociator_eq : ∀ T : hoCat (gridSpace X x ⦋3⦌ ⦋1⦌),
    (α_ _ _ _).hom ≫
      (_ ◁ (horizontalIsoAt X x realize horizontalIso (δ (0 : Fin 4)) (𝟙 ⦋1⦌)
          (r := δ (1 : Fin 3) ≫ δ (0 : Fin 4)) rfl rfl rfl T).hom) ≫
        (horizontalIsoAt X x realize horizontalIso (δ (2 : Fin 4)) (𝟙 ⦋1⦌)
          (p := δ (2 : Fin 3) ≫ δ (3 : Fin 4)) (r := δ (1 : Fin 3) ≫ δ (2 : Fin 4))
          (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl) rfl T).hom =
    ((horizontalIsoAt X x realize horizontalIso (δ (3 : Fin 4)) (𝟙 ⦋1⦌)
          (q := δ (2 : Fin 3) ≫ δ (0 : Fin 4)) (r := δ (1 : Fin 3) ≫ δ (3 : Fin 4))
          rfl (by ext i; fin_cases i <;> rfl) rfl T).hom ▷ _) ≫
      (horizontalIsoAt X x realize horizontalIso (δ (1 : Fin 4)) (𝟙 ⦋1⦌)
          (q := δ (0 : Fin 3) ≫ δ (0 : Fin 4))
          (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
          (by ext i; fin_cases i <;> rfl) T).hom
  /-- The comparisons of the unit for the two compositions agree. -/
  unit_eq : ∀ T : hoCat (gridSpace X x ⦋0⦌ ⦋0⦌),
    unitIso.hom.app ((hoCat.map (gridColumn X x (σ (0 : Fin 1)))).obj T) =
      horizontalUnitIso.hom.app ((hoCat.map (gridMap X x (𝟙 ⦋0⦌) (σ (0 : Fin 1)))).obj T) ≫
        (cellCompIso X x realize (𝟙 ⦋0⦌) (σ (0 : Fin 1)) (Category.comp_id _)
          (Category.id_comp _) T).inv
  /-- Interchange with the unit of the tensor product: the composite along `x` of two units is the
  unit. -/
  interchange_unit_eq : ∀ T : hoCat (gridSpace X x ⦋2⦌ ⦋0⦌),
    (unitIso.hom.app ((hoCat.map (gridColumn X x (δ (2 : Fin 3)))).obj T) ⊗ₘ
        unitIso.hom.app ((hoCat.map (gridColumn X x (δ (0 : Fin 3)))).obj T)) ≫
      (horizontalIsoAt X x realize horizontalIso (𝟙 ⦋2⦌) (σ (0 : Fin 1))
        (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) T).hom =
    (λ_ (𝟙_ B)).hom ≫ unitIso.hom.app ((hoCat.map (gridColumn X x (δ (1 : Fin 3)))).obj T)
  /-- Interchange with the unit of composition along `x`: the tensor product of two such units is
  such a unit. -/
  unit_interchange_eq : ∀ T : hoCat (gridSpace X x ⦋0⦌ ⦋2⦌),
    ((horizontalUnitIso.hom.app ((hoCat.map (gridMap X x (𝟙 ⦋0⦌) (δ (0 : Fin 3)))).obj T) ≫
          (cellCompIso X x realize (𝟙 ⦋0⦌) _ (Category.comp_id _) (Category.id_comp _) T).inv) ⊗ₘ
        (horizontalUnitIso.hom.app ((hoCat.map (gridMap X x (𝟙 ⦋0⦌) (δ (2 : Fin 3)))).obj T) ≫
          (cellCompIso X x realize (𝟙 ⦋0⦌) _ (Category.comp_id _) (Category.id_comp _) T).inv)) ≫
      tensorIso.hom.app ((hoCat.map (gridColumn X x (σ (0 : Fin 1)))).obj T) =
    (λ_ (𝟙_ B)).hom ≫
      horizontalUnitIso.hom.app ((hoCat.map (gridMap X x (𝟙 ⦋0⦌) (δ (1 : Fin 3)))).obj T) ≫
        (cellCompIso X x realize (𝟙 ⦋0⦌) _ (Category.comp_id _) (Category.id_comp _) T).inv
  /-- Composing a two by two grid by rows and by columns differs by the interchange. -/
  interchange_eq : ∀ T : hoCat (gridSpace X x ⦋2⦌ ⦋2⦌),
    ((horizontalIsoAt X x realize horizontalIso (𝟙 ⦋2⦌) (δ (0 : Fin 3))
          (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) T).hom ⊗ₘ
        (horizontalIsoAt X x realize horizontalIso (𝟙 ⦋2⦌) (δ (2 : Fin 3))
          (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) T).hom) ≫
      tensorIso.hom.app ((hoCat.map (gridColumn X x (δ (1 : Fin 3)))).obj T) =
    tensorμ ((cellFunctor X x realize (δ (2 : Fin 3)) (δ (0 : Fin 3))).obj T)
        ((cellFunctor X x realize (δ (0 : Fin 3)) (δ (0 : Fin 3))).obj T)
        ((cellFunctor X x realize (δ (2 : Fin 3)) (δ (2 : Fin 3))).obj T)
        ((cellFunctor X x realize (δ (0 : Fin 3)) (δ (2 : Fin 3))).obj T) ≫
      (tensorIso.hom.app ((hoCat.map (gridColumn X x (δ (2 : Fin 3)))).obj T) ⊗ₘ
        tensorIso.hom.app ((hoCat.map (gridColumn X x (δ (0 : Fin 3)))).obj T)) ≫
        (horizontalIsoAt X x realize horizontalIso (𝟙 ⦋2⦌) (δ (1 : Fin 3))
          (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) T).hom

end HigherFusion
