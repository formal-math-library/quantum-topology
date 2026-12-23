import Canon.Lemmas.LanglandsSatake.Convolution.MemberLinear
import Canon.Lemmas.LanglandsSatake.Convolution.SatakeRealisation
import Canon.Lemmas.LanglandsSatake.Convolution.SatakeSurjective
import Canon.Lemmas.LanglandsSatake.Window.Additive
import Canon.Lemmas.LanglandsSatake.Window.ClosureOfSurjective

/-!
# The monoidal Satake category of a product of the windows

A product of the windows of the Satake category whose products with the delta object are the
inclusions of windows gives a monoidal structure on the Satake category: the product of two objects
is the object whose members are the products of theirs, the delta object is the unit, and the
product is bilinear when that of the windows is.

## Main definitions

* `LanglandsSatake.satakeClosure`: the closed realisation.

## Main results

* `LanglandsSatake.exists_monoidalCategory_satakeCategory`: the monoidal category.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsStatement LanglandsStatement.MatrixRealisation

namespace LanglandsSatake

attribute [local instance] smooth_latticeAmbient

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (ρ : MatrixRealisation k H) (P : HopfAlgebra.BorelTorus k H X)
  (W : Window.Product fun a b => (windowModules ρ P a b).FullSubcategory)
  (one : ρ.SatakeCategory P) (hone : satakeLevel ρ P one = 0)
  (β : ∀ {a b : ℕ} (_ : 0 < a) (_ : a < b),
    (W.tensor 0 a b).flip.obj ((satakeMember ρ P 0 a).obj ⟨one, hone.symm ▸ Nat.zero_le _⟩) ≅
      windowModulesInclusion ρ P a b)
  (step : ∀ (b : ℕ) (_ : 0 < b) (A : ρ.SatakeCategory P) (hA : satakeLevel ρ P A ≤ b - 0),
    W.prod ((satakeMember ρ P b (b + 1)).obj ⟨one, hone.symm ▸ Nat.zero_le _⟩)
        ((satakeMember ρ P 0 b).obj ⟨A, hA⟩) ≅
      (satakeMember ρ P 0 (b + 1)).obj
        ⟨A, Nat.le_trans hA (Nat.sub_le_sub_right (Nat.le_succ b) 0)⟩)
  (step_naturality : ∀ (b : ℕ) (hb : 0 < b)
    (A B : Window.Below (satakeLevel ρ P) (b - 0)) (f : A ⟶ B),
    W.wl _ ((satakeMember ρ P 0 b).map f) ≫ (step b hb B.1 B.2).hom =
      (step b hb A.1 A.2).hom ≫
        (satakeMember ρ P 0 (b + 1)).map (ObjectProperty.homMk f.hom))

/-- **The Satake category is closed under the products of its windows.** -/
def satakeClosure : (satakeRealisation ρ P W one hone β step step_naturality).Closure :=
  Window.Realisation.closureOfSurjective _ fun n _ Y => exists_satakeMember_iso ρ P hG n Y

include hG hone β step step_naturality in
/-- **The monoidal Satake category.** A product of the windows with the delta object as unit gives
a monoidal category, bilinear when the product is, whose members at the windows are the
products of the members. -/
theorem exists_monoidalCategory_satakeCategory (hdelta : IsDeltaAtBasePoint ρ P one)
    [∀ a b c, (W.tensor a b c).Additive]
    [∀ a b c Y, ((W.tensor a b c).obj Y : (windowModules ρ P a b).FullSubcategory ⥤ _).Additive]
    [∀ a b c, (W.tensor a b c).Linear k]
    [∀ a b c Y, ((W.tensor a b c).obj Y : (windowModules ρ P a b).FullSubcategory ⥤ _).Linear k] :
    ∃ M : MonoidalCategory (ρ.SatakeCategory P),
      (∃ _ : MonoidalPreadditive (ρ.SatakeCategory P),
        MonoidalLinear k (ρ.SatakeCategory P)) ∧
      IsDeltaAtBasePoint ρ P (MonoidalCategoryStruct.tensorUnit (ρ.SatakeCategory P)) ∧
      ∀ (A B : ρ.SatakeCategory P) (a b c : ℕ) (hB : a + (satakeLevel ρ P B + 2) ≤ b)
        (hA : b + (satakeLevel ρ P A + 2) ≤ c),
        ∃ hAB : satakeLevel ρ P (MonoidalCategoryStruct.tensorObj A B) ≤ c - a,
          Nonempty ((satakeMember ρ P a c).obj ⟨_, hAB⟩ ≅
            W.prod ((satakeMember ρ P b c).obj ⟨A, by omega⟩)
              ((satakeMember ρ P a b).obj ⟨B, by omega⟩)) := by
  let R := satakeRealisation ρ P W one hone β step step_naturality
  let T := satakeClosure hG ρ P W one hone β step step_naturality
  have : ∀ a b, (R.L a b).Additive := fun a b => satakeMember_additive ρ P a b
  have : ∀ a b, (R.L a b).Linear k := fun a b => satakeMember_linear ρ P a b
  exact ⟨T.monoidalCategory, ⟨T.monoidalPreadditive, T.monoidalLinear⟩, hdelta,
    fun A B a b c hB hA => ⟨T.lev_obj_le_sub hB hA, ⟨T.iso hB hA⟩⟩⟩

end LanglandsSatake

end
