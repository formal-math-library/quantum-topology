import Canon.HigherFusion.FusionTwo.ModuleTwoCategory
import Canon.Lemmas.HigherFusion.FusionTwo.Module.DiscBase
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Data.Nat.Basic
import Mathlib.Order.Nat

/-!
# Actions of the monoid `ℕ` on the ordered set `ℕ`

The ordered set `ℕ` as a bicategory has a 1-morphism for each inequality, so only equalities are
equivalences. In it the translations and the trivial action are module 2-categories over the
monoid `ℕ`, and they separate transformations whose components are equivalences from the others.

## Main definitions

* `HigherFusion.OrderModel.translation`, `HigherFusion.OrderModel.trivialAction`: the two actions.
-/

namespace HigherFusion.OrderModel

open CategoryTheory Bicategory DiscDeloop DiscBase
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

/-- The monoidal 2-category of the monoid `ℕ`, with trivial 2-cells. -/
abbrev natBase : MonoidalBicategory (DiscDeloop ℕ (ZMod 1)) :=
  base (fun _ _ _ _ => 0) (fun _ _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)

/-- Parallel 1-morphisms of the ordered set are equal. -/
theorem hom_ext {a b : LocallyDiscrete ℕ} (f g : a ⟶ b) : f = g :=
  Discrete.ext (Subsingleton.elim f.as g.as)

/-- Parallel 2-morphisms of the ordered set are equal. -/
theorem cell_ext {a b : LocallyDiscrete ℕ} {f g : a ⟶ b} (η θ : f ⟶ g) : η = θ :=
  Subsingleton.elim _ _

/-- The invertible 2-cell between parallel arrows of an ordered set. -/
def orderIso {a b : LocallyDiscrete ℕ} (f g : a ⟶ b) : f ≅ g := eqToIso (hom_ext f g)

/-- The arrow of an inequality. -/
def le {a b : LocallyDiscrete ℕ} (h : a.as ≤ b.as) : a ⟶ b := ⟨⟨⟨h⟩⟩⟩

/-- An arrow of the ordered set is an inequality. -/
theorem le_of_hom {a b : LocallyDiscrete ℕ} (f : a ⟶ b) : a.as ≤ b.as := f.as.down.down

/-- Arrows in both directions make two elements equal. -/
theorem eq_of_homs {a b : LocallyDiscrete ℕ} (f : a ⟶ b) (g : b ⟶ a) : a.as = b.as :=
  le_antisymm (le_of_hom f) (le_of_hom g)

/-- A pseudofunctor into an ordered set. -/
def orderFunctor {B : Type} [Bicategory.{0, 0} B] (φ : B → ℕ)
    (h : ∀ {a b}, (a ⟶ b) → φ a ≤ φ b) : B ⥤ᵖ LocallyDiscrete ℕ where
  obj a := ⟨φ a⟩
  map f := le (h f)
  map₂ _ := 𝟙 _
  mapId _ := orderIso _ _
  mapComp _ _ := orderIso _ _
  map₂_whisker_left := fun _ _ _ _ => cell_ext _ _
  map₂_whisker_right := fun _ _ => cell_ext _ _
  map₂_associator := fun _ _ _ => cell_ext _ _
  map₂_left_unitor := fun _ => cell_ext _ _
  map₂_right_unitor := fun _ => cell_ext _ _

/-- A transformation between two pseudofunctors into an ordered set. -/
def orderTrans {B : Type} [Bicategory.{0, 0} B] (F G : B ⥤ᵖ LocallyDiscrete ℕ)
    (h : ∀ a, (F.obj a).as ≤ (G.obj a).as) : F ⟶ G where
  app a := le (h a)
  naturality _ := orderIso _ _
  naturality_naturality _ := cell_ext _ _
  naturality_id _ := cell_ext _ _
  naturality_comp _ _ := cell_ext _ _

/-- An equivalence of pseudofunctors into an ordered set that agree on objects. -/
def orderEquiv {B : Type} [Bicategory.{0, 0} B] (F G : B ⥤ᵖ LocallyDiscrete ℕ)
    (h : ∀ a, (F.obj a).as = (G.obj a).as) : Bicategory.Equivalence F G :=
  Bicategory.Equivalence.mkOfAdjointifyCounit
    (f := orderTrans _ _ fun a => (h a).le) (g := orderTrans _ _ fun a => (h a).ge)
    (Pseudofunctor.StrongTrans.isoMk (fun _ => orderIso _ _) fun _ => cell_ext _ _)
    (Pseudofunctor.StrongTrans.isoMk (fun _ => orderIso _ _) fun _ => cell_ext _ _)

/-- The equivalence of an equality in the ordered set. -/
def eqEquiv {a b : LocallyDiscrete ℕ} (h : a.as = b.as) : Bicategory.Equivalence a b :=
  Bicategory.Equivalence.mkOfAdjointifyCounit (f := le h.le) (g := le h.ge)
    (orderIso _ _) (orderIso _ _)

/-- An action of `ℕ` on the ordered set `ℕ`. -/
def orderModule (φ : ℕ → ℕ → ℕ) (mono : ∀ c {m n : ℕ}, m ≤ n → φ c m ≤ φ c n)
    (h : ∀ a b m, φ (a + b) m = φ a (φ b m)) (h₀ : ∀ m, φ 0 m = m) :
    ModuleTwoCategory natBase (LocallyDiscrete ℕ) where
  act := orderFunctor (fun p => φ p.1.pt p.2.as) fun {a b} f => by
    rw [f.1.eq]; exact mono _ f.2.as.down.down
  assoc := orderEquiv _ _ fun p => h p.1.1.pt p.1.2.pt p.2.as
  unit := orderEquiv _ _ fun m => h₀ m.as
  pentagonator _ _ _ _ := orderIso _ _
  pentagonator_naturality _ _ _ _ := cell_ext _ _
  lambda _ _ := orderIso _ _
  lambda_naturality _ _ := cell_ext _ _
  mu _ _ := orderIso _ _
  mu_naturality _ _ := cell_ext _ _
  associahedron _ _ _ _ _ := cell_ext _ _
  unitPrism₂ _ _ _ := cell_ext _ _
  unitPrism₃ _ _ _ := cell_ext _ _

/-- The translations of `ℕ`. -/
def translation : ModuleTwoCategory natBase (LocallyDiscrete ℕ) :=
  orderModule (fun c m => c + m) (fun c _ _ h => Nat.add_le_add_left h c) Nat.add_assoc Nat.zero_add

/-- The trivial action. -/
def trivialAction : ModuleTwoCategory natBase (LocallyDiscrete ℕ) :=
  orderModule (fun _ m => m) (fun _ _ _ h => h) (fun _ _ _ => rfl) fun _ => rfl

end HigherFusion.OrderModel
