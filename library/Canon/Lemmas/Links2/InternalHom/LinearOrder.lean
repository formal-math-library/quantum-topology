/-
Exact functors between linear orders, and internal Homs of linear orders.
-/
import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory.InternalHom
import Mathlib.CategoryTheory.Category.GaloisConnection
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Opposites
import Mathlib.CategoryTheory.Monoidal.Cartesian.InfSemilattice
import Mathlib.Order.Preorder.Finite

/-!
# Exact functors between linear orders

In a linear order the infimum of finitely many elements is one of them, so a functor from a linear
order to a preorder preserves finite limits as soon as it preserves the terminal object; the dual
holds for colimits. Two actions on linear orders have internal Homs that are easy to compute.
-/

namespace Published2.LinearOrderFunctor

open CategoryTheory Limits Opposite

universe v₁ u₁ v₂ u₂

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]

/-- A functor of thin categories whose source is linearly ordered preserves finite limits if it
preserves terminal objects. -/
theorem preservesFiniteLimits [Quiver.IsThin A] [Quiver.IsThin B]
    (h : ∀ a a' : A, Nonempty (a ⟶ a') ∨ Nonempty (a' ⟶ a)) (F : A ⥤ B)
    (hF : ∀ t : A, (∀ a : A, Nonempty (a ⟶ t)) → ∀ b : B, Nonempty (b ⟶ F.obj t)) :
    PreservesFiniteLimits F := by
  refine ⟨fun J _ _ => ⟨fun {K} => ⟨fun {c} hc => ⟨?_⟩⟩⟩⟩
  suffices H : ∀ s : Cone (K ⋙ F), Nonempty (s.pt ⟶ F.obj c.pt) from
    ⟨fun s => (H s).some, fun _ _ => Subsingleton.elim _ _, fun _ _ _ => Subsingleton.elim _ _⟩
  intro s
  have lift (a : A) (ha : ∀ j, Nonempty (a ⟶ K.obj j)) : Nonempty (a ⟶ c.pt) :=
    ⟨hc.lift ⟨a, { app := fun j => (ha j).some, naturality := fun _ _ _ => Subsingleton.elim _ _ }⟩⟩
  rcases isEmpty_or_nonempty J with hJ | hJ
  · exact hF c.pt (fun a => lift a fun j => hJ.elim j) s.pt
  · let _ : Preorder J :=
      { le := fun j j' => Nonempty (K.obj j ⟶ K.obj j')
        le_refl := fun j => ⟨𝟙 _⟩
        le_trans := fun _ _ _ ⟨f⟩ ⟨g⟩ => ⟨f ≫ g⟩ }
    obtain ⟨j₀, hj₀⟩ := Set.Finite.exists_minimal (Set.toFinite (Set.univ : Set J)) ⟨hJ.some, trivial⟩
    obtain ⟨f⟩ := lift (K.obj j₀) fun j => (h _ _).elim id fun hj => hj₀.2 trivial hj
    exact ⟨s.π.app j₀ ≫ F.map f⟩

/-- A functor of thin categories whose source is linearly ordered preserves finite colimits if it
preserves initial objects. -/
theorem preservesFiniteColimits [Quiver.IsThin A] [Quiver.IsThin B]
    (h : ∀ a a' : A, Nonempty (a ⟶ a') ∨ Nonempty (a' ⟶ a)) (F : A ⥤ B)
    (hF : ∀ t : A, (∀ a : A, Nonempty (t ⟶ a)) → ∀ b : B, Nonempty (F.obj t ⟶ b)) :
    PreservesFiniteColimits F := by
  have (X Y : Aᵒᵖ) : Subsingleton (X ⟶ Y) := ⟨fun f g => Quiver.Hom.unop_inj (Subsingleton.elim _ _)⟩
  have (X Y : Bᵒᵖ) : Subsingleton (X ⟶ Y) := ⟨fun f g => Quiver.Hom.unop_inj (Subsingleton.elim _ _)⟩
  have := preservesFiniteLimits (A := Aᵒᵖ) (B := Bᵒᵖ)
    (fun a a' => (h a.unop a'.unop).symm.imp (·.map Quiver.Hom.op) (·.map Quiver.Hom.op)) F.op
    fun t ht b => (hF t.unop (fun a => (ht (op a)).map Quiver.Hom.unop) b.unop).map Quiver.Hom.op
  exact preservesFiniteColimits_of_op F

open MonoidalCategory MonoidalLeftAction
open scoped SemilatticeInf

/-- The natural numbers in the opposite order, with the minimum as tensor product, have internal
Homs: `Hom(m, n)` is the largest element if `m ≤ n`, and `n` otherwise. -/
theorem hasInternalHom_natDual : HasInternalHom ℕᵒᵈ ℕᵒᵈ := by
  refine ⟨fun m => ?_⟩
  have gc : GaloisConnection (fun x : ℕᵒᵈ => x ⊓ m) fun n => if m ≤ n then ⊤ else n := by
    intro x n
    change x ⊓ m ≤ n ↔ x ≤ if m ≤ n then ⊤ else n
    split_ifs with h
    · exact ⟨fun _ => le_top, fun _ => inf_le_right.trans h⟩
    · exact ⟨fun h' => (inf_le_iff.1 h').resolve_right h, fun h' => inf_le_left.trans h'⟩
  exact (gc.adjunction.ofNatIsoLeft
    (NatIso.ofComponents fun _ => Iso.refl _ : _ ≅ actionRight ℕᵒᵈ m)).isLeftAdjoint

/-- The truth values act on the natural numbers: `true` as the identity and `false` as `0`. -/
@[instance_reducible]
noncomputable def boolAction : MonoidalLeftAction Bool ℕ where
  actionObj b n := bif b then n else 0
  actionHomLeft {b b'} f n := homOfLE (by have := leOfHom f; revert this; cases b <;> cases b' <;> simp)
  actionHomRight b _ _ f := homOfLE (by have := leOfHom f; cases b <;> simp_all)
  actionAssocIso b b' n := eqToIso (by cases b <;> rfl)
  actionUnitIso n := eqToIso rfl

/-- For the action of the truth values on the natural numbers `Hom(m, n)` is the truth value of
`m ≤ n`. -/
theorem hasInternalHom_boolAction : @HasInternalHom Bool _ _ ℕ _ boolAction := by
  let := boolAction
  refine ⟨fun m => ?_⟩
  have gc : GaloisConnection (fun b : Bool => b ⊙ₗ m) fun n => decide (m ≤ n) := by
    intro b n
    change (bif b then m else 0) ≤ n ↔ b ≤ decide (m ≤ n)
    cases b <;> simp [Bool.le_iff_imp]
  exact (gc.adjunction.ofNatIsoLeft
    (NatIso.ofComponents fun _ => Iso.refl _ : _ ≅ actionRight Bool m)).isLeftAdjoint

end Published2.LinearOrderFunctor
