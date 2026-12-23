import Canon.Lemmas.InfinityCat.HochschildTrace.Unique
import Canon.Lemmas.InfinityCat.NerveEdges
import Canon.Lemmas.InfinityCat.Witnesses.MonoidTrace.Colimit
import Mathlib.Algebra.Group.ConjFinite

/-!
# Every trace of a monoid in sets

In sets with the cartesian product every trace of a monoid is its set of classes, up to a bijection.
-/

open CategoryTheory SSet Simplicial Opposite

noncomputable section

namespace InfinityCat.MonoidTrace

/-- Isomorphic families of one set have equivalent members. -/
def equivOfIso {S R : Type} (e : (⟨1, fun _ ↦ S⟩ : TypeProd) ≅ ⟨1, fun _ ↦ R⟩) : S ≃ R where
  toFun s := e.hom.map 0 fun _ _ ↦ s
  invFun r := e.inv.map 0 fun _ _ ↦ r
  left_inv s := by
    refine Eq.trans ?_ (map_congr e.hom_inv_id 0 fun _ ↦ s)
    refine congrArg (e.inv.map 0) (funext fun j ↦ funext fun _ ↦ ?_)
    obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    rfl
  right_inv r := by
    refine Eq.trans ?_ (map_congr e.inv_hom_id 0 fun _ ↦ r)
    refine congrArg (e.hom.map 0) (funext fun j ↦ funext fun _ ↦ ?_)
    obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    rfl

/-- A family with one member. -/
theorem exists_eq_of_card {X : TypeProd} (h : X.card = 1) : ∃ S : Type, X = ⟨1, fun _ ↦ S⟩ := by
  obtain ⟨n, m⟩ := X
  obtain rfl : n = 1 := h
  exact ⟨m 0, congrArg (TypeProd.mk 1) (funext fun i ↦ congrArg m (Subsingleton.elim _ _))⟩

variable (M : Type) [Monoid M]

/-- **Every trace of a monoid in sets is the set of its classes.** -/
theorem exists_equiv_classes {c : nerve (Join (DeltaN.{1} 1)ᵒᵖ (Fin 1)) ⟶ nerve TypeProd}
    (h : IsHochschildTrace TypeProd.proj (monoidAlgebra M) c) :
    ∃ S : Type, nerveEquiv (c.app (op ⦋0⦌) (nerveEquiv.symm (Join.right 0))) = ⟨1, fun _ ↦ S⟩ ∧
      Nonempty (S ≃ Classes M) := by
  obtain ⟨e, he⟩ := h.exists_equivalence (isHochschildTrace_cone M)
  obtain ⟨γ, hγ, h₁, -⟩ := h.exists_legs
  obtain ⟨S, hS⟩ := exists_eq_of_card
    (X := nerveEquiv (c.app (op ⦋0⦌) (nerveEquiv.symm (Join.right 0))))
    ((congrArg (fun φ ↦
      (nerveEquiv (φ.app (op ⦋0⦌) (nerveEquiv.symm (Join.right 0)))).card) hγ).trans h₁)
  refine ⟨S, hS, ?_⟩
  have := (isInvertibleEdge_iff_isIso_homEquiv e).1 he
  have hR : nerveEquiv ((nerveMap (cone M)).app (op ⦋0⦌) (nerveEquiv.symm (Join.right 0))) =
    classes M := rfl
  exact ⟨equivOfIso (eqToIso hS.symm ≪≫ asIso (nerve.homEquiv e) ≪≫ eqToIso hR)⟩

/-- The classes of a group are its conjugacy classes. -/
def classesEquivConjClasses (G : Type) [Group G] : Classes G ≃ ConjClasses G :=
  Quot.congrRight fun a b ↦ ⟨by
    rintro ⟨x, y, rfl, rfl⟩
    exact isConj_iff.2 ⟨x⁻¹, by group⟩, fun h ↦ by
    obtain ⟨c, rfl⟩ := isConj_iff.1 h
    exact ⟨c⁻¹, c * a, by group, by group⟩⟩

/-- The classes of a commutative monoid are its elements. -/
def classesEquivSelf (N : Type) [CommMonoid N] : Classes N ≃ N where
  toFun := Quot.lift id (by rintro _ _ ⟨x, y, rfl, rfl⟩; exact mul_comm x y)
  invFun := Quot.mk _
  left_inv := by rintro ⟨x⟩; rfl
  right_inv _ := rfl

/-- The symmetric group on three letters has three classes. -/
theorem card_classes_perm : Nat.card (Classes (Equiv.Perm (Fin 3))) = 3 := by
  rw [Nat.card_congr (classesEquivConjClasses _), Nat.card_eq_fintype_card]
  decide

end InfinityCat.MonoidTrace
