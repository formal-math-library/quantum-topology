import Canon.Lemmas.HigherCat.ConstantSegal
import Canon.Lemmas.HigherCat.WeakEquivalence

/-!
# Maps into a binary product of discrete simplicial sets

A map into the product of two simplicial sets is a weak homotopy equivalence exactly when the
map with the same two components into their product indexed by the truth values is one. For
discrete simplicial sets this says that the map with components `discrete.map f` and
`discrete.map g` is a weak homotopy equivalence exactly when `s ↦ (f s, g s)` is bijective.

## Main results

* `HigherCat.isWeakEquivalence_lift_iff_pi_lift_bool`: binary products and products indexed by
  the truth values.
* `HigherCat.isWeakEquivalence_lift_discrete_map_iff`: maps into a product of two discrete
  simplicial sets.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Limits

namespace HigherCat

variable {W : SSet.{u}}

/-- A map into the binary product of two simplicial sets is a weak homotopy equivalence exactly
when the map with the same two components into their product indexed by the truth values is
one: the two products are isomorphic, compatibly with the projections. -/
theorem isWeakEquivalence_lift_iff_pi_lift_bool (F : Bool → SSet.{u}) (φ : ∀ b, W ⟶ F b) :
    IsWeakEquivalence (lift (φ false) (φ true)) ↔ IsWeakEquivalence (Pi.lift φ) := by
  have hiso : IsIso (lift (Pi.π F false) (Pi.π F true)) :=
    ⟨Pi.lift fun b => match b with
        | false => fst _ _
        | true => snd _ _,
      Limits.Pi.hom_ext _ _ fun b => by
        cases b
        · simp
        · simp,
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)⟩
  have e : lift (φ false) (φ true) = Pi.lift φ ≫ lift (Pi.π F false) (Pi.π F true) :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  rw [e]
  exact ⟨fun h => IsWeakEquivalence.of_comp_right (isWeakEquivalence_of_isIso _) h,
    fun h => h.comp (isWeakEquivalence_of_isIso _)⟩

/-- The map into the product of two discrete simplicial sets with components `discrete.map f`
and `discrete.map g` is a weak homotopy equivalence exactly when the function `s ↦ (f s, g s)`
into the product of the two sets is bijective. -/
theorem isWeakEquivalence_lift_discrete_map_iff {S T₁ T₂ : Type u} (f : S → T₁) (g : S → T₂) :
    IsWeakEquivalence (lift (discrete.map (↾f)) (discrete.map (↾g))) ↔
      Function.Bijective fun s => (f s, g s) := by
  let T : Bool → Type u := fun b => cond b T₂ T₁
  let G : ∀ b, S → T b := fun b => match b with
    | false => f
    | true => g
  have h₁ := isWeakEquivalence_lift_iff_pi_lift_bool (fun b => discrete.obj (T b))
    (fun b => discrete.map (↾G b))
  have h₂ := isWeakEquivalence_pi_lift_discrete_map_iff G
  let e : (∀ b, T b) ≃ T₁ × T₂ :=
    { toFun := fun h => (h false, h true)
      invFun := fun p b => match b with
        | false => p.1
        | true => p.2
      left_inv := fun h => by
        funext b
        cases b <;> rfl
      right_inv := fun _ => rfl }
  refine (h₁.trans h₂).trans ?_
  have hc : (fun s => (f s, g s)) = e ∘ fun s b => G b s := rfl
  rw [hc]
  exact (e.bijective.of_comp_iff' _).symm

end HigherCat
