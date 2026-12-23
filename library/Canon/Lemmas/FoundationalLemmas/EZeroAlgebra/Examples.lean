import Canon.InfinityCat.EZeroAlgebra
import Canon.Lemmas.InfinityCat.EndomorphismFamilies
import Canon.Lemmas.InfinityCat.UnitObjects

/-!
# E₀-algebras in the endomorphisms of a unit

A commutative monoid `A`, as the one-object category of endomorphisms of the unit, is a symmetric
monoidal infinity-category whose `E₀`-algebras are the elements of `A`. So the unit map is a
datum, not determined by the object, and it need be neither coCartesian nor invertible.
-/

open CategoryTheory SSet Simplicial Opposite InfinityCat

namespace FoundationalLemmas.EZeroAlgebra

section Endomorphisms

variable {A : Type} [AddCommMonoid A]

/-- The endomorphism `a` of the unit object, as an edge of the one-member families. -/
def endEdge (a : A) : (nerve (EndFam A)) _⦋1⦌ :=
  ComposableArrows.mk₁ ((EndFam.fibreIncl 1).map (fun _ => a : Fin 1 → A) :
    (EndFam.fibreIncl (A := A) 1).obj ⟨⟩ ⟶ (EndFam.fibreIncl 1).obj ⟨⟩)

/-- Different elements give different edges. -/
theorem endEdge_injective : Function.Injective (endEdge (A := A)) := fun a b h => by
  obtain ⟨_, _, hf⟩ := (mk₁_eq_mk₁_iff _ _).1 h
  have := congrArg EndFam.Hom.lab (hf.trans ((Category.id_comp _).trans (Category.comp_id _)))
  exact congrFun this (0 : Fin 1)

/-- An endomorphism of the unit is an edge of the underlying infinity-category. -/
theorem endEdge_mem_underlying (a : A) :
    endEdge a ∈ (underlying (EndFam.proj A)).obj (op ⦋1⦌) :=
  EndFam.range_nerveMap_fibreIncl_le 1 _
    ⟨ComposableArrows.mk₁ (X₀ := (⟨⟩ : EndFam.Fibre A 1)) (X₁ := (⟨⟩ : EndFam.Fibre A 1))
      (fun _ => a : Fin 1 → A), nerveMap_app_mk₁ _ _⟩

/-- Every element of `A` makes the unit object an `E₀`-algebra. -/
theorem isEZeroAlgebra_endEdge (a : A) :
    IsEZeroAlgebra (EndFam.proj A) (ComposableArrows.mk₀ (⟨1⟩ : EndFam A)) (endEdge a) :=
  ⟨inferInstance, endEdge_mem_underlying a, ComposableArrows.ext₀ rfl,
    ComposableArrows.mk₁ (EndFam.ofMap (X := (⟨0⟩ : EndFam A)) (Y := ⟨1⟩) (FinPtd.fold.{0} 0)),
    nerveMap_app_mk₁ (EndFam.index A) _, EndFam.isCoCartesianEdge_mk₁ _ rfl,
    ComposableArrows.ext₀ rfl⟩

/-- The `E₀`-algebras in the endomorphisms of the unit are exactly the elements of `A`. -/
theorem isEZeroAlgebra_iff_exists_endEdge (P : (nerve (EndFam A)) _⦋0⦌)
    (η : (nerve (EndFam A)) _⦋1⦌) :
    IsEZeroAlgebra (EndFam.proj A) P η ↔
      ∃ a : A, P = ComposableArrows.mk₀ ⟨1⟩ ∧ η = endEdge a := by
  constructor
  · rintro ⟨-, hη, rfl, -⟩
    obtain ⟨ψ, hψ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hη
    obtain rfl := Subsingleton.elim ψ (SimplexCategory.σ 0)
    obtain ⟨⟨m₁⟩, ⟨m₂⟩, f, rfl⟩ := ComposableArrows.mk₁_surjective η
    have h1 : (NFin.{0}).map (SimplexCategory.σ (0 : Fin 1)).op (NFin.pt 1) =
        ComposableArrows.mk₁ (𝟙 (FinPtd.of.{0} 1)) :=
      ComposableArrows.ext₁ rfl rfl (by simp; rfl)
    obtain ⟨h₁, h₂, hf⟩ := (mk₁_eq_mk₁_iff _ _).1
      (h1.symm.trans (hψ.trans (nerveMap_app_mk₁ (EndFam.index A) f)))
    obtain rfl : 1 = m₁ := congrArg ULift.down h₁
    obtain rfl : 1 = m₂ := congrArg ULift.down h₂
    have hf' : f.map = some := (hf.trans ((Category.id_comp _).trans (Category.comp_id _))).symm
    refine ⟨f.lab 0, ComposableArrows.ext₀ rfl, congrArg ComposableArrows.mk₁
      (EndFam.hom_ext hf' (funext fun b => ?_))⟩
    exact congrArg f.lab (Subsingleton.elim b 0)
  · rintro ⟨a, rfl, rfl⟩
    exact isEZeroAlgebra_endEdge a

/-- The natural numbers: the unit map `1` is not coCartesian, so a unit map need not be an
equivalence. -/
theorem not_isCoCartesianEdge_endEdge_one :
    ¬ IsCoCartesianEdge (EndFam.proj ℕ) (endEdge (1 : ℕ)) := fun h =>
  Nat.one_ne_zero (congrFun (EndFam.lab_eq_zero_of_isCoCartesianEdge
    (fun a b hab => by omega) _ h) (0 : Fin 1))

/-- The natural numbers: `1` is the unit map of an `E₀`-algebra that is not coCartesian. -/
theorem exists_unitMap_not_isCoCartesianEdge :
    ∃ η : (nerve (EndFam ℕ)) _⦋1⦌,
      IsEZeroAlgebra (EndFam.proj ℕ) (ComposableArrows.mk₀ ⟨1⟩) η ∧
        ¬ IsCoCartesianEdge (EndFam.proj ℕ) η :=
  ⟨_, isEZeroAlgebra_endEdge 1, not_isCoCartesianEdge_endEdge_one⟩

end Endomorphisms

end FoundationalLemmas.EZeroAlgebra
