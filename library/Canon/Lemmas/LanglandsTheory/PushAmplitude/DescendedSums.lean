import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.CategoryTheory.EqToHom

/-!
# Sums of restrictions of a descended arrow

Let an arrow `η` from an object `M` to a pullback `Q N` along a composite `Q₀ ⋙ R` be the image
of an arrow `η₀` out of `M₀` up to an isomorphism `M ≅ R M₀`, as for a crystal on a gerbe that
comes from the base.  Then sums of its restrictions along sections are injective, or bijective,
as soon as those of `η₀` along the images of the sections are.

## Main result

* `LanglandsTheory.injective_and_bijective_sum_of_descended`
-/

universe v

open CategoryTheory

namespace LanglandsTheory

/-- **Sums of restrictions of a descended arrow** are injective or bijective with those of the
arrow that it comes from. -/
theorem injective_and_bijective_sum_of_descended {C C₀ D : Type*} [Category* C] [Category* C₀]
    [Category* D] {Q₀ : D ⥤ C₀} {R : C₀ ⥤ C} {Q : D ⥤ C} (hQ : Q = Q₀ ⋙ R) {ι : Type}
    [Fintype ι] {P : ι → C ⥤ D} (e : ∀ i, Q ⋙ P i = 𝟭 D) {P₀ : ι → C₀ ⥤ D}
    (hP₀ : ∀ i, P₀ i = R ⋙ P i) {M : C} {M₀ : C₀} (j : M ≅ R.obj M₀) {N : D}
    {η₀ : M₀ ⟶ Q₀.obj N} {η : M ⟶ Q.obj N}
    (hη : η = j.hom ≫ R.map η₀ ≫ eqToHom (Functor.congr_obj hQ N).symm)
    (G : D ⥤ AddCommGrpCat.{v}) :
    let e₀ : ∀ i, Q₀ ⋙ P₀ i = 𝟭 D := fun i => by rw [hP₀ i, ← Functor.assoc, ← hQ, e i]
    let f₀ := fun x : ∀ i, G.obj ((P₀ i).obj M₀) =>
      ∑ i, G.map ((P₀ i).map η₀ ≫ eqToHom (Functor.congr_obj (e₀ i) N)) (x i)
    let f := fun x : ∀ i, G.obj ((P i).obj M) =>
      ∑ i, G.map ((P i).map η ≫ eqToHom (Functor.congr_obj (e i) N)) (x i)
    (Function.Injective f₀ → Function.Injective f) ∧
      (Function.Bijective f₀ → Function.Bijective f) := by
  intro e₀ f₀ f
  obtain rfl : P₀ = fun i => R ⋙ P i := funext hP₀
  subst hQ
  let a : (∀ i, G.obj ((P i).obj M)) ≃ ∀ i, G.obj ((P i).obj (R.obj M₀)) :=
    Equiv.piCongrRight fun i =>
      (G.mapIso ((P i).mapIso j)).addCommGroupIsoToAddEquiv.toEquiv
  have h : f = f₀ ∘ a := funext fun x => Finset.sum_congr rfl fun i _ => by
    subst hη
    simp [a, Equiv.piCongrRight]
  rw [h]
  exact ⟨fun h => h.comp a.injective, fun h => h.comp a.bijective⟩

end LanglandsTheory
