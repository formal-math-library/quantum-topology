/-
Loops of the torus under maps that fix the base point.
-/
import Canon.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup.Core
import Canon.Lemmas.FundamentalGroup.TorusMonomial

/-!
# Loops of the torus under maps that fix the base point

A monomial map of the torus that fixes the base point acts on the fundamental group by its matrix.
-/

namespace FurtherTheorems.PickrellXia

open FundamentalGroup

/-- A monomial map `(a, b) ↦ (a ^ p * b ^ q, a ^ r * b ^ s)` of the torus that fixes the base point
acts on the fundamental group by the matrix with rows `(p, q)` and `(r, s)`. -/
theorem torusEquiv_concatMap (φ : C(Circle × Circle, Circle × Circle)) (p q r s : ℤ)
    (hφ : ∀ a b : Circle, φ (a, b) = (a ^ p * b ^ q, a ^ r * b ^ s)) {z w : Circle}
    (h : φ (z, w) = (z, w)) (y : Concat (Circle × Circle) (z, w)) :
    torusEquiv z w (Concat.map φ h y).unop =
      ((torusEquiv z w y.unop).1 ^ p * (torusEquiv z w y.unop).2 ^ q,
        (torusEquiv z w y.unop).1 ^ r * (torusEquiv z w y.unop).2 ^ s) := by
  have key : ∀ {v : Circle × Circle} (h : φ (z, w) = v),
      torusEquiv v.1 v.2 (mapOfEq φ h y.unop) = torusEquiv _ _ (map φ (z, w) y.unop) := by
    rintro _ rfl
    obtain ⟨a, ha⟩ := Path.Homotopic.Quotient.mk_surjective (toPath y.unop)
    refine congrArg _ ((mapOfEq_apply φ rfl y.unop).trans ?_)
    change (Path.Homotopic.Quotient.map (toPath y.unop) φ).cast rfl rfl =
      Path.Homotopic.Quotient.map (toPath y.unop) φ
    rw [← ha]
    rfl
  exact (key h).trans (torusEquiv_map_monomial φ p q r s hφ z w y.unop)

end FurtherTheorems.PickrellXia
