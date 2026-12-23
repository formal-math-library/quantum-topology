import Canon.Lemmas.LanglandsStatement.LocalSystems.Crystal.CloseMaps
import Canon.Lemmas.LanglandsStatement.RankOne.JacobianTransport.TorsorAddition

/-!
# Formal sections of a torsor with addition

A formal section of a torsor `E` on `A × V` with an addition gives a point of `E` over every point
`(t, v)` with `t` nilpotently close to `1`, naturally in the algebra of values and taking products
to sums. It is what a connection along `A` amounts to, and it moves the points of `E` along close
points of `A` with the same parameter.

## Main definitions

* `AlgebraicGeometry.SchemeTorsor.Addition.FormalSection`: the sections.

## Main results

* `AlgebraicGeometry.IsClose.mul`: products of close points are close.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory DeRhamCrystal
open ClassicalLanglands hiding associatedBundle
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)
open scoped MonObj

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {A V : Over (Spec (CommRingCat.of k))} [GrpObj A]

/-- Products of close points are close. -/
theorem IsClose.mul {T : Type u} [CommRing T] [Algebra k T]
    {a b a' b' : (Spec (.of T)).asOver (Spec (.of k)) ⟶ A} (h : IsClose a b) (h' : IsClose a' b') :
    IsClose (a * a') (b * b') := by
  unfold IsClose at h h' ⊢
  rw [MonObj.comp_mul, MonObj.comp_mul, h, h']

namespace SchemeTorsor.Addition

variable {E : SchemeTorsor (multiplicativeGroup k) (A ⊗ V)} {e₀ : V ⟶ E.tot}

/-- A **formal section**: points over the pairs of a point close to `1` and a parameter, natural
and taking products to sums. -/
structure FormalSection (Φ : E.Addition e₀) where
  /-- The point over a pair. -/
  map : ∀ {T : Type u} [CommRing T] [Algebra k T] (t : (Spec (.of T)).asOver (Spec (.of k)) ⟶ A)
    (_ : (Spec (.of T)).asOver (Spec (.of k)) ⟶ V), IsClose t 1 →
      ((Spec (.of T)).asOver (Spec (.of k)) ⟶ E.tot)
  /-- It lies over the pair. -/
  map_proj : ∀ {T : Type u} [CommRing T] [Algebra k T] (t) (v) (h : IsClose (T := T) t 1),
    map t v h ≫ E.proj = lift t v
  /-- It is natural. -/
  comp_map : ∀ {T T' : Type u} [CommRing T] [Algebra k T] [CommRing T'] [Algebra k T']
    (φ : T →ₐ[k] T') (t) (v) (h : IsClose (T := T) t 1),
    algHomEquivSpec φ ≫ map t v h = map (algHomEquivSpec φ ≫ t) (algHomEquivSpec φ ≫ v)
      (by simpa only [MonObj.comp_one] using h.comp φ)
  /-- Over `1` it is zero. -/
  map_one : ∀ {T : Type u} [CommRing T] [Algebra k T] (v) (h : IsClose (T := T) (1 : _ ⟶ A) 1),
    map 1 v h = v ≫ e₀
  /-- It takes products to sums. -/
  map_mul : ∀ {T : Type u} [CommRing T] [Algebra k T] (t t') (v) (h : IsClose (T := T) t 1)
    (h' : IsClose t' 1) (hadd),
    map (t * t') v (by simpa only [mul_one] using h.mul h') =
      Φ.add (map t v h) (map t' v h') hadd

end SchemeTorsor.Addition

end AlgebraicGeometry

end
