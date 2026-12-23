import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeCoproducts.Bundles
import Mathlib.RingTheory.FiniteType

/-!
# Descended points when coproducts exist

In a prestack with coproducts of points, morphisms to a point that is injective on algebras are
determined by their composite with it, and two points of finite type under a point map to a third
one: the image of their coproduct, whose algebra is a subalgebra of finite type.

## Main results

* `DerivedGeometry.ClassicalPrestack.eq_of_comp_eq_of_coproduct`,
  `DerivedGeometry.ClassicalPrestack.exists_descended_pair_of_coproduct`: the two properties.
* `ClassicalLanglands.BunPoint.eq_of_comp_eq`, `ClassicalLanglands.BunPoint.exists_descended_pair`:
  bundles on a smooth projective curve have them.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] (X : ClassicalPrestack k)

/-- If a point has a coproduct with itself, morphisms from it are determined by their composites
with a morphism that is injective on algebras. -/
theorem eq_of_comp_eq_of_coproduct {a w : X.obj} (m n : a ⟶ w)
    (huniv : ∀ {z : X.obj} (f g : a ⟶ z), ∃! t : w ⟶ z, m ≫ t = f ∧ n ≫ t = g) {d y : X.obj}
    (χ : d ⟶ y) (hχ : Function.Injective (X.p.map χ)) (g g' : a ⟶ d) (h : g ≫ χ = g' ≫ χ) :
    g = g' := by
  obtain ⟨t, ⟨htm, htn⟩, -⟩ := huniv g g'
  obtain ⟨t', ⟨htm', htn'⟩, -⟩ := huniv g g
  obtain ⟨_, -, huy⟩ := huniv (g ≫ χ) (g ≫ χ)
  have hy : t ≫ χ = t' ≫ χ :=
    (huy _ ⟨by rw [← Category.assoc, htm], by rw [← Category.assoc, htn, h]⟩).trans
      (huy _ ⟨by rw [← Category.assoc, htm'], by rw [← Category.assoc, htn']⟩).symm
  have ht : t = t' := by
    refine X.hom_ext_of_factor m (CommAlgCat.hom_ext (AlgHom.ext fun r => hχ ?_))
      (htm.trans htm'.symm)
    have := congrArg (fun f : X.p.obj w ⟶ X.p.obj y => f.hom r) (congrArg X.p.map hy)
    simpa [Functor.map_comp] using this
  rw [← htn', ← ht, htn]

/-- Two points under a point have, when their coproduct is of finite type, a common one under it
whose algebra is a subalgebra of finite type. -/
theorem exists_descended_pair_of_coproduct {a c w : X.obj} (m : a ⟶ w) (n : c ⟶ w)
    (huniv : ∀ {z : X.obj} (f : a ⟶ z) (g : c ⟶ z), ∃! t : w ⟶ z, m ≫ t = f ∧ n ≫ t = g)
    [Algebra.FiniteType k (X.p.obj w)] {y : X.obj} (φ : a ⟶ y) (ψ : c ⟶ y) :
    ∃ (d : X.obj) (χ : d ⟶ y) (g : a ⟶ d) (h : c ⟶ d),
      Algebra.FiniteType k (X.p.obj d) ∧ Function.Injective (X.p.map χ) ∧
        g ≫ χ = φ ∧ h ≫ χ = ψ := by
  obtain ⟨t, ⟨htm, htn⟩, -⟩ := huniv φ ψ
  let π := (X.p.map t).hom.rangeRestrict
  obtain ⟨d, τ, e, hτ⟩ := X.exists_lift_iso w
    (CommAlgCat.ofHom π : X.p.obj w ⟶ CommAlgCat.of k (X.p.map t).hom.range)
  obtain ⟨χ, hχ, hτχ⟩ := X.exists_factor τ t
    (e.inv ≫ CommAlgCat.ofHom (X.p.map t).hom.range.val) (by
      rw [hτ, Category.assoc, Iso.hom_inv_id_assoc]
      exact CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl))
  have : Algebra.FiniteType k (X.p.map t).hom.range :=
    Algebra.FiniteType.of_surjective π (X.p.map t).hom.rangeRestrict_surjective
  refine ⟨d, χ, m ≫ τ, n ≫ τ, Algebra.FiniteType.equiv this (CommAlgCat.algEquivOfIso e), ?_,
    by rw [Category.assoc, hτχ, htm], by rw [Category.assoc, hτχ, htn]⟩
  rw [hχ]
  exact Subtype.val_injective.comp (CommAlgCat.algEquivOfIso e).symm.injective

end DerivedGeometry.ClassicalPrestack

namespace ClassicalLanglands.BunPoint

open DerivedGeometry

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {C : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve C.hom]

/-- Morphisms of bundles over algebras are determined by their composites with one that is
injective on algebras. -/
theorem eq_of_comp_eq
    {a d y : (bunStack C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))).obj}
    (χ : d ⟶ y) (g g' : a ⟶ d)
    (hχ : Function.Injective
      ((bunStack C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))).p.map χ))
    (h : g ≫ χ = g' ≫ χ) : g = g' := by
  obtain ⟨w, m, n, huniv, -⟩ := exists_coproduct a a
  exact (bunStack C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))
    ).eq_of_comp_eq_of_coproduct m n (fun f g => huniv f g) χ hχ g g' h

/-- Two bundles over algebras of finite type under a bundle have a common one under it whose
algebra is a subalgebra of finite type. -/
theorem exists_descended_pair
    {a c y : (bunStack C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))).obj}
    (φ : a ⟶ y) (ψ : c ⟶ y)
    (ha : Algebra.FiniteType k
      ((bunStack C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))).p.obj a))
    (hc : Algebra.FiniteType k
      ((bunStack C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))).p.obj c)) :
    ∃ (d : (bunStack C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))).obj)
      (χ : d ⟶ y) (g : a ⟶ d) (h : c ⟶ d),
      Algebra.FiniteType k
        ((bunStack C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))).p.obj d) ∧
      Function.Injective
        ((bunStack C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))).p.map χ) ∧
      g ≫ χ = φ ∧ h ≫ χ = ψ := by
  obtain ⟨w, m, n, huniv, hft⟩ := exists_coproduct a c
  have : Algebra.FiniteType k a.algebra := ha
  have : Algebra.FiniteType k c.algebra := hc
  have : Algebra.FiniteType k
      ((bunStack C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))).p.obj w) :=
    finiteType_of_productMap hft
  exact (bunStack C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))
    ).exists_descended_pair_of_coproduct m n (fun f g => huniv f g) φ ψ

end ClassicalLanglands.BunPoint

end
