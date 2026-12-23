import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.CodiscreteDiagrams
import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.RelativeProduct

/-!
# The simplices of `Witt(sVect)`

The simplices of the 4-groupoid `Witt(sVect)` are the diagrams of braided multifusion categories in
the Morita 4-category, with an identification of `sVect` with their Müger centres.

## Main results

* `HigherFusion.WittContext.exists_toCentralCat_iff`: the simplices in the terms of the Morita
  4-category.
-/

universe w u

open CategoryTheory Bicategory TensorCat FurtherNotions.MugerFibre

namespace HigherFusion.WittContext

attribute [local instance] endRightAction endLeftAction

/-- **The simplices of `Witt(sVect)`** are the diagrams of invertible 1-morphisms in the Morita
4-category of braided multifusion categories, with an identification of `sVect` with the Müger
centre of each of these.  Such a diagram is a linear Gray category `D` in which

* each object `i` is a braided multifusion category, that of the endomorphisms of the unit of `i`;
* each 1-morphism `x` from `i` to `j` is a multifusion category `x ⟶ x`, on which these braided
  categories act centrally, and it generates the others, as modules over it;
* the bimodule categories `x ⟶ y` are finite semisimple, with adjoints, and 1-morphisms have duals;
* the composite `x ⊗ y` is the relative Deligne tensor product of the multifusion categories of `x`
  and `y`. -/
theorem exists_toCentralCat_iff {k : Type w} [Field k] {n : ℕ}
    (D : LinearGrayCat.{w, u} k (Fin (n + 1))) (J : D.CentralFunctor (SuperVec k).1) :
    (∃ X : WittContext.{w, u} k n, toCentralCat X = ⟨D, J⟩) ↔
      (∀ i, IsNondegenerateOver k (J.fn i)) ∧ D.HasDuals ∧
      (∀ i j, Nonempty (D.hom i j) ∧ ∀ x y : D.hom i j,
        ((D.hom i j).Generates fun _ : PUnit.{1} => x) ∧ Linear.IsFiniteSemisimple k (x ⟶ y) ∧
          ∀ f : x ⟶ y, HasAdjoints f) ∧
      ∀ i j l (x : D.hom i j) (y : D.hom j l),
        ∃ h, IsRelativeDeligneProduct k (compositeFunctor D x y h) := by
  refine (exists_contextOver_iff (⟨D, J⟩ : CentralCat k _ (SuperVec k).1)).trans ?_
  rw [← isMoritaDiagram_iff]
  constructor
  · rintro ⟨h, h'⟩
    refine ⟨h', fun x => h.hasDuals trivial x, fun i j => ⟨(h.nonempty_iff i j).2 trivial,
      fun x y => ⟨h.generates x, h.isFiniteSemisimple x y, fun f => h.hasAdjoints f⟩⟩,
      fun i j l x y => ?_⟩
    have hm {i j : Fin (n + 1)} (x : D.hom i j) : IsMultifusion k (x ⟶ x) :=
      isMultifusion_end (h.isFiniteSemisimple x x) fun f => h.hasAdjoints f
    have := hm x
    have := hm y
    have := hm (D.tensor x y)
    have := hm (D.unit j)
    exact (isRelativeProduct_iff D x y).1 (h.isRelativeProduct x y)
  · rintro ⟨h', h₂, h, h₃⟩
    refine ⟨⟨fun i j => ⟨fun _ => trivial, fun _ => (h i j).1⟩, fun x => ((h _ _).2 x x).1,
      fun x y => ((h _ _).2 x y).2.1, fun f => ((h _ _).2 _ _).2.2 f, fun _ x => h₂ x,
      fun {i j l} x y => ?_⟩, h'⟩
    have hm {i j : Fin (n + 1)} (x : D.hom i j) : IsMultifusion k (x ⟶ x) :=
      isMultifusion_end ((h i j).2 x x).2.1 ((h i j).2 x x).2.2
    have := hm x
    have := hm y
    have := hm (D.tensor x y)
    have := hm (D.unit j)
    exact (isRelativeProduct_iff D x y).2 (h₃ i j l x y)

end HigherFusion.WittContext
