import Canon.Lemmas.LanglandsTheory.RepresentationExistence.CanonicalScalars
import Canon.Lemmas.LanglandsTheory.RepresentationSheaf.Components

/-!
# The scalars of a frame that identifies its algebra with the components

Such a frame identifies its algebra with the homology in degree zero of the algebra at the point.

## Main result

* `LanglandsTheory.Frames.bijective_of_isScalars`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry LanglandsStatement

noncomputable section

namespace LanglandsTheory.Frames

variable {k : Type u} [Field k] [Algebra ℚ k] {H : Type u} [CommRing H] [HopfAlgebra k H] {n : ℕ}
  {Y : Prestack k} {η : powerClassifying k H n ⟶ Y.obj} {E : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌}
  {y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌} {M : SemifreeTuple k}

omit [Algebra ℚ k] in
/-- The scalars of a pair at level zero of its tuple are those of the pair. -/
theorem bijective_pairRing {X : SemifreePair k} (h : X.tuple = M) :
    Function.Bijective (pairRing h) := by
  subst h
  exact zeroHomologyMap_constIncl_bijective _

omit [Algebra ℚ k] in
/-- Maps of algebras that agree up to a cast and an isomorphism are bijective together. -/
theorem bijective_comp_cast {A B C D : CommAlgCat.{u} k} {f : A ⟶ B} {g : A ⟶ C} (h : B = C)
    (hg : g = f ≫ eqToHom h) (i : B ≅ D) (hb : Function.Bijective g.hom) :
    Function.Bijective (f ≫ i.hom).hom := by
  subst h
  obtain rfl : g = f := by simpa using hg
  exact (ConcreteCategory.bijective_of_isIso i.hom).comp hb

/-- **A frame that identifies its algebra with the components** identifies it with the homology. -/
theorem bijective_of_isScalars (e : TorsorFrame η y)
    (hM : tupleOf ((Prestack.sectionMap Y E).app _ y) = M)
    {c : e.torsor.base →ₐ[k] ((tensorForms M.alg.1).obj (op ⦋0⦌)).zeroHomology}
    (hc : e.IsScalars hM c) (h : Function.Bijective e.toComponents.hom) : Function.Bijective c := by
  have hp : (Prestack.sheafPair E y).tuple = M :=
    (Prestack.tuple_sheafPair E y).trans ((Prestack.tupleOf_sectionMap E y).symm.trans hM)
  have hb := bijective_comp_cast (piZero_dgPoint y)
    ((toComponents_eq e).trans (Category.assoc _ _ _).symm) (Prestack.sheafPointRing E y) h
  have hs := isScalars_eq e hM hp c hc
  refine ⟨fun r r' hr => hb.1 ((bijective_pairRing hp).1 ((hs r).symm.trans (hr.trans (hs r')))),
    fun x => ?_⟩
  obtain ⟨x, rfl⟩ := (bijective_pairRing hp).2 x
  obtain ⟨r, rfl⟩ := hb.2 x
  exact ⟨r, hs r⟩

end LanglandsTheory.Frames

end
