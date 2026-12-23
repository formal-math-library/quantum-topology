/-
The points of the realisation of a semisimplicial space.
-/
import Canon.AlgebraicTopology.SimplicialSpace.GeometricRealization
import Canon.Lemmas.Topology.TopCatCoend

/-!
# The points of the realisation of a semisimplicial space

The realisation of a semisimplicial space consists of the classes of the points of its simplices.

## Main definitions

* `FurtherTheorems.SemisimplicialRealisation.realisation A`: the realisation.
* `FurtherTheorems.SemisimplicialRealisation.point a u`: the class of the point `u` of the simplex `a`.

## Main results

* `FurtherTheorems.SemisimplicialRealisation.isOpen_prod_iff`: the open subsets of the product with a
  locally compact space.
-/

open CategoryTheory Limits Opposite Topology

noncomputable section

namespace FurtherTheorems.SemisimplicialRealisation

variable (A : SemiSimplicialObject TopCat.{0})

/-- The realisation of a semisimplicial space. -/
abbrev realisation : TopCat.{0} :=
  (SimplexCategory.realizationBifunctor.{0} SemiSimplexCategory.toSimplexCategory ⋙
    coendFunctor SemiSimplexCategory TopCat.{0}).obj A

variable {A} {q r : SemiSimplexCategory}

/-- The class of a point of a simplex of a semisimplicial space. -/
def point (a : A.obj (op r)) (u : stdSimplex ℝ (Fin (r.len + 1))) : realisation A :=
  coend.ι ((SimplexCategory.realizationBifunctor.{0} SemiSimplexCategory.toSimplexCategory).obj A) r
    (a, ULift.up u)

/-- The classes of the points of a simplex and of a face agree. -/
theorem point_map (ε : q ⟶ r) (a : A.obj (op r)) (u : stdSimplex ℝ (Fin (q.len + 1))) :
    point (A.map ε.op a) u = point a (stdSimplex.map (SemiSimplexCategory.homEquiv ε) u) :=
  ConcreteCategory.congr_hom (coend.condition ((SimplexCategory.realizationBifunctor.{0}
    SemiSimplexCategory.toSimplexCategory).obj A) ε) (a, ULift.up u)

/-- Every point of the realisation is the class of a point of a simplex. -/
theorem exists_point_eq (p : realisation A) :
    ∃ (r : SemiSimplexCategory) (a : A.obj (op r)) (u : stdSimplex ℝ (Fin (r.len + 1))),
      point a u = p := by
  obtain ⟨r, ⟨a, u⟩, h⟩ := TopCat.exists_coend_ι_eq ((SimplexCategory.realizationBifunctor.{0}
    SemiSimplexCategory.toSimplexCategory).obj A) p
  exact ⟨r, a, u.down, h⟩

/-- A function of the points of the simplices that agrees on faces is a function of the classes. -/
theorem eq_of_point_eq {S : Sort*}
    (f : ∀ r : SemiSimplexCategory, A.obj (op r) → stdSimplex ℝ (Fin (r.len + 1)) → S)
    (hf : ∀ {q r} (ε : q ⟶ r) (a : A.obj (op r)) (u : stdSimplex ℝ (Fin (q.len + 1))),
      f q (A.map ε.op a) u = f r a (stdSimplex.map (SemiSimplexCategory.homEquiv ε) u))
    {a : A.obj (op q)} {u : stdSimplex ℝ (Fin (q.len + 1))} {b : A.obj (op r)}
    {v : stdSimplex ℝ (Fin (r.len + 1))} (h : point a u = point b v) : f q a u = f r b v := by
  let g (x : Σ r : SemiSimplexCategory, (((SimplexCategory.realizationBifunctor.{0}
    SemiSimplexCategory.toSimplexCategory).obj A).obj (op r)).obj r) : S := f x.1 x.2.1 x.2.2.down
  have key := (TopCat.coend_ι_eq_iff ((SimplexCategory.realizationBifunctor.{0}
    SemiSimplexCategory.toSimplexCategory).obj A) ⟨q, a, ULift.up u⟩ ⟨r, b, ULift.up v⟩).1 h
  suffices ∀ x y, Relation.EqvGen _ x y → g x = g y from this _ _ key
  intro x y hxy
  induction hxy with
  | rel x y h =>
    obtain ⟨i, x⟩ := x
    obtain ⟨j, y⟩ := y
    obtain ⟨ε, z, h₁, h₂⟩ := h
    have e₁ : x = (A.map (Quiver.Hom.op ε) z.1, z.2) := h₁.symm
    have e₂ : y = (z.1, SimplexCategory.toTop.{0}.map
      (SemiSimplexCategory.toSimplexCategory.map ε) z.2) := h₂.symm
    rw [e₁, e₂]
    exact hf ε z.1 z.2.down
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The class of a point depends continuously on the point and the simplex. -/
theorem continuous_point (r : SemiSimplexCategory) :
    Continuous fun p : A.obj (op r) × stdSimplex ℝ (Fin (r.len + 1)) ↦ point p.1 p.2 :=
  (coend.ι ((SimplexCategory.realizationBifunctor.{0}
    SemiSimplexCategory.toSimplexCategory).obj A) r).hom.continuous.comp
      (continuous_fst.prodMk (continuous_uliftUp.comp continuous_snd))

/-- The classes of points, as a quotient map. -/
theorem isQuotientMap_point : IsQuotientMap
    fun p : Σ r : SemiSimplexCategory, A.obj (op r) × stdSimplex ℝ (Fin (r.len + 1)) ↦
      (point p.2.1 p.2.2 : realisation A) := by
  refine (isQuotientMap_iff _).2 ⟨isCoinducing_iff.2 fun O ↦ ?_, fun p ↦ ?_⟩
  · rw [isOpen_sigma_iff]
    refine Iff.trans (forall_congr' fun r ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩)
      (TopCat.isOpen_coend_iff ((SimplexCategory.realizationBifunctor.{0}
        SemiSimplexCategory.toSimplexCategory).obj A) O).symm
    · exact h.preimage (continuous_fst.prodMk (continuous_uliftDown.comp continuous_snd))
    · exact h.preimage (continuous_fst.prodMk (continuous_uliftUp.comp continuous_snd))
  · obtain ⟨r, a, u, h⟩ := exists_point_eq p
    exact ⟨⟨r, a, u⟩, h⟩

/-- A subset of the realisation is open when it is open in each space of simplices. -/
theorem isOpen_iff {O : Set (realisation A)} : IsOpen O ↔ ∀ r : SemiSimplexCategory,
    IsOpen {p : A.obj (op r) × stdSimplex ℝ (Fin (r.len + 1)) | point p.1 p.2 ∈ O} :=
  isQuotientMap_point.isOpen_preimage.symm.trans isOpen_sigma_iff

/-- A subset of the product of the realisation with a locally compact space is open when it is open
over each space of simplices. -/
theorem isOpen_prod_iff {Y : Type*} [TopologicalSpace Y] [LocallyCompactSpace Y]
    {O : Set (realisation A × Y)} : IsOpen O ↔ ∀ r : SemiSimplexCategory,
      IsOpen {p : (A.obj (op r) × stdSimplex ℝ (Fin (r.len + 1))) × Y |
        (point p.1.1 p.1.2, p.2) ∈ O} := by
  refine ⟨fun h r ↦ h.preimage (((continuous_point r).comp continuous_fst).prodMk continuous_snd),
    fun h ↦ continuous_Prop.1 (isQuotientMap_point.continuous_lift_prod_left
      (g := fun p ↦ p ∈ O) (continuous_Prop.2 ?_))⟩
  exact Homeomorph.sigmaProdDistrib.symm.isOpen_preimage.1 (isOpen_sigma_iff.2 h)

end FurtherTheorems.SemisimplicialRealisation
