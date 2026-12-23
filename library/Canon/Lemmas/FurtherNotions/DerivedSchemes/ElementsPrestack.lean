import Canon.DerivedGeometry.Prestack
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.DiscretePoints
import Canon.Lemmas.InfinityCat.ElementsOverCone

/-!
# The prestack of a functor on the components of animated algebras

A functor `F` from commutative algebras to sets gives the prestack with points `F(π₀ A)` over `A`.
A point has an element, edges map elements as `F` does, and every element over an algebra is that
of one point over it.

## Main definitions and results

* `FurtherNotions.elementsPrestack F`, with `FurtherNotions.elementAt`.
* `FurtherNotions.classicalPoint b`: the point with element `b` over a discrete animated algebra.
* `FurtherNotions.exists_edge_classicalPoint`, `FurtherNotions.exists_edge_classicalPoint_map`: edges to
  these points realise all maps of algebras.
-/

universe u

open CategoryTheory Simplicial Opposite Limits SSet InfinityCat

noncomputable section

namespace FurtherNotions

open DerivedGeometry

variable {k : Type u} [CommRing k] (F : CommAlgCat.{u} k ⥤ Type (u + 1))

/-- The prestack whose points over an animated algebra are the elements of `F` over its
components. -/
abbrev elementsPrestack : Prestack k :=
  ⟨nerveElements (animatedAlgebras.piZero k) F, leftFibrations_elementsOver _ F⟩

variable {F}

/-- The element of `F` given by a point. -/
def elementAt (x : (elementsPrestack F).points _⦋0⦌) :
    F.obj (pointRing (animatedAlgebras.piZero k) (elementsPrestack F).proj x) :=
  (exists_eq_elementsOverVertex (animatedAlgebras.piZero k) F x rfl).choose

/-- A point is given by its element. -/
theorem eq_elementsOverVertex (x : (elementsPrestack F).points _⦋0⦌) :
    x = elementsOverVertex (animatedAlgebras.piZero k) F ((elementsPrestack F).proj.app _ x)
      (elementAt x) :=
  (exists_eq_elementsOverVertex (animatedAlgebras.piZero k) F x rfl).choose_spec

/-- An edge takes the element of its source to that of its target. -/
theorem map_elementAt {x y : (elementsPrestack F).points _⦋0⦌} (e : Edge x y) :
    F.map (pointMap (animatedAlgebras.piZero k) (elementsPrestack F).proj e) (elementAt x) =
      elementAt y :=
  map_eq_of_elementsOver_edge (animatedAlgebras.piZero k) F (e.map (elementsPrestack F).proj)
    e.edge rfl ((vertexOf_zero_one _).trans (e.src_eq.trans (eq_elementsOverVertex x)))
    ((vertexOf_edge_one _).trans (e.tgt_eq.trans (eq_elementsOverVertex y)))

/-- A point over a given animated algebra is the one of an element exactly when that is its
element. -/
theorem eq_elementsOverVertex_iff {x : (elementsPrestack F).points _⦋0⦌}
    {s : (animatedAlgebras k) _⦋0⦌} (hx : (elementsPrestack F).proj.app _ x = s)
    (a : F.obj (pointRing (animatedAlgebras.piZero k) (𝟙 _) s)) :
    x = elementsOverVertex (animatedAlgebras.piZero k) F s a ↔
      F.map (eqToHom (congrArg (fun a ↦ pointRing (animatedAlgebras.piZero k) (𝟙 _) a) hx))
        (elementAt x) = a := by
  subst hx
  have hid : F.map (eqToHom (congrArg (fun a ↦ pointRing (animatedAlgebras.piZero k) (𝟙 _) a)
      (Eq.refl ((elementsPrestack F).proj.app _ x)))) (elementAt x) = elementAt x :=
    Functor.map_id_apply F (pointRing (animatedAlgebras.piZero k)
      (elementsPrestack F).proj x) (elementAt x)
  refine ⟨fun h ↦ hid.trans ?_, fun h ↦ (eq_elementsOverVertex x).trans (congrArg
    (elementsOverVertex (animatedAlgebras.piZero k) F _) (hid.symm.trans h))⟩
  exact elementsOverVertex_injective (animatedAlgebras.piZero k) F
    ((elementsPrestack F).proj.app _ x) ((eq_elementsOverVertex x).symm.trans h)

/-- The element of a point over the discrete animated algebra of an algebra. -/
def value (x : DiscretePoint (elementsPrestack F).proj) : F.obj x.R :=
  F.map x.ringIso.hom (elementAt x.pt)

/-- The point with a given element over a discrete animated algebra. -/
def classicalPoint {R : CommAlgCat.{u} k} (b : F.obj R) :
    DiscretePoint (elementsPrestack F).proj where
  pt := elementsOverVertex (animatedAlgebras.piZero k) F (discreteVertex R)
    (F.map (discreteRingIso R).inv b)
  R := R
  over := hom_elementsOverVertex _ _ _ _

/-- A point over a discrete animated algebra is the one of its element. -/
theorem eq_classicalPoint_iff {x : (elementsPrestack F).points _⦋0⦌} {R : CommAlgCat.{u} k}
    (hx : (elementsPrestack F).proj.app _ x = discreteVertex R) (b : F.obj R) :
    x = (classicalPoint b).pt ↔ value ⟨x, R, hx⟩ = b := by
  have hb : F.map (discreteRingIso R).hom (F.map (discreteRingIso R).inv b) = b := by
    rw [← Functor.map_comp_apply, Iso.inv_hom_id, Functor.map_id_apply]
  have hv : value ⟨x, R, hx⟩ = F.map (discreteRingIso R).hom (F.map (eqToHom (congrArg
      (fun a ↦ pointRing (animatedAlgebras.piZero k) (𝟙 _) a) hx)) (elementAt x)) :=
    Functor.map_comp_apply F (eqToHom (congrArg
      (fun a ↦ pointRing (animatedAlgebras.piZero k) (𝟙 _) a) hx)) (discreteRingIso R).hom
        (elementAt x)
  refine (eq_elementsOverVertex_iff hx _).trans ⟨fun h ↦ hv.trans ((congrArg _ h).trans hb),
    fun h ↦ ?_⟩
  exact (F.mapIso (discreteRingIso R)).toEquiv.injective (hv.symm.trans (h.trans hb.symm))

theorem value_classicalPoint {R : CommAlgCat.{u} k} (b : F.obj R) : value (classicalPoint b) = b :=
  (eq_classicalPoint_iff (classicalPoint b).over b).1 rfl

/-- The element at the end of an edge. -/
theorem map_elementAt_value {x : (elementsPrestack F).points _⦋0⦌}
    {y : DiscretePoint (elementsPrestack F).proj} (e : Edge x y.pt) :
    F.map (pointMap (animatedAlgebras.piZero k) (elementsPrestack F).proj e ≫ y.ringIso.hom)
      (elementAt x) = value y := by
  rw [Functor.map_comp_apply, map_elementAt]
  rfl

/-- Every map from the algebra of a point to an algebra is that of an edge. -/
theorem exists_edge_classicalPoint (x : (elementsPrestack F).points _⦋0⦌) {R : CommAlgCat.{u} k}
    (φ : pointRing (animatedAlgebras.piZero k) (elementsPrestack F).proj x ⟶ R) :
    ∃ e : Edge x (classicalPoint (F.map φ (elementAt x))).pt,
      pointMap (animatedAlgebras.piZero k) (elementsPrestack F).proj e ≫
        (DiscretePoint.ringIso (classicalPoint (F.map φ (elementAt x)))).hom = φ := by
  obtain ⟨z, hz, e, he⟩ := exists_edge_discretePoint (elementsPrestack F).property x φ
  obtain rfl : z = (classicalPoint (F.map φ (elementAt x))).pt :=
    (eq_classicalPoint_iff hz _).2 (by
      rw [value, ← map_elementAt e, ← Functor.map_comp_apply, he])
  exact ⟨e, he⟩

/-- The image of an element under a map of algebras is at the end of an edge over that map. -/
theorem exists_edge_classicalPoint_map {R S : CommAlgCat.{u} k} (b : F.obj R) (φ : R ⟶ S) :
    ∃ e : Edge (classicalPoint b).pt (classicalPoint (F.map φ b)).pt,
      pointMap (animatedAlgebras.piZero k) (elementsPrestack F).proj e =
        (classicalPoint b).ringIso.hom ≫ φ ≫ (classicalPoint (F.map φ b)).ringIso.inv := by
  obtain ⟨i, hi, hib⟩ : ∃ i : pointRing (animatedAlgebras.piZero k) (elementsPrestack F).proj
      (classicalPoint b).pt ≅ R, i = (classicalPoint b).ringIso ∧
        F.map i.hom (elementAt (classicalPoint b).pt) = b := ⟨_, rfl, value_classicalPoint b⟩
  have key : ∀ c : F.obj S, F.map (i.hom ≫ φ) (elementAt (classicalPoint b).pt) = c →
      ∃ e : Edge (classicalPoint b).pt (classicalPoint c).pt,
        pointMap (animatedAlgebras.piZero k) (elementsPrestack F).proj e =
          i.hom ≫ φ ≫ (classicalPoint c).ringIso.inv := by
    rintro _ rfl
    obtain ⟨e, he⟩ := exists_edge_classicalPoint (classicalPoint b).pt (i.hom ≫ φ)
    exact ⟨e, ((Iso.eq_comp_inv _).2 he).trans (Category.assoc _ _ _)⟩
  exact hi ▸ key (F.map φ b) ((Functor.map_comp_apply F _ _ _).trans (congrArg _ hib))

end FurtherNotions

end
