import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.Composite
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Descent.OrbitSections

/-!
# The 2-morphisms between values of coherent sections over the orbits

The 2-morphisms with coefficients between the values of two 1-morphisms of coherent sections over
the orbits of the parity are a family of functors on super vector spaces over the free model. The
2-morphisms of coherent sections are its invariant elements at the values of the fibre functors.

## Main definitions

* `orbitValue`: the value of a coherent section over the orbits, as a morphism over a fibre functor;
* `coefficientFamily`: the family of functors;
* `toElement`: the 2-morphisms of coherent sections as elements.

## Main results

* `exists_toElement`: an invariant family of elements is a 2-morphism of coherent sections.
-/

universe u

open CategoryTheory MonoidalCategory HigherFusion TensorCat

namespace FurtherProofs.MultifusionClassification

open CoherentSections Cells TwoDiagram

variable {k : Type u} [Field k] {E : Type (u + 1)} [Category.{u} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [SymmetricCategory E] (P : FreeModel k E) (D : P.Obj ⥤ SuperMultifusion k)
    (hD : ∀ p, D.map (P.parity.app p) = SuperMultifusion.parityAction.app (D.obj p))
  [Finite (ConnectedComponents P.Obj)] [Finite (ConnectedComponents (Orbits P.parity))]
  {x y : (orbitSections P D hD).toGrayCat.hom 0 0}

/-- The multiples of a 1-morphism over the model. -/
def multiples (g : x ⟶ y) :
    (SuperVec k).1 ⥤ (upstairs P D hD x ⟶ upstairs P D hD y) :=
  centralAct (superSections P D) (upstairs P D hD y) ⋙
    Bicategory.precomp (upstairs P D hD y) (upstairsHom P D hD g)

/-- The 2-morphisms from the values of a 1-morphism to the multiples of another one. -/
noncomputable def coefficientFamily (f g : x ⟶ y) : P.Obj ⥤ (SuperVec k).1 ⥤ ModuleCat.{u} k :=
  Section.values (D := (centralDiagram (superFamily P D) (faithful_superFamily P D)).hom 0 0)
    (x := upstairs P D hD x) (y := upstairs P D hD y) (upstairsHom P D hD f) (multiples P D hD g)

/-- The 2-morphism of an element. -/
def ofElement {f g : x ⟶ y} {q : P.Obj} {s : (SuperVec k).1}
    (θ : ((coefficientFamily P D hD f g).obj q).obj s) :
    overApp (F := superFamily P D) (faithful_superFamily P D) (upstairsHom P D hD f) q ⟶
      overApp (F := superFamily P D) (faithful_superFamily P D) (upstairsHom P D hD g ≫
        (centralAct (superSections P D) (upstairs P D hD y)).obj s) q := θ

theorem cell_coefficientFamily_map {f g : x ⟶ y} {q : P.Obj} {s s' : (SuperVec k).1} (m : s ⟶ s')
    (θ : ((coefficientFamily P D hD f g).obj q).obj s) :
    cell (ofElement P D hD (((coefficientFamily P D hD f g).obj q).map m θ)) =
      cell (ofElement P D hD θ) *
        left (overApp (F := superFamily P D) (faithful_superFamily P D) (upstairsHom P D hD g) q)
          (cell ((centralAct ((superFamily P D).obj q) (overObj (F := superFamily P D)
            (faithful_superFamily P D) (upstairs P D hD y) q)).map m)) := by
  refine (cell_comp _ _).trans (congrArg (_ * ·) ?_)
  exact (left_cell _ _).symm.trans (congrArg _ (cell_map_centralAct (F := superFamily P D)
    (faithful_superFamily P D) (upstairs P D hD y) m q))

/-- The value of a coherent section over the orbits. -/
def orbitValue (p : P.Obj) : orbitSections P D hD ⟶
    restricted (P.fiber.obj p).functor ((superFamily P D).obj p) :=
  valueOver (orbitFamily P D hD) (faithful_orbitFamily P D hD) ((Orbits.proj P.parity).obj p)

omit [Finite (ConnectedComponents P.Obj)] in
theorem cell_coefficientMap {f g : x ⟶ y} {p : P.Obj} {a : E} {s : (SuperVec k).1}
    (ε : (P.fiber.obj p).functor.obj a ⟶ s)
    (η : f ⟶ g ≫ (centralAct (orbitSections P D hD) y).obj a) :
    cell (coefficientMap (t := (P.fiber.obj p).functor) (Y := (superFamily P D).obj p)
        (orbitValue P D hD p) ε η) =
      cell ((((orbitValue P D hD p).functor.fn 0 0).map x y).map η) *
        left ((((orbitValue P D hD p).functor.fn 0 0).map x y).obj g)
          (cell ((centralAct ((superFamily P D).obj p)
            ((orbitValue P D hD p).functor.obj 0 0 y)).map ε)) := by
  refine (cell_comp _ _).trans (congrArg (_ * ·) ?_)
  refine (cell_comp _ _).trans ((congrArg₂ (· * ·) (cell_eqToHom _) (left_cell _ _).symm).trans ?_)
  refine (one_mul _).trans (congrArg _ ((cell_comp _ _).trans (Eq.trans ?_ (one_mul _))))
  refine congrArg (· * _) ((congrArg cell (centralActIso_hom_app (orbitValue P D hD p) y a)).trans
    ((cell_comp _ _).trans ?_))
  refine (congrArg₂ (· * ·) (cell_eqToHom _) (cell_actRight _ _ _)).trans ((one_mul _).trans ?_)
  exact (congrArg _ (cell_valueOver (orbitFamily P D hD) (faithful_orbitFamily P D hD)
    ((Orbits.proj P.parity).obj p) 0 a)).trans (map_one _)

theorem overApp_orbitMultiple (g : x ⟶ y) (a : E) (q : P.Obj) :
    overApp (F := orbitFamily P D hD) (faithful_orbitFamily P D hD)
        (g ≫ (centralAct (orbitSections P D hD) y).obj a) ((Orbits.proj P.parity).obj q) =
      overApp (F := superFamily P D) (faithful_superFamily P D) (upstairsHom P D hD g ≫
        (centralAct (superSections P D) (upstairs P D hD y)).obj ((P.fiber.obj q).functor.obj a))
          q :=
  (overApp_multiple (F := orbitFamily P D hD) (faithful_orbitFamily P D hD) g a
    ((Orbits.proj P.parity).obj q)).trans (overApp_multiple (F := superFamily P D)
      (faithful_superFamily P D) (upstairsHom P D hD g) ((P.fiber.obj q).functor.obj a) q).symm

/-- The 2-morphisms to a multiple over the orbits, as elements. -/
def toElement {f g : x ⟶ y} {q : P.Obj} {a : E}
    (η : (((orbitValue P D hD q).functor.fn 0 0).map x y).obj f ⟶
      (((orbitValue P D hD q).functor.fn 0 0).map x y).obj
        (g ≫ (centralAct (orbitSections P D hD) y).obj a)) :
    ((coefficientFamily P D hD f g).obj q).obj ((P.fiber.obj q).functor.obj a) :=
  η ≫ eqToHom (overApp_orbitMultiple P D hD g a q)

theorem cell_toElement {f g : x ⟶ y} {q : P.Obj} {a : E}
    (η : (((orbitValue P D hD q).functor.fn 0 0).map x y).obj f ⟶
      (((orbitValue P D hD q).functor.fn 0 0).map x y).obj
        (g ≫ (centralAct (orbitSections P D hD) y).obj a)) :
    cell (ofElement P D hD (toElement P D hD η)) = cell η :=
  (cell_comp _ _).trans ((congrArg (_ * ·) (cell_eqToHom _)).trans (mul_one _))

theorem toElement_bijective (f g : x ⟶ y) (q : P.Obj) (a : E) :
    Function.Bijective (toElement P D hD (f := f) (g := g) (q := q) (a := a)) :=
  (eqToIso (overApp_orbitMultiple P D hD g a q)).homToEquiv.bijective

theorem toElement_map {f g : x ⟶ y} {a b : E}
    (η : f ⟶ g ≫ (centralAct (orbitSections P D hD) y).obj a) (h : a ⟶ b) (q : P.Obj) :
    toElement P D hD ((((orbitValue P D hD q).functor.fn 0 0).map x y).map (η ≫
        Bicategory.whiskerLeft g ((centralAct (orbitSections P D hD) y).map h))) =
      ((coefficientFamily P D hD f g).obj q).map ((P.fiber.obj q).functor.map h)
        (toElement P D hD ((((orbitValue P D hD q).functor.fn 0 0).map x y).map η)) := by
  have h₁ := cell_coefficientFamily_map P D hD ((P.fiber.obj q).functor.map h)
    (toElement P D hD ((((orbitValue P D hD q).functor.fn 0 0).map x y).map η))
  have h₂ := cell_map_centralAct (F := orbitFamily P D hD) (faithful_orbitFamily P D hD) y h
    ((Orbits.proj P.parity).obj q)
  let V := (orbitValue P D hD q).functor.fn 0 0
  refine cell_injective (((cell_toElement P D hD _).trans ?_).trans h₁.symm)
  rw [cell_toElement]
  refine (congrArg cell ((V.map x y).map_comp η _)).trans ((cell_comp _ _).trans
    (congrArg (_ * ·) ?_))
  exact (congrArg (mapFun V) (left_cell g _)).symm.trans
    ((mapFun_left V g ((centralAct (orbitSections P D hD) y).map h)).trans (congrArg (left _) h₂))

theorem toElement_carry {f g : x ⟶ y} {a : E} {q r : P.Obj} (u : q ⟶ r)
    (η : (((orbitValue P D hD q).functor.fn 0 0).map x y).obj f ⟶
      (((orbitValue P D hD q).functor.fn 0 0).map x y).obj
        (g ≫ (centralAct (orbitSections P D hD) y).obj a)) :
    ((coefficientFamily P D hD f g).map u).app _ (((coefficientFamily P D hD f g).obj q).map
        ((P.fiber.map u).iso.hom.app a) (toElement P D hD η)) =
      toElement P D hD (overCarry (F := orbitFamily P D hD) (faithful_orbitFamily P D hD)
        ((Orbits.proj P.parity).map u) f (g ≫ (centralAct (orbitSections P D hD) y).obj a) η) := by
  have h₁ := NatTrans.naturality_apply ((coefficientFamily P D hD f g).map u)
    ((P.fiber.map u).iso.hom.app a) (toElement P D hD η)
  refine h₁.trans (cell_injective ?_)
  refine (cell_coefficientFamily_map P D hD _ _).trans (Eq.trans ?_ (cell_toElement P D hD _).symm)
  exact (cell_orbitCarry P D hD u f g a (cell_toElement P D hD η).symm).symm

theorem exists_toElement {f g : x ⟶ y} {a : E}
    (θ : ∀ q, ((coefficientFamily P D hD f g).obj q).obj ((P.fiber.obj q).functor.obj a))
    (hθ : ∀ {q r : P.Obj} (u : q ⟶ r),
      ((coefficientFamily P D hD f g).map u).app _ (((coefficientFamily P D hD f g).obj q).map
        ((P.fiber.map u).iso.hom.app a) (θ q)) = θ r) :
    ∃ η : f ⟶ g ≫ (centralAct (orbitSections P D hD) y).obj a, ∀ q,
      toElement P D hD ((((orbitValue P D hD q).functor.fn 0 0).map x y).map η) = θ q := by
  choose η hη using fun q => (toElement_bijective P D hD f g q a).2 (θ q)
  obtain ⟨κ, hκ⟩ := exists_map_eq (F := orbitFamily P D hD) (faithful_orbitFamily P D hD)
    (f := f) (f' := g ≫ (centralAct (orbitSections P D hD) y).obj a) (fun q => η q.as)
      fun {q r} u => by
        obtain ⟨u, rfl⟩ := (Orbits.proj P.parity).map_surjective (X := q.as) (Y := r.as) u
        refine (toElement_bijective P D hD f g r.as a).1 ?_
        refine (toElement_carry P D hD u _).symm.trans ?_
        rw [hη, hη, hθ]
  exact ⟨κ, fun q => (congrArg (toElement P D hD) (hκ _)).trans (hη q)⟩

theorem exists_coefficientMap_eq (f g : x ⟶ y) (p : P.Obj) (s : (SuperVec k).1) :
    ∃ T : ((coefficientFamily P D hD f g).obj p).obj s →
      ((((orbitValue P D hD p).functor.fn 0 0).map x y).obj f ⟶
        (((orbitValue P D hD p).functor.fn 0 0).map x y).obj g ≫
          (centralAct ((superFamily P D).obj p) ((orbitValue P D hD p).functor.obj 0 0 y)).obj s),
      Function.Bijective T ∧ ∀ (a : E) (ε : (P.fiber.obj p).functor.obj a ⟶ s)
        (η : f ⟶ g ≫ (centralAct (orbitSections P D hD) y).obj a),
        coefficientMap (t := (P.fiber.obj p).functor) (Y := (superFamily P D).obj p)
          (orbitValue P D hD p) ε η = T (((coefficientFamily P D hD f g).obj p).map ε
            (toElement P D hD ((((orbitValue P D hD p).functor.fn 0 0).map x y).map η))) := by
  have h := overApp_multiple (F := superFamily P D) (faithful_superFamily P D)
    (upstairsHom P D hD g) s p
  refine ⟨fun θ => ofElement P D hD θ ≫ eqToHom h, (eqToIso h).homToEquiv.bijective,
    fun a ε η => cell_injective ?_⟩
  refine (cell_coefficientMap P D hD ε η).trans (Eq.symm ?_)
  refine (cell_comp _ _).trans ((congrArg (_ * ·) (cell_eqToHom _)).trans ((mul_one _).trans ?_))
  refine (cell_coefficientFamily_map P D hD ε _).trans ?_
  exact congrArg (· * _) (cell_toElement P D hD _)

end FurtherProofs.MultifusionClassification
