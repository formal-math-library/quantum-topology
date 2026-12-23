import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ProductTransport
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ToAnimatedHomology
import Canon.Lemmas.DerivedGeometry.Laft.FormsAlgebras

/-!
# Maps from spheres to filtered unions of dg algebras

Over a `ℚ`-algebra the classes of maps from the `n`-sphere to the space of points of a commutative
dg algebra `B` at one variable are the pairs of a class of degree `0` and one of degree `n` in the
homology of `B`.  So they commute with filtered colimits of dg algebras that are colimits on
elements.

## Main definitions and results

* `FurtherNotions.LocallyFiniteType.pointClasses k n`: the functor of classes of maps from the sphere.
* `FurtherNotions.LocallyFiniteType.familyClass_sphereCycle_eq_iff`: equality of classes.
* `FurtherNotions.LocallyFiniteType.IsElementColimit`: colimits on elements.
* `FurtherNotions.LocallyFiniteType.IsElementColimit.exists_stage_pointClasses`,
  `FurtherNotions.LocallyFiniteType.IsElementColimit.exists_later_pointClasses`: classes of a colimit.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SimplicialCategory SSet InfinityCat
open DerivedGeometry DerivedGeometry.animatedAlgebras CommDGAlgCat
open MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace FurtherNotions.LocallyFiniteType

variable {k : Type u} [CommRing k]

/-- The classes of maps from the `n`-sphere to the space of points at one variable. -/
def pointClasses (k : Type u) [CommRing k] (n : ℕ) : CommDGAlgCat.{u} k ⥤ Type u :=
  toFormsObj k ⋙ formsPoints k ⋙
    (evaluation (PolynomialAlgebraCat k)ᵒᵖ InfinityCat.Kan.{u}).obj (op ⟨1⟩) ⋙
      homotopyClassesFunctor (sphere.{u} n)

variable {B C : CommDGAlgCat.{u} k} {n : ℕ}

/-- The class of a family of cycles on the sphere. -/
def familyClass (x : cycleMaps (sphere.{u} n) B) : (pointClasses k n).obj B :=
  classOf (sphere.{u} n) (pointsOfCycleMaps (a := (⟨1⟩ : PolynomialAlgebraCat k))
    (MvPolynomial.aeval fun _ => x : MvPolynomial (Fin 1) k →ₐ[k] _))

/-- The class after evaluation at the variable. -/
theorem classMap_pointsEval_familyClass (x : cycleMaps (sphere.{u} n) B) :
    classMap (sphere.{u} n) (pointsEval B) (familyClass x) =
      classOf (sphere.{u} n) (CycleMaps.toMap x) :=
  (classMap_classOf _ _ _).trans (congrArg _ (pointsOfCycleMaps_pointsEval x))

/-- Maps of algebras act on the families. -/
theorem pointClasses_map_familyClass (f : B ⟶ C) (x : cycleMaps (sphere.{u} n) B) :
    (pointClasses k n).map f (familyClass x) =
      familyClass (cycleMapsPostcomp (tensorFormsHom f) x) := by
  refine (classMap_classOf _ _ _).trans (congrArg (classOf _) ?_)
  refine (pointsOfCycleMaps_pointsHom _ _).trans (congrArg pointsOfCycleMaps ?_)
  refine MvPolynomial.algHom_ext fun l => ?_
  show cycleMapsPostcomp (tensorFormsHom f)
      (MvPolynomial.aeval (fun _ : Fin 1 => x) (MvPolynomial.X l)) =
    MvPolynomial.aeval (fun _ : Fin 1 => cycleMapsPostcomp (tensorFormsHom f) x)
      (MvPolynomial.X l)
  exact (congrArg _ (MvPolynomial.aeval_X _ l)).trans
    (MvPolynomial.aeval_X (fun _ : Fin 1 => cycleMapsPostcomp (tensorFormsHom f) x) l).symm

/-- Maps in one class stay in one class after a common summand. -/
theorem classOf_toMap_add {K : SSet.{u}} {x y : cycleMaps K B}
    (h : classOf K (CycleMaps.toMap x) = classOf K (CycleMaps.toMap y)) (z : cycleMaps K B) :
    classOf K (CycleMaps.toMap (x + z)) = classOf K (CycleMaps.toMap (y + z)) := by
  have := kanComplex_cycleSpace B
  obtain ⟨H⟩ := nonempty_homotopy_of_classOf_eq h
  refine classOf_eq_of_homotopy K
    ({ h := CycleMaps.toMap (CycleMaps.ofMap H.h +
          CycleMaps.ofMap (fst K Δ[1] ≫ CycleMaps.toMap z))
       h₀ := ?_, h₁ := ?_, rel := ?_ } : SSet.Homotopy _ _)
  · ext d s
    exact congrArg (fun t : (cycleAlgebra B).obj d => t + z.1 d s)
      (ConcreteCategory.congr_hom (NatTrans.congr_app H.h₀ d) s)
  · ext d s
    exact congrArg (fun t : (cycleAlgebra B).obj d => t + z.1 d s)
      (ConcreteCategory.congr_hom (NatTrans.congr_app H.h₁ d) s)
  · ext ⟨⟨m⟩⟩ ⟨⟨x, hx⟩, _⟩
    exact hx.elim

section Rational

variable [Algebra ℚ k]

/-- Every class is that of two cycles. -/
theorem exists_familyClass_sphereCycle_eq (c : (pointClasses k n).obj B) :
    ∃ (a : zeroCycles B) (z : homogeneousCycles B (n : ℤ)), familyClass (sphereCycle a z) = c := by
  obtain ⟨f, hf⟩ := classOf_surjective (sphere.{u} n)
    (classMap (sphere.{u} n) (pointsEval B) c)
  obtain ⟨a, z, ha, hda, hz, hdz, e⟩ := exists_classOf_eq_sphereMap f
  exact ⟨⟨a, ha, hda⟩, ⟨z, hz, hdz⟩, (bijective_classMap_pointsEval _ _).1
    ((classMap_pointsEval_familyClass _).trans (e.symm.trans hf))⟩

/-- **Two classes are equal exactly when their cycles differ by boundaries.** -/
theorem familyClass_sphereCycle_eq_iff (a a' : zeroCycles B)
    (z z' : homogeneousCycles B (n : ℤ)) :
    familyClass (sphereCycle a z) = familyClass (sphereCycle a' z') ↔
      a.1 - a'.1 ∈ homogeneousBoundaries B 0 ∧ z.1 - z'.1 ∈ homogeneousBoundaries B (n : ℤ) := by
  have key : familyClass (sphereCycle a z) = familyClass (sphereCycle a' z') ↔
      classOf (sphere.{u} n) (CycleMaps.toMap (sphereCycle a z)) =
        classOf (sphere.{u} n) (CycleMaps.toMap (sphereCycle a' z')) := by
    rw [← classMap_pointsEval_familyClass, ← classMap_pointsEval_familyClass]
    exact (bijective_classMap_pointsEval (sphere.{u} n) B).1.eq_iff.symm
  rw [key]
  refine ⟨fun h => ?_, fun ⟨⟨b, hb, e⟩, ⟨b', hb', e'⟩⟩ => ?_⟩
  · have h' := classOf_toMap_add h (sphereCycle (-a') (-z'))
    rw [← sphereCycle_add, ← sphereCycle_add, ← sub_eq_add_neg, ← sub_eq_add_neg, add_neg_cancel,
      add_neg_cancel] at h'
    obtain ⟨⟨b, hb, e⟩, b', hb', e'⟩ := exists_primitives_of_sphereMap (a - a').2.1 (a - a').2.2
      (z - z').2.1 (z - z').2.2 h'
    exact ⟨⟨b, by simpa using hb, e⟩, b', hb', e'⟩
  · let w := constForms B (op ⦋n + 1⦌) b +
      formTerm B (n + 1) b' (PolynomialForm.relativeLift k n)
    have hw : w ∈ (formsAlg B (op ⦋n + 1⦌)).deg 1 := by
      refine add_mem (constForms_mem (by simpa using hb)) ?_
      have := formTerm_mem B hb' (PolynomialForm.relativeLift_mem k n)
      rwa [show ((n : ℤ) + 1 + -(n : ℤ)) = 1 by omega] at this
    refine (classOf_eq_of_faces _ _ hw fun j => ?_).symm
    refine (val_sphereCycle_face a z j).trans ?_
    refine Eq.trans ?_ (congrArg (· + _) (val_sphereCycle_face a' z' j).symm)
    rw [map_add, formsAlgMap_constForms, formsAlgMap_δ_formTerm, map_add, d_constForms,
      d_formTerm, e, e', show constForms B (op ⦋n⦌) (a.1 - a'.1) =
        constForms B (op ⦋n⦌) a.1 - constForms B (op ⦋n⦌) a'.1 from
          map_sub (CommDGAlgCat.tensorLeftHom B _).toAlgHom a.1 a'.1]
    have hz : ∀ v, formTerm B n (z.1 - z'.1) v + formTerm B n z'.1 v = formTerm B n z.1 v :=
      fun v => by rw [← formTerm_add, sub_add_cancel]
    by_cases hj : j = 0
    · subst hj
      rw [if_pos rfl, PolynomialForm.pullback_zero_relativeLift, PolynomialForm.d_relativeClass,
        formTerm_zero, ← hz]
      abel
    · rw [if_neg hj, PolynomialForm.pullback_relativeLift_of_ne k hj, map_zero, formTerm_zero,
        formTerm_zero, formTerm_zero, formTerm_zero]
      abel

end Rational

section Colimit

variable {J : Type u} [SmallCategory J] {D : J ⥤ CommDGAlgCat.{u} k}

/-- The map of carriers of a leg of a cocone. -/
def legMap (d : Cocone D) (j : J) : (D.obj j).obj.carrier →ₐ[k] d.pt.obj.carrier :=
  (show D.obj j ⟶ d.pt from d.ι.app j).hom.toAlgHom

/-- Legs commute with the maps of the diagram. -/
theorem legMap_map (d : Cocone D) {j l : J} (f : j ⟶ l) (y : (D.obj j).obj.carrier) :
    legMap d l ((D.map f).hom.toAlgHom y) = legMap d j y :=
  congrArg (fun g : D.obj j ⟶ d.pt => g.hom.toAlgHom y) (d.w f)

/-- Legs commute with the differentials. -/
theorem legMap_d (d : Cocone D) (j : J) (y : (D.obj j).obj.carrier) :
    legMap d j ((D.obj j).obj.d y) = d.pt.obj.d (legMap d j y) :=
  (show D.obj j ⟶ d.pt from d.ι.app j).hom.map_d y

/-- A cocone of dg algebras is a colimit on elements: every element comes from a stage, and
elements of a stage that vanish at the end vanish at a later stage. -/
structure IsElementColimit (d : Cocone D) : Prop where
  /-- Every element comes from a stage. -/
  exists_stage : ∀ x, ∃ (j : J) (y : (D.obj j).obj.carrier), legMap d j y = x
  /-- An element that vanishes at the end vanishes at a later stage. -/
  exists_later : ∀ {j : J} (y : (D.obj j).obj.carrier), legMap d j y = 0 →
    ∃ (l : J) (f : j ⟶ l), (D.map f).hom.toAlgHom y = 0

namespace IsElementColimit

variable {d : Cocone D} (hd : IsElementColimit d)

include hd

/-- A homogeneous element comes from one of its degree. -/
theorem exists_stage_mem {q : ℤ} {x : d.pt.obj.carrier} (hx : x ∈ d.pt.obj.deg q) :
    ∃ (j : J) (y : (D.obj j).obj.carrier), y ∈ (D.obj j).obj.deg q ∧ legMap d j y = x := by
  obtain ⟨j, y, rfl⟩ := hd.exists_stage x
  refine ⟨j, (DirectSum.decompose (D.obj j).obj.deg y q : (D.obj j).obj.carrier),
    Subtype.prop _, ?_⟩
  exact (CommDGAlgCat.map_decompose (show D.obj j ⟶ d.pt from d.ι.app j) y q).trans
    (DirectSum.decompose_of_mem_same _ hx)

/-- A cycle comes from a cycle. -/
theorem exists_stage_cycle {q : ℤ} {x : d.pt.obj.carrier} (hx : x ∈ homogeneousCycles d.pt q) :
    ∃ (j : J) (y : (D.obj j).obj.carrier), y ∈ homogeneousCycles (D.obj j) q ∧
      legMap d j y = x := by
  obtain ⟨j, y, hy, rfl⟩ := hd.exists_stage_mem hx.1
  obtain ⟨l, f, hf⟩ := hd.exists_later ((D.obj j).obj.d y) ((legMap_d d j y).trans hx.2)
  exact ⟨l, (D.map f).hom.toAlgHom y, ⟨(D.map f).hom.map_mem hy, ((D.map f).hom.map_d y).symm.trans
    hf⟩, legMap_map d f y⟩

/-- An element that bounds at the end bounds at a later stage. -/
theorem exists_later_boundary [IsFilteredOrEmpty J] {q : ℤ} {j : J} {y : (D.obj j).obj.carrier}
    (hy : legMap d j y ∈ homogeneousBoundaries d.pt q) :
    ∃ (l : J) (f : j ⟶ l), (D.map f).hom.toAlgHom y ∈ homogeneousBoundaries (D.obj l) q := by
  obtain ⟨b, hb, e⟩ := hy
  obtain ⟨l, z, hz, rfl⟩ := hd.exists_stage_mem hb
  let g := IsFiltered.leftToMax j l
  let g' := IsFiltered.rightToMax j l
  obtain ⟨m, f, hf⟩ := hd.exists_later ((D.map g).hom.toAlgHom y -
    (D.obj _).obj.d ((D.map g').hom.toAlgHom z)) (by
      rw [map_sub, legMap_map, legMap_d, legMap_map, e, sub_self])
  refine ⟨m, g ≫ f, (D.map f).hom.toAlgHom ((D.map g').hom.toAlgHom z),
    (D.map f).hom.map_mem ((D.map g').hom.map_mem hz), ?_⟩
  rw [← (D.map f).hom.map_d, D.map_comp]
  rw [map_sub, sub_eq_zero] at hf
  exact hf.symm

/-- Classes of maps from spheres come from a stage. -/
theorem exists_stage_pointClasses [Algebra ℚ k] [IsFilteredOrEmpty J]
    (c : (pointClasses k n).obj d.pt) : ∃ (j : J) (c' : (pointClasses k n).obj (D.obj j)),
      (pointClasses k n).map (d.ι.app j) c' = c := by
  obtain ⟨a, z, rfl⟩ := exists_familyClass_sphereCycle_eq c
  obtain ⟨j, a', ha', ha⟩ := hd.exists_stage_cycle (q := 0) a.2
  obtain ⟨l, z', hz', hz⟩ := hd.exists_stage_cycle z.2
  let f := IsFiltered.leftToMax j l
  let g := IsFiltered.rightToMax j l
  refine ⟨_, familyClass (sphereCycle (zeroCyclesMap (D.map f) ⟨a', ha'⟩)
    ⟨(D.map g).hom.toAlgHom z', map_mem_cycles (D.map g) hz'⟩), ?_⟩
  refine (pointClasses_map_familyClass (C := d.pt) (d.ι.app _) _).trans (congrArg familyClass
    ((cycleMapsPostcomp_sphereCycle (T := d.pt) (d.ι.app _) _ _).trans ?_))
  exact congrArg₂ sphereCycle (Subtype.ext ((legMap_map d f a').trans ha))
    (Subtype.ext ((legMap_map d g z').trans hz))

/-- Classes of maps from spheres that agree at the end agree at a later stage. -/
theorem exists_later_pointClasses [Algebra ℚ k] [IsFilteredOrEmpty J] {j : J}
    (c c' : (pointClasses k n).obj (D.obj j))
    (h : (pointClasses k n).map (d.ι.app j) c = (pointClasses k n).map (d.ι.app j) c') :
    ∃ (l : J) (f : j ⟶ l), (pointClasses k n).map (D.map f) c =
      (pointClasses k n).map (D.map f) c' := by
  obtain ⟨a, z, rfl⟩ := exists_familyClass_sphereCycle_eq c
  obtain ⟨a', z', rfl⟩ := exists_familyClass_sphereCycle_eq c'
  have key : ∀ {E : CommDGAlgCat.{u} k} (g : D.obj j ⟶ E),
      (pointClasses k n).map g (familyClass (sphereCycle a z)) =
          (pointClasses k n).map g (familyClass (sphereCycle a' z')) ↔
        g.hom.toAlgHom (a.1 - a'.1) ∈ homogeneousBoundaries E 0 ∧
          g.hom.toAlgHom (z.1 - z'.1) ∈ homogeneousBoundaries E (n : ℤ) := fun g => by
    rw [pointClasses_map_familyClass, pointClasses_map_familyClass, cycleMapsPostcomp_sphereCycle,
      cycleMapsPostcomp_sphereCycle, familyClass_sphereCycle_eq_iff, map_sub, map_sub]
    rfl
  obtain ⟨h₀, h₁⟩ := (key (E := d.pt) (d.ι.app j)).1 h
  obtain ⟨l, f, hf⟩ := hd.exists_later_boundary h₀
  obtain ⟨l', f', hf'⟩ := hd.exists_later_boundary h₁
  obtain ⟨m, g, g', hg⟩ := IsFiltered.span f f'
  have push : ∀ {i i' : J} (t : i ⟶ i') {q : ℤ} {y : (D.obj i).obj.carrier},
      y ∈ homogeneousBoundaries (D.obj i) q →
        (D.map t).hom.toAlgHom y ∈ homogeneousBoundaries (D.obj i') q := by
    rintro i i' t q _ ⟨b, hb, rfl⟩
    exact ⟨_, (D.map t).hom.map_mem hb, ((D.map t).hom.map_d b).symm⟩
  refine ⟨m, f ≫ g, (key _).2 ⟨?_, ?_⟩⟩
  · rw [D.map_comp]
    exact push g hf
  · rw [hg, D.map_comp]
    exact push g' hf'

end IsElementColimit

end Colimit

end FurtherNotions.LocallyFiniteType
