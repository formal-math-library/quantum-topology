/-
Hilbert representations of the affine Temperley–Lieb category are its star functors.
-/
import Canon.Analysis.InnerProductSpace.Hil
import Canon.Lemmas.PlanarAlgebra.Annular.Winding.Laws
import Canon.FurtherNotions.AffineHilbertRep

/-!
# The affine Temperley–Lieb category and its star functors

The shaded affine Temperley–Lieb category at the loop value `δ` has the shaded boundary circles as
objects.  Its morphisms are the combinations of shaded diagrams, up to isotopies that fix both
circles.  A Hilbert representation is the same as a linear functor from this category to Hilbert
spaces that takes the reflection of diagrams to adjoints.

## Main results

* `FurtherNotions.AffineCategory`: the category.
* `FurtherNotions.AffineHilbertRep.exists_toFunctor_eq_iff`,
  `FurtherNotions.AffineHilbertRep.toFunctor_injective`: the representations are the star functors.
-/

universe u

noncomputable section

namespace FurtherNotions

open AnnularTL CategoryTheory Finsupp
open scoped ComplexConjugate

/-- An object of the shaded affine Temperley–Lieb category at the loop value `δ`. -/
structure AffineCategory (δ : ℝ) where
  /-- The boundary circle. -/
  circle : ShadedObj

namespace AffineCategory

variable {δ : ℝ} {x y z : ShadedObj}

/-- The composite of two diagrams, each erased circle counting `δ`. -/
def glue (δ : ℝ) (D : ShadedDiagram x y) (E : ShadedDiagram y z) : ShadedDiagram x z →₀ ℂ :=
  single ⟨E.1.comp D.1, E.2.comp D.2⟩ ((δ : ℂ) ^ E.1.circles D.1)

/-- The composite of two combinations of diagrams. -/
def comp (δ : ℝ) :
    (ShadedDiagram x y →₀ ℂ) →ₗ[ℂ] (ShadedDiagram y z →₀ ℂ) →ₗ[ℂ] (ShadedDiagram x z →₀ ℂ) :=
  linearCombination ℂ fun D => linearCombination ℂ fun E => glue δ D E

/-- The composite of two multiples of diagrams. -/
theorem comp_single (D : ShadedDiagram x y) (E : ShadedDiagram y z) (a b : ℂ) :
    comp δ (single D a) (single E b) = a • b • glue δ D E := by
  simp [comp]

/-- The shaded affine Temperley–Lieb category. -/
instance : Category (AffineCategory δ) where
  Hom x y := ShadedDiagram x.circle y.circle →₀ ℂ
  id x := single ⟨Diagram.id x.circle.size, Diagram.isShaded_id x.circle⟩ 1
  comp f g := comp δ f g
  id_comp f := by
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, hf, hg]
    | single D a => simp [comp_single, glue, Diagram.comp_id, Diagram.circles_id_right]
  comp_id f := by
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, LinearMap.add_apply, hf, hg]
    | single D a => simp [comp_single, glue, Diagram.id_comp, Diagram.circles_id_left]
  assoc f g h := by
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f f' hf hf' => simp only [map_add, LinearMap.add_apply, hf, hf']
    | single D a =>
      induction g using Finsupp.induction_linear with
      | zero => simp
      | add g g' hg hg' => simp only [map_add, LinearMap.add_apply, hg, hg']
      | single E b =>
        induction h using Finsupp.induction_linear with
        | zero => simp
        | add h h' hh hh' => simp only [map_add, hh, hh']
        | single F c =>
          simp only [comp_single, glue, smul_single, smul_eq_mul]
          refine congrArg₂ single (Subtype.ext (Diagram.comp_assoc F.1 E.1 D.1).symm) ?_
          have h := congrArg (fun n : ℕ => (δ : ℂ) ^ n) (Diagram.circles_assoc F.1 E.1 D.1)
          simp only [pow_add] at h
          linear_combination (a * b * c) * h

/-- The reflection of a combination of diagrams, with conjugate coefficients. -/
def reflect (f : ShadedDiagram x y →₀ ℂ) : ShadedDiagram y x →₀ ℂ :=
  mapDomain (fun D => ⟨D.1.adjoint, D.2.adjoint⟩) (mapRange conj (map_zero _) f)

/-- The reflection of a multiple of a diagram. -/
theorem reflect_single (D : ShadedDiagram x y) (a : ℂ) :
    reflect (single D a) = single ⟨D.1.adjoint, D.2.adjoint⟩ (conj a) := by
  simp [reflect]

/-- Reflection is additive. -/
theorem reflect_add (f g : ShadedDiagram x y →₀ ℂ) : reflect (f + g) = reflect f + reflect g := by
  rw [reflect, mapRange_add (map_add conj), mapDomain_add, reflect, reflect]

/-- A diagram as a morphism. -/
def diagram (δ : ℝ) (D : ShadedDiagram x y) :
    (⟨x⟩ : AffineCategory δ) ⟶ (⟨y⟩ : AffineCategory δ) :=
  (single D 1 : ShadedDiagram x y →₀ ℂ)

end AffineCategory

namespace AffineHilbertRep

variable {δ : ℝ}

/-- The operator of a combination of diagrams. -/
def operator (V : AffineHilbertRep.{u} δ) (x y : ShadedObj) :
    (ShadedDiagram x y →₀ ℂ) →ₗ[ℂ] (V.space x →L[ℂ] V.space y) :=
  linearCombination ℂ fun D => V.map D

/-- The operator of a multiple of a diagram. -/
theorem operator_single (V : AffineHilbertRep.{u} δ) {x y : ShadedObj} (D : ShadedDiagram x y)
    (a : ℂ) : V.operator x y (single D a) = a • V.map D :=
  linearCombination_single ℂ a D

/-- The linear functor of a Hilbert representation. -/
def toFunctor (V : AffineHilbertRep.{u} δ) : AffineCategory δ ⥤ Hil.{u} where
  obj x := ⟨V.space x.circle⟩
  map {x y} f := V.operator x.circle y.circle f
  map_id x := (V.operator_single _ 1).trans ((one_smul ℂ _).trans (V.map_id x.circle))
  map_comp {x y z} f g := by
    change V.operator x.circle z.circle (AffineCategory.comp δ f g) =
      (V.operator y.circle z.circle g).comp (V.operator x.circle y.circle f)
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f f' hf hf' =>
      rw [map_add, LinearMap.add_apply, map_add, hf, hf', map_add, ContinuousLinearMap.comp_add]
    | single D a =>
      induction g using Finsupp.induction_linear with
      | zero => simp
      | add g g' hg hg' => rw [map_add, map_add, hg, hg', map_add, ContinuousLinearMap.add_comp]
      | single E b =>
        rw [AffineCategory.comp_single, map_smul, map_smul, AffineCategory.glue, operator_single,
          operator_single, operator_single, ContinuousLinearMap.smul_comp,
          ContinuousLinearMap.comp_smul, V.map_comp, smul_comm a b]

/-- A functor from the affine category to Hilbert spaces is a star functor if it is linear and takes
reflections to adjoints. -/
def IsStarFunctor (F : AffineCategory δ ⥤ Hil.{u}) : Prop :=
  ∀ x y : AffineCategory δ,
    (∃ L : (ShadedDiagram x.circle y.circle →₀ ℂ) →ₗ[ℂ] (F.obj x →L[ℂ] F.obj y),
      ∀ f : x ⟶ y, F.map f = L f) ∧
    ∀ (f : x ⟶ y) (v : F.obj x) (w : F.obj y),
      inner ℂ (F.map f v) w = inner ℂ v (F.map (AffineCategory.reflect f) w)

/-- The Hilbert representation of a star functor. -/
def ofFunctor (F : AffineCategory δ ⥤ Hil.{u}) (hF : IsStarFunctor F) : AffineHilbertRep.{u} δ where
  space x := F.obj ⟨x⟩
  map D := F.map (AffineCategory.diagram δ D)
  map_id x := F.map_id ⟨x⟩
  map_comp {x y z} E D := by
    obtain ⟨L, hL⟩ := (hF ⟨x⟩ ⟨z⟩).1
    refine (F.map_comp (AffineCategory.diagram δ D) (AffineCategory.diagram δ E)).symm.trans ?_
    rw [hL, hL]
    refine Eq.trans ?_ (L.map_smul _ _)
    refine congrArg L ((AffineCategory.comp_single D E 1 1).trans ?_)
    simp [AffineCategory.glue, AffineCategory.diagram]
  inner_map {x y} D v w := by
    refine ((hF ⟨x⟩ ⟨y⟩).2 (AffineCategory.diagram δ D) v w).trans ?_
    rw [AffineCategory.diagram, AffineCategory.reflect_single, map_one]
    rfl

/-- The functor of a Hilbert representation gives it back. -/
theorem ofFunctor_toFunctor (V : AffineHilbertRep.{u} δ) (h : IsStarFunctor V.toFunctor) :
    ofFunctor V.toFunctor h = V := by
  have hV : ∀ {x y : ShadedObj} (D : ShadedDiagram x y),
      V.toFunctor.map (AffineCategory.diagram δ D) = V.map D := fun D =>
    (V.operator_single D 1).trans (one_smul ℂ _)
  obtain ⟨S, m, _, _, _⟩ := V
  simp only [ofFunctor]
  congr
  funext x y D
  exact hV D

/-- The reflected combination acts as the adjoint. -/
theorem inner_operator (V : AffineHilbertRep.{u} δ) {x y : ShadedObj} (f : ShadedDiagram x y →₀ ℂ)
    (v : V.space x) (w : V.space y) :
    inner ℂ (V.operator x y f v) w = inner ℂ v (V.operator y x (AffineCategory.reflect f) w) := by
  induction f using Finsupp.induction_linear with
  | zero => simp [AffineCategory.reflect]
  | add f g hf hg =>
    rw [AffineCategory.reflect_add, map_add, map_add, _root_.add_apply, _root_.add_apply,
      inner_add_left, inner_add_right, hf, hg]
  | single D a =>
    rw [AffineCategory.reflect_single, operator_single, operator_single, _root_.smul_apply,
      _root_.smul_apply, inner_smul_left, inner_smul_right, V.inner_map]

/-- The functor of a Hilbert representation is a star functor. -/
theorem isStarFunctor_toFunctor (V : AffineHilbertRep.{u} δ) : IsStarFunctor V.toFunctor :=
  fun x y => ⟨⟨V.operator x.circle y.circle, fun _ => rfl⟩, V.inner_operator⟩

/-- **Hilbert representations are star functors.** -/
theorem exists_toFunctor_eq_iff (F : AffineCategory δ ⥤ Hil.{u}) :
    (∃ V : AffineHilbertRep.{u} δ, V.toFunctor = F) ↔ IsStarFunctor F := by
  constructor
  · rintro ⟨V, rfl⟩
    exact V.isStarFunctor_toFunctor
  · intro h
    refine ⟨ofFunctor F h, Functor.hext (fun _ => rfl) fun x y f => heq_of_eq ?_⟩
    obtain ⟨⟨L, hL⟩, -⟩ := h x y
    have h1 : (ofFunctor F h).operator x.circle y.circle = L :=
      Finsupp.lhom_ext' fun D => LinearMap.ext_ring ?_
    · exact (congrArg (fun L' => L' f) h1).trans (hL f).symm
    · exact ((operator_single _ D 1).trans (one_smul ℂ _)).trans (hL _)

/-- A Hilbert representation is determined by its functor. -/
theorem toFunctor_injective : Function.Injective (toFunctor.{u} (δ := δ)) := fun V W h => by
  have hV := V.isStarFunctor_toFunctor
  have hW := W.isStarFunctor_toFunctor
  rw [← ofFunctor_toFunctor V hV, ← ofFunctor_toFunctor W hW]
  congr

end AffineHilbertRep

end FurtherNotions
