import Canon.Lemmas.CategoryTheory.DiscreteGroupCat
import Canon.Lemmas.FoamCategories.Webster.TangleColours
import Canon.Lemmas.ModifiedTrace.PointedExample
import Canon.TensorCat.TangleCalculus
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Isotopy of coloured diagrams and the choice of objects for the colours

Isotopy of two diagrams is read in ribbon graphs after the colours are sent to objects. When
different colours go to different objects it is isotopy of coloured tangles: the relation is then
the same for all such choices and implies the one for every choice, and such a choice exists for
every type of colours. It does not forget colours: loops of two different colours are told
apart, while a choice that gives both colours one object identifies them.

## Main results

* `KhovanovStudies.WebsterIsotopy.isotopic_of_injective`,
  `KhovanovStudies.WebsterIsotopy.isotopic_iff_of_injective`,
  `KhovanovStudies.WebsterIsotopy.exists_injective_colouring`;
* `KhovanovStudies.WebsterIsotopy.not_isotopic_loop_of_ne`,
  `KhovanovStudies.WebsterIsotopy.isotopic_loop_of_obj_eq`.
-/

noncomputable section

universe u v u' v' w

open CategoryTheory MonoidalCategory RibbonDiagramB FoamCat.Webster

namespace KhovanovStudies.WebsterIsotopy

variable {P : Type w} {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {W : Type u'} [Category.{v'} W] [MonoidalCategory W] [RightRigidCategory W]

/-- Isotopy for an injective choice of objects gives isotopy for every choice, in every
category. -/
theorem isotopic_of_injective {obj : P → V} (h : Function.Injective obj) (obj' : P → W)
    {n m : ℕ} {r : Fin n → P × Bool} {s : Fin m → P × Bool} {T T' : Diagram r s}
    (hT : T.Isotopic obj T') : T.Isotopic obj' T' := by
  have e : Function.extend obj obj' (fun _ => 𝟙_ W) ∘ obj = obj' :=
    funext fun x => h.extend_apply obj' _ x
  rw [← e]
  exact Diagram.isotopic_comp _ hT

/-- Isotopy is the same for all injective choices of objects, in any categories. -/
theorem isotopic_iff_of_injective {obj : P → V} {obj' : P → W} (h : Function.Injective obj)
    (h' : Function.Injective obj') {n m : ℕ} {r : Fin n → P × Bool} {s : Fin m → P × Bool}
    (T T' : Diagram r s) : T.Isotopic obj T' ↔ T.Isotopic obj' T' :=
  ⟨isotopic_of_injective h obj', isotopic_of_injective h' obj⟩

/-- Every type of colours maps injectively to the objects of a rigid monoidal category: the
elements of the free group on it. -/
theorem exists_injective_colouring (P : Type w) :
    ∃ obj : P → DiscreteGroupCat (FreeGroup P), Function.Injective obj :=
  ⟨fun x => ⟨FreeGroup.of x⟩, fun _ _ h =>
    FreeGroup.of_injective (congrArg DiscreteGroupCat.val h)⟩

/-- A closed loop of the colour `c`, as a cup and a cap. -/
abbrev loop (c : P) :
    Diagram ((![(c, true), (c, false)]) ∘ gapSkip 0) ((![(c, true), (c, false)]) ∘ gapSkip 0) :=
  Diagram.cup _ 0 rfl (Diagram.cap _ 0 rfl (Diagram.nil _))

omit [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] in
/-- The rows of two loops are the empty row. -/
theorem loop_row_eq (c : P) (r : Fin 0 → P × Bool) :
    (![(c, true), (c, false)]) ∘ gapSkip 0 = r :=
  funext fun a => a.elim0

/-- Loops of two colours with one object draw isotopic tangles. -/
theorem isotopic_loop_of_obj_eq {obj : P → V} {c d : P} (h : obj c = obj d) :
    (loop c).tangleClass obj = ((loop d).tangleClass obj :) := by
  change (loop (obj c)).tangleClass id = (loop (obj d)).tangleClass id
  rw [h]

section Values

open ModifiedTrace.Example TensorCat TensorCat.Pointed

/-- The value of a loop in the pointed ribbon category of the example. -/
private def loopValue (x : Pointed b45) : ZMod 5 :=
  scalar ((⟨signTwist, isRibbon_signTwist⟩ : RibbonStructure (Pointed b45)).tangleCalculus.map
    ((loop x).tangleClass id))

/-- Loops of degree one and of degree zero have different values. -/
private theorem loopValue_ne : loopValue (ob 1) ≠ loopValue (ob 0) := by decide

/-- Loops of different colours are not isotopic when different colours have different objects:
isotopy keeps the colours of the components. -/
theorem not_isotopic_loop_of_ne {obj : P → V} (h : Function.Injective obj) {c d : P} (hcd : c ≠ d)
    (r : Fin 0 → P × Bool) :
    ¬ (loop_row_eq c r ▸ loop c : Diagram r r).Isotopic obj (loop_row_eq d r ▸ loop d) := by
  classical
  intro hT
  let obj' : P → Pointed b45 := Function.update (fun _ => ob 0) c (ob 1)
  have key : ∀ (x : P) (r : Fin 0 → P × Bool),
      scalar ((⟨signTwist, isRibbon_signTwist⟩ : RibbonStructure (Pointed b45)).tangleCalculus.map
        ((loop_row_eq x r ▸ loop x : Diagram r r).tangleClass obj')) = loopValue (obj' x) := by
    intro x r
    obtain rfl := loop_row_eq x r
    rfl
  have hv := congrArg (fun f => scalar ((⟨signTwist, isRibbon_signTwist⟩ :
    RibbonStructure (Pointed b45)).tangleCalculus.map f)) (isotopic_of_injective h obj' hT)
  rw [key c r, key d r] at hv
  exact loopValue_ne (by simpa [obj', Function.update_of_ne hcd.symm] using hv)

end Values

end KhovanovStudies.WebsterIsotopy

end
