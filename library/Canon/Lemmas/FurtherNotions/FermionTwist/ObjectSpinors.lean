import Canon.Lemmas.FurtherNotions.FermionTwist.Harmonic
import Canon.Lemmas.Supergeometry.Line.SpinorCoordinates

/-!
# Spinors on the core of an object over a point

## Main definitions

* `FurtherNotions.coreCoefficients`: the spinors on the core of an object over a point as functions on
  the points of the core.
-/

open TopologicalSpace Set Filter Topology Supermanifold

noncomputable section

namespace FurtherNotions

variable {S : Supermanifold.{0}} (hS : S.IsPoint) (Y : LineObject S)

/-- The coefficient of a spinor at a point of the core of an object, in the chart around it. -/
def HasCoreCoefficient (a : Y.core.functions ⊤) (y : Y.core.space) (r : ℝ) : Prop :=
  IsMultipleAt a (Y.incl.pullback _ (nearChart Y.toLineFamily (Y.incl y)).coords.odd) y r

variable {Y}

include hS in
theorem existsUnique_coreCoefficient (a : Y.Spinor) (y : Y.core.space) :
    ∃! r, HasCoreCoefficient Y a.1 y r :=
  Y.existsUnique_isMultipleAt hS (nearChart_mem _ _) (mem_nearChart _ _) a

/-- The coefficients of a harmonic spinor near the core are those of its restriction. -/
theorem HasCoreCoefficient.of_isMultipleAt {U : Opens Y.total.space}
    (hU : ⊤ ≤ Opens.comap Y.incl.toContinuousMap U) {b : Y.total.functions U} {y : Y.core.space}
    {r : ℝ} (h : IsMultipleAt b (nearChart Y.toLineFamily (Y.incl y)).coords.odd (Y.incl y) r) :
    HasCoreCoefficient Y (Y.incl.pullTo hU b) y r :=
  (isMultipleAt_restrict_iff hU trivial).2 (h.pullback Y.incl)

theorem eq_of_hasCoreCoefficient {a a' : Y.core.functions ⊤} {r : Y.core.space → ℝ}
    (h : ∀ y, HasCoreCoefficient Y a y (r y)) (h' : ∀ y, HasCoreCoefficient Y a' y (r y)) :
    a = a' := eq_of_locally_eq fun y _ => by
  obtain ⟨W, h₁, h₂, hy, e⟩ := h y
  obtain ⟨W', h₁', h₂', hy', e'⟩ := h' y
  refine ⟨W ⊓ W', le_top, ⟨hy, hy'⟩, ?_⟩
  rw [← Y.core.restrict_restrict inf_le_left h₁, e, ← Y.core.restrict_restrict inf_le_right h₁', e',
    map_smul, map_smul, Y.core.restrict_restrict, Y.core.restrict_restrict]

/-- The coefficient of a spinor on the core. -/
def coreCoefficient (y : Y.core.space) : Y.Spinor →ₗ[ℝ] ℝ where
  toFun a := (existsUnique_coreCoefficient hS a y).choose
  map_add' a b := ((existsUnique_coreCoefficient hS (a + b) y).choose_spec.2 _
    ((existsUnique_coreCoefficient hS a y).choose_spec.1.add
      (existsUnique_coreCoefficient hS b y).choose_spec.1)).symm
  map_smul' r a := ((existsUnique_coreCoefficient hS (r • a) y).choose_spec.2 _
    ((existsUnique_coreCoefficient hS a y).choose_spec.1.smul r)).symm

theorem hasCoreCoefficient_iff {a : Y.Spinor} {y : Y.core.space} {r : ℝ} :
    HasCoreCoefficient Y a.1 y r ↔ coreCoefficient hS y a = r :=
  ⟨fun h => ((existsUnique_coreCoefficient hS a y).choose_spec.2 r h).symm,
    fun h => h ▸ (existsUnique_coreCoefficient hS a y).choose_spec.1⟩

/-- The spinors on the core of an object over a point as functions on the points of the core. -/
def coreCoefficients (s : S.space) :
    Y.Spinor →ₗ[ℝ] (signs Y.toLineFamily (range Y.incl)).spinors (fun x => Y.proj x.1) ℝ s where
  toFun a := ⟨fun x => coreCoefficient hS x.1.2.choose a, fun x => by
    have := Y.finite_core hS
    have : DiscreteTopology {x : range Y.incl // Y.proj x.1 = s} := inferInstance
    rw [nhds_discrete, eventually_pure, SignSystem.sign_self, one_smul]⟩
  map_add' a b := Subtype.ext (funext fun x => map_add _ _ _)
  map_smul' r a := Subtype.ext (funext fun x => map_smul _ _ _)

end FurtherNotions

end
