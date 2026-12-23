/-
Building charts of topological orbifolds.
-/
import Canon.Geometry.Orbifold.Topological
import Mathlib.Topology.Maps.Basic

/-!
# Charts from data

A continuous open map from an open set of `ℝⁿ` whose fibres are the orbits of a finite group is
the projection of a chart.

## Main definitions and statements

* `TopologicalOrbifold.Chart.ofProj`, `TopologicalOrbifold.Chart.proj_ofProj`: charts.
-/

open TopologicalSpace

universe u

noncomputable section

namespace TopologicalOrbifold

variable {n : ℕ} {X : Type u} [TopologicalSpace X]

namespace Chart

variable (domain : Opens X) (Γ : Type) [Group Γ] [Finite Γ]
  (cover : Opens (EuclideanSpace ℝ (Fin n))) [MulAction Γ cover] [ContinuousConstSMul Γ cover]
  (p : cover → X) (hc : Continuous p) (ho : IsOpenMap p) (hr : Set.range p = domain)
  (hf : ∀ x y, p x = p y ↔ ∃ γ : Γ, γ • x = y)

include hf in
omit [TopologicalSpace X] [Finite Γ] [ContinuousConstSMul Γ cover] in
/-- The map is constant on orbits. -/
theorem apply_eq_of_orbitRel (x y : cover) (h : MulAction.orbitRel Γ cover x y) : p x = p y := by
  obtain ⟨γ, hγ⟩ := h
  exact ((hf y x).2 ⟨γ, hγ⟩).symm

/-- The map induced on orbits. -/
def orbitLift : MulAction.orbitRel.Quotient Γ cover → domain :=
  Quotient.lift (fun x => (⟨p x, (Set.ext_iff.1 hr _).1 (Set.mem_range_self x)⟩ : domain))
    fun x y h => Subtype.ext (apply_eq_of_orbitRel Γ cover p hf x y h)

omit [Finite Γ] [ContinuousConstSMul Γ cover] in
/-- The induced map is a bijection. -/
theorem bijective_orbitLift : Function.Bijective (orbitLift domain Γ cover p hr hf) := by
  constructor
  · rintro ⟨x⟩ ⟨y⟩ h
    obtain ⟨γ, hγ⟩ := (hf y x).1 (congrArg Subtype.val h).symm
    exact Quotient.sound ⟨γ, hγ⟩
  · rintro ⟨z, hz⟩
    obtain ⟨x, rfl⟩ := (Set.ext_iff.1 hr z).2 hz
    exact ⟨Quotient.mk _ x, rfl⟩

include hc in
omit [Finite Γ] [ContinuousConstSMul Γ cover] in
/-- The induced map is continuous. -/
theorem continuous_orbitLift : Continuous (orbitLift domain Γ cover p hr hf) :=
  (hc.subtype_mk _).quotient_lift _

include ho in
omit [Finite Γ] [ContinuousConstSMul Γ cover] in
/-- The induced map is open. -/
theorem isOpenMap_orbitLift : IsOpenMap (orbitLift domain Γ cover p hr hf) := by
  intro U hU
  refine domain.isOpen.isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen.2 ?_
  have he : Subtype.val '' (orbitLift domain Γ cover p hr hf '' U) =
      p '' (Quotient.mk _ ⁻¹' U) := by
    ext z
    constructor
    · rintro ⟨_, ⟨⟨x⟩, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, ⟨Quotient.mk _ x, hx, rfl⟩, rfl⟩
  refine (congrArg IsOpen he).mpr ?_
  exact ho _ (hU.preimage continuous_quotient_mk')

/-- The chart whose projection is a continuous open map with the orbits as fibres. -/
def ofProj : Chart n X where
  domain := domain
  Γ := Γ
  cover := cover
  φ := ((Equiv.ofBijective _ (bijective_orbitLift domain Γ cover p hr hf)
    ).toHomeomorphOfContinuousOpen (continuous_orbitLift domain Γ cover p hc hr hf)
      (isOpenMap_orbitLift domain Γ cover p ho hr hf)).symm

/-- The projection of `ofProj` is the given map. -/
theorem proj_ofProj (x : cover) : (ofProj domain Γ cover p hc ho hr hf).proj x = p x :=
  rfl

end Chart

end TopologicalOrbifold
