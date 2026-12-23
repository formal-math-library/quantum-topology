/-
Smooth coordinates of Teichmüller space.
-/
import Canon.QuantumRep.SUn.Teichmuller

/-!
# Smooth coordinates of Teichmüller space

A system of global coordinates of the Teichmüller space of a closed surface, with a smooth lift to
marked Fuchsian representations.  The coordinates are, near every marked Fuchsian representation,
a smooth function of the matrices of the generators, so they have a differential: a linear map on
velocities of paths.

## Main definitions and results

* `FurtherTheory.Faithful.TeichmullerCoordinates`: the coordinates and the lift.
* `FurtherTheory.Faithful.TeichmullerCoordinates.dcoord`: the differential of the coordinates.
* `FurtherTheory.Faithful.TeichmullerCoordinates.contDiff_coord`: the coordinates are smooth along
  smooth families of representations.
* `FurtherTheory.Faithful.TeichmullerCoordinates.hasDerivAt_coord`: the derivative of the
  coordinates along a path is the differential at its velocity.
-/

open FlatConnection QuantumRep.SUn
open scoped ContDiff MatrixGroups Topology

noncomputable section

namespace FurtherTheory.Faithful

variable {g N : ℕ}

/-- The matrix entries of the generators under a representation in `SL(2, ℝ)`. -/
def generatorEntries (h : SurfaceGroupExtension g →* SL(2, ℝ)) :
    Fin g × Fin 2 → Fin 2 → Fin 2 → ℝ :=
  fun x i j => (markedGenerator h x).1 i j

/-- Global coordinates of the Teichmüller space of the closed surface of genus `g`: a map `coord`
on marked Fuchsian representations that separates exactly the points of Teichmüller space and is
near every one of them a smooth function of the matrices of the generators, and a smooth family
`lift` of representations with these coordinates. -/
structure TeichmullerCoordinates (g N : ℕ) where
  /-- The coordinates. -/
  coord : (SurfaceGroupExtension g →* SL(2, ℝ)) → EuclideanSpace ℝ (Fin N)
  /-- A representation with given coordinates. -/
  lift : EuclideanSpace ℝ (Fin N) → SurfaceGroupExtension g →* SL(2, ℝ)
  isTeichmullerPoint_lift : ∀ y, IsTeichmullerPoint (lift y)
  contDiff_lift : ∀ (x : Fin g × Fin 2) (i j : Fin 2),
    ContDiff ℝ ∞ fun y => (markedGenerator (lift y) x).1 i j
  same_lift_coord : ∀ h, IsTeichmullerPoint h → SameMarkedStructure (lift (coord h)) h
  coord_congr : ∀ h h', SameMarkedStructure h h' → coord h = coord h'
  coord_lift : ∀ y, coord (lift y) = y
  exists_coord_eq : ∀ h, IsTeichmullerPoint h →
    ∃ T : (Fin g × Fin 2 → Fin 2 → Fin 2 → ℝ) → EuclideanSpace ℝ (Fin N),
      ContDiffAt ℝ ∞ T (generatorEntries h) ∧
        ∀ᶠ a in 𝓝 (generatorEntries h), ∀ h', IsTeichmullerPoint h' → generatorEntries h' = a →
          coord h' = T a

namespace TeichmullerCoordinates

variable (C : TeichmullerCoordinates g N)

open scoped Classical in
/-- The differential of the coordinates at a marked Fuchsian representation, on the velocities of
paths through it. -/
def dcoord (h : SurfaceGroupExtension g →* SL(2, ℝ))
    (v : Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) : EuclideanSpace ℝ (Fin N) :=
  if hh : IsTeichmullerPoint h then
    fderiv ℝ (C.exists_coord_eq h hh).choose (generatorEntries h) fun x i j => v x i j
  else 0

/-- The differential of the coordinates is linear. -/
theorem dcoord_smul_add_smul (h : SurfaceGroupExtension g →* SL(2, ℝ)) (a b : ℝ)
    (v w : Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) :
    C.dcoord h (a • v + b • w) = a • C.dcoord h v + b • C.dcoord h w := by
  unfold dcoord
  split_ifs with hh
  · rw [← map_smul, ← map_smul, ← map_add]
    rfl
  · simp

/-- Near a marked Fuchsian representation of a continuous family the coordinates are the chosen
smooth function of the matrices. -/
theorem eventuallyEq_coord {E : Type*} [TopologicalSpace E]
    {c : E → SurfaceGroupExtension g →* SL(2, ℝ)} (hc : ∀ y, IsTeichmullerPoint (c y)) {y : E}
    (hy : ContinuousAt (fun z => generatorEntries (c z)) y) :
    (fun z => C.coord (c z)) =ᶠ[𝓝 y]
      fun z => (C.exists_coord_eq (c y) (hc y)).choose (generatorEntries (c z)) :=
  (hy.eventually (C.exists_coord_eq (c y) (hc y)).choose_spec.2).mono fun z hz =>
    hz (c z) (hc z) rfl

/-- The coordinates are smooth along smooth families of marked Fuchsian representations. -/
theorem contDiffAt_coord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : E → SurfaceGroupExtension g →* SL(2, ℝ)} (hc : ∀ y, IsTeichmullerPoint (c y)) {y : E}
    (hy : ContDiffAt ℝ ∞ (fun z => generatorEntries (c z)) y) :
    ContDiffAt ℝ ∞ (fun z => C.coord (c z)) y :=
  (((C.exists_coord_eq (c y) (hc y)).choose_spec.1).comp y hy).congr_of_eventuallyEq
    (C.eventuallyEq_coord hc hy.continuousAt)

/-- The matrices of a family of representations are smooth when their entries are. -/
theorem contDiff_generatorEntries {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : E → SurfaceGroupExtension g →* SL(2, ℝ)}
    (hs : ∀ (x : Fin g × Fin 2) (i j : Fin 2),
      ContDiff ℝ ∞ fun y => (markedGenerator (c y) x).1 i j) :
    ContDiff ℝ ∞ fun y => generatorEntries (c y) :=
  contDiff_pi.2 fun x => contDiff_pi.2 fun i => contDiff_pi.2 fun j => hs x i j

/-- The coordinates are smooth along smooth families of marked Fuchsian representations. -/
theorem contDiff_coord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : E → SurfaceGroupExtension g →* SL(2, ℝ)} (hc : ∀ y, IsTeichmullerPoint (c y))
    (hs : ∀ (x : Fin g × Fin 2) (i j : Fin 2),
      ContDiff ℝ ∞ fun y => (markedGenerator (c y) x).1 i j) :
    ContDiff ℝ ∞ fun y => C.coord (c y) :=
  contDiff_iff_contDiffAt.2 fun _ =>
    C.contDiffAt_coord hc (contDiff_generatorEntries hs).contDiffAt

/-- The derivative of the coordinates along a smooth path is their differential at the velocity of
the path. -/
theorem hasDerivAt_coord {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)}
    (hc : IsSmoothMarkingCurve c) (t : ℝ) :
    HasDerivAt (fun τ => C.coord (c τ)) (C.dcoord (c t) (markingVelocity c t)) t := by
  have he := contDiff_generatorEntries hc.2
  have h1 : HasDerivAt (fun τ => generatorEntries (c τ)) (markingVelocity c t) t :=
    hasDerivAt_pi.2 fun x => hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j =>
      ((hc.2 x i j).differentiable (by simp) t).hasDerivAt
  have h2 := ((C.exists_coord_eq (c t) (hc.1 t)).choose_spec.1.differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt t h1
  have h3 := h2.congr_of_eventuallyEq (C.eventuallyEq_coord hc.1 he.continuous.continuousAt)
  rw [dcoord, dif_pos (hc.1 t)]
  exact h3

/-- The line through the point `y` of the coordinate space in the direction `v` gives a smooth
path of marked Fuchsian representations. -/
theorem isSmoothMarkingCurve_line (y v : EuclideanSpace ℝ (Fin N)) :
    IsSmoothMarkingCurve fun τ : ℝ => C.lift (y + τ • v) :=
  ⟨fun _ => C.isTeichmullerPoint_lift _, fun x i j =>
    (C.contDiff_lift x i j).comp (contDiff_const.add (contDiff_id.smul contDiff_const))⟩

end TeichmullerCoordinates

end FurtherTheory.Faithful

end
