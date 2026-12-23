/-
The half cylinder of the half-space, open and closed by a half disc.
-/
import Canon.Lemmas.TopManifold.Boundary
import Mathlib.Topology.Homotopy.Contractible

/-!
# Half cylinders in the half-space

Two surfaces in the half-space of the points `(y₀, y₁, y₂)` with `y₀ ≥ 0`: the half cylinder
`y₀² + y₁² = 1`, which is an infinite strip, and its part `y₂ ≤ 2` closed by a half disc, which is a
disc.  They serve as examples for boundary compression.
-/

open Set Topology

namespace Published2.HalfCylinder

/-- The half cylinder `y₀² + y₁² = 1` of the half-space. -/
def halfCylinder : Set (EuclideanHalfSpace 3) := {y | y.1 0 ^ 2 + y.1 1 ^ 2 = 1}

/-- The point `(a, b, c)` of the half-space. -/
def point (a b c : ℝ) (ha : 0 ≤ a) : EuclideanHalfSpace 3 := ⟨!₂[a, b, c], by simpa using ha⟩

section Coordinates

variable (a b c : ℝ) (ha : 0 ≤ a)

@[simp] theorem point_zero : (point a b c ha).1 0 = a := rfl

@[simp] theorem point_one : (point a b c ha).1 1 = b := rfl

@[simp] theorem point_two : (point a b c ha).1 2 = c := rfl

end Coordinates

/-- The half circle `s ↦ (√(1 - s²), s, 0)`, which runs from `(0, 1, 0)` to `(0, -1, 0)`. -/
noncomputable def halfCircle :
    Path (⟨point 0 1 0 le_rfl, by simp [halfCylinder, point]⟩ : halfCylinder)
      ⟨point 0 (-1) 0 le_rfl, by simp [halfCylinder, point]⟩ where
  toFun t := ⟨point (√(1 - (1 - 2 * (t : ℝ)) ^ 2)) (1 - 2 * t) 0 (Real.sqrt_nonneg _), by
    have h : 0 ≤ 1 - (1 - 2 * (t : ℝ)) ^ 2 := by nlinarith [t.2.1, t.2.2]
    simp [halfCylinder, point, Real.sq_sqrt h]⟩
  continuous_toFun := by
    unfold point
    fun_prop
  source' := by simp [point]
  target' := by
    norm_num [point]

/-- The boundary points of the half-space are the points with `y₀ = 0`. -/
theorem mem_boundary_halfSpace (y : EuclideanHalfSpace 3) :
    y ∈ TopManifold.boundary 3 (EuclideanHalfSpace 3) ↔ y.1 0 = 0 :=
  TopManifold.mem_boundary_iff_of_mem_source (.refl _) (mem_univ y)

/-- The half cylinder `y₂ ≤ 2` closed by the half disc at height `2`: a disc. -/
def cappedCylinder : Set (EuclideanHalfSpace 3) :=
  {y | y.1 0 ^ 2 + y.1 1 ^ 2 = 1 ∧ y.1 2 ≤ 2 ∨ y.1 0 ^ 2 + y.1 1 ^ 2 ≤ 1 ∧ y.1 2 = 2}

/-- The chart of the half-space on the part `y₂ < 2`. -/
noncomputable def lowerChart :
    OpenPartialHomeomorph (EuclideanHalfSpace 3) (EuclideanHalfSpace 3) :=
  (OpenPartialHomeomorph.refl _).restrOpen {y | y.1 2 < 2} (isOpen_lt (by fun_prop) (by fun_prop))

/-- The capped cylinder is contractible: move its points up to the cap, then to the centre of the
cap. -/
theorem contractibleSpace_cappedCylinder : ContractibleSpace cappedCylinder := by
  have hle : ∀ y : cappedCylinder, y.1.1 0 ^ 2 + y.1.1 1 ^ 2 ≤ 1 := fun y =>
    y.2.elim (fun h => h.1.le) fun h => h.1
  let up : C(cappedCylinder, cappedCylinder) :=
    ⟨fun y => ⟨point (y.1.1 0) (y.1.1 1) 2 y.1.2, Or.inr ⟨hle y, rfl⟩⟩, by unfold point; fun_prop⟩
  let c : cappedCylinder := ⟨point 0 0 2 le_rfl, Or.inr (by simp [point])⟩
  have h1 : (ContinuousMap.id cappedCylinder).Homotopic up := ⟨{
    toFun := fun p => ⟨point (p.2.1.1 0) (p.2.1.1 1) ((1 - p.1) * p.2.1.1 2 + p.1 * 2) p.2.1.2, by
      obtain ⟨⟨t, ht0, ht1⟩, ⟨y, h | h⟩⟩ := p
      · exact Or.inl ⟨h.1, by change (1 - t) * y.1 2 + t * 2 ≤ 2; nlinarith [h.2]⟩
      · exact Or.inr ⟨h.1, by change (1 - t) * y.1 2 + t * 2 = 2; rw [h.2]; ring⟩⟩
    continuous_toFun := by unfold point; fun_prop
    map_zero_left := fun y => by
      refine Subtype.ext (Subtype.ext ?_)
      ext i
      fin_cases i <;> simp [point]
    map_one_left := fun y => by simp [up] }⟩
  have h2 : up.Homotopic (ContinuousMap.const _ c) := ⟨{
    toFun := fun p => ⟨point ((1 - p.1) * p.2.1.1 0) ((1 - p.1) * p.2.1.1 1) 2
      (mul_nonneg (by linarith [p.1.2.2]) p.2.1.2), Or.inr ⟨by
        have h3 : (1 - (p.1 : ℝ)) ^ 2 ≤ 1 := by nlinarith [p.1.2.1, p.1.2.2]
        change ((1 - p.1) * p.2.1.1 0) ^ 2 + ((1 - p.1) * p.2.1.1 1) ^ 2 ≤ 1
        rw [mul_pow, mul_pow, ← mul_add]
        exact mul_le_one₀ h3 (by positivity) (hle p.2), rfl⟩⟩
    continuous_toFun := by unfold point; fun_prop
    map_zero_left := fun y => by simp [up]
    map_one_left := fun y => by simp [c] }⟩
  exact (contractible_iff_id_nullhomotopic _).2 ⟨c, h1.trans h2⟩

end Published2.HalfCylinder
