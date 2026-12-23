/-
Discrete groups of finite covolume acting on the upper half-space, and their systems of cusps.
-/
import Canon.Lemmas.Hyperbolic.Rigidity.BoundaryAction

/-!
# Torsion-free lattices of the upper half-space and systems of cusps

The volume of the quotient enters only through its consequence for the thick part: for each
`δ > 0` there is a bound on the number of points that are moved at least `δ` by the group and
whose orbits are `δ` apart.

A system of cusps is a finite family of isometries `a i`; the cusp point of `a i` is the boundary
point that `a i` takes to infinity, and its horoball is the set of points that `a i` takes to
height at least one.

## Main definitions

* `Hyperbolic.HalfSpaceModel.IsTorsionFreeLattice`: free, properly discontinuous, with a totally
  bounded thick part.
* `Hyperbolic.HalfSpaceModel.fixedBoundary`: the fixed boundary points of an isometry.
* `Hyperbolic.HalfSpaceModel.cuspPoint`, `Hyperbolic.HalfSpaceModel.cuspStab`: the cusp point of
  an isometry and its stabiliser in a group.
* `Hyperbolic.HalfSpaceModel.IsCuspSystem`: finitely many cusps with disjoint horoballs, the
  complement of whose translates is at bounded distance from an orbit.
-/

open OnePoint

noncomputable section

namespace Hyperbolic.HalfSpaceModel

variable {n : ℕ}

/-- A group of isometries of the upper half-space that acts freely and properly discontinuously
and whose thick part is totally bounded modulo the group. -/
structure IsTorsionFreeLattice (Γ : Subgroup (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)) : Prop where
  /-- Only the identity has a fixed point. -/
  free : ∀ g ∈ Γ, ∀ x, g x = x → g = 1
  /-- Only finitely many elements move a point by at most `R`. -/
  finite_le : ∀ (x : HalfSpaceModel n) (R : ℝ), {g | g ∈ Γ ∧ dist (g x) x ≤ R}.Finite
  /-- The points of the `δ`-thick part with `δ`-separated orbits are bounded in number. -/
  exists_card_le : ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ s : Finset (HalfSpaceModel n),
    (∀ x ∈ s, ∀ g ∈ Γ, g ≠ 1 → δ ≤ dist (g x) x) →
    (∀ x ∈ s, ∀ y ∈ s, x ≠ y → ∀ g ∈ Γ, δ ≤ dist (g x) y) → s.card ≤ N

/-- The boundary points fixed by an isometry. -/
def fixedBoundary (g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n) :
    Set (OnePoint (EuclideanSpace ℝ (Fin n))) :=
  {ξ | boundaryMap g ξ = ξ}

theorem mem_fixedBoundary {g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n}
    {ξ : OnePoint (EuclideanSpace ℝ (Fin n))} : ξ ∈ fixedBoundary g ↔ boundaryMap g ξ = ξ :=
  Iff.rfl

/-- The boundary point that an isometry takes to infinity. -/
def cuspPoint (a : HalfSpaceModel n ≃ᵢ HalfSpaceModel n) :
    OnePoint (EuclideanSpace ℝ (Fin n)) :=
  boundaryMap a.symm ∞

theorem boundaryMap_cuspPoint (a : HalfSpaceModel n ≃ᵢ HalfSpaceModel n) :
    boundaryMap a (cuspPoint a) = ∞ := by
  simpa [cuspPoint] using boundaryMap_symm_apply a.symm ∞

/-- The elements of `Γ` that fix the boundary point taken to infinity by `a`. -/
def cuspStab (Γ : Subgroup (HalfSpaceModel n ≃ᵢ HalfSpaceModel n))
    (a : HalfSpaceModel n ≃ᵢ HalfSpaceModel n) :
    Subgroup (HalfSpaceModel n ≃ᵢ HalfSpaceModel n) where
  carrier := {g | g ∈ Γ ∧ cuspPoint a ∈ fixedBoundary g}
  one_mem' := ⟨Γ.one_mem, boundaryMap_one _⟩
  mul_mem' {g h} hg hh := ⟨Γ.mul_mem hg.1 hh.1, by
    rw [mem_fixedBoundary, boundaryMap_mul, hh.2, hg.2]⟩
  inv_mem' {g} hg := ⟨Γ.inv_mem hg.1, by
    rw [mem_fixedBoundary]
    conv_lhs => rw [← hg.2]
    exact boundaryMap_symm_apply g _⟩

theorem mem_cuspStab {Γ : Subgroup (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)}
    {a g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n} :
    g ∈ cuspStab Γ a ↔ g ∈ Γ ∧ boundaryMap g (cuspPoint a) = cuspPoint a :=
  Iff.rfl

/-- A finite system of cusps of `Γ` with disjoint horoballs. -/
structure IsCuspSystem (Γ : Subgroup (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)) {k : ℕ}
    (a : Fin k → (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)) (p0 : HalfSpaceModel n) (R : ℝ) :
    Prop where
  /-- A point is within `R` of the orbit of `p0` or in a translate of a horoball. -/
  cover : ∀ x, (∃ g ∈ Γ, dist x (g p0) ≤ R) ∨ ∃ i, ∃ g ∈ Γ, 1 ≤ (a i (g x)).height
  /-- The stabiliser of a cusp preserves the heights. -/
  height_eq : ∀ i, ∀ g ∈ cuspStab Γ (a i), ∀ x, (a i (g x)).height = (a i x).height
  /-- Slightly enlarged horoballs meet only as the same horoball. -/
  separated : ∀ i j, ∀ g ∈ Γ, ∀ x, Real.exp (-3) ≤ (a i x).height →
    Real.exp (-3) ≤ (a j (g x)).height → i = j ∧ g ∈ cuspStab Γ (a i)
  /-- The stabiliser of a cusp is cobounded on its horospheres. -/
  cocompact : ∀ i v, ∃ g ∈ cuspStab Γ (a i),
    ‖horiz (a i (g ((a i).symm (mk' 0 1 one_pos)))) - v‖ ≤ R
  /-- Every parabolic element of `Γ` fixes a translate of a cusp point. -/
  exists_cusp : ∀ g ∈ Γ, g ≠ 1 → (fixedBoundary g).Subsingleton →
    ∃ i, ∃ h ∈ Γ, boundaryMap h (cuspPoint (a i)) ∈ fixedBoundary g

end Hyperbolic.HalfSpaceModel
