/-
Charts of the space of stable maps to the sphere at the vertices of a fixed map.
-/
import Canon.Lemmas.GromovWitten.BranchMap.CentredPowerSum
import Canon.Lemmas.GromovWitten.CurveBundle.Operations
import Canon.Lemmas.GromovWitten.CurveBundle.Orbibundle
import Canon.Lemmas.GromovWitten.Hodge.Bundle

/-!
# Charts at the vertices of a fixed map

Near a stable map to the sphere that a torus fixes, a map has over a disc round `0` one piece for
every vertex of the fixed map over `0`.  The pieces are completed to functions with poles on closed
curves.  At a vertex the polar parts and a constant form a bundle over the moduli space of curves.
There is a function with given polar parts where the residues, an equivariant map to the dual of the
Hodge bundle, are zero.

## Main definitions

* `GromovWitten.VertexChart`: the bundle, the residues and the branch divisors.
* `GromovWitten.VertexChart.zeros`: the vectors that belong to functions.
-/

open Set StableMappingClass.Moduli

noncomputable section

namespace GromovWitten

/-- A **chart at a vertex**: a bundle over the moduli space of stable curves on which the scalars
act with positive weights, an equivariant map to the dual of the Hodge bundle, and for every zero of
this map a branch divisor in the plane, with `r` points.  The scalar `t` multiplies these by
`t ^ m`.  Only the zero vectors have the branch divisor `r · 0`.  There are as many conditions, the
residues and the branch points, as dimensions. -/
structure VertexChart (g n m r : ℕ) where
  /-- The coordinates of the vectors. -/
  coord : Type
  [fintype : Fintype coord]
  /-- The weights of the coordinates. -/
  weight : coord → ℕ
  weight_pos : ∀ i, 0 < weight i
  /-- The bundle of polar parts and constants. -/
  bundle : CurveBundle g n weight
  /-- The residues. -/
  residue : C(bundle.Total, ((hodgeBundle g n).dual.power m).Total)
  proj_residue : ∀ x, (residue x).proj = x.proj
  residue_smul : ∀ (t : ℂ) x, residue (t • x) = t • residue x
  /-- The branch divisor of the function that belongs to a vector. -/
  branch : bundle.Total → Multiset ℂ
  card_branch : ∀ x, residue x ∈ range ((hodgeBundle g n).dual.power m).zeroSection →
    (branch x).card = r
  continuousOn_powerSum : ∀ l, ContinuousOn (fun x => powerSum l (branch x))
    {x | residue x ∈ range ((hodgeBundle g n).dual.power m).zeroSection}
  branch_smul : ∀ x, residue x ∈ range ((hodgeBundle g n).dual.power m).zeroSection → ∀ t : ℂ,
    branch (t • x) = (branch x).map (t ^ m * ·)
  eq_zero_of_branch : ∀ x, residue x ∈ range ((hodgeBundle g n).dual.power m).zeroSection →
    branch x = .replicate r 0 → x ∈ range bundle.zeroSection
  card_coord : Fintype.card coord + (3 * g + n - 3) = g + r

namespace VertexChart

variable {g n m r : ℕ} (X : VertexChart g n m r)

instance : Fintype X.coord :=
  X.fintype

/-- The vectors that belong to functions. -/
def zeros : Set X.bundle.Total :=
  {x | X.residue x ∈ range ((hodgeBundle g n).dual.power m).zeroSection}

end VertexChart

end GromovWitten
