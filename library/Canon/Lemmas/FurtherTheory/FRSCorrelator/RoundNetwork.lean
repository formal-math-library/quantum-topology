/-
Networks with a round loop of module ribbons in a chart.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Cube.Column
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Model

/-!
# Networks with a round loop

In a chart of a world sheet defined on the whole plane a network is round when its module ribbons
run counterclockwise on the unit circle, with the coupons of the boundary across it, and everything
else is a web of the algebra inside.

## Main definitions

* `FurtherTheory.FRSCorrelator.RunsAt Γ x v`: the counterclockwise direction along the circle.
* `FurtherTheory.FRSCorrelator.IsRoundNetwork Γ N M`: round networks.
-/

open CategoryTheory MonoidalCategory Set Function RibbonGraphB DefectTQFT.FRS

noncomputable section

universe w v u

namespace FurtherTheory.FRSCorrelator

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

/-- The vector `v` at the point `x` runs counterclockwise along the unit circle of the chart. -/
def RunsAt (Γ : ColumnChart X) (x : X.carrier) (v : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ q : ℝ × ℝ, q.1 ^ 2 + q.2 ^ 2 = 1 ∧ Γ q = x ∧ ∃ y > (0 : ℝ), v = Γ.diff q (y • (-q.2, q.1))

/-- In the chart the module ribbons run counterclockwise on the unit circle, which the network
covers, the coupons of the boundary cross it, and the rest is a web of the algebra inside. -/
structure IsRoundNetwork (Γ : ColumnChart X) (N : Network X) (M : Mod C A) : Prop where
  dom_eq : Γ.dom = univ
  trace_subset : N.trace ⊆ range Γ
  slice : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (N.strand r s).2 = 0 ∧ N.framing r s = (0, 1)
  ends : ∀ p, ∃ c top, p ∈ N.graph.legs c top
  covered : ∀ q : ℝ × ℝ, q.1 ^ 2 + q.2 ^ 2 = 1 → Γ q ∈ N.trace
  coupon : ∀ c, (N.IsFanOrEdge c ∧ ∀ p ∈ unitSquare,
      (Γ.inv (N.plaque c p)).1 ^ 2 + (Γ.inv (N.plaque c p)).2 ^ 2 < 1) ∨
    (N.IsBoundaryFan c ∧ ∃ x₀ ∈ Ioo (0 : ℝ) 1, ∀ p ∈ unitSquare,
      ((Γ.inv (N.plaque c p)).1 ^ 2 + (Γ.inv (N.plaque c p)).2 ^ 2 < 1 ↔ p.1 < x₀) ∧
        ((Γ.inv (N.plaque c p)).1 ^ 2 + (Γ.inv (N.plaque c p)).2 ^ 2 = 1 ↔ p.1 = x₀))
  module : ∀ r, N.EndsAsModule r → N.colouring.ribbon r = M.X ∧
    ∀ s ∈ Icc (0 : ℝ) 1, RunsAt Γ (N.strand r s).1 (curveVelocity (N.strand r) s).1
  inner : ∀ r, ¬ N.EndsAsModule r → N.colouring.ribbon r = A ∧
    ∀ s ∈ Icc (0 : ℝ) 1, (Γ.inv (N.strand r s).1).1 ^ 2 + (Γ.inv (N.strand r s).1).2 ^ 2 < 1
  label : ∀ y, X.segmentLabel y = M
  no_field : ∀ c b, N.kind c ≠ .boundaryField b
  connected : _root_.IsPreconnected N.trace
  exists_module : ∃ r, N.EndsAsModule r

omit [RightRigidCategory C] in
/-- Two vectors which run along the circle at one point are positive multiples of each other. -/
theorem RunsAt.exists_smul {Γ : ColumnChart X} (hΓ : Γ.dom = univ) {x : X.carrier}
    {v v' : EuclideanSpace ℝ (Fin 2)} (h : RunsAt Γ x v) (h' : RunsAt Γ x v') :
    ∃ y > (0 : ℝ), v' = y • v := by
  obtain ⟨q, -, hq, y, hy, rfl⟩ := h
  obtain ⟨q', -, hq', y', hy', rfl⟩ := h'
  obtain rfl := Γ.injOn (hΓ ▸ mem_univ q) (hΓ ▸ mem_univ q') (hq.trans hq'.symm)
  exact ⟨y' / y, div_pos hy' hy, by rw [← map_smul, smul_smul, div_mul_cancel₀ _ hy.ne']⟩

end FurtherTheory.FRSCorrelator

end
