/-
Diagrams on vertical lines whose feet move in two parameters.
-/
import Canon.Lemmas.Jacobi.Strands.LineSystem
import Canon.Lemmas.Jacobi.Strands.Weight

/-!
# A diagram on a plane of feet

The feet are `p i + α v i + β w i`.  The coordinates of a configuration are numbered by the
half-edges, three for a trivalent vertex and a height for a leg, and the two parameters.  It is
normalised by the mean height of the legs, so neither a leg nor an order of the legs is preferred.
The configurations with given slopes of the edges form a line.  Along it a function of the signs of
the edges and of the differences of the heights of two legs on one line is a step function; the end
density is the sum of its jumps, each multiplied by a test function at the point where it happens.

## Main definitions

* `Jacobi.Strands.planeSystem`: the line system.
* `Jacobi.Strands.planeConstraint`: the affine functions whose signs matter.
* `Jacobi.Strands.orientedWeight`: the sign of the edges times a function of the order of the legs.
* `Jacobi.Strands.endDensity`, `Jacobi.Strands.endValue`: the jumps against a test function.

## Main results

* `Jacobi.Strands.integrable_endDensity`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set
open scoped Classical

noncomputable section

namespace Jacobi.Strands

variable {t s n : ℕ}

/-- The coordinates of a configuration over a plane of feet. -/
abbrev PlaneCoord (t s : ℕ) : Type := LineIndex (HalfEdge (Fin t) (Fin s)) → ℝ

/-- A coordinate as an affine function. -/
def planeCoordinate (a : LineIndex (HalfEdge (Fin t) (Fin s))) : PlaneCoord t s →ᵃ[ℝ] ℝ :=
  (LinearMap.proj (R := ℝ) (φ := fun _ : LineIndex (HalfEdge (Fin t) (Fin s)) => ℝ) a).toAffineMap

@[simp] theorem planeCoordinate_apply (a : LineIndex (HalfEdge (Fin t) (Fin s)))
    (x : PlaneCoord t s) : planeCoordinate a x = x a := rfl

/-- The two parameters of a configuration. -/
def planeParameter (x : PlaneCoord t s) : Fin 2 → ℝ := fun i => x (Sum.inr i)

variable (p v w : Feet n) (col : Fin s → Fin n)

/-- A coordinate of the foot of a line. -/
def footMap (i : Fin n) (j : Fin 2) : PlaneCoord t s →ᵃ[ℝ] ℝ :=
  AffineMap.const ℝ (PlaneCoord t s) (p i j) + v i j • planeCoordinate (Sum.inr 0) +
    w i j • planeCoordinate (Sum.inr 1)

/-- The coordinates of the point of a vertex. -/
def planePoint : Fin t ⊕ Fin s → Fin 3 → (PlaneCoord t s →ᵃ[ℝ] ℝ) :=
  Sum.elim (fun a i => planeCoordinate (Sum.inl (Sum.inl (a, i)))) fun l =>
    ![footMap p v w (col l) 0, footMap p v w (col l) 1, planeCoordinate (Sum.inl (Sum.inr l))]

/-- A coordinate of the difference of the ends of the edge of a half-edge, from this half-edge. -/
def planeDiff (D : Diagram (Fin t) (Fin s)) (h : HalfEdge (Fin t) (Fin s)) (i : Fin 3) :
    PlaneCoord t s →ᵃ[ℝ] ℝ :=
  planePoint p v w col (Diagram.vertexOf (D.pair h)) i -
    planePoint p v w col (Diagram.vertexOf h) i

variable (D : Diagram (Fin t) (Fin s)) (T : Finset (HalfEdge (Fin t) (Fin s)))

/-- The tail of the edge of a half-edge for given tails. -/
def tailIn (h : HalfEdge (Fin t) (Fin s)) : HalfEdge (Fin t) (Fin s) :=
  if h ∈ T then h else D.pair h

/-- The line system: the row of a tail is the first slope of its edge, that of a head the second,
and the mean height of the legs is zero. -/
def planeSystem : LineSystem (HalfEdge (Fin t) (Fin s)) where
  num h := planeDiff p v w col D (tailIn D T h) (if h ∈ T then 0 else 1)
  den h := planeDiff p v w col D (tailIn D T h) 2
  norm := ((s : ℝ)⁻¹ • ∑ l : Fin s,
    LinearMap.proj (R := ℝ) (φ := fun _ : LineIndex (HalfEdge (Fin t) (Fin s)) => ℝ)
      (Sum.inl (Sum.inr l))).toAffineMap

/-- Two legs on one line. -/
abbrev LegPair (col : Fin s → Fin n) : Type :=
  {q : Fin s × Fin s // q.1 ≠ q.2 ∧ col q.1 = col q.2}

/-- The index of a constraint: a half-edge or two legs on one line. -/
abbrev Constraint (t : ℕ) (col : Fin s → Fin n) : Type :=
  HalfEdge (Fin t) (Fin s) ⊕ LegPair col

/-- The functions whose signs matter: the vertical component of an edge from one of its ends, and
the height of a leg over another one on its line. -/
def planeConstraint : Constraint t col → (PlaneCoord t s →ᵃ[ℝ] ℝ) :=
  Sum.elim (fun h => planeDiff p v w col D h 2) fun q =>
    planeCoordinate (Sum.inl (Sum.inr q.1.2)) - planeCoordinate (Sum.inl (Sum.inr q.1.1))

/-- The product of the signs of the edges times a function of the order of the legs; zero if an
edge is horizontal or two legs on one line are level. -/
def orientedWeight (Φ : (LegPair col → SignType) → ℝ) (σ : Constraint t col → SignType) : ℝ :=
  if ∃ c, σ c = 0 then 0 else (∏ h ∈ T, (σ (Sum.inl h) : ℝ)) * Φ fun q => σ (Sum.inr q)

/-- The product of the densities of the slopes. -/
def slopeProduct (u : HalfEdge (Fin t) (Fin s) → ℝ) : ℝ :=
  ∏ h ∈ T, hemisphereDensity (u h) (u (D.pair h))

variable (Φ : (LegPair col → SignType) → ℝ) (ψ : PlaneCoord t s → ℝ)

/-- The values of the constraints at the point where `c` vanishes. -/
def crossingValue (c : Constraint t col) (u : HalfEdge (Fin t) (Fin s) → ℝ)
    (c' : Constraint t col) : ℝ :=
  planeConstraint p v w col D c'
    ((planeSystem p v w col D T).crossing (planeConstraint p v w col D c) u)

/-- The rates of the constraints along the line. -/
def constraintRate (u : HalfEdge (Fin t) (Fin s) → ℝ) (c' : Constraint t col) : ℝ :=
  (planeConstraint p v w col D c').linear ((planeSystem p v w col D T).direction u)

/-- The jumps where one constraint vanishes, shared among those vanishing at the same point. -/
def endTerm (c : Constraint t col) (u : HalfEdge (Fin t) (Fin s) → ℝ) : ℝ :=
  if constraintRate p v w col D T u c = 0 then 0 else
    (tightCount (crossingValue p v w col D T c u) (constraintRate p v w col D T u) : ℝ)⁻¹ *
      jump (orientedWeight col T Φ) (crossingValue p v w col D T c u)
        (constraintRate p v w col D T u) *
      ψ ((planeSystem p v w col D T).crossing (planeConstraint p v w col D c) u)

/-- The jumps along the line against a test function. -/
def endDensity (u : HalfEdge (Fin t) (Fin s) → ℝ) : ℝ :=
  slopeProduct D T u * ∑ c, endTerm p v w col D T Φ ψ c u

/-- The integral of the end density. -/
def endValue : ℝ := ∫ u, endDensity p v w col D T Φ ψ u

theorem measurable_crossingValue (c c' : Constraint t col) :
    Measurable fun u => crossingValue p v w col D T c u c' :=
  (SlopeSystem.continuous_affine _).measurable.comp ((planeSystem p v w col D T).measurable_crossing _)

theorem measurable_constraintRate (c' : Constraint t col) :
    Measurable fun u => constraintRate p v w col D T u c' :=
  (planeSystem p v w col D T).measurable_linear_direction _

theorem continuous_slopeProduct : Continuous (slopeProduct D T) :=
  continuous_finsetProd _ fun h _ =>
    Continuous.comp (g := fun q : ℝ × ℝ => hemisphereDensity q.1 q.2)
      (f := fun u : HalfEdge (Fin t) (Fin s) → ℝ => (u h, u (D.pair h))) continuous_hemisphereDensity
      ((continuous_apply (A := fun _ => ℝ) h).prodMk
        (continuous_apply (A := fun _ => ℝ) (D.pair h)))

theorem slopeProduct_nonneg (u : HalfEdge (Fin t) (Fin s) → ℝ) : 0 ≤ slopeProduct D T u :=
  Finset.prod_nonneg fun _ _ => hemisphereDensity_nonneg _ _

theorem measurable_endTerm (hψ : Measurable ψ) (c : Constraint t col) :
    Measurable (endTerm p v w col D T Φ ψ c) := by
  refine Measurable.ite (measurable_constraintRate p v w col D T c (measurableSet_singleton 0))
    measurable_const ?_
  refine (Measurable.mul ?_ ?_).mul (hψ.comp ((planeSystem p v w col D T).measurable_crossing _))
  · have e : (fun u => (tightCount (crossingValue p v w col D T c u)
        (constraintRate p v w col D T u) : ℝ)) = fun u => ∑ c', if crossingValue p v w col D T c u c' =
          0 ∧ constraintRate p v w col D T u c' ≠ 0 then (1 : ℝ) else 0 := by
      funext u
      simp [tightCount, Finset.sum_boole]
    refine Measurable.inv ?_
    rw [e]
    refine Finset.measurable_sum _ fun c' _ => Measurable.ite ?_ measurable_const measurable_const
    exact (measurable_crossingValue p v w col D T c c' (measurableSet_singleton 0)).inter
      (measurable_constraintRate p v w col D T c' (measurableSet_singleton 0)).compl
  · exact measurable_jump _ (measurable_crossingValue p v w col D T c)
      (measurable_constraintRate p v w col D T)

/-- The oriented weight is bounded. -/
theorem abs_orientedWeight_le (σ : Constraint t col → SignType) :
    |orientedWeight col T Φ σ| ≤ ∑ ρ, |Φ ρ| := by
  have h0 : (0 : ℝ) ≤ ∑ ρ, |Φ ρ| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [orientedWeight]
  split_ifs
  · rwa [abs_zero]
  · rw [abs_mul, Finset.abs_prod]
    refine (mul_le_of_le_one_left (abs_nonneg _) (Finset.prod_le_one (fun _ _ => abs_nonneg _)
      fun h _ => ?_)).trans (Finset.single_le_sum (f := fun ρ => |Φ ρ|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ _))
    cases σ (Sum.inl h) <;> simp

/-- One end term is bounded by the bound of the test function. -/
theorem abs_endTerm_le {M : ℝ} (hψ : ∀ x, |ψ x| ≤ M) (c : Constraint t col)
    (u : HalfEdge (Fin t) (Fin s) → ℝ) : |endTerm p v w col D T Φ ψ c u| ≤
      2 * (∑ ρ, |Φ ρ|) * M := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hψ 0)
  rw [endTerm]
  split_ifs with h
  · simp only [abs_zero]
    positivity
  · rw [abs_mul, abs_mul]
    refine mul_le_mul ?_ (hψ _) (abs_nonneg _) (by positivity)
    refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans (abs_jump_le (abs_orientedWeight_le col T Φ) _ _)
    rw [abs_inv, Nat.abs_cast]
    exact Nat.cast_inv_le_one _

variable {T}

/-- The end density is integrable for a bounded measurable test function. -/
theorem integrable_endDensity (hT : D.IsEdgeDirection T) (hψ : Measurable ψ) {M : ℝ}
    (hM : ∀ x, |ψ x| ≤ M) : Integrable (endDensity p v w col D T Φ ψ) := by
  refine (integrable_prod_hemisphereDensity D.pair_pair hT).mul_bdd
    (c := ∑ _c : Constraint t col, 2 * (∑ ρ, |Φ ρ|) * M)
    (Finset.measurable_sum _ fun c _ => measurable_endTerm p v w col D T Φ ψ hψ c).aestronglyMeasurable
    (ae_of_all _ fun u => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ =>
      abs_endTerm_le p v w col D T Φ ψ hM c u))

end Jacobi.Strands

end
