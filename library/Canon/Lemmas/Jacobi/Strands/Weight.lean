/-
Configuration integrals of diagrams on moving parallel lines.
-/
import Canon.Lemmas.Jacobi.Invariance.Renaming
import Canon.Lemmas.Jacobi.Strands.EdgeProduct
import Canon.Lemmas.Jacobi.Strands.SlopeSystem

/-!
# The weight of a diagram on moving lines

Vertical lines stand on the feet `p i + λ v i`.  A configuration of a diagram on them, modulo
vertical translation, and the parameter `λ` are numbered by the half-edges: three coordinates for a
trivalent vertex, a height for a leg, and `λ` for the root leg, whose height is zero.  The integral
of the form of the diagram over a set of parameters is the weight; in the slopes of the edges it is
the integral of `± ∏ ρ` over the slopes whose configuration is admissible.

## Main definitions

* `Jacobi.Strands.point`, `Jacobi.Strands.velocityVector`: points and coordinate vectors.
* `Jacobi.Strands.system`: the slope system.
* `Jacobi.Strands.segmentWeight`: the weight.

## Main results

* `Jacobi.Strands.directionFormValue_eq`: the density in the slopes.
* `Jacobi.Strands.integrable_weightDensity`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Manifold Set

noncomputable section

namespace Jacobi.Strands

variable {t s n : ℕ}

/-- The feet of `n` vertical lines. -/
abbrev Feet (n : ℕ) : Type := Fin n → Fin 2 → ℝ

/-- The coordinates of a configuration. -/
abbrev Coord (t s : ℕ) : Type := HalfEdge (Fin t) (Fin s) → ℝ

/-- A coordinate as an affine function. -/
def coordinate (a : HalfEdge (Fin t) (Fin s)) : Coord t s →ᵃ[ℝ] ℝ :=
  (LinearMap.proj (R := ℝ) (φ := fun _ : HalfEdge (Fin t) (Fin s) => ℝ) a).toAffineMap

variable (p v : Feet n) (col : Fin s → Fin n) (root : Fin s)

/-- The height of a leg. -/
def height (l : Fin s) : Coord t s →ᵃ[ℝ] ℝ :=
  if l = root then 0 else coordinate (Sum.inr l)

/-- The coordinates of the point of a vertex. -/
def pointMap : Fin t ⊕ Fin s → Fin 3 → (Coord t s →ᵃ[ℝ] ℝ) :=
  Sum.elim (fun a i => coordinate (Sum.inl (a, i))) fun l =>
    ![AffineMap.const ℝ (Coord t s) (p (col l) 0) + v (col l) 0 • coordinate (Sum.inr root),
      AffineMap.const ℝ (Coord t s) (p (col l) 1) + v (col l) 1 • coordinate (Sum.inr root),
      height root l]

/-- The points of the vertices. -/
def point (x : Coord t s) (w : Fin t ⊕ Fin s) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i => pointMap p v col root w i x

/-- The coordinate vectors as velocities of the vertices. -/
def velocityVector : HalfEdge (Fin t) (Fin s) → Fin t ⊕ Fin s → EuclideanSpace ℝ (Fin 3) :=
  Sum.elim (fun a => Pi.single (Sum.inl a.1) (EuclideanSpace.single a.2 1)) fun l =>
    if l = root then Sum.elim 0 fun l' => !₂[v (col l') 0, v (col l') 1, 0]
    else Pi.single (Sum.inr l) (EuclideanSpace.single 2 1)

/-- The velocities are the derivatives of the points. -/
theorem linear_pointMap (w : Fin t ⊕ Fin s) (i : Fin 3) (a : HalfEdge (Fin t) (Fin s)) :
    (pointMap p v col root w i).linear (Pi.single a 1) = velocityVector v col root a w i := by
  rcases w with b | l
  · rcases a with ⟨a, j⟩ | a
    · rcases eq_or_ne b a with rfl | h
      · rcases eq_or_ne i j with rfl | h' <;> simp [pointMap, velocityVector, coordinate, *]
      · simp [pointMap, velocityVector, coordinate, h]
    · rcases eq_or_ne a root with rfl | h <;> simp [pointMap, velocityVector, coordinate, *]
  · rcases a with ⟨a, j⟩ | a
    · rcases eq_or_ne l root with rfl | h <;>
        fin_cases i <;> simp [pointMap, velocityVector, height, coordinate, *]
    · rcases eq_or_ne a root with rfl | h
      · rcases eq_or_ne l a with rfl | h' <;>
          fin_cases i <;> simp [pointMap, velocityVector, height, coordinate, *]
      · rcases eq_or_ne l root with rfl | h'
        · fin_cases i <;>
            simp [pointMap, velocityVector, height, coordinate, h, h.symm]
        · rcases eq_or_ne l a with rfl | h'' <;>
            fin_cases i <;> simp [pointMap, velocityVector, height, coordinate, h.symm, *]

variable (D : Diagram (Fin t) (Fin s))

/-- The tail of the edge of a half-edge. -/
def tailOf (h : HalfEdge (Fin t) (Fin s)) : HalfEdge (Fin t) (Fin s) :=
  if h ∈ D.edgeTails then h else D.pair h

/-- A coordinate of the difference of the two ends of an edge, given by its tail. -/
def edgeMap (h : HalfEdge (Fin t) (Fin s)) (i : Fin 3) : Coord t s →ᵃ[ℝ] ℝ :=
  pointMap p v col root (Diagram.vertexOf (D.pair h)) i -
    pointMap p v col root (Diagram.vertexOf h) i

/-- The slope system: the row of a tail is the first slope of its edge, that of a head the second. -/
def system : SlopeSystem (HalfEdge (Fin t) (Fin s)) where
  num h := edgeMap p v col root D (tailOf D h) (if h ∈ D.edgeTails then 0 else 1)
  den h := edgeMap p v col root D (tailOf D h) 2

/-- The configurations with parameter in `J` whose edges are not horizontal and whose legs on each
line are in their order. -/
def admissible (J : Set ℝ) : Set (Coord t s) :=
  {x | (system p v col root D).Regular x ∧ x (Sum.inr root) ∈ J ∧
    ∀ l l', col l = col l' → l < l' → height root l x < height root l' x}

/-- The form in the slopes. -/
def weightDensity (u : Coord t s) : ℝ :=
  Real.sign ((system p v col root D).matrix u).det *
    ((∏ h ∈ D.edgeTails,
        Real.sign ((system p v col root D).den h ((system p v col root D).solve u))) *
      ∏ h ∈ D.edgeTails, hemisphereDensity (u h) (u (D.pair h)))

/-- The slopes whose configuration is admissible. -/
def admissibleSlopes (J : Set ℝ) : Set (Coord t s) :=
  {u | ((system p v col root D).matrix u).det ≠ 0 ∧
    (system p v col root D).solve u ∈ admissible p v col root D J}

/-- The weight of a diagram over a set of parameters. -/
def segmentWeight (J : Set ℝ) : ℝ :=
  ∫ u in admissibleSlopes p v col root D J, weightDensity p v col root D u

theorem tailOf_tail {h : HalfEdge (Fin t) (Fin s)} (hh : h ∈ D.edgeTails) :
    tailOf D h = h ∧ tailOf D (D.pair h) = h := by
  have := (Invariance.isEdgeDirection_edgeTails D h).1 hh
  simp [tailOf, hh, this, D.pair_pair]

/-- The form in the coordinates is the Jacobian of the slopes times `± ∏ ρ`. -/
theorem directionFormValue_eq_det {x : Coord t s} (hx : (system p v col root D).Regular x) :
    D.directionFormValue D.edgeTails (point p v col root x) (velocityVector v col root) =
      ((system p v col root D).slopeDeriv x).det *
        ∏ h ∈ D.edgeTails, Real.sign ((system p v col root D).den h x) *
          hemisphereDensity ((system p v col root D).slope x h)
            ((system p v col root D).slope x (D.pair h)) := by
  set S := system p v col root D with hS
  set M : Matrix (HalfEdge (Fin t) (Fin s)) (HalfEdge (Fin t) (Fin s)) ℝ :=
    Matrix.of fun i j => (S.den i x)⁻¹ * S.matrix (S.slope x) i j with hM
  have hT := Invariance.isEdgeDirection_edgeTails D
  have hden : ∀ h ∈ D.edgeTails, S.den h x ≠ 0 ∧ S.den (D.pair h) x = S.den h x := fun h hh => by
    refine ⟨hx h, ?_⟩
    simp [hS, system, tailOf_tail D hh]
  have hG : ∀ h i, (point p v col root x (Diagram.vertexOf (D.pair h)) -
      point p v col root x (Diagram.vertexOf h)) i = edgeMap p v col root D h i x := by
    intro h i
    simp [point, edgeMap]
  have hA : ∀ h i b, (velocityVector v col root b (Diagram.vertexOf (D.pair h)) -
      velocityVector v col root b (Diagram.vertexOf h)) i =
        (edgeMap p v col root D h i).linear (Pi.single b 1) := by
    intro h i b
    simp [edgeMap, linear_pointMap]
  have hfactor : ∀ h ∈ D.edgeTails, ∀ a b,
      solidAngleForm (point p v col root x (Diagram.vertexOf (D.pair h)) -
          point p v col root x (Diagram.vertexOf h))
        ![velocityVector v col root a (Diagram.vertexOf (D.pair h)) -
            velocityVector v col root a (Diagram.vertexOf h),
          velocityVector v col root b (Diagram.vertexOf (D.pair h)) -
            velocityVector v col root b (Diagram.vertexOf h)] =
      Real.sign (S.den h x) * hemisphereDensity (S.slope x h) (S.slope x (D.pair h)) *
        (M h a * M (D.pair h) b - M (D.pair h) a * M h b) := by
    intro h hh a b
    obtain ⟨e1, e2⟩ := tailOf_tail D hh
    have hh' : D.pair h ∉ D.edgeTails := (hT h).1 hh
    have hd : edgeMap p v col root D h 2 x ≠ 0 := by
      simpa [hS, system, e1] using (hden h hh).1
    rw [solidAngleForm_eq_slopes _ _ _ (by rwa [hG]), hG, hG, hG, hA, hA, hA, hA, hA, hA]
    simp only [hM, Matrix.of_apply, SlopeSystem.matrix, SlopeSystem.slope, hS, system, e1, e2, hh,
      hh', if_true, if_false]
  have hdetM : M.det = (S.slopeDeriv x).det := by
    rw [S.det_slopeDeriv]
    exact Matrix.det_mul_column _ _
  rw [Diagram.directionFormValue]
  have hsum : ∀ σ : Equiv.Perm (HalfEdge (Fin t) (Fin s)),
      ∏ h ∈ D.edgeTails, solidAngleForm (point p v col root x (Diagram.vertexOf (D.pair h)) -
          point p v col root x (Diagram.vertexOf h))
        ![velocityVector v col root (σ h) (Diagram.vertexOf (D.pair h)) -
            velocityVector v col root (σ h) (Diagram.vertexOf h),
          velocityVector v col root (σ (D.pair h)) (Diagram.vertexOf (D.pair h)) -
            velocityVector v col root (σ (D.pair h)) (Diagram.vertexOf h)] =
      (∏ h ∈ D.edgeTails,
          Real.sign (S.den h x) * hemisphereDensity (S.slope x h) (S.slope x (D.pair h))) *
        ∏ h ∈ D.edgeTails, (M h (σ h) * M (D.pair h) (σ (D.pair h)) -
          M (D.pair h) (σ h) * M h (σ (D.pair h))) := fun σ => by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun h hh => hfactor h hh _ _
  rw [Finset.sum_congr rfl fun σ _ => by rw [hsum σ, mul_left_comm], ← Finset.mul_sum,
    sum_perm_prod_minors D.pair_pair hT, hdetM]
  field_simp

/-- The density in the slopes. -/
theorem directionFormValue_eq {x : Coord t s} (hx : (system p v col root D).Regular x)
    (hdet : ((system p v col root D).matrix ((system p v col root D).slope x)).det ≠ 0) :
    D.directionFormValue D.edgeTails (point p v col root x) (velocityVector v col root) =
      |((system p v col root D).slopeDeriv x).det| *
        weightDensity p v col root D ((system p v col root D).slope x) := by
  set S := system p v col root D with hS
  have hT := Invariance.isEdgeDirection_edgeTails D
  have hden : ∀ h ∈ D.edgeTails, S.den h x ≠ 0 ∧ S.den (D.pair h) x = S.den h x := fun h hh => by
    refine ⟨hx h, ?_⟩
    simp [hS, system, tailOf_tail D hh]
  have hsolve : S.solve (S.slope x) = x := (S.eq_solve hdet hx rfl).symm
  have habs : (S.slopeDeriv x).det =
      |(S.slopeDeriv x).det| * Real.sign (S.matrix (S.slope x)).det := by
    have hpos : 0 < ∏ h, (S.den h x)⁻¹ := by
      rw [prod_eq_prod_tails D.pair_pair hT fun h => (S.den h x)⁻¹]
      refine Finset.prod_pos fun h hh => ?_
      rw [(hden h hh).2]
      exact mul_self_pos.2 (inv_ne_zero (hden h hh).1)
    rw [S.det_slopeDeriv, abs_mul, abs_of_pos hpos]
    rcases lt_or_gt_of_ne hdet with h | h
    · rw [Real.sign_of_neg h, abs_of_neg h]; ring
    · rw [Real.sign_of_pos h, abs_of_pos h]; ring
  rw [directionFormValue_eq_det p v col root D hx, weightDensity, hsolve, ← mul_assoc, ← habs,
    Finset.prod_mul_distrib]

theorem measurableSet_admissible {J : Set ℝ} (hJ : MeasurableSet J) :
    MeasurableSet (admissible p v col root D J) := by
  refine (system p v col root D).isOpen_regular.measurableSet.inter
    (((continuous_apply (A := fun _ => ℝ) (Sum.inr root)).measurable hJ).inter ?_)
  have e : {x : Coord t s | ∀ l l', col l = col l' → l < l' →
      height root l x < height root l' x} =
      ⋂ l, ⋂ l', {x | col l = col l' → l < l' → height root l x < height root l' x} := by
    ext x
    simp
  change MeasurableSet {x : Coord t s | _}
  rw [e]
  refine MeasurableSet.iInter fun l => MeasurableSet.iInter fun l' => ?_
  by_cases h : col l = col l' ∧ l < l'
  · simpa [h.1, h.2] using measurableSet_lt (SlopeSystem.continuous_affine (height root l)).measurable
      (SlopeSystem.continuous_affine (height root l')).measurable
  · convert MeasurableSet.univ
    exact eq_univ_of_forall fun x h1 h2 => absurd ⟨h1, h2⟩ h

/-- The form in the slopes is integrable. -/
theorem integrable_weightDensity : Integrable (weightDensity p v col root D) := by
  set S := system p v col root D
  have hsign : ∀ r : ℝ, |Real.sign r| ≤ 1 := fun r => by
    rcases Real.sign_apply_eq r with h | h | h <;> simp [h]
  refine (integrable_prod_hemisphereDensity D.pair_pair
    (Invariance.isEdgeDirection_edgeTails D)).mono' ?_ (ae_of_all _ fun u => ?_)
  · have hm : Measurable Real.sign :=
      Measurable.ite measurableSet_Iio measurable_const
        (Measurable.ite measurableSet_Ioi measurable_const measurable_const)
    refine ((hm.comp S.continuous_det.measurable).mul ((Finset.measurable_prod _ fun h _ =>
      hm.comp ((SlopeSystem.continuous_affine (S.den h)).measurable.comp S.measurable_solve)).mul
      (Finset.measurable_prod _ fun h _ => ?_))).aestronglyMeasurable
    exact (Continuous.comp (g := fun q : ℝ × ℝ => hemisphereDensity q.1 q.2)
      (f := fun u : Coord t s => (u h, u (D.pair h))) continuous_hemisphereDensity
      ((continuous_apply (A := fun _ => ℝ) h).prodMk
        (continuous_apply (A := fun _ => ℝ) (D.pair h)))).measurable
  · rw [Real.norm_eq_abs, weightDensity, abs_mul, abs_mul, Finset.abs_prod,
      abs_of_nonneg (Finset.prod_nonneg fun h _ => hemisphereDensity_nonneg (u h) (u (D.pair h)))]
    refine (mul_le_of_le_one_left (mul_nonneg (Finset.prod_nonneg fun _ _ => abs_nonneg _)
      (Finset.prod_nonneg fun h _ => hemisphereDensity_nonneg _ _)) (hsign _)).trans
      (mul_le_of_le_one_left (Finset.prod_nonneg fun h _ => hemisphereDensity_nonneg _ _)
        (Finset.prod_le_one (fun _ _ => abs_nonneg _) fun h _ => hsign _))

end Jacobi.Strands

end
