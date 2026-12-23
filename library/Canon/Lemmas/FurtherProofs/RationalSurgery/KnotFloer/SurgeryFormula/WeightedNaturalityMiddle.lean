/-
The naturality square of a move of the middle family of the second map of a twisted triangle.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.WeightedNaturalityCounts
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.WeightedNaturalityMatrices

/-!
# Moves of the middle family

The second map of a twisted triangle counts triangles of `(α, δ, β)` at the corners `θ'`.  When
`δ` moves to `δ'`, for instance by one turn about the meridian, let a sum of corners of `(δ, δ')`
be a cycle whose product with each corner `θ'' k` of `(δ', β)` is `θ' k` with one label, up to a
boundary.  Associativity in `(α, δ, δ', β)` then gives a square: the first complexes map by the
triangles at the cycle, the copies only change their labels.

## Main definitions

* `KnotFloer.SurgeryFormula.MiddleMoveInputs`: the ends, the cycles and the products.

## Main results

* `KnotFloer.SurgeryFormula.MiddleMoveInputs.isNaturalitySquare`: the square.
-/

noncomputable section

open scoped Manifold ContDiff
open Function HeegaardFloer HeegaardFloer.CurveFamily Set FloerAnalysis FloerAnalysis.Weighted
open FloerAnalysis.Degeneration (Gen exponent)

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

variable (N m : ℕ) {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [Nonempty S] {d : ℕ} (α δ δ' β : Fin d → Circle → S) (w : Fin 3 → S)
  (Jαδ Jδδ' Jδ'β Jαδ' Jδβ Jαβ : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
  (K₁ K₂ K₃ K₄ : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
  (Jr : ℝ × ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
  {κ ι : Type*} [Fintype κ] [DecidableEq ι] [Fintype ι]

/-- *The inputs of a move of the middle family*: the ends for `(α, δ, δ', β)` below `N`, labels
zero without `β`, a cycle of `(δ, δ')` as a sum of corners, cycles at the corners, and the product
of that cycle with each new corner: the old corner with the label `ℓ k`, up to the boundary of
`e k`. -/
structure MiddleMoveInputs (θ : κ → Gen δ δ') (θ' : ι → Gen δ β) (θ'' : ι → Gen δ' β)
    [Fintype (Gen δ δ')] [Fintype (Gen δ β)] [DecidableEq (Gen δ β)] (ℓ : ι → ZMod m)
    (e : ι → Gen δ β → TwistedRing N m) : Prop where
  family₀ : IsCurveFamily α
  family₁ : IsCurveFamily δ
  family₂ : IsCurveFamily δ'
  family₃ : IsCurveFamily β
  crosses₀₁ : Crosses α δ
  crosses₀₂ : Crosses α δ'
  crosses₀₃ : Crosses α β
  crosses₁₂ : Crosses δ δ'
  crosses₁₃ : Crosses δ β
  crosses₂₃ : Crosses δ' β
  /-- The ends of the triangles of the move. -/
  triangles₁ : TriangleEnds (baseValue N) α δ δ' w Jαδ Jδδ' Jαδ' K₁
  /-- Those of the new second map. -/
  triangles₂ : TriangleEnds (baseValue N) α δ' β w Jαδ' Jδ'β Jαβ K₂
  /-- Those of the old one. -/
  triangles₄ : TriangleEnds (baseValue N) α δ β w Jαδ Jδβ Jαβ K₄
  /-- Those of the rectangles. -/
  rectangles : RectangleEnds (baseValue N) α δ δ' β w Jαδ Jδδ' Jδ'β Jαβ K₁ K₂ K₃ K₄ Jr
  /-- The discs of the old first complex have one multiplicity at the two label points. -/
  label_old : ∀ x y (t : Degeneration.Disc α δ Jαδ x y),
    exponent α δ w t.1.1 1 = exponent α δ w t.1.1 2
  /-- So do those of the new one. -/
  label_new : ∀ x y (t : Degeneration.Disc α δ' Jαδ' x y),
    exponent α δ' w t.1.1 1 = exponent α δ' w t.1.1 2
  /-- So do the triangles of the move. -/
  label_move : ∀ i x v (t : Triangle α δ δ' K₁ x (θ i) v),
    triangleExponent α δ δ' w t.1.1 1 = triangleExponent α δ δ' w t.1.1 2
  /-- The corners of the move sum to a cycle. -/
  cycle : ∀ y, ∑ i, discSum (twistedValue N m) δ δ' w Jδδ' (θ i) y = 0
  /-- The old second corners are cycles. -/
  cycle' : ∀ k y, discSum (twistedValue N m) δ β w Jδβ (θ' k) y = 0
  /-- So are the new ones. -/
  cycle'' : ∀ k y, discSum (twistedValue N m) δ' β w Jδ'β (θ'' k) y = 0
  /-- The products. -/
  product : ∀ k q, ∑ i, triangleSum (twistedValue N m) δ δ' β w K₃ (θ i) (θ'' k) q =
    (if q = θ' k then AddMonoidAlgebra.single (ℓ k) 1 else 0) +
      ∑ y, e k y * discSum (twistedValue N m) δ β w Jδβ y q

/-- The map of the first complexes: triangles at the cycle of the move. -/
def middleMoveMap (θ : κ → Gen δ δ') : Matrix (Gen α δ) (Gen α δ') (TwistedRing N m) :=
  Matrix.of fun x v => ∑ i, triangleSum (twistedValue N m) α δ δ' w K₁ x (θ i) v

/-- The map of the copies: their labels. -/
def middleCopyMap [DecidableEq (Gen α β)] (ℓ : ι → ZMod m) :
    Matrix (Gen α β × ι) (Gen α β × ι) (TwistedRing N m) :=
  Matrix.diagonal fun v => AddMonoidAlgebra.single (ℓ v.2) 1

/-- The homotopy: rectangles and triangles at the bounding chains. -/
def middleHomotopy [Fintype (Gen δ β)] (θ : κ → Gen δ δ') (θ'' : ι → Gen δ' β)
    (e : ι → Gen δ β → TwistedRing N m) : Matrix (Gen α δ) (Gen α β × ι) (TwistedRing N m) :=
  Matrix.of fun x v => ∑ i, rectangleSum (twistedValue N m) α δ δ' β w Jr x (θ i) (θ'' v.2) v.1 +
    ∑ y, e v.2 y * triangleSum (twistedValue N m) α δ β w K₄ x y v.1

variable {N m α δ δ' β w Jαδ Jδδ' Jδ'β Jαδ' Jδβ Jαβ K₁ K₂ K₃ K₄ Jr}
  [Fintype (Gen α δ)] [Fintype (Gen δ δ')] [Fintype (Gen δ' β)] [Fintype (Gen α δ')]
  [Fintype (Gen δ β)] [Fintype (Gen α β)] [DecidableEq (Gen δ β)] [DecidableEq (Gen α β)]
  {θ : κ → Gen δ δ'} {θ' : ι → Gen δ β} {θ'' : ι → Gen δ' β} {ℓ : ι → ZMod m}
  {e : ι → Gen δ β → TwistedRing N m}
  (h : MiddleMoveInputs N m α δ δ' β w Jαδ Jδδ' Jδ'β Jαδ' Jδβ Jαβ K₁ K₂ K₃ K₄ Jr θ θ' θ'' ℓ e)

include h

namespace MiddleMoveInputs

omit [DecidableEq ι] [Fintype ι] [DecidableEq (Gen α β)] in
/-- Associativity at one corner, with the product put in. -/
theorem assoc (x : Gen α δ) (v : Gen α β) (k : ι) :
    ∑ p, middleMoveMap N m α δ δ' w K₁ θ x p * secondMap N m α δ' β w K₂ θ'' p (v, k) +
        AddMonoidAlgebra.single (ℓ k) 1 * secondMap N m α δ β w K₄ θ' x (v, k) =
      ∑ x', middleDifferential N m α δ w Jαδ x x' *
          middleHomotopy N m α δ δ' β w K₄ Jr θ θ'' e x' (v, k) +
        ∑ v', middleHomotopy N m α δ δ' β w K₄ Jr θ θ'' e x (v', k) *
          middleDifferential N m α β w Jαβ v' v := by
  have hu : ∀ i, weight (baseValue N) i = 0 → weight (twistedValue N m) i = 0 := fun _ =>
    weight_labelledValue_eq_zero _ _
  -- associativity at each corner of the cycle, summed
  have hsum : ∑ i, (∑ p, triangleSum (twistedValue N m) α δ δ' w K₁ x (θ i) p *
          triangleSum (twistedValue N m) α δ' β w K₂ p (θ'' k) v) +
        ∑ q, (∑ i, triangleSum (twistedValue N m) δ δ' β w K₃ (θ i) (θ'' k) q) *
          triangleSum (twistedValue N m) α δ β w K₄ x q v =
      ∑ i, (∑ x', discSum (twistedValue N m) α δ w Jαδ x x' *
            rectangleSum (twistedValue N m) α δ δ' β w Jr x' (θ i) (θ'' k) v +
          ∑ v', rectangleSum (twistedValue N m) α δ δ' β w Jr x (θ i) (θ'' k) v' *
            discSum (twistedValue N m) α β w Jαβ v' v) := by
    have hd : ∑ i, ∑ y', discSum (twistedValue N m) δ δ' w Jδδ' (θ i) y' *
        rectangleSum (twistedValue N m) α δ δ' β w Jr x y' (θ'' k) v = 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun y' _ => by rw [← Finset.sum_mul, h.cycle, zero_mul]
    have key := fun i => triangleSum_assoc h.family₀ h.family₁ h.family₂ h.family₃ h.crosses₀₁
      h.crosses₁₂ h.crosses₂₃ h.crosses₀₂ h.crosses₁₃ h.crosses₀₃ (h.rectangles.of_values hu)
      x (θ i) (θ'' k) v
    have := Finset.sum_congr (rfl : (Finset.univ : Finset κ) = Finset.univ) fun i _ => key i
    simp only [h.cycle'', zero_mul, Finset.sum_const_zero, add_zero, Finset.sum_add_distrib,
      hd] at this
    simp only [Finset.sum_mul, Finset.sum_add_distrib]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Gen δ β)))]
    exact this
  simp only [h.product, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at hsum
  -- the boundary of the bounding chain
  have hb : ∀ y, ∑ q, discSum (twistedValue N m) δ β w Jδβ y q *
        triangleSum (twistedValue N m) α δ β w K₄ x q v =
      ∑ x', middleDifferential N m α δ w Jαδ x x' *
          triangleSum (twistedValue N m) α δ β w K₄ x' y v +
        ∑ v', triangleSum (twistedValue N m) α δ β w K₄ x y v' *
          middleDifferential N m α β w Jαβ v' v := fun y => by
    simp only [middleDifferential, Matrix.of_apply]
    rw [triangleSum_leibniz h.family₀ h.family₁ h.family₃ h.crosses₀₁ h.crosses₁₃ h.crosses₀₃
      (h.triangles₄.of_values hu) x y v, ← add_assoc, ZModModule.add_self, zero_add]
  have he : ∑ q, (∑ y, e k y * discSum (twistedValue N m) δ β w Jδβ y q) *
        triangleSum (twistedValue N m) α δ β w K₄ x q v =
      ∑ x', middleDifferential N m α δ w Jαδ x x' *
          ∑ y, e k y * triangleSum (twistedValue N m) α δ β w K₄ x' y v +
        ∑ v', (∑ y, e k y * triangleSum (twistedValue N m) α δ β w K₄ x y v') *
          middleDifferential N m α β w Jαβ v' v := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_assoc, ← Finset.mul_sum, hb, mul_add, Finset.sum_add_distrib]
    congr 1 <;>
      (simp only [Finset.mul_sum]; rw [Finset.sum_comm];
        try exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  rw [he] at hsum
  simp only [middleMoveMap, middleHomotopy, secondMap, middleDifferential, Matrix.of_apply,
    Finset.sum_mul, Finset.mul_sum, mul_add, add_mul, Finset.sum_add_distrib] at hsum ⊢
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Gen α δ')))]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Gen α δ))) (t := (Finset.univ : Finset κ)),
    Finset.sum_comm (s := (Finset.univ : Finset (Gen α β))) (t := (Finset.univ : Finset κ))]
  have h2 : (2 : TwistedRing N m) = 0 := by rw [← one_add_one_eq_two, ZModModule.add_self]
  linear_combination (norm := (ring_nf; simp [h2])) hsum

/-- The associativity of the move. -/
theorem null :
    middleMoveMap N m α δ δ' w K₁ θ * secondMap N m α δ' β w K₂ θ'' +
        secondMap N m α δ β w K₄ θ' * middleCopyMap N m α β ℓ =
      middleDifferential N m α δ w Jαδ * middleHomotopy N m α δ δ' β w K₄ Jr θ θ'' e +
        middleHomotopy N m α δ δ' β w K₄ Jr θ θ'' e *
          labelledDifferential N m α β w Jαβ := by
  refine Matrix.ext fun x ⟨v, k⟩ => ?_
  have := h.assoc x v k
  rw [Matrix.add_apply, middleCopyMap, Matrix.mul_diagonal, mul_comm (secondMap N m α δ β w K₄ θ'
    x (v, k))]
  simp only [Matrix.add_apply, Matrix.mul_apply, labelledDifferential, Matrix.blockDiagonal_apply,
    Fintype.sum_prod_type, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Matrix.of_apply, middleDifferential] at this ⊢
  exact this

omit [Fintype (Gen α δ)] [Fintype (Gen δ' β)] [Fintype (Gen α δ')] [Fintype (Gen α β)]
  [DecidableEq ι] [Fintype ι] [DecidableEq (Gen α β)] in
/-- The map of the move has the label zero. -/
theorem isUntwisted_move : IsUntwisted (middleMoveMap N m α δ δ' w K₁ θ) := fun x v l hl => by
  simp only [middleMoveMap, Matrix.of_apply, AddMonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum,
    Finset.sum_apply]
  exact Finset.sum_eq_zero fun i _ => coeff_finsum_weight_eq_zero (finite_support_of_values
    (fun _ => weight_labelledValue_eq_zero (baseValue N) (labelStep m))
      (h.triangles₁.finite x (θ i) v)) (fun t _ => h.label_move i x v t) hl

omit [Fintype (Gen δ' β)] [Fintype (Gen α β)] [DecidableEq ι] [Fintype ι]
  [DecidableEq (Gen α β)] in
/-- The map of the move commutes with the discs. -/
theorem comm_move : middleDifferential N m α δ w Jαδ * middleMoveMap N m α δ δ' w K₁ θ =
    middleMoveMap N m α δ δ' w K₁ θ * middleDifferential N m α δ' w Jαδ' := by
  refine Matrix.ext fun x v => ?_
  simp only [Matrix.mul_apply, middleDifferential, middleMoveMap, Matrix.of_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset (Gen α δ')))]
  have key := fun i => triangleSum_leibniz h.family₀ h.family₁ h.family₂ h.crosses₀₁
    h.crosses₁₂ h.crosses₀₂ (h.triangles₁.of_values (u' := twistedValue N m) fun _ =>
      weight_labelledValue_eq_zero (baseValue N) (labelStep m)) x (θ i) v
  simp only [key, Finset.sum_add_distrib]
  rw [left_eq_add, Finset.sum_comm]
  exact Finset.sum_eq_zero fun y' _ => by rw [← Finset.sum_mul, h.cycle, zero_mul]

variable [NeZero m]

/-- **The square of a move of the middle family.** -/
theorem isNaturalitySquare (a₀ a₁ : Gen α β × ι → ZMod m) :
    IsNaturalitySquare {n : ℤ | n < N} (coefficientsAt (middleDifferential N m α δ w Jαδ))
      (coefficientsBetween (labelledDifferential N m α β w Jαβ (ι := ι)) a₀ a₀)
      (coefficientsInto (secondMap N m α δ β w K₄ θ') a₀)
      (coefficientsAt (middleDifferential N m α δ' w Jαδ'))
      (coefficientsBetween (labelledDifferential N m α β w Jαβ (ι := ι)) a₁ a₁)
      (coefficientsInto (secondMap N m α δ' β w K₂ θ'') a₁)
      (coefficientsAt (middleMoveMap N m α δ δ' w K₁ θ))
      (coefficientsBetween (middleCopyMap N m α β ℓ) a₀ a₁)
      (coefficientsInto (middleHomotopy N m α δ δ' β w K₄ Jr θ θ'' e) a₁) := by
  refine isNaturalitySquare_of_matrices a₀ a₁
    (isUntwisted_middleDifferential h.triangles₁.finite_ab h.label_old)
    (isUntwisted_middleDifferential h.triangles₂.finite_ab h.label_new)
    h.isUntwisted_move
    (middleDifferential_mul_secondMap h.family₀ h.family₁ h.family₃ h.crosses₀₁ h.crosses₁₃
      h.crosses₀₃ h.triangles₄ h.cycle')
    (middleDifferential_mul_secondMap h.family₀ h.family₂ h.family₃ h.crosses₀₂ h.crosses₂₃
      h.crosses₀₃ h.triangles₂ h.cycle'')
    h.comm_move ?_ h.null
  · refine Matrix.ext fun p q => ?_
    simp only [middleCopyMap, Matrix.mul_diagonal, Matrix.diagonal_mul, labelledDifferential,
      Matrix.blockDiagonal_apply]
    split_ifs with e'
    · rw [e', mul_comm]
    · simp

end MiddleMoveInputs

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
