/-
The naturality squares of the second map of a twisted triangle from weighted counts.
-/
import Canon.Lemmas.KnotFloer.SurgeryFormula.TwistedCounts
import Canon.Lemmas.KnotFloer.SurgeryFormula.WeightedNaturalityMatrices

/-!
# Moves under the second map

The second map of a twisted triangle counts triangles of `(α, δ, β)` at the corners `θ'`.  When
`α` moves to `α'`, associativity in `(α', α, δ, β)` gives a square with the triangle maps of the
move at its top cycle, up to the rectangles.  When `β` moves to `β'`, associativity in
`(α, δ, β, β')` gives one that leaves the first complex unchanged, provided the product of each
corner with the top cycle of the move is, up to a boundary, a corner for `β'` with one label: that
label shifts the map of the move, so that the new map is the old one moved.

## Main definitions

* `KnotFloer.SurgeryFormula.firstCornerMap`, `secondCornerMap`: triangles at one fixed corner.
* `KnotFloer.SurgeryFormula.AlphaMoveInputs`, `BetaMoveInputs`: the ends and the cycles.

## Main results

* `KnotFloer.SurgeryFormula.AlphaMoveInputs.isNaturalitySquare`: the square of a move of `α`.
* `KnotFloer.SurgeryFormula.BetaMoveInputs.isNaturalitySquare`: the square of a move of `β`.
-/

noncomputable section

open scoped Manifold ContDiff
open Function HeegaardFloer HeegaardFloer.CurveFamily Set FloerAnalysis FloerAnalysis.Weighted

open FloerAnalysis.Degeneration (Gen exponent)

namespace KnotFloer.SurgeryFormula

variable (N m : ℕ) {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [Nonempty S] {d : ℕ} (a b c : Fin d → Circle → S) (w : Fin 3 → S)
  (Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
  (K : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)

/-- The triangles with the first corner fixed. -/
def firstCornerMap (θ : Gen a b) : Matrix (Gen b c) (Gen a c) (TwistedRing N m) :=
  Matrix.of fun y v => triangleSum (twistedValue N m) a b c w K θ y v

/-- The triangles with the second corner fixed. -/
def secondCornerMap (θ : Gen b c) : Matrix (Gen a b) (Gen a c) (TwistedRing N m) :=
  Matrix.of fun x v => triangleSum (twistedValue N m) a b c w K x θ v

variable {N m a b c w Jab Jbc Jac K} [Fintype (Gen a b)] [Fintype (Gen b c)] [Fintype (Gen a c)]

/-- Triangles at a cycle in the first corner commute with the discs. -/
theorem middleDifferential_mul_firstCornerMap (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (hab : Crosses a b) (hbc : Crosses b c) (hac : Crosses a c)
    (h : TriangleEnds (baseValue N) a b c w Jab Jbc Jac K) {θ : Gen a b}
    (hθ : ∀ x, discSum (twistedValue N m) a b w Jab θ x = 0) :
    middleDifferential N m b c w Jbc * firstCornerMap N m a b c w K θ =
      firstCornerMap N m a b c w K θ * middleDifferential N m a c w Jac := by
  refine Matrix.ext fun y v => ?_
  simp only [Matrix.mul_apply, middleDifferential, firstCornerMap, Matrix.of_apply]
  have hu : TriangleEnds (twistedValue N m) a b c w Jab Jbc Jac K :=
    h.of_values fun _ => weight_labelledValue_eq_zero (baseValue N) (labelStep m)
  rw [triangleSum_leibniz ha hb hc hab hbc hac hu θ y v]
  simp [hθ]

/-- Triangles at a cycle in the second corner commute with the discs. -/
theorem middleDifferential_mul_secondCornerMap (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (hab : Crosses a b) (hbc : Crosses b c) (hac : Crosses a c)
    (h : TriangleEnds (baseValue N) a b c w Jab Jbc Jac K) {θ : Gen b c}
    (hθ : ∀ y, discSum (twistedValue N m) b c w Jbc θ y = 0) :
    middleDifferential N m a b w Jab * secondCornerMap N m a b c w K θ =
      secondCornerMap N m a b c w K θ * middleDifferential N m a c w Jac := by
  refine Matrix.ext fun x v => ?_
  simp only [Matrix.mul_apply, middleDifferential, secondCornerMap, Matrix.of_apply]
  have hu : TriangleEnds (twistedValue N m) a b c w Jab Jbc Jac K :=
    h.of_values fun _ => weight_labelledValue_eq_zero (baseValue N) (labelStep m)
  rw [triangleSum_leibniz ha hb hc hab hbc hac hu x θ v]
  simp [hθ]

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- The second map commutes with the differentials. -/
theorem middleDifferential_mul_secondMap (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (hab : Crosses a b) (hbc : Crosses b c) (hac : Crosses a c)
    (h : TriangleEnds (baseValue N) a b c w Jab Jbc Jac K) {θ : ι → Gen b c}
    (hθ : ∀ k y, discSum (twistedValue N m) b c w Jbc (θ k) y = 0) :
    middleDifferential N m a b w Jab * secondMap N m a b c w K θ =
      secondMap N m a b c w K θ * labelledDifferential N m a c w Jac := by
  refine Matrix.ext fun x ⟨v, k⟩ => ?_
  have := congrFun (congrFun
    (middleDifferential_mul_secondCornerMap (m := m) ha hb hc hab hbc hac h (hθ k)) x) v
  simpa [Matrix.mul_apply, secondMap, secondCornerMap, labelledDifferential, middleDifferential,
    Fintype.sum_prod_type, Matrix.blockDiagonal_apply] using this

section Moves

variable (N m) (α α' δ β β' : Fin d → Circle → S) (w)
  (Jα'α Jαδ Jδβ Jα'δ Jαβ Jα'β Jββ' Jδβ' Jαβ' : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
  (K₁ K₂ K₃ K₄ : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
  (Jr : ℝ × ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)

/-- The rectangles of a move of `α` at its top cycle and each second corner. -/
def alphaHomotopy (θ : Gen α' α) (θ' : ι → Gen δ β) :
    Matrix (Gen α δ) (Gen α' β × ι) (TwistedRing N m) :=
  Matrix.of fun y v => rectangleSum (twistedValue N m) α' α δ β w Jr θ y (θ' v.2) v.1

/-- *The inputs of a move of `α`*: the ends for `(α', α, δ, β)` below `N`, labels zero without
`β`, and cycles at the corners. -/
structure AlphaMoveInputs (θ : Gen α' α) (θ' : ι → Gen δ β) : Prop where
  family₀ : IsCurveFamily α'
  family₁ : IsCurveFamily α
  family₂ : IsCurveFamily δ
  family₃ : IsCurveFamily β
  crosses₀₁ : Crosses α' α
  crosses₀₂ : Crosses α' δ
  crosses₀₃ : Crosses α' β
  crosses₁₂ : Crosses α δ
  crosses₁₃ : Crosses α β
  crosses₂₃ : Crosses δ β
  /-- The ends of the triangles of the move of the first complex. -/
  triangles₁ : TriangleEnds (baseValue N) α' α δ w Jα'α Jαδ Jα'δ K₁
  /-- Those of the new second map. -/
  triangles₂ : TriangleEnds (baseValue N) α' δ β w Jα'δ Jδβ Jα'β K₂
  /-- Those of the old one. -/
  triangles₃ : TriangleEnds (baseValue N) α δ β w Jαδ Jδβ Jαβ K₃
  /-- Those of the move of the second complex. -/
  triangles₄ : TriangleEnds (baseValue N) α' α β w Jα'α Jαβ Jα'β K₄
  /-- Those of the rectangles. -/
  rectangles : RectangleEnds (baseValue N) α' α δ β w Jα'α Jαδ Jδβ Jα'β K₁ K₂ K₃ K₄ Jr
  /-- The discs of the old first complex have one multiplicity at `w` and `z`. -/
  label_old : ∀ x y (t : Degeneration.Disc α δ Jαδ x y),
    exponent α δ w t.1.1 1 = exponent α δ w t.1.1 2
  /-- So do those of the new one. -/
  label_new : ∀ x y (t : Degeneration.Disc α' δ Jα'δ x y),
    exponent α' δ w t.1.1 1 = exponent α' δ w t.1.1 2
  /-- So do the triangles of the move of the first complex. -/
  label_move : ∀ y v (t : Triangle α' α δ K₁ θ y v),
    triangleExponent α' α δ w t.1.1 1 = triangleExponent α' α δ w t.1.1 2
  /-- The corner of the move is a cycle. -/
  cycle : ∀ x, discSum (twistedValue N m) α' α w Jα'α θ x = 0
  /-- So are the second corners. -/
  cycle' : ∀ k y, discSum (twistedValue N m) δ β w Jδβ (θ' k) y = 0

/-- *The inputs of a move of `β`*: the ends for `(α, δ, β, β')` below `N`, labels zero without
`β`, cycles at the corners, and the product of each corner with the top cycle of the move: the
new corner with the label `ℓ k`, up to the boundary of `e k`. -/
structure BetaMoveInputs (θ : Gen β β') (θ' : ι → Gen δ β) (θ'' : ι → Gen δ β')
    [Fintype (Gen δ β')] [DecidableEq (Gen δ β')]
    (ℓ : ι → ZMod m) (e : ι → Gen δ β' → TwistedRing N m) : Prop where
  family₀ : IsCurveFamily α
  family₁ : IsCurveFamily δ
  family₂ : IsCurveFamily β
  family₃ : IsCurveFamily β'
  crosses₀₁ : Crosses α δ
  crosses₀₂ : Crosses α β
  crosses₀₃ : Crosses α β'
  crosses₁₂ : Crosses δ β
  crosses₁₃ : Crosses δ β'
  crosses₂₃ : Crosses β β'
  /-- The ends of the triangles of the old second map. -/
  triangles₁ : TriangleEnds (baseValue N) α δ β w Jαδ Jδβ Jαβ K₁
  /-- Those of the move. -/
  triangles₂ : TriangleEnds (baseValue N) α β β' w Jαβ Jββ' Jαβ' K₂
  /-- Those of the new second map. -/
  triangles₄ : TriangleEnds (baseValue N) α δ β' w Jαδ Jδβ' Jαβ' K₄
  /-- Those of the rectangles. -/
  rectangles : RectangleEnds (baseValue N) α δ β β' w Jαδ Jδβ Jββ' Jαβ' K₁ K₂ K₃ K₄ Jr
  /-- The discs of the first complex have one multiplicity at `w` and `z`. -/
  label : ∀ x y (t : Degeneration.Disc α δ Jαδ x y),
    exponent α δ w t.1.1 1 = exponent α δ w t.1.1 2
  /-- The corner of the move is a cycle. -/
  cycle : ∀ y, discSum (twistedValue N m) β β' w Jββ' θ y = 0
  /-- So are the old second corners. -/
  cycle' : ∀ k y, discSum (twistedValue N m) δ β w Jδβ (θ' k) y = 0
  /-- And the new ones. -/
  cycle'' : ∀ k y, discSum (twistedValue N m) δ β' w Jδβ' (θ'' k) y = 0
  /-- The products. -/
  product : ∀ k q, triangleSum (twistedValue N m) δ β β' w K₃ (θ' k) θ q =
    (if q = θ'' k then AddMonoidAlgebra.single (ℓ k) 1 else 0) +
      ∑ y, e k y * discSum (twistedValue N m) δ β' w Jδβ' y q

/-- The map of a move of `β` on the copies, shifted back by the labels of the products. -/
def betaMoveMap (θ : Gen β β') (ℓ : ι → ZMod m) :
    Matrix (Gen α β × ι) (Gen α β' × ι) (TwistedRing N m) :=
  Matrix.blockDiagonal fun k =>
    (AddMonoidAlgebra.single (-ℓ k) 1 : TwistedRing N m) • secondCornerMap N m α β β' w K₂ θ

/-- The homotopy of a move of `β`: rectangles and triangles at the bounding chains. -/
def betaHomotopy [Fintype (Gen δ β')] (θ : Gen β β') (θ' : ι → Gen δ β) (ℓ : ι → ZMod m)
    (e : ι → Gen δ β' → TwistedRing N m) : Matrix (Gen α δ) (Gen α β' × ι) (TwistedRing N m) :=
  Matrix.of fun x v => (AddMonoidAlgebra.single (-ℓ v.2) 1 : TwistedRing N m) *
    (rectangleSum (twistedValue N m) α δ β β' w Jr x (θ' v.2) θ v.1 +
      ∑ y, e v.2 y * triangleSum (twistedValue N m) α δ β' w K₄ x y v.1)

variable {N m α α' δ β β' w Jα'α Jαδ Jδβ Jα'δ Jαβ Jα'β Jββ' Jδβ' Jαβ' K₁ K₂ K₃ K₄ Jr}

/-- A matrix of discs of equal multiplicities at `w` and `z` has label zero. -/
theorem isUntwisted_middleDifferential
    (hf : ∀ x y, (support (discWeight (baseValue N) α δ w Jαδ (x := x) (y := y))).Finite)
    (h : ∀ x y (t : Degeneration.Disc α δ Jαδ x y),
      exponent α δ w t.1.1 1 = exponent α δ w t.1.1 2) :
    IsUntwisted (middleDifferential N m α δ w Jαδ) := fun x y _ hℓ =>
  coeff_finsum_weight_eq_zero (finite_support_of_values
    (fun _ => weight_labelledValue_eq_zero (baseValue N) (labelStep m)) (hf x y))
    (fun t _ => h x y t) hℓ

variable [NeZero m]

namespace AlphaMoveInputs

variable {θ : Gen α' α} {θ' : ι → Gen δ β} [Fintype (Gen α' α)] [Fintype (Gen α δ)]
  [Fintype (Gen δ β)] [Fintype (Gen α' δ)] [Fintype (Gen α β)] [Fintype (Gen α' β)]
  (h : AlphaMoveInputs N m w α α' δ β Jα'α Jαδ Jδβ Jα'δ Jαβ Jα'β K₁ K₂ K₃ K₄ Jr θ θ')
include h

omit [NeZero m] in
/-- The associativity of the move. -/
theorem null :
    firstCornerMap N m α' α δ w K₁ θ * secondMap N m α' δ β w K₂ θ' +
        secondMap N m α δ β w K₃ θ' *
          Matrix.blockDiagonal (fun _ : ι => firstCornerMap N m α' α β w K₄ θ) =
      middleDifferential N m α δ w Jαδ * alphaHomotopy N m w α α' δ β Jr θ θ' +
        alphaHomotopy N m w α α' δ β Jr θ θ' * labelledDifferential N m α' β w Jα'β := by
  refine Matrix.ext fun y ⟨v, k⟩ => ?_
  have := triangleSum_assoc h.family₀ h.family₁ h.family₂ h.family₃ h.crosses₀₁ h.crosses₁₂
    h.crosses₂₃ h.crosses₀₂ h.crosses₁₃ h.crosses₀₃
    (h.rectangles.of_values fun _ => weight_labelledValue_eq_zero (baseValue N) (labelStep m))
    θ y (θ' k) v
  simp only [show labelledValue (baseValue N) (labelStep m) = twistedValue N m from rfl, h.cycle,
    h.cycle', zero_mul, Finset.sum_const_zero, zero_add, add_zero] at this
  simpa [Matrix.mul_apply, secondMap, firstCornerMap, alphaHomotopy, middleDifferential,
    labelledDifferential, Fintype.sum_prod_type, Matrix.blockDiagonal_apply] using this

/-- **The square of a move of `α`.** -/
theorem isNaturalitySquare (a₀ : Gen α β × ι → ZMod m) (a₁ : Gen α' β × ι → ZMod m) :
    IsNaturalitySquare {n : ℤ | n < N} (coefficientsAt (middleDifferential N m α δ w Jαδ))
      (coefficientsBetween (labelledDifferential N m α β w Jαβ (ι := ι)) a₀ a₀)
      (coefficientsInto (secondMap N m α δ β w K₃ θ') a₀)
      (coefficientsAt (middleDifferential N m α' δ w Jα'δ))
      (coefficientsBetween (labelledDifferential N m α' β w Jα'β (ι := ι)) a₁ a₁)
      (coefficientsInto (secondMap N m α' δ β w K₂ θ') a₁)
      (coefficientsAt (firstCornerMap N m α' α δ w K₁ θ))
      (coefficientsBetween (Matrix.blockDiagonal fun _ : ι => firstCornerMap N m α' α β w K₄ θ)
        a₀ a₁)
      (coefficientsInto (alphaHomotopy N m w α α' δ β Jr θ θ') a₁) := by
  refine isNaturalitySquare_of_matrices a₀ a₁
    (isUntwisted_middleDifferential h.triangles₃.finite_ab h.label_old)
    (isUntwisted_middleDifferential h.triangles₂.finite_ab h.label_new)
    (fun y v ℓ hℓ => coeff_finsum_weight_eq_zero (finite_support_of_values
      (fun _ => weight_labelledValue_eq_zero (baseValue N) (labelStep m))
        (h.triangles₁.finite θ y v)) (fun t _ => h.label_move y v t) hℓ)
    (middleDifferential_mul_secondMap h.family₁ h.family₂ h.family₃ h.crosses₁₂ h.crosses₂₃
      h.crosses₁₃ h.triangles₃ h.cycle')
    (middleDifferential_mul_secondMap h.family₀ h.family₂ h.family₃ h.crosses₀₂ h.crosses₂₃
      h.crosses₀₃ h.triangles₂ h.cycle')
    (middleDifferential_mul_firstCornerMap h.family₀ h.family₁ h.family₂ h.crosses₀₁ h.crosses₁₂
      h.crosses₀₂ h.triangles₁ h.cycle) ?_ h.null
  have e : ∀ (γ : Fin d → Circle → S) J, labelledDifferential N m γ β w J (ι := ι) =
      Matrix.blockDiagonal fun _ => middleDifferential N m γ β w J := fun _ _ => rfl
  rw [e α Jαβ, e α' Jα'β, ← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_mul]
  exact congrArg Matrix.blockDiagonal (funext fun _ => middleDifferential_mul_firstCornerMap
    h.family₀ h.family₁ h.family₃ h.crosses₀₁ h.crosses₁₃ h.crosses₀₃ h.triangles₄ h.cycle)

end AlphaMoveInputs

namespace BetaMoveInputs

variable [Fintype (Gen α δ)] [Fintype (Gen δ β)] [Fintype (Gen β β')] [Fintype (Gen α β)]
  [Fintype (Gen δ β')] [Fintype (Gen α β')] [DecidableEq (Gen α δ)] [DecidableEq (Gen δ β')]
  {θ : Gen β β'} {θ' : ι → Gen δ β} {θ'' : ι → Gen δ β'} {ℓ : ι → ZMod m}
  {e : ι → Gen δ β' → TwistedRing N m}
  (h : BetaMoveInputs N m w α δ β β' Jαδ Jδβ Jαβ Jββ' Jδβ' Jαβ' K₁ K₂ K₃ K₄ Jr θ θ' θ'' ℓ e)
include h

omit [NeZero m] [DecidableEq (Gen α δ)] [DecidableEq ι] [Fintype ι] in
/-- Associativity at one corner, with the product put in. -/
theorem assoc (x : Gen α δ) (v : Gen α β') (k : ι) :
    ∑ p, secondMap N m α δ β w K₁ θ' x (p, k) * secondCornerMap N m α β β' w K₂ θ p v +
        AddMonoidAlgebra.single (ℓ k) 1 * secondMap N m α δ β' w K₄ θ'' x (v, k) =
      ∑ x', middleDifferential N m α δ w Jαδ x x' *
          (rectangleSum (twistedValue N m) α δ β β' w Jr x' (θ' k) θ v +
            ∑ y, e k y * triangleSum (twistedValue N m) α δ β' w K₄ x' y v) +
        ∑ v', (rectangleSum (twistedValue N m) α δ β β' w Jr x (θ' k) θ v' +
            ∑ y, e k y * triangleSum (twistedValue N m) α δ β' w K₄ x y v') *
          middleDifferential N m α β' w Jαβ' v' v := by
  have hu : ∀ i, weight (baseValue N) i = 0 → weight (twistedValue N m) i = 0 := fun _ =>
    weight_labelledValue_eq_zero _ _
  have := triangleSum_assoc h.family₀ h.family₁ h.family₂ h.family₃ h.crosses₀₁ h.crosses₁₂
    h.crosses₂₃ h.crosses₀₂ h.crosses₁₃ h.crosses₀₃ (h.rectangles.of_values hu) x (θ' k) θ v
  simp only [h.cycle, h.cycle', zero_mul, Finset.sum_const_zero, add_zero, h.product, add_mul,
    Finset.sum_add_distrib, ite_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
  have hb : ∀ y, ∑ q, discSum (twistedValue N m) δ β' w Jδβ' y q *
        triangleSum (twistedValue N m) α δ β' w K₄ x q v =
      ∑ x', middleDifferential N m α δ w Jαδ x x' *
          triangleSum (twistedValue N m) α δ β' w K₄ x' y v +
        ∑ v', triangleSum (twistedValue N m) α δ β' w K₄ x y v' *
          middleDifferential N m α β' w Jαβ' v' v := fun y => by
    simp only [middleDifferential, Matrix.of_apply]
    rw [triangleSum_leibniz h.family₀ h.family₁ h.family₃ h.crosses₀₁ h.crosses₁₃ h.crosses₀₃
      (h.triangles₄.of_values hu) x y v, ← add_assoc, ZModModule.add_self, zero_add]
  have hsum : ∑ q, (∑ y, e k y * discSum (twistedValue N m) δ β' w Jδβ' y q) *
        triangleSum (twistedValue N m) α δ β' w K₄ x q v =
      ∑ x', middleDifferential N m α δ w Jαδ x x' *
          ∑ y, e k y * triangleSum (twistedValue N m) α δ β' w K₄ x' y v +
        ∑ v', (∑ y, e k y * triangleSum (twistedValue N m) α δ β' w K₄ x y v') *
          middleDifferential N m α β' w Jαβ' v' v := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_assoc, ← Finset.mul_sum, hb, mul_add, Finset.sum_add_distrib]
    congr 1 <;>
      (simp only [Finset.mul_sum]; rw [Finset.sum_comm];
        try exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  rw [hsum] at this
  simp only [secondMap, secondCornerMap, middleDifferential, Matrix.of_apply, mul_add, add_mul,
    Finset.sum_add_distrib] at this ⊢
  have h2 : (2 : TwistedRing N m) = 0 := by rw [← one_add_one_eq_two, ZModModule.add_self]
  linear_combination (norm := (ring_nf; simp [h2])) this

omit [NeZero m] in
/-- The associativity of the move. -/
theorem null :
    (1 : Matrix (Gen α δ) (Gen α δ) (TwistedRing N m)) * secondMap N m α δ β' w K₄ θ'' +
        secondMap N m α δ β w K₁ θ' * betaMoveMap N m w α β β' K₂ θ ℓ =
      middleDifferential N m α δ w Jαδ * betaHomotopy N m w α δ β β' K₄ Jr θ θ' ℓ e +
        betaHomotopy N m w α δ β β' K₄ Jr θ θ' ℓ e *
          labelledDifferential N m α β' w Jαβ' := by
  refine Matrix.ext fun x ⟨v, k⟩ => ?_
  have hs : (AddMonoidAlgebra.single (-ℓ k) 1 : TwistedRing N m) *
      AddMonoidAlgebra.single (ℓ k) 1 = 1 := by
    rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, mul_one, AddMonoidAlgebra.one_def]
  simp only [Matrix.add_apply, Matrix.one_mul, Matrix.mul_apply, betaMoveMap, betaHomotopy,
    labelledDifferential, Matrix.blockDiagonal_apply, Fintype.sum_prod_type,
    Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  have e := congrArg ((AddMonoidAlgebra.single (-ℓ k) 1 : TwistedRing N m) * ·) (h.assoc x v k)
  simp only [middleDifferential, Matrix.of_apply] at e ⊢
  rw [mul_add, mul_add, ← mul_assoc _ (AddMonoidAlgebra.single (ℓ k) 1), hs, one_mul,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum] at e
  rw [add_comm]
  convert e using 2
  all_goals refine Finset.sum_congr rfl fun _ _ => ?_
  all_goals ring

/-- **The square of a move of `β`**: the first complex stays. -/
theorem isNaturalitySquare (a₀ : Gen α β × ι → ZMod m) (a₁ : Gen α β' × ι → ZMod m) :
    IsNaturalitySquare {n : ℤ | n < N} (coefficientsAt (middleDifferential N m α δ w Jαδ))
      (coefficientsBetween (labelledDifferential N m α β w Jαβ (ι := ι)) a₀ a₀)
      (coefficientsInto (secondMap N m α δ β w K₁ θ') a₀)
      (coefficientsAt (middleDifferential N m α δ w Jαδ))
      (coefficientsBetween (labelledDifferential N m α β' w Jαβ' (ι := ι)) a₁ a₁)
      (coefficientsInto (secondMap N m α δ β' w K₄ θ'') a₁)
      (coefficientsAt (1 : Matrix (Gen α δ) (Gen α δ) (TwistedRing N m)))
      (coefficientsBetween (betaMoveMap N m w α β β' K₂ θ ℓ) a₀ a₁)
      (coefficientsInto (betaHomotopy N m w α δ β β' K₄ Jr θ θ' ℓ e) a₁) := by
  refine isNaturalitySquare_of_matrices a₀ a₁
    (isUntwisted_middleDifferential h.triangles₁.finite_ab h.label)
    (isUntwisted_middleDifferential h.triangles₁.finite_ab h.label)
    (fun x y i hi => by
      rw [Matrix.one_apply]
      split_ifs <;> simp [AddMonoidAlgebra.one_def, Finsupp.single_eq_of_ne hi])
    (middleDifferential_mul_secondMap h.family₀ h.family₁ h.family₂ h.crosses₀₁ h.crosses₁₂
      h.crosses₀₂ h.triangles₁ h.cycle')
    (middleDifferential_mul_secondMap h.family₀ h.family₁ h.family₃ h.crosses₀₁ h.crosses₁₃
      h.crosses₀₃ h.triangles₄ h.cycle'')
    (by rw [Matrix.one_mul, Matrix.mul_one]) ?_ h.null
  have e' : ∀ (γ : Fin d → Circle → S) J, labelledDifferential N m α γ w J (ι := ι) =
      Matrix.blockDiagonal fun _ => middleDifferential N m α γ w J := fun _ _ => rfl
  rw [e' β Jαβ, e' β' Jαβ', betaMoveMap, ← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_mul]
  refine congrArg Matrix.blockDiagonal (funext fun k => ?_)
  rw [Matrix.mul_smul, Matrix.smul_mul, middleDifferential_mul_secondCornerMap
    h.family₀ h.family₂ h.family₃ h.crosses₀₂ h.crosses₂₃ h.crosses₀₃ h.triangles₂ h.cycle]

end BetaMoveInputs

end Moves

end KnotFloer.SurgeryFormula

end
