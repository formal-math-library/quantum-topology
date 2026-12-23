/-
First properties of the Kontsevich integral: its terms of degree zero and one, invertibility for
knots, the numbers of critical points of some Morse links, and the term of degree two of a hump.
-/
import Canon.Kontsevich.Integral
import Canon.Lemmas.Kontsevich.MorseLinks
import Canon.Lemmas.Kontsevich.HopfPairing
import Canon.Lemmas.Kontsevich.HumpCross
import Canon.Lemmas.ChordDiagram.Completion
import Canon.Lemmas.ChordDiagram.Degree
import Canon.Lemmas.ChordDiagram.Functional
import Mathlib.MeasureTheory.Integral.Pi

/-!
# First properties of the Kontsevich integral

* `Kontsevich.integral_apply_zero`: the Kontsevich integral of any link begins with the diagram
  without chords.
* `Kontsevich.isUnit_integral`: the Kontsevich integral of a knot is invertible in the completed
  algebra of chord diagrams.
* `Kontsevich.integral_knot_apply_one`: the Kontsevich integral of a knot has no term of degree
  one.
* `Kontsevich.numCritical_roundUnknot`, `Kontsevich.numCritical_of_height_eq_humpHeight`: the
  numbers of critical points of the round unknot and of the hump.
* `Kontsevich.integral_apply_two_of_eq_hump`: the term of degree two of the Kontsevich integral of
  a knot with the height and the complex coordinate of the hump is `1/24` times the diagram of two
  crossing chords; `Kontsevich.integral_ne_one_of_eq_hump`: its integral is not the unit.
* `ChordDiagram.Completed.mul_apply_low`: the terms of degree at most two of a product of two
  series that begin `1 + 0 + ⋯`.
-/

open scoped Manifold

noncomputable section

namespace Kontsevich

open ChordDiagram MeasureTheory

variable {n : ℕ}

theorem ofEndpoints_zero (e : Fin 0 → Bool → Fin n × ℝ) :
    ofEndpoints e = OnCircles.mk (fun _ => []) isCode_empty := by
  unfold ofEndpoints
  congr 1

/-- In degree zero the only diagram with a non-zero coefficient is the empty one, and its
coefficient is one. -/
theorem coefficient_zero
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (D : OnCircles n) :
    integral.coefficient L 0 D = if D = OnCircles.mk (fun _ => []) isCode_empty then 1 else 0 := by
  unfold integral.coefficient
  rw [pow_zero, one_mul]
  have hset :
      {τ : Fin 0 → ℝ | StrictAnti τ ∧ ∀ j, integral.IsRegularLevel L (τ j)} = Set.univ := by
    ext τ
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨fun i => i.elim0, fun j => j.elim0⟩
  rw [hset, Measure.restrict_univ]
  have hint : ∀ τ : Fin 0 → ℝ,
      (∑ᶠ P ∈ {P : Fin 0 → (Fin n × ℝ) × (Fin n × ℝ) |
          (∀ j, integral.IsChord L (τ j) (P j)) ∧
            ofEndpoints (fun j b => bif b then (P j).2 else (P j).1) = D},
        ∏ j, (integral.sign L (P j).1 * integral.sign L (P j).2 * integral.chordForm L (P j)))
      = if D = OnCircles.mk (fun _ => []) isCode_empty then 1 else 0 := by
    intro τ
    by_cases hD : D = OnCircles.mk (fun _ => []) isCode_empty
    · rw [if_pos hD]
      have : {P : Fin 0 → (Fin n × ℝ) × (Fin n × ℝ) | (∀ j, integral.IsChord L (τ j) (P j)) ∧
          ofEndpoints (fun j b => bif b then (P j).2 else (P j).1) = D} = Set.univ := by
        ext P
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact ⟨fun j => j.elim0, by rw [ofEndpoints_zero, hD]⟩
      rw [this, finsum_mem_univ,
        finsum_eq_single _ (default : Fin 0 → (Fin n × ℝ) × (Fin n × ℝ))]
      · simp
      · intro P hP
        exact absurd (Subsingleton.elim P default) hP
    · rw [if_neg hD]
      have : {P : Fin 0 → (Fin n × ℝ) × (Fin n × ℝ) | (∀ j, integral.IsChord L (τ j) (P j)) ∧
          ofEndpoints (fun j b => bif b then (P j).2 else (P j).1) = D} = ∅ := by
        ext P
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro _ h
        exact hD (by rw [← h, ofEndpoints_zero])
      rw [this, finsum_mem_empty]
  simp only [hint]
  have hv : (volume : Measure (Fin 0 → ℝ)) = Measure.dirac (fun i => i.elim0) := by
    rw [volume_pi]
    exact Measure.pi_of_empty _ _
  rw [integral_const, hv]
  simp

/-- The Kontsevich integral of any link begins with the diagram without chords, with
coefficient one. -/
theorem integral_apply_zero
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    (integral L 0 : ReducedSpace ℂ n)
      = ReducedSpace.of ℂ (OnCircles.mk (fun _ => []) isCode_empty) := by
  change integral.term L 0 = _
  unfold integral.term
  have h0 : (OnCircles.mk (fun _ : Fin n => ([] : List ℕ)) isCode_empty).order = 0 := by
    rw [OnCircles.order_mk]
    simp
  rw [finsum_eq_single _ (OnCircles.mk (fun _ => []) isCode_empty)]
  · rw [finsum_eq_if, if_pos h0, coefficient_zero, if_pos rfl, one_smul]
  · intro D hD
    rw [coefficient_zero, if_neg hD, zero_smul, finsum_zero]

/-- The Kontsevich integral of a knot begins with the unit of the algebra of chord diagrams. -/
theorem integral_knot_apply_zero
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    (integral K 0 : ReducedSpace ℂ 1) = 1 := by
  rw [integral_apply_zero, ReducedSpace.one_eq_of]

/-- The Kontsevich integral of a knot is invertible in the completed algebra of chord diagrams on
a circle. -/
theorem isUnit_integral
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    IsUnit (integral K) :=
  Completed.isUnit_of_apply_zero _ (integral_knot_apply_zero K)

/-- The Kontsevich integral of a knot has no term of degree one: the only chord diagram with one
chord on a circle has an isolated chord. -/
theorem integral_knot_apply_one
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    (integral K 1 : ReducedSpace ℂ 1) = 0 := by
  change integral.term K 1 = 0
  unfold integral.term
  apply finsum_eq_zero_of_forall_eq_zero
  intro D
  rw [finsum_eq_if]
  split_ifs with h
  · rw [ReducedSpace.of_eq_zero_of_hasIsolatedChord ℂ (hasIsolatedChord_of_order_eq_one h),
      smul_zero]
  · rfl

/-- The height has two critical points on the round unknot, its highest and its lowest point. -/
theorem numCritical_roundUnknot : numCritical roundUnknot 0 = 2 := by
  unfold numCritical
  rw [deriv_height_roundUnknot]
  exact ncard_critical_cos_Ico

/-- The height has four critical points on a knot whose height is that of the hump,
`s ↦ sin s + cos² s - 1/2`: two maxima and two minima. -/
theorem numCritical_of_height_eq_humpHeight
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (h : K.height 0 = humpHeight) : numCritical K 0 = 4 := by
  unfold numCritical
  rw [h]
  exact ncard_critical_humpHeight_Ico

/-- The coefficient of the diagram of two crossing chords in the Kontsevich integral of a knot
with the height `sin s + cos² s - 1/2` and the complex coordinate `cos s` of the hump
is `1/24`. -/
theorem coefficient_cross_of_eq_hump
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hh : ∀ i, K.height i = humpHeight) (hz : ∀ i s, integral.planar K i s = (Real.cos s : ℂ)) :
    integral.coefficient K 2 (OnCircles.mk ![[0, 1, 0, 1]] (by decide)) = 1 / 24 := by
  have key := integral_cross_of_eq_hump K.height (integral.planar K) hh hz (by decide)
  unfold integral.coefficient
  simp only [integral.IsRegularLevel, integral.IsChord, integral.sign, integral.slope,
    integral.chordForm]
  rw [key]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  field_simp
  rw [Complex.I_sq]
  ring

/-- The term of degree two of the Kontsevich integral of a knot with the height and the complex
coordinate of the hump is `1/24` times the diagram of two crossing chords: the other diagrams with
two chords on a circle have an isolated chord. -/
theorem integral_apply_two_of_eq_hump
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hh : ∀ i, K.height i = humpHeight) (hz : ∀ i s, integral.planar K i s = (Real.cos s : ℂ)) :
    (integral K 2 : ReducedSpace ℂ 1)
      = (1 / 24 : ℂ) • ReducedSpace.of ℂ (OnCircles.mk ![[0, 1, 0, 1]] (by decide)) := by
  change integral.term K 2 = _
  unfold integral.term
  have key : ∀ D ∈ OnCircles.ofOrder 1 2,
      D = OnCircles.mk ![[0, 1, 0, 1]] (by decide) ∨ D.HasIsolatedChord := by decide
  rw [finsum_eq_single _ (OnCircles.mk ![[0, 1, 0, 1]] (by decide))]
  · rw [finsum_eq_if, if_pos (by decide), coefficient_cross_of_eq_hump K hh hz]
  · intro D hD
    rw [finsum_eq_if]
    split_ifs with h'
    · rcases key D (OnCircles.mem_ofOrder.2 h') with h'' | h''
      · exact absurd h'' hD
      · rw [ReducedSpace.of_eq_zero_of_hasIsolatedChord ℂ h'', smul_zero]
    · rfl

/-- The term of degree two of the Kontsevich integral of a knot with the height and the complex
coordinate of the hump is not zero. -/
theorem integral_apply_two_ne_zero_of_eq_hump
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hh : ∀ i, K.height i = humpHeight) (hz : ∀ i s, integral.planar K i s = (Real.cos s : ℂ)) :
    (integral K 2 : ReducedSpace ℂ 1) ≠ 0 := by
  rw [integral_apply_two_of_eq_hump K hh hz]
  exact smul_ne_zero (by norm_num) (ReducedSpace.of_cross_ne_zero ℂ _)

/-- The Kontsevich integral of a knot with the height and the complex coordinate of the hump is
not the unit of the completed algebra of chord diagrams. -/
theorem integral_ne_one_of_eq_hump
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hh : ∀ i, K.height i = humpHeight) (hz : ∀ i s, integral.planar K i s = (Real.cos s : ℂ)) :
    integral K ≠ 1 := by
  intro h
  apply integral_apply_two_ne_zero_of_eq_hump K hh hz
  rw [h, Completed.one_apply, if_neg (by norm_num)]

end Kontsevich

namespace ChordDiagram

variable {R : Type*} [CommRing R]

/-- The terms of degree at most two of a product of two series of chord diagrams on a circle that
begin `1 + 0 + ⋯`: the product begins `1 + 0 + ⋯` and its term of degree two is the sum of the
two terms of degree two. -/
theorem Completed.mul_apply_low {x y : Completed R 1} (hx0 : (x 0 : ReducedSpace R 1) = 1)
    (hx1 : (x 1 : ReducedSpace R 1) = 0) (hy0 : (y 0 : ReducedSpace R 1) = 1)
    (hy1 : (y 1 : ReducedSpace R 1) = 0) :
    ((x * y) 0 : ReducedSpace R 1) = 1 ∧ ((x * y) 1 : ReducedSpace R 1) = 0 ∧
      ((x * y) 2 : ReducedSpace R 1) = x 2 + y 2 := by
  have e0 : Finset.antidiagonal 0 = {((0 : ℕ), (0 : ℕ))} := rfl
  have e1 : Finset.antidiagonal 1 = {((0 : ℕ), (1 : ℕ)), (1, 0)} := by decide
  have e2 : Finset.antidiagonal 2 = {((0 : ℕ), (2 : ℕ)), (1, 1), (2, 0)} := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [Completed.mul_apply, e0, Finset.sum_singleton]
    dsimp only
    rw [hx0, hy0, mul_one]
  · rw [Completed.mul_apply, e1, Finset.sum_insert (by decide), Finset.sum_singleton]
    dsimp only
    rw [hx0, hy0, hx1, hy1, mul_zero, zero_mul, add_zero]
  · rw [Completed.mul_apply, e2, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    dsimp only
    rw [hx0, hy0, hx1, hy1, mul_zero, zero_add, one_mul, mul_one, add_comm]

end ChordDiagram

end
