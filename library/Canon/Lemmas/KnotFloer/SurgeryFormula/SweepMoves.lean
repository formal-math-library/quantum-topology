/-
The moves of a sweep at one corner and the change of the points at which they are read.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Plus.Jumps
import Canon.Lemmas.KnotFloer.SurgeryFormula.SweepLabels
import Canon.Lemmas.KnotFloer.SurgeryFormula.WeightedNaturalityCounts

/-!
# A move at one corner

When the product of a corner of `(δ, β)` with the cycle of a move of `β` is one corner of
`(δ, β')` with one label, associativity makes the triangles at the first corner followed by the
move differ from those at the second, moved by the label, by a boundary.  The sums do not see a
change of the points at which they are read within the regions off the curves, which lets moves
read at two basepoints be composed.  When the last of the three points is the first, the second
one sees the multiplicity less the label, so all these sums are shifted by their labels.

## Main definitions

* `KnotFloer.SurgeryFormula.labelShift`: the labels modulo zero as integers.

## Main results

* `KnotFloer.SurgeryFormula.move_identity`: the identity of a move.
* `KnotFloer.SurgeryFormula.isShifted_middleDifferential`, `isShifted_secondCornerMap`,
  `isShifted_rectangleSum`: the shifts.
* `KnotFloer.SurgeryFormula.secondCornerMap_congr`, `middleDifferential_congr`: a change of the
  points.
* `KnotFloer.SurgeryFormula.isUntwisted_secondCornerMap`, `discExponent_eq_of_isPreconnected`: no
  labels where the points of the labels lie in one region.
-/

noncomputable section

open scoped Manifold ContDiff
open Function HeegaardFloer HeegaardFloer.CurveFamily Set FloerAnalysis FloerAnalysis.Weighted
  FloerAnalysis.Surgery Manifold3

open FloerAnalysis.Degeneration (Gen exponentOf)

namespace KnotFloer.SurgeryFormula

variable {N m : ℕ} {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [Nonempty S] {d : ℕ} {a b c e : Fin d → Circle → S} {w w' : Fin 3 → S}
  {Jab Jbc Jce Jac Jae : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {K₁ K₂ K₃ K₄ K : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {Jr : ℝ × ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

/-- **A move at one corner**, with the rectangles at the corners as homotopy. -/
theorem move_identity (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hc : IsCurveFamily c)
    (he : IsCurveFamily e) (hab : Crosses a b) (hbc : Crosses b c) (hce : Crosses c e)
    (hac : Crosses a c) (hbe : Crosses b e) (hae : Crosses a e) [Fintype (Gen a b)]
    [Fintype (Gen b c)] [Fintype (Gen c e)] [Fintype (Gen a c)] [Fintype (Gen b e)]
    [Fintype (Gen a e)]
    (h : RectangleEnds (baseValue N) a b c e w Jab Jbc Jce Jae K₁ K₂ K₃ K₄ Jr) {θ : Gen b c}
    {θ₁ : Gen c e} {θ' : Gen b e} {ℓ : ZMod m}
    (hθ : ∀ y, discSum (twistedValue N m) b c w Jbc θ y = 0)
    (hθ₁ : ∀ y, discSum (twistedValue N m) c e w Jce θ₁ y = 0)
    (hprod : ∀ q [Decidable (q = θ')], triangleSum (twistedValue N m) b c e w K₃ θ θ₁ q =
      if q = θ' then AddMonoidAlgebra.single ℓ 1 else 0) :
    secondCornerMap N m a b c w K₁ θ * secondCornerMap N m a c e w K₂ θ₁ +
        (AddMonoidAlgebra.single ℓ 1 : TwistedRing N m) • secondCornerMap N m a b e w K₄ θ' =
      middleDifferential N m a b w Jab *
          (Matrix.of fun x v => rectangleSum (twistedValue N m) a b c e w Jr x θ θ₁ v) +
        (Matrix.of fun x v => rectangleSum (twistedValue N m) a b c e w Jr x θ θ₁ v) *
          middleDifferential N m a e w Jae := by
  classical
  refine Matrix.ext fun x v => ?_
  have := triangleSum_assoc ha hb hc he hab hbc hce hac hbe hae
    (h.of_values fun _ => weight_labelledValue_eq_zero (baseValue N) (labelStep m)) x θ θ₁ v
  simp only [show labelledValue (baseValue N) (labelStep m) = twistedValue N m from rfl, hθ, hθ₁,
    hprod, zero_mul, ite_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero,
    add_zero] at this
  simpa [Matrix.mul_apply, secondCornerMap, middleDifferential] using this

/-- The labels modulo zero are integers. -/
def labelShift : ZMod 0 →+ ℤ :=
  AddMonoidHom.id ℤ

/-- A sum of weights whose last exponent is the first is shifted by its labels. -/
theorem twistedCoeff_finsum_eq_zero_of_lt {T : Type*} {g : T → Fin 3 →₀ ℕ}
    (hf : (support fun t => weight (baseValue N) (g t)).Finite) (hg : ∀ t, g t 0 = g t 2) {n : ℤ}
    (hn : n < N) {ℓ : ZMod 0} (hℓ : n < labelShift ℓ) :
    twistedCoeff N n ℓ (∑ᶠ t, weight (twistedValue N 0) (g t)) = 0 := by
  rw [twistedCoeff_finsum (finite_support_of_values
    (fun _ => weight_labelledValue_eq_zero (baseValue N) (labelStep 0)) hf) hn]
  refine (congrArg Nat.cast (Nat.card_eq_zero.2 (Or.inl ⟨?_⟩))).trans Nat.cast_zero
  rintro ⟨t, h0, h⟩
  have e : ((g t 2 : ℕ) : ℤ) - ((g t 1 : ℕ) : ℤ) = labelShift ℓ := h
  rw [← hg t] at e
  omega

section Shifted

variable (hw : w 0 = w 2)

include hw

/-- **The discs are shifted by their labels.** -/
theorem isShifted_middleDifferential
    (hfin : ∀ x y, (support (discWeight (baseValue N) a b w Jab (x := x) (y := y))).Finite) :
    IsShifted labelShift (middleDifferential N 0 a b w Jab) := fun x y n ℓ hn hℓ => by
  simp only [middleDifferential, Matrix.of_apply, Weighted.discSum, discWeight]
  exact twistedCoeff_finsum_eq_zero_of_lt (hfin x y)
    (fun t => by simp [Degeneration.exponent, exponentOf, hw]) hn hℓ

/-- **The triangles are shifted by their labels.** -/
theorem isShifted_secondCornerMap {θ : Gen b c}
    (hfin : ∀ x v, (support (triangleWeight (baseValue N) a b c w K
      (x := x) (y := θ) (v := v))).Finite) :
    IsShifted labelShift (secondCornerMap N 0 a b c w K θ) := fun x v n ℓ hn hℓ => by
  simp only [secondCornerMap, Matrix.of_apply, Weighted.triangleSum, triangleWeight]
  exact twistedCoeff_finsum_eq_zero_of_lt (hfin x v)
    (fun t => by simp [triangleExponent, exponentOf, hw]) hn hℓ

/-- **The rectangles are shifted by their labels.** -/
theorem isShifted_rectangleSum {θ : Gen b c} {θ₁ : Gen c e}
    (hfin : ∀ x v, (support (rectangleWeight (baseValue N) a b c e w Jr
      (x := x) (y := θ) (z := θ₁) (v := v))).Finite) :
    IsShifted labelShift
      (Matrix.of fun x v => rectangleSum (twistedValue N 0) a b c e w Jr x θ θ₁ v) :=
  fun x v n ℓ hn hℓ => by
  simp only [Matrix.of_apply, rectangleSum, rectangleWeight]
  exact twistedCoeff_finsum_eq_zero_of_lt (hfin x v)
    (fun t => by simp [rectangleExponent, exponentOf, hw]) hn hℓ

end Shifted

/-- The coefficients of the triangles below two bounds are the same. -/
theorem twistedCoeff_secondCornerMap_bound {N' : ℕ} {θ : Gen b c}
    (hf : ∀ x v, (support (triangleWeight (baseValue N) a b c w K
      (x := x) (y := θ) (v := v))).Finite)
    (hf' : ∀ x v, (support (triangleWeight (baseValue N') a b c w K
      (x := x) (y := θ) (v := v))).Finite)
    (x : Gen a b) (v : Gen a c) {n : ℤ} (hn : n < N) (hn' : n < N') (ℓ : ZMod m) :
    twistedCoeff N n ℓ (secondCornerMap N m a b c w K θ x v) =
      twistedCoeff N' n ℓ (secondCornerMap N' m a b c w K θ x v) := by
  simp only [secondCornerMap, Matrix.of_apply, Weighted.triangleSum, triangleWeight]
  rw [twistedCoeff_finsum (finite_support_of_values
      (fun _ => weight_labelledValue_eq_zero (baseValue N) (labelStep m)) (hf x v)) hn,
    twistedCoeff_finsum (finite_support_of_values
      (fun _ => weight_labelledValue_eq_zero (baseValue N') (labelStep m)) (hf' x v)) hn']

/-- The coefficients of the discs below two bounds are the same. -/
theorem twistedCoeff_middleDifferential_bound {N' : ℕ}
    (hf : ∀ x y, (support (discWeight (baseValue N) a b w Jab (x := x) (y := y))).Finite)
    (hf' : ∀ x y, (support (discWeight (baseValue N') a b w Jab (x := x) (y := y))).Finite)
    (x y : Gen a b) {n : ℤ} (hn : n < N) (hn' : n < N') (ℓ : ZMod m) :
    twistedCoeff N n ℓ (middleDifferential N m a b w Jab x y) =
      twistedCoeff N' n ℓ (middleDifferential N' m a b w Jab x y) := by
  simp only [middleDifferential, Matrix.of_apply, Weighted.discSum, discWeight]
  rw [twistedCoeff_finsum (finite_support_of_values
      (fun _ => weight_labelledValue_eq_zero (baseValue N) (labelStep m)) (hf x y)) hn,
    twistedCoeff_finsum (finite_support_of_values
      (fun _ => weight_labelledValue_eq_zero (baseValue N') (labelStep m)) (hf' x y)) hn']

/-- A class of triangles has one multiplicity at points of one preconnected set off the curves. -/
theorem isTriangleMultiplicity_iff_of_isPreconnected (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) {T : Set S} (hT : IsPreconnected T)
    (hTC : T ⊆ (circleSet a ∪ circleSet b ∪ circleSet c)ᶜ) {p p' : S} (hp : p ∈ T) (hp' : p' ∈ T)
    {x y v : SymmetricProductSpace S d}
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v) (i : ℤ) :
    IsTriangleMultiplicity p ψ i ↔ IsTriangleMultiplicity p' ψ i := by
  obtain ⟨f, hdom, hmult⟩ := Plus.exists_triangleDomain ha hb hc ψ
  have h := fun {r : S} (hr : r ∈ T) => not_or.1 (hTC hr)
  rw [hmult p (not_or.1 (h hp).1).1 (not_or.1 (h hp).1).2 (h hp).2,
    hmult p' (not_or.1 (h hp').1).1 (not_or.1 (h hp').1).2 (h hp').2,
    Plus.eq_of_isPreconnected (Plus.constant_of_isTriangleDomain hdom) hT hTC hp hp']

/-- A class of discs has one multiplicity at points of one preconnected set off the curves. -/
theorem isClassMultiplicity_iff_of_isPreconnected (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    {T : Set S} (hT : IsPreconnected T) (hTC : T ⊆ (circleSet a ∪ circleSet b)ᶜ) {p p' : S}
    (hp : p ∈ T) (hp' : p' ∈ T) {x y : SymmetricProductSpace S d}
    (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y) (i : ℤ) :
    IsClassMultiplicity (range ∘ a) (range ∘ b) p φ i ↔
      IsClassMultiplicity (range ∘ a) (range ∘ b) p' φ i := by
  obtain ⟨f, hconst, -, -, hmult⟩ := Plus.exists_discDomain ha hb φ
  have h := fun {r : S} (hr : r ∈ T) => not_or.1 (hTC hr)
  rw [hmult p (h hp).1 (h hp).2, hmult p' (h hp').1 (h hp').2,
    Plus.eq_of_isPreconnected hconst hT hTC hp hp']

/-- **The triangles do not see a change of the points in the regions.** -/
theorem secondCornerMap_congr (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hc : IsCurveFamily c)
    (h : ∀ r, w r = w' r ∨ ∃ T : Set S, IsPreconnected T ∧
      T ⊆ (circleSet a ∪ circleSet b ∪ circleSet c)ᶜ ∧ w r ∈ T ∧ w' r ∈ T) (θ : Gen b c) :
    secondCornerMap N m a b c w K θ = secondCornerMap N m a b c w' K θ := by
  refine Matrix.ext fun x v => finsum_congr fun t => congrArg (weight (twistedValue N m))
    (congrArg exponentOf (funext fun r => funext fun i => propext ?_))
  rcases h r with e | ⟨T, hT, hTC, hr, hr'⟩
  · rw [e]
  · exact isTriangleMultiplicity_iff_of_isPreconnected ha hb hc hT hTC hr hr' t.1.1 i

/-- **The discs do not see a change of the points in the regions.** -/
theorem middleDifferential_congr (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (h : ∀ r, w r = w' r ∨ ∃ T : Set S, IsPreconnected T ∧
      T ⊆ (circleSet a ∪ circleSet b)ᶜ ∧ w r ∈ T ∧ w' r ∈ T) :
    middleDifferential N m a b w Jab = middleDifferential N m a b w' Jab := by
  refine Matrix.ext fun x y => finsum_congr fun t => congrArg (weight (twistedValue N m))
    (congrArg exponentOf (funext fun r => funext fun i => propext ?_))
  rcases h r with e | ⟨T, hT, hTC, hr, hr'⟩
  · rw [e]
  · exact isClassMultiplicity_iff_of_isPreconnected ha hb hT hTC hr hr' t.1.1 i

variable {T : Set S}

/-- **Triangles have label zero** when the points of the labels lie in one region. -/
theorem isUntwisted_secondCornerMap (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (hT : IsPreconnected T)
    (hTC : T ⊆ (circleSet a ∪ circleSet b ∪ circleSet c)ᶜ) (h₁ : w 1 ∈ T) (h₂ : w 2 ∈ T)
    {θ : Gen b c}
    (hfin : ∀ x v, (support (triangleWeight (baseValue N) a b c w K
      (x := x) (y := θ) (v := v))).Finite) :
    IsUntwisted (secondCornerMap N m a b c w K θ) := fun x v ℓ hℓ =>
  coeff_finsum_weight_eq_zero (finite_support_of_values
    (fun _ => weight_labelledValue_eq_zero (baseValue N) (labelStep m)) (hfin x v)) (fun t _ => by
      simp only [triangleExponent, exponentOf, Finsupp.equivFunOnFinite_symm_apply_apply]
      exact congrArg (fun P : ℤ → Prop => (Classical.epsilon P).toNat) (funext fun i => propext
        (isTriangleMultiplicity_iff_of_isPreconnected ha hb hc hT hTC h₁ h₂ t.1.1 i))) hℓ

/-- **Discs have label zero** when the points of the labels lie in one region. -/
theorem discExponent_eq_of_isPreconnected (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hT : IsPreconnected T) (hTC : T ⊆ (circleSet a ∪ circleSet b)ᶜ) (h₁ : w 1 ∈ T) (h₂ : w 2 ∈ T)
    {x y : Gen a b} (φ : Degeneration.Cls a b x y) :
    Degeneration.exponent a b w φ 1 = Degeneration.exponent a b w φ 2 := by
  simp only [Degeneration.exponent, exponentOf, Finsupp.equivFunOnFinite_symm_apply_apply]
  exact congrArg (fun P : ℤ → Prop => (Classical.epsilon P).toNat) (funext fun i => propext
    (isClassMultiplicity_iff_of_isPreconnected ha hb hT hTC h₁ h₂ φ i))

end KnotFloer.SurgeryFormula

end
