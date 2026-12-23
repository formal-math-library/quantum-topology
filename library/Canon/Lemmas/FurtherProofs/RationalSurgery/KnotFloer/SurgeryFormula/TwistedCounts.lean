/-
The twisted surgery triangle from weighted counts of discs, triangles and rectangles.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Plus.WeightedValues
import Canon.Lemmas.KnotFloer.SurgeryFormula.TwistedCoefficients
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Plus.LabelledMatrices

/-!
# Twisted counts

Let four families `(α, γ, δ, β)` have a basepoint and two points `w`, `z`, and weigh a disc,
triangle or rectangle by `U` to its multiplicity at the basepoint, below `N`, with the label
`n_z - n_w` modulo `m`.  If the pairs and the triple without `β` have labels zero, finitely many
corners of `(γ, δ)` and of `(δ, β)`, one of each for every strand of a slope, are cycles and the
product of the sum of the first ones with each of the second ones is zero, then the sums at the
corners have the identities of a twisted surgery triangle below `N`, with a copy of `(α, β)` for
each of the second corners.  For a slope `p / q` with `q > 1` a single corner does not do: the
two triangles from a first corner end in copies of different strands.  A coefficient is the parity
of the number of the counted curves of its multiplicity and label.

## Main definitions

* `KnotFloer.SurgeryFormula.twistedValue`: the values at the three points.
* `KnotFloer.SurgeryFormula.TwistedInputs`: the ends and the conditions on the corners.

## Main results

* `KnotFloer.SurgeryFormula.twistedCoeff_finsum`: coefficients as numbers of curves.
* `KnotFloer.SurgeryFormula.TwistedInputs.isTwistedTriangle`: the twisted triangle.
-/

noncomputable section

open scoped Manifold ContDiff
open Function HeegaardFloer HeegaardFloer.CurveFamily Set FloerAnalysis FloerAnalysis.Weighted
  FurtherProofs.RationalSurgery.FloerAnalysis.Weighted
open FloerAnalysis.Degeneration (Gen exponent)

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

variable {N m : ℕ}

/-- The values of the multiplicity at the basepoint alone. -/
def baseValue (N : ℕ) : Fin 3 → TruncatedPolynomial N :=
  ![AdjoinRoot.root _, 1, 1]

/-- The steps of the label `n_z - n_w`. -/
def labelStep (m : ℕ) : Fin 3 → ZMod m :=
  ![0, -1, 1]

/-- *The twisted values* at the basepoint, `w` and `z`. -/
def twistedValue (N m : ℕ) : Fin 3 → TwistedRing N m :=
  labelledValue (baseValue N) (labelStep m)

/-- The twisted weight of an exponent. -/
theorem weight_twistedValue (e : Fin 3 →₀ ℕ) : weight (twistedValue N m) e =
    AddMonoidAlgebra.single ((e 2 : ZMod m) - (e 1 : ZMod m)) (AdjoinRoot.root _ ^ e 0) := by
  rw [twistedValue, weight_labelledValue]
  refine congrArg₂ _ ?_ ?_
  · simp [Fin.sum_univ_three, labelStep, sub_eq_add_neg, add_comm]
  · simp [weight, Fin.prod_univ_three, baseValue]

/-- The coefficient of a twisted weight. -/
theorem twistedCoeff_weight (e : Fin 3 →₀ ℕ) {n : ℤ} (hn : n < N) (ℓ : ZMod m) :
    twistedCoeff N n ℓ (weight (twistedValue N m) e) =
      if ((e 0 : ℤ) = n ∧ (e 2 : ZMod m) - (e 1 : ZMod m) = ℓ) then 1 else 0 := by
  rw [weight_twistedValue, twistedCoeff_apply, AddMonoidAlgebra.coeff_single]
  rcases lt_or_ge n 0 with h | h
  · rw [truncCoeff_of_neg h, if_neg fun e' => by omega]
  classical
  rw [Finsupp.single_apply]
  split_ifs with h₁ h₂ h₃
  · rw [← AdjoinRoot.mk_X, ← map_pow, truncCoeff_mk _ h hn, Polynomial.coeff_X_pow,
      if_pos (by omega)]
  · rw [← AdjoinRoot.mk_X, ← map_pow, truncCoeff_mk _ h hn, Polynomial.coeff_X_pow,
      if_neg fun e' => h₂ ⟨by omega, h₁⟩]
  · exact absurd h₃.2 h₁
  · exact map_zero _

/-- **A coefficient is a number of curves**: those of the multiplicity and the label. -/
theorem twistedCoeff_finsum {T : Type*} {g : T → Fin 3 →₀ ℕ}
    (hf : (support fun t => weight (twistedValue N m) (g t)).Finite) {n : ℤ} (hn : n < N)
    (ℓ : ZMod m) : twistedCoeff N n ℓ (∑ᶠ t, weight (twistedValue N m) (g t)) =
      (Nat.card {t // (g t 0 : ℤ) = n ∧ (g t 2 : ZMod m) - (g t 1 : ZMod m) = ℓ} : ZMod 2) := by
  classical
  set p : T → Prop := fun t => (g t 0 : ℤ) = n ∧ (g t 2 : ZMod m) - (g t 1 : ZMod m) = ℓ
  have hsub : ∀ t, p t → t ∈ hf.toFinset := fun t ht => hf.mem_toFinset.2 fun h0 => by
    have := twistedCoeff_weight (g t) hn ℓ
    simp only at h0
    rw [if_pos ht, h0, map_zero] at this
    exact zero_ne_one this
  rw [AddMonoidHom.map_finsum _ hf, finsum_eq_sum_of_support_subset _ (s := hf.toFinset)
    fun t ht => hf.mem_toFinset.2 fun h0 => ht (by simp only at h0 ⊢; rw [h0, map_zero]),
    Finset.sum_congr rfl fun t _ => twistedCoeff_weight (g t) hn ℓ, Finset.sum_boole]
  exact congrArg Nat.cast
    (Nat.subtype_card _ fun t => by simp only [Finset.mem_filter]; exact ⟨And.right, fun h =>
      ⟨hsub t h, h⟩⟩).symm

/-- A sum of weights of equal multiplicities at `w` and `z` has label zero. -/
theorem coeff_finsum_weight_eq_zero {T : Type*} {g : T → Fin 3 →₀ ℕ}
    (hf : (support fun t => weight (twistedValue N m) (g t)).Finite)
    (h : ∀ t, weight (twistedValue N m) (g t) ≠ 0 → g t 1 = g t 2) {ℓ : ZMod m} (hℓ : ℓ ≠ 0) :
    (∑ᶠ t, weight (twistedValue N m) (g t)).coeff ℓ = 0 := by
  rw [coeff_finsum hf]
  refine finsum_eq_zero_of_forall_eq_zero fun t => ?_
  by_cases h0 : weight (twistedValue N m) (g t) = 0
  · simp [h0]
  · rw [weight_twistedValue, h t h0, sub_self, AddMonoidAlgebra.coeff_single,
      Finsupp.single_eq_of_ne hℓ]

variable (N m) {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} (α γ δ β : Fin d → Circle → S) (w : Fin 3 → S)
  (Jαγ Jαδ Jαβ Jγδ Jδβ : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
  (K₁ K₂ K₃ K₄ : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
  (Jr : ℝ × ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
  {κ ι : Type*} [Fintype κ] [DecidableEq ι] (θ : κ → Gen γ δ) (θ' : ι → Gen δ β)

/-- The first differential: discs of `(α, γ)`. -/
def firstDifferential : Matrix (Gen α γ) (Gen α γ) (TwistedRing N m) :=
  Matrix.of (discSum (twistedValue N m) α γ w Jαγ)

/-- The middle differential: discs of `(α, δ)`. -/
def middleDifferential : Matrix (Gen α δ) (Gen α δ) (TwistedRing N m) :=
  Matrix.of (discSum (twistedValue N m) α δ w Jαδ)

/-- The labelled differential: discs of `(α, β)` in the copies of the second corners. -/
def labelledDifferential : Matrix (Gen α β × ι) (Gen α β × ι) (TwistedRing N m) :=
  Matrix.blockDiagonal fun _ => Matrix.of (discSum (twistedValue N m) α β w Jαβ)

/-- The first map: triangles at the first corners. -/
def firstMap : Matrix (Gen α γ) (Gen α δ) (TwistedRing N m) :=
  Matrix.of fun x v => ∑ i, triangleSum (twistedValue N m) α γ δ w K₁ x (θ i) v

/-- The second map: triangles at each second corner into its copy. -/
def secondMap : Matrix (Gen α δ) (Gen α β × ι) (TwistedRing N m) :=
  Matrix.of fun x v => triangleSum (twistedValue N m) α δ β w K₂ x (θ' v.2) v.1

/-- The homotopy: rectangles at the first corners and each second one. -/
def nullHomotopy : Matrix (Gen α γ) (Gen α β × ι) (TwistedRing N m) :=
  Matrix.of fun x v => ∑ i, rectangleSum (twistedValue N m) α γ δ β w Jr x (θ i) (θ' v.2) v.1

/-- *The inputs of the twisted counts*: curve families in general position, the ends of the
spaces of discs, triangles and rectangles below `N`, labels zero without `β`, and corners that are
cycles with products zero. -/
structure TwistedInputs : Prop where
  family₀ : IsCurveFamily α
  family₁ : IsCurveFamily γ
  family₂ : IsCurveFamily δ
  family₃ : IsCurveFamily β
  crosses₀₁ : Crosses α γ
  crosses₀₂ : Crosses α δ
  crosses₀₃ : Crosses α β
  crosses₁₂ : Crosses γ δ
  crosses₁₃ : Crosses γ β
  crosses₂₃ : Crosses δ β
  /-- The ends of the discs of the first pair. -/
  discs₁ : DiscEnds (baseValue N) α γ w Jαγ
  /-- Those of the middle pair. -/
  discs₂ : DiscEnds (baseValue N) α δ w Jαδ
  /-- Those of the last pair. -/
  discsQ : DiscEnds (baseValue N) α β w Jαβ
  /-- The ends of the triangles of the first map. -/
  triangles₁ : TriangleEnds (baseValue N) α γ δ w Jαγ Jγδ Jαδ K₁
  /-- Those of the second map. -/
  triangles₂ : TriangleEnds (baseValue N) α δ β w Jαδ Jδβ Jαβ K₂
  /-- Those of the rectangles. -/
  rectangles : RectangleEnds (baseValue N) α γ δ β w Jαγ Jγδ Jδβ Jαβ K₁ K₂ K₃ K₄ Jr
  /-- Discs of the first pair have one multiplicity at `w` and `z`. -/
  label₁ : ∀ x y (t : Degeneration.Disc α γ Jαγ x y),
    exponent α γ w t.1.1 1 = exponent α γ w t.1.1 2
  /-- So do those of the middle pair. -/
  label₂ : ∀ x y (t : Degeneration.Disc α δ Jαδ x y),
    exponent α δ w t.1.1 1 = exponent α δ w t.1.1 2
  /-- So do the triangles of the first map. -/
  label_first : ∀ i x v (t : Triangle α γ δ K₁ x (θ i) v),
    triangleExponent α γ δ w t.1.1 1 = triangleExponent α γ δ w t.1.1 2
  /-- The first corners are cycles. -/
  cycle₁ : ∀ i y, discSum (twistedValue N m) γ δ w Jγδ (θ i) y = 0
  /-- The second ones are. -/
  cycle₂ : ∀ k y, discSum (twistedValue N m) δ β w Jδβ (θ' k) y = 0
  /-- The products with the sum of the first ones are zero. -/
  product : ∀ k q, ∑ i, triangleSum (twistedValue N m) γ δ β w K₃ (θ i) (θ' k) q = 0

variable {N m α γ δ β w Jαγ Jαδ Jαβ Jγδ Jδβ K₁ K₂ K₃ K₄ Jr θ θ'}
  [Fintype (Gen α γ)] [Fintype (Gen α δ)] [Fintype (Gen α β)] [Fintype (Gen γ δ)]
  [Fintype (Gen γ β)] [Fintype (Gen δ β)]
  (h : TwistedInputs N m α γ δ β w Jαγ Jαδ Jαβ Jγδ Jδβ K₁ K₂ K₃ K₄ Jr θ θ')

include h

omit [DecidableEq ι] [Fintype (Gen α γ)] [Fintype (Gen α δ)] [Fintype (Gen α β)] [Fintype (Gen γ δ)]
  [Fintype (Gen γ β)] [Fintype (Gen δ β)] in
/-- The matrices without `β` have label zero. -/
theorem TwistedInputs.untwisted : IsUntwisted (firstDifferential N m α γ w Jαγ) ∧
    IsUntwisted (middleDifferential N m α δ w Jαδ) ∧ IsUntwisted (firstMap N m α γ δ w K₁ θ) := by
  have hu : ∀ e, weight (baseValue N) e = 0 → weight (twistedValue N m) e = 0 := fun _ =>
    weight_labelledValue_eq_zero _ _
  exact ⟨fun x y ℓ hℓ => coeff_finsum_weight_eq_zero
      (finite_support_of_values hu (h.discs₁.finite x y)) (fun t _ => h.label₁ x y t) hℓ,
    fun x y ℓ hℓ => coeff_finsum_weight_eq_zero
      (finite_support_of_values hu (h.discs₂.finite x y)) (fun t _ => h.label₂ x y t) hℓ,
    fun x y ℓ hℓ => by
      simp only [firstMap, Matrix.of_apply, AddMonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum,
        Finset.sum_apply]
      exact Finset.sum_eq_zero fun i _ => coeff_finsum_weight_eq_zero
        (finite_support_of_values hu (h.triangles₁.finite x (θ i) y))
        (fun t _ => h.label_first i x y t) hℓ⟩

omit [Fintype (Gen γ β)] in
/-- The chain map identities. -/
theorem TwistedInputs.comm [Fintype ι] :
    firstDifferential N m α γ w Jαγ * firstMap N m α γ δ w K₁ θ =
        firstMap N m α γ δ w K₁ θ * middleDifferential N m α δ w Jαδ ∧
      middleDifferential N m α δ w Jαδ * secondMap N m α δ β w K₂ θ' =
        secondMap N m α δ β w K₂ θ' * labelledDifferential N m α β w Jαβ := by
  have hu : ∀ e, weight (baseValue N) e = 0 → weight (twistedValue N m) e = 0 := fun _ =>
    weight_labelledValue_eq_zero _ _
  constructor <;> refine Matrix.ext fun x v => ?_ <;> simp only [Matrix.mul_apply,
    firstDifferential, firstMap, middleDifferential, secondMap, labelledDifferential,
    Matrix.of_apply]
  · simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [triangleSum_leibniz h.family₀ h.family₁ h.family₂ h.crosses₀₁ h.crosses₁₂ h.crosses₀₂
      (h.triangles₁.of_values hu) x (θ i) v]
    simp [h.cycle₁]
  · simp only [Fintype.sum_prod_type, Matrix.blockDiagonal_apply, Matrix.of_apply, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [triangleSum_leibniz h.family₀ h.family₂ h.family₃ h.crosses₀₂ h.crosses₂₃ h.crosses₀₃
      (h.triangles₂.of_values hu) x (θ' v.2) v.1]
    simp [h.cycle₂]

/-- The composite of the two maps is the boundary of the homotopy. -/
theorem TwistedInputs.null [Fintype ι] :
    firstMap N m α γ δ w K₁ θ * secondMap N m α δ β w K₂ θ' =
      firstDifferential N m α γ w Jαγ * nullHomotopy N m α γ δ β w Jr θ θ' +
        nullHomotopy N m α γ δ β w Jr θ θ' * labelledDifferential N m α β w Jαβ := by
  refine Matrix.ext fun x v => ?_
  have := Finset.sum_congr rfl fun i (_ : i ∈ (Finset.univ : Finset κ)) =>
    triangleSum_assoc h.family₀ h.family₁ h.family₂ h.family₃ h.crosses₀₁ h.crosses₁₂
      h.crosses₂₃ h.crosses₀₂ h.crosses₁₃ h.crosses₀₃
      (h.rectangles.of_values fun _ => weight_labelledValue_eq_zero (baseValue N) (labelStep m))
      x (θ i) (θ' v.2) v.1
  simp only [show labelledValue (baseValue N) (labelStep m) = twistedValue N m from rfl, h.cycle₁,
    h.cycle₂, zero_mul, Finset.sum_const_zero, add_zero, Finset.sum_add_distrib] at this
  have hp : (∑ i, ∑ y, triangleSum (twistedValue N m) γ δ β w K₃ (θ i) (θ' v.2) y *
      triangleSum (twistedValue N m) α γ β w K₄ x y v.1) = 0 := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, h.product, zero_mul, Finset.sum_const_zero]
  rw [hp, add_zero] at this
  simp only [Finset.sum_comm (s := (Finset.univ : Finset κ))] at this
  simpa only [Matrix.mul_apply, Matrix.add_apply, firstMap, secondMap, firstDifferential,
    nullHomotopy, labelledDifferential, Matrix.of_apply, Fintype.sum_prod_type,
    Matrix.blockDiagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, Finset.sum_mul, Finset.mul_sum] using this

/-- **The twisted surgery triangle from the counts**, given the behaviour of the entries of
multiplicity zero. -/
theorem TwistedInputs.isTwistedTriangle [NeZero m] [Fintype ι] {P : Type*} [LinearOrder P]
    {a : Gen α β × ι → ZMod m} {g : Gen α γ ⊕ ((Gen α β × ι) × ZMod m) ≃ Gen α δ} {A : Gen α δ → P}
    (lead₁ : ∀ x, coefficientsAt (firstMap N m α γ δ w K₁ θ) x (g (Sum.inl x)) 0 = 1)
    (lower₁ : ∀ x x', x' ≠ x →
      coefficientsAt (firstMap N m α γ δ w K₁ θ) x (g (Sum.inl x')) 0 ≠ 0 →
        A (g (Sum.inl x')) < A (g (Sum.inl x)))
    (first_le : ∀ x q, coefficientsAt (firstMap N m α γ δ w K₁ θ) x (g (Sum.inr q)) 0 ≠ 0 →
      A (g (Sum.inr q)) ≤ A (g (Sum.inl x)))
    (lead₂ : ∀ q, coefficientsInto (secondMap N m α δ β w K₂ θ') a (g (Sum.inr q)) q 0 = 1)
    (lower₂ : ∀ q q', q' ≠ q →
      coefficientsInto (secondMap N m α δ β w K₂ θ') a (g (Sum.inr q)) q' 0 ≠ 0 →
        A (g (Sum.inr q')) < A (g (Sum.inr q)))
    (lower_middle : ∀ q x,
      coefficientsAt (middleDifferential N m α δ w Jαδ) (g (Sum.inr q)) (g (Sum.inl x)) 0 ≠ 0 →
        A (g (Sum.inl x)) < A (g (Sum.inr q)))
    (middle_le : ∀ q q',
      coefficientsAt (middleDifferential N m α δ w Jαδ) (g (Sum.inr q)) (g (Sum.inr q')) 0 ≠ 0 →
        A (g (Sum.inr q')) ≤ A (g (Sum.inr q)))
    (null_le : ∀ x q, coefficientsInto (nullHomotopy N m α γ δ β w Jr θ θ') a x q 0 ≠ 0 →
      A (g (Sum.inr q)) ≤ A (g (Sum.inl x))) :
    IsTwistedTriangle {n : ℤ | n < N} g (coefficientsAt (firstDifferential N m α γ w Jαγ))
      (coefficientsAt (middleDifferential N m α δ w Jαδ))
      (coefficientsBetween (labelledDifferential N m α β w Jαβ (ι := ι)) a a)
      (coefficientsAt (firstMap N m α γ δ w K₁ θ))
      (coefficientsInto (secondMap N m α δ β w K₂ θ') a)
      (coefficientsInto (nullHomotopy N m α γ δ β w Jr θ θ') a) A := by
  have hu : ∀ e, weight (baseValue N) e = 0 → weight (twistedValue N m) e = 0 := fun _ =>
    weight_labelledValue_eq_zero _ _
  obtain ⟨h₁, h₂, h₃⟩ := h.untwisted
  refine isTwistedTriangle_of_matrices h₁ h₂ h₃
    (Matrix.ext fun x y => (Matrix.mul_apply ..).trans
      (sum_discSum_mul_discSum h.family₀ h.family₁ h.crosses₀₁ (h.discs₁.of_values hu) x y))
    (Matrix.ext fun x y => (Matrix.mul_apply ..).trans
      (sum_discSum_mul_discSum h.family₀ h.family₂ h.crosses₀₂ (h.discs₂.of_values hu) x y))
    ?_
    h.comm.1 h.comm.2 h.null lead₁ lower₁ first_le lead₂ lower₂ lower_middle middle_le null_le
  rw [labelledDifferential, ← Matrix.blockDiagonal_mul]
  refine (congrArg Matrix.blockDiagonal (funext fun _ => Matrix.ext fun x y =>
    (Matrix.mul_apply ..).trans (sum_discSum_mul_discSum h.family₀ h.family₃ h.crosses₀₃
      (h.discsQ.of_values hu) x y))).trans Matrix.blockDiagonal_zero

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula
