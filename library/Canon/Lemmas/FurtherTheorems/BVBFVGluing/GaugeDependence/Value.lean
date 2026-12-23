/-
The sum of the faces that see two gauge fixings of the interval.
-/
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.GaugeDependence.Face
import Canon.Lemmas.QuantisationTheory.BVBFV.TwoVertexNeeded.Failure

/-!
# The faces in the interior depend on the gauge fixing

The faces of the graphs for the four monomials with coefficient `dt` add up to the integral of
`-x ^ 3` for the first gauge fixing, and of `-x ^ 6` for the second.

## Main results

* `FurtherTheorems.BVBFVGluing.GaugeDependence.interiorFaceSum_marks`: **their sum.**

This file contains lemmas and auxiliary definitions only.
-/

open Filter MeasureTheory
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.BVBFVGluing.GaugeDependence

open BVBFV IntervalModel IntervalPropagator IntervalBoundary QuantisationTheory.BVBFV
open Manifold Manifold.IntervalForms
open QuantisationTheory.BVBFV.TwoVertexNeeded (choice coord pairSign sideSign pairStratum
  eq_pairStratum points_pairStratum isConfigurationIntegrable_dt)

/-- The form `f dt`. -/
def parameterForm (f : ℝ → ℝ) :
    (x : space.M) → TangentSpace (𝓡∂ (0 + 1)) x [⋀^Fin (0 + 1)]→L[ℝ] ℝ :=
  fun x => f (coord x) • dt x

/-- Its integral by a primitive. -/
theorem integral_parameterForm {f F : ℝ → ℝ} (hF : ∀ t, HasDerivAt F (f t) t)
    (hs : ContDiff ℝ ∞ F) :
    Manifold.integral (𝓡∂ (0 + 1)) space.orientation (parameterForm f) = F 1 - F 0 := by
  have hform : parameterForm f = extDeriv (𝓡∂ 1) (ofFun fun z : unitInterval => F z) := by
    funext x
    ext v
    refine Eq.trans (congrArg (_ * ·) (dt_apply (x : unitInterval) v)) (Eq.trans ?_
      (extDeriv_ofFun_comp_apply (x : unitInterval) (hF _) v).symm)
    ring
  rw [hform]
  exact (integral_extDeriv_ofFun ((isSmoothForm_ofFun_iff _).2
    (hs.contMDiff.comp contMDiff_subtypeVal_Icc))).trans (by simp)

/-- A function of the boundary points times `f dt` is absolutely integrable if `f` is
continuous. -/
theorem isConfigurationIntegrable_parameterForm {m : ℕ} (h : (Fin m → space.N) → ℝ) {f : ℝ → ℝ}
    (hf : Continuous f) : IsConfigurationIntegrable (k := 1) (m := m) space.orientation
      space.boundaryOrientation (fun x y w => ((h y * (show EuclideanSpace ℝ (Fin (0 + 1))
        [⋀^Fin (0 + 1)]→L[ℝ] ℝ from parameterForm f (x 0))
          fun a => (w (Fin.cast (by simp) a)).1 0 : ℝ) : ℂ)) := by
  have hc : Continuous fun z : (Fin 1 → space.M) × (Fin m → space.N) => f (coord (z.1 0)) :=
    hf.comp (continuous_subtype_val.comp ((continuous_apply 0).comp continuous_fst))
  refine (congrArg (IsConfigurationIntegrable _ _) (funext₃ fun x y w => ?_)).mp
    (IsConfigurationIntegrable.mul_continuous (isConfigurationIntegrable_dt (m := m) h) hc)
  rw [← Complex.ofReal_mul]
  exact congrArg Complex.ofReal (mul_left_comm _ _ _)

/-- The difference of the two halves is continuous. -/
theorem continuous_sideDifference (g : Bool) (z : Fin 2 × Fin 2) :
    Continuous (sideDifference g z) := by
  unfold sideDifference collapseValue
  fun_prop

/-- The integral of the difference of the two halves. -/
def faceIntegral (g : Bool) (z : Fin 2 × Fin 2) : ℝ :=
  Manifold.integral (𝓡∂ (0 + 1)) space.orientation (parameterForm (sideDifference g z))

/-- The integral as that of a combination of three powers. -/
theorem faceIntegral_eq (g : Bool) (z : Fin 2 × Fin 2) (a b c : ℝ)
    (h : ∀ q : ℝ, (1 - q) ^ (3 - backward z) * (1 - 1 - q) ^ backward z * (-q) ^ backward z *
        (-q) ^ (3 - backward z) - (0 - q) ^ (3 - backward z) * (1 - 0 - q) ^ backward z *
          (-q) ^ backward z * (-q) ^ (3 - backward z) = a * q ^ 3 + b * q ^ 4 + c * q ^ 5) :
    faceIntegral g z = a / (3 * power g + 1) + b / (4 * power g + 1) + c / (5 * power g + 1) := by
  obtain ⟨k, hk⟩ : ∃ k, k = power g := ⟨_, rfl⟩
  have h3 : (3 : ℝ) * k + 1 ≠ 0 := by positivity
  have h4 : (4 : ℝ) * k + 1 ≠ 0 := by positivity
  have h5 : (5 : ℝ) * k + 1 ≠ 0 := by positivity
  rw [faceIntegral, ← hk]
  refine (integral_parameterForm (F := fun t => a / (3 * k + 1) * t ^ (3 * k + 1) +
    b / (4 * k + 1) * t ^ (4 * k + 1) + c / (5 * k + 1) * t ^ (5 * k + 1)) (fun t => ?_)
    (by fun_prop)).trans (by simp)
  refine ((((hasDerivAt_pow (3 * k + 1) t).const_mul _).add
    ((hasDerivAt_pow (4 * k + 1) t).const_mul _)).add
      ((hasDerivAt_pow (5 * k + 1) t).const_mul _)).congr_deriv ?_
  rw [sideDifference, collapseValue, collapseValue, ← hk, h (t ^ k)]
  push_cast
  field_simp
  ring

/-- **The faces of the four monomials** add up to the integral of a power. -/
theorem sum_pairSign_mul_faceIntegral (g : Bool) :
    ∑ z, pairSign z * faceIntegral g z = -(3 * power g + 1 : ℝ)⁻¹ := by
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  rw [faceIntegral_eq g (0, 0) (-1) 3 (-3) fun q => ?_,
    faceIntegral_eq g (0, 1) 0 1 (-1) fun q => ?_, faceIntegral_eq g (1, 0) 0 1 (-1) fun q => ?_,
    faceIntegral_eq g (1, 1) 0 (-1) 1 fun q => ?_]
  · simp only [pairSign]
    norm_num
    ring
  all_goals
    simp only [backward]
    norm_num
    ring

/-- A sign common to the faces of the graphs. -/
def faceConstant (g : Bool) : ℤˣ :=
  ((configurationDimension 0 2 (fieldCount g) : ℤ) +
      ((data g).variables (Fin 6)).listDegree (marks g)).negOnePow *
    sortingSign (interiorClusterOrder (n := 0) (m := fieldCount g)
      (j := 0) (kOut := 0) pairStratum.points)

open Classical in
/-- The composite field sees the right end alone. -/
theorem sum_endFun [Fintype space.N] (c : ℝ) :
    (∑ e : Fin 1 → space.N, if Function.Injective e then
      (∏ v, pointSign space.boundaryOrientation (e v)) * (c * endFun 0 1 (e 0) ![])
      else 0) = c := by
  let p : Fin 1 → space.N := fun _ => Sum.inr 0
  refine (Fintype.sum_eq_single p fun e he => ?_).trans
    ((if_pos (Function.injective_of_subsingleton _)).trans ?_)
  · rcases h0 : e (0 : Fin 1) with a | a
    · rw [show endFun 0 1 (Sum.inl a) ![] = 0 from rfl, mul_zero, mul_zero, ite_self]
    · exact absurd (funext fun i : Fin 1 => by
        rw [Subsingleton.elim i 0, h0, Subsingleton.elim a 0]) he
  · rw [Fin.prod_univ_one]
    show pointSign space.boundaryOrientation (Sum.inr 0) * (c * 1) = c
    rw [show pointSign space.boundaryOrientation (Sum.inr 0) = 1 from pointSign_right _ 0]
    ring

/-- **The value of the face.** -/
theorem graphFaceValue_interior (g o : Bool) (z : Fin 2 × Fin 2) (T : InteriorStratum 2) :
    graphFaceValue (graph g (choice o z)) (Sum.inr T) =
      -((((graphSign (graph g (choice o z)) * faceConstant g : ℤˣ) : ℤ) : ℝ) * sideSign o *
        (pairSign z * faceIntegral g z) : ℂ) := by
  classical
  rw [eq_pairStratum T]
  have : Finite space.N := inferInstanceAs
    (Finite (EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)))
  let : Fintype space.N := Fintype.ofFinite _
  set σ : Fin (0 + 2) ⊕ Fin 0 ≃ Fin 2 := pairStratum.points
  set s : ℝ := (((sortingSign (interiorClusterOrder (n := 0) (m := fieldCount g) σ) : ℤˣ) : ℤ) : ℝ)
  set c : ℝ := -s * sideSign o * pairSign z with hc
  have hface : stratumFace (data g) (graphPointFactors (graph g (choice o z))) (Sum.inr pairStratum)
      (fun _ => 1) = ((c * faceIntegral g z : ℝ) : ℂ) := by
    show configurationIntegral (k := 0 + 1) (m := fieldCount g) space.orientation
      space.boundaryOrientation (fun x y w => ((1 : ℝ) : ℂ) * (interiorClusterFace
        (m := fieldCount g) σ space.orientation
        (valueList (data g) (graphPointFactors (graph g (choice o z)))) x y w : ℂ)) = _
    refine (configurationIntegral_congr (F' := fun (x : Fin (0 + 1) → space.M)
        (y : Fin (fieldCount g) → space.N) (w : Fin ((0 + 1) * (0 + 1) + fieldCount g * 0) →
          ConfigurationVector 0 (0 + 1) (fieldCount g)) =>
      (((c * endFun 0 1 (y (0 : Fin 1)) ![]) * (show EuclideanSpace ℝ (Fin (0 + 1))
          [⋀^Fin (0 + 1)]→L[ℝ] ℝ from parameterForm (sideDifference g z) (x 0))
        fun a => (w (Fin.cast (by simp) a)).1 0 : ℝ) : ℂ)) fun x y _ _ hx w => ?_).2.trans ?_
    · rw [interiorClusterFace_graph σ points_pairStratum g o z x (hx 0) y w]
      simp only [Complex.ofReal_one, one_mul]
      refine congrArg Complex.ofReal ?_
      have hdt : (show ℝ from parameterForm (sideDifference g z) (x 0) fun a =>
          (w (Fin.cast (by simp) a)).1 0) =
          sideDifference g z (coord (x 0)) * centreVelocity w := by
        refine congrArg (_ * ·) ((dt_apply (x 0) _).trans ?_)
        refine (congrArg (· * _) (show chartDirection (x 0) = 1 from
          if_pos (pos_and_lt_one_of_isInteriorPoint (hx 0)).2)).trans (one_mul _)
      refine Eq.trans ?_ (congrArg ((c * endFun 0 1 (y (0 : Fin 1)) ![]) * ·) hdt.symm)
      rw [show (-1 : ℝ) ^ (0 * fieldCount g + 1) = -1 by rw [zero_mul, zero_add, pow_one]]
      ring
    refine (configurationIntegral_onePoint_of_dim_zero space.orientation space.boundaryOrientation
      (m := fieldCount g) (fun y => c * endFun 0 1 (y (0 : Fin 1)) ![])
      (parameterForm (sideDifference g z)) (isConfigurationIntegrable_parameterForm _
        (continuous_sideDifference g z))).trans (congrArg Complex.ofReal
        (congrArg (· * faceIntegral g z) (sum_endFun c)))
  rw [graphFaceValue, hface]
  simp only [hc, faceConstant, s]
  push_cast
  ring

/-- A graph has the form degree of its two coefficients. -/
theorem slotDegreeSum_marks {g : Bool} {τ : Fin 2 → interaction.Monomial}
    {Γ : Insertion g τ → Insertion g τ ⊕ Fin (marks g).length}
    (hΓ : IsGraph interaction (data g) τ (marks g) Γ) :
    slotDegreeSum Γ (graphSlots interaction (data g) τ (marks g) Γ) =
      TwoVertexNeeded.formDegree (τ 0) + TwoVertexNeeded.formDegree (τ 1) := by
  have hins : ∀ h, insertionDegree (Γ h) = 0 := fun h => by
    rcases hh : Γ h with h' | a
    · rfl
    · have ha := (carries_iff h a).2 (hΓ.2.1 h a hh)
      rcases (show ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 by decide) a with rfl | rfl | rfl
      · exact absurd ha Bool.false_ne_true
      · rfl
      · rfl
  have hblock : ∀ b : Fin (fieldCount g), slotDegree Γ (Sum.inl (Sum.inr b)) = 0 := fun b => by
    obtain rfl : b = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rfl
  simp only [slotDegreeSum, graphSlots, List.map_append, List.sum_append, List.map_map]
  rw [List.sum_eq_zero (l := List.map (_ ∘ fun b => Sum.inl (Sum.inr b)) _) (by simp [hblock]),
    List.sum_eq_zero (l := List.map (_ ∘ Sum.inr) _) (by simp [slotDegree, hins])]
  simp [List.finRange_succ, slotDegree]

open Classical in
/-- The summand of a choice of monomials among the faces in the interior. -/
def faceTerm (g : Bool) (τ : Fin 2 → interaction.Monomial) : LaurentPolynomial ℂ :=
  ∑ Γ ∈ Finset.univ.filter (IsGraph interaction (data g) τ (marks g)),
    hbarMonomial ((-1) ^ (0 + 1) * Complex.I * graphConstant Γ *
      ∑ T : InteriorStratum 2, graphFaceValue Γ (Sum.inr T)) (graphExponent Γ + 1)

/-- Only the two orders of the constant monomial and one other contribute. -/
theorem faceTerm_eq_zero {g : Bool} {τ : Fin 2 → interaction.Monomial}
    (h : ∀ oz : Bool × Fin 2 × Fin 2, choice oz.1 oz.2 ≠ τ) : faceTerm g τ = 0 := by
  classical
  refine Finset.sum_eq_zero fun Γ hΓ => ?_
  have hdeg : slotDegreeSum Γ (graphSlots interaction (data g) τ (marks g) Γ) + 1 ≠
      2 * (0 + 1) + fieldCount g * 0 := by
    rw [slotDegreeSum_marks (Finset.mem_filter.1 hΓ).2]
    intro e
    obtain ⟨oz, hoz⟩ := TwoVertexNeeded.exists_choice τ (by omega)
    exact h oz hoz
  simp [graphFaceValue_of_degree_ne hdeg, hbarMonomial_zero]

/-- The constant of the graphs up to a sign. -/
def graphFactor : ℂ :=
  Complex.I * (Complex.I ^ 2 * blockConstant 0 true 3 * ((-1) ^ (0 + 1) * Complex.I) ^ 6)

/-- The one graph of a choice. -/
theorem faceTerm_choice (g o : Bool) (z : Fin 2 × Fin 2) :
    faceTerm g (choice o z) =
      hbarMonomial (-(graphFactor * ((faceConstant g : ℤ) : ℂ)) *
        (pairSign z * faceIntegral g z : ℝ)) 2 := by
  classical
  have hgraphs : Finset.univ.filter (IsGraph interaction (data g) (choice o z) (marks g)) =
      {graph g (choice o z)} := by
    ext Γ
    simp [isGraph_iff]
  have : Unique (InteriorStratum 2) := ⟨⟨pairStratum⟩, eq_pairStratum⟩
  rw [faceTerm, hgraphs, Finset.sum_singleton, Fintype.sum_unique, graphFaceValue_interior,
    graphSign_graph, graphConstant, graphExponent, edgeCount_graph]
  rw [show (∏ b, blockConstant 0 (blockAt (data g) (marks g) b).1
      (blockAt (data g) (marks g) b).2.length) = blockConstant 0 true 3 from
      Fin.prod_univ_one (fun b : Fin 1 => blockConstant 0 (blockAt (data g) (marks g) b).1
        (blockAt (data g) (marks g) b).2.length),
    show (∑ b, ((blockAt (data g) (marks g) b).2.length : ℤ)) = 3 from
      Fin.sum_univ_one (fun b : Fin 1 => ((blockAt (data g) (marks g) b).2.length : ℤ))]
  refine congrArg₂ hbarMonomial ?_ (by norm_num)
  cases o <;> simp [graphFactor, sideSign] <;> ring

open Classical in
/-- **The faces in the interior** are different for the two gauge fixings, even up to a sign. -/
theorem interiorFaceSum_marks (g : Bool) :
    interiorFaceSum interaction (G := data g) 2 (marks g) =
      hbarMonomial (graphFactor * ((faceConstant g : ℤ) : ℂ) * (3 * power g + 1 : ℝ)⁻¹) 2 := by
  have hsum : ∑ τ : Fin 2 → interaction.Monomial, faceTerm g τ =
      ∑ oz : Bool × Fin 2 × Fin 2, faceTerm g (choice oz.1 oz.2) :=
    (Fintype.sum_of_injective (fun oz : Bool × Fin 2 × Fin 2 => choice oz.1 oz.2)
      TwoVertexNeeded.injective_choice _ _ (fun τ h => faceTerm_eq_zero fun oz e => h ⟨oz, e⟩)
      fun _ => rfl).symm
  refine (congrArg (((2 : ℕ).factorial : ℂ)⁻¹ • ·) hsum).trans ?_
  simp only [faceTerm_choice, Fintype.sum_prod_type (α₁ := Bool), Finset.sum_const,
    Finset.card_univ, Fintype.card_bool, ← hbarMonomial_sum, ← Finset.mul_sum,
    ← Complex.ofReal_sum, sum_pairSign_mul_faceIntegral]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, smul_hbarMonomial]
  simp [Nat.factorial]

/-- The constant is not zero. -/
theorem graphFactor_ne_zero : graphFactor ≠ 0 := by
  simp [graphFactor, blockConstant]

end FurtherTheorems.BVBFVGluing.GaugeDependence

end
