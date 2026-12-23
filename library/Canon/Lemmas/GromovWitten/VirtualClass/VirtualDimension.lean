/-
The virtual dimension of the space of stable maps to the sphere.
-/
import Canon.Lemmas.GromovWitten.CurveGraph.Orbifold
import Canon.Lemmas.GromovWitten.VirtualClass.Basic
import Canon.Lemmas.GromovWitten.VirtualClass.ConstantValue
import Canon.Lemmas.GromovWitten.VirtualClass.TotalDegree

/-!
# The virtual dimension

The virtual class of the space of stable maps of genus `g` and degree `d` to the sphere lowers the
degrees of equivariant classes by twice the number `r = 2 g - 2 + 2 d` of the branch points.  So its
value at a class of degree `2 r` is a number.

## Main results

* `GromovWitten.FixedMaps.IsVirtualClass.exists_eq_C_mul_T_sub`: the values in even degrees.
* `GromovWitten.FixedMaps.IsVirtualClass.exists_eq_number`: the values in the degree `2 r`.
* `GromovWitten.FixedMaps.IsVirtualClass.eq_zero_of_odd_degree`: the values in odd degrees.
-/

open AlgebraicTopology GromovWitten.TorusKnotBrane Polynomial StableMappingClass
  StableMappingClass.Moduli StableMappingClass.Recon
open scoped LaurentPolynomial

noncomputable section

namespace GromovWitten.FixedMaps

attribute [local instance] nonzeroSeqAction

variable {g d a b e r : ℕ}

/-- **The integral over the curves at the vertices of a graph** is zero off the top degree. -/
theorem graphIntegral_of_ne (Γ : FixedGraph g d 0 a b e) {k : ℕ}
    (hk : k ≠ 2 * ∑ v, (3 * (Γ.genus v : ℕ) + numPoints Γ ![] v - 3)) (x) :
    graphIntegral (fun v => Γ.genus v) (numPoints Γ ![]) (ComplexCohomology.of k x) = 0 := by
  have := fun g n => t2Space g n
  have := fun g n => compactSpace_moduli g n
  rw [← finSumFinEquiv.symm.sum_comp] at hk
  obtain ⟨_, _, _, _, h, -, hI⟩ := CurveGraph.exists_isOrbifoldAtlas finSumFinEquiv.symm
    (two_lt_numPoints Γ ![]) one_ne_zero
  have h0 := h.integral_of_ne hk x
  rwa [hI, Nat.cast_one, inv_one, one_smul] at h0

/-- The value of a class of degree `n` on the fixed maps has total degree `n`. -/
theorem graphPullback_mem_totalDegree (hd : 0 < d) (Γ : FixedGraph g d 0 a b e) {n : ℕ}
    {x : MapCohomology g d} (hx : IsPureDegree n x) :
    graphPullback hd Γ x ∈ totalDegree (VertexModuli Γ) n :=
  map_mem_totalDegree (fun _ y => ⟨_, cohomologyRingTransport_of _ _ y⟩)
    (fixedPullback_mem_totalDegree (smul_graphMap hd Γ) hx)

/-- The Euler class of a graph has the dimension of the moduli space as its total degree. -/
theorem graphEuler_mem_totalDegree (hd : 0 < d) (Γ : FixedGraph g d 0 a b e) :
    (graphEuler hd Γ).map (evenRing (VertexModuli Γ)).val.toRingHom ∈
      totalDegree (VertexModuli Γ) (2 * ∑ v, (3 * (Γ.genus v : ℕ) + numPoints Γ ![] v - 3)) := by
  rw [graphEuler]
  exact VertexChart.sidesEuler_mem_totalDegree _ _ _

variable {hd : 0 < d}

/-- The integral of a class of degree `n` over the maps with a fixed branch divisor is a multiple of
the power `n / 2` of the parameter. -/
theorem coeff_localForm_eq_zero {n k : ℕ} {x : MapCohomology g d} (hx : IsPureDegree n x)
    (hk : 2 * k ≠ n) (j : ℕ) : (localForm hd j x).coeff k = 0 := by
  have h {a b e} (Γ : FixedGraph g d 0 a b e) : (graphForm hd Γ ((graphEuler hd Γ).map
      (evenRing (VertexModuli Γ)).val.toRingHom) x).coeff k = 0 :=
    coeff_coeffForm_eq_zero (fun i y hi => graphIntegral_of_ne Γ hi y)
      (mul_mem_totalDegree (graphPullback_mem_totalDegree hd Γ hx)
        (graphEuler_mem_totalDegree hd Γ)) (by omega)
  simp [localForm, fixedForm, LinearMap.sum_apply, -AlgHom.toRingHom_eq_coe, h]

variable {c : MapCohomology g d →ₗ[ℂ] ℂ[T;T⁻¹]}

/-- **The virtual dimension** of the space of stable maps is `r = 2 g - 2 + 2 d`: the value of the
virtual class at a class of degree `2 k` is a multiple of the power `k - r` of the parameter. -/
theorem IsVirtualClass.exists_eq_C_mul_T_sub (h : IsVirtualClass hd c)
    (hr : r + 2 = 2 * g + 2 * d) {k : ℕ} {x : MapCohomology g d} (hx : IsPureDegree (2 * k) x) :
    ∃ q, c x = LaurentPolynomial.C q * LaurentPolynomial.T (k - r) := by
  have := StableMap.continuousSMul (g := g) (n := 0) hd
  have hT := T_mul_eq_toLaurent_sum (branchMap_smul hd hr) h.1 fun j =>
    ((isVirtualClass_iff_hasLocalForms hd hr).1 h).2 j x
  set p := ∑ j : Fin (r + 1), (∏ i ∈ Finset.univ.erase j, ((j : ℂ) - (i : ℂ)))⁻¹ • localForm hd j x
  have hp : p = monomial k (p.coeff k) := by
    ext i
    rw [coeff_monomial]
    split_ifs with hi
    · rw [hi]
    · simp [p, coeff_localForm_eq_zero hx (k := i) (by omega)]
  refine ⟨p.coeff k, ?_⟩
  rw [hp, ← C_mul_X_pow_eq_monomial, toLaurent_C_mul_X_pow] at hT
  refine (LaurentPolynomial.isUnit_T (r : ℤ)).mul_left_cancel (hT.trans ?_)
  rw [mul_left_comm, ← LaurentPolynomial.T_add, add_sub_cancel]

/-- The value of the virtual class at a class in the virtual dimension is a number. -/
theorem IsVirtualClass.exists_eq_number (h : IsVirtualClass hd c) (hr : r + 2 = 2 * g + 2 * d)
    {x : MapCohomology g d} (hx : IsPureDegree (2 * r) x) : ∃ q, c x = LaurentPolynomial.C q := by
  simpa using h.exists_eq_C_mul_T_sub hr hx

/-- The virtual class is zero at classes of odd degree. -/
theorem IsVirtualClass.eq_zero_of_odd_degree (h : IsVirtualClass hd c) {k : ℕ} (hk : Odd k)
    {x : MapCohomology g d} (hx : IsPureDegree k x) : c x = 0 := by
  have := StableMap.continuousSMul (g := g) (n := 0) hd
  have hr : 2 * g + 2 * d - 2 + 2 = 2 * g + 2 * d := by omega
  refine (LaurentPolynomial.isUnit_T _).mul_left_cancel ((T_mul_eq_toLaurent_sum
    (branchMap_smul hd hr) h.1 fun j => ((isVirtualClass_iff_hasLocalForms hd hr).1 h).2 j x).trans
      ?_)
  rw [mul_zero, toLaurent_eq_zero]
  ext i
  have hi : 2 * i ≠ k := fun h => Nat.not_odd_iff_even.2 (h ▸ even_two_mul i) hk
  simp [coeff_localForm_eq_zero hx hi]

end GromovWitten.FixedMaps
