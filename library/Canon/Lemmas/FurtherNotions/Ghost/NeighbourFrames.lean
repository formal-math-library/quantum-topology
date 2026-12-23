/-
The change of the preferred frame of the ghost vacua, read off the frame exponent.
-/
import Canon.Lemmas.Bordism.NeighbourLagrangian
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.Wall.Neighbour
import Canon.Lemmas.LinearAlgebra.RankAlgebraMap
import Canon.Lemmas.FurtherNotions.Ghost.ChangeOfFrame

/-!
# The preferred frames of two Lagrangian subgroups

If two Lagrangian subgroups meet in corank `k`, the preferred frames of the ghost vacua differ by
the exponential of the frame exponent after `k` quarter turns, up to sign, and the imaginary part of
the exponent is at most `k π / 2`.

## Main results

* `FurtherNotions.Ghost.IsPreferredFrame.eq_exp_smul`: the change of frame.
* `FurtherNotions.Ghost.abs_im_le_of_finrank_inf`: the imaginary part of the exponent.
* `FurtherNotions.Ghost.exists_exponents`: the exponents of all pairs of subgroups.
-/

open Set AlgebraicTopology BordismB FarTopology.ConformalBlocks
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.Ghost

variable {S : MarkedSurface} {m : ℕ} {c : PointedCurve S m}
  {A B : Submodule ℤ (singularCohomologyB ℤ S.surface.carrier ℤ 1)}

open FrameCocycle in
/-- The rank of the pairing of bases of two Lagrangian subgroups is the corank in which they
meet. -/
theorem finrank_inf_add_rank_cupForm (hB : S.surface.IsCupLagrangian B) {n : ℕ}
    {a b : Fin n → singularCohomologyB ℤ S.surface.carrier ℤ 1}
    (ha : Submodule.span ℤ (range a) = A) (hb : Submodule.span ℤ (range b) = B) :
    Module.finrank ℤ ↥(A ⊓ B) +
        (toComplex (Matrix.of fun i j => (S.cupForm (a j) (b i) : ℝ))).rank =
      Module.finrank ℤ A := by
  have := S.finite_singularCohomologyB_one
  let f : ↥A →ₗ[ℤ] (Fin n → ℤ) := (LinearMap.pi fun i => S.cupForm.flip (b i)).domRestrict A
  have hker : (LinearMap.ker f).map A.subtype = A ⊓ B := by
    refine le_antisymm ?_ fun x hx => ⟨⟨x, hx.1⟩, funext fun i => ?_, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨x.2, hB.mem_of_forall_apply_eq_zero S.isCupPairing_cupForm fun l hl => ?_⟩
      rw [← hb] at hl
      refine Submodule.span_induction (p := fun l _ => S.cupForm x l = 0) ?_ (map_zero _) ?_ ?_ hl
      · rintro _ ⟨i, rfl⟩
        exact congrFun hx i
      · exact fun u v _ _ hu hv => by rw [map_add, hu, hv, add_zero]
      · exact fun r u _ hu => by rw [map_smul, hu, smul_zero]
    · exact hB.apply_eq_zero S.isCupPairing_cupForm _ hx.2 _ (hb ▸ Submodule.subset_span ⟨i, rfl⟩)
  have hrange : LinearMap.range f =
      Submodule.span ℤ (range (Matrix.of fun i j => S.cupForm (a j) (b i)).col) := by
    rw [LinearMap.range_domRestrict, ← ha, Submodule.map_span, ← range_comp]
    rfl
  have hM : toComplex (Matrix.of fun i j => (S.cupForm (a j) (b i) : ℝ)) =
      (Matrix.of fun i j => S.cupForm (a j) (b i)).map (algebraMap ℤ ℂ) := by
    ext i j
    simp [toComplex]
  rw [hM, Matrix.rank_map_algebraMap, Matrix.rank_eq_finrank_span_cols, ← hrange, ← hker,
    Submodule.finrank_map_subtype_eq, ← f.quotKerEquivRange.finrank_eq, add_comm]
  exact (LinearMap.ker f).finrank_quotient_add_finrank

open FrameCocycle in
/-- The eigenvalues which give the frame exponent of two subgroups that meet in corank `k`. -/
theorem ratio_spec_of_finrank_inf (C : ComplexStructure S.surface)
    (hA : S.surface.IsCupLagrangian A) (hB : S.surface.IsCupLagrangian B) {k : ℕ}
    (h : Module.finrank ℤ ↥(A ⊓ B) + k = Module.finrank ℤ A) {n : ℕ}
    {R : Matrix (Fin n) (Fin n) ℂ}
    (hR : letI := C.chartedSpace; IsPeriodRatio S.surface A B R) :
    R.det ≠ 0 ∧ (∀ z ∈ (conjRatio R).charpoly.roots, ‖z‖ = 1) ∧
      (conjRatio R).charpoly.rootMultiplicity 1 + k = n := by
  let := C.chartedSpace
  obtain ⟨g, per, hp⟩ := exists_isPeriodMap C
  obtain ⟨a, b, γ, δ, η, ha, hsa, hb, hsb, hdual, hη, hper⟩ := hR
  obtain ⟨hdet, hroot, hmult⟩ := hp.ratio_spec hA hB ha hsa hb hsb (fun i => (hdual i).1)
    (fun i => (hdual i).2) hη fun i j => (hper i j).1
  rw [show Matrix.of (fun i j => pathIntegral (η j) (δ i)) = R from
    Matrix.ext fun i j => (hper i j).2.symm] at hdet hroot hmult
  refine ⟨hdet, hroot, ?_⟩
  have hn : Module.finrank ℤ A = n := by rw [← hsa, finrank_span_eq_card ha, Fintype.card_fin]
  have hr := finrank_inf_add_rank_cupForm hB hsa hsb
  omega

/-- **The exponent of two subgroups which meet in corank `k`** has an imaginary part of at most
`k π / 2`, and less than that unless `k = 0`. -/
theorem abs_im_le_of_finrank_inf (C : ComplexStructure S.surface) {Λ : ℂ}
    (hΛ : letI := C.chartedSpace; IsFrameExponent S.surface A B Λ) {k : ℕ}
    (h : Module.finrank ℤ ↥(A ⊓ B) + k = Module.finrank ℤ A) :
    |Λ.im| ≤ k * (Real.pi / 2) ∧ (k ≠ 0 → |Λ.im| < k * (Real.pi / 2)) := by
  let := C.chartedSpace
  obtain ⟨n, R, hR, -⟩ := hΛ.2.2.2
  obtain ⟨-, hroot, hk⟩ := ratio_spec_of_finrank_inf C hΛ.2.1 hΛ.2.2.1 h hR
  rw [hΛ.eq_frameExponent hR]
  exact FrameCocycle.abs_im_frameExponent_le hroot hk

/-- **The change of frame**: the preferred frames of two subgroups which meet in corank `k` differ
by the exponential of the frame exponent after `k` quarter turns, up to sign. -/
theorem IsPreferredFrame.eq_exp_smul {Λ : ℂ}
    (hΛ : letI := c.complexStructure.chartedSpace; IsFrameExponent S.surface A B Λ) {k : ℕ}
    (h : Module.finrank ℤ ↥(A ⊓ B) + k = Module.finrank ℤ A)
    {e e' : Module.Dual ℂ (Fock (PointIndex S m))} (he : IsPreferredFrame c A e)
    (he' : IsPreferredFrame c B e') :
    e = (Complex.I ^ k * Complex.exp Λ) • e' ∨ e = -(Complex.I ^ k * Complex.exp Λ) • e' := by
  let := c.complexStructure.chartedSpace
  obtain ⟨n, R, hR, -⟩ := hΛ.2.2.2
  have hA := hΛ.2.1
  have hB := hΛ.2.2.1
  obtain ⟨hdet, hroot, hk⟩ := ratio_spec_of_finrank_inf c.complexStructure hA hB h hR
  have hsq : (Complex.I ^ k * Complex.exp Λ) ^ 2 = R.det ^ 2 := by
    rw [hΛ.eq_frameExponent hR, mul_pow, FrameCocycle.exp_frameExponent_sq hdet hroot hk, ← pow_mul, pow_mul',
      Complex.I_sq, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h <;> rw [h]
  · exact he.eq_det_smul hR hA hB he'
  · rw [neg_neg]
    exact (he.eq_det_smul hR hA hB he').symm

/-- **A curve has frame exponents** for all pairs of Lagrangian subgroups. -/
theorem exists_exponents (C : ComplexStructure S.surface) :
    letI := C.chartedSpace
    ∃ x : {A // S.surface.IsCupLagrangian A} → {A // S.surface.IsCupLagrangian A} → ℂ,
      ∀ A B, IsFrameExponent S.surface A.1 B.1 (x A B) := by
  let := C.chartedSpace
  have h (A B : {A // S.surface.IsCupLagrangian A}) : ∃ x, IsFrameExponent S.surface A.1 B.1 x := by
    obtain ⟨n, R, hR⟩ := exists_isPeriodRatio C A.2 B.2
    exact ⟨_, hR.isFrameExponent C A.2 B.2⟩
  choose x hx using h
  exact ⟨x, hx⟩

/-- **The square of the change of frame** does not depend on the signs of the frames. -/
theorem IsPreferredFrame.sq_eq {x : ℂ}
    (hx : letI := c.complexStructure.chartedSpace; IsFrameExponent S.surface A B x) {k : ℕ}
    (h : Module.finrank ℤ ↥(A ⊓ B) + k = Module.finrank ℤ A)
    {e e' : Module.Dual ℂ (Fock (PointIndex S m))} (he : IsPreferredFrame c A e)
    (he' : IsPreferredFrame c B e') {z : ℂ} (hz : e = z • e' ∨ e = -z • e') :
    z ^ 2 = (Complex.I ^ k * Complex.exp x) ^ 2 := by
  obtain ⟨v, hv⟩ := he'.exists_apply_eq_one
  have hsq {w : ℂ} (hw : e = w • e' ∨ e = -w • e') : e v ^ 2 = w ^ 2 := by
    rcases hw with h | h <;> rw [h, LinearMap.smul_apply, hv, smul_eq_mul, mul_one]
    rw [neg_sq]
  rw [← hsq hz, hsq (he.eq_exp_smul hx h he')]

/-- A number with imaginary part between `-π / 2` and `π / 2` is given by the square of its
exponential. -/
theorem eq_of_exp_sq {x y : ℂ} (hx : |x.im| ≤ Real.pi / 2) (hy : |y.im| < Real.pi / 2)
    (h : Complex.exp x ^ 2 = Complex.exp y ^ 2) : x = y := by
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, Nat.cast_ofNat] at h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have him : x.im = y.im + n * Real.pi := by
    have := congrArg Complex.im hn
    simp at this
    linarith
  obtain rfl : n = 0 := by
    have h1 := abs_le.1 hx
    have h2 := abs_lt.1 hy
    have h3 : (n : ℝ) < 1 := by nlinarith [Real.pi_pos]
    have h4 : (-1 : ℝ) < n := by nlinarith [Real.pi_pos]
    have h5 : n < 1 := by exact_mod_cast h3
    have h6 : -1 < n := by exact_mod_cast h4
    omega
  rw [Int.cast_zero, zero_mul, add_zero] at hn
  exact mul_left_cancel₀ two_ne_zero hn

end FurtherNotions.Ghost

end
