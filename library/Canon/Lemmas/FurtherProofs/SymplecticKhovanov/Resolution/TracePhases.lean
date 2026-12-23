/-
Squared phases of resolutions over the origin and far out.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.Degrees
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.Lines

/-!
# Squared phases of resolutions

Over the origin, and at the corners, the tangent spaces of a resolution are products with lines in
the planes, so that its squared phases determine those of the parts there.

## Main results

* `SymplecticKhovanov.hasSquaredPhase_of_lines`: the phases of a product with lines.
* `SymplecticKhovanov.IsTrace.hasSquaredPhase_zero`: the phases over the origin.
* `SymplecticKhovanov.IsTrace.hasSquaredPhase_corner`: the phases at the corners.
-/

open EmbeddedKahler FurtherTheory.SymplecticKhovanov Function Module Set
open scoped ContDiff

noncomputable section

namespace SymplecticKhovanov

variable {d N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ}

/-- The product of volume forms on vectors of the factors, one in each plane. -/
theorem planeVolume_append_single (p : PlaneSpace E N) (b : Fin d → E) (c : Fin N → ℂ) :
    planeVolume N η p (Fin.append (fun i => WithLp.toLp 2 (b i, 0)) fun k =>
      WithLp.toLp 2 (0, EuclideanSpace.single k (c k))) = (∏ k, c k) * η p.fst b := by
  have h1 := (planeVolume N η p).map_smul_univ (Fin.append (fun _ => 1) c)
    (Fin.append (fun i => WithLp.toLp 2 (b i, 0)) fun k =>
      WithLp.toLp 2 (0, EuclideanSpace.single k 1))
  rw [planeVolume_append, one_pow, one_mul, Fin.prod_univ_add] at h1
  simp only [Fin.append_left, Fin.append_right, Finset.prod_const_one, one_mul] at h1
  refine Eq.trans (congrArg _ (funext (Fin.addCases (fun i => ?_) fun k => ?_))) h1
  · simp
  · rw [Fin.append_right, Fin.append_right, Fin.append_right]
    refine WithLp.ofLp_injective 2 (Prod.ext (smul_zero _).symm (WithLp.ofLp_injective 2 ?_))
    exact (congrArg (Pi.single k) (mul_one (c k)).symm).trans (Pi.single_smul k (c k) 1)

/-- **The squared phases of a product with lines** determine those of the first factor. -/
theorem hasSquaredPhase_of_lines [FiniteDimensional ℂ E] {p : PlaneSpace E N}
    {Λ : Submodule ℝ (PlaneSpace E N)} {Λ₀ : Submodule ℝ E} (hΛ : finrank ℝ Λ = d + N)
    (hΛ₀ : finrank ℝ Λ₀ = d) {α : Fin N → ℝ} (h₁ : ∀ v ∈ Λ₀, WithLp.toLp 2 (v, 0) ∈ Λ)
    (h₂ : ∀ k, WithLp.toLp 2 (0, EuclideanSpace.single k
      (Complex.exp ((Real.pi * α k : ℝ) * Complex.I))) ∈ Λ) {t : ℝ}
    (h : HasSquaredPhase (planeVolume N η p) Λ (Circle.exp (2 * Real.pi * t))) :
    HasSquaredPhase (η p.fst) Λ₀ (Circle.exp (2 * Real.pi * (t - ∑ k, α k))) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal _
  have : FiniteDimensional ℝ (PlaneSpace E N) := FiniteDimensional.complexToReal _
  let b := finBasisOfFinrankEq ℝ Λ₀ hΛ₀
  let c (k : Fin N) : ℂ := Complex.exp ((Real.pi * α k : ℝ) * Complex.I)
  let B : Fin (d + N) → PlaneSpace E N := Fin.append (fun i => WithLp.toLp 2 ((b i : E), 0))
    fun k => WithLp.toLp 2 (0, EuclideanSpace.single k (c k))
  have hB : LinearIndependent ℝ B := Fintype.linearIndependent_iff.2 fun g hg => by
    rw [Fin.sum_univ_add] at hg
    simp only [B, Fin.append_left, Fin.append_right] at hg
    refine Fin.addCases (Fintype.linearIndependent_iff.1 b.linearIndependent _ (Subtype.ext ?_))
      fun k => ?_
    · have h3 := congrArg (WithLp.fstL 2 ℝ E (EuclideanSpace ℂ (Fin N))) hg
      rw [map_add, map_sum, map_sum] at h3
      simpa using h3
    · have h3 := congrArg (((EuclideanSpace.proj k).restrictScalars ℝ).comp
        (WithLp.sndL 2 ℝ E (EuclideanSpace ℂ (Fin N)))) hg
      rw [map_add, map_sum, map_sum] at h3
      simpa [c, Complex.exp_ne_zero] using h3
  have hmem (j : Fin (d + N)) : B j ∈ Λ := by
    refine Fin.addCases (fun i => ?_) (fun k => ?_) j
    · simpa only [B, Fin.append_left] using h₁ _ (b i).2
    · simpa only [B, Fin.append_right] using h₂ k
  have hs : Submodule.span ℝ (range B) = Λ := Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.2 (range_subset_iff.2 hmem)) (by
      rw [finrank_span_eq_card hB, hΛ, Fintype.card_fin])
  obtain ⟨h3, h4⟩ := phase_eq_of_basis h hB hs
  rw [planeVolume_append_single] at h3 h4
  have h5 : ∏ k, c k = Complex.exp ((Real.pi * ∑ k, α k : ℝ) * Complex.I) := by
    rw [Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  refine ⟨b, right_ne_zero_of_mul h3, ?_⟩
  rw [h5, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, mul_pow, mul_div_assoc] at h4
  rw [← mul_right_inj' (pow_ne_zero 2 (Complex.exp_ne_zero ((Real.pi * ∑ k, α k : ℝ) * Complex.I))),
    ← h4, Circle.coe_exp, Circle.coe_exp, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- A submanifold that contains a segment of a line in a plane contains its direction. -/
theorem mem_tangent_of_update {V : Set (PlaneSpace E N)} {y : E} {ζ : Fin N → ℂ} {k : Fin N} {w : ℂ}
    (h : ∀ c ∈ Icc (0 : ℝ) 1, planePoint y (update ζ k (ζ k + c * w)) ∈ V) (x : ℝ) :
    WithLp.toLp 2 (0, EuclideanSpace.single k (x * w)) ∈ tangent V (planePoint y ζ) := by
  have h1 : WithLp.toLp 2 (0, EuclideanSpace.single k w) ∈ tangent V (planePoint y ζ) := by
    refine Submodule.subset_span ?_
    have h1 := mem_tangentConeAt_of_segment_subset (s := V) (x := planePoint y ζ)
      (y := planePoint y ζ + WithLp.toLp 2 (0, EuclideanSpace.single k w)) ?_
    · rwa [add_sub_cancel_left] at h1
    · rw [segment_eq_image']
      rintro _ ⟨c, hc, rfl⟩
      rw [add_sub_cancel_left]
      refine (congrArg (· ∈ V) (WithLp.ofLp_injective 2 (Prod.ext ?_ (WithLp.ofLp_injective 2
        (funext fun l => ?_))))).mp (h c hc)
      · exact ((congrArg (y + ·) (smul_zero c)).trans (add_zero y)).symm
      · change update ζ k (ζ k + c * w) l = ζ l + c • (Pi.single k w : Fin N → ℂ) l
        rcases eq_or_ne l k with rfl | hl
        · simp
        · simp [hl]
  refine (congrArg (· ∈ tangent V (planePoint y ζ)) (WithLp.ofLp_injective 2 (Prod.ext
    (smul_zero x) (WithLp.ofLp_injective 2 ?_)))).mp (Submodule.smul_mem _ x h1)
  exact (Pi.single_smul (f := fun _ => ℂ) k x w).symm

/-- The derivative of the inclusion of a copy of the first factor. -/
theorem hasFDerivAt_planePoint (ζ : Fin N → ℂ) (y : E) :
    HasFDerivAt (fun y => (planePoint y ζ : PlaneSpace E N))
      (((WithLp.prodContinuousLinearEquiv 2 ℝ E (EuclideanSpace ℂ (Fin N))).symm :
        E × EuclideanSpace ℂ (Fin N) →L[ℝ] PlaneSpace E N).comp (.inl ℝ E _)) y := by
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ E (EuclideanSpace ℂ (Fin N))).symm
  exact e.hasFDerivAt.comp y (hasFDerivAt_prodMk_left y (WithLp.toLp 2 ζ))

/-- A submanifold that contains a copy of a subset contains its tangent vectors. -/
theorem mem_tangent_of_planePoint {V : Set (PlaneSpace E N)} {A : Set E} {ζ : Fin N → ℂ}
    (h : ∀ y ∈ A, planePoint y ζ ∈ V) {y v : E} (hv : v ∈ tangent A y) :
    WithLp.toLp 2 (v, 0) ∈ tangent V (planePoint y ζ) := by
  have h1 := hasFDerivAt_planePoint ζ y
  have h2 := fderiv_mem_tangent h1.differentiableAt h hv
  rwa [h1.fderiv] at h2

variable {K : Set E} {L : (Fin N → Bool) → Set E} {V : Set (PlaneSpace E N)} {r t : ℝ}
  (h : IsTrace d K L V r) [FiniteDimensional ℂ E] {y : E}
include h

/-- **The squared phases over the origin.** -/
theorem IsTrace.hasSquaredPhase_zero (hK : HigherBord.IsSubmanifold d K) (hy : y ∈ K)
    (hp : HasSquaredPhase (planeVolume N η (planePoint y 0)) (tangent V (planePoint y 0))
      (Circle.exp (2 * Real.pi * t))) :
    HasSquaredPhase (η y) (tangent K y) (Circle.exp (2 * Real.pi * (t - N / 4))) := by
  have h1 := SeidelSmith.finrank_tangent_of_isSubmanifold h.isSubmanifold ((h.mem_zero_iff y).2 hy)
  have h2 := SeidelSmith.finrank_tangent_of_isSubmanifold hK hy
  obtain ⟨ρ, hρ, h3⟩ := h.exists_diagonal
  have h4 (k : Fin N) : WithLp.toLp 2 (0, EuclideanSpace.single k (Complex.exp
      ((Real.pi * (1 / 4) : ℝ) * Complex.I))) ∈ tangent V (planePoint y 0) := by
    have h5 := mem_tangent_of_update (V := V) (y := y) (ζ := 0) (k := k)
      (w := (ρ / 2 : ℝ) * (1 + Complex.I)) (fun c hc => ?_) (√2 / ρ)
    · rwa [show Complex.exp ((Real.pi * (1 / 4) : ℝ) * Complex.I) =
        (√2 / ρ : ℝ) * ((ρ / 2 : ℝ) * (1 + Complex.I)) from ?_]
      rw [mul_one_div, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_four, Real.sin_pi_div_four, ← mul_assoc, ← Complex.ofReal_mul,
        div_mul_div_cancel₀ hρ.ne', mul_add, mul_one]
    · have h6 : ‖1 + Complex.I‖ ≤ 2 := (norm_add_le _ _).trans_eq (by norm_num)
      rw [Pi.zero_apply, zero_add, ← mul_assoc, ← Complex.ofReal_mul]
      refine (h3 _ ((h.mem_zero_iff y).2 hy) k (by simpa [planePoint] using hρ.le)).2 _ ?_
      rw [norm_mul, Complex.norm_of_nonneg (mul_nonneg hc.1 (half_pos hρ).le)]
      exact (mul_le_mul (mul_le_of_le_one_left (half_pos hρ).le hc.2) h6 (norm_nonneg _)
        (half_pos hρ).le).trans_eq (div_mul_cancel₀ ρ two_ne_zero)
  have h5 : HasSquaredPhase (η y) (tangent K y)
      (Circle.exp (2 * Real.pi * (t - ∑ _k : Fin N, 1 / 4))) :=
    hasSquaredPhase_of_lines h1 h2
      (fun v hv => mem_tangent_of_planePoint (fun y hy => (h.mem_zero_iff y).2 hy) hv) h4 hp
  simpa [div_eq_mul_inv] using h5

/-- **The squared phases at the corners.** -/
theorem IsTrace.hasSquaredPhase_corner {S : Fin N → Bool} (hL : HigherBord.IsSubmanifold d (L S))
    (hy : y ∈ L S) (hp : HasSquaredPhase (planeVolume N η (planePoint y (corner r S)))
      (tangent V (planePoint y (corner r S))) (Circle.exp (2 * Real.pi * t))) :
    HasSquaredPhase (η y) (tangent (L S) y)
      (Circle.exp (2 * Real.pi * (t - ∑ k, if S k then 0 else 1 / 2))) := by
  have h1 := SeidelSmith.finrank_tangent_of_isSubmanifold h.isSubmanifold
    ((h.mem_corner_iff S y).2 hy)
  refine hasSquaredPhase_of_lines h1 (SeidelSmith.finrank_tangent_of_isSubmanifold hL hy)
    (fun v hv => mem_tangent_of_planePoint (fun y hy => (h.mem_corner_iff S y).2 hy) hv)
    (fun k => ?_) hp
  have h2 : ‖corner r S k‖ = r := by
    simp only [corner]
    split_ifs <;> simp [abs_of_pos h.pos]
  have h3 := mem_tangent_of_update (V := V) (y := y) (ζ := corner r S) (k := k)
    (w := corner r S k) (fun c hc => ?_) r⁻¹
  · rwa [show Complex.exp ((Real.pi * if S k then 0 else 1 / 2 : ℝ) * Complex.I) =
      (r⁻¹ : ℝ) * corner r S k from ?_]
    have h4 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h.pos.ne'
    simp only [corner]
    split_ifs
    · simp [h4]
    · rw [mul_one_div, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]
      simp [h4]
  · rw [← one_add_mul, ← Complex.ofReal_one, ← Complex.ofReal_add]
    refine h.update_mem _ ((h.mem_corner_iff S y).2 hy) k h2.ge (1 + c) ?_
    have h3 : 0 ≤ 1 + c := add_nonneg zero_le_one hc.1
    refine le_of_le_of_eq ?_ (norm_mul _ _).symm
    rw [Complex.norm_of_nonneg h3]
    exact (le_mul_of_one_le_left h.pos.le (le_add_of_nonneg_right hc.1)).trans_eq
      (congrArg ((1 + c) * ·) h2.symm)

end SymplecticKhovanov
