/-
The dual formula for the inverse of a conditional expectation.
-/
import Canon.Lemmas.FurtherNotions.KosakiIndex.Intertwiner
import Canon.Lemmas.FurtherNotions.KosakiIndex.Unique

/-!
# The dual formula for the inverse of a conditional expectation

Let `T` be the inverse of a normal faithful conditional expectation `E` of `M` onto `N`, so `T`
carries `θ^φ(ξ, ξ)` to `θ^(φ ∘ E)(ξ, ξ)` for the weights `φ` on `N`.  Then `E` carries
`θ^ψ(ξ, ξ)` to `θ^(ψ ∘ T)(ξ, ξ)` for the vector functionals `ψ` on the commutant of `M`.

## Main results

* `FurtherNotions.kosakiIndex.IsInverseWeight.map_eq_spatialForm`: the dual formula.
-/

universe u

open scoped InnerProductSpace ENNReal NNReal
open VonNeumannAlgebra Bicommutant

noncomputable section

namespace FurtherNotions.kosakiIndex

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A N M : VonNeumannAlgebra H} {E : (H →L[ℂ] H) → (H →L[ℂ] H)}

/-- If `x v ↦ x ξ` is bounded for `x` in `A`, then an operator of the commutant carries `v` to
`ξ`. -/
theorem exists_mem_commutant_apply_eq {v ξ : H} {C : ℝ} (h : ∀ x ∈ A, ‖x ξ‖ ≤ C * ‖x v‖) :
    ∃ S ∈ A.commutant, S v = ξ := by
  let W := orbitClosure A.toStarSubalgebra v
  have : CompleteSpace W := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let e : A.toStarSubalgebra →ₗ[ℂ] W :=
    { toFun := fun x => ⟨(x : H →L[ℂ] H) v, apply_mem_orbitClosure _ v x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let f : A.toStarSubalgebra →ₗ[ℂ] H :=
    { toFun := fun x => (x : H →L[ℂ] H) ξ
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have he : DenseRange e := by
    intro w
    rw [closure_subtype]
    refine closure_mono ?_ w.2
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨e ⟨x, hx⟩, ⟨_, rfl⟩, rfl⟩
  have hg : ∀ x, f.extendOfNorm e (e x) = f x := fun x =>
    LinearMap.extendOfNorm_eq he ⟨C, fun y => h y y.2⟩ x
  refine ⟨f.extendOfNorm e ∘L W.orthogonalProjectionOnto, mem_commutant_iff.2 fun y hy => ?_, ?_⟩
  · have h1 : ∀ w : W, y (f.extendOfNorm e w) =
        f.extendOfNorm e ⟨y w, map_mem_orbitClosure _ v hy w.2⟩ := fun w =>
      he.induction_on w (isClosed_eq (by fun_prop) (by fun_prop)) fun x => by
        rw [hg]
        exact (hg (⟨y, hy⟩ * x)).symm
    refine ContinuousLinearMap.ext fun u => (h1 _).trans (congrArg _ (Subtype.ext ?_))
    exact congrArg (fun B : H →L[ℂ] H => B u) (starProjection_orbitClosure_mem_centralizer _ v y hy)
  · have h1 : W.orthogonalProjectionOnto v = e 1 :=
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (e 1)
    rw [ContinuousLinearMap.comp_apply, h1, hg]
    rfl

/-- The bound of the operators of Connes for elements that are not normalised. -/
theorem enorm_inner_sq_le_spatialForm_mul {φ : (H →L[ℂ] H) → ℝ≥0∞}
    (hφ : ∀ (r : ℝ≥0) {x}, x ∈ A → 0 ≤ x → φ ((r : ℂ) • x) = r * φ x) {x : H →L[ℂ] H} (hx : x ∈ A)
    {ξ η : H} (h1 : spatialForm A φ ξ η ≠ ⊤) (h2 : φ (star x * x) ≠ ⊤) :
    ‖⟪η, x ξ⟫_ℂ‖ₑ ^ 2 ≤ spatialForm A φ ξ η * φ (star x * x) := by
  refine ENNReal.le_mul_of_forall_lt (.inr h2) (.inl h1) fun s hs r hr => ?_
  rcases eq_or_ne r ⊤ with rfl | hr'
  · rw [ENNReal.mul_top hs.ne_bot]
    exact le_top
  lift r to ℝ≥0 using hr'
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact not_lt_zero hr
  set c : ℝ≥0 := NNReal.sqrt r⁻¹ with hc
  have hcc : c ^ 2 = r⁻¹ := NNReal.sq_sqrt _
  have h3 : φ (star ((c : ℂ) • x) * (c : ℂ) • x) ≤ 1 := by
    have h4 : star ((c : ℂ) • x) * (c : ℂ) • x = ((r⁻¹ : ℝ≥0) : ℂ) • (star x * x) := by
      rw [star_smul, smul_mul_smul_comm, ← hcc, ← starRingEnd_apply, Complex.conj_ofReal]
      push_cast
      rw [sq]
    rw [h4, hφ _ (mul_mem (star_mem hx) hx) (star_mul_self_nonneg x)]
    calc _ ≤ ((r⁻¹ : ℝ≥0) : ℝ≥0∞) * r := by gcongr
      _ = 1 := by rw [← ENNReal.coe_mul, inv_mul_cancel₀ hr0, ENNReal.coe_one]
  have h4 : ‖⟪η, ((c : ℂ) • x) ξ⟫_ℂ‖ₑ ^ 2 ≤ s :=
    (le_iSup₂_of_le (f := fun z _ => ⨆ _ : φ (star z * z) ≤ 1, ‖⟪η, z ξ⟫_ℂ‖ₑ ^ 2) _
      (A.toStarSubalgebra.smul_mem hx _) (le_iSup_of_le h3 le_rfl)).trans hs.le
  have h5 : ‖(c : ℂ)‖ₑ ^ 2 = ((r⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    rw [← hcc, ENNReal.coe_pow, enorm_eq_nnnorm]
    simp
  rw [smul_apply, inner_smul_right, enorm_mul, mul_pow, h5] at h4
  calc _ = ((r⁻¹ : ℝ≥0) : ℝ≥0∞) * ‖⟪η, x ξ⟫_ℂ‖ₑ ^ 2 * r := by
        rw [mul_right_comm, ← ENNReal.coe_mul, inv_mul_cancel₀ hr0, ENNReal.coe_one, one_mul]
    _ ≤ _ := by gcongr

/-- The matrix coefficients of a product of elements of `M` and of the commutant of `N` are bounded
by the expectation and its inverse. -/
theorem enorm_inner_sq_le_vectorWeight (hE : Subfactor.IsExpectation N M E)
    (hf : Subfactor.IsFaithfulOn M E) {x y : H →L[ℂ] H} (hx : x ∈ M) (hy : y ∈ N.commutant)
    (v η : H) (h1 : inverseWeight M E (star y * y) v ≤ 1) :
    ‖⟪v, x (star y η)⟫_ℂ‖ₑ ^ 2 ≤ vectorWeight η (E (star x * x)) := by
  have hq := isStarProjection_cyclicProjection N η
  have ha : 0 ≤ star y * cyclicProjection N η * star (star y) :=
    star_right_conjugate_nonneg hq.nonneg _
  have haN : star y * cyclicProjection N η * star (star y) ∈ N.commutant :=
    mul_mem (mul_mem (star_mem hy) (cyclicProjection_mem N η)) (star_mem (star_mem hy))
  have h2 : spatialForm M (vectorWeight η ∘ E) (star y η) v ≤ 1 := by
    rw [← inverseWeight_eq_spatialForm hE hf (isNormalWeight_vectorWeight N η) ha
      (spatialForm_vectorWeight η (star_mem hy))]
    refine le_trans ((isNormalWeight_inverseWeight hE v).mono haN (mul_mem (star_mem hy) hy) ha ?_)
      h1
    simpa only [mul_one, star_star] using star_right_conjugate_le_conjugate hq.le_one (star y)
  refine (enorm_inner_sq_le_spatialForm_mul (φ := vectorWeight η ∘ E) (fun s z hz hz0 => ?_) hx
    (ne_top_of_le_ne_top ENNReal.one_ne_top h2) ENNReal.ofReal_ne_top).trans
    (mul_le_of_le_one_left' h2)
  rw [Function.comp_apply, hE.map_smul _ hz]
  exact (isNormalWeight_vectorWeight N η).map_smul s (hE.map_mem hz) (hE.map_nonneg hz hz0)

/-- **The dual formula of Kosaki.** For a vector functional `ψ` on the commutant of `M` the
expectation `E` carries `θ^ψ(ξ, ξ)` to `θ^(ψ ∘ T)(ξ, ξ)`, where `T` is the inverse of `E`. -/
theorem ofReal_reApplyInnerSelf_map_eq_spatialForm (hE : Subfactor.IsExpectation N M E)
    (hn : Subfactor.IsNormalOn M E) (hf : Subfactor.IsFaithfulOn M E) {S : H →L[ℂ] H} (hS : S ∈ M)
    (v η : H) :
    ENNReal.ofReal ((E (S * cyclicProjection M.commutant v * star S)).reApplyInnerSelf η) =
      spatialForm N.commutant (fun y => inverseWeight M E y v) (S v) η := by
  set p := cyclicProjection M.commutant v with hp
  have hpM : p ∈ M := cyclicProjection_commutant_mem M v
  have hps : star p = p := (isStarProjection_cyclicProjection M.commutant v).isSelfAdjoint
  have hpp : p * p = p := (isStarProjection_cyclicProjection M.commutant v).isIdempotentElem
  have hpv : p v = v := by simpa using cyclicProjection_apply (one_mem M.commutant) v
  have hSp : S * p * star S = star (p * star S) * (p * star S) := by
    rw [star_mul, star_star, hps, mul_assoc, mul_assoc, ← mul_assoc p, hpp]
  have hx : p * star S ∈ M := mul_mem hpM (star_mem hS)
  rw [hSp]
  refine le_antisymm ?_ (iSup₂_le fun y hy => iSup_le fun h1 => ?_)
  · obtain ⟨K, _, _, _, π, V, D⟩ := exists_isDilation hE
    let X : M.toStarSubalgebra := ⟨p * star S, hx⟩
    let S' : M.toStarSubalgebra := ⟨S, hS⟩
    let P : M.toStarSubalgebra := ⟨p, hpM⟩
    set C := spatialForm N.commutant (fun y => inverseWeight M E y v) (S v) η with hC
    rcases eq_or_ne C ⊤ with h | h
    · rw [h]; exact le_top
    -- the bound holds on the values of the intertwiners, hence on their closure
    have h1 : ∀ T : H →L[ℂ] K, (∀ x : M.toStarSubalgebra, T ∘L (x : H →L[ℂ] H) = π x ∘L T) →
        ‖⟪π (star S') (V η), T v⟫_ℂ‖ₑ ^ 2 ≤ C * ‖T v‖ₑ ^ 2 := by
      intro T hT
      have h2 := D.inverseWeight_le hT v
      have h3 := (enorm_inner_sq_le_spatialForm_mul (φ := fun y => inverseWeight M E y v)
        (isNormalWeight_inverseWeight hE v).map_smul (D.adjoint_comp_mem hE hT) h
        (ne_top_of_le_ne_top (by simp) h2)).trans (mul_le_mul_right h2 C)
      have h4 : T (S v) = π S' (T v) := congrArg (fun A : H →L[ℂ] K => A v) (hT S')
      rwa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, h4,
        ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint, ← map_star]
        at h3
    have h2 : ‖⟪π (star S') (V η), π X (V η)⟫_ℂ‖ₑ ^ 2 ≤ C * ‖π X (V η)‖ₑ ^ 2 := by
      have hcl : IsClosed {w : K | ‖⟪π (star S') (V η), w⟫_ℂ‖ₑ ^ 2 ≤ C * ‖w‖ₑ ^ 2} :=
        isClosed_le ((ENNReal.continuous_pow 2).comp (continuous_const.inner continuous_id).enorm)
          ((ENNReal.continuous_const_mul h).comp ((ENNReal.continuous_pow 2).comp continuous_enorm))
      have hX : π X (V η) = π P (π (star S') (V η)) := by
        rw [← mul_apply_eq_comp, ← map_mul]
        rfl
      rw [hX]
      refine closure_minimal ?_ hcl
        (apply_cyclicProjection_mem_closure (D.isNormalMap hE hn) v (π (star S') (V η)))
      rintro _ ⟨T, hT, rfl⟩
      exact h1 T hT
    have h3 : ⟪π (star S') (V η), π X (V η)⟫_ℂ = ⟪π X (V η), π X (V η)⟫_ℂ := by
      rw [D.inner_apply_apply, D.inner_apply_apply, ← hSp]
      simp [S', X, mul_assoc]
    have h4 : ENNReal.ofReal ((E (star (p * star S) * (p * star S))).reApplyInnerSelf η) =
        ‖π X (V η)‖ₑ ^ 2 := by
      rw [ContinuousLinearMap.reApplyInnerSelf_apply, inner_re_symm, ← D.inner_apply_apply X X η η,
        inner_self_eq_norm_sq, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    have h5 : ‖⟪π X (V η), π X (V η)⟫_ℂ‖ₑ = ‖π X (V η)‖ₑ ^ 2 := by
      simp [inner_self_eq_norm_sq_to_K, enorm_eq_nnnorm]
    rw [h4]
    rcases eq_or_ne (π X (V η)) 0 with h0 | h0
    · simp [h0]
    rw [h3, h5, sq (‖π X (V η)‖ₑ ^ 2)] at h2
    exact (ENNReal.mul_le_mul_iff_left (pow_ne_zero 2 (enorm_ne_zero.2 h0)) (by simp)).1 h2
  · refine (le_of_eq ?_).trans (enorm_inner_sq_le_vectorWeight hE hf hx hy v η h1)
    rw [← ofReal_norm, ← ofReal_norm, ← norm_inner_symm, mul_apply_eq_comp, ← hps,
      ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, hpv, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]

omit [CompleteSpace H] in
/-- A positive operator is determined by its quadratic form. -/
theorem eq_of_reApplyInnerSelf_eq {a b : H →L[ℂ] H} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ η, a.reApplyInnerSelf η = b.reApplyInnerSelf η) : a = b := by
  refine ContinuousLinearMap.coe_injective ((ext_inner_map _ _).1 fun η => ?_)
  have h1 : ∀ {c : H →L[ℂ] H}, 0 ≤ c → ⟪c η, η⟫_ℂ = c.reApplyInnerSelf η := fun hc =>
    ((ContinuousLinearMap.nonneg_iff_isPositive _).1 hc).isSymmetric.coe_re_inner_apply_self η
      |>.symm
  exact (h1 ha).trans ((congrArg _ (h η)).trans (h1 hb).symm)

/-- **The dual formula of Kosaki.** For a vector functional `ψ` on the commutant of `M` and a vector
`ξ` with a bounded operator `a = θ^ψ(ξ, ξ)` the expectation `E` carries `a` to `θ^(ψ ∘ T)(ξ, ξ)`,
where `T` is the inverse of `E`. -/
theorem IsInverseWeight.map_eq_spatialForm {T : (H →L[ℂ] H) → H → ℝ≥0∞}
    (hT : IsInverseWeight N M E T) {ζ ξ : H} {a : H →L[ℂ] H} (ha : 0 ≤ a)
    (h : ∀ η, ENNReal.ofReal (a.reApplyInnerSelf η) =
      spatialForm M.commutant (vectorWeight ζ) ξ η) (η : H) :
    ENNReal.ofReal ((E a).reApplyInnerSelf η) = spatialForm N.commutant (fun y => T y ζ) ξ η := by
  obtain ⟨S, hS, rfl⟩ : ∃ S ∈ M, S ζ = ξ := by
    rw [← M.commutant_commutant]
    refine exists_mem_commutant_apply_eq (C := √‖a‖) fun x hx => ?_
    have h1 := enorm_inner_sq_le_spatialForm_mul (φ := vectorWeight ζ)
      (isNormalWeight_vectorWeight M.commutant ζ).map_smul hx (ξ := ξ) (η := x ξ)
      (h _ ▸ ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
    rw [← h, vectorWeight_star_mul_self, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul' (sq_nonneg _), ENNReal.ofReal_le_ofReal_iff (mul_nonneg
        (((ContinuousLinearMap.nonneg_iff_isPositive _).1 ha).2 _) (sq_nonneg _)),
      inner_self_eq_norm_sq_to_K] at h1
    have h2 : a.reApplyInnerSelf (x ξ) ≤ ‖a‖ * ‖x ξ‖ ^ 2 := by
      refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (a.le_opNorm _) (norm_nonneg _)
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (norm_nonneg a)]
    rcases (sq_nonneg ‖x ξ‖).eq_or_lt with h3 | h3
    · rw [← h3]
      positivity
    · refine le_of_mul_le_mul_left ?_ h3
      calc ‖x ξ‖ ^ 2 * ‖x ξ‖ ^ 2 = ‖((‖x ξ‖ : ℝ) : ℂ) ^ 2‖ ^ 2 := by simp [← sq]
        _ ≤ ‖a‖ * ‖x ξ‖ ^ 2 * ‖x ζ‖ ^ 2 := h1.trans (by gcongr)
        _ = _ := by ring
  have hp := isStarProjection_cyclicProjection M.commutant ζ
  have hpos : 0 ≤ S * cyclicProjection M.commutant ζ * star S :=
    star_right_conjugate_nonneg hp.nonneg S
  obtain rfl : a = S * cyclicProjection M.commutant ζ * star S :=
    eq_of_reApplyInnerSelf_eq ha hpos fun η => by
      have h1 := (h η).trans (spatialForm_vectorWeight ζ (by rwa [commutant_commutant]) η).symm
      rwa [ENNReal.ofReal_eq_ofReal_iff (((ContinuousLinearMap.nonneg_iff_isPositive _).1 ha).2 η)
        (((ContinuousLinearMap.nonneg_iff_isPositive _).1 hpos).2 η)] at h1
  rw [ofReal_reApplyInnerSelf_map_eq_spatialForm hT.1 hT.2.1 hT.2.2.1 hS]
  refine iSup_congr fun y => iSup_congr fun hy => ?_
  simp only [hT.eq_inverseWeight (mul_mem (star_mem hy) hy) (star_mul_self_nonneg y)]

end FurtherNotions.kosakiIndex

end
