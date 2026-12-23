import Canon.Published.Subfactor.FiniteIndexHom
import Canon.Subfactor.Witnesses.StepMaps

/-!
# Homomorphisms of finite index into matrices

Let `N` be a von Neumann algebra on `H` and let the isometries `v i : H → K` have orthogonal ranges
that span `K`, so that the operators on `K` with entries in `N` are the matrices over `N`. Both
`MatrixAmplification.IsFiniteIndexHom` and `Published.Subfactor.IsFiniteIndexHom` say that a
homomorphism `θ` of `N` into the matrices, unital or not, has finite index in its corner. The first
asks for a map `F` of the corner into `θ N` that is bimodular and preserves a trace, and for a
constant with `‖y* y‖ ≤ C ‖F (y* y)‖`. The second asks for the conditional expectation `E` that
preserves a trace, and for a constant `c > 0` with `c x ≤ E x` for positive `x`.

The two kinds of maps are the same. The inequality of operators gives the inequality of norms.
Conversely, let `x` be positive in the corner and let `F x = θ h` with `h ≥ 0`. The inequality of
norms bounds the compression of `x` by `θ (h + ε)^(-1/2)`, whose image under `F` has norm at most
`1`; undoing the compression gives `x ≤ C (F x + ε)`.

## Main results

* `Published.Links.FiniteIndexHom.isFiniteIndexHom_iff`: the two notions agree.
* `Published.Links.FiniteIndexHom.isFiniteIndexHom_iff_of_isFactorB`: they agree for matrices over a
  factor, with the trace given by the diagonal entries.
-/

open MatrixAmplification (matrices entry IsIsometryFamily)

namespace Published.Links.FiniteIndexHom

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {N : VonNeumannAlgebra H} {R : VonNeumannAlgebra K} {t t' : (K →L[ℂ] K) → ℂ}

/-- For a positive element `h` of a von Neumann algebra and `ε > 0`, the square root `b` of `h + ε`
and its inverse `a` lie in the algebra. -/
theorem exists_inv_sqrt {h : H →L[ℂ] H} (hN : h ∈ N) (h0 : 0 ≤ h) {ε : ℝ} (hε : 0 < ε) :
    ∃ a ∈ N, ∃ b ∈ N, IsSelfAdjoint a ∧ IsSelfAdjoint b ∧ a * b = 1 ∧ b * b = h + ε • 1 := by
  have hs : ∀ s ∈ spectrum ℝ h, 0 < s + ε := fun s hs =>
    add_pos_of_nonneg_of_pos (spectrum_nonneg_of_nonneg h0 hs) hε
  have hsa : IsSelfAdjoint h := h0.isSelfAdjoint
  have hf : ContinuousOn (fun s : ℝ => (√(s + ε))⁻¹) (spectrum ℝ h) :=
    ContinuousOn.inv₀ (by fun_prop) fun s h1 => (Real.sqrt_pos.2 (hs s h1)).ne'
  refine ⟨cfc (fun s : ℝ => (√(s + ε))⁻¹) h, N.cfc_mem hN _, cfc (fun s : ℝ => √(s + ε)) h,
    N.cfc_mem hN _, IsSelfAdjoint.cfc, IsSelfAdjoint.cfc, ?_, ?_⟩
  · rw [← cfc_mul _ _ h, ← cfc_one ℝ h]
    exact cfc_congr fun s h1 => inv_mul_cancel₀ (Real.sqrt_pos.2 (hs s h1)).ne'
  · rw [← cfc_mul _ _ h, cfc_congr (g := fun s : ℝ => s + ε) fun s h1 =>
      Real.mul_self_sqrt (hs s h1).le, cfc_add_const ε _ h, cfc_id' ℝ h,
      Algebra.algebraMap_eq_smul_one]

/-- Let `θ` be a homomorphism of `N` into `R` and let `F` be a bimodular map of the corner of `θ 1`
into `θ N` that preserves a trace. If `‖y* y‖ ≤ C ‖F (y* y)‖` for all `y` in the corner, then
`x ≤ C F x` for all positive `x` in the corner. -/
theorem le_smul_of_forall_norm_le (ht : R.IsTrace t) {θ : (H →L[ℂ] H) → (K →L[ℂ] K)}
    (hθR : ∀ a ∈ N, θ a ∈ R) (hadd : ∀ a ∈ N, ∀ b ∈ N, θ (a + b) = θ a + θ b)
    (hsmul : ∀ (c : ℂ), ∀ a ∈ N, θ (c • a) = c • θ a)
    (hmul : ∀ a ∈ N, ∀ b ∈ N, θ (a * b) = θ a * θ b)
    (hstar : ∀ a ∈ N, θ (star a) = star (θ a)) {F : (K →L[ℂ] K) → (K →L[ℂ] K)}
    (hF : ∀ y ∈ R, θ 1 * y * θ 1 = y → ∃ a ∈ N, F y = θ a)
    (hFbim : ∀ a ∈ N, ∀ b ∈ N, ∀ y ∈ R, θ 1 * y * θ 1 = y → F (θ a * y * θ b) = θ a * F y * θ b)
    (hFt : ∀ y ∈ R, θ 1 * y * θ 1 = y → t (F y) = t y) {C : ℝ} (hC : 0 ≤ C)
    (hFpp : ∀ y ∈ R, θ 1 * y * θ 1 = y → ‖star y * y‖ ≤ C * ‖F (star y * y)‖)
    {x : K →L[ℂ] K} (hx : x ∈ R) (hx1 : θ 1 * x * θ 1 = x) (hx0 : 0 ≤ x) : x ≤ C • F x := by
  have h1N : (1 : H →L[ℂ] H) ∈ N := one_mem N
  have hpp : θ 1 * θ 1 = θ 1 := by rw [← hmul 1 h1N 1 h1N, one_mul]
  have hpstar : star (θ 1) = θ 1 := by rw [← hstar 1 h1N, star_one]
  have hxp : x * θ 1 = x := by rw [← hx1, mul_assoc, hpp]
  -- a square root of `x` in the corner
  obtain ⟨s, hs, hsa, rfl⟩ := R.exists_mem_isSelfAdjoint_mul_self_eq hx hx0
  have hsp : s * θ 1 = s := by
    refine (sub_eq_zero.1 (CStarRing.star_mul_self_eq_zero_iff _ |>.1 ?_)).symm
    rw [star_sub, star_mul, hpstar, hsa.star_eq, sub_mul, mul_sub, mul_sub, ← mul_assoc, hxp,
      mul_assoc (θ 1) s (s * θ 1), ← mul_assoc s, hxp, mul_assoc, sub_self, sub_self, sub_self]
  have hps : θ 1 * s = s := by
    have := congrArg star hsp
    rwa [star_mul, hpstar, hsa.star_eq] at this
  obtain ⟨h, hN, h0, hFh⟩ := VonNeumannAlgebra.exists_nonneg_map_eq ht hθR hadd hsmul hmul hstar rfl
    hF hFbim hFt hs (by rw [hps, hsp])
  rw [hsa.star_eq] at hFh
  have hle : ∀ ε : ℝ, 0 < ε → s * s ≤ C • (F (s * s) + ε • θ 1) := by
    intro ε hε
    obtain ⟨a, ha, b, hb, hasa, hbsa, hab, hbb⟩ := exists_inv_sqrt hN h0 hε
    have hba : b * a = 1 := by rw [← hasa.star_eq, ← hbsa.star_eq, ← star_mul, hab, star_one]
    have hθa : star (θ a) = θ a := by rw [← hstar a ha, hasa.star_eq]
    have hθb : star (θ b) = θ b := by rw [← hstar b hb, hbsa.star_eq]
    have hθab : θ a * θ b = θ 1 := by rw [← hmul a ha b hb, hab]
    have hθba : θ b * θ a = θ 1 := by rw [← hmul b hb a ha, hba]
    have hθap : θ a * θ 1 = θ a := by rw [← hmul a ha 1 h1N, mul_one]
    -- the compression of `x` by `θ a` has norm at most `C`
    have h1 : a * h * a ≤ 1 := by
      have h2 : h ≤ b * b := hbb ▸ le_add_of_nonneg_right (smul_nonneg hε.le zero_le_one)
      have h3 := star_left_conjugate_le_conjugate h2 a
      rwa [hasa.star_eq, ← mul_assoc, hab, one_mul, hba] at h3
    have h2 : ‖θ (a * h * a)‖ ≤ 1 := by
      have hmem : a * h * a ∈ N := mul_mem (mul_mem ha hN) ha
      have h4 : 0 ≤ a * h * a := by
        have := star_left_conjugate_nonneg h0 a
        rwa [hasa.star_eq] at this
      have h5 : θ (a * h * a) ≤ θ 1 := by
        rw [← sub_add_cancel 1 (a * h * a), hadd _ (sub_mem h1N hmem) _ hmem]
        exact le_add_of_nonneg_left (VonNeumannAlgebra.map_nonneg_of_forall_map_mul hmul hstar
          (sub_mem h1N hmem) (sub_nonneg.2 h1))
      exact (CStarAlgebra.norm_le_one_iff_of_nonneg _
        (VonNeumannAlgebra.map_nonneg_of_forall_map_mul hmul hstar hmem h4)).2
          (h5.trans (IsStarProjection.le_one ⟨hpp, hpstar⟩))
    have h3 : ‖θ a * (s * s) * θ a‖ ≤ C := by
      have h4 := hFpp (s * θ a) (mul_mem hs (hθR a ha)) (by
        rw [← mul_assoc, hps, mul_assoc, hθap])
      have h5 : star (s * θ a) * (s * θ a) = θ a * (s * s) * θ a := by
        rw [star_mul, hθa, hsa.star_eq]
        simp only [mul_assoc]
      rw [h5, hFbim a ha a ha _ hx hx1, hFh, ← hmul a ha h hN, ← hmul _ (mul_mem ha hN) a ha] at h4
      exact h4.trans (mul_le_of_le_one_right hC h2)
    have h4 : θ a * (s * s) * θ a ≤ C • 1 := by
      have h5 := (star_left_conjugate_nonneg hx0 (θ a)).isSelfAdjoint.le_algebraMap_norm_self
      rw [hθa, Algebra.algebraMap_eq_smul_one] at h5
      exact h5.trans (smul_le_smul_of_nonneg_right h3 zero_le_one)
    -- undo the compression
    have h5 := star_left_conjugate_le_conjugate h4 (θ b)
    have h6 : θ b * (θ a * (s * s) * θ a) * θ b = s * s := by
      rw [← mul_assoc, ← mul_assoc, hθba, mul_assoc, hθab, hx1]
    have h7 : θ (ε • 1) = ε • θ 1 := hsmul ε 1 h1N
    rwa [hθb, h6, mul_smul_comm, mul_one, smul_mul_assoc, ← hmul b hb b hb, hbb,
      hadd h hN (ε • 1) (N.smul_mem (ε : ℂ) h1N), h7, ← hFh] at h5
  have hlim : Filter.Tendsto (fun ε : ℝ => C • (F (s * s) + ε • θ 1)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (C • (F (s * s) + (0 : ℝ) • θ 1))) :=
    Filter.Tendsto.mono_left (Continuous.tendsto (by fun_prop) 0) nhdsWithin_le_nhds
  rw [zero_smul, add_zero] at hlim
  exact ge_of_tendsto hlim (Filter.eventually_of_mem self_mem_nhdsWithin hle)

section Expectation

open Published.Subfactor

variable {Θ : N.toStarSubalgebra →⋆ₙₐ[ℂ] R.toStarSubalgebra} {E : (K →L[ℂ] K) → (K →L[ℂ] K)}

/-- A homomorphism of algebras of operators is multiplicative on operators. -/
theorem coe_map_mul (a b : N.toStarSubalgebra) : (Θ (a * b) : K →L[ℂ] K) = Θ a * Θ b := by
  rw [map_mul]
  rfl

/-- A homomorphism of algebras of operators respects the adjoints of operators. -/
theorem coe_map_star (a : N.toStarSubalgebra) :
    (Θ (star a) : K →L[ℂ] K) = star (Θ a : K →L[ℂ] K) := by
  rw [map_star]
  rfl

/-- An element of the image is determined by its products with the image under a trace. -/
theorem map_eq_map_of_forall_trace (ht : R.IsTrace t) {a b : N.toStarSubalgebra}
    (h : ∀ c, t ((Θ a : K →L[ℂ] K) * Θ c) = t ((Θ b : K →L[ℂ] K) * Θ c)) :
    (Θ a : K →L[ℂ] K) = Θ b := by
  have h1 : (Θ (a - b) : K →L[ℂ] K) = Θ a - Θ b := by
    rw [map_sub]
    rfl
  have h2 := ht.eq_zero_of_star_mul_self (star_mem (Θ (a - b)).2) (by
    rw [star_star, ← coe_map_star, h1, sub_mul]
    exact (ht.map_sub (mul_mem (Θ a).2 (Θ _).2) (mul_mem (Θ b).2 (Θ _).2)).trans
      (sub_eq_zero.2 (h _)))
  rwa [star_eq_zero, h1, sub_eq_zero] at h2

/-- The conditional expectation of the corner `Θ 1 * R * Θ 1` onto the image of `Θ` that preserves
the trace is the same as a map into the image that is bimodular over the image and preserves the
trace. -/
theorem isCornerExpectation_iff (ht : R.IsTrace t) :
    IsCornerExpectation t Θ E ↔
      ∀ y ∈ R, (Θ 1 : K →L[ℂ] K) * y * Θ 1 = y → (∃ a, E y = Θ a) ∧
        (∀ a b, E (Θ a * y * Θ b) = Θ a * E y * Θ b) ∧ t (E y) = t y := by
  have h1 : ∀ a, (Θ a : K →L[ℂ] K) * Θ 1 = Θ a := fun a => by rw [← coe_map_mul, mul_one]
  have h2 : ∀ a, (Θ 1 : K →L[ℂ] K) * Θ a = Θ a := fun a => by rw [← coe_map_mul, one_mul]
  constructor
  · intro hE y hy hy1
    obtain ⟨⟨d, hd⟩, h⟩ := hE y hy hy1
    have hy2 : y * Θ 1 = y := by rw [← hy1, mul_assoc, h1]
    refine ⟨⟨d, hd⟩, fun a b => ?_, ?_⟩
    · obtain ⟨⟨e, he⟩, h'⟩ := hE (Θ a * y * Θ b) (mul_mem (mul_mem (Θ a).2 hy) (Θ b).2) (by
        rw [← mul_assoc, ← mul_assoc, h2, mul_assoc, h1])
      rw [he, hd, ← coe_map_mul, ← coe_map_mul]
      refine map_eq_map_of_forall_trace ht fun c => ?_
      have h3 : ∀ z ∈ R, t (Θ a * z * Θ b * Θ c) = t (z * Θ (b * c * a)) := fun z hz => by
        rw [mul_assoc, mul_assoc, ht.mul_comm (Θ a).2 (mul_mem hz (mul_mem (Θ b).2 (Θ c).2)),
          coe_map_mul, coe_map_mul, mul_assoc]
      rw [← he, h' c, coe_map_mul, coe_map_mul, h3 y hy, h3 _ (Θ d).2, ← hd, h]
    · have h3 := h 1
      rwa [hy2, hd, h1, ← hd] at h3
  · intro hE y hy hy1
    obtain ⟨⟨d, hd⟩, hbim, -⟩ := hE y hy hy1
    refine ⟨⟨d, hd⟩, fun b => ?_⟩
    have h3 : (Θ 1 : K →L[ℂ] K) * y = y := by rw [← hy1, ← mul_assoc, ← mul_assoc, h1]
    have h4 := (hE (y * Θ b) (mul_mem hy (Θ b).2) (by rw [← mul_assoc, h3, mul_assoc, h1])).2.2
    have h5 := hbim 1 b
    rw [h3, hd, h2, ← hd] at h5
    rwa [h5] at h4

/-- Finite index depends only on the values of the trace on the algebra. -/
theorem isFiniteIndexHom_congr (h : IsFiniteIndexHom t Θ) (ht' : R.IsTrace t')
    (htt' : ∀ x ∈ R, t x = t' x) : IsFiniteIndexHom t' Θ := by
  obtain ⟨-, E, c, hE, hc, hle⟩ := h
  refine ⟨ht', E, c, fun x hx hx1 => ⟨(hE x hx hx1).1, fun a => ?_⟩, hc, hle⟩
  obtain ⟨⟨b, hb⟩, h1⟩ := hE x hx hx1
  rw [← htt' _ (mul_mem hx (Θ a).2), ← htt' _ (mul_mem (hb ▸ (Θ b).2) (Θ a).2), h1]

end Expectation

variable {ι : Type*} [Fintype ι] {v : ι → H →L[ℂ] K} {θ : (H →L[ℂ] H) → (K →L[ℂ] K)}

/-- **The notions `MatrixAmplification.IsFiniteIndexHom` and
`Published.Subfactor.IsFiniteIndexHom` agree.** A map `θ` of operators satisfies the first exactly
when it restricts to a nonzero homomorphism of `N` into the matrices over `N` that satisfies the
second for some trace of the matrices. The second notion also covers the homomorphism `0` and
homomorphisms into other von Neumann algebras with a trace. -/
theorem isFiniteIndexHom_iff :
    MatrixAmplification.IsFiniteIndexHom N v θ ↔
      ∃ Θ : N.toStarSubalgebra →⋆ₙₐ[ℂ] (matrices v N).toStarSubalgebra,
        (∀ a : N.toStarSubalgebra, (Θ a : K →L[ℂ] K) = θ a) ∧ Θ ≠ 0 ∧
          ∃ t, Subfactor.IsFiniteIndexHom t Θ := by
  constructor
  · rintro ⟨h1, hR, hadd, hsmul, hmul, hstar, t, F, C, ht, hF, hFbim, hFt, hFpp⟩
    let Θ : N.toStarSubalgebra →⋆ₙₐ[ℂ] (matrices v N).toStarSubalgebra :=
      { toFun := fun a => ⟨θ a, hR a a.2⟩
        map_smul' := fun c a => Subtype.ext (hsmul c a a.2)
        map_zero' := Subtype.ext (by simpa using hsmul 0 0 (zero_mem N))
        map_add' := fun a b => Subtype.ext (hadd a a.2 b b.2)
        map_mul' := fun a b => Subtype.ext (hmul a a.2 b b.2)
        map_star' := fun a => Subtype.ext (hstar a a.2) }
    have hC : 0 < |C| + 1 := by positivity
    refine ⟨Θ, fun _ => rfl, fun h => h1 ?_, t, ht, F, (|C| + 1)⁻¹,
      (isCornerExpectation_iff ht).2 fun y hy hy1 => ⟨?_, fun a b => hFbim a a.2 b b.2 y hy hy1,
        hFt y hy hy1⟩, inv_pos.2 hC, fun x hx hx1 hx0 => ?_⟩
    · exact congrArg Subtype.val (DFunLike.congr_fun h 1)
    · obtain ⟨a, ha, h2⟩ := hF y hy hy1
      exact ⟨⟨a, ha⟩, h2⟩
    · rw [Complex.coe_smul]
      refine (inv_smul_le_iff_of_pos hC).2 (le_smul_of_forall_norm_le ht hR hadd hsmul hmul hstar hF
        hFbim hFt hC.le (fun y hy hy1 => (hFpp y hy hy1).trans ?_) hx hx1 hx0)
      exact mul_le_mul_of_nonneg_right ((le_abs_self C).trans (lt_add_one _).le) (norm_nonneg _)
  · rintro ⟨Θ, hΘ, h0, t, ht, E, c, hE, hc, hle⟩
    have hΘ' : ∀ a (ha : a ∈ N), θ a = Θ ⟨a, ha⟩ := fun a ha => (hΘ ⟨a, ha⟩).symm
    have h1 : θ 1 = Θ 1 := hΘ' 1 (one_mem N)
    have hE' := (isCornerExpectation_iff ht).1 hE
    refine ⟨fun h => h0 (DFunLike.ext _ _ fun a => Subtype.ext ?_), fun a ha => ?_,
      fun a ha b hb => ?_, fun c a ha => ?_, fun a ha b hb => ?_, fun a ha => ?_, t, E, c⁻¹, ht,
      fun y hy hy1 => ?_, fun a ha b hb y hy hy1 => ?_, fun y hy hy1 => ?_, fun y hy hy1 => ?_⟩
    · have h2 := coe_map_mul (Θ := Θ) 1 a
      rwa [one_mul, ← h1, h, zero_mul] at h2
    · exact hΘ' a ha ▸ (Θ ⟨a, ha⟩).2
    · rw [hΘ' _ (add_mem ha hb), hΘ' a ha, hΘ' b hb]
      exact congrArg Subtype.val (map_add Θ ⟨a, ha⟩ ⟨b, hb⟩)
    · rw [hΘ' _ (N.smul_mem c ha), hΘ' a ha]
      exact congrArg Subtype.val (map_smul Θ c ⟨a, ha⟩)
    · rw [hΘ' _ (mul_mem ha hb), hΘ' a ha, hΘ' b hb]
      exact coe_map_mul ⟨a, ha⟩ ⟨b, hb⟩
    · rw [hΘ' _ (star_mem ha), hΘ' a ha]
      exact coe_map_star ⟨a, ha⟩
    · obtain ⟨⟨a, h⟩, -⟩ := hE' y hy (h1 ▸ hy1)
      exact ⟨a, a.2, h.trans (hΘ a)⟩
    · rw [hΘ' a ha, hΘ' b hb]
      exact (hE' y hy (h1 ▸ hy1)).2.1 ⟨a, ha⟩ ⟨b, hb⟩
    · exact (hE' y hy (h1 ▸ hy1)).2.2
    · rw [h1] at hy1
      have h2 : y * Θ 1 = y := by rw [← hy1, mul_assoc, ← coe_map_mul, one_mul]
      have h3 : (Θ 1 : K →L[ℂ] K) * star y = star y := by
        have h4 := congrArg star h2
        rwa [star_mul, ← coe_map_star, star_one] at h4
      have h4 := hle (star y * y) (mul_mem (star_mem hy) hy)
        (by rw [← mul_assoc, h3, mul_assoc, h2]) (star_mul_self_nonneg y)
      rw [Complex.coe_smul] at h4
      have h5 := CStarAlgebra.norm_le_norm_of_nonneg_of_le
        (smul_nonneg hc.le (star_mul_self_nonneg y)) h4
      rwa [norm_smul, Real.norm_of_nonneg hc.le, ← le_inv_mul_iff₀ hc] at h5

/-- The two notions agree for matrices over a factor `N` with a trace `τ`, where the trace of a
matrix is the mean of the traces of its diagonal entries. -/
theorem isFiniteIndexHom_iff_of_isFactorB [DecidableEq ι] [Nonempty ι] (hv : IsIsometryFamily v)
    (hN : N.IsFactorB) {τ : (H →L[ℂ] H) → ℂ} (hτ : N.IsTrace τ) :
    MatrixAmplification.IsFiniteIndexHom N v θ ↔
      ∃ Θ : N.toStarSubalgebra →⋆ₙₐ[ℂ] (matrices v N).toStarSubalgebra,
        (∀ a : N.toStarSubalgebra, (Θ a : K →L[ℂ] K) = θ a) ∧ Θ ≠ 0 ∧
          Subfactor.IsFiniteIndexHom
            (fun T => (Fintype.card ι : ℂ)⁻¹ * ∑ i, τ (entry v i i T)) Θ := by
  rw [isFiniteIndexHom_iff]
  refine exists_congr fun Θ => and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun ⟨t, ht⟩ => ?_, fun h => ⟨_, h⟩⟩
  exact isFiniteIndexHom_congr ht (MatrixAmplification.isTrace_matrices hv hτ) fun x hx =>
    MatrixAmplification.trace_matrices_eq hv hN hτ ht.isTrace hx

end Published.Links.FiniteIndexHom
