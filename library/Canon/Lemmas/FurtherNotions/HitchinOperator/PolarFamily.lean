/-
The Jacobian determinants of a holomorphic family of smooth maps, polarised.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.Parametrisation
import Canon.Lemmas.FurtherNotions.HitchinOperator.PolarDeterminant
import Mathlib.Analysis.Calculus.FDeriv.Star

/-!
# The polarised determinants of a holomorphic family of smooth maps

Let `Ψ (w, z)` be smooth in both variables and holomorphic in `w`.  Then the derivatives in `z` are
holomorphic in `w` and continuous in both variables.  So the polarised determinants of these
derivatives, for two parameters `w` and `w'`, are holomorphic in `w` and in the conjugate of `w'`.

## Main results

* `FurtherNotions.HitchinOperator.differentiableAt_fderiv_apply`: the derivatives are holomorphic;
* `FurtherNotions.HitchinOperator.polarDet_eq_of_smul`: homogeneous maps have the same polarised
  determinant at all points of a complex line;
* `FurtherNotions.HitchinOperator.exists_polarFamily`: the polarised determinants of the family.
-/

open Complex FurtherTheory.Faithful Function Matrix Metric Set
open scoped ComplexConjugate ComplexOrder ContDiff Topology

noncomputable section

namespace FurtherNotions.HitchinOperator

section Derivative

variable {E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℂ W] {Ψ : E × V → W} {w : E} {z : V}

/-- The derivatives of a holomorphic family of smooth maps are holomorphic in the parameter. -/
theorem differentiableAt_fderiv_apply (hΨ : ContDiffAt ℝ 2 Ψ (w, z))
    (h : ∀ᶠ z' in 𝓝 z, DifferentiableAt ℂ (fun w => Ψ (w, z')) w) (u : V) :
    DifferentiableAt ℂ (fun w => fderiv ℝ (fun z => Ψ (w, z)) z u) w := by
  have hΨ' : HasFDerivAt (fderiv ℝ Ψ) (fderiv ℝ (fderiv ℝ Ψ) (w, z)) (w, z) :=
    ((hΨ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  set B := fderiv ℝ (fderiv ℝ Ψ) (w, z)
  have hB : ∀ x x', B x x' = B x' x := hΨ.isSymmSndFDerivAt (by simp)
  have hd : ∀ᶠ x in 𝓝 (w, z), DifferentiableAt ℝ Ψ x :=
    (hΨ.eventually (by simp)).mono fun x hx => hx.differentiableAt (by simp)
  -- the derivative in the parameter
  have h1 : HasFDerivAt (fun w => fderiv ℝ (fun z => Ψ (w, z)) z u)
      ((ContinuousLinearMap.apply ℝ W ((0, u) : E × V)).comp
        (B.comp (ContinuousLinearMap.inl ℝ E V))) w := by
    refine ((ContinuousLinearMap.apply ℝ W ((0, u) : E × V)).hasFDerivAt.comp w
      (hΨ'.comp w (hasFDerivAt_prodMk_left w z))).congr_of_eventuallyEq ?_
    filter_upwards [(Continuous.prodMk_left z).continuousAt.eventually hd] with w' hw'
    exact congrArg (fun L : V →L[ℝ] W => L u)
      (hw'.hasFDerivAt.comp z (hasFDerivAt_prodMk_right w' z)).fderiv
  refine differentiableAt_of_fderiv_smul_I h1.differentiableAt fun e => ?_
  rw [h1.fderiv]
  change B (Complex.I • e, 0) (0, u) = Complex.I • B (e, 0) (0, u)
  rw [hB, hB (e, 0)]
  -- the derivative along `u` of the derivatives in the parameter
  have h2 : ∀ e : E, HasFDerivAt (fun z => fderiv ℝ Ψ (w, z) (e, 0))
      ((ContinuousLinearMap.apply ℝ W ((e, 0) : E × V)).comp
        (B.comp (ContinuousLinearMap.inr ℝ E V))) z := fun e =>
    (ContinuousLinearMap.apply ℝ W ((e, 0) : E × V)).hasFDerivAt.comp z
      (hΨ'.comp z (hasFDerivAt_prodMk_right w z))
  have h3 : (fun z => fderiv ℝ Ψ (w, z) (Complex.I • e, 0)) =ᶠ[𝓝 z]
      fun z => Complex.I • fderiv ℝ Ψ (w, z) (e, 0) := by
    filter_upwards [h, (Continuous.prodMk_right w).continuousAt.eventually hd] with z' hz' hd'
    have h4 := (hz'.hasFDerivAt.restrictScalars ℝ).unique
      (hd'.hasFDerivAt.comp w (hasFDerivAt_prodMk_left w z'))
    have h5 : ∀ e, fderiv ℝ Ψ (w, z') (e, 0) = fderiv ℂ (fun w => Ψ (w, z')) w e := fun e =>
      (congrArg (fun L : E →L[ℝ] W => L e) h4).symm
    rw [h5, h5, map_smul]
  have h4 := (h2 (Complex.I • e)).unique (((h2 e).const_smul Complex.I).congr_of_eventuallyEq h3)
  exact congrArg (fun L : V →L[ℝ] W => L u) h4

/-- The derivatives of a family of smooth maps are continuous in the parameter and the point. -/
theorem continuousAt_fderiv_apply (hΨ : ContDiffAt ℝ 2 Ψ (w, z)) (u : V) :
    ContinuousAt (fun x : E × V => fderiv ℝ (fun z => Ψ (x.1, z)) x.2 u) (w, z) := by
  have h1 : ContinuousAt (fun x => fderiv ℝ Ψ x (0, u)) (w, z) :=
    ((hΨ.fderiv_right (m := 0) (by norm_num)).continuousAt).clm_apply continuousAt_const
  refine h1.congr ?_
  filter_upwards [hΨ.eventually (by simp)] with x hx
  exact (congrArg (fun L : V →L[ℝ] W => L u) ((hx.differentiableAt (by simp)).hasFDerivAt.comp x.2
    (hasFDerivAt_prodMk_right x.1 x.2)).fderiv).symm

end Derivative

variable {r m : ℕ}

/-- The two parts of a real linear map are unique. -/
theorem parts_eq {Φ : (Fin m → ℂ) →ₗ[ℝ] Fin m → ℂ} {a b : Matrix (Fin m) (Fin m) ℂ}
    (h : ∀ u, Φ u = a *ᵥ u + b *ᵥ star u) : linearPart Φ = a ∧ antilinearPart Φ = b := by
  have h1 : ∀ j k, Φ (Pi.single k 1) j = a j k + b j k := fun j k => by
    rw [h, ← Pi.single_star]
    simp
  have h2 : ∀ j k, Φ (Pi.single k I) j = I * a j k - I * b j k := fun j k => by
    rw [h, ← Pi.single_star]
    simp
    ring
  constructor <;> ext j k
  · rw [linearPart, of_apply, h1, h2]
    linear_combination 2⁻¹ * (b j k - a j k) * I_sq
  · rw [antilinearPart, of_apply, h1, h2]
    linear_combination 2⁻¹ * (a j k - b j k) * I_sq

/-- The polarised determinant does not change when both maps are conjugated by a number. -/
theorem polarDet_eq_of_smul {Φ Φ' Ψ Ψ' : (Fin m → ℂ) →ₗ[ℝ] Fin m → ℂ} {c : ℂ} (hc : c ≠ 0)
    (hΦ : ∀ u, Φ' (c • u) = c • Φ u) (hΨ : ∀ u, Ψ' (c • u) = c • Ψ u) :
    polarDet Φ' Ψ' = polarDet Φ Ψ := by
  have h : ∀ Φ Φ' : (Fin m → ℂ) →ₗ[ℝ] Fin m → ℂ, (∀ u, Φ' (c • u) = c • Φ u) →
      linearPart Φ' = linearPart Φ ∧ antilinearPart Φ' = (c * conj c⁻¹) • antilinearPart Φ := by
    refine fun Φ Φ' h => parts_eq fun u => ?_
    have h1 := h (c⁻¹ • u)
    rw [smul_inv_smul₀ hc, ← linearPart_mulVec_add Φ, star_smul, mulVec_smul, mulVec_smul, smul_add,
      smul_inv_smul₀ hc, smul_smul, ← smul_mulVec] at h1
    exact h1
  obtain ⟨h1, h2⟩ := h Φ Φ' hΦ
  obtain ⟨h3, h4⟩ := h Ψ Ψ' hΨ
  have hs : (c * conj c⁻¹) * conj (c * conj c⁻¹) = 1 := by
    have := (map_ne_zero conj).2 hc
    simp
    field_simp
  have h5 : fromBlocks (1 : Matrix (Fin m) (Fin m) ℂ) 0 0
      ((c * conj c⁻¹) • (1 : Matrix (Fin m) (Fin m) ℂ)) *
        fromBlocks 1 0 0 (conj (c * conj c⁻¹) • 1) = 1 := by
    rw [fromBlocks_multiply]
    simp only [mul_zero, zero_mul, add_zero, zero_add, mul_one]
    rw [smul_mul_smul_comm, mul_one, hs, one_smul, fromBlocks_one]
  have h6 : ∀ (s : ℂ) (b : Matrix (Fin m) (Fin m) ℂ), (s • b).map conj = conj s • b.map conj :=
    fun s b => by
      ext j k
      simp
  have h7 : fromBlocks (linearPart Φ') (antilinearPart Φ') ((antilinearPart Ψ').map conj)
      ((linearPart Ψ').map conj) = fromBlocks 1 0 0 (conj (c * conj c⁻¹) • 1) *
        fromBlocks (linearPart Φ) (antilinearPart Φ) ((antilinearPart Ψ).map conj)
          ((linearPart Ψ).map conj) * fromBlocks 1 0 0 ((c * conj c⁻¹) • 1) := by
    rw [fromBlocks_multiply, fromBlocks_multiply, h1, h2, h3, h4, h6]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one,
      Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs, one_smul]
  rw [polarDet, h7, det_conj_of_mul_eq_one (mul_eq_one_comm.1 h5) h5, polarDet]

/-- **The polarised determinants of a holomorphic family of smooth maps.**  Let the maps `Ψ (w, ·)`
be homogeneous, depend holomorphically on `w`, carry the imaginary part of one positive Hermitian
form to those of others, and let `Ψ (w₀, ·)` be the identity.  Their real Jacobian determinants are
the values on the diagonal of a function `F` without zeros that is holomorphic in the first and
antiholomorphic in the second parameter; off the diagonal it is bounded by its values there. -/
theorem exists_polarFamily {U : Set (Fin m → ℂ)} (hU : IsOpen U) {w₀ : Fin r → ℂ} {R : ℝ}
    {Ψ : (Fin r → ℂ) × (Fin m → ℂ) → Fin m → ℂ}
    {K : (Fin r → ℂ) → (Fin m → ℂ) → Matrix (Fin m) (Fin m) ℂ}
    (hΨ : ContDiffOn ℝ ∞ Ψ (ball w₀ R ×ˢ U))
    (hw : ∀ z ∈ U, DifferentiableOn ℂ (fun w => Ψ (w, z)) (ball w₀ R))
    (h0 : ∀ z ∈ U, Ψ (w₀, z) = z)
    (hs : ∀ z ∈ U, ∀ c : ℂ, c ≠ 0 → c • z ∈ U ∧ ∀ w ∈ ball w₀ R, Ψ (w, c • z) = c • Ψ (w, z))
    (hK : ∀ w ∈ ball w₀ R, ∀ z ∈ U, (K w z).PosDef)
    (hσ : ∀ w ∈ ball w₀ R, ∀ z ∈ U, ∀ u v,
      (fderiv ℝ (fun z => Ψ (w, z)) z u ⬝ᵥ K w z *ᵥ star (fderiv ℝ (fun z => Ψ (w, z)) z v)).im =
        (u ⬝ᵥ K w₀ z *ᵥ star v).im) :
    ∃ (B : ℝ) (F : (Fin m → ℂ) → (Fin r → ℂ) × (Fin r → ℂ) → ℂ),
      ContinuousOn (uncurry F) (U ×ˢ ball (w₀, star w₀) (R / 2)) ∧
      (∀ z ∈ U, ∀ c : ℂ, c ≠ 0 → EqOn (F (c • z)) (F z) (ball (w₀, star w₀) (R / 2))) ∧
      ∀ z ∈ U, DifferentiableOn ℂ (F z) (ball (w₀, star w₀) (R / 2)) ∧
        (∀ ξ ∈ ball (w₀, star w₀) (R / 2), F z ξ ≠ 0) ∧
        (∀ w ∈ ball w₀ (R / 2), ‖F z (w, star w)‖ = |(fderiv ℝ (fun z => Ψ (w, z)) z).det|) ∧
        ∀ w ∈ ball w₀ (R / 2), ∀ w' ∈ ball w₀ (R / 2), 2 * Real.log ‖F z (w, star w')‖ ≤
          B + Real.log ‖F z (w, star w)‖ + Real.log ‖F z (w', star w')‖ := by
  set Φ : (Fin r → ℂ) → (Fin m → ℂ) → (Fin m → ℂ) →ₗ[ℝ] Fin m → ℂ := fun w z =>
    (fderiv ℝ (fun z => Ψ (w, z)) z : (Fin m → ℂ) →ₗ[ℝ] Fin m → ℂ)
  set F : (Fin m → ℂ) → (Fin r → ℂ) × (Fin r → ℂ) → ℂ := fun z ξ =>
    polarDet (Φ ξ.1 z) (Φ (star ξ.2) z) with hF
  have hball : ∀ ξ : (Fin r → ℂ) × (Fin r → ℂ), ξ ∈ ball (w₀, star w₀) (R / 2) →
      ξ.1 ∈ ball w₀ (R / 2) ∧ star ξ.2 ∈ ball w₀ (R / 2) := fun ξ hξ => by
    rw [← ball_prod_same, mem_prod, mem_ball, mem_ball] at hξ
    refine ⟨hξ.1, ?_⟩
    rw [mem_ball, dist_eq_norm, ← norm_star, star_sub, star_star, ← dist_eq_norm]
    exact hξ.2
  have hsub : ∀ w ∈ ball w₀ (R / 2), w ∈ ball w₀ R := fun w h => by
    have := dist_nonneg.trans_lt (mem_ball.1 h)
    exact ball_subset_ball (by linarith) h
  have hc2 : ∀ w ∈ ball w₀ R, ∀ z ∈ U, ContDiffAt ℝ 2 Ψ (w, z) := fun w h z hz =>
    (hΨ.contDiffAt ((isOpen_ball.prod hU).mem_nhds ⟨h, hz⟩)).of_le (WithTop.coe_le_coe.2 le_top)
  have hd : ∀ z ∈ U, ∀ u, DifferentiableOn ℂ (fun w => Φ w z u) (ball w₀ R) := fun z hz u w h =>
    (differentiableAt_fderiv_apply (hc2 w h z hz) (by
      filter_upwards [hU.mem_nhds hz] with y hy
      exact (hw y hy).differentiableAt (isOpen_ball.mem_nhds h)) u).differentiableWithinAt
  have hL : ∀ z ∈ U, ∀ w ∈ ball w₀ (R / 2), ∀ w' ∈ ball w₀ (R / 2),
      polarDet (Φ w z) (Φ w' z) ≠ 0 ∧ ‖polarDet (Φ w z) (Φ w' z)‖ ^ 2 ≤
        (5 / 3) ^ (2 * m) * (|LinearMap.det (Φ w z)| * |LinearMap.det (Φ w' z)|) := by
    intro z hz w hw1 w' hw2
    have hm : ∀ ζ ∈ ball (0 : Fin r → ℂ) R, w₀ + ζ ∈ ball w₀ R := fun ζ hζ => by
      rw [mem_ball, dist_self_add_left]
      exact mem_ball_zero_iff.1 hζ
    have hm' : ∀ w ∈ ball w₀ (R / 2), w - w₀ ∈ ball (0 : Fin r → ℂ) (R / 2) := fun w h => by
      rw [mem_ball_zero_iff, ← dist_eq_norm]
      exact h
    have h := norm_polarDet_sq_le (E := Fin r → ℂ) (R := R) (Φ := fun ζ => Φ (w₀ + ζ) z)
      (K := fun ζ => K (w₀ + ζ) z) (fun ζ hζ => hK _ (hm ζ hζ) z hz) (by
        simp only [add_zero]
        refine LinearMap.ext fun u => ?_
        have h1 : (fun z => Ψ (w₀, z)) =ᶠ[𝓝 z] id := by
          filter_upwards [hU.mem_nhds hz] with y hy using h0 y hy
        change fderiv ℝ (fun z => Ψ (w₀, z)) z _ = _
        rw [h1.fderiv_eq, fderiv_id]
        rfl)
      (fun u => (hd z hz u).comp
        ((differentiable_const _).add differentiable_id).differentiableOn hm)
      (fun ζ hζ u v => by
        simp only [add_zero]
        exact hσ _ (hm ζ hζ) z hz u v) (hm' w hw1) (hm' w' hw2)
    simpa only [add_sub_cancel] using h
  refine ⟨2 * m * Real.log (5 / 3), F, ?_, ?_, fun z hz => ⟨?_, ?_, ?_, ?_⟩⟩
  · have h3 : ∀ u, ContinuousOn (fun p : (Fin m → ℂ) × (Fin r → ℂ) × (Fin r → ℂ) => Φ p.2.1 p.1 u)
        (U ×ˢ ball (w₀, star w₀) (R / 2)) := fun u p hp => by
      have := continuousAt_fderiv_apply (hc2 _ (hsub _ (hball _ hp.2).1) _ hp.1) u
      exact (this.comp (f := fun p : (Fin m → ℂ) × (Fin r → ℂ) × (Fin r → ℂ) => (p.2.1, p.1))
        (by fun_prop)).continuousWithinAt
    have h4 : ∀ u, ContinuousOn (fun p : (Fin m → ℂ) × (Fin r → ℂ) × (Fin r → ℂ) =>
        Φ (star p.2.2) p.1 u) (U ×ˢ ball (w₀, star w₀) (R / 2)) := fun u p hp => by
      have := continuousAt_fderiv_apply (hc2 _ (hsub _ (hball _ hp.2).2) _ hp.1) u
      exact (this.comp (f := fun p : (Fin m → ℂ) × (Fin r → ℂ) × (Fin r → ℂ) => (star p.2.2, p.1))
        (by fun_prop)).continuousWithinAt
    have h5 := fun u => continuousOn_pi.1 (h3 u)
    have h6 := fun u => continuousOn_pi.1 (h4 u)
    refine (continuous_id.matrix_det (R := ℂ) (n := Fin m ⊕ Fin m)).comp_continuousOn
      (continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_)
    rcases i with i | i <;> rcases j with j | j
    · exact ((h5 _ i).sub ((h5 _ i).const_mul I)).const_mul 2⁻¹
    · exact ((h5 _ i).add ((h5 _ i).const_mul I)).const_mul 2⁻¹
    · exact continuous_conj.comp_continuousOn
        (((h6 _ i).add ((h6 _ i).const_mul I)).const_mul 2⁻¹)
    · exact continuous_conj.comp_continuousOn
        (((h6 _ i).sub ((h6 _ i).const_mul I)).const_mul 2⁻¹)
  · intro z hz c hc ξ hξ
    obtain ⟨h1, h2⟩ := hball ξ hξ
    have h3 : ∀ w ∈ ball w₀ R, ∀ u, Φ w (c • z) (c • u) = c • Φ w z u := by
      intro w h u
      have h4 : ∀ z ∈ U, DifferentiableAt ℝ (fun z => Ψ (w, z)) z := fun z hz =>
        ((hc2 w h z hz).differentiableAt two_ne_zero).comp z (by fun_prop)
      have h5 : (fun z => Ψ (w, c • z)) =ᶠ[𝓝 z] fun z => c • Ψ (w, z) := by
        filter_upwards [hU.mem_nhds hz] with y hy using (hs y hy c hc).2 w h
      have h6 : HasFDerivAt (fun z => Ψ (w, c • z))
          ((fderiv ℝ (fun z => Ψ (w, z)) (c • z)).comp (c • ContinuousLinearMap.id ℝ _)) z :=
        (h4 _ (hs z hz c hc).1).hasFDerivAt.comp z ((hasFDerivAt_id z).const_smul c)
      exact congrArg (· u)
        (h6.unique (((h4 z hz).hasFDerivAt.const_smul c).congr_of_eventuallyEq h5))
    exact polarDet_eq_of_smul hc (h3 _ (hsub _ h1)) (h3 _ (hsub _ h2))
  · have h3 : ∀ u i, DifferentiableOn ℂ (fun ξ : (Fin r → ℂ) × (Fin r → ℂ) => Φ ξ.1 z u i)
        (ball (w₀, star w₀) (R / 2)) := fun u i =>
      differentiableOn_pi.1 ((hd z hz u).comp differentiable_fst.differentiableOn
        fun ξ hξ => hsub _ (hball ξ hξ).1) i
    have h4 : ∀ u i, DifferentiableOn ℂ
        (fun ξ : (Fin r → ℂ) × (Fin r → ℂ) => conj (Φ (star ξ.2) z u i))
        (ball (w₀, star w₀) (R / 2)) := fun u i ξ hξ => by
      have h5 := ((hd z hz u).differentiableAt
        (isOpen_ball.mem_nhds (hsub _ (hball ξ hξ).2))).star_star
      rw [star_star] at h5
      exact (differentiableAt_pi.1 (h5.comp ξ differentiableAt_snd) i).differentiableWithinAt
    have h5 : conj (2 : ℂ) = 2 := map_ofNat _ 2
    refine differentiableOn_det fun i j => ?_
    rcases i with i | i <;> rcases j with j | j
    · exact ((h3 _ i).sub ((h3 _ i).const_mul I)).const_mul 2⁻¹
    · exact ((h3 _ i).add ((h3 _ i).const_mul I)).const_mul 2⁻¹
    · refine (((h4 (Pi.single j 1) i).sub ((h4 (Pi.single j I) i).const_mul I)).const_mul
        2⁻¹).congr fun ξ _ => ?_
      simp [antilinearPart, h5, sub_eq_add_neg]
    · refine (((h4 (Pi.single j 1) i).add ((h4 (Pi.single j I) i).const_mul I)).const_mul
        2⁻¹).congr fun ξ _ => ?_
      simp [linearPart, h5]
  · intro ξ hξ
    exact (hL z hz _ (hball ξ hξ).1 _ (hball ξ hξ).2).1
  · intro w hw
    simp only [hF, star_star]
    rw [polarDet_self, Complex.norm_real, Real.norm_eq_abs]
  · intro w hw1 w' hw2
    simp only [hF, star_star]
    rw [polarDet_self, polarDet_self, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs]
    obtain ⟨h1, h2⟩ := hL z hz w hw1 w' hw2
    have h3 : ∀ w ∈ ball w₀ (R / 2), 0 < |LinearMap.det (Φ w z)| := fun w h => by
      have := (hL z hz w h w h).1
      rw [polarDet_self, Complex.ofReal_ne_zero] at this
      exact abs_pos.2 this
    have h4 := Real.log_le_log (pow_pos (norm_pos_iff.2 h1) 2) h2
    rw [Real.log_pow, Real.log_mul (by positivity) (mul_pos (h3 w hw1) (h3 w' hw2)).ne',
      Real.log_mul (h3 w hw1).ne' (h3 w' hw2).ne', Real.log_pow] at h4
    push_cast at h4
    linarith

end FurtherNotions.HitchinOperator
