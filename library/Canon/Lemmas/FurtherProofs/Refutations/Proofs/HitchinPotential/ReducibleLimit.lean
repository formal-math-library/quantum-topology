/-
The Ricci potentials of the moduli space of genus two near the reducible classes.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.ModuliTensor
import Canon.Lemmas.FurtherTheory.Faithful.Teichmuller.Coordinates
import Canon.Lemmas.FurtherNotions.HitchinOperator.GenusTwo.ConePotential
import Canon.Lemmas.FurtherNotions.HitchinOperator.GenusTwo.Formula

/-!
# The Ricci potentials near the reducible classes

The Ricci potentials of the moduli space for `(2, 2, 0)` tend to `-∞` at the reducible classes that
are not central.  Of the six parameters near such a class the last two can change their sign without
changing the class, so the differential of the homogeneous coordinates degenerates there, while the
Liouville volume does not.

## Main result

* `FurtherProofs.tendsto_potential_atBot`
-/

open FurtherTheory.Faithful Filter FlatConnection Metric FurtherNotions.HitchinFormula
open FurtherNotions.HitchinOperator QuantumRep.SUn Disproofs Topology
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace FurtherProofs

/-- Multiplying all vectors by a complex number multiplies a real determinant. -/
theorem basisDet_complex_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (Fin 4 → ℂ)) (a : ℂ) (u : ι → Fin 4 → ℂ) :
    b.det (fun i => a • u i) = (‖a‖ ^ 2) ^ 4 * b.det u := by
  have h1 := b.det_comp ((a • (LinearMap.id : (Fin 4 → ℂ) →ₗ[ℂ] Fin 4 → ℂ)).restrictScalars ℝ) u
  rw [LinearMap.det_restrictScalars, LinearMap.det_smul, Algebra.norm_complex_apply,
    LinearMap.det_id, mul_one, map_pow, Complex.normSq_eq_norm_sq, Module.finrank_fin_fun] at h1
  exact h1

/-- An alternating form vanishes on a vector, its product with `√-1` and the values on a basis of
a linear map that takes a vector that is not zero to a multiple of the vector. -/
theorem map_sumElim_eq_zero {V E ι : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup E]
    [Module ℝ E] [Fintype ι] (β : V [⋀^Fin 2 ⊕ ι]→ₗ[ℝ] ℝ) (e : Module.Basis ι ℝ E)
    (L : E →ₗ[ℝ] V) {z : V} {u : E} (hu : u ≠ 0) {l : ℂ} (h : L u = l • z) :
    β (Sum.elim ![z, Complex.I • z] fun i => L (e i)) = 0 := by
  refine β.map_linearDependent _ fun hi => hu ?_
  have h1 := Fintype.linearIndependent_iff.1 hi (Sum.elim ![-l.re, -l.im] (e.repr u)) (by
    have h2 : l • z = l.re • z + l.im • Complex.I • z := by
      conv_lhs => rw [← Complex.re_add_im l, add_smul, mul_smul, Complex.coe_smul,
        Complex.coe_smul]
    have h3 : ∑ i, e.repr u i • L (e i) = l.re • z + l.im • Complex.I • z := by
      rw [← h2, ← h]
      conv_rhs => rw [← e.sum_repr u, map_sum]
      simp
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_two]
    rw [h3]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_smul]
    abel)
  exact e.repr.map_eq_zero_iff.1 (Finsupp.ext fun i => h1 (.inr i))

variable {c s ε : Fin 2 × Fin 2 → ℝ} {hε : ∀ x, ε x * ε x = 1} {x₀ : Fin 2 × Fin 2} {r : ℝ}
  {G : Tip.AbelianCoord → Tip.Rep} (hr : 0 < r)
  (hG : ∀ y ∈ ball (0 : Tip.AbelianCoord) r, Tip.IsRegularCoord c s y ∧
    Tip.IsSlit (Tip.abelianFamily c s y) ∧
      Tip.quad (G y) = Tip.shift hε x₀ (Tip.toRep (Tip.abelianFamily c s y)))
include hr hG

/-- The derivative of homogeneous coordinates in the direction of the last two parameters. -/
theorem exists_fderiv_coordinates_eq_smul {Q : QuantumModuli 2 2 0} {W : Q.Total → Fin 4 → ℂ}
    (hW0 : ∀ p, W p ≠ 0) {Z : Tip.AbelianCoord → Fin 4 → ℂ} (hZ : DifferentiableAt ℝ Z 0)
    (hZ0 : Z 0 ≠ 0) (hWZ : ∀ᶠ y in 𝓝 (0 : Tip.AbelianCoord), ∀ p, Q.proj p = Quotient.mk'' (G y) →
      ∃ a : ℂ, W p = a • Z y) (η : Fin 2 → ℝ) : ∃ l : ℂ, fderiv ℝ Z 0 (0, η) = l • Z 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hZ0
  have h1 : ∀ σ : ℝ, Tendsto (fun t : ℝ => t • ((0, σ • η) : Tip.AbelianCoord)) (𝓝 0) (𝓝 0) :=
    fun σ => by
      have h2 : Continuous fun t : ℝ => t • ((0, σ • η) : Tip.AbelianCoord) := by fun_prop
      simpa using h2.tendsto 0
  have hd : ∀ (σ : ℝ) i, HasDerivAt (fun t : ℝ => Z (t • ((0, σ • η) : Tip.AbelianCoord)) i)
      (σ * fderiv ℝ Z 0 (0, η) i) 0 := fun σ i => by
    have h2 := hZ.hasFDerivAt.hasLineDerivAt ((0, σ • η) : Tip.AbelianCoord)
    have h3 : ((0, σ • η) : Tip.AbelianCoord) = σ • (0, η) := by simp
    rw [HasLineDerivAt, h3, map_smul, ← h3] at h2
    simp only [zero_add] at h2
    have h4 := hasDerivAt_pi.1 h2 i
    rwa [Pi.smul_apply, Complex.real_smul] at h4
  refine ⟨fderiv ℝ Z 0 (0, η) j * (Z 0 j)⁻¹, funext fun i => ?_⟩
  have h2 := ((hd 1 i).mul (hd (-1) j)).sub ((hd (-1) i).mul (hd 1 j))
  have h3 := h2.unique ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq (by
    filter_upwards [(h1 1).eventually hWZ, (h1 (-1)).eventually hWZ,
      (h1 1).eventually (ball_mem_nhds 0 hr), (h1 (-1)).eventually (ball_mem_nhds 0 hr)]
      with t h3 h4 h5 h6
    obtain ⟨p, hp⟩ := Q.isQuotientMap_proj.surjective
      (Quotient.mk'' (G (t • ((0, (1 : ℝ) • η) : Tip.AbelianCoord))))
    obtain ⟨a, ha⟩ := h3 p hp
    obtain ⟨b, hb⟩ := h4 p (hp.trans (by
      simp only [Prod.smul_mk, smul_zero, one_smul, neg_smul, smul_neg] at h5 h6 ⊢
      exact (Tip.mk_abelianRep_neg hG h5 h6).symm))
    have ha0 : a ≠ 0 := fun h => hW0 p (by rw [ha, h, zero_smul])
    have hb0 : b ≠ 0 := fun h => hW0 p (by rw [hb, h, zero_smul])
    have h7 : ∀ i, a * Z (t • ((0, (1 : ℝ) • η) : Tip.AbelianCoord)) i =
        b * Z (t • ((0, (-1 : ℝ) • η) : Tip.AbelianCoord)) i := fun i =>
      congrFun (ha.symm.trans hb) i
    refine mul_left_cancel₀ (mul_ne_zero ha0 hb0) ?_
    simp only [Pi.mul_apply, Pi.sub_apply, mul_zero]
    linear_combination (b * Z (t • ((0, (-1 : ℝ) • η) : Tip.AbelianCoord)) j) * h7 i -
      (b * Z (t • ((0, (-1 : ℝ) • η) : Tip.AbelianCoord)) i) * h7 j))
  simp only [zero_smul] at h3
  rw [Pi.smul_apply, smul_eq_mul, mul_assoc, ← div_eq_inv_mul, eq_comm, mul_div_assoc',
    div_eq_iff hj]
  push_cast at h3
  linear_combination h3 / (-2)

omit hr hG in
/-- The determinant of a vector that depends smoothly on parameters, of its product with `√-1` and
of its derivatives is small where these are linearly dependent. -/
theorem eventually_det_lt {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    [DecidableEq ι] (b : Module.Basis (Fin 2 ⊕ ι) ℝ (Fin 4 → ℂ)) (e : Module.Basis ι ℝ E)
    {Y : E → Fin 4 → ℂ} (hY : ContDiffAt ℝ 1 Y 0) (hY0 : Y 0 ≠ 0) {u : E} (hu : u ≠ 0) {l : ℂ}
    (h : fderiv ℝ Y 0 u = l • Y 0) (A R : ℝ) {κ : ℝ} (hκ : 0 < κ) : ∀ᶠ y in 𝓝 0,
      A * ((R / ‖Y y‖) ^ 2) ^ 4 *
        |b.det (Sum.elim ![Y y, Complex.I • Y y] fun i => fderiv ℝ Y y (e i))| < κ := by
  have h1 : Continuous fun u : Fin 2 ⊕ ι → Fin 4 → ℂ => b.det u := by
    simp only [b.det_apply]
    exact Continuous.matrix_det (continuous_matrix fun i j =>
      (b.coord i).continuous_of_finiteDimensional.comp (continuous_apply j))
  refine ContinuousAt.eventually_lt (((((continuousAt_const.div hY.continuousAt.norm
    (norm_ne_zero_iff.2 hY0)).pow 2).pow 4).const_mul A).mul
      (ContinuousAt.abs (h1.continuousAt.comp (continuousAt_pi.2 ?_)))) continuousAt_const ?_
  · rintro (i | i)
    · fin_cases i
      · exact hY.continuousAt
      · exact hY.continuousAt.const_smul Complex.I
    · exact (hY.fderiv_right (m := 0) (by simp)).continuousAt.clm_apply continuousAt_const
  · have h2 := map_sumElim_eq_zero b.det e (fderiv ℝ Y 0).toLinearMap hu h
    simp only [ContinuousLinearMap.coe_coe] at h2
    simpa [h2] using hκ

/-- **The density of homogeneous coordinates tends to `-∞`** at the reducible classes that are not
central. -/
theorem eventually_coneDensity_le (hcs : ∀ x, c x ^ 2 + s x ^ 2 = 1) (hs : 0 < s (0, 0))
    {N : ℕ} {Q : QuantumModuli 2 2 0} {C : TeichmullerCoordinates 2 N}
    {V : Set (EuclideanSpace ℝ (Fin N))} {Z : EuclideanSpace ℝ (Fin N) → Q.Total → Fin 4 → ℂ}
    {q : EuclideanSpace ℝ (Fin N) → Fin N → Fin 4 → Fin 4 → MvPolynomial (Fin 4) ℂ}
    (hF : IsHitchinFrame Q C V Z q) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ V) (K : ℝ) :
    ∀ᶠ y in 𝓝 (0 : Tip.AbelianCoord),
      ∀ m : irreducibleModuli 2 2 0, m.1 = Quotient.mk'' (G y) → coneDensity Z x m ≤ K := by
  let := Q.charted
  have := Q.isManifold
  let e : Module.Basis (Fin (moduliDim 2 2)) ℝ Tip.AbelianCoord :=
    Module.finBasisOfFinrankEq ℝ _ (by simp [Tip.AbelianCoord, moduliDim])
  let b : Module.Basis (Fin 2 ⊕ Fin (moduliDim 2 2)) ℝ (Fin 4 → ℂ) :=
    (Module.finBasisOfFinrankEq ℝ (Fin 4 → ℂ) (n := 2 + moduliDim 2 2) (by
      simp [moduliDim, Module.finrank_pi_fintype])).reindex finSumFinEquiv.symm
  obtain ⟨A, hA, hφ⟩ := exists_exp_coneDensity_mul hF hx rfl b
  have hW := hF.continuous_frame x hx
  have hWs := hF.mem_verlindeFibre x hx
  have hW0 := hF.ne_zero x hx
  obtain ⟨f, hf⟩ := exists_irreducible_eq hr hG
  obtain ⟨δ, hδ, hd⟩ := exists_le_gramDet hG hr hcs hs Q Real.two_pi_pos.ne' e hf
  obtain ⟨Y, hY, hY0, hWY⟩ := exists_contDiffAt_coordinates hW hWs hW0
    (Tip.contDiffAt_quad_abelianRep hG (mem_ball_self hr))
  obtain ⟨R, hR⟩ := (isCompact_range hW).isBounded.exists_norm_le
  obtain ⟨l, hl⟩ := exists_fderiv_coordinates_eq_smul hr hG hW0 (hY.differentiableAt (by simp))
    hY0 hWY fun _ => 1
  have hsmall := eventually_det_lt b e (hY.of_le (by simp)) hY0
    (fun h => one_ne_zero (congrFun (congrArg Prod.snd h) 0)) hl A R
    (κ := Real.exp K * √δ) (by positivity)
  filter_upwards [hd, hsmall, hWY.eventually_nhds, ball_mem_nhds 0 hr,
    hY.continuousAt.eventually_ne hY0, (hY.of_le (m := 1) (by simp)).eventually (by simp)]
    with y hd hsmall hWY hyr hy0 hY m hm
  have hy : y.2 ≠ 0 := (mk_abelianRep_mem_iff hG hyr).1 (hm ▸ m.2)
  obtain rfl : f y = m := Subtype.ext ((hf y hyr hy).trans hm.symm)
  obtain ⟨hfd, hδy⟩ := hd hy
  obtain ⟨p, hp⟩ := surjective_projIrr Q (f y)
  obtain ⟨a, ha, hav⟩ := exists_rawDeriv_eq (W := fun p : IrrTotal Q => Z x p.1) hWs hfd
    (hY.differentiableAt (by simp)) hy0 (by
      filter_upwards [hWY, isOpen_ball.mem_nhds hyr, continuousAt_snd.eventually_ne hy] with
        y' h1 h2 h3 p hp
      exact h1 p.1 ((congrArg Subtype.val hp).trans (hf y' h2 h3))) hp
  choose v hv using fun i => Q.surjective_mfderiv_proj p
    (mfderiv 𝓘(ℝ, Tip.AbelianCoord) (𝓡 (moduliDim 2 2)) f y (e i))
  choose l hl using fun i => hav (v i) (e i) (hv i)
  have h1 := hφ p v
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hW0 p.1 (ha.trans (zero_smul ℂ _))
  have h2 : (Matrix.of fun i j => Q.curvatureForm (Q.projIrr p) (Q.dproj p (v i))
      (Q.dproj p (v j))).det = gramDet (fun m => (2 * Real.pi) • Q.symplecticForm m) e f y := by
    rw [hp]
    exact congrArg Matrix.det <| funext fun i => funext fun j =>
      congrArg₂ (fun u w => (2 * Real.pi) • Q.symplecticForm (f y) u w) (hv i) (hv j)
  have h3 : (fun j => rawDeriv (𝓡 (moduliDim 2 2 + 1)) 𝓘(ℝ, Fin 4 → ℂ)
      (fun p : IrrTotal Q => Z x p.1) p (v j)) =
        fun i => a • fderiv ℝ Y y (e i) + (l i * a⁻¹) • Z x p.1 := funext fun i => by
    rw [hl, ha, smul_smul, inv_mul_cancel_right₀ ha0]
  have h4 : (Sum.elim ![Z x p.1, Complex.I • Z x p.1] fun i => a • fderiv ℝ Y y (e i)) =
      fun i => a • (Sum.elim ![Y y, Complex.I • Y y] fun i => fderiv ℝ Y y (e i)) i := by
    ext1 i
    rcases i with i | i
    · fin_cases i
      · exact ha
      · exact (congrArg (Complex.I • ·) ha).trans (smul_comm _ _ _)
    · rfl
  have h5 : ‖a‖ ≤ R / ‖Y y‖ := by
    rw [le_div_iff₀ (norm_pos_iff.2 hy0), ← norm_smul, ← ha]
    exact hR _ ⟨p.1, rfl⟩
  have h6 := congrArg (fun u => A * |b.det (Sum.elim ![Z x p.1, Complex.I • Z x p.1] u)|) h3
  beta_reduce at h6
  rw [map_sumElim_add_smul, h4, basisDet_complex_smul, abs_mul,
    abs_of_nonneg (show (0 : ℝ) ≤ (‖a‖ ^ 2) ^ 4 by positivity), ← mul_assoc] at h6
  rw [h6, h2, hp] at h1
  have h7 : Real.exp (coneDensity Z x (f y)) * √δ < Real.exp K * √δ :=
    ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hδy) (Real.exp_pos _).le).trans
      (h1.trans_le (by gcongr))).trans_lt hsmall
  exact (Real.exp_lt_exp.1 (lt_of_mul_lt_mul_right h7 (Real.sqrt_nonneg δ))).le

omit hr hG in
/-- **The Ricci potentials tend to `-∞` at the reducible classes** that are not central. -/
theorem tendsto_potential_atBot {Q : QuantumModuli 2 2 0}
    {F : (SurfaceGroupExtension 2 →* SL(2, ℝ)) → irreducibleModuli 2 2 0 → ℝ}
    {h : SurfaceGroupExtension 2 →* SL(2, ℝ)} (hF : Q.AreRicciPotentials F)
    (hh : IsTeichmullerPoint h) {ρ : Tip.Rep} (hc : Tip.IsCommuting (Tip.quad ρ))
    (h0 : Tip.imaginaryParts (Tip.quad ρ) ≠ 0) :
    Tendsto (F h) (comap Subtype.val (𝓝 (Quotient.mk'' ρ : SpecialUnitaryModuli 2 2 0))) atBot := by
  obtain ⟨N, ⟨C⟩⟩ := exists_teichmullerCoordinates Q.two_le_genus
  obtain ⟨V, hV, Z, q, hZ⟩ := exists_isHitchinFrame_genusTwo Q C (C.coord h)
  obtain ⟨a, ha⟩ := exists_two_mul_eq_coneDensity_add hZ hV hF
  obtain ⟨x₀, hx₀⟩ := not_forall.1 fun h => h0 (imaginaryParts_eq_zero_iff.2 h)
  obtain ⟨ε, c, s, hε, ρ', hρ', hcs, hs, hsl, hq⟩ := Tip.exists_quad_eq_shift (x₀ := x₀) hc
    fun h => hx₀ (by
      have hI := mul_self_nonneg (Tip.quad ρ x₀).imI
      have hJ := mul_self_nonneg (Tip.quad ρ x₀).imJ
      have hK := mul_self_nonneg (Tip.quad ρ x₀).imK
      rw [Tip.dotIm] at h
      ext
      · simp
      · exact mul_self_eq_zero.1 (by linarith)
      · exact mul_self_eq_zero.1 (by linarith)
      · exact mul_self_eq_zero.1 (by linarith))
  obtain ⟨r, hr, G, -, hG, hGm⟩ := Tip.exists_abelianRep hcs hs hsl hq
  refine tendsto_atBot.2 fun K => mem_comap.2 ⟨_, hρ' ▸ hGm _
    (eventually_coneDensity_le hr hG hcs hs hZ hV (2 * K - a)), fun m hm => ?_⟩
  obtain ⟨y, hy, hym⟩ := hm
  have h1 := hy m hym.symm
  have h2 := ha m
  rw [← potential_eq_lift C hF hh] at h2
  change F h m ≤ K
  linarith

end FurtherProofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
