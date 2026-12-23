/-
The growth of flat sections at a maximum, up to terms that depend on the weight.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Maximum.Levi
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Maximum.Poles

/-!
# The common growth of flat sections

At a maximum of its norm with a weight the logarithmic derivative of a flat section in time is, up
to terms that depend on the weight and up to bounded ones, a number that belongs to the point.  As a
function of the point it is holomorphic, and in homogeneous coordinates it is a combination of
derivatives of the norm on the prequantum line bundle.  So it has no poles, and it is constant.

## Main results

* `FurtherTheory.Faithful.IsHitchinFrame.isHolomorphicAt_scalarSection`: the number is holomorphic.
* `FurtherTheory.Faithful.IsHitchinFrame.exists_const`: the number does not depend on the point.
-/

open Filter FlatConnection Matrix QuantumRep.SUn Topology
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {g n N m : ℕ} {d : ZMod n} {Q : QuantumModuli g n d}
  {C : TeichmullerCoordinates g N}
  {W : Set (EuclideanSpace ℝ (Fin N))} {Z : EuclideanSpace ℝ (Fin N) → Q.Total → Fin m → ℂ}
  {q : EuclideanSpace ℝ (Fin N) → Fin N → Fin m → Fin m → MvPolynomial (Fin m) ℂ}

namespace IsHitchinFrame

variable (hF : IsHitchinFrame Q C W Z q) {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ W)
  (hm : moduliDim g n + 2 = 2 * m)
include hF hy hm

omit hF hy hm in
/-- The coordinates times twice the number `μ + b ⬝ᵥ A *ᵥ b / 2`. -/
theorem scalarSection_eq (i : Fin N) (a : Fin m) : (fun p : IrrTotal Q => frameError Z q y i p a +
    Z y p.1 a * (frameCovector Z y p ⬝ᵥ frameVelocity Z y i p)) =
    (fun p => frameError Z q y i p a) + ∑ e, (1 : ℂ) • fun p : IrrTotal Q =>
      Z y p.1 a * frameVelocity Z y i p e * frameCovector Z y p e := funext fun p => by
  simp only [dotProduct, Finset.mul_sum, Pi.add_apply, Finset.sum_apply, one_smul]
  exact congrArg _ (Finset.sum_congr rfl fun e _ => by ring)

theorem mul_frameVelocity_mem (i : Fin N) (a e : Fin m) :
    (fun p : IrrTotal Q => Z y p.1 a * frameVelocity Z y i p e) ∈ Q.smoothSections 2 :=
  mul_mem_smoothSections (hF.mem_verlindeFibre y hy a).1 (hF.frameVelocity_mem hy hm i e)

theorem scalarSection_mem (i : Fin N) (a : Fin m) :
    (fun p : IrrTotal Q => frameError Z q y i p a +
      Z y p.1 a * (frameCovector Z y p ⬝ᵥ frameVelocity Z y i p)) ∈ Q.smoothSections 1 := by
  rw [scalarSection_eq]
  exact add_mem (hF.frameError_mem hy hm i a) (Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _
    (hF.mul_frameCovector_mem hy hm (hF.mul_frameVelocity_mem hy hm i a e) e))

/-- The section is holomorphic. -/
theorem isHolomorphicAt_scalarSection
    (hD : ∀ (m : irreducibleModuli g n d) (X : EuclideanSpace ℝ (Fin (moduliDim g n))),
      Differentiable ℝ fun y =>
        Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m X) (i : Fin N)
    {p : IrrTotal Q} (hμ : ∃ μ : ℂ, frameError Z q y i p = μ • Z y p.1) (a : Fin m) :
    Q.IsHolomorphicAt (C.lift y) (C.isTeichmullerPoint_lift y) 1 (fun p : IrrTotal Q =>
      frameError Z q y i p a +
        Z y p.1 a * (frameCovector Z y p ⬝ᵥ frameVelocity Z y i p)) p := by
  intro v v' h
  obtain ⟨D, hD', hDp⟩ := exists_dprojL Q p
  obtain ⟨w, hw⟩ := hD' (coordVariation Q C y i (Q.projIrr p) (Q.dproj p v))
  rw [← hDp] at hw
  set β := formDbar Q.θ (fun p : IrrTotal Q => Z y p.1) p v v' with hβ
  set ζ : Fin m → ℂ := fun a => Q.cov 1 (fun p : IrrTotal Q => Z y p.1 a) p w with hζ
  have hβc := hF.isFrameCovector_formDbar hy hm h
  have h1 := cov_pi (Q := Q) ((hF.contMDiff_frame hy).mdifferentiable (by simp) p) w
  have hbζ : frameCovector Z y p ⬝ᵥ ζ = 0 := by
    rw [hζ, h1, dotProduct_add, hF.frameCovector_dotProduct_rawDeriv hy hm, dotProduct_smul,
      hF.frameCovector_dotProduct_self hy hm]
    simp
  have hδζ : ∀ δ : Fin m → ℂ, δ ⬝ᵥ Z y p.1 = 0 →
      δ ⬝ᵥ ζ = -(2 * (δ ⬝ᵥ evalMatrix (q y i) (Z y p.1) *ᵥ β)) := fun δ hδ => by
    rw [hζ, h1, dotProduct_add, dotProduct_smul, hδ, smul_zero, add_zero]
    exact hF.dotProduct_rawDeriv_variation hy hD i hβc hδ hw
  -- the derivative of the section
  have hcov : ∀ a v, Q.cov 1 (fun p : IrrTotal Q => frameError Z q y i p a +
        Z y p.1 a * (frameCovector Z y p ⬝ᵥ frameVelocity Z y i p)) p v =
      Q.cov 1 (fun p => frameError Z q y i p a) p v + ∑ e, Q.cov 1 (fun p : IrrTotal Q =>
        Z y p.1 a * frameVelocity Z y i p e * frameCovector Z y p e) p v := fun a v => by
    have h2 := fun e => hF.mul_frameCovector_mem hy hm (hF.mul_frameVelocity_mem hy hm i a e) e
    rw [scalarSection_eq, Q.cov_add 1 (hF.frameError_mem hy hm i a).1
      (Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _ (h2 e)).1, cov_sum 1 _ _ h2]
    simp only [one_mul]
  have hξ : ∀ e, Q.cov 1 (fun p => frameVelocity Z y i p e) p v' -
      Complex.I * Q.cov 1 (fun p => frameVelocity Z y i p e) p v = -ζ e := fun e => by
    linear_combination hF.satisfiesDeformationEquation_frameVelocity hy hm hD i p e v v' w h hw
  have hZ : ∀ a, Q.cov 1 (fun p : IrrTotal Q => Z y p.1 a) p v' =
      Complex.I * Q.cov 1 (fun p : IrrTotal Q => Z y p.1 a) p v := fun a =>
    (hF.mem_verlindeFibre y hy a).2.1 p v v' h
  have hZξ : ∀ a e, Q.cov 2 (fun p : IrrTotal Q => Z y p.1 a * frameVelocity Z y i p e) p v' -
      Complex.I * Q.cov 2 (fun p : IrrTotal Q => Z y p.1 a * frameVelocity Z y i p e) p v =
        -(Z y p.1 a * ζ e) := fun a e => by
    have h2 := cov_mul (hF.mem_verlindeFibre y hy a).1 (hF.frameVelocity_mem hy hm i e) p
    have h3 : ∀ v, Q.cov 2 (fun p : IrrTotal Q => Z y p.1 a * frameVelocity Z y i p e) p v =
      Q.cov 1 (fun p : IrrTotal Q => Z y p.1 a) p v * frameVelocity Z y i p e +
        Z y p.1 a * Q.cov 1 (fun p => frameVelocity Z y i p e) p v := h2
    rw [h3, h3, hZ]
    linear_combination Z y p.1 a * hξ e
  set Δ : Fin m → ℂ := fun a => Q.cov 1 (fun p : IrrTotal Q => frameError Z q y i p a +
        Z y p.1 a * (frameCovector Z y p ⬝ᵥ frameVelocity Z y i p)) p v' -
      Complex.I * Q.cov 1 (fun p : IrrTotal Q => frameError Z q y i p a +
        Z y p.1 a * (frameCovector Z y p ⬝ᵥ frameVelocity Z y i p)) p v with hΔ
  have hΔ' : Δ = -ζ - (2 : ℂ) • evalMatrix (q y i) (Z y p.1) *ᵥ β +
      (2 * β ⬝ᵥ frameVelocity Z y i p) • Z y p.1 := funext fun a => by
    have h2 : ∑ e, (Q.cov 1 (fun p : IrrTotal Q =>
          Z y p.1 a * frameVelocity Z y i p e * frameCovector Z y p e) p v' -
        Complex.I * Q.cov 1 (fun p : IrrTotal Q =>
          Z y p.1 a * frameVelocity Z y i p e * frameCovector Z y p e) p v) =
        Z y p.1 a * (-(frameCovector Z y p ⬝ᵥ ζ) + 2 * β ⬝ᵥ frameVelocity Z y i p) := by
      simp only [hF.cov_mul_frameCovector hy hm (hF.mul_frameVelocity_mem hy hm i a _), hZξ,
        dotProduct, mul_add, mul_neg, Finset.mul_sum, Finset.sum_add_distrib,
        ← Finset.sum_neg_distrib]
      exact congrArg₂ _ (Finset.sum_congr rfl fun e _ => by ring)
        (Finset.sum_congr rfl fun e _ => by ring)
    rw [hbζ, neg_zero, zero_add, Finset.sum_sub_distrib, ← Finset.mul_sum] at h2
    have h3 := hF.cov_frameError hy hm hD i h hw a
    simp only [hΔ, hcov, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination h2 + h3
  obtain ⟨μ, hμ⟩ := hμ
  have hξ' : frameVelocity Z y i p = evalMatrix (q y i) (Z y p.1) *ᵥ frameCovector Z y p +
      μ • Z y p.1 := sub_eq_iff_eq_add'.1 hμ
  have hsymm : frameCovector Z y p ⬝ᵥ evalMatrix (q y i) (Z y p.1) *ᵥ β =
      β ⬝ᵥ evalMatrix (q y i) (Z y p.1) *ᵥ frameCovector Z y p := by
    have h1 : (evalMatrix (q y i) (Z y p.1))ᵀ = evalMatrix (q y i) (Z y p.1) :=
      Matrix.ext fun a b => congrArg (MvPolynomial.eval (Z y p.1)) (hF.tensor_symm y hy i b a)
    rw [dotProduct_comm, dotProduct_mulVec β, ← mulVec_transpose, h1]
  have hβ0 : β ⬝ᵥ Z y p.1 = 0 := hβc.apply_self
  have hb1 := hF.frameCovector_dotProduct_self hy hm p
  have h2 : Δ = 0 := dotProduct_eq_zero_iff.1 fun δ => by
    set δ' := δ - (δ ⬝ᵥ Z y p.1) • frameCovector Z y p with hδ'
    have h3 : δ' ⬝ᵥ Z y p.1 = 0 := by
      rw [hδ', sub_dotProduct, smul_dotProduct, hb1, smul_eq_mul, mul_one, sub_self]
    have h4 : δ' ⬝ᵥ Δ = 0 := by
      rw [hΔ', dotProduct_add, dotProduct_sub, dotProduct_neg, dotProduct_smul, dotProduct_smul,
        hδζ _ h3, h3, smul_eq_mul, smul_zero, neg_neg, sub_self, add_zero]
    have h5 : frameCovector Z y p ⬝ᵥ Δ = 0 := by
      rw [hΔ', dotProduct_add, dotProduct_sub, dotProduct_neg, dotProduct_smul, dotProduct_smul,
        hbζ, hb1, hsymm, hξ', dotProduct_add, dotProduct_smul, hβ0]
      simp
    rw [dotProduct_comm, show δ = δ' + (δ ⬝ᵥ Z y p.1) • frameCovector Z y p by simp [hδ'],
      add_dotProduct, smul_dotProduct, h4, h5, smul_zero, add_zero]
  exact sub_eq_zero.1 (congrFun h2 a)

/-- The velocity of the coordinates as a continuous function on the cone. -/
theorem exists_coneVelocity [Nonempty (IrrTotal Q)]
    {F : ProjectiveFrame Q (C.lift y) (C.isTeichmullerPoint_lift y) m}
    (hF' : ∀ p p' (a : ℂ), F.toFun p' = a • F.toFun p → Q.proj p' = Q.proj p) (i : Fin N)
    (e : Fin m) : ∃ Ξ : (Fin m → ℂ) → ℂ, Continuous Ξ ∧
      ∀ (a : ℂ) (p : IrrTotal Q), Ξ (a • F.toFun p.1) = a * frameVelocity Z y i p e := by
  obtain ⟨G, hG, hGξ⟩ := hF.hasContinuousExtension y hy i e
  obtain ⟨Ξ, hΞ, hΞG⟩ := F.exists_of_rotation hm hF' (Φ := fun q => q.1 * G q.2)
    (fun p p' => by simp) fun a c p => by
      have h1 := F.smul_extension hm (hF.frameVelocity_mem hy hm i e) hG hGξ c p
      rw [PNat.one_coe, pow_one] at h1
      rw [← h1]
      ring
  exact ⟨Ξ, hΞ (by fun_prop), fun a p => by rw [hΞG, hGξ]; rfl⟩

/-- **The number in the equation at a maximum does not depend on the point.** -/
theorem exists_const [Nonempty (IrrTotal Q)]
    (hD : ∀ (m : irreducibleModuli g n d) (X : EuclideanSpace ℝ (Fin (moduliDim g n))),
      Differentiable ℝ fun y =>
        Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m X)
    {F : ProjectiveFrame Q (C.lift y) (C.isTeichmullerPoint_lift y) m} (hFZ : F.toFun = Z y)
    (hF' : ∀ p p' (a : ℂ), F.toFun p' = a • F.toFun p → Q.proj p' = Q.proj p) (i : Fin N)
    (hμ : ∀ p, ∃ μ : ℂ, frameVelocity Z y i p =
      evalMatrix (q y i) (Z y p.1) *ᵥ frameCovector Z y p + μ • Z y p.1) :
    ∃ c : ℂ, ∀ (p : IrrTotal Q) (μ : ℂ), frameVelocity Z y i p =
        evalMatrix (q y i) (Z y p.1) *ᵥ frameCovector Z y p + μ • Z y p.1 →
      μ + frameCovector Z y p ⬝ᵥ evalMatrix (q y i) (Z y p.1) *ᵥ frameCovector Z y p / 2 = c := by
  have hr : F.restrict = fun p : IrrTotal Q => Z y p.1 := funext fun p => congrFun hFZ p.1
  have hb : ∀ p : IrrTotal Q, frameCovector Z y p ⬝ᵥ F.restrict p = 1 := fun p => by
    rw [hr]; exact hF.frameCovector_dotProduct_self hy hm p
  have hb' : ∀ (p : IrrTotal Q) v, frameCovector Z y p ⬝ᵥ F.differential p v =
      -(Q.θ p v : ℝ) * Complex.I := fun p v => by
    rw [ProjectiveFrame.differential, hr, neg_mul]
    exact hF.frameCovector_dotProduct_rawDeriv hy hm p v
  obtain ⟨u, huc, hu⟩ := F.exists_potential hm hF'
  obtain ⟨l, R, hR, hRl, hR0⟩ := F.exists_equation
  choose Ξ hΞ hΞF using hF.exists_coneVelocity hy hm hF' i
  set s : Fin m → IrrTotal Q → ℂ := fun a p => frameError Z q y i p a +
    Z y p.1 a * (frameCovector Z y p ⬝ᵥ frameVelocity Z y i p) with hs
  have hsμ : ∀ (p : IrrTotal Q) (μ : ℂ), frameVelocity Z y i p =
        evalMatrix (q y i) (Z y p.1) *ᵥ frameCovector Z y p + μ • Z y p.1 → ∀ a, s a p =
      2 * (μ + frameCovector Z y p ⬝ᵥ evalMatrix (q y i) (Z y p.1) *ᵥ frameCovector Z y p / 2) *
        Z y p.1 a := fun p μ h a => by
    have h1 := hF.frameCovector_dotProduct_self hy hm p
    simp only [hs, frameError, h, add_sub_cancel_left, dotProduct_add, dotProduct_smul, h1,
      Pi.smul_apply, smul_eq_mul]
    ring
  have hsm : ∀ a, s a ∈ Q.smoothSections 1 := hF.scalarSection_mem hy hm i
  have hsol : ∀ a p, Q.IsHolomorphicAt (C.lift y) (C.isTeichmullerPoint_lift y) 1 (s a) p :=
    fun a p => hF.isHolomorphicAt_scalarSection hy hm hD i
      ((hμ p).imp fun μ h => sub_eq_iff_eq_add'.2 h) a
  choose f hf hfs using fun a => F.exists_coneFunction_of_mem hm hF' (hsm a)
  -- the linear forms as derivatives of the potential
  let D : (Fin m → ℂ) → Fin m → ℂ := fun z c => ((fderiv ℝ u z (Pi.single c 1) : ℝ) -
    Complex.I * (fderiv ℝ u z (Pi.single c Complex.I) : ℝ)) / 2
  have hD' : ∀ (p : IrrTotal Q) (t : ℂ), F.toFun p.1 F.base ≠ 0 → t ≠ 0 →
      D (t • F.restrict p) = t⁻¹ • frameCovector Z y p := fun p t hp ht => funext fun c => by
    obtain ⟨-, h1⟩ := F.fderiv_potential hm hu hp (hb p) (hb' p) ht
    simp only [D, h1, dotProduct_single, mul_one, ← mul_assoc, Complex.mul_I_re, Pi.smul_apply,
      smul_eq_mul]
    push_cast
    linear_combination Complex.re_add_im (t⁻¹ * frameCovector Z y p c)
  have key : ∀ a, ∃ P : MvPolynomial (Fin m) ℂ, P.IsHomogeneous 1 ∧
      ∀ p, s a p = MvPolynomial.eval (F.restrict p) P := fun a => by
    have hdiff : ∀ z, MvPolynomial.eval z R ≠ 0 → DifferentiableAt ℂ (f a) z := fun z hz => by
      obtain ⟨t, p, rfl⟩ := F.exists_eq_smul hm z
      obtain ⟨ht, hp, hp'⟩ := hR0 t p hz
      have h1 : f a = fun w => t ^ ((1 : ℕ+) : ℕ) * f a (t⁻¹ • w) := funext fun w => by
        rw [← hf, smul_smul, mul_inv_cancel₀ ht, one_smul]
      rw [h1]
      refine DifferentiableAt.const_mul (DifferentiableAt.comp _ ?_ (by fun_prop)) _
      rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
      exact F.differentiableAt_coneFunction hm (hsm a) (hf a) (hfs a) (hsol a ⟨p, hp⟩) hp'
    let r : Fin m → (Fin m → ℂ) → ℂ := fun c z => z a * Ξ c z - MvPolynomial.eval z (q y i a c)
    have hrc : ∀ c, Continuous (r c) := fun c => ((continuous_apply a).mul (hΞ c)).sub
      (MvPolynomial.continuous_eval _)
    obtain ⟨P, hP, hPf⟩ := exists_isHomogeneous_of_levi (k := 1) (f := f a) (g := Ξ a)
      (v := Sum.elim (fun c => Pi.single c 1) fun c => Pi.single c Complex.I)
      (p := Sum.elim (fun c z => 2⁻¹ * r c z) fun c z => -(Complex.I / 2) * r c z)
      hR hRl huc (fun z hz => by
        obtain ⟨t, p, rfl⟩ := F.exists_eq_smul hm z
        obtain ⟨ht, hp, hp'⟩ := hR0 t p hz
        exact (F.fderiv_potential hm hu (p := ⟨p, hp⟩) hp' (hb _) (hb' _) ht).1) (fun z hz => by
        obtain ⟨t, p, rfl⟩ := F.exists_eq_smul hm z
        obtain ⟨ht, hp, hp'⟩ := hR0 t p hz
        exact hF.levi_potential_smul_nonneg hy hm hFZ hu (p := ⟨p, hp⟩) hp' ht)
      (hΞ a).continuousOn (by
        rintro (c | c)
        · exact (continuous_const.mul (hrc c)).continuousOn
        · exact (continuous_const.mul (hrc c)).continuousOn) hdiff (fun z hz => by
        have h1 : ∀ z, ∑ j : Fin m ⊕ Fin m, Sum.elim (fun c z => 2⁻¹ * r c z)
            (fun c z => -(Complex.I / 2) * r c z) j z * (fderiv ℝ u z (Sum.elim
              (fun c => Pi.single c 1) (fun c => Pi.single c Complex.I) j) : ℝ) =
            ∑ c, r c z * D z c := fun z => by
          rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun c _ => ?_
          simp only [Sum.elim_inl, Sum.elim_inr, D]
          ring
        rw [h1]
        obtain ⟨t, p, rfl⟩ := F.exists_eq_smul hm z
        obtain ⟨ht, hp, hp'⟩ := hR0 t p hz
        have h2 : f a (F.toFun p) = s a ⟨p, hp⟩ := hfs a ⟨p, hp⟩
        have h3 : D (t • F.toFun p) = t⁻¹ • frameCovector Z y ⟨p, hp⟩ := hD' ⟨p, hp⟩ t hp' ht
        have h4 : ∀ c, r c (t • F.toFun p) = t ^ 2 * (Z y p a * frameVelocity Z y i ⟨p, hp⟩ c -
            MvPolynomial.eval (Z y p) (q y i a c)) := fun c => by
          have h5 : Ξ c (t • F.toFun p) = t * frameVelocity Z y i ⟨p, hp⟩ c := hΞF c t ⟨p, hp⟩
          simp only [r, h5, eval_smul_of_isHomogeneous (hF.isHomogeneous_tensor y hy i a c),
            Pi.smul_apply, smul_eq_mul]
          rw [hFZ]
          ring
        rw [hf, h2, hΞF a t ⟨p, hp⟩, h3, PNat.one_coe, pow_one]
        have h5 : ∀ c, t ^ 2 * (Z y p a * frameVelocity Z y i ⟨p, hp⟩ c -
            MvPolynomial.eval (Z y p) (q y i a c)) * (t⁻¹ * frameCovector Z y ⟨p, hp⟩ c) =
            t * (Z y p a * (frameCovector Z y ⟨p, hp⟩ c * frameVelocity Z y i ⟨p, hp⟩ c)) -
              t * (MvPolynomial.eval (Z y p) (q y i a c) * frameCovector Z y ⟨p, hp⟩ c) :=
          fun c => by
            field_simp
        simp only [h4, h5, hs, frameError, Pi.sub_apply, mulVec, dotProduct, evalMatrix, of_apply,
          Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
        ring) fun t _ z => by simpa using hf a t z
    refine ⟨P, hP, fun p => ?_⟩
    have hP' := MvPolynomial.continuous_eval P
    refine congrFun (Continuous.ext_on (F.dense_base.preimage
      (isOpen_irreducibleModuli.preimage Q.isQuotientMap_proj.continuous).isOpenMap_subtype_val)
      (hsm a).1.continuous (hP'.comp F.contMDiff_restrict.continuous) fun p hp => ?_) p
    have h1 := F.differentiableAt_coneFunction hm (hsm a) (hf a) (hfs a) (hsol a p) hp
    refine (hfs a p).symm.trans (tendsto_nhds_unique_of_frequently_eq h1.continuousAt.tendsto
      (hP'.tendsto _) ?_)
    exact (mem_closure_iff_frequently.1 (dense_eval_ne_zero hR (F.restrict p))).mono hPf
  choose P hP hPs using key
  choose A hA using fun a => exists_eq_sum_of_isHomogeneous_one (hP a)
  have hAs : ∀ p : IrrTotal Q, Matrix.of A *ᵥ Z y p.1 = fun a => s a p := fun p => by
    funext a
    rw [hPs, hA, hr]
    rfl
  obtain ⟨c, hc⟩ := F.exists_eq_smul_of_forall hm (A := Matrix.of A) isUnit_one fun p => by
    obtain ⟨μ, h⟩ := hμ p
    refine ⟨2 * (μ + frameCovector Z y p ⬝ᵥ evalMatrix (q y i) (Z y p.1) *ᵥ
      frameCovector Z y p / 2), ?_⟩
    rw [hFZ, hAs, one_mulVec]
    exact funext (hsμ p μ h)
  refine ⟨c / 2, fun p μ h => ?_⟩
  obtain ⟨a, ha⟩ := Function.ne_iff.1 (hF.ne_zero y hy p.1)
  have h1 := (hsμ p μ h a).symm.trans (congrFun (hAs p) a).symm
  rw [hc, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul] at h1
  linear_combination mul_right_cancel₀ ha h1 / 2

end IsHitchinFrame

end FurtherTheory.Faithful

end
