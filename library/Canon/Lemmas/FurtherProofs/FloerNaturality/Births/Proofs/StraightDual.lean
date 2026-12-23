/-
Dual circles made straight near the circle of a cut.
-/
import Canon.Bridge.Proofs.Surface.DehnLickorish.CappedCurves
import Canon.Bridge.Proofs.Surface.DehnLickorish.CappingKernel
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.CutInduces

/-!
# Dual circles that cross the cut straight

A circle that meets the circle of a cut once and transversally is carried, by a diffeomorphism that
keeps the cut, to one that runs along a line of the strip about it near the crossing. The
diffeomorphism is isotopic to the identity off the basepoint, and so is the one it induces on the
capped surface, off the basepoint and the two centres.

Route: the strip is read in the plane by the signed radius and the angle. There the dual circle is a
smooth curve through the origin, so its angle is a smooth function of one coordinate of its points.
The plane is turned back by this function, each circle about the origin in itself; this is smooth
at the origin, so also at the centres of the two caps.

## Main results

* `FurtherProofs.FloerNaturality.exists_isotopy_turn`: turning the plane by a function;
* `FurtherProofs.FloerNaturality.Cut.exists_turn`: turning the strip of a cut and its caps;
* `FurtherProofs.FloerNaturality.Cut.Dual.exists_crossesAt`: a dual circle crosses along any given
  line;
* `FurtherProofs.FloerNaturality.Cut.Dual.exists_isStraight`.
-/

noncomputable section

open Set Function Filter Topology Canon
open Complex (I exp orthonormalBasisOneI)
open scoped Manifold ContDiff Real

namespace FurtherProofs.FloerNaturality

/-! ### Turning the plane -/

/-- The plane is turned by a function of the point, by an isotopy, if the function falls along no
circle about the origin as fast as the angle grows. -/
theorem exists_isotopy_turn {A : ℂ → ℝ} (hA : ContDiff ℝ ∞ A) {B : ℝ} (hB : ∀ z, |A z| ≤ B)
    (hpos : ∀ z, 0 < 1 + fderiv ℝ A z (z * I)) :
    ∃ T U : ℝ → ℂ → ℂ, ContDiff ℝ ∞ (uncurry T) ∧ ContDiff ℝ ∞ (uncurry U) ∧
      (∀ τ z, U τ (T τ z) = z) ∧ (∀ τ z, T τ (U τ z) = z) ∧ (∀ z, T 0 z = z) ∧
      (∀ z, T 1 z = z * exp (A z * I)) ∧
      ∀ τ, ∃ c : ℝ, ∀ z, T τ z = z * exp ((c * A z : ℝ) * I) := by
  set σ := Real.smoothTransition with hσ
  set φ : ℝ → ℂ → ℂ := fun τ z => z * exp ((σ τ * A z : ℝ) * I) with hφ
  have hφs : ContDiff ℝ ∞ fun p : ℝ × ℂ => φ p.1 p.2 :=
    contDiff_snd.mul (Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
      ((Real.smoothTransition.contDiff.comp contDiff_fst).mul (hA.comp contDiff_snd))).mul
        contDiff_const))
  have h01 : ∀ τ, 0 ≤ σ τ ∧ σ τ ≤ 1 := fun τ =>
    ⟨Real.smoothTransition.nonneg τ, Real.smoothTransition.le_one τ⟩
  have hpos' : ∀ τ z, 0 < 1 + σ τ * fderiv ℝ A z (z * I) := fun τ z => by
    have := hpos z
    rcases (h01 τ).1.eq_or_lt with h | h
    · simp [← h]
    · nlinarith [(h01 τ).2]
  -- the map on one circle
  have hline : ∀ τ z, StrictMono fun r : ℝ => r + σ τ * A (z * exp (r * I)) := fun τ z => by
    have hd : ∀ r : ℝ, HasDerivAt (fun r : ℝ => r + σ τ * A (z * exp (r * I)))
        (1 + σ τ * fderiv ℝ A (z * exp (r * I)) (z * exp (r * I) * I)) r := fun r => by
      have h1 : HasDerivAt (fun r : ℝ => z * exp (r * I)) (z * exp (r * I) * I) r := by
        have := (((Complex.ofRealCLM.hasDerivAt (x := r)).mul_const I).cexp).const_mul z
        simpa [mul_assoc] using this
      exact (hasDerivAt_id r).add (((hA.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r
        h1).const_mul _)
    exact strictMono_of_hasDerivAt_pos hd fun r => hpos' τ _
  have hb : ∀ τ, Bijective (φ τ) := fun τ => by
    refine ⟨fun p q h => ?_, fun y => ?_⟩
    · set r := σ τ * A p - σ τ * A q with hr
      have hq : q = p * exp (r * I) := by
        have : exp ((σ τ * A q : ℝ) * I) ≠ 0 := Complex.exp_ne_zero _
        rw [hr, Complex.ofReal_sub, sub_mul, Complex.exp_sub, mul_div_assoc', eq_div_iff this]
        exact h.symm
      have h0 : (fun r : ℝ => r + σ τ * A (p * exp (r * I))) r =
          (fun r : ℝ => r + σ τ * A (p * exp (r * I))) 0 := by
        show r + σ τ * A (p * exp (r * I)) = 0 + σ τ * A (p * exp ((0 : ℝ) * I))
        rw [← hq, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
        ring
      rw [hq, (hline τ p).injective h0]
      simp
    · have hc : Continuous fun r : ℝ => r + σ τ * A (y * exp (r * I)) :=
        continuous_id.add (continuous_const.mul (hA.continuous.comp (by fun_prop)))
      have hbd : ∀ r : ℝ, |σ τ * A (y * exp (r * I))| ≤ B := fun r => by
        rw [abs_mul, abs_of_nonneg (h01 τ).1]
        exact (mul_le_of_le_one_left (abs_nonneg _) (h01 τ).2).trans (hB _)
      have h0 : (0 : ℝ) ∈ Icc ((fun r : ℝ => r + σ τ * A (y * exp (r * I))) (-B))
          ((fun r : ℝ => r + σ τ * A (y * exp (r * I))) B) := by
        have h1 := abs_le.1 (hbd (-B))
        have h2 := abs_le.1 (hbd B)
        constructor <;> simp only <;> linarith
      have hB0 : -B ≤ B := by linarith [(abs_nonneg (A y)).trans (hB y)]
      obtain ⟨r, -, hr⟩ := intermediate_value_Icc hB0 hc.continuousOn h0
      refine ⟨y * exp (r * I), ?_⟩
      simp only [hφ] at hr ⊢
      rw [mul_assoc, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, hr]
      simp
  have hd : ∀ τ z, Injective (fderiv ℝ (φ τ) z) := fun τ z => by
    set E := exp ((σ τ * A z : ℝ) * I) with hE
    have hE0 : E ≠ 0 := Complex.exp_ne_zero _
    refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
    set k := σ τ * fderiv ℝ A z u with hk
    have h1 : HasFDerivAt (fun w : ℂ => exp ((σ τ * A w : ℝ) * I))
        (E • ((Complex.ofRealCLM.comp (σ τ • fderiv ℝ A z)).smulRight I)) z := by
      have h2 : HasFDerivAt (fun w : ℂ => ((σ τ * A w : ℝ) : ℂ))
          (Complex.ofRealCLM.comp (σ τ • fderiv ℝ A z)) z :=
        Complex.ofRealCLM.hasFDerivAt.comp z
          ((hA.differentiable (by simp) z).hasFDerivAt.const_mul (σ τ))
      exact (h2.mul_const' I).cexp
    have h3 : fderiv ℝ (φ τ) z u = z * (E * (k * I)) + u * E := by
      rw [show φ τ = id * fun w => exp ((σ τ * A w : ℝ) * I) from rfl,
        ((hasFDerivAt_id z).mul h1).fderiv]
      show z * (E * (((σ τ * fderiv ℝ A z u : ℝ) : ℂ) * I)) + E * u = _
      rw [← hk, mul_comm E u]
    have h4 : u = -(k : ℝ) • (z * I) := by
      rw [hu] at h3
      refine mul_right_cancel₀ hE0 ?_
      rw [neg_smul, Complex.real_smul]
      linear_combination -h3
    have h5 : k * (1 + σ τ * fderiv ℝ A z (z * I)) = 0 := by
      have : fderiv ℝ A z u = -k * fderiv ℝ A z (z * I) := by
        conv_lhs => rw [h4, map_smul, smul_eq_mul]
      linear_combination hk + σ τ * this
    rw [h4, (mul_eq_zero.1 h5).resolve_right (hpos' τ z).ne', neg_zero, zero_smul]
  obtain ⟨ψ, hψ, hψφ, hφψ⟩ := exists_inverse_family hφs hb hd
  refine ⟨φ, ψ, hφs, hψ, hψφ, hφψ, fun z => ?_, fun z => ?_, fun τ => ⟨σ τ, fun z => rfl⟩⟩
  · simp [hφ, hσ, Real.smoothTransition.zero]
  · simp [hφ, hσ, Real.smoothTransition.one]

/-- A plane embedded in a surface is turned by a function that vanishes off a disc. -/
theorem exists_isotopy_turnDisc {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] {d : ℂ → M}
    (hd : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ d) (hinj : Injective d) {A : ℂ → ℝ}
    (hA : ContDiff ℝ ∞ A) {r : ℝ} (hr : ∀ z, r ≤ ‖z‖ → A z = 0)
    (hpos : ∀ z, 0 < 1 + fderiv ℝ A z (z * I)) :
    ∃ g : M → M, (∀ z, g (d z) = d (z * exp (A z * I))) ∧ (∀ x ∉ range d, g x = x) ∧
      ∀ P : Set M, (∀ z, d z ∈ P → z = 0 ∨ A z = 0) → IsSmoothlyIsotopicToId (𝓡 2) P g := by
  have hout : ∀ z ∉ Metric.closedBall (0 : ℂ) r, A z = 0 := fun z hz =>
    hr z (by simpa using (not_le.1 fun h => hz (mem_closedBall_zero_iff.2 h)).le)
  obtain ⟨B, hB⟩ := hA.continuous.bounded_above_of_compact_support
    (HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) r) hout)
  obtain ⟨T, U, hT, hU, hUT, hTU, hT0, hT1, hTc⟩ := exists_isotopy_turn hA hB hpos
  have hK : IsCompact (d '' Metric.closedBall 0 r) :=
    (isCompact_closedBall _ _).image hd.contMDiff.continuous
  have hC : ∀ τ, ∀ z ∉ Metric.closedBall (0 : ℂ) r, T τ z = z := fun τ z hz => by
    obtain ⟨c, hc⟩ := hTc τ
    simp [hc, hout z hz]
  have hC' : ∀ τ, ∀ z ∉ Metric.closedBall (0 : ℂ) r, U τ z = z := fun τ z hz => by
    conv_lhs => rw [← hC τ z hz]
    exact hUT τ z
  have hcT : ∀ τ a b, d a = d b → d (T τ a) = d (T τ b) := fun τ a b h => by rw [hinj h]
  have hcU : ∀ τ a b, d a = d b → d (U τ a) = d (U τ b) := fun τ a b h => by rw [hinj h]
  refine ⟨extendById d (T 1), fun z => ?_, fun x hx => extendById_of_notMem_range hx 1,
    fun P hP => ⟨fun p => extendById d (T p.1) p.2, fun p => extendById d (U p.1) p.2,
      contMDiff_extendById_of_compatible hd hK hT hcT hC,
      contMDiff_extendById_of_compatible hd hK hU hcU hC',
      fun τ x => ?_, fun τ x => ?_, fun τ x hx => ?_, fun x => ?_, fun x => rfl⟩⟩
  · rw [extendById_apply_of_compatible hcT, hT1]
  all_goals by_cases hx : x ∈ range d
  · obtain ⟨q, rfl⟩ := hx
    simp only [extendById_apply_of_compatible hcT, extendById_apply_of_compatible hcU, hUT]
  · simp only [extendById_of_notMem_range hx]
  · obtain ⟨q, rfl⟩ := hx
    simp only [extendById_apply_of_compatible hcT, extendById_apply_of_compatible hcU, hTU]
  · simp only [extendById_of_notMem_range hx]
  · obtain ⟨q, rfl⟩ := hx
    obtain ⟨c, hc⟩ := hTc τ
    simp only [extendById_apply_of_compatible hcT, hc]
    rcases hP q ‹_› with h | h <;> simp [h]
  · simp only [extendById_of_notMem_range hx]
  · obtain ⟨q, rfl⟩ := hx
    simp only [extendById_apply_of_compatible hcT, hT0]
  · simp only [extendById_of_notMem_range hx]

/-! ### Turning the strip of a cut -/

/-- The point of the plane with angle `q.1` turns and signed radius `q.2`. -/
def turnPoint (q : ℝ × ℝ) : ℂ := q.2 * exp ((2 * π * q.1 : ℝ) * I)

/-- The point is read in the plane of the caps. -/
theorem repr_turnPoint (q : ℝ × ℝ) : orthonormalBasisOneI.repr (turnPoint q) = turnPolar q := rfl

/-- A change of the sign of the radius. -/
theorem turnPoint_neg (x s : ℝ) : turnPoint (x, -s) = -turnPoint (x, s) := by
  simp [turnPoint]

/-- The radius up to its sign. -/
theorem norm_turnPoint (q : ℝ × ℝ) : ‖turnPoint q‖ = |q.2| := by
  rw [← norm_turnPolar, ← repr_turnPoint, LinearIsometryEquiv.norm_map]

/-- A change of the angle. -/
theorem turnPoint_add (x s a : ℝ) :
    turnPoint (x + a / (2 * π), s) = turnPoint (x, s) * exp (a * I) := by
  have : 2 * π * (x + a / (2 * π)) = 2 * π * x + a := by field_simp
  show (s : ℂ) * exp ((2 * π * (x + a / (2 * π)) : ℝ) * I) = s * exp ((2 * π * x : ℝ) * I) * _
  rw [this, Complex.ofReal_add, add_mul, Complex.exp_add]
  ring

/-- Every point of the plane has an angle and a radius. -/
theorem turnPoint_arg (z : ℂ) : turnPoint (z.arg / (2 * π), ‖z‖) = z := by
  have : 2 * π * (z.arg / (2 * π)) = z.arg := by field_simp
  rw [turnPoint, this, Complex.norm_mul_exp_arg_mul_I]

/-- A strip is turned by a function of the plane. -/
theorem exists_isotopy_turnBand {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] {e : ℝ × ℝ → M} (he : IsAnnularBand (𝓡 2) e)
    {A : ℂ → ℝ} (hA : ContDiff ℝ ∞ A) {r : ℝ} (hr : ∀ z, r ≤ ‖z‖ → A z = 0)
    (hpos : ∀ z, 0 < 1 + fderiv ℝ A z (z * I)) :
    ∃ g : M → M, (∀ q, g (e q) = e (q.1 + A (turnPoint q) / (2 * π), q.2)) ∧
      (∀ x ∉ range e, g x = x) ∧
      ∀ P : Set M, (∀ q, e q ∈ P → A (turnPoint q) = 0) → IsSmoothlyIsotopicToId (𝓡 2) P g := by
  have hp : ContDiff ℝ ∞ turnPoint :=
    (Complex.ofRealCLM.contDiff.comp contDiff_snd).mul (Complex.contDiff_exp.comp
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_fst)).mul contDiff_const))
  have hd : ∀ q : ℝ × ℝ, fderiv ℝ turnPoint q (1, 0) = (2 * π : ℝ) • (turnPoint q * I) := by
    intro q
    have h1 : HasDerivAt (fun x : ℝ => turnPoint (x, q.2)) ((2 * π : ℝ) • (turnPoint q * I))
        q.1 := by
      have h3 : HasDerivAt (fun x : ℝ => ((2 * π * x : ℝ) : ℂ)) ((2 * π : ℝ) : ℂ) q.1 := by
        simpa using ((hasDerivAt_id q.1).const_mul (2 * π)).ofReal_comp
      have := ((h3.mul_const I).cexp).const_mul (q.2 : ℂ)
      refine this.congr_deriv ?_
      rw [turnPoint, Complex.real_smul]
      ring
    have h2 : HasDerivAt (turnPoint ∘ fun x : ℝ => (x, q.2)) (fderiv ℝ turnPoint q (1, 0)) q.1 :=
      (hp.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt q.1
        ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))
    exact h2.unique h1
  obtain ⟨g, hg, hout, hP⟩ := he.exists_isotopy_displace (w := fun q => A (turnPoint q) / (2 * π))
    ((hA.comp hp).div_const _) (fun q => by
      rw [show turnPoint (q + (1, 0)) = turnPoint q by
        have := turnPoint_add q.1 q.2 (2 * π)
        rw [div_self (by positivity), Complex.ofReal_mul, Complex.ofReal_ofNat,
          Complex.exp_two_pi_mul_I, mul_one] at this
        rw [← this]
        congr 1
        ext <;> simp])
    (r := r) (fun q hq => by rw [hr _ (by rwa [norm_turnPoint]), zero_div]) (1, 0) fun q => by
      have h1 : HasFDerivAt (fun q => A (turnPoint q) / (2 * π))
          ((2 * π)⁻¹ • (fderiv ℝ A (turnPoint q)).comp (fderiv ℝ turnPoint q)) q := by
        simpa [div_eq_inv_mul] using
          ((hA.differentiable (by simp) (turnPoint q)).hasFDerivAt.comp q
            (hp.differentiable (by simp) q).hasFDerivAt).const_mul (2 * π)⁻¹
      rw [h1.fderiv]
      show 0 < 1 + (2 * π)⁻¹ * fderiv ℝ A (turnPoint q) (fderiv ℝ turnPoint q (1, 0))
      rw [hd, map_smul, smul_eq_mul, inv_mul_cancel_left₀ (by positivity)]
      exact hpos _
  refine ⟨g, fun q => (hg q).trans (congrArg e ?_), hout, fun P h => hP P fun q hq => ?_⟩
  · ext <;> simp
  · rw [h q hq, zero_div]

/-- The velocity of a circle is read in a strip. -/
theorem velocity_eq_of_band {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] {e : ℝ × ℝ → M} (he : IsAnnularBand (𝓡 2) e)
    {γ : SimpleClosedCurve (𝓡 2) M} {t : ℝ} {c : ℝ → ℝ × ℝ} (hev : γ.toFun =ᶠ[𝓝 t] e ∘ c)
    {v : ℝ × ℝ} (hc : HasDerivAt c v t) :
    γ.velocity t = mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e (c t) v := by
  rw [SimpleClosedCurve.velocity, hev.mfderiv_eq,
    mfderiv_comp t (he.contMDiff.mdifferentiableAt (by simp))
      hc.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv]
  show mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e (c t) (fderiv ℝ c t 1) = _
  rw [hc.hasFDerivAt.fderiv]
  simp

variable {F : BasedSurface}

/-- The end of an isotopy that fixes the basepoint is a diffeomorphism of the based surface. -/
theorem BasedSurface.exists_diffeo_of_isSmoothlyIsotopicToId {P : Set F} {f : F → F}
    (hf : IsSmoothlyIsotopicToId (𝓡 2) P f) (hP : F.point ∈ P) : ∃ g : F.Diffeo F, ⇑g = f := by
  obtain ⟨φ, rfl⟩ := hf.exists_diffeomorph
  refine ⟨⟨φ, hf.isOrientationPreserving _, ?_⟩, rfl⟩
  obtain ⟨H, -, -, -, -, -, hfix, -, h1⟩ := hf
  rw [← h1, hfix 1 _ hP]

namespace Cut

variable (K : Cut F)

/-- The two caps are embedded and disjoint. -/
theorem disc_inj {b b' : Bool} {v w : EuclideanSpace ℝ (Fin 2)} (h : K.disc b v = K.disc b' w) :
    b = b' ∧ v = w := by
  have hd : ∀ v w, K.cap.disc₁ v ≠ K.cap.disc₂ w := fun v w h =>
    K.cap.disjoint_discs.le_bot ⟨⟨v, rfl⟩, ⟨w, h.symm⟩⟩
  cases b <;> cases b'
  exacts [⟨rfl, K.cap.injective_disc₂ h⟩, (hd _ _ h.symm).elim, (hd _ _ h).elim,
    ⟨rfl, K.cap.injective_disc₁ h⟩]

variable {K} in
/-- The points of the surface in a cap are those of a side of the strip. -/
theorem exists_of_toFun_eq_disc {x : F} (hx : x ∉ K.curve.range) {b : Bool}
    {v : EuclideanSpace ℝ (Fin 2)} (h : K.cap.toFun x = K.disc b v) :
    ∃ q : ℝ × ℝ, decide (0 < q.2) = b ∧ K.cap.band q = x ∧ turnPolar (q.1, |q.2|) = v := by
  have hv : v ≠ 0 := by
    rintro rfl
    have h0 : K.disc b 0 ∈ K.cap.centres := K.range_disc_zero ▸ ⟨b, rfl⟩
    exact K.cap.mapsTo_toFun hx (h ▸ h0)
  obtain ⟨q, hq0, hqb, -, hqv, hq⟩ := K.exists_band_eq b hv
  exact ⟨q, hqb, K.cap.leftInvOn.injOn (K.band_notMem hq0) hx (hq.trans h.symm), hqv⟩

/-- One cap is turned by a function of the plane, like its side of the strip. -/
theorem exists_turn_disc {A : ℂ → ℝ} (hA : ContDiff ℝ ∞ A) {r : ℝ} (hr : ∀ z, r ≤ ‖z‖ → A z = 0)
    (hpos : ∀ z, 0 < 1 + fderiv ℝ A z (z * I))
    (hP : ∀ q, K.cap.band q = F.point → A (turnPoint q) = 0) (b : Bool) :
    ∃ k : K.base → K.base,
      (∀ q : ℝ × ℝ, q.2 ≠ 0 → decide (0 < q.2) = b → k (K.cap.toFun (K.cap.band q)) =
        K.cap.toFun (K.cap.band (q.1 + A (turnPoint q) / (2 * π), q.2))) ∧
      (∀ x ∉ range (K.disc b), k x = x) ∧
      IsSmoothlyIsotopicToId (𝓡 2) (insert K.base.point K.cap.centres) k := by
  set ι := orthonormalBasisOneI.repr with hιdef
  have hι : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ ι :=
    ι.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph
  obtain ⟨s, hs, hsb⟩ : ∃ s : ℝ, |s| = 1 ∧ ∀ t : ℝ, t ≠ 0 → decide (0 < t) = b → |t| = s * t := by
    cases b
    · exact ⟨-1, by simp, fun t h0 ht => by
        rw [abs_of_nonpos (not_lt.1 (of_decide_eq_false ht)), neg_one_mul]⟩
    · exact ⟨1, by simp, fun t h0 ht => by rw [abs_of_pos (of_decide_eq_true ht), one_mul]⟩
  have hss : ∀ z : ℂ, s • s • z = z := fun z => by
    rw [smul_smul, ← abs_mul_abs_self, hs, one_mul, one_smul]
  have hpol : ∀ q : ℝ × ℝ, q.2 ≠ 0 → decide (0 < q.2) = b →
      turnPolar (q.1, |q.2|) = ι (s • turnPoint q) := fun q h0 hq => by
    rw [← repr_turnPoint, hsb _ h0 hq]
    simp [turnPoint, mul_assoc, hιdef]
  obtain ⟨k, hk, hout, hiso⟩ := exists_isotopy_turnDisc (A := fun z => A (s • z)) (r := r)
    ((K.isLocalDiffeomorph_disc b).comp hι) (fun v w h => ι.injective (K.disc_inj h).2)
    (hA.comp (contDiff_const_smul s)) (fun z hz => hr _ (by
      rwa [norm_smul, Real.norm_eq_abs, hs, one_mul])) fun z => by
      have h1 : HasFDerivAt (fun z => A (s • z)) ((fderiv ℝ A (s • z)).comp (s • .id ℝ ℂ)) z :=
        (hA.differentiable (by simp) (s • z)).hasFDerivAt.comp z ((hasFDerivAt_id z).const_smul s)
      rw [h1.fderiv]
      show 0 < 1 + fderiv ℝ A (s • z) (s • (z * I))
      rw [← smul_mul_assoc]
      exact hpos _
  refine ⟨k, fun q hq0 hq => ?_, fun x hx => hout x fun ⟨z, hz⟩ => hx ⟨_, hz⟩,
    hiso _ fun z hz => ?_⟩
  · have h1 := hk (s • turnPoint q)
    rw [comp_apply, comp_apply, ← hpol q hq0 hq, hss] at h1
    have h2 := K.toFun_band (q := (q.1 + A (turnPoint q) / (2 * π), q.2)) hq0
    rw [hpol (q.1 + A (turnPoint q) / (2 * π), q.2) hq0 hq, turnPoint_add, ← smul_mul_assoc] at h2
    rw [K.toFun_band hq0, h2]
    simpa only [hq] using h1
  · rcases hz with hz | hz
    · obtain ⟨q, hqb, hq, hqz⟩ := exists_of_toFun_eq_disc K.notMem hz.symm
      refine .inr ?_
      have hq0 : q.2 ≠ 0 := fun h0 => K.notMem ⟨q.1, by rw [← hq, ← K.cap.band_core, ← h0]⟩
      rw [hpol q hq0 hqb] at hqz
      show A (s • z) = 0
      rw [← ι.injective hqz, hss]
      exact hP q hq
    · rw [← K.range_disc_zero] at hz
      obtain ⟨b', hb'⟩ := hz
      exact .inl (ι.injective ((K.disc_inj hb').2.symm.trans (map_zero ι).symm))

variable {K} in
/-- A turn of the strip turns the circle of the cut. -/
theorem apply_curve_of_turn {g : F → F} {A : ℂ → ℝ}
    (hg : ∀ q, g (K.cap.band q) = K.cap.band (q.1 + A (turnPoint q) / (2 * π), q.2)) (t : ℝ) :
    g (K.curve t) = K.curve (t + A 0 / (2 * π)) := by
  rw [← K.cap.band_core, ← K.cap.band_core, hg]
  simp [turnPoint]

variable {K} in
/-- A map that turns the circle of the cut keeps it. -/
theorem image_range_of_turn {g : F → F} {a : ℝ} (hg : ∀ t, g (K.curve t) = K.curve (t + a)) :
    g '' K.curve.range = K.curve.range := by
  refine Subset.antisymm ?_ ?_
  · rintro - ⟨-, ⟨t, rfl⟩, rfl⟩
    exact ⟨_, (hg t).symm⟩
  · rintro - ⟨t, rfl⟩
    exact ⟨_, ⟨t - a, rfl⟩, (hg _).trans (by rw [sub_add_cancel])⟩

/-- The strip of a cut and its two caps are turned by a function of the plane. -/
theorem exists_turn {A : ℂ → ℝ} (hA : ContDiff ℝ ∞ A) {r : ℝ}
    (hr : ∀ z, r ≤ ‖z‖ → A z = 0) (hpos : ∀ z, 0 < 1 + fderiv ℝ A z (z * I))
    (hP : ∀ q, K.cap.band q = F.point → A (turnPoint q) = 0) :
    ∃ (g : F.Diffeo F) (h : K.base.Diffeo K.base), K.Induces K g h ∧ g.IsTrivial ∧
      IsSmoothlyIsotopicToId (𝓡 2) (insert K.base.point K.cap.centres) h ∧
      (∀ q, g (K.cap.band q) = K.cap.band (q.1 + A (turnPoint q) / (2 * π), q.2)) ∧
      ∀ x ∉ range K.cap.band, g x = x := by
  have he := K.cap.isAnnularBand_band
  obtain ⟨g', hg, hgout, hgP⟩ := exists_isotopy_turnBand he hA hr hpos
  have hg1 : IsSmoothlyIsotopicToId (𝓡 2) {F.point} g' := hgP _ fun q hq => hP q hq
  obtain ⟨g, rfl⟩ := BasedSurface.exists_diffeo_of_isSmoothlyIsotopicToId hg1 rfl
  choose k hk hkout hiso using K.exists_turn_disc hA hr hpos hP
  obtain ⟨h, hh⟩ := BasedSurface.exists_diffeo_of_isSmoothlyIsotopicToId (F := K.base)
    ((hiso true).comp (hiso false)) (mem_insert _ _)
  refine ⟨g, h, ⟨image_range_of_turn (apply_curve_of_turn hg), fun x hx => ?_⟩, hg1,
    hh ▸ (hiso true).comp (hiso false), hg, hgout⟩
  rw [hh]
  show k true (k false (K.cap.toFun x)) = _
  by_cases hr : x ∈ range K.cap.band
  · obtain ⟨q, rfl⟩ := hr
    have hq0 : q.2 ≠ 0 := fun h0 => hx ⟨q.1, by rw [← K.cap.band_core, ← h0]⟩
    have hoff : ∀ p : ℝ × ℝ, p.2 ≠ 0 → ∀ b, decide (0 < p.2) ≠ b →
        k b (K.cap.toFun (K.cap.band p)) = K.cap.toFun (K.cap.band p) := fun p hp b hb =>
      hkout b _ fun ⟨v, hv⟩ => hb (K.disc_inj (hv.trans (K.toFun_band hp))).1.symm
    rw [hg]
    by_cases hq : 0 < q.2
    · rw [hoff q hq0 false (by simpa using hq), hk true q hq0 (by simpa using hq)]
    · rw [hk false q hq0 (by simpa using hq)]
      exact hoff (q.1 + A (turnPoint q) / (2 * π), q.2) hq0 true (by simpa using hq)
  · have h1 : ∀ b, K.cap.toFun x ∉ range (K.disc b) := fun b ⟨v, hv⟩ => by
      obtain ⟨q, -, hq, -⟩ := exists_of_toFun_eq_disc hx hv.symm
      exact hr ⟨q, hq⟩
    rw [hgout x hr, hkout _ _ (h1 _), hkout _ _ (h1 _)]

/-! ### Straight dual circles -/

variable {K}

/-- The dual circle runs along the line `α` of the strip near the crossing. -/
def Dual.CrossesAt (e : K.Dual) (α : ℝ) : Prop :=
  ∃ ε > 0, ∀ s : ℝ, |s| < ε → K.cap.band (α, s) ∈ e.curve.range

/-- The dual circle runs along the line `0` of the strip near the crossing. -/
def Dual.IsStraight (e : K.Dual) : Prop := e.CrossesAt 0

/-- Near the crossing the dual circle is a smooth curve in the strip, and its height has non-zero
derivative there. -/
theorem Dual.exists_coord (e : K.Dual) {θ : ℝ} (hθ : K.curve θ ∈ e.curve.range) :
    ∃ (t₀ : ℝ) (c : ℝ → ℝ × ℝ) (W : Set ℝ), IsOpen W ∧ t₀ ∈ W ∧ ContDiffOn ℝ ∞ c W ∧
      (∀ t ∈ W, e.curve t = K.cap.band (c t)) ∧ c t₀ = (θ, 0) ∧
        deriv (fun t => (c t).2) t₀ ≠ 0 := by
  have he := K.cap.isAnnularBand_band
  obtain ⟨t₀, ht₀⟩ := hθ
  have hl := he.isLocalDiffeomorph (θ, 0)
  have h0 : e.curve t₀ = K.cap.band (θ, 0) := ht₀.trans (K.cap.band_core θ).symm
  set c : ℝ → ℝ × ℝ := fun t => hl.localInverse (e.curve t) with hc
  have hct : c t₀ = (θ, 0) := by
    rw [hc]
    simp only [h0]
    exact hl.localInverse_left_inv hl.localInverse_mem_target
  have hcc : ContinuousAt c t₀ := by
    refine ContinuousAt.comp (f := e.curve) ?_ e.curve.contMDiff_toFun.continuous.continuousAt
    rw [h0]
    exact hl.localInverse_contMDiffAt.continuousAt
  have hev : e.curve.toFun =ᶠ[𝓝 t₀] K.cap.band ∘ c := by
    filter_upwards [e.curve.contMDiff_toFun.continuous.continuousAt.eventually_mem
      (hl.localInverse.open_source.mem_nhds (h0 ▸ hl.localInverse_mem_source))] with t ht
    exact (hl.localInverse_right_inv ht).symm
  obtain ⟨W, hW, htW, hcW, heW⟩ := he.exists_contDiffOn_coord e.curve.contMDiff_toFun hcc hev
  refine ⟨t₀, c, W, hW, htW, hcW, heW, hct, fun hd => ?_⟩
  have hcd : HasDerivAt c (deriv c t₀) t₀ :=
    ((hcW.contDiffAt (hW.mem_nhds htW)).differentiableAt (by simp)).hasDerivAt
  have hd2 : (deriv c t₀).2 = 0 := by
    rw [← hd]
    exact (hasFDerivAt_snd.comp_hasDerivAt t₀ hcd).deriv.symm
  set D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) K.cap.band (θ, 0)
  have h1 : K.curve.velocity θ = D (1, 0) :=
    velocity_eq_of_band he (c := fun t => (t, 0)) (.of_forall fun t => (K.cap.band_core t).symm)
      ((hasDerivAt_id θ).prodMk (hasDerivAt_const θ 0))
  have h2 : e.curve.velocity t₀ = D (deriv c t₀) := by
    rw [velocity_eq_of_band he hev hcd, hct]
    rfl
  have h3 := e.isTransverse θ t₀ ht₀.symm
  have h4 : (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) ≤ Submodule.span ℝ {D (1, 0)} := by
    rw [← h3, Submodule.span_le, h1, h2]
    rintro _ (rfl | rfl)
    · exact Submodule.mem_span_singleton_self _
    · refine Submodule.mem_span_singleton.2 ⟨(deriv c t₀).1, ?_⟩
      rw [← map_smul]
      congr 1
      ext <;> simp [hd2]
  have h5 := Submodule.finrank_mono h4
  have h6 := finrank_span_le_card (R := ℝ) ({D (1, 0)} : Set (EuclideanSpace ℝ (Fin 2)))
  simp at h5 h6
  omega

/-- A diffeomorphism that turns the circle of the cut carries dual circles to dual circles. -/
theorem Dual.exists_image_of_turn (e : K.Dual) {g : F.Diffeo F} {a : ℝ}
    (hg : ∀ t, g (K.curve t) = K.curve (t + a)) :
    ∃ e' : K.Dual, e'.curve.range = g '' e.curve.range := by
  have he := K.cap.isAnnularBand_band
  have hr := e.curve.range_mapDiffeomorph g.toDiffeomorph
  refine ⟨⟨e.curve.mapDiffeomorph g.toDiffeomorph, ?_, fun s t hst => ?_, ?_⟩, hr⟩
  · rw [hr]
    rintro ⟨x, hx, h⟩
    exact e.notMem (g.toDiffeomorph.injective (h.trans g.map_point.symm) ▸ hx)
  · have h1 : g (K.curve (s - a)) = K.curve s := by rw [hg, sub_add_cancel]
    have h2 := e.isTransverse.mapDiffeomorph g.toDiffeomorph (s - a) t (h1.trans hst)
    have h3 : ∀ (γ : SimpleClosedCurve (𝓡 2) F) (t b : ℝ), (∀ t, γ t = K.curve (t + b)) →
        γ.velocity t = mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) K.cap.band (t + b, 0) (1, 0) := fun γ t b hγ =>
      velocity_eq_of_band he (c := fun t => (t + b, 0))
        (.of_forall fun t => (hγ t).trans (K.cap.band_core _).symm)
        (((hasDerivAt_id t).add_const b).prodMk (hasDerivAt_const t 0))
    rwa [h3 _ (s - a) a hg, sub_add_cancel, ← add_zero s, ← h3 K.curve s 0 (by simp)] at h2
  · obtain ⟨x, hx⟩ := e.crossing
    refine ⟨g x, ?_⟩
    rw [← image_singleton, ← hx, hr, image_inter (f := g) g.toDiffeomorph.injective,
      image_range_of_turn hg]

/-- A smooth function of one coordinate of the plane, cut off near the origin, turns the plane. -/
theorem exists_turnFun {Y : ℝ → ℝ} (hY : ContDiff ℝ ∞ Y) {u : ℂ} (hu : ‖u‖ = 1) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ A : ℂ → ℝ, ContDiff ℝ ∞ A ∧ (∀ z, δ ≤ ‖z‖ → A z = 0) ∧
      (∀ z, 0 < 1 + fderiv ℝ A z (z * I)) ∧ (∀ᶠ z in 𝓝 0, A z = Y (z * u).re) ∧
        ∀ z, ∃ k ∈ Icc (0 : ℝ) 1, A z = k * Y (z * u).re := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hY.continuous_deriv (by simp)).continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by simp))
  set r := min (min 1 δ) (1 / (C + 1)) with hr
  have hr0 : 0 < r := lt_min (lt_min one_pos hδ) (by positivity)
  have hr1 : r ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hrδ : r ≤ δ := (min_le_left _ _).trans (min_le_right _ _)
  have hrC : C * r < 1 := by
    calc C * r ≤ C * (1 / (C + 1)) := by gcongr; exact min_le_right _ _
      _ < 1 := by rw [mul_one_div, div_lt_one (by positivity)]; linarith
  set χ : ℝ → ℝ := fun y => Real.smoothTransition (2 - 2 * y / r ^ 2) with hχ
  have hχ0 : ∀ z : ℂ, r ≤ ‖z‖ → χ (‖z‖ ^ 2) = 0 := fun z hz =>
    Real.smoothTransition.zero_of_nonpos (by
      rw [sub_nonpos, le_div_iff₀ (by positivity)]
      gcongr)
  have hre : ∀ z : ℂ, |(z * u).re| ≤ ‖z‖ := fun z => by
    simpa [hu] using Complex.abs_re_le_norm (z * u)
  have hs : ContDiff ℝ ∞ fun z : ℂ => χ (‖z‖ ^ 2) * Y (z * u).re :=
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub
      ((contDiff_const.mul (contDiff_norm_sq ℝ)).div_const _))).mul
        (hY.comp (Complex.reCLM.contDiff.comp (contDiff_id.mul contDiff_const)))
  refine ⟨fun z => χ (‖z‖ ^ 2) * Y (z * u).re, hs,
    fun z hz => mul_eq_zero_of_left (hχ0 z (hrδ.trans hz)) _, fun z => ?_, ?_, fun z =>
      ⟨_, ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, rfl⟩⟩
  · have h1 : HasDerivAt (fun t : ℝ => z * exp (t * I)) (z * I) 0 := by
      have := (((Complex.ofRealCLM.hasDerivAt (x := 0)).mul_const I).cexp).const_mul z
      simpa [mul_assoc] using this
    have hf0 : z * exp ((0 : ℝ) * I) = z := by simp
    have h2 := HasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (f := fun t : ℝ => z * exp (t * I)) (hs.differentiable (by simp) _).hasFDerivAt h1
    have h3 : HasDerivAt (fun t : ℝ => χ (‖z‖ ^ 2) * Y (z * exp (t * I) * u).re)
        (χ (‖z‖ ^ 2) * (deriv Y (z * u).re * (z * I * u).re)) 0 := by
      refine HasDerivAt.const_mul _ ?_
      have h4 : HasDerivAt (fun t : ℝ => (z * exp (t * I) * u).re) (z * I * u).re 0 :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (h1.mul_const u)
      have h5 := (hY.differentiable (by simp) (z * exp ((0 : ℝ) * I) * u).re).hasDerivAt.comp 0 h4
      rwa [hf0] at h5
    have h4 := h2.unique (h3.congr_of_eventuallyEq (.of_forall fun t => by simp))
    rw [hf0] at h4
    rw [h4]
    rcases le_or_gt r ‖z‖ with hz | hz
    · simp [hχ0 z hz]
    · have h5 : |deriv Y (z * u).re * (z * I * u).re| < 1 := by
        rw [abs_mul]
        calc |deriv Y (z * u).re| * |(z * I * u).re| ≤ C * r := by
              refine mul_le_mul (hC _ (abs_le.1 ((hre z).trans (hz.le.trans hr1)))) ?_
                (abs_nonneg _) hC0
              refine (by simpa using hre (z * I) : _ ≤ ‖z‖).trans hz.le
          _ < 1 := hrC
      have h6 : 0 ≤ χ (‖z‖ ^ 2) ∧ χ (‖z‖ ^ 2) ≤ 1 :=
        ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
      have h7 : |χ (‖z‖ ^ 2) * (deriv Y (z * u).re * (z * I * u).re)| < 1 := by
        rw [abs_mul, abs_of_nonneg h6.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) h6.2).trans_lt h5
      linarith [(abs_lt.1 h7).1]
  · filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (half_pos hr0)] with z hz
    rw [mem_ball_zero_iff] at hz
    have h1 : χ (‖z‖ ^ 2) = 1 := Real.smoothTransition.one_of_one_le (by
      have : 2 * ‖z‖ ^ 2 / r ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]
        nlinarith [norm_nonneg z]
      linarith)
    rw [h1, one_mul]

/-- The circle of a cut meets a dual circle in the crossing only. -/
theorem Dual.inter_eq (e : K.Dual) {θ : ℝ} (hθ : K.curve θ ∈ e.curve.range) :
    K.curve.range ∩ e.curve.range = {K.curve θ} := by
  obtain ⟨x, hx⟩ := e.crossing
  have h : K.curve θ ∈ K.curve.range ∩ e.curve.range := ⟨⟨θ, rfl⟩, hθ⟩
  rw [hx] at h ⊢
  rw [mem_singleton_iff.1 h]

/-- Near the circle of a cut a dual circle stays near the crossing. -/
theorem Dual.exists_strip (e : K.Dual) {θ : ℝ} (hθ : K.curve θ ∈ e.curve.range) {η : ℝ}
    (hη : 0 < η) : ∃ r > 0, ∀ q : ℝ × ℝ, |q.2| ≤ r → K.cap.band q ∈ e.curve.range →
      ∃ p ∈ Ioo (θ - η) (θ + η), K.cap.band q = K.cap.band (p, q.2) := by
  have he := K.cap.isAnnularBand_band
  set N := K.cap.band '' (Ioo (θ - η) (θ + η) ×ˢ univ) with hN
  have hNo : IsOpen N := he.isLocalDiffeomorph.isOpenMap _ (isOpen_Ioo.prod isOpen_univ)
  obtain ⟨r, hr, h⟩ := he.exists_pos_forall_strip_mem (U := (e.curve.range \ N)ᶜ)
    (e.curve.isCompact_range.isClosed.sdiff hNo).isOpen_compl fun x hx => hx.2 (by
      have h1 := (e.inter_eq hθ).le ⟨⟨x, rfl⟩, K.cap.band_core x ▸ hx.1⟩
      rw [K.cap.band_core, mem_singleton_iff.1 h1, ← K.cap.band_core]
      exact ⟨_, ⟨⟨by linarith, by linarith⟩, mem_univ _⟩, rfl⟩)
  refine ⟨r, hr, fun q hq hqe => ?_⟩
  obtain ⟨⟨p, s⟩, ⟨hp, -⟩, hps⟩ := by_contra fun hqN => h q.1 q.2 hq ⟨hqe, hqN⟩
  exact ⟨p, hp, by rw [← hps, ← (he.injective_mod _ _ hps).1]⟩

/-- **Turning a dual circle.** A dual circle that crosses the circle of the cut at the point `θ` is
carried to one that crosses it along the line `α` of the strip, by a diffeomorphism that keeps the
cut and is isotopic to the identity before and after surgery. The new circle leaves the old one only
near the part of the circle of the cut between `θ` and `α`. -/
theorem Dual.exists_crossesAt (e : K.Dual) {θ : ℝ} (hθe : K.curve θ ∈ e.curve.range) (α : ℝ)
    {O : Set F} (hO : IsOpen O) (hθO : ∀ t ∈ uIcc θ α, K.curve t ∈ O) :
    ∃ (g : F.Diffeo F) (h : K.base.Diffeo K.base) (e' : K.Dual), K.Induces K g h ∧ g.IsTrivial ∧
      IsSmoothlyIsotopicToId (𝓡 2) (insert K.base.point K.cap.centres) h ∧
      g '' e.curve.range = e'.curve.range ∧ e'.CrossesAt α ∧
        e'.curve.range ⊆ e.curve.range ∪ O := by
  obtain ⟨t₀, c, W, hW, ht₀, hc, hec, hct, hd⟩ := e.exists_coord hθe
  have hθ : θ = (c t₀).1 := by rw [hct]
  have hc0 : (c t₀).2 = 0 := by rw [hct]
  have he := K.cap.isAnnularBand_band
  have hc1 : ContDiffOn ℝ ∞ (fun t => (c t).1) W := contDiff_fst.comp_contDiffOn hc
  have hc2 : ContDiffOn ℝ ∞ (fun t => (c t).2) W := contDiff_snd.comp_contDiffOn hc
  -- the angle of the dual circle is a function of one coordinate of its points
  set b : ℝ → ℝ := fun t => (c t).2 * Real.cos (2 * π * ((c t).1 - θ)) with hb
  have hbW : ContDiffOn ℝ ∞ b W := hc2.mul (Real.contDiff_cos.comp_contDiffOn
    (contDiffOn_const.mul (hc1.sub contDiffOn_const)))
  have hb0 : b t₀ = 0 := by simp [hb, hc0]
  have hbd : deriv b t₀ ≠ 0 := by
    have hd1 := ((hc1.contDiffAt (hW.mem_nhds ht₀)).differentiableAt (by simp)).hasDerivAt
    have hd2 := ((hc2.contDiffAt (hW.mem_nhds ht₀)).differentiableAt (by simp)).hasDerivAt
    have : HasDerivAt b _ t₀ := hd2.mul (((hd1.sub_const θ).const_mul (2 * π)).cos)
    rw [this.deriv]
    simpa [hc0, hθ] using hd
  obtain ⟨q, V, hV, hbV, hqV, hq0, hqb, -⟩ := exists_contDiffOn_inverse_germ hW hbW ht₀ hbd
  rw [hb0] at hbV hq0
  obtain ⟨Y, hY, hYq⟩ := exists_contDiff_germ (f := fun y => 2 * π * (α - (c (q y)).1))
    (hqV.continuousOn.isOpen_inter_preimage hV hW) (contDiffOn_const.mul (contDiffOn_const.sub
      (hc1.comp (hqV.mono inter_subset_left) fun y hy => hy.2))) (c := 0) ⟨hbV, by
        show q 0 ∈ W
        rwa [hq0]⟩
  have hY0 : Y 0 = 2 * π * (α - θ) := by simpa [hq0, ← hθ] using hYq.self_of_nhds
  -- the strip in which the circle is turned
  obtain ⟨η, hη, hηO⟩ := (isCompact_uIcc.prod isCompact_singleton).exists_thickening_subset_open
    (s := uIcc θ α ×ˢ {(0 : ℝ)}) (hO.preimage he.contMDiff.continuous) (by
      rintro ⟨t, s⟩ ⟨ht, rfl⟩
      rw [mem_preimage, K.cap.band_core]
      exact hθO t ht)
  obtain ⟨ρ, hρ, hρe⟩ := e.exists_strip hθe (half_pos hη)
  obtain ⟨δ₁, hδ₁, hδP⟩ := he.exists_pos_forall_strip_mem (U := {F.point}ᶜ)
    isClosed_singleton.isOpen_compl fun t ht => K.notMem ⟨t, by rw [← K.cap.band_core]; exact ht⟩
  obtain ⟨δ₂, hδ₂, hδY⟩ := Metric.continuousAt_iff.1 (hY.continuous.continuousAt (x := 0)) (π * η)
    (mul_pos Real.pi_pos hη)
  obtain ⟨δ, hδ, hδ1, hδ2, hδρ, hδη⟩ : ∃ δ > 0, δ ≤ δ₁ ∧ δ ≤ δ₂ ∧ δ ≤ ρ ∧ δ ≤ η :=
    ⟨min (min δ₁ δ₂) (min ρ η), by positivity, by simp, by simp, by simp, by simp⟩
  obtain ⟨A, hA, hr, hpos, hAY, hAk⟩ := exists_turnFun hY (u := exp ((-(2 * π * θ) : ℝ) * I))
    (Complex.norm_exp_ofReal_mul_I _) hδ
  obtain ⟨g, h, hK, hg, hh, hgb, hgout⟩ := K.exists_turn hA hr hpos fun p hp => hr _ (by
    rw [norm_turnPoint]
    by_contra hlt
    exact hδP p.1 p.2 ((not_le.1 hlt).le.trans hδ1) hp)
  obtain ⟨e', he'⟩ := e.exists_image_of_turn (apply_curve_of_turn hgb)
  refine ⟨g, h, e', hK, hg, hh, he'.symm, ?_, ?_⟩
  · have hev : ∀ᶠ t in 𝓝 t₀, g (e.curve t) = K.cap.band (α, (c t).2) := by
      have hcc := (hc.contDiffAt (hW.mem_nhds ht₀)).continuousAt
      have h0 : Tendsto (fun t => turnPoint (c t)) (𝓝 t₀) (𝓝 0) := by
        refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
        simp_rw [norm_turnPoint]
        have := (hcc.snd.abs).tendsto
        rwa [hc0, abs_zero] at this
      have hb1 : Tendsto b (𝓝 t₀) (𝓝 0) :=
        hb0 ▸ (hbW.contDiffAt (hW.mem_nhds ht₀)).continuousAt.tendsto
      filter_upwards [h0.eventually hAY, hb1.eventually hYq, hqb, hW.mem_nhds ht₀]
        with t h1 h2 h3 h4
      have h5 : (turnPoint (c t) * exp ((-(2 * π * θ) : ℝ) * I)).re = b t := by
        rw [turnPoint, mul_assoc, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
          Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, hb]
        congr 2
        ring
      rw [hec t h4, hgb, h1, h5, h2, h3]
      congr 2
      field_simp
      ring
    obtain ⟨q₂, V₂, hV₂, h0V₂, hqV₂, hq₂0, -, hq₂⟩ := exists_contDiffOn_inverse_germ hW hc2 ht₀ hd
    rw [hc0] at h0V₂ hq₂0
    have hcont : Tendsto q₂ (𝓝 0) (𝓝 t₀) :=
      hq₂0 ▸ (hqV₂.contDiffAt (hV₂.mem_nhds h0V₂)).continuousAt.tendsto
    obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff.1 ((hcont.eventually hev).and (hc0 ▸ hq₂))
    refine ⟨ε, hε, fun s hs => ?_⟩
    obtain ⟨h2, h3⟩ := h1 (y := s) (by simpa using hs)
    rw [he', ← h3, ← h2]
    exact ⟨_, ⟨_, rfl⟩, rfl⟩
  · rw [he']
    rintro - ⟨x, hx, rfl⟩
    by_cases hxb : ∃ q : ℝ × ℝ, |q.2| < δ ∧ K.cap.band q = x
    · obtain ⟨q, hq, rfl⟩ := hxb
      obtain ⟨p, hp, hpq⟩ := hρe q (hq.le.trans hδρ) hx
      obtain ⟨k, hk, hAk⟩ := hAk (turnPoint (p, q.2))
      set y := (turnPoint (p, q.2) * exp ((-(2 * π * θ) : ℝ) * I)).re with hy
      have hyδ : |y| < δ₂ := by
        refine (Complex.abs_re_le_norm _).trans_lt ?_
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_turnPoint]
        exact hq.trans_le hδ2
      right
      rw [hpq, hgb, hAk]
      refine hηO (Metric.mem_thickening_iff.2 ⟨(θ + k * (α - θ), 0), ⟨?_, rfl⟩, ?_⟩)
      · exact (convex_uIcc θ α).add_smul_sub_mem left_mem_uIcc right_mem_uIcc hk
      · have h1 := hδY (x := y) (by simpa using hyδ)
        rw [hY0, Real.dist_eq] at h1
        have h2 : |k * (Y y - 2 * π * (α - θ)) / (2 * π)| ≤ η / 2 := by
          rw [abs_div, abs_mul, abs_of_nonneg hk.1, abs_of_pos Real.two_pi_pos,
            div_le_iff₀ Real.two_pi_pos]
          nlinarith [mul_le_of_le_one_left (abs_nonneg (Y y - 2 * π * (α - θ))) hk.2]
        have h3 : p + k * Y y / (2 * π) - (θ + k * (α - θ)) =
            (p - θ) + k * (Y y - 2 * π * (α - θ)) / (2 * π) := by
          field_simp
          ring
        refine max_lt ?_ (by simpa using hq.trans_le hδη)
        rw [Real.dist_eq, h3]
        have h4 : |p - θ| < η / 2 := abs_lt.2 ⟨by linarith [hp.1], by linarith [hp.2]⟩
        linarith [abs_add_le (p - θ) (k * (Y y - 2 * π * (α - θ)) / (2 * π))]
    · left
      have hgx : g x = x := by
        by_cases hxr : x ∈ range K.cap.band
        · obtain ⟨q, rfl⟩ := hxr
          rw [hgb, hr _ (by
            rw [norm_turnPoint]
            exact not_lt.1 fun h1 => hxb ⟨q, h1, rfl⟩), zero_div, add_zero]
        · exact hgout x hxr
      rwa [hgx]

/-- **Straightening a dual circle.** A dual circle is carried to one that crosses the circle of the
cut along a line of the strip, by a diffeomorphism that keeps the cut and is isotopic to the
identity before and after surgery. -/
theorem Dual.exists_isStraight (e : K.Dual) : ∃ (g : F.Diffeo F) (h : K.base.Diffeo K.base)
    (e' : K.Dual), K.Induces K g h ∧ g.IsTrivial ∧
      IsSmoothlyIsotopicToId (𝓡 2) (insert K.base.point K.cap.centres) h ∧
      g '' e.curve.range = e'.curve.range ∧ e'.IsStraight := by
  obtain ⟨x, hx⟩ := e.crossing
  obtain ⟨⟨θ, rfl⟩, hθ⟩ : x ∈ K.curve.range ∩ e.curve.range := hx ▸ rfl
  obtain ⟨g, h, e', h1, h2, h3, h4, h5, -⟩ :=
    e.exists_crossesAt hθ 0 isOpen_univ fun _ _ => mem_univ _
  exact ⟨g, h, e', h1, h2, h3, h4, h5⟩

end Cut

end FurtherProofs.FloerNaturality

end
