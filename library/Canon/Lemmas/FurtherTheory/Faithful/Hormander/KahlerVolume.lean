import Canon.Lemmas.FurtherTheory.Faithful.Hormander.QuantumDensity

/-!
# The volume of a Kähler metric depends on its two-form alone

A two-form that is positive for two complex structures gives two Kähler metrics with the same
volume: the determinants of their matrices in holomorphic coordinates of the two kinds differ by the
Jacobian determinant of the real change of coordinates. So the smooth measures on the bases of two
positive line bundles with the same curvature can be compared.

## Main results

* `FurtherTheory.Faithful.norm_det_eq_abs_det_mul`: real linear changes of Hermitian forms.
* `FurtherTheory.Faithful.PositiveLine.Density.measure_eq_of_kahlerMatrix`: the same volume.
* `FurtherTheory.Faithful.PositiveLine.Density.measure_eq_withDensity`: measures with factors.
* `FurtherTheory.Faithful.IsPrequantumLine.measure_eq_withDensity`: over the moduli space.
* `FurtherTheory.Faithful.IsPrequantumLine.eventually_measure_le`: in families.
-/

open Filter FlatConnection Matrix MeasureTheory QuantumRep.SUn
open scoped ComplexConjugate ComplexOrder ContDiff Manifold MatrixGroups Topology

noncomputable section

namespace FurtherTheory.Faithful

variable {n m : ℕ}

/-- The real part of the Hermitian product of `ℂ ^ m`, as a real bilinear form. -/
def reProduct (m : ℕ) : LinearMap.BilinForm ℝ (Fin m → ℂ) :=
  LinearMap.mk₂ ℝ (fun u v => (u ⬝ᵥ star v).re)
    (fun u u' v => by rw [add_dotProduct, Complex.add_re])
    (fun c u v => by rw [smul_dotProduct, Complex.smul_re])
    (fun u v v' => by rw [star_add, dotProduct_add, Complex.add_re])
    fun c u v => by rw [star_smul, dotProduct_smul, star_trivial, Complex.smul_re]

theorem nondegenerate_reProduct : (reProduct m).Nondegenerate := by
  have h : ∀ u, reProduct m u u = 0 → u = 0 := fun u hu =>
    dotProduct_self_star_eq_zero.1
      (Complex.ext hu (Complex.nonneg_iff.1 (dotProduct_self_star_nonneg u)).2.symm)
  exact ⟨fun u hu => h u (hu u), fun u hu => h u (hu u)⟩

/-- A real linear map that carries the imaginary part of one sesquilinear form to that of another
changes the determinant of the form by its own determinant. -/
theorem norm_det_eq_abs_det_mul {H H' : Matrix (Fin m) (Fin m) ℂ} (D : (Fin m → ℂ) →ₗ[ℝ] Fin m → ℂ)
    (h : ∀ u v, (H.mulVec u ⬝ᵥ star v).im = (H'.mulVec (D u) ⬝ᵥ star (D v)).im) :
    ‖H.det‖ = |LinearMap.det D| * ‖H'.det‖ := by
  set A : Matrix (Fin m) (Fin m) ℂ → (Fin m → ℂ) →ₗ[ℝ] Fin m → ℂ := fun H =>
    (toLin' (Complex.I • H)).restrictScalars ℝ with hA
  have hdet : ∀ H, LinearMap.det (A H) = ‖H.det‖ ^ 2 := fun H => by
    rw [hA, LinearMap.det_restrictScalars, Algebra.norm_complex_eq, LinearMap.det_toLin']
    simp [Complex.normSq_eq_norm_sq]
  have h1 : (reProduct m).comp (A H) LinearMap.id = (reProduct m).comp (A H' ∘ₗ D) D := by
    refine LinearMap.ext₂ fun u v => ?_
    have h2 : ∀ H u v, reProduct m (A H u) v = -(H.mulVec u ⬝ᵥ star v).im := fun H u v => by
      show ((Complex.I • H).mulVec u ⬝ᵥ star v).re = _
      rw [smul_mulVec, smul_dotProduct]
      simp
    exact (h2 H u v).trans ((congrArg Neg.neg (h u v)).trans (h2 H' _ _).symm)
  set b := Module.finBasis ℝ (Fin m → ℂ)
  have h2 := congrArg (fun B => (LinearMap.BilinForm.toMatrix b B).det) h1
  simp only [LinearMap.BilinForm.toMatrix_comp b b, det_mul, det_transpose, LinearMap.det_toMatrix,
    LinearMap.det_comp, LinearMap.det_id, hdet, mul_one] at h2
  have h3 := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).1
    (nondegenerate_reProduct (m := m))
  have h4 : ‖H.det‖ ^ 2 = (|LinearMap.det D| * ‖H'.det‖) ^ 2 := by
    rw [mul_pow, sq_abs]
    exact mul_right_cancel₀ h3 (by linear_combination h2)
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 h4

/-- The imaginary part of the Hermitian form of the matrix of a two-form of type `(1, 1)`. -/
theorem im_kahlerMatrix {M E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
    [ChartedSpace E M] {Ω : M → E → E → ℝ} {τ : (Fin m → ℂ) → M} {z : Fin m → ℂ}
    {B : (Fin m → ℂ) →L[ℝ] (Fin m → ℂ) →L[ℝ] ℝ}
    (hB : ∀ u v : Fin m → ℂ, Ω (τ z) (mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, E) τ z u)
      (mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, E) τ z v) = B u v)
    (hI : ∀ u v, B (Complex.I • u) (Complex.I • v) = B u v) (u v : Fin m → ℂ) :
    (((kahlerMatrix 𝓘(ℝ, E) Ω τ z)ᵀ).mulVec u ⬝ᵥ star v).im = -(Real.pi * B u v) := by
  have h := congrArg (fun c => ((Real.pi : ℂ) * c).im) (bilin_smul_I_sub_eq_sum hI u v)
  have h1 : ((kahlerMatrix 𝓘(ℝ, E) Ω τ z)ᵀ).mulVec u ⬝ᵥ star v = (Real.pi : ℂ) *
      ∑ d, (∑ b, u b * (B (Pi.single b 1) (Complex.I • Pi.single d 1) -
        Complex.I * B (Pi.single b 1) (Pi.single d 1))) * conj (v d) := by
    simp only [mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul, transpose_apply, kahlerMatrix,
      of_apply, hB, Pi.star_apply, Complex.star_def]
    exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun b _ => by ring
  rw [h1, ← h]
  simp


namespace PositiveLine

variable {M P P' : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [MeasurableSpace M] [BorelSpace M] {L : PositiveLine n m M P}
  {L' : PositiveLine n m M P'}

/-- The charts of two positive line bundles carry a smooth measure to the same measure if its
densities are related by the Jacobian determinant. -/
theorem Density.measure_eq_of_abs_det [CompactSpace M] {ν : L.Density} {ν' : L'.Density}
    (h : ∀ x, ∀ z ∈ ((L.chart x).symm.trans (L'.chart x)).source, Real.exp (ν.log x z) =
      |(fderiv ℝ (L'.chart x ∘ (L.chart x).symm) z).det| *
        Real.exp (ν'.log x (L'.chart x ((L.chart x).symm z)))) : ν.measure = ν'.measure := by
  have hopen : ∀ x, IsOpen ((L.chart x).source ∩ (L'.chart x).source) := fun x =>
    (L.chart x).open_source.inter (L'.chart x).open_source
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover _ hopen fun x _ =>
    Set.mem_iUnion.2 ⟨x, L.mem_source x, L'.mem_source x⟩
  refine Measure.ext_of_biUnion_eq_univ t.countable_toSet (Set.univ_subset_iff.1 ht) fun x _ => ?_
  set T := (L.chart x).symm.trans (L'.chart x) with hT
  ext A hA
  rw [Measure.restrict_apply hA, Measure.restrict_apply hA]
  set B := T.source ∩ (L.chart x).symm ⁻¹' A
  have hB : MeasurableSet B := by
    have h1 : Continuous fun w : T.source => (L.chart x).symm w :=
      continuousOn_iff_continuous_domRestrict.1
        ((L.chart x).continuousOn_symm.mono fun w hw => hw.1)
    convert T.open_source.measurableSet.subtype_image (h1.measurable hA) using 1
    ext w
    simp [B, and_comm]
  have hd : ∀ w ∈ T.source, DifferentiableAt ℝ T w := fun w hw =>
    (((L'.contMDiffOn_chart x).contMDiffAt ((L'.chart x).open_source.mem_nhds hw.2)).comp w
      ((L.contMDiffOn_symm x).contMDiffAt
        ((L.chart x).open_target.mem_nhds hw.1))).contDiffAt.differentiableAt (by simp)
  have hTB : MeasurableSet (T '' B) :=
    hB.image_of_continuousOn_injOn (T.continuousOn.mono Set.inter_subset_left)
      (T.injOn.mono Set.inter_subset_left)
  have h1 : A ∩ ((L.chart x).source ∩ (L'.chart x).source) = (L.chart x).symm '' B := by
    ext p
    constructor
    · rintro ⟨hpA, hpx, hpy⟩
      exact ⟨L.chart x p, ⟨by simpa [T, hpx] using hpy, by
        rwa [Set.mem_preimage, (L.chart x).left_inv hpx]⟩, (L.chart x).left_inv hpx⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨hw.2, (L.chart x).map_target hw.1.1, hw.1.2⟩
  have h2 : (L.chart x).symm '' B = (L'.chart x).symm '' (T '' B) := by
    rw [Set.image_image]
    exact Set.image_congr fun w hw => ((L'.chart x).left_inv hw.1.2).symm
  rw [h1, ν.measure_image_symm x hB fun w hw => hw.1.1, h2,
    ν'.measure_image_symm x hTB (by
      rintro _ ⟨w, hw, rfl⟩
      exact (L'.chart x).map_source hw.1.2),
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hB
      (fun w hw => (hd w hw.1).hasFDerivAt.hasFDerivWithinAt) (T.injOn.mono Set.inter_subset_left)]
  refine setLIntegral_congr_fun hB fun w hw => ?_
  rw [h x w hw.1, ENNReal.ofReal_mul (abs_nonneg _)]
  rfl

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] in
theorem norm_det_levi {x : M} {z : Fin m → ℂ} (hz : z ∈ (L.chart x).target) :
    ‖(levi (L.weight x) z).det‖ = (levi (L.weight x) z).det.re := by
  have h := Complex.pos_iff.1 (L.posDef_levi x z hz).det_pos
  conv_lhs => rw [← Complex.re_add_im (levi (L.weight x) z).det, ← h.2]
  simp [h.1.le]

/-- **The volume of a Kähler metric depends on its two-form alone.** Two positive line bundles with
the same curvature for different complex structures give the same smooth measures. -/
theorem Density.measure_eq_of_kahlerMatrix [CompactSpace M] {ν : L.Density} {ν' : L'.Density}
    {J J' : M → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : M → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hJ : ∀ p u v, Ω p (J p u) (J p v) = Ω p u v) (hJ' : ∀ p u v, Ω p (J' p u) (J' p v) = Ω p u v)
    (hc : ∀ x, IsHolomorphicChart (𝓡 n) J (L.chart x))
    (hc' : ∀ x, IsHolomorphicChart (𝓡 n) J' (L'.chart x))
    (hL : ∀ x, ∀ z ∈ (L.chart x).target,
      levi (L.weight x) z = kahlerMatrix (𝓡 n) (fun p u v => Ω p u v) (L.chart x).symm z)
    (hL' : ∀ x, ∀ z ∈ (L'.chart x).target,
      levi (L'.weight x) z = kahlerMatrix (𝓡 n) (fun p u v => Ω p u v) (L'.chart x).symm z)
    {Φ : M → ℝ} (hν : ∀ x, ∀ z ∈ (L.chart x).target,
      ν.log x z = Real.log (levi (L.weight x) z).det.re + Φ ((L.chart x).symm z))
    (hν' : ∀ x, ∀ z ∈ (L'.chart x).target,
      ν'.log x z = Real.log (levi (L'.weight x) z).det.re + Φ ((L'.chart x).symm z)) :
    ν.measure = ν'.measure := by
  refine Density.measure_eq_of_abs_det fun x z hz => ?_
  have hz' : L'.chart x ((L.chart x).symm z) ∈ (L'.chart x).target := (L'.chart x).map_source hz.2
  have hp : (L'.chart x).symm (L'.chart x ((L.chart x).symm z)) = (L.chart x).symm z :=
    (L'.chart x).left_inv hz.2
  rw [hν x z hz.1, hν' x _ hz', hp, Real.exp_add, Real.exp_add, Real.exp_log (det_levi_pos hz.1),
    Real.exp_log (det_levi_pos hz'), ← mul_assoc, ← norm_det_levi hz.1, ← norm_det_levi hz',
    hL x z hz.1, hL' x _ hz']
  congr 1
  set w := L'.chart x ((L.chart x).symm z)
  set D := fderiv ℝ (L'.chart x ∘ (L.chart x).symm) z
  set A : (Fin m → ℂ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    mfderiv 𝓘(ℝ, Fin m → ℂ) (𝓡 n) (L.chart x).symm z
  set A' : (Fin m → ℂ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    mfderiv 𝓘(ℝ, Fin m → ℂ) (𝓡 n) (L'.chart x).symm w
  have hev : (L.chart x).symm =ᶠ[𝓝 z] (L'.chart x).symm ∘ (L'.chart x ∘ (L.chart x).symm) := by
    filter_upwards [((L.chart x).symm.trans (L'.chart x)).open_source.mem_nhds hz] with y hy
      using ((L'.chart x).left_inv hy.2).symm
  have hd : DifferentiableAt ℝ (L'.chart x ∘ (L.chart x).symm) z :=
    ((hc' x).mdifferentiable.mdifferentiableAt hz.2).comp z
      ((hc x).mdifferentiable.symm.mdifferentiableAt hz.1) |>.differentiableAt
  have hA : ∀ u, A u = A' (D u) := fun u =>
    congrArg (fun T : (Fin m → ℂ) →L[ℝ] EuclideanSpace ℝ (Fin n) => T u) (hev.mfderiv_eq.trans
      (((hc' x).mdifferentiable.symm.mdifferentiableAt hz').hasMFDerivAt.comp z
        hd.hasFDerivAt.hasMFDerivAt).mfderiv)
  have h1 := im_kahlerMatrix (Ω := fun p u v => Ω p u v) (τ := (L.chart x).symm) (z := z)
    (B := (Ω ((L.chart x).symm z)).bilinearComp A A) (fun u v => rfl) fun u v => by
      exact (congrArg₂ (fun a b => Ω ((L.chart x).symm z) a b) ((hc x).rawDeriv_symm_I_smul hz.1 u)
        ((hc x).rawDeriv_symm_I_smul hz.1 v)).trans (hJ _ _ _)
  have h2 := im_kahlerMatrix (Ω := fun p u v => Ω p u v) (τ := (L'.chart x).symm) (z := w)
    (B := (Ω ((L'.chart x).symm w)).bilinearComp A' A') (fun u v => rfl) fun u v => by
      exact (congrArg₂ (fun a b => Ω ((L'.chart x).symm w) a b)
        ((hc' x).rawDeriv_symm_I_smul hz' u) ((hc' x).rawDeriv_symm_I_smul hz' v)).trans (hJ' _ _ _)
  have h3 := norm_det_eq_abs_det_mul D.toLinearMap fun u v => by
    refine (h1 u v).trans (Eq.trans ?_ (h2 (D u) (D v)).symm)
    show -(Real.pi * Ω _ (A u) (A v)) = -(Real.pi * Ω _ (A' (D u)) (A' (D v)))
    rw [hp, hA, hA]
  rwa [det_transpose, det_transpose] at h3

/-- Two positive line bundles with the same curvature for different complex structures: smooth
measures given by functions times the volumes of the Kähler metrics differ by the quotient of the
functions. -/
theorem Density.measure_eq_withDensity [CompactSpace M] {ν : L.Density}
    {ν' : L'.Density} {J J' : M → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : M → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hB : ∀ p, ∃ B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ,
      ∀ u v, Ω p u v = B u v)
    (hJ : ∀ p u v, Ω p (J p u) (J p v) = Ω p u v) (hJ' : ∀ p u v, Ω p (J' p u) (J' p v) = Ω p u v)
    (hc : ∀ x, IsHolomorphicChart (𝓡 n) J (L.chart x))
    (hc' : ∀ x, IsHolomorphicChart (𝓡 n) J' (L'.chart x))
    (hL : ∀ x, ∀ z ∈ (L.chart x).target,
      levi (L.weight x) z = kahlerMatrix (𝓡 n) Ω (L.chart x).symm z)
    (hL' : ∀ x, ∀ z ∈ (L'.chart x).target,
      levi (L'.weight x) z = kahlerMatrix (𝓡 n) Ω (L'.chart x).symm z)
    {Φ Φ' : M → ℝ} (hΦ : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ Φ) (hΦ' : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ Φ')
    (hν : ∀ x, ∀ z ∈ (L.chart x).target,
      ν.log x z = Real.log (levi (L.weight x) z).det.re + Φ ((L.chart x).symm z))
    (hν' : ∀ x, ∀ z ∈ (L'.chart x).target,
      ν'.log x z = Real.log (levi (L'.weight x) z).det.re + Φ' ((L'.chart x).symm z)) :
    ν.measure = ν'.measure.withDensity fun p => ENNReal.ofReal (Real.exp (Φ p - Φ' p)) := by
  choose B hB using hB
  obtain rfl : Ω = fun p u v => B p u v := funext fun p => funext fun u => funext fun v => hB p u v
  obtain ⟨ν'', h1, h2⟩ := ν'.exists_mul (r := fun p => Real.exp (Φ p - Φ' p))
    (Real.contDiff_exp.contMDiff.comp (hΦ.sub hΦ')) fun p => Real.exp_pos _
  rw [← h1]
  refine Density.measure_eq_of_kahlerMatrix hJ hJ' hc hc' hL hL' hν fun x z hz => ?_
  refine (congrFun (h2 x) z).trans ?_
  rw [hν' x z hz, Real.log_exp]
  ring

end PositiveLine

/-- Smooth measures over a prequantised moduli space for two points of Teichmüller space. -/
theorem IsPrequantumLine.measure_eq_withDensity {g r : ℕ} {d : ZMod r} {Q : QuantumModuli g r d}
    {h h' : SurfaceGroupExtension g →* SL(2, ℝ)} {hh : IsTeichmullerPoint h}
    {hh' : IsTeichmullerPoint h'} [T2Space (irreducibleModuli g r d)]
    [CompactSpace (irreducibleModuli g r d)] [MeasurableSpace (irreducibleModuli g r d)]
    [BorelSpace (irreducibleModuli g r d)]
    {L L' : letI := Q.charted
      PositiveLine (moduliDim g r) m (irreducibleModuli g r d) (IrrTotal Q)}
    (hL : IsPrequantumLine Q h hh L) (hL' : IsPrequantumLine Q h' hh' L')
    {Φ Φ' : irreducibleModuli g r d → ℝ} (hΦ : Q.IsSmoothFunction Φ) (hΦ' : Q.IsSmoothFunction Φ')
    {ν : letI := Q.charted; L.Density} {ν' : letI := Q.charted; L'.Density}
    (hν : letI := Q.charted; ∀ x, ∀ z ∈ (L.chart x).target,
      ν.log x z = Real.log (levi (L.weight x) z).det.re + Φ ((L.chart x).symm z))
    (hν' : letI := Q.charted; ∀ x, ∀ z ∈ (L'.chart x).target,
      ν'.log x z = Real.log (levi (L'.weight x) z).det.re + Φ' ((L'.chart x).symm z)) :
    letI := Q.charted
    ν.measure = ν'.measure.withDensity fun p => ENNReal.ofReal (Real.exp (Φ p - Φ' p)) := by
  let := Q.charted
  have := Q.isManifold
  exact PositiveLine.Density.measure_eq_withDensity (Ω := Q.form)
    (fun p => ⟨Q.symplecticForm p, fun u v => rfl⟩) (form_complexStructure Q h hh)
    (form_complexStructure Q h' hh') (PositiveLine.IsLineOf.chart hL)
    (PositiveLine.IsLineOf.chart hL') (fun x z hz => hL.levi_weight hz)
    (fun x z hz => hL'.levi_weight hz) hΦ hΦ' hν hν'

/-- Measures that differ by the exponentials of a continuous family of functions on a compact space
are comparable near any value of the parameter. -/
theorem eventually_measure_le {T M : Type*} [TopologicalSpace T] [TopologicalSpace M]
    [CompactSpace M] [MeasurableSpace M] {μ : T → Measure M} {Φ : T → M → ℝ}
    (hΦ : Continuous fun q : T × M => Φ q.1 q.2)
    (hμ : ∀ t t', μ t = (μ t').withDensity fun p => ENNReal.ofReal (Real.exp (Φ t p - Φ t' p)))
    (t₀ : T) : ∀ᶠ t in 𝓝 t₀, μ t₀ ≤ (Real.exp 1).toNNReal • μ t ∧
      μ t ≤ (Real.exp 1).toNNReal • μ t₀ := by
  have h1 : ∀ᶠ t in 𝓝 t₀, ∀ p ∈ (Set.univ : Set M), |Φ t p - Φ t₀ p| < 1 :=
    isCompact_univ.eventually_forall_of_forall_eventually fun p _ => by
      have h2 : Continuous fun q : T × M => |Φ q.1 q.2 - Φ t₀ q.2| :=
        (hΦ.sub (hΦ.comp (continuous_const.prodMk continuous_snd))).abs
      exact h2.continuousAt.eventually_lt continuousAt_const (by simp)
  have h3 : ∀ t t', (∀ p, Φ t p - Φ t' p ≤ 1) → μ t ≤ (Real.exp 1).toNNReal • μ t' := by
    intro t t' h
    rw [hμ t t']
    exact (withDensity_mono (ae_of_all _ fun p => ENNReal.ofReal_le_ofReal
      (Real.exp_le_exp.2 (h p)))).trans_eq (withDensity_const _)
  filter_upwards [h1] with t ht
  exact ⟨h3 _ _ fun p => neg_sub (Φ t p) (Φ t₀ p) ▸ (neg_le_abs _).trans (ht p trivial).le,
    h3 _ _ fun p => (le_abs_self _).trans (ht p trivial).le⟩

/-- Smooth measures over a prequantised moduli space, with continuous logarithms, for a family of
points of Teichmüller space are comparable near any value of the parameter. -/
theorem IsPrequantumLine.eventually_measure_le {T : Type*} [TopologicalSpace T] {g r : ℕ}
    {d : ZMod r} {Q : QuantumModuli g r d} {h : T → SurfaceGroupExtension g →* SL(2, ℝ)}
    {hh : ∀ t, IsTeichmullerPoint (h t)} [T2Space (irreducibleModuli g r d)]
    [CompactSpace (irreducibleModuli g r d)] [MeasurableSpace (irreducibleModuli g r d)]
    [BorelSpace (irreducibleModuli g r d)] {L : T → letI := Q.charted
      PositiveLine (moduliDim g r) m (irreducibleModuli g r d) (IrrTotal Q)}
    (hL : ∀ t, IsPrequantumLine Q (h t) (hh t) (L t)) {Φ : T → irreducibleModuli g r d → ℝ}
    (hΦ : ∀ t, Q.IsSmoothFunction (Φ t))
    (hc : Continuous fun q : T × irreducibleModuli g r d => Φ q.1 q.2)
    {ν : letI := Q.charted; ∀ t, (L t).Density} (hν : letI := Q.charted
      ∀ t x, ∀ z ∈ ((L t).chart x).target, (ν t).log x z =
        Real.log (levi ((L t).weight x) z).det.re + Φ t (((L t).chart x).symm z)) (t₀ : T) :
    letI := Q.charted
    ∀ᶠ t in 𝓝 t₀, (ν t₀).measure ≤ (Real.exp 1).toNNReal • (ν t).measure ∧
      (ν t).measure ≤ (Real.exp 1).toNNReal • (ν t₀).measure :=
  letI := Q.charted
  FurtherTheory.Faithful.eventually_measure_le hc (fun t t' =>
    (hL t).measure_eq_withDensity (hL t') (hΦ t) (hΦ t') (hν t) (hν t')) t₀

end FurtherTheory.Faithful
