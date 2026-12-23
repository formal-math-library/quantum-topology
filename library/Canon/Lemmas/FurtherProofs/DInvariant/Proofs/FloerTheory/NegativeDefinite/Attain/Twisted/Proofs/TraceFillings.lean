import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Attain.Twisted.TubeRotation
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Cancel.Proofs.Trace.Framing
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Cancel.Proofs.Trace.SaddleFlow
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Frame.Proofs.RootedFillings
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Knot.SatelliteLink.Scale
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Knot.TubeAmbient

/-!
# Fillings on the trace of a twisted tube

Let `T'` be a tube round the new core of a surgery along `T`, whose filling back has the solid
torus of `T` turned through an angle `γ` with `n + 1` turns.  An ambient diffeomorphism fixing the
knot carries `T` turned through `γ a - a` to the low feet of a saddle flow of the trace of `T`
twisted `n` times.  So the filling back followed by it and its crossing are the two fillings of
`T'` over the trace.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_turnedTube`: the diffeomorphism and
  the turned tube.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_traceFillings`: the saddle flow and
  the fillings. -/

open scoped Manifold ContDiff Topology Real

open Set Function Metric AlgebraicTopology

open Canon.BorromeanTubes (squeeze)

open FurtherProofs.DInvariant.FloerAnalysis (planeIso)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open _root_.FloerTheory.NegativeDefinite

open FurtherProofs.DInvariant

/-- The squeeze to the unit disc is the radial shrinking with parameter one. -/
theorem squeeze_one_eq_radialShrink (w : ℂ) : squeeze 1 w = Knot.radialShrink 1 w := by
  rw [BordismPresentation.Signature.squeeze_one, Knot.radialShrink,
    BordismPresentation.Signature.squeezeScale, one_mul, Complex.normSq_eq_norm_sq]

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {oM : Manifold.Orientation (𝓡 3) M} {K : Knot.Link (𝓡 3) M 1} {T : Knot.Tube K}

/-- **The turned tube.**  A diffeomorphism fixing the knot carries the tube turned through an angle
with `n` turns to a tube that, over the unit disc, is the tube twisted `n` times with its discs
squeezed and scaled by `ε`. -/
theorem exists_turnedTube (hT : T.PreservesOrientation oM) {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G)
    {n : ℤ} (hper : ∀ a, G (a + 2 * π) = G a + n * (2 * π)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Ξ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M) (T' : Knot.Tube K), oM.Preserves oM Ξ ∧
      (∀ t, Ξ (K 0 t) = K 0 t) ∧ T'.PreservesOrientation oM ∧
      (∀ a w, T' 0 (a, w) = Ξ (T 0 (a, Complex.exp ((G a : ℂ) * Complex.I) * w))) ∧
      ∀ (a : ℝ) (w : ℂ), ‖w‖ ≤ 1 →
        T' 0 (a, w) = Trace.twist T n 0 (a, ε • squeeze 1 w) := by
  set σ := Real.smoothTransition
  -- the angle goes to that of the twist
  set θ : ℝ → ℝ → ℝ := fun u t => (1 - σ u) * G t + σ u * (n * Trace.lateAngle t)
  have hθ : ContDiff ℝ ∞ fun x : ℝ × ℝ => θ x.1 x.2 :=
    ((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).mul
      (hG.comp contDiff_snd)).add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
        (contDiff_const.mul (Trace.contDiff_lateAngle.comp contDiff_snd)))
  set a₁ : ℝ → ℝ → ℂ := fun u t => Complex.exp ((θ u t : ℂ) * Complex.I)
  have ha : ContDiff ℝ ∞ fun x : ℝ × ℝ => a₁ x.1 x.2 :=
    ((Complex.ofRealCLM.contDiff.comp hθ).mul contDiff_const).cexp
  have hθp : ∀ u t, θ u (t + 2 * π) = θ u t + n * (2 * π) := fun u t => by
    simp only [θ, hper, Trace.lateAngle_add_two_pi]
    ring
  have hap : ∀ u t, a₁ u (t + 2 * π) = a₁ u t := fun u t =>
    Complex.exp_eq_exp_iff_exists_int.2 ⟨n, by rw [hθp]; push_cast; ring⟩
  have hturn : Knot.IsCoreFamily fun u p =>
      (p.1, (p.2.re : ℂ) * a₁ u p.1 + (p.2.im : ℂ) * (Complex.I * a₁ u p.1)) :=
    Knot.isCoreFamily_of_frame (b := fun u t => Complex.I * a₁ u t) ha (contDiff_const.mul ha) hap
      (fun u t => by rw [hap]) fun u t => by
        rw [show (starRingEnd ℂ) (a₁ u t) * (Complex.I * a₁ u t) =
          Complex.I * ((starRingEnd ℂ) (a₁ u t) * a₁ u t) by ring,
          ← Complex.normSq_eq_conj_mul_self]
        simp [a₁, Complex.normSq_eq_norm_sq, Complex.norm_exp]
  have hval : ∀ u (p : ℝ × ℂ), (p.1, (p.2.re : ℂ) * a₁ u p.1 +
      (p.2.im : ℂ) * (Complex.I * a₁ u p.1)) = (p.1, a₁ u p.1 * p.2) := fun u p => by
    refine Prod.ext rfl ?_
    conv_rhs => rw [← Complex.re_add_im p.2]
    ring
  set Tn := Trace.twist T n
  obtain ⟨Ξ₁, ho₁, h₁⟩ := T.exists_diffeomorph_of_isCoreFamily fun _ : Fin 1 => hturn
  obtain ⟨Ξ₂, ho₂, h₂⟩ := Tn.exists_diffeomorph_of_isCoreFamily fun _ : Fin 1 =>
    Knot.isCoreFamily_radialShrink zero_le_one
  obtain ⟨Ξ₃, ho₃, h₃⟩ := Tn.exists_diffeomorph_of_isCoreFamily fun _ : Fin 1 =>
    Knot.isCoreFamily_expScale (Real.log ε)
  set Ξ := Ξ₁.trans (Ξ₂.trans Ξ₃)
  have hmove : ∀ (a : ℝ) (w : ℂ), ‖w‖ ≤ 1 →
      Ξ (T 0 (a, Complex.exp ((G a : ℂ) * Complex.I) * w)) = Tn 0 (a, ε • squeeze 1 w) := by
    intro a w hw
    have e₁ := h₁ 0 (a, w) hw
    rw [hval, hval] at e₁
    simp only [a₁, θ, σ, Real.smoothTransition.zero, Real.smoothTransition.one, sub_zero, one_mul,
      zero_mul, add_zero, sub_self, zero_add] at e₁
    have e₂ := h₂ 0 (a, w) hw
    simp only [Real.smoothTransition.zero, Real.smoothTransition.one, mul_zero, mul_one,
      Knot.radialShrink_zero_left] at e₂
    have hn : ‖Knot.radialShrink 1 w‖ ≤ 1 := by
      rw [← squeeze_one_eq_radialShrink]
      exact (Canon.BorromeanTubes.norm_squeeze_lt one_pos w).le
    have e₃ := h₃ 0 (a, Knot.radialShrink 1 w) hn
    simp only [mul_zero, Real.exp_zero, Complex.ofReal_one, one_mul, mul_one,
      Real.exp_log hε] at e₃
    show Ξ₃ (Ξ₂ (Ξ₁ _)) = _
    rw [e₁]
    change Ξ₃ (Ξ₂ (Tn 0 (a, w))) = _
    rw [e₂, e₃, squeeze_one_eq_radialShrink, Complex.real_smul]
  obtain ⟨T₂, hT₂, hT₂v, -⟩ := exists_rotatedTube T hT hG hper
  have hΞo : oM.Preserves oM Ξ :=
    (ho₁ oM).diffeomorph_trans ((ho₂ oM).diffeomorph_trans (ho₃ oM))
  have hfix : ∀ t, Ξ (K 0 t) = K 0 t := fun t => by
    have h := hmove t 0 (by simp)
    rwa [mul_zero, T.core, Canon.BorromeanTubes.squeeze_zero, smul_zero, Tn.core] at h
  let T' : Knot.Tube K :=
    { toFun := fun i p => Ξ (T₂ i p)
      contMDiff' := fun i => Ξ.contMDiff.comp (T₂.contMDiff i)
      periodic' := fun i a w => congrArg Ξ (T₂.periodic i a w)
      mfderiv_injective' := fun i p => by
        rw [show (fun q => Ξ (T₂ i q)) = Ξ ∘ T₂ i from rfl,
          mfderiv_comp p (Ξ.mdifferentiable (by simp) _)
            ((T₂.contMDiff i).mdifferentiable (by simp) p)]
        exact (Ξ.mfderivToContinuousLinearEquiv (by simp) _).injective.comp
          (T₂.mfderiv_injective i p)
      injective' := fun i j s t w w' e => T₂.injective (Ξ.injective e)
      core' := fun i t => by
        show Ξ (T₂ i (t, 0)) = K i t
        rw [T₂.core, Subsingleton.elim i 0, hfix] }
  refine ⟨Ξ, T', hΞo, hfix, fun i p => ?_, fun a w => congrArg Ξ (hT₂v a w), fun a w hw => ?_⟩
  · exact Manifold.Orientation.PreservesAt.comp (f := T₂ i) (g := Ξ) (hΞo _) (hT₂ i p)
      (Ξ.mdifferentiable (by simp) _) ((T₂.contMDiff_self i).mdifferentiableAt (by simp))
  · show Ξ (T₂ 0 (a, w)) = _
    rw [hT₂v, hmove a w hw]

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- The exterior of a tube that is, over the unit disc, the twisted tube squeezed and scaled by
`ε` is that of the twisted tube of radius `ε / √2`. -/
theorem exterior_eq_of_squeeze {T' : Knot.Tube K} {n : ℤ} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ (a : ℝ) (w : ℂ), ‖w‖ ≤ 1 → T' 0 (a, w) = Trace.twist T n 0 (a, ε • squeeze 1 w)) :
    T'.exterior = ((Trace.twist T n).scale (ε / √2) (by positivity)).exterior := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine congrArg compl (iUnion_congr fun i => ?_)
  rw [Subsingleton.elim i 0]
  ext y
  simp only [mem_image, mem_prod, mem_univ, true_and, mem_ball_zero_iff]
  constructor
  · rintro ⟨⟨a, w⟩, hw, rfl⟩
    refine ⟨(a, ((√2 : ℝ) : ℂ) * squeeze 1 w), ?_, ?_⟩
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
        squeeze_one_eq_radialShrink]
      have hN := Knot.normSq_radialShrink zero_le_one w
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, one_mul] at hN
      have hw2 : ‖w‖ ^ 2 < 1 := by nlinarith [norm_nonneg w]
      have : ‖Knot.radialShrink 1 w‖ ^ 2 < 1 / 2 := by
        rw [hN, div_lt_iff₀ (by positivity)]
        linarith
      nlinarith [norm_nonneg (Knot.radialShrink 1 w), Real.sqrt_nonneg 2]
    · rw [h a w hw.le, Knot.Tube.scale_apply, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
        div_mul_cancel₀ _ (by positivity)]
  · rintro ⟨⟨a, v⟩, hv, rfl⟩
    set x : ℂ := (√2)⁻¹ • v with hx
    have hv2 : ‖v‖ ^ 2 < 1 := by nlinarith [norm_nonneg v]
    have hx2 : ‖x‖ ^ 2 < 1 / 2 := by
      rw [hx, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, h2]
      linarith
    have hs : 0 < √(1 - ‖x‖ ^ 2) := Real.sqrt_pos.2 (by linarith)
    set w := Knot.radialGrow 1 x with hwd
    have hwn : ‖w‖ ^ 2 = ‖x‖ ^ 2 / (1 - ‖x‖ ^ 2) := by
      rw [hwd, Knot.radialGrow, one_mul, Complex.normSq_eq_norm_sq, norm_smul, mul_pow,
        Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (by linarith), div_eq_inv_mul]
    have hxw : Knot.radialShrink 1 w = x := by
      have hn : 1 + Complex.normSq w = (1 - ‖x‖ ^ 2)⁻¹ := by
        rw [Complex.normSq_eq_norm_sq, hwn]
        field_simp [(show 1 - ‖x‖ ^ 2 ≠ 0 by linarith)]
        ring
      rw [Knot.radialShrink, one_mul, hn, Real.sqrt_inv, inv_inv, hwd, Knot.radialGrow, one_mul,
        Complex.normSq_eq_norm_sq, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    have hw : ‖w‖ < 1 := by
      have : ‖w‖ ^ 2 < 1 := by rw [hwn, div_lt_one (by linarith)]; linarith
      nlinarith [norm_nonneg w]
    refine ⟨(a, w), hw, ?_⟩
    rw [h a w hw.le, Knot.Tube.scale_apply, squeeze_one_eq_radialShrink, hxw, hx, smul_smul,
      ← div_eq_mul_inv, Complex.real_smul]

omit [IsManifold (𝓡 3) ∞ M] in
/-- A framing of the twisted tube at every radius is that of such a tube. -/
theorem apply_longitude_eq_of_squeeze {T' : Knot.Tube K} {n : ℤ} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ (a : ℝ) (w : ℂ), ‖w‖ ≤ 1 → T' 0 (a, w) = Trace.twist T n 0 (a, ε • squeeze 1 w))
    {q : ℚ} (hq : ∀ ρ : ℝ, 0 < ρ → ∀ φ ∈ SingularCochain.oneCocycles ↥K.complement ℚ,
      ∀ (y : ↥K.complement) (l m : Path y y),
        (∀ t : unitInterval, (l t : M) = Trace.twist T n 0 (2 * π * t, (ρ : ℂ))) →
        (∀ t : unitInterval, (m t : M) =
          Trace.twist T n 0 (0, (ρ : ℂ) * Complex.exp (-(2 * π * t) * Complex.I))) →
        φ (SingularSimplex.ofPath l) = q * φ (SingularSimplex.ofPath m)) :
    ∀ g ∈ SingularCochain.oneCocycles ↥T'.exterior ℚ, ∀ (y : ↥T'.exterior) (l m : Path y y),
      (∀ t : unitInterval, (l t : M) = T' 0 (2 * π * t, 1)) →
      (∀ t : unitInterval, (m t : M) = T' 0 (0, Complex.exp (-(2 * π * t) * Complex.I))) →
      g (SingularSimplex.ofPath l) = q * g (SingularSimplex.ofPath m) := by
  have h2 : (0 : ℝ) < √2 := by positivity
  have hcirc : ∀ (a : ℝ) (w : ℂ), ‖w‖ = 1 →
      T' 0 (a, w) = (Trace.twist T n).scale (ε / √2) (by positivity) 0 (a, w) := fun a w hw => by
    rw [h a w hw.le, squeeze_one_eq_radialShrink, Knot.radialShrink, Complex.normSq_eq_norm_sq,
      hw, Knot.Tube.scale_apply, smul_smul, ← div_eq_mul_inv, Complex.real_smul]
    norm_num
  rw [exterior_eq_of_squeeze hε h]
  intro g hg y l m hl hm
  refine Trace.apply_longitude_eq_of_twist (hq _ (div_pos hε h2)) _ hg l m (fun t => ?_) fun t => ?_
  · rw [hl, hcirc _ _ norm_one]
  · rw [hm, hcirc _ _ (by simp [Complex.norm_exp])]

/-- **The saddle flow and the fillings.**  A trace of the tube twisted `n` times has a saddle flow
whose low sphere is that of a turned tube, and a filling back with `n + 1` turns gives fillings of
coefficients zero and one over it, the second the crossing of the first. -/
theorem exists_traceFillings {N N' : BordismB.ClosedOrientedManifold 3} [ConnectedSpace N.carrier]
    [Nonempty N'.carrier]
    {K : Knot.Link (𝓡 3) N.carrier 1} {T : Knot.Tube K} {n : ℤ}
    {ψ : N.carrier → N'.carrier} {V : BordismB N N'} {F : BordismB.AdaptedMorseFunction V} {δ : ℝ}
    {Z : V.carrier → EuclideanSpace ℝ (Fin 4)} {L : ℝ × N.carrier → V.carrier}
    {e : ℂ × ℂ → V.carrier} {r : ℝ}
    (h : Trace.IsTraceFlow ((Trace.twist T n).circleTube 0) ψ V F δ Z L e r)
    (hT : T.PreservesOrientation N.orientation)
    {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold (𝓡 3) ∞ Y] {oY : Manifold.Orientation (𝓡 3) Y} {K' : Knot.Link (𝓡 3) Y 1}
    {T' : Knot.Tube K'}
    (E : FloerAnalysis.Surgery.Filling oY T' 0 1 (-1) 0 N.carrier N.orientation) {γ : ℝ → ℝ}
    (hE : range E.e = (K.complement : Set N.carrier)) (hγ : ContDiff ℝ ∞ γ)
    (hγp : ∀ a, γ (a + 2 * π) = γ a + ((n + 1 : ℤ) : ℝ) * (2 * π))
    (hEh : ∀ a w, E.h (a, w) =
      T 0 (-a, Complex.exp ((γ (-a) : ℂ) * Complex.I) * (starRingEnd ℂ) w)) :
    ∃ (U : Type) (_ : TopologicalSpace U) (_ : T2Space U)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 4)) U) (_ : IsManifold (𝓡 4) ∞ U)
      (_ : Nonempty N.carrier)
      (ι : U → V.carrier) (φ : ℝ → U → U) (X : U → EuclideanSpace ℝ (Fin 4))
      (b : ℂ × ℂ → U) (p : U) (κ : N.carrier → U) (κ' : N'.carrier → U)
      (oU : Manifold.Orientation (𝓡 4) U)
      (C : EuclideanHalfSpace 1 × N.carrier → V.carrier)
      (C' : EuclideanHalfSpace 1 × N'.carrier → V.carrier)
      (_ : IsSaddleFlow V ι φ X b p κ κ' oU C C')
      (Fs : Manifold.FramedSphere.Embedding N.orientation 1 2) (T₁ : Knot.Tube K)
      (F₀ : FloerAnalysis.Surgery.Filling oY T' 0 1 (-1) 0 N.carrier N.orientation)
      (F₁ : FloerAnalysis.Surgery.Filling oY T' 1 1 0 1 N'.carrier N'.orientation),
      IsLowSphere φ κ b Fs ∧ T₁.PreservesOrientation N.orientation ∧
      (∀ (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
        (v : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) (t : ℝ),
        u.1 0 = Real.cos t → u.1 1 = Real.sin t →
          Fs.toFun (u, v) = T₁ 0 (t, ⟨v.1 0, -(v.1 1)⟩)) ∧
      Fs.IsTraceWith N'.orientation V.orientation (Sum.elim V.inEnd V.outEnd)
        (cylinderMap V φ κ κ' b C) (handleMap ι φ κ' b C' ∘ handlePlanes) ∧
      Manifold3.IsOrientedDehnSurgery N.orientation T₁ (fun _ => 0) (fun _ => 1) N'.orientation ∧
      (∀ q : ℚ, (∀ ρ : ℝ, 0 < ρ → ∀ φ ∈ SingularCochain.oneCocycles ↥K.complement ℚ,
        ∀ (y : ↥K.complement) (l m : Path y y),
          (∀ t : unitInterval, (l t : N.carrier) = Trace.twist T n 0 (2 * π * t, (ρ : ℂ))) →
          (∀ t : unitInterval, (m t : N.carrier) =
            Trace.twist T n 0 (0, (ρ : ℂ) * Complex.exp (-(2 * π * t) * Complex.I))) →
          φ (SingularSimplex.ofPath l) = q * φ (SingularSimplex.ofPath m)) →
        ∀ g ∈ SingularCochain.oneCocycles ↥T₁.exterior ℚ, ∀ (y : ↥T₁.exterior) (l m : Path y y),
          (∀ t : unitInterval, (l t : N.carrier) = T₁ 0 (2 * π * t, 1)) →
          (∀ t : unitInterval,
            (m t : N.carrier) = T₁ 0 (0, Complex.exp (-(2 * π * t) * Complex.I))) →
          g (SingularSimplex.ofPath l) = q * g (SingularSimplex.ofPath m)) ∧
      F₀.coreCircle = Canon.coreCircle (lowFoot φ κ b) ∧
      F₁.coreCircle = Canon.coreCircle (highFoot φ κ' b) ∧
      (∀ y, F₁.e y = crossMap φ κ κ' (F₀.e y)) ∧
      crossMap φ κ κ' '' (F₀.coreCircle)ᶜ = F₁.coreCircleᶜ ∧
      ∀ (a : ℝ) (u v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
        planeIso (v : EuclideanSpace ℝ (Fin 2)) = Complex.exp (a * Complex.I) →
        F₁.h (a, planeIso (u : EuclideanSpace ℝ (Fin 2))) =
          crossMap φ κ κ' (Fs.toFun (u, ⟨v, sphere_subset_closedBall v.2⟩)) := by
  have hne : Nonempty N.carrier := ⟨K 0 0⟩
  obtain ⟨U, _, _, _, _, ι, φ, X, b, p, κ, κ', oU, C, C', ε, hS, hε, hfoot⟩ :=
    h.exists_isSaddleFlow
  obtain ⟨Ξ, T₁, hΞ, hfix, hT₁, hT₁v, hT₁d⟩ := exists_turnedTube hT
    (G := fun a => γ a - a) (hγ.sub contDiff_id) (n := n)
    (fun a => by rw [hγp]; push_cast; ring) hε
  set b' : ℂ × ℂ → U := fun z => b (z.1, Canon.Link.discFlip true z.2)
  have hS' : IsSaddleFlow V ι φ X b' p κ κ' oU C C' :=
    { hS with isNarrowBox := isNarrowBox_discFlip hS.isNarrowBox true }
  -- the low sphere
  let B : FloerAnalysis.BasedThreeManifold := { N with basepoint := K 0 0 }
  let Fs : Manifold.FramedSphere.Embedding N.orientation 1 2 :=
    FloerAnalysis.traceSphere (X := B) T₁ hT₁
  have hTS : ∀ (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (v : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) (t : ℝ),
      u.1 0 = Real.cos t → u.1 1 = Real.sin t →
        Fs.toFun (u, v) = T₁ 0 (t, ⟨v.1 0, -(v.1 1)⟩) := fun u v t h0 h1 =>
    FloerAnalysis.traceSphere_apply_of_cos_sin (X := B) T₁ hT₁ u v h0 h1
  have hlow : IsLowSphere φ κ b' Fs := fun u v => by
    obtain ⟨t, ht⟩ := FloerTheory.NegativeDefinite.exists_plane_circle_eq u
    show FloerAnalysis.attach (X := B) T₁ (planeIso (u : EuclideanSpace ℝ (Fin 2)),
      planeIso (v : EuclideanSpace ℝ (Fin 2))) = _
    rw [ht, FloerAnalysis.attach_exp (X := B), show Complex.exp ((t : ℂ) * Complex.I) =
      ((Circle.exp t : Circle) : ℂ) from (Circle.coe_exp t).symm, circleDir_coe_circle]
    have hv : ‖planeIso (v : EuclideanSpace ℝ (Fin 2))‖ ≤ 1 :=
      (LinearIsometryEquiv.norm_map _ _).trans_le (mem_closedBall_zero_iff.1 v.2)
    rw [hT₁d t _ ((Complex.norm_conj _).trans_le hv), lowFoot,
      BordismPresentation.Signature.sideCoord_discFlip, ← lowFoot, hfoot]
    show _ = Trace.twist T n 0 (Complex.arg (Circle.exp t : ℂ), _)
    rw [Knot.Tube.apply_arg_exp]
    simp [Canon.Link.discFlip]
  -- the first filling
  obtain ⟨oU', hU', hUe⟩ := E.orientation
  let F₀ : FloerAnalysis.Surgery.Filling oY T' 0 1 (-1) 0 N.carrier N.orientation :=
    { e := Ξ ∘ E.e
      h := Ξ ∘ E.h
      isOpenEmbedding := Ξ.toHomeomorph.isOpenEmbedding.comp E.isOpenEmbedding
      contMDiff_e := Ξ.contMDiff.comp E.contMDiff_e
      orientation := ⟨oU', hU', fun y => Manifold.Orientation.PreservesAt.comp (hΞ _) (hUe y)
        (Ξ.mdifferentiable (by simp) _) ((E.contMDiff_e y).mdifferentiableAt (by simp))⟩
      contMDiff_h := Ξ.contMDiff.comp E.contMDiff_h
      preserves_h := fun x => Manifold.Orientation.PreservesAt.comp (hΞ _) (E.preserves_h x)
        (Ξ.mdifferentiable (by simp) _) ((E.contMDiff_h x).mdifferentiableAt (by simp))
      cover := by
        rw [range_comp, range_comp, ← image_union, E.cover, image_univ]
        exact eq_univ_of_forall fun y => ⟨_, Ξ.apply_symm_apply y⟩
      det := E.det
      glue := fun y t u θ hy => congrArg Ξ (E.glue y t u θ hy) }
  have hh0 : ∀ t : ℝ, F₀.h (t, 0) = K 0 (-t) := fun t => by
    show Ξ (E.h (t, 0)) = _
    rw [hEh, map_zero, mul_zero, T.core, hfix]
  have hcore : F₀.coreCircle = range (K 0) :=
    Subset.antisymm (range_subset_iff.2 fun t => ⟨-t, (hh0 t).symm⟩)
      (range_subset_iff.2 fun t => ⟨-t, by show F₀.h (-t, 0) = _; rw [hh0, neg_neg]⟩)
  have hrange : range F₀.e = (range (K 0))ᶜ := by
    have hKc : (K.complement : Set N.carrier) = (range (K 0))ᶜ := by
      ext x
      exact ⟨fun hx ⟨t, ht⟩ => (K.mem_complement _).1 hx 0 t ht,
        fun hx => (K.mem_complement _).2 fun k t ht => hx ⟨t, by rwa [← Subsingleton.elim k 0]⟩⟩
    show range (Ξ ∘ E.e) = _
    rw [range_comp, hE, hKc, image_compl_eq (f := ⇑Ξ) Ξ.bijective, ← range_comp]
    exact congrArg (fun s => (range s)ᶜ) (funext hfix)
  have hrule : ∀ (y : K'.complement) (a u b : ℝ),
      (y : Y) = T' 0 (a, Complex.exp ((u : ℂ) + (b : ℂ) * Complex.I)) →
      F₀.e y = T₁ 0 (b, Complex.exp ((u : ℂ) + ((b - a : ℝ) : ℂ) * Complex.I)) := by
    intro y a u b hy
    show Ξ (E.e y) = _
    rw [E.glue y (-b) u a (by rw [hy]; norm_num), hEh, neg_neg, hT₁v, ← Complex.exp_conj,
      ← Complex.exp_add, ← Complex.exp_add]
    congr 4
    simp
    ring
  obtain ⟨F₁, h0, h1, he, him, hmer⟩ :=
    hS'.exists_meridianFilling hlow hTS hT₁ F₀ hcore hrange hrule
  obtain ⟨FN, -⟩ := hS'.exists_crossedFilling hlow hT₁ hTS
  exact ⟨U, _, inferInstance, _, inferInstance, hne, ι, φ, X, b', p, κ, κ', oU, C, C', hS', Fs,
    T₁, F₀, F₁, hlow, hT₁, hTS, hS'.isTraceWith hlow, FN.isOrientedDehnSurgery hT₁,
    fun q hq => apply_longitude_eq_of_squeeze hε hT₁d hq, h0, h1, he, him, hmer⟩

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
