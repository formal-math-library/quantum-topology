import Canon.Lemmas.Manifold3.SurgeryTubeChange
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SURG.FramingShift
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Knot.CoreGeneralPosition

/-!
# Rotated tubes

A tube followed by a rotation of the discs through an angle `G a` at the parameter `a`, with
`G (a + 2 π) = G a + 2 π c`, is a tube with the same solid torus.  An ambient diffeomorphism
supported near the knot carries the unit solid torus of the tube twisted `c` times to it as
parametrised, so both have the same surgeries.

## Main definitions

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.discRotation`: the rotation in the
  coordinates of a tube.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_rotatedTube`: the rotated tube and
  its surgeries. -/

open scoped Manifold ContDiff Topology Real

open Set Filter Function Module Manifold3

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open FurtherProofs.DInvariant

/-- The rotation of the discs of `ℝ × ℂ` through the angle `h a * χ (‖w‖ ^ 2)` at `(a, w)`. -/
def discRotation (h χ : ℝ → ℝ) (p : ℝ × ℂ) : ℝ × ℂ :=
  (p.1, Complex.exp (((h p.1 * χ (Complex.normSq p.2) : ℝ) : ℂ) * Complex.I) * p.2)

variable {h h' χ : ℝ → ℝ}

/-- A rotation keeps the distance to the core. -/
theorem normSq_discRotation (p : ℝ × ℂ) :
    Complex.normSq (discRotation h χ p).2 = Complex.normSq p.2 := by
  simp [discRotation, Complex.normSq_eq_norm_sq, Complex.norm_exp]

/-- A rotation keeps the norm in the disc. -/
theorem norm_discRotation (p : ℝ × ℂ) : ‖(discRotation h χ p).2‖ = ‖p.2‖ := by
  simp [discRotation, Complex.norm_exp]

/-- Rotations about one cut-off add. -/
theorem discRotation_discRotation (p : ℝ × ℂ) :
    discRotation h χ (discRotation h' χ p) = discRotation (fun a => h a + h' a) χ p := by
  have hn := normSq_discRotation (h := h') (χ := χ) p
  refine Prod.ext rfl ?_
  show Complex.exp (((h p.1 * χ (Complex.normSq (discRotation h' χ p).2) : ℝ) : ℂ) * Complex.I) *
    (Complex.exp _ * p.2) = _
  rw [hn, ← mul_assoc, ← Complex.exp_add, discRotation]
  congr 2
  push_cast
  ring

/-- The opposite rotation undoes a rotation. -/
theorem discRotation_neg (p : ℝ × ℂ) :
    discRotation h χ (discRotation (fun a => -h a) χ p) = p := by
  rw [discRotation_discRotation]
  simp [discRotation]

/-- A rotation is smooth. -/
theorem contDiff_discRotation (hh : ContDiff ℝ ∞ h) (hχ : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ (discRotation h χ) := by
  refine contDiff_fst.prodMk (ContDiff.mul ?_ contDiff_snd)
  refine (Complex.contDiff_exp.restrict_scalars ℝ (𝕜' := ℂ)).comp
    ((Complex.ofRealCLM.contDiff.comp ((hh.comp contDiff_fst).mul (hχ.comp ?_))).mul contDiff_const)
  simp only [Complex.normSq_apply]
  exact ((Complex.reCLM.contDiff.comp contDiff_snd).mul
    (Complex.reCLM.contDiff.comp contDiff_snd)).add
      ((Complex.imCLM.contDiff.comp contDiff_snd).mul (Complex.imCLM.contDiff.comp contDiff_snd))

/-- The determinant of the derivative of a rotation whose angle is radial in the disc. -/
theorem det_rotationDeriv {E w : ℂ} {L : ℝ × ℂ →L[ℝ] ℝ}
    (hL : L (0, 1) * w.im = L (0, Complex.I) * w.re) :
    LinearMap.det (((ContinuousLinearMap.fst ℝ ℝ ℂ).prod (E • ContinuousLinearMap.snd ℝ ℝ ℂ +
      (E * Complex.I * w) • (Complex.ofRealCLM ∘L L)) : ℝ × ℂ →L[ℝ] ℝ × ℂ) :
        (ℝ × ℂ) →ₗ[ℝ] (ℝ × ℂ)) = Complex.normSq E := by
  rw [Manifold3.det_eq_det_matrix, Matrix.det_fin_three]
  simp [Manifold3.realComplexBasis_repr_zero, Manifold3.realComplexBasis_repr_one,
    Manifold3.realComplexBasis_repr_two, Manifold3.realComplexBasis_zero,
    Manifold3.realComplexBasis_one, Manifold3.realComplexBasis_two, Complex.normSq_apply]
  linear_combination -(E.re * E.re + E.im * E.im) * hL

/-- A rotation preserves the standard orientation. -/
theorem preservesAt_discRotation (hh : ContDiff ℝ ∞ h) (hχ : ContDiff ℝ ∞ χ) (p : ℝ × ℂ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex)
      (discRotation h χ) p := by
  refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
  set n : ℝ := Complex.normSq p.2
  set E : ℂ := Complex.exp (((h p.1 * χ n : ℝ) : ℂ) * Complex.I)
  set L : ℝ × ℂ →L[ℝ] ℝ := (deriv h p.1 * χ n) • ContinuousLinearMap.fst ℝ ℝ ℂ +
    (2 * h p.1 * deriv χ n) • (p.2.re • (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) +
      p.2.im • (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)))
  have hn : HasFDerivAt (fun q : ℝ × ℂ => Complex.normSq q.2)
      ((2 * p.2.re) • (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) +
        (2 * p.2.im) • (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) p := by
    have hre : HasFDerivAt (fun q : ℝ × ℂ => q.2.re)
        (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) p :=
      Complex.reCLM.hasFDerivAt.comp p hasFDerivAt_snd
    have him : HasFDerivAt (fun q : ℝ × ℂ => q.2.im)
        (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) p :=
      Complex.imCLM.hasFDerivAt.comp p hasFDerivAt_snd
    simp only [Complex.normSq_apply]
    refine ((hre.mul hre).add (him.mul him)).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hf : HasFDerivAt (fun q : ℝ × ℂ => h q.1 * χ (Complex.normSq q.2)) L p := by
    refine ((((hh.differentiable (by simp)) p.1).hasDerivAt.hasFDerivAt.comp p hasFDerivAt_fst).mul
      (((hχ.differentiable (by simp)) n).hasDerivAt.hasFDerivAt.comp p hn)).congr_fderiv
        (ContinuousLinearMap.ext fun v => ?_)
    simp [L, n]
    ring
  have hd : HasFDerivAt (discRotation h χ) ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
      (E • ContinuousLinearMap.snd ℝ ℝ ℂ +
        (E * Complex.I * p.2) • (Complex.ofRealCLM ∘L L))) p := by
    have he := ((Complex.ofRealCLM.hasFDerivAt.comp p hf).mul_const Complex.I).cexp
    refine (hasFDerivAt_fst.prodMk (he.mul hasFDerivAt_snd)).congr_fderiv
      (ContinuousLinearMap.ext fun v => Prod.ext rfl ?_)
    simp [E, n]
    ring
  rw [hd.fderiv]
  change 0 < LinearMap.det ((_ : ℝ × ℂ →L[ℝ] ℝ × ℂ) : (ℝ × ℂ) →ₗ[ℝ] (ℝ × ℂ))
  rw [det_rotationDeriv (w := p.2) (by simp [L]; ring)]
  exact Complex.normSq_pos.2 (Complex.exp_ne_zero _)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {K : Knot.Link (𝓡 3) Y 1}

/-- A tube after a rotation with periodic angle depends only on the point of the tube. -/
theorem apply_discRotation_eq (T : Knot.Tube K) (hper : Periodic h (2 * π)) {p q : ℝ × ℂ}
    (e : T 0 p = T 0 q) : T 0 (discRotation h χ p) = T 0 (discRotation h χ q) := by
  obtain ⟨s, w⟩ := p
  obtain ⟨t, w'⟩ := q
  obtain ⟨-, rfl, k, hk⟩ := T.injective e
  refine (T.apply_eq_iff).2 ⟨rfl, ?_, k, hk⟩
  have hs : h s = h t := by
    rw [show s = t + k * (2 * π) by linarith]
    exact hper.int_mul k t
  simp [hs]

variable [T2Space Y] [IsManifold (𝓡 3) ∞ Y] {oY : Manifold.Orientation (𝓡 3) Y}

/-- **The ambient rotation** near the knot with a periodic angle. -/
theorem exists_ambientRotation (T : Knot.Tube K) (hT : T.PreservesOrientation oY)
    (hh : ContDiff ℝ ∞ h) (hper : Periodic h (2 * π)) (hχ : ContDiff ℝ ∞ χ) {R : ℝ}
    (hsupp : ∀ s, R ≤ s → χ s = 0) :
    ∃ Φ : Y ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y, oY.Preserves oY Φ ∧
      ∀ p, Φ (T 0 p) = T 0 (discRotation h χ p) := by
  have hh' : ContDiff ℝ ∞ fun a => -h a := hh.neg
  have hper' : Periodic (fun a => -h a) (2 * π) := fun a => by simp [hper a]
  set f : (ℝ → ℝ) → Y → Y := fun g => Function.extend (T 0) (fun p => T 0 (discRotation g χ p)) id
  have hin : ∀ {g : ℝ → ℝ}, Periodic g (2 * π) → ∀ p, f g (T 0 p) = T 0 (discRotation g χ p) :=
    fun {g} hg p => FactorsThrough.extend_apply (fun a b e => apply_discRotation_eq T hg e) _ p
  have hout : ∀ {g : ℝ → ℝ}, Periodic g (2 * π) →
      ∀ y ∉ T 0 '' (Icc (0 : ℝ) (2 * π) ×ˢ Metric.closedBall (0 : ℂ) (|R| + 1)), f g y = y := by
    intro g hg y hy
    by_cases hr : ∃ p, T 0 p = y
    · obtain ⟨⟨a, w⟩, rfl⟩ := hr
      have hz : χ (Complex.normSq w) = 0 := by
        refine hsupp _ (not_lt.1 fun hlt => hy ?_)
        have hcirc : ∀ b : ℝ, ∃ b' ∈ Icc (0 : ℝ) (2 * π), T 0 (b', w) = T 0 (b, w) := fun b => by
          have hp : Periodic (fun b => T 0 (b, w)) (2 * π) := fun b => T.periodic 0 b w
          obtain ⟨b', hb', e⟩ := hp.exists_mem_Ico₀ Real.two_pi_pos b
          exact ⟨b', Ico_subset_Icc_self hb', e.symm⟩
        obtain ⟨b, hb, e⟩ := hcirc a
        refine ⟨(b, w), ⟨hb, ?_⟩, e⟩
        rw [mem_closedBall_zero_iff]
        rw [Complex.normSq_eq_norm_sq] at hlt
        nlinarith [norm_nonneg w, le_abs_self R]
      rw [hin hg]
      simp [discRotation, hz]
    · exact Function.extend_apply' _ _ _ hr
  have hK : IsClosed (T 0 '' (Icc (0 : ℝ) (2 * π) ×ˢ Metric.closedBall (0 : ℂ) (|R| + 1))) :=
    ((isCompact_Icc.prod (isCompact_closedBall _ _)).image (T.contMDiff_self 0).continuous).isClosed
  have hsm : ∀ {g : ℝ → ℝ}, ContDiff ℝ ∞ g → Periodic g (2 * π) → ∀ y,
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ (f g) y ∧ oY.PreservesAt oY (f g) y := by
    intro g hg hgp y
    by_cases hy : y ∈ range (T 0)
    · obtain ⟨p, rfl⟩ := hy
      have hloc := T.isLocalDiffeomorphAt_self 0 p
      have hrot : ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ (discRotation g χ) :=
        (contDiff_discRotation hg hχ).contMDiff
      have hev : f g =ᶠ[𝓝 (T 0 p)]
          fun y => T 0 (discRotation g χ (hloc.localInverse y)) := by
        filter_upwards [hloc.localInverse.open_source.mem_nhds hloc.localInverse_mem_source]
          with z hz
        conv_lhs => rw [← hloc.localInverse_right_inv hz]
        exact hin hgp _
      have hs : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (f g) (T 0 p) :=
        (((T.contMDiff_self 0).comp hrot).contMDiffAt.comp _
          hloc.localInverse_contMDiffAt).congr_of_eventuallyEq hev
      refine ⟨hs, Manifold.Orientation.PreservesAt.of_comp_right (hT 0 p) ?_
        (hs.mdifferentiableAt (by simp)) ((T.contMDiff_self 0).mdifferentiableAt (by simp))⟩
      rw [show f g ∘ T 0 = T 0 ∘ discRotation g χ from funext fun q => hin hgp q]
      exact Manifold.Orientation.PreservesAt.comp (hT 0 _) (preservesAt_discRotation hg hχ p)
        ((T.contMDiff_self 0).mdifferentiableAt (by simp)) (hrot.mdifferentiableAt (by simp))
    · have hev : f g =ᶠ[𝓝 y] id := by
        filter_upwards [hK.isOpen_compl.mem_nhds fun hm => hy (image_subset_range _ _ hm)]
          with z hz using hout hgp z hz
      exact ⟨contMDiffAt_id.congr_of_eventuallyEq hev,
        (oY.preservesAt_id y).congr_of_eventuallyEq hev.symm⟩
  have hinv : ∀ {g g' : ℝ → ℝ}, Periodic g (2 * π) → Periodic g' (2 * π) →
      (∀ a, g a + g' a = 0) → ∀ y, f g (f g' y) = y := by
    intro g g' hg hg' hadd y
    by_cases hr : y ∈ range (T 0)
    · obtain ⟨p, rfl⟩ := hr
      rw [hin hg', hin hg, discRotation_discRotation]
      simp [discRotation, hadd]
    · have hy : y ∉ T 0 '' (Icc (0 : ℝ) (2 * π) ×ˢ Metric.closedBall (0 : ℂ) (|R| + 1)) :=
        fun hm => hr (image_subset_range _ _ hm)
      rw [hout hg' y hy, hout hg y hy]
  exact ⟨{ toFun := f h, invFun := f fun a => -h a
           left_inv := hinv hper' hper fun a => by simp
           right_inv := hinv hper hper' fun a => by simp
           contMDiff_toFun := fun y => (hsm hh hper y).1
           contMDiff_invFun := fun y => (hsm hh' hper' y).1 },
    fun y => (hsm hh hper y).2, hin hper⟩

/-- **The rotated tube.**  Along a rotation of the discs of a tube through the angle `G`, with
`c` turns round the knot, there is a positive tube with the same solid torus, and its surgery with
an integral coefficient `a` is that of the tube with coefficient `a + c`. -/
theorem exists_rotatedTube (T : Knot.Tube K) (hT : T.PreservesOrientation oY) {G : ℝ → ℝ}
    (hG : ContDiff ℝ ∞ G) {c : ℤ} (hper : ∀ a, G (a + 2 * π) = G a + c * (2 * π)) :
    ∃ T' : Knot.Tube K, T'.PreservesOrientation oY ∧
      (∀ a w, T' 0 (a, w) = T 0 (a, Complex.exp ((G a : ℂ) * Complex.I) * w)) ∧
      T'.closedTube = T.closedTube ∧ T'.boundaryTorus 0 = T.boundaryTorus 0 ∧
      ∀ {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
        [IsManifold (𝓡 3) ∞ M] (oM : Manifold.Orientation (𝓡 3) M) (a : ℤ),
        IsOrientedDehnSurgery oY T' (fun _ => a) (fun _ => 1) oM ↔
          IsOrientedDehnSurgery oY T (fun _ => a + c) (fun _ => 1) oM := by
  set ρ : ℝ × ℂ → ℝ × ℂ := discRotation G (fun _ => 1)
  have h1 : ContDiff ℝ ∞ fun _ : ℝ => (1 : ℝ) := contDiff_const
  have hρ : ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ ρ := (contDiff_discRotation hG h1).contMDiff
  have hexp : ∀ (a : ℝ) (k : ℤ), Complex.exp ((G (a + k * (2 * π)) : ℂ) * Complex.I) =
      Complex.exp ((G a : ℂ) * Complex.I) := fun a k => by
    have hk : ∀ (k : ℤ) (a : ℝ), G (a + k * (2 * π)) = G a + k * c * (2 * π) := fun k => by
      induction k using Int.induction_on with
      | zero => simp
      | succ i ih =>
        intro a
        rw [show a + ((i : ℤ) + 1 : ℤ) * (2 * π) = a + (i : ℤ) * (2 * π) + 2 * π by
          push_cast; ring, hper, ih]
        push_cast
        ring
      | pred i ih =>
        intro a
        have := hper (a + ((-(i : ℤ) - 1 : ℤ) : ℝ) * (2 * π))
        rw [show a + ((-(i : ℤ) - 1 : ℤ) : ℝ) * (2 * π) + 2 * π = a + (-(i : ℤ) : ℤ) * (2 * π) by
          push_cast; ring, ih] at this
        push_cast at this ⊢
        linarith
    rw [hk k a]
    push_cast
    rw [add_mul, Complex.exp_add,
      show (k : ℂ) * c * (2 * π) * Complex.I = (k * c : ℤ) * (2 * π * Complex.I) by
        push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hval : ∀ a w, ρ (a, w) = (a, Complex.exp ((G a : ℂ) * Complex.I) * w) := fun a w => by
    simp [ρ, discRotation]
  have hdiff : ∀ p, Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ρ p) := fun p =>
    (SurgeryData.bijective_mfderiv_of_preservesAt (preservesAt_discRotation hG h1 p)).1
  let T' : Knot.Tube K :=
    { toFun := fun i p => T i (ρ p)
      contMDiff' := fun i => by
        have h := (T.contMDiff_self i).comp hρ
        rw [← chartedSpaceSelf_prod, modelWithCornersSelf_prod] at h
        exact h
      periodic' := fun i a w => by
        show T i (ρ (a + 2 * π, w)) = T i (ρ (a, w))
        rw [hval, hval, T.periodic]
        have := hexp a 1
        rw [Int.cast_one, one_mul] at this
        rw [this]
      mfderiv_injective' := fun i p => by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        rw [show (fun p => T i (ρ p)) = T i ∘ ρ from rfl,
          mfderiv_comp p ((T.contMDiff_self i).mdifferentiableAt (by simp))
            (hρ.mdifferentiableAt (by simp))]
        exact (T.mfderiv_self_injective i _).comp (hdiff p)
      injective' := fun i j s t w w' e => by
        change T i (ρ (s, w)) = T j (ρ (t, w')) at e
        rw [hval, hval] at e
        obtain ⟨rfl, hw, m, hm⟩ := T.injective e
        refine ⟨rfl, ?_, m, hm⟩
        rw [show s = t + m * (2 * π) by linarith, hexp] at hw
        exact mul_left_cancel₀ (Complex.exp_ne_zero _) hw
      core' := fun i t => by
        show T i (ρ (t, 0)) = K i t
        rw [hval, mul_zero, T.core] }
  have hT'v : ∀ a w, T' 0 (a, w) = T 0 (a, Complex.exp ((G a : ℂ) * Complex.I) * w) :=
    fun a w => congrArg (T 0) (hval a w)
  have hTo : T'.PreservesOrientation oY := fun i x =>
    Manifold.Orientation.PreservesAt.comp (f := ρ) (g := T i) (hT i _)
      (preservesAt_discRotation hG h1 x)
      ((T.contMDiff_self i).mdifferentiableAt (by simp)) (hρ.mdifferentiableAt (by simp))
  have himg : ∀ {A : Set ℂ}, (∀ v v' : ℂ, ‖v‖ = ‖v'‖ → v ∈ A → v' ∈ A) → ∀ i,
      T' i '' (univ ×ˢ A) = T i '' (univ ×ˢ A) := by
    intro A hA i
    ext y
    constructor
    · rintro ⟨⟨a, w⟩, ⟨-, hw⟩, rfl⟩
      exact ⟨ρ (a, w), ⟨mem_univ _, hA _ _ (norm_discRotation _).symm hw⟩, rfl⟩
    · rintro ⟨⟨a, w⟩, ⟨-, hw⟩, rfl⟩
      refine ⟨discRotation (fun b => -G b) (fun _ => 1) (a, w),
        ⟨mem_univ _, hA _ _ (norm_discRotation _).symm hw⟩, ?_⟩
      exact congrArg (T i) (discRotation_neg _)
  refine ⟨T', hTo, hT'v, iUnion_congr fun i => himg (fun v v' e hv => ?_) i,
    himg (fun v v' e hv => ?_) 0, @fun M _ _ _ oM a => ?_⟩
  · rw [mem_closedBall_zero_iff] at hv ⊢
    rwa [← e]
  · rw [mem_sphere_zero_iff_norm] at hv ⊢
    rwa [← e]
  -- the twisted tube is carried to the rotated one near the knot
  set D : ℝ → ℝ := fun a => G a - c * a
  have hD : ContDiff ℝ ∞ D := hG.sub (contDiff_const.mul contDiff_id)
  have hDp : Periodic D (2 * π) := fun a => by
    simp only [D, hper]
    ring
  set ξ : ℝ → ℝ := fun s => 1 - Real.smoothTransition (s - 1)
  have hξ : ContDiff ℝ ∞ ξ :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))
  obtain ⟨Φ, hΦ, hΦT⟩ := exists_ambientRotation T hT hD hDp hξ (R := 2) fun s hs => by
    simp [ξ, Real.smoothTransition.one_of_one_le (show 1 ≤ s - 1 by linarith)]
  have hΦT' : ∀ (i : Fin 1) (b : ℝ) (w : ℂ), ‖w‖ ≤ 1 →
      Φ (T.twist (fun _ => c) i (b, w)) = T' i (b, w) := fun i b w hw => by
    rw [Subsingleton.elim i 0, Knot.Tube.twist_apply, hΦT, hT'v]
    have hn : Complex.normSq (Complex.exp ((c : ℂ) * b * Complex.I) * w) ≤ 1 := by
      rw [map_mul, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
        show (c : ℂ) * b * Complex.I = ((c * b : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
      nlinarith [norm_nonneg w]
    refine congrArg (T 0) (Prod.ext rfl ?_)
    simp only [discRotation, ξ,
      Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 hn), sub_zero, mul_one, D]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have htw : (T.twist fun _ => c).PreservesOrientation oY := fun i =>
    Knot.Tube.twist_preserves _ (hT i)
  rw [← FloerAnalysis.Surgery.isOrientedDehnSurgery_twist_iff]
  refine ⟨fun hs => hs.of_eqOn_closedBall htw Φ hΦ hΦT', fun hs => ?_⟩
  refine hs.of_eqOn_closedBall hTo Φ.symm (hΦ.of_inverse Φ.apply_symm_apply
    (Φ.contMDiff.mdifferentiable (by simp)) (Φ.symm.contMDiff.mdifferentiable (by simp)))
    fun i b w hw => ?_
  rw [← hΦT' i b w hw, Φ.symm_apply_apply]

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
