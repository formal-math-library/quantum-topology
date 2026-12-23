/-
A surface cut along a system of circles as a punctured plane.
-/
import Canon.Bridge.Proofs.Heegaard.AttachingDisc
import Canon.Bridge.Proofs.Manifold.NullDisc
import Canon.Bridge.Proofs.Surface.Genus
import Canon.Lemmas.FloerAnalysis.Diag.ComplexOrientation
import Canon.Lemmas.FloerAnalysis.MOV.PlanePants
import Canon.Lemmas.FloerAnalysis.MOV.Systems
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.InverseFunction

/-!
# A surface cut along a system of circles as a punctured plane

A compact connected Riemann surface of genus `n` without `n` circles forming a system is
diffeomorphic to the plane without `N = 2 n - 1` points of the axis.  Bands about the circles can
be chosen so that, whatever the arrangement of their `2 n` sides at the punctures and infinity,
the diffeomorphism takes the small circles round a puncture to the parallels on the side at that
puncture, and its composite with polar coordinates extends smoothly to the circle itself.

## Main results

* `FloerAnalysis.MOV.exists_isSmoothEnd_of_band`: an end from the side of a band.
* `FloerAnalysis.MOV.exists_bands`: bands about disjoint circles.
* `FloerAnalysis.MOV.exists_planeModel`.
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.MOV

open _root_.FloerAnalysis _root_.FloerAnalysis.MOV

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] {n : ℕ}

variable (X) in
/-- A compact Riemann surface of genus `n` is a closed oriented surface of that genus. -/
theorem exists_closedSurface_diffeomorph (hX : Surface.IsOfType X n 0 0) :
    ∃ T : Canon.ClosedOrientedManifold 2, ∃ _ : X ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯ T.carrier,
      ConnectedSpace T.carrier ∧ Canon.homTwoCard T.carrier = 2 ^ (2 * n) := by
  let c : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
  set ψ := c.toHomeomorph.toOpenPartialHomeomorph with hψd
  have hψ : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ ψ ψ.source := c.contDiff.contMDiff.contMDiffOn
  have hψ' : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ ψ.symm ψ.target := c.symm.contDiff.contMDiff.contMDiffOn
  have h : ∀ x : X, chartAt ℂ x x ∈ ψ.source := fun _ => mem_univ _
  have : IsManifold (𝓡 2) ∞ (Manifold.ModelChange ψ X h) :=
    Manifold.ModelChange.isManifold 𝓘(ℝ, ℂ) (𝓡 2) hψ hψ' X h
  have : IsManifold (𝓡 2) 1 (Manifold.ModelChange ψ X h) := .of_le (n := ∞) (by simp)
  have : IsManifold 𝓘(ℝ, ℂ) 1 X := .of_le (n := ∞) (by simp)
  obtain ⟨o, -⟩ := Diag.exists_complexPositive_orientation X
  let T : Canon.ClosedOrientedManifold 2 :=
    { carrier := Manifold.ModelChange ψ X h
      orientation := (Manifold.ModelChange.orientation (hψ.of_le (by simp))
        (hψ'.of_le (by simp)) o).toOther }
  let d : X ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯ T.carrier :=
    Manifold.ModelChange.diffeomorph 𝓘(ℝ, ℂ) (𝓡 2) hψ hψ' X h
  have hT : Surface.IsOfType T.carrier n 0 0 := hX.of_homeomorph d.toHomeomorph
  have := hT.connectedSpace
  refine ⟨T, d, inferInstance, ?_⟩
  obtain ⟨m, e, -⟩ := Canon.StandardSurface.exists_diffeomorph_standardSurface T
  rw [Canon.homTwoCard_congr e.toHomeomorph]
  refine (Canon.StandardSurface.homTwoCard_surface m).trans ?_
  have hm : Canon.IsSurfaceOfType m 0 T.carrier :=
    (Canon.StandardSurface.isSurfaceOfType m).of_homeomorph e.toHomeomorph.symm
  obtain ⟨x⟩ : Nonempty T.carrier := ConnectedSpace.toNonempty
  obtain ⟨a⟩ := hT.isSurfaceOfType_other.firstHomology x
  obtain ⟨b⟩ := hm.firstHomology x
  have := (a.symm.trans b).toIntLinearEquiv.finrank_eq
  simp only [Module.finrank_fin_fun] at this
  congr 1
  omega

/-- Polar coordinates about the circle followed by a band are an end of a plane model. -/
theorem contMDiffAt_bandPolar {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {e : ℝ × ℝ → M} (he : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ e)
    (hinj : ∀ q, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) e q))
    (hper : ∀ t s, e (t + 1, s) = e (t, s)) {σ : ℤ} (hσ : σ * σ = 1) {s : ℝ} (hs : s * s = 1)
    {ζ : ℂ} (hζ : ζ ≠ 0) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
        (fun z : ℂ => e (σ * (Complex.arg z / (2 * π)), s * (‖z‖ - 1))) ζ ∧
      Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
        (fun z : ℂ => e (σ * (Complex.arg z / (2 * π)), s * (‖z‖ - 1))) ζ) := by
  set θ : ℂ → ℝ := fun z => Complex.arg (z / ζ) + Complex.arg ζ with hθ
  set T : ℂ → ℝ × ℝ := fun z => (σ * (θ z / (2 * π)), s * (‖z‖ - 1)) with hT
  set L : ℝ × ℝ → ℂ := fun q =>
    ((1 + s * q.2 : ℝ) : ℂ) * Complex.exp ((2 * π * σ * q.1 : ℝ) * Complex.I) with hL
  have hlog : ContDiffAt ℝ ∞ (fun z : ℂ => (Complex.log (z / ζ)).im) ζ := by
    refine Complex.imCLM.contDiff.contDiffAt.comp ζ (f := fun z : ℂ => Complex.log (z / ζ)) ?_
    exact ((Complex.contDiffAt_log (by simp [div_self hζ])).restrict_scalars ℝ).comp ζ
      (contDiffAt_id.div_const ζ)
  have hθd : ContDiffAt ℝ ∞ θ ζ := by
    simp only [Complex.log_im] at hlog
    exact hlog.add contDiffAt_const
  have hTd : ContDiffAt ℝ ∞ T ζ :=
    (contDiffAt_const.mul (hθd.div_const _)).prodMk
      (contDiffAt_const.mul ((contDiffAt_norm ℝ hζ).sub contDiffAt_const))
  have hexp : ∀ z : ℂ, z ≠ 0 → Complex.exp ((θ z : ℂ) * Complex.I) = z / (‖z‖ : ℂ) := by
    intro z hz
    rw [hθ, Complex.ofReal_add, add_mul, Complex.exp_add]
    have h1 := Complex.norm_mul_exp_arg_mul_I (z / ζ)
    have h2 := Complex.norm_mul_exp_arg_mul_I ζ
    have hn : (‖ζ‖ : ℂ) ≠ 0 := by simpa using hζ
    have hn' : (‖z / ζ‖ : ℂ) ≠ 0 := by simpa using div_ne_zero hz hζ
    have hn'' : (‖z‖ : ℂ) = (‖z / ζ‖ : ℂ) * (‖ζ‖ : ℂ) := by
      rw [← Complex.ofReal_mul, ← norm_mul, div_mul_cancel₀ z hζ]
    rw [hn'', eq_div_iff (mul_ne_zero hn' hn)]
    calc _ = ((‖z / ζ‖ : ℂ) * Complex.exp ((Complex.arg (z / ζ) : ℂ) * Complex.I)) *
          ((‖ζ‖ : ℂ) * Complex.exp ((Complex.arg ζ : ℂ) * Complex.I)) := by ring
      _ = z := by rw [h1, h2, div_mul_cancel₀ z hζ]
  have hLT : L ∘ T =ᶠ[𝓝 ζ] id := by
    filter_upwards [isOpen_ne.mem_nhds hζ] with z hz
    have e1 : (2 * π * σ * (σ * (θ z / (2 * π))) : ℝ) = θ z := by
      have : (σ : ℝ) * σ = 1 := by exact_mod_cast hσ
      calc _ = ((σ : ℝ) * σ) * θ z := by field_simp
        _ = θ z := by rw [this, one_mul]
    have e2 : 1 + s * (s * (‖z‖ - 1)) = ‖z‖ := by rw [← mul_assoc, hs]; ring
    simp only [Function.comp_apply, hL, hT, e1, e2, hexp z hz, id]
    exact mul_div_cancel₀ z (by simpa using hz)
  have hLd : DifferentiableAt ℝ L (T ζ) := by
    refine ContDiffAt.differentiableAt (n := ∞) ?_ (by simp)
    refine (Complex.ofRealCLM.contDiff.comp (contDiff_const.add
      (contDiff_const.mul contDiff_snd))).contDiffAt.mul (ContDiffAt.cexp ?_)
    exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_fst)).mul
      contDiff_const).contDiffAt
  have hTi : Injective (fderiv ℝ T ζ) := by
    have h := hLT.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp ζ hLd (hTd.differentiableAt (by simp)), fderiv_id] at h
    intro u v huv
    have := congrArg (fderiv ℝ L (T ζ)) huv
    have h' := DFunLike.congr_fun h
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.coe_id', id_eq] at h'
    rwa [h', h'] at this
  have heq : (fun z : ℂ => e (σ * (Complex.arg z / (2 * π)), s * (‖z‖ - 1))) =ᶠ[𝓝 ζ] e ∘ T := by
    filter_upwards [isOpen_ne.mem_nhds hζ] with z hz
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1
      ((hexp z hz).trans (eq_div_iff (by simpa using hz) |>.2 ((mul_comm _ _).trans
        (Complex.norm_mul_exp_arg_mul_I z))).symm)
    have hm' : θ z = Complex.arg z + m * (2 * π) := by
      have := congrArg Complex.im hm
      simpa using this
    have hp : Periodic (fun t => e (t, s * (‖z‖ - 1))) 1 := fun t => hper t _
    have key : σ * (θ z / (2 * π)) = σ * (Complex.arg z / (2 * π)) + ((σ * m : ℤ) : ℝ) := by
      rw [hm']
      push_cast
      field_simp
    simp only [Function.comp_apply, hT, key]
    simpa using ((hp.int_mul (σ * m)) _).symm
  have hTm : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) T ζ :=
    hTd.contMDiffAt.mdifferentiableAt (by simp)
  refine ⟨((he (T ζ)).comp ζ hTd.contMDiffAt).congr_of_eventuallyEq heq, ?_⟩
  rw [heq.mfderiv_eq, mfderiv_comp ζ ((he (T ζ)).mdifferentiableAt (by simp)) hTm,
    mfderiv_eq_fderiv]
  exact (hinj (T ζ)).comp hTi

/-- Punctured small discs about a point whose circles go to the parallels on one side of a band
give an end at that point. -/
theorem exists_isSmoothEnd_of_band {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {e : ℝ × ℝ → M} (he : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ e)
    (hinj : ∀ q, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) e q))
    (hper : ∀ t s, e (t + 1, s) = e (t, s))
    (hmod : ∀ t t', e (t, 0) = e (t', 0) → ∃ m : ℤ, t' = t + m)
    {f : ℂ → M} {p : ℂ} {σ : ℤ} (hσ : σ * σ = 1) {s : ℝ} (hs : s * s = 1) {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (hf : ∀ r t : ℝ, 0 < r → r < ρ →
      f (p + (r : ℂ) * Complex.exp ((2 * π * (σ * t) : ℝ) * Complex.I)) = e (t, s * r)) :
    ∃ A, IsSmoothEnd 𝓘(ℝ, ℂ) f p 0 A ρ ∧ A '' sphere 0 1 = range fun t => e (t, 0) := by
  have h2π : (2 * π : ℝ) ≠ 0 := by positivity
  have hσ' : (σ : ℝ) * σ = 1 := by exact_mod_cast hσ
  set A : ℂ → M := fun z => e (σ * (Complex.arg z / (2 * π)), s * (‖z‖ - 1)) with hA
  have hat : ∀ ζ ∈ unitAnnulus ρ, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ A ζ ∧
      Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) A ζ) := fun ζ (hζ : |‖ζ‖ - 1| < ρ) =>
    contMDiffAt_bandPolar he hinj hper hσ hs (norm_pos_iff.1 (by linarith [(abs_lt.1 hζ).1]))
  refine ⟨A, ⟨hρ, hρ1, fun ζ hζ => (hat ζ hζ).1.contMDiffWithinAt,
    fun ζ hζ => (hat ζ hζ).2, ?_, fun ζ hζ h1 => ?_⟩, ?_⟩
  · intro ζ hζ ζ' hζ' he'
    rw [mem_sphere_zero_iff_norm] at hζ hζ'
    simp only [hA, hζ, hζ', sub_self, mul_zero] at he'
    obtain ⟨m, hm⟩ := hmod _ _ he'
    have hm' : Complex.arg ζ' = Complex.arg ζ + ((σ * m : ℤ) : ℝ) * (2 * π) := by
      have := congrArg (fun x : ℝ => (σ : ℝ) * x * (2 * π)) hm
      simp only [mul_add, add_mul, ← mul_assoc, hσ', one_mul] at this
      field_simp at this
      push_cast
      linear_combination this
    have h1 := Complex.norm_mul_exp_arg_mul_I ζ
    have h2 := Complex.norm_mul_exp_arg_mul_I ζ'
    rw [hζ, Complex.ofReal_one, one_mul] at h1
    rw [hζ', Complex.ofReal_one, one_mul, hm'] at h2
    rw [← h1, ← h2, Complex.exp_eq_exp_iff_exists_int]
    exact ⟨-(σ * m), by push_cast; ring⟩
  · have hζ0 : ‖ζ‖ ≠ 0 := by linarith
    have h := hf (‖ζ‖ - 1) (σ * (Complex.arg ζ / (2 * π))) (by linarith)
      (abs_lt.1 (show |‖ζ‖ - 1| < ρ from hζ)).2
    rw [← mul_assoc (σ : ℝ), hσ', one_mul, mul_div_cancel₀ _ h2π] at h
    rw [hA]
    simp only
    rw [← h, radialMap, Complex.real_smul, add_zero]
    refine congrArg (fun x => f (p + x)) ?_
    conv_rhs => arg 2; rw [← Complex.norm_mul_exp_arg_mul_I ζ]
    rw [← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ hζ0]
  · apply Subset.antisymm
    · rintro _ ⟨ζ, hζ, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hζ
      exact ⟨σ * (Complex.arg ζ / (2 * π)), by simp only [hA, hζ, sub_self, mul_zero]⟩
    · rintro _ ⟨t, rfl⟩
      set u : ℝ := 2 * π * (σ * t)
      refine ⟨Circle.exp u, mem_sphere_zero_iff_norm.2 (Circle.norm_coe _), ?_⟩
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp u))
      have key : (σ : ℝ) * (Complex.arg (Circle.exp u) / (2 * π)) = t + ((σ * m : ℤ) : ℝ) := by
        rw [hm]
        push_cast
        field_simp
        simp only [u]
        linear_combination (2 * π * t) * hσ'
      simp only [hA, Circle.norm_coe, sub_self, mul_zero, key]
      have hp : Periodic (fun t => e (t, 0)) 1 := fun t => hper t _
      simpa using (hp.int_mul (σ * m)) t

omit [T2Space X] [CompactSpace X] in
/-- Disjoint circles on a surface are, read in a diffeomorphic closed surface, the cores of
disjoint bands, whose complement is the image of the complement of the circles. -/
theorem exists_bands {T : Canon.ClosedOrientedManifold 2} (d : X ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯ T.carrier)
    {γ : Fin n → Circle → X} (hγ : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (γ i))
    (hdisj : Pairwise fun i l => Disjoint (range (γ i)) (range (γ l))) :
    ∃ b : Fin n → ℝ × ℝ → T.carrier, (∀ i, Canon.IsAnnularBand (𝓡 2) (b i)) ∧
      (Pairwise (Disjoint on fun i => range (b i))) ∧
      (∀ i, range (fun t => d.symm (b i (t, 0))) = range (γ i)) ∧
      Canon.coreCompl b = d '' (⋃ i, range (γ i))ᶜ := by
  have h2π : (2 * π : ℝ) ≠ 0 := by positivity
  let c : Fin n → Canon.SimpleClosedCurve (𝓡 2) T.carrier := fun i =>
    { toFun := fun t => d (γ i (Circle.exp (2 * π * t)))
      contMDiff_toFun := d.contMDiff.comp ((hγ i).contMDiff.comp
        (contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff))
      periodic := fun t => by simp [mul_add, Circle.exp_add]
      injective_mod := fun s t h => by
        obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1
          ((hγ i).isEmbedding.injective (d.injective h))
        exact ⟨-m, mul_left_cancel₀ h2π (by push_cast; linarith)⟩
      immersion := fun t h => by
        set q : ℝ → Circle := fun t => Circle.exp (2 * π * t)
        have hq := Manifold.isLocalDiffeomorph_circleExp_mul (n := ∞) h2π t
        have hq' : Bijective (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) q t) := hq.bijective_mfderiv (by simp)
        have hγd : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (γ i) (q t) :=
          (hγ i).contMDiff.mdifferentiableAt (by simp)
        have hdd : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) d (γ i (q t)) :=
          d.mdifferentiable (by simp) _
        rw [show (fun t => d (γ i (Circle.exp (2 * π * t)))) = d ∘ (γ i ∘ q) from rfl,
          mfderiv_comp t hdd (hγd.comp t (hq.mdifferentiableAt (by simp))),
          mfderiv_comp t hγd (hq.mdifferentiableAt (by simp))] at h
        have hinj : Injective ((mfderiv 𝓘(ℝ, ℂ) (𝓡 2) d (γ i (q t))).comp
            ((mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (γ i) (q t)).comp (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) q t))) :=
          ((d.isLocalDiffeomorph _).bijective_mfderiv (by simp)).1.comp
            (((hγ i).isImmersion.injective_mfderiv (by simp) _).comp hq'.1)
        exact one_ne_zero (α := ℝ) (hinj (h.trans (map_zero _).symm)) }
  have hcrange : ∀ i, (c i).range = d '' range (γ i) := fun i => by
    rw [Canon.SimpleClosedCurve.range, ← range_comp]
    refine (?_ : Function.Surjective fun t : ℝ => Circle.exp (2 * π * t)).range_comp (d ∘ γ i)
    intro u
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    exact ⟨s / (2 * π), congrArg Circle.exp (mul_div_cancel₀ _ h2π)⟩
  have hdis : Pairwise fun i l => Disjoint (c i).range (c l).range := fun i l hil => by
    simp only [hcrange]
    exact disjoint_image_of_injective d.injective (hdisj hil)
  obtain ⟨O, hO, hOd⟩ := Canon.exists_pairwise_disjoint_open
    (fun i => (c i).isCompact_range) hdis
  choose b hb hcore hbO using fun i =>
    (c i).exists_band_subset T.orientation (hO i).1 (hO i).2
  have hbd : Pairwise (Disjoint on fun i => range (b i)) := fun i l hil =>
    (hOd hil).mono (hbO i) (hbO l)
  have hcompl : Canon.coreCompl b = d '' (⋃ i, range (γ i))ᶜ := by
    ext x
    obtain ⟨x, rfl⟩ : ∃ y, d y = x := ⟨_, d.apply_symm_apply x⟩
    simp only [Canon.coreCompl, mem_ofPred_eq]
    rw [Injective.mem_set_image (f := ⇑d) d.injective, mem_compl_iff, mem_iUnion, not_exists]
    refine ⟨fun h i hx => ?_, fun h i t ht => h i ?_⟩
    · have : d x ∈ (c i).range := by rw [hcrange]; exact mem_image_of_mem d hx
      obtain ⟨t, ht⟩ := this
      exact h i t ((hcore i t).trans ht)
    · have : d x ∈ (c i).range := ⟨t, (hcore i t).symm.trans ht⟩
      rwa [hcrange, Injective.mem_set_image (f := ⇑d) d.injective] at this
  refine ⟨b, hb, hbd, fun i => ?_, hcompl⟩
  rw [show (fun t => d.symm (b i (t, 0))) = d.symm ∘ c i from funext fun t => by
    simp [hcore], range_comp]
  change d.symm '' (c i).range = _
  rw [hcrange, ← image_comp]
  simp

/-- A compact connected Riemann surface cut along a system of circles is the plane without the
first points of the axis, and the sides of bands about the circles can be put at the punctures
and infinity in any arrangement. -/
theorem exists_planeModel {avoid : Set X} {γ : Fin n → Circle → X}
    (hX : Surface.IsOfType X n 0 0) (hγ : IsSystem avoid γ) :
    ∃ e : Fin n → ℝ × ℝ → X,
      (∀ i, Continuous (e i) ∧ IsOpenMap (e i) ∧ range (fun t => e i (t, 0)) = range (γ i)) ∧
      (∀ i t r, r ≠ 0 → ∀ l, e i (t, r) ∉ range (γ l)) ∧
      ∀ {N : ℕ} (E : Fin n × Bool ≃ Option (Fin N)),
        ∃ (f : ℂ → X) (g : X → ℂ) (δ : ℝ),
          ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f (range fun l : Fin N => ((l : ℕ) : ℂ))ᶜ ∧
          ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g (⋃ i, range (γ i))ᶜ ∧
          InvOn g f (range fun l : Fin N => ((l : ℕ) : ℂ))ᶜ (⋃ i, range (γ i))ᶜ ∧
          MapsTo f (range fun l : Fin N => ((l : ℕ) : ℂ))ᶜ (⋃ i, range (γ i))ᶜ ∧
          MapsTo g (⋃ i, range (γ i))ᶜ (range fun l : Fin N => ((l : ℕ) : ℂ))ᶜ ∧
          0 < δ ∧ δ ≤ 1 ∧
          (∀ i b (l : Fin N), E (i, b) = some l →
            (∀ t r, 0 < r → r < δ →
              e i (t, bif b then r else -r) ∈ f '' {z | ‖z - ((l : ℕ) : ℂ)‖ = r}) ∧
            ∃ A, IsSmoothEnd 𝓘(ℝ, ℂ) f ((l : ℕ) : ℂ) 0 A δ ∧ A '' sphere 0 1 = range (γ i)) ∧
          ∀ i b, E (i, b) = none → ∀ t r, 0 < r → r < δ →
            e i (t, bif b then r else -r) ∈ f '' {z | ‖z‖ = r⁻¹} := by
  classical
  obtain ⟨T, d, hconn, hcard⟩ := exists_closedSurface_diffeomorph X hX
  have h2π : (2 * π : ℝ) ≠ 0 := by positivity
  obtain ⟨b, hb, hbd, hc', hcompl⟩ := exists_bands d hγ.isSmoothEmbedding hγ.disjoint
  have hconnc : IsConnected (Canon.coreCompl b) := by
    refine ⟨?_, hcompl ▸ hγ.isPreconnected_compl.image _ d.continuous.continuousOn⟩
    by_cases hn : Nonempty (Fin n)
    · exact ⟨_, Canon.apply_mem_coreCompl hb hbd hn.some (q := (0, 1)) one_ne_zero⟩
    · obtain ⟨x⟩ : Nonempty T.carrier := ConnectedSpace.toNonempty
      exact ⟨x, fun i => absurd ⟨i⟩ hn⟩
  refine ⟨fun i => d.symm ∘ b i, fun i => ⟨d.symm.continuous.comp (hb i).contMDiff.continuous,
    d.toHomeomorph.symm.isOpenMap.comp (Manifold.isOpenMap_of_bijective_mfderiv
      ((hb i).contMDiff.of_le (by simp)) (hb i).bijective_mfderiv), hc' i⟩, ?_, ?_⟩
  · intro i t r hr l hl
    have : b i (t, r) ∈ d '' range (γ l) := ⟨_, hl, d.apply_symm_apply _⟩
    have hmem := Canon.apply_mem_coreCompl hb hbd i (q := (t, r)) hr
    rw [hcompl] at hmem
    obtain ⟨x, hx, hxe⟩ := hmem
    obtain ⟨y, hy, hye⟩ := this
    exact hx (mem_iUnion.2 ⟨l, d.injective (hxe.trans hye.symm) ▸ hy⟩)
  intro N E
  obtain ⟨M, hM⟩ := Canon.exists_planarModel hb hbd hconnc hcard E
  have hP : Canon.AxisPunctures.complement N = (range fun l : Fin N => ((l : ℕ) : ℂ))ᶜ := by
    ext z; simp [Canon.AxisPunctures.complement, eq_comm]
  have hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (d.symm ∘ M.toFun)
      (range fun l : Fin N => ((l : ℕ) : ℂ))ᶜ :=
    hP ▸ d.symm.contMDiff.comp_contMDiffOn M.contMDiffOn_toFun
  have hcs : ∀ y ∈ (⋃ i, range (γ i))ᶜ, d y ∈ Canon.coreCompl b := fun y hy =>
    hcompl ▸ mem_image_of_mem d hy
  have hg : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (M.invFun ∘ d) (⋃ i, range (γ i))ᶜ :=
    M.contMDiffOn_invFun.comp d.contMDiff.contMDiffOn hcs
  have hinv : InvOn (M.invFun ∘ d) (d.symm ∘ M.toFun)
      (range fun l : Fin N => ((l : ℕ) : ℂ))ᶜ (⋃ i, range (γ i))ᶜ := by
    refine ⟨fun z hz => ?_, fun y hy => ?_⟩
    · simp [M.leftInvOn (hP.symm ▸ hz)]
    · simp [M.rightInvOn (hcs y hy)]
  have hmap : MapsTo (d.symm ∘ M.toFun) (range fun l : Fin N => ((l : ℕ) : ℂ))ᶜ
      (⋃ i, range (γ i))ᶜ := fun z hz => by
    have := M.mapsTo_toFun (hP.symm ▸ hz)
    rw [hcompl] at this
    obtain ⟨y, hy, hye⟩ := this
    simpa [← hye] using hy
  have hrad : M.radius ≤ 1 / 4 := by
    have h := M.radius_le
    have := M.radius_pos
    have : (0 : ℝ) ≤ N := N.cast_nonneg
    nlinarith
  have hside : ∀ b' r, (bif b' then r else -r : ℝ) = Canon.coreSide b' * r := fun b' r => by
    cases b' <;> simp [Canon.coreSide]
  refine ⟨d.symm ∘ M.toFun, M.invFun ∘ d, M.radius, hf, hg, hinv, hmap,
    fun y hy => hP ▸ M.mapsTo_invFun (hcs y hy), M.radius_pos, by linarith, ?_, ?_⟩
  swap
  · intro i b' hE t r hr hrd
    refine ⟨Canon.AxisPunctures.endPoint (M.endEquiv (i, b')) r
      ((M.sign (i, b') : ℤ) * t), ?_, ?_⟩
    · rw [hM, hE, mem_ofPred_eq, Canon.AxisPunctures.endPoint, norm_mul,
        Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
    · simp [M.toFun_endPoint _ _ _ hr hrd, hside]
  intro i b' l hE
  refine ⟨fun t r hr hrd => ⟨Canon.AxisPunctures.endPoint (M.endEquiv (i, b')) r
    ((M.sign (i, b') : ℤ) * t), ?_, ?_⟩, ?_⟩
  · rw [hM, hE, mem_ofPred_eq, Canon.AxisPunctures.endPoint, add_sub_cancel_left, norm_mul,
      Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
  · simp [M.toFun_endPoint _ _ _ hr hrd, hside]
  have hσ : (M.sign (i, b') : ℤ) * (M.sign (i, b') : ℤ) = 1 := by
    rcases Int.units_eq_one_or (M.sign (i, b')) with h | h <;> simp [h]
  have hinj : ∀ q, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (d.symm ∘ b i) q) := fun q => by
    rw [mfderiv_comp q (d.symm.mdifferentiable (by simp) _)
      ((hb i).contMDiff.mdifferentiableAt (by simp))]
    exact ((d.symm.isLocalDiffeomorph _).bijective_mfderiv (by simp)).1.comp
      ((hb i).bijective_mfderiv q).1
  obtain ⟨A, hA, hAr⟩ := exists_isSmoothEnd_of_band (f := d.symm ∘ M.toFun)
    (p := ((l : ℕ) : ℂ)) (d.symm.contMDiff.comp (hb i).contMDiff) hinj
    (fun t s => congrArg d.symm ((hb i).periodic t s))
    (fun t t' h => ((hb i).injective_mod _ _ (d.symm.injective h)).2) hσ
    (Canon.coreSide_mul_self b') M.radius_pos (by linarith) fun r t hr hrρ => by
      have h := M.toFun_endPoint (i, b') r t hr hrρ
      simp only [comp_apply, ← h, hM, hE, Canon.AxisPunctures.endPoint]
  exact ⟨A, hA, hAr.trans (hc' i)⟩

end FurtherProofs.RationalSurgery.FloerAnalysis.MOV
