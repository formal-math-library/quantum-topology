/-
Fields along an immersion into the regular part of a bifold pushed forward to one-forms.
-/
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Canon.Lemmas.GaugeAnalysis.WebElliptic.Covariance
import Canon.Lemmas.GaugeAnalysis.WebGradientUnique

/-!
# One-forms dual to fields along an immersed solid torus

Let `q` be an immersion of an open set of `ℝⁿ` into the regular part of an `n`-dimensional bifold,
`v` a direction and `Φ` a smooth skew field along `q` with compact support, depending smoothly on a
parameter.  There is a smooth family of one-forms whose inner products with a test form are the
integrals of `Φ` paired with the test form on the velocity of `q` along `v`.  With `q` a solid
torus and `v` the direction of the loops these are the gradients of cylinder functions.

## Main results

* `GaugeAnalysis.exists_immersionInverse`: the lift of an immersion is a local diffeomorphism.
* `GaugeAnalysis.exists_piecePush`: the one-form of a field supported in one piece.
* `GaugeAnalysis.exists_torusPush`: the one-forms of a field with compact support.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Filter InstantonWeb MeasureTheory

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {S : Set M} {A : BifoldAtlas n I M S}
  {P : BifoldBundle A} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Near each point an immersion into the regular part lifts to a chart by a local
diffeomorphism. -/
theorem exists_immersionInverse (A : BifoldAtlas n I M S) {W : Set (Coord n)} (hW : IsOpen W)
    {q : Coord n → M} (hq : ContMDiffOn 𝓘(ℝ, Coord n) I ∞ q W) {z : Coord n} (hz : z ∈ W)
    (himm : Function.Injective (mfderiv 𝓘(ℝ, Coord n) I q z)) (hreg : q z ∉ S) :
    ∃ (i : A.Index) (τ : M → Coord n) (O : Set (Coord n)) (θ : Coord n → Coord n),
      IsOpen O ∧ z ∈ O ∧ O ⊆ W ∧ ContDiffOn ℝ ∞ (fun r => τ (q r)) O ∧
      (∀ r ∈ O, A.IsRegularPoint i (τ (q r)) ∧ A.chart i (τ (q r)) = q r ∧ θ (τ (q r)) = r ∧
        (fderiv ℝ (fun r => τ (q r)) r).det ≠ 0) ∧
      IsOpen ((fun r => τ (q r)) '' O) ∧ ContDiffOn ℝ ∞ θ ((fun r => τ (q r)) '' O) ∧
      IsOpen (A.chart i '' ((fun r => τ (q r)) '' O)) ∧
      (∀ y ∈ (fun r => τ (q r)) '' O, τ (A.chart i y) = y) ∧
      ContMDiffOn I 𝓘(ℝ, Coord n) ∞ τ (A.chart i '' ((fun r => τ (q r)) '' O)) := by
  obtain ⟨i, x, hx, hix⟩ := exists_isRegularPoint A hreg
  obtain ⟨V, τ, hVo, hxV, hVreg, himo, hτ, hτs⟩ := exists_chartInverse A hx
  set γ : Coord n → Coord n := fun r => τ (q r) with hγ
  set O₁ : Set (Coord n) := W ∩ q ⁻¹' (A.chart i '' V) with hO₁
  have hO₁o : IsOpen O₁ := hq.continuousOn.isOpen_inter_preimage hW himo
  have hzO : z ∈ O₁ := ⟨hz, x, hxV, hix⟩
  have hlift : ∀ r ∈ O₁, γ r ∈ V ∧ A.chart i (γ r) = q r := by
    rintro r ⟨-, y, hy, hyr⟩
    simp only [hγ, ← hyr, hτ y hy]
    exact ⟨hy, trivial⟩
  have hγd : ContDiffOn ℝ ∞ γ O₁ := fun r hr =>
    (contMDiffAt_iff_contDiffAt.1 ((hτs.contMDiffAt (himo.mem_nhds hr.2)).comp r
      ((hq.mono inter_subset_left).contMDiffAt (hO₁o.mem_nhds hr)))).contDiffWithinAt
  have hd := hγd.contDiffAt (hO₁o.mem_nhds hzO)
  have hinj : Function.Injective (fderiv ℝ γ z : Coord n →ₗ[ℝ] Coord n) := by
    have hev : q =ᶠ[𝓝 z] A.chart i ∘ γ :=
      eventually_of_mem (hO₁o.mem_nhds hzO) fun r hr => (hlift r hr).2.symm
    have hγz := hVreg (hlift z hzO).1
    have hc : MDifferentiableAt 𝓘(ℝ, Coord n) I (A.chart i) (γ z) :=
      (A.contMDiffAt_chart i _ hγz.1 hγz.2).mdifferentiableAt (by simp)
    rw [hev.mfderiv_eq, mfderiv_comp z hc (hd.differentiableAt (by simp)).mdifferentiableAt,
      mfderiv_eq_fderiv] at himm
    exact fun a b hab => himm (congrArg (mfderiv 𝓘(ℝ, Coord n) I (A.chart i) (γ z)) hab)
  set D := (LinearEquiv.ofInjectiveEndo _ hinj).toContinuousLinearEquiv
  have hf' : HasFDerivAt γ (D : Coord n →L[ℝ] Coord n) z :=
    (hd.differentiableAt (by simp)).hasFDerivAt
  set Q := hd.toOpenPartialHomeomorph γ hf' (by simp) with hQ
  have hdetc : ContinuousOn (fun r => (fderiv ℝ γ r).det) O₁ := fun r hr =>
    (ContinuousLinearMap.continuous_det.continuousAt.comp
      ((hγd.contDiffAt (hO₁o.mem_nhds hr)).continuousAt_fderiv (by simp))).continuousWithinAt
  set O : Set (Coord n) := Q.source ∩ {r ∈ O₁ | (fderiv ℝ γ r).det ≠ 0}
  have hOo : IsOpen O := Q.open_source.inter (hdetc.isOpen_inter_preimage hO₁o isOpen_ne)
  have himage : IsOpen (γ '' O) := Q.isOpen_image_of_subset_source hOo inter_subset_left
  have hsub : γ '' O ⊆ V := image_subset_iff.2 fun r hr => (hlift r hr.2.1).1
  refine ⟨i, τ, O, Q.symm, hOo,
    ⟨hd.mem_toOpenPartialHomeomorph_source hf' (by simp), hzO, ?_⟩, fun r hr => hr.2.1.1,
    hγd.mono fun r hr => hr.2.1, fun r hr => ⟨hVreg (hlift r hr.2.1).1, (hlift r hr.2.1).2,
      Q.left_inv hr.1, hr.2.2⟩, himage, ?_,
    A.isOpen_image i _ himage fun y hy => (hVreg (hsub hy)).1, fun y hy => hτ y (hsub hy),
    hτs.mono (image_mono hsub)⟩
  · exact fun h0 => LinearMap.det_eq_zero_iff_ker_ne_bot.1 h0 (LinearMap.ker_eq_bot.2 hinj)
  · rintro _ ⟨r, hr, rfl⟩
    refine ContDiffAt.contDiffWithinAt (Q.contDiffAt_symm (Q.map_source hr.1)
      (f₀' := (LinearEquiv.ofInjectiveEndo (fderiv ℝ γ r : Coord n →ₗ[ℝ] Coord n)
        (LinearMap.ker_eq_bot.1 (by_contra fun h =>
          hr.2.2 (LinearMap.det_eq_zero_iff_ker_ne_bot.2 h)))).toContinuousLinearEquiv) ?_ ?_)
    · show HasFDerivAt γ _ (Q.symm (Q r))
      rw [Q.left_inv hr.1]
      exact ((hγd.contDiffAt (hO₁o.mem_nhds hr.2.1)).differentiableAt (by simp)).hasFDerivAt
    · show ContDiffAt ℝ ∞ γ (Q.symm (Q r))
      rw [Q.left_inv hr.1]
      exact hγd.contDiffAt (hO₁o.mem_nhds hr.2.1)

/-- The determinant of endomorphisms of `ℝⁿ` is smooth. -/
theorem contDiff_det_coord : ContDiff ℝ ∞ fun L : Coord n →L[ℝ] Coord n => L.det := by
  have e : (fun L : Coord n →L[ℝ] Coord n => L.det) =
      fun L => (Matrix.of fun i j => L (EuclideanSpace.single j 1) i).det := funext fun L => by
    rw [ContinuousLinearMap.det,
      ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis]
    refine congrArg Matrix.det ?_
    ext i j
    simp [LinearMap.toMatrix_apply]
  rw [e]
  simp only [Matrix.det_apply, Matrix.of_apply]
  exact ContDiff.sum fun σ _ => (contDiff_prod fun i _ =>
    (EuclideanSpace.proj (𝕜 := ℝ) (σ i)).contDiff.comp
      (contDiff_id.clm_apply contDiff_const)).const_smul _

/-- A conjugate of a linear combination of smooth fields is smooth. -/
theorem contDiffOn_conj_sum {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {ι : Type*}
    [Fintype ι] {s : Set Y} {h : Y → End3} {J : ι → Y → ℝ} {f : ι → Y → End3}
    (hh : ContDiffOn ℝ ∞ h s) (hJ : ∀ κ, ContDiffOn ℝ ∞ (J κ) s)
    (hf : ∀ κ, ContDiffOn ℝ ∞ (f κ) s) :
    ContDiffOn ℝ ∞ (fun y => star (h y) * (∑ κ, J κ y • f κ y) * h y) s :=
  (((starL' ℝ : End3 ≃L[ℝ] End3).contDiff.comp_contDiffOn hh).mul
    (ContDiffOn.sum fun κ _ => (hJ κ).smul (hf κ))).mul hh

/-- The contraction of a metric with its inverse. -/
theorem sum_inv_mul_gram {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) (κ ν : Fin n) :
    ∑ μ, G⁻¹ μ ν * G μ κ = if ν = κ then 1 else 0 := by
  have hs : G⁻¹ᵀ = G⁻¹ := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hG.inv.isHermitian
  have h := congrFun (congrFun (Matrix.nonsing_inv_mul G (isUnit_iff_ne_zero.2 hG.det_pos.ne')) ν) κ
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  rw [← h]
  exact Finset.sum_congr rfl fun μ _ => by rw [← congrFun (congrFun hs μ) ν, Matrix.transpose_apply]

/-- The factor by which a field along the map `γ`, with local inverse `θ`, gives the component `μ`
of the dual one-form at the point `y`. -/
def pushCoeff (g : BifoldMetric A) (i₀ : A.Index) (γ θ : Coord n → Coord n) (v : Coord n)
    (μ : Fin n) (y : Coord n) : ℝ :=
  (Real.sqrt (g.gram i₀ y).det)⁻¹ * |(fderiv ℝ γ (θ y)).det|⁻¹ *
    ∑ κ, g.gram i₀ y μ κ * fderiv ℝ γ (θ y) v κ

variable [T2Space M]

omit [T2Space M] [IsManifold I ∞ M] in
/-- The coefficients of the one-form of a field on an immersed piece are smooth. -/
theorem contDiffOn_pushCoeff (g : BifoldMetric A) {i₀ : A.Index} {O : Set (Coord n)}
    {γ θ : Coord n → Coord n} (hO : IsOpen O) (hγ : ContDiffOn ℝ ∞ γ O)
    (hγr : ∀ z ∈ O, A.IsRegularPoint i₀ (γ z) ∧ θ (γ z) = z ∧ (fderiv ℝ γ z).det ≠ 0)
    (himage : IsOpen (γ '' O)) (hθ : ContDiffOn ℝ ∞ θ (γ '' O)) (v : Coord n) (μ : Fin n) :
    ContDiffOn ℝ ∞ (pushCoeff g i₀ γ θ v μ) (γ '' O) := by
  have hθO : MapsTo θ (γ '' O) O := by
    rintro _ ⟨z, hz, rfl⟩
    rw [(hγr z hz).2.1]
    exact hz
  have hdom : γ '' O ⊆ A.domain i₀ := image_subset_iff.2 fun z hz => (hγr z hz).1.1
  have hDγ : ContDiffOn ℝ ∞ (fun y => fderiv ℝ γ (θ y)) (γ '' O) :=
    (hγ.fderiv_of_isOpen hO le_rfl).comp hθ hθO
  refine ContDiffOn.mul (ContDiffOn.mul ?_ ?_) (ContDiffOn.sum fun κ _ =>
    ((g.contDiffOn_gram i₀ μ κ).mono hdom).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) κ).contDiff.comp_contDiffOn
        (hDγ.clm_apply contDiffOn_const)))
  · exact ((contDiffOn_sqrt_det g i₀).mono hdom).inv fun y hy => (sqrt_det_pos g (hdom hy)).ne'
  · intro y hy
    have hne := (hγr _ (hθO hy)).2.2
    have hd : ContDiffAt ℝ ∞ (fun y => (fderiv ℝ γ (θ y)).det) y :=
      contDiff_det_coord.contDiffAt.comp y (hDγ.contDiffAt (himage.mem_nhds hy))
    exact ((hd.abs hne).inv (abs_ne_zero.2 hne)).contDiffWithinAt

omit [IsManifold I ∞ M] in
/-- **The one-forms of a field supported in one piece.** -/
theorem exists_piecePush (g : BifoldMetric A) (P : BifoldBundle A) {i₀ : A.Index}
    {τ : M → Coord n} {O C : Set (Coord n)} {γ θ : Coord n → Coord n} (hO : IsOpen O)
    (hγ : ContDiffOn ℝ ∞ γ O)
    (hγr : ∀ z ∈ O, A.IsRegularPoint i₀ (γ z) ∧ θ (γ z) = z ∧ (fderiv ℝ γ z).det ≠ 0)
    (himage : IsOpen (γ '' O)) (hθ : ContDiffOn ℝ ∞ θ (γ '' O))
    (himo : IsOpen (A.chart i₀ '' (γ '' O))) (hτ : ∀ y ∈ γ '' O, τ (A.chart i₀ y) = y)
    (hτs : ContMDiffOn I 𝓘(ℝ, Coord n) ∞ τ (A.chart i₀ '' (γ '' O)))
    (hC : IsCompact C) (hCO : C ⊆ O) (v : Coord n) {Z : Set X}
    {Φ : X → Coord n → End3}
    (hΦ : ContDiffOn ℝ ∞ (fun p : X × Coord n => Φ p.1 p.2) (Z ×ˢ O))
    (hskew : ∀ s ∈ Z, ∀ z ∈ O, star (Φ s z) = -Φ s z)
    (h0 : ∀ s ∈ Z, ∀ z ∈ O, z ∉ C → Φ s z = 0) :
    ∃ ν : X → FrameOneForm A, (∀ s ∈ Z, P.IsOneForm (ν s)) ∧
      (∀ i μ, ContDiffOn ℝ ∞ (fun p : X × Coord n => ν p.1 i p.2 μ) (Z ×ˢ A.domain i)) ∧
      (∀ s ∈ Z, ∀ (i : A.Index) (K : Set (Coord n)), IsCompact K →
        (∀ x ∈ K, A.IsRegularPoint i x) → InjOn (A.chart i) K → ∀ b, P.IsOneForm b →
          (∀ j y, y ∈ A.domain j → A.chart j y ∉ A.chart i '' K → b j y = 0) →
            ∫ x in K, Perturbation.innerDensity g i (ν s) b x =
              ∫ z in C, ∑ μ, fderiv ℝ γ z v μ * innerEnd (Φ s z) (b i₀ (γ z) μ)) ∧
      ∀ s ∈ Z, (∀ y ∈ γ '' O, ∀ μ, ν s i₀ y μ = pushCoeff g i₀ γ θ v μ y • Φ s (θ y)) ∧
        ∀ j y, y ∈ A.domain j → A.chart j y ∉ A.chart i₀ '' (γ '' C) → ν s j y = 0 := by
  set f : X → Coord n → Fin n → End3 := fun s y μ =>
    pushCoeff g i₀ γ θ v μ y • Φ s (θ y) with hf
  have hθO : MapsTo θ (γ '' O) O := by
    rintro _ ⟨z, hz, rfl⟩
    rw [(hγr z hz).2.1]
    exact hz
  have hVreg : γ '' O ⊆ {r | A.IsRegularPoint i₀ r} := image_subset_iff.2 fun z hz => (hγr z hz).1
  have hdom : γ '' O ⊆ A.domain i₀ := fun y hy => (hVreg hy).1
  have hcoef := contDiffOn_pushCoeff g hO hγ hγr himage hθ v
  have hfs : ∀ μ, ContDiffOn ℝ ∞ (fun p : X × Coord n => f p.1 p.2 μ) (Z ×ˢ (γ '' O)) := fun μ =>
    ((hcoef μ).comp contDiffOn_snd fun p hp => hp.2).smul
      (hΦ.comp (contDiffOn_fst.prodMk (hθ.comp contDiffOn_snd fun p hp => hp.2))
        fun p hp => ⟨hp.1, hθO hp.2⟩)
  have hCc : IsCompact (γ '' C) := hC.image_of_continuousOn (hγ.continuousOn.mono hCO)
  have hex : ∀ s, ∃ ν, s ∈ Z → P.IsOneForm ν ∧ (∀ y ∈ γ '' O, ν i₀ y = f s y) ∧
      ∀ j y, y ∈ A.domain j → A.chart j y ∉ A.chart i₀ '' (γ '' C) → ν j y = 0 := fun s => by
    by_cases hs : s ∈ Z
    · obtain ⟨ν, hν⟩ := exists_oneForm_of_chart P himage hVreg himo hτ hτs (f := f s)
        (fun μ => (hfs μ).comp (contDiffOn_const.prodMk contDiffOn_id) fun y hy => ⟨hs, hy⟩)
        (fun y hy μ => by
          rw [hf]
          dsimp only
          rw [star_smul, star_trivial, hskew s hs _ (hθO hy), smul_neg])
        hCc (image_mono hCO) (fun y hy hyC => funext fun μ => by
          rw [hf]
          dsimp only
          rw [h0 s hs _ (hθO hy) fun h => hyC ?_]
          · exact smul_zero _
          · obtain ⟨z, hz, rfl⟩ := hy
            exact ⟨z, by rwa [(hγr z hz).2.1] at h, rfl⟩)
      exact ⟨ν, fun _ => hν⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose ν hν using hex
  refine ⟨ν, fun s hs => (hν s hs).1, fun j μ => ?_, fun s hs i K hK hKreg hKinj b hb hb0 => ?_,
    fun s hs => ⟨fun y hy μ => congrFun ((hν s hs).2.1 y hy) μ, (hν s hs).2.2⟩⟩
  · rintro ⟨s₀, x⟩ ⟨hs₀, hx⟩
    by_cases hm : A.chart j x ∈ A.chart i₀ '' (γ '' C)
    · obtain ⟨y, hy, hyx⟩ := hm
      have hyV : y ∈ γ '' O := image_mono hCO hy
      obtain ⟨W, ψ, hψ, hxW, hψx, hreg⟩ := exists_lift_regular
        (isRegularPoint_of_chart_eq (hVreg hyV) hx hyx) (hdom hyV) hyx.symm
      obtain ⟨h, hh, he⟩ := P.exists_extension j i₀ W ψ hψ
      set W₁ : Set (Coord n) := W ∩ ψ ⁻¹' (γ '' O) with hW₁
      have hW₁o : IsOpen W₁ := hψ.2.2.2.1.continuousOn.isOpen_inter_preimage hψ.1 himage
      have hxW₁ : x ∈ W₁ := ⟨hxW, show ψ x ∈ γ '' O by rwa [hψx]⟩
      have hψs : ContDiffOn ℝ ∞ ψ W₁ := hψ.2.2.2.1.mono inter_subset_left
      have hhs : ContDiffOn ℝ ∞ h W₁ := hh.mono inter_subset_left
      have hJ : ∀ κ, ContDiffOn ℝ ∞ (fun r => jacobian ψ r κ μ) W₁ := fun κ => by
        simp only [jacobian, Matrix.of_apply]
        exact (EuclideanSpace.proj (𝕜 := ℝ) κ).contDiff.comp_contDiffOn
          ((hψs.fderiv_of_isOpen hW₁o le_rfl).clm_apply contDiffOn_const)
      clear_value f
      have hh2 : ContDiffOn ℝ ∞ (fun p : X × Coord n => h p.2) (Z ×ˢ W₁) :=
        hhs.comp contDiffOn_snd fun p hp => hp.2
      have hJ2 : ∀ κ, ContDiffOn ℝ ∞ (fun p : X × Coord n => jacobian ψ p.2 κ μ) (Z ×ˢ W₁) :=
        fun κ => (hJ κ).comp contDiffOn_snd fun p hp => hp.2
      have hf2 : ∀ κ, ContDiffOn ℝ ∞ (fun p : X × Coord n => f p.1 (ψ p.2) κ) (Z ×ˢ W₁) :=
        fun κ => by
          have hm : ContDiffOn ℝ ∞ (fun p : X × Coord n => (p.1, ψ p.2)) (Z ×ˢ W₁) :=
            contDiffOn_fst.prodMk (hψs.comp contDiffOn_snd fun p hp => hp.2)
          exact (hfs κ).comp hm fun p hp => ⟨hp.1, hp.2.2⟩
      have hF := contDiffOn_conj_sum hh2 hJ2 hf2
      refine ((hF (s₀, x) ⟨hs₀, hxW₁⟩).mono_of_mem_nhdsWithin ?_).congr_of_eventuallyEq
        ?_ ?_
      · exact mem_nhdsWithin.2 ⟨univ ×ˢ W₁, isOpen_univ.prod hW₁o, ⟨mem_univ _, hxW₁⟩,
          fun p hp => ⟨hp.2.1, hp.1.2⟩⟩
      · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
          ((isOpen_univ.prod hW₁o).mem_nhds ⟨mem_univ _, hxW₁⟩)] with p hp hp'
        rw [oneForm_lift_eq (hν p.1 hp.1).1 hψ hp'.2.1 (hreg p.2 hp'.2.1).1,
          (hν p.1 hp.1).2.1 _ hp'.2.2, ← he p.2 hp'.2.1 (hreg p.2 hp'.2.1).1.2]
      · rw [oneForm_lift_eq (hν s₀ hs₀).1 hψ hxW (hreg x hxW).1,
          (hν s₀ hs₀).2.1 _ hxW₁.2, ← he x hxW (hreg x hxW).1.2]
    · have hKc : IsClosed (A.chart i₀ '' (γ '' C)) := (hCc.image_of_continuousOn
        ((A.continuousOn_chart i₀).mono ((image_mono hCO).trans hdom))).isClosed
      have hn : A.domain j ∩ A.chart j ⁻¹' (A.chart i₀ '' (γ '' C))ᶜ ∈ 𝓝 x :=
        ((A.continuousOn_chart j).isOpen_inter_preimage (A.isOpen_domain j)
          hKc.isOpen_compl).mem_nhds ⟨hx, hm⟩
      refine (contDiffWithinAt_const (c := (0 : End3))).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (continuousAt_snd.preimage_mem_nhds hn)] with p hp hp'
        rw [(hν p.1 hp.1).2.2 j p.2 hp'.1 hp'.2]
        rfl
      · rw [(hν s₀ hs₀).2.2 j x hx hm]
        rfl
  · have hderiv : ∀ z ∈ C, HasFDerivWithinAt γ (fderiv ℝ γ z) C z := fun z hz =>
      ((hγ.contDiffAt (hO.mem_nhds (hCO hz))).differentiableAt
        (by simp)).hasFDerivAt.hasFDerivWithinAt
    rw [setIntegral_innerDensity_eq g (hν s hs).1 hb hVreg himo hτ hτs hCc (image_mono hCO)
        (hν s hs).2.2 hK hKreg hKinj hb0,
      integral_image_eq_integral_abs_det_fderiv_smul volume hC.measurableSet hderiv
        fun a ha b hb hab => by rw [← (hγr a (hCO ha)).2.1, ← (hγr b (hCO hb)).2.1, hab]]
    refine setIntegral_congr_fun hC.measurableSet fun z hz => ?_
    obtain ⟨hzr, hzθ, hzd⟩ := hγr z (hCO hz)
    have hsq : 0 < Real.sqrt (g.gram i₀ (γ z)).det := sqrt_det_pos g hzr.1
    simp only [Perturbation.innerDensity, smul_eq_mul, (hν s hs).2.1 _ ⟨z, hCO hz, rfl⟩, f, pushCoeff,
      hzθ, innerEnd_smul_left]
    set G := g.gram i₀ (γ z)
    set a := fderiv ℝ γ z v
    set p : Fin n → ℝ := fun ν => innerEnd (Φ s z) (b i₀ (γ z) ν)
    have key : ∑ μ, ∑ ν, G⁻¹ μ ν * ((∑ κ, G μ κ * a κ) * p ν) = ∑ ν, a ν * p ν := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ν _ => ?_
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      have e : ∀ κ, ∑ μ, G⁻¹ μ ν * (G μ κ * a κ * p ν) =
          (∑ μ, G⁻¹ μ ν * G μ κ) * (a κ * p ν) := fun κ => by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun μ _ => by ring
      have hG : G.PosDef := g.posDef_gram i₀ _ hzr.1
      simp only [e, sum_inv_mul_gram hG, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
    rw [← key]
    obtain ⟨σ, hσ⟩ : ∃ σ : Fin n → ℝ, ∀ μ, ∑ κ, G μ κ * a κ = σ μ := ⟨_, fun _ => rfl⟩
    simp only [hσ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    have hd : |(fderiv ℝ γ z).det| ≠ 0 := abs_ne_zero.2 hzd
    field_simp
    simp only [p]

/-- **The one-forms of a field with compact support along an immersion.**  The number `G z` is
the pairing, in any lift, of the field with the test form on the velocity along `v`. -/
theorem exists_torusPush (g : BifoldMetric A) (P : BifoldBundle A) {W C : Set (Coord n)}
    (hW : IsOpen W) {q : Coord n → M} (hq : ContMDiffOn 𝓘(ℝ, Coord n) I ∞ q W)
    (himm : ∀ z ∈ W, Function.Injective (mfderiv 𝓘(ℝ, Coord n) I q z))
    (hreg : ∀ z ∈ W, q z ∉ S) (hC : IsCompact C) (hCW : C ⊆ W) (v : Coord n) {Z : Set X}
    {Φ : X → Coord n → A.Index → Coord n → End3}
    (hΦ : ∀ (i : A.Index) (γ : Coord n → Coord n) (O : Set (Coord n)), IsOpen O → O ⊆ W →
      ContDiffOn ℝ ∞ γ O → (∀ z ∈ O, A.IsRegularPoint i (γ z) ∧ A.chart i (γ z) = q z) →
        ContDiffOn ℝ ∞ (fun p : X × Coord n => Φ p.1 p.2 i (γ p.2)) (Z ×ˢ O))
    (hskew : ∀ s ∈ Z, ∀ z ∈ W, ∀ i x, A.IsRegularPoint i x → A.chart i x = q z →
      star (Φ s z i x) = -Φ s z i x)
    (h0 : ∀ s ∈ Z, ∀ z ∈ W, z ∉ C → ∀ i x, A.IsRegularPoint i x → A.chart i x = q z →
      Φ s z i x = 0) :
    ∃ ν : X → FrameOneForm A, (∀ s ∈ Z, P.IsOneForm (ν s)) ∧
      (∀ i μ, ContDiffOn ℝ ∞ (fun p : X × Coord n => ν p.1 i p.2 μ) (Z ×ˢ A.domain i)) ∧
      ∀ s ∈ Z, ∀ (i : A.Index) (K : Set (Coord n)), IsCompact K →
        (∀ x ∈ K, A.IsRegularPoint i x) → InjOn (A.chart i) K → ∀ b, P.IsOneForm b →
          (∀ j y, y ∈ A.domain j → A.chart j y ∉ A.chart i '' K → b j y = 0) →
            ∀ G : Coord n → ℝ, (∀ z ∈ C, ∀ (j : A.Index) (γ : Coord n → Coord n),
              ContDiffAt ℝ ∞ γ z →
              (∀ᶠ r in 𝓝 z, A.IsRegularPoint j (γ r) ∧ A.chart j (γ r) = q r) →
              G z = ∑ μ, fderiv ℝ γ z v μ * innerEnd (Φ s z j (γ z)) (b j (γ z) μ)) →
            ∫ x in K, Perturbation.innerDensity g i (ν s) b x = ∫ z in C, G z := by
  classical
  choose j τ O θ hOo hzO hOW hγ hγr himage hθ himo hτ hτs using fun z : W =>
    exists_immersionInverse A hW hq z.2 (himm z z.2) (hreg z z.2)
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover O hOo fun z hz =>
    mem_iUnion.2 ⟨⟨z, hCW hz⟩, hzO _⟩
  obtain ⟨χ, hχ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, Coord n) hC.isClosed
    (fun p : t => O p.1) (fun p => hOo _) (fun z hz => by
      obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.1 (ht hz)
      exact mem_iUnion.2 ⟨⟨p, hp⟩, hzp⟩)
  have hχs : ∀ p : t, ContDiff ℝ ∞ (χ p) := fun p => contMDiff_iff_contDiff.1 (χ p).contMDiff
  have hCp : ∀ p : t, IsCompact (C ∩ tsupport (χ p)) := fun p =>
    hC.inter_right (isClosed_tsupport _)
  have hlift : ∀ (p : t), ∀ z ∈ O p.1,
      A.IsRegularPoint (j p.1) (τ p.1 (q z)) ∧ A.chart (j p.1) (τ p.1 (q z)) = q z :=
    fun p z hz => ⟨(hγr p.1 z hz).1, (hγr p.1 z hz).2.1⟩
  set Ψ : t → X → Coord n → End3 := fun p s z => χ p z • Φ s z (j p.1) (τ p.1 (q z)) with hΨ
  choose ν hν hνs hνi _ using fun p : t =>
    exists_piecePush (X := X) g P (hOo p.1) (hγ p.1)
      (fun z hz => ⟨(hγr p.1 z hz).1, (hγr p.1 z hz).2.2.1, (hγr p.1 z hz).2.2.2⟩)
      (himage p.1) (hθ p.1) (himo p.1) (hτ p.1) (hτs p.1) (hCp p)
      (inter_subset_right.trans (hχ p)) v (Z := Z) (Φ := Ψ p)
      (((hχs p).contDiffOn.comp contDiffOn_snd (mapsTo_univ _ _)).smul
        (hΦ _ _ _ (hOo p.1) (hOW p.1) (hγ p.1) (hlift p)))
      (fun s hs z hz => by
        rw [hΨ]
        dsimp only
        rw [star_smul, star_trivial,
          hskew s hs z (hOW p.1 hz) _ _ (hlift p z hz).1 (hlift p z hz).2, smul_neg])
      (fun s hs z hz hzC => by
        rw [hΨ]
        dsimp only
        by_cases h : z ∈ C
        · rw [image_eq_zero_of_notMem_tsupport fun h' => hzC ⟨h, h'⟩]
          exact zero_smul ℝ _
        · rw [h0 s hs z (hOW p.1 hz) h _ _ (hlift p z hz).1 (hlift p z hz).2]
          exact smul_zero _)
  refine ⟨fun s => ∑ p, ν p s, fun s hs => isOneForm_sum _ fun p _ => hν p s hs, fun i μ => ?_,
    fun s hs i K hK hKreg hKinj b hb hb0 G hG => ?_⟩
  · simp only [Finset.sum_apply]
    exact ContDiffOn.sum fun p _ => hνs p i μ
  have hint : ∀ a, P.IsOneForm a → IntegrableOn (Perturbation.innerDensity g i a b) K volume :=
    fun a ha => ((continuousOn_innerDensity g ha hb i).mono fun x hx =>
      (hKreg x hx).1).integrableOn_compact hK
  set G' : t → Coord n → ℝ := fun p z =>
    ∑ μ, fderiv ℝ (fun r => τ p.1 (q r)) z v μ *
      innerEnd (Φ s z (j p.1) (τ p.1 (q z))) (b (j p.1) (τ p.1 (q z)) μ)
  have hGG' : ∀ p : t, ∀ z ∈ C ∩ O p.1, G z = G' p z := fun p z hz =>
    hG z hz.1 (j p.1) _ ((hγ p.1).contDiffAt ((hOo p.1).mem_nhds hz.2))
      (eventually_of_mem ((hOo p.1).mem_nhds hz.2) (hlift p))
  have hG'c : ∀ p : t, ContinuousOn (G' p) (O p.1) := fun p => by
    refine continuousOn_finsetSum _ fun μ _ => ContinuousOn.mul ?_ ?_
    · exact (EuclideanSpace.proj (𝕜 := ℝ) μ).continuous.comp_continuousOn
        ((((hγ p.1).fderiv_of_isOpen (m := ∞) (hOo p.1) le_rfl).clm_apply
          contDiffOn_const).continuousOn)
    · have h₁ : ContinuousOn (fun z => Φ s z (j p.1) (τ p.1 (q z))) (O p.1) :=
        ((hΦ _ _ _ (hOo p.1) (hOW p.1) (hγ p.1) (hlift p)).continuousOn.comp
          (continuousOn_const.prodMk continuousOn_id) fun z hz => ⟨hs, hz⟩ :)
      have h₂ : ContinuousOn (fun z => b (j p.1) (τ p.1 (q z)) μ) (O p.1) :=
        ((hb.1 (j p.1) μ).continuousOn.comp (hγ p.1).continuousOn
          fun z hz => (hlift p z hz).1.1 :)
      exact (continuous_innerEnd.comp_continuousOn (h₁.prodMk h₂) :)
  have hsum : ∀ z ∈ C, ∑ p, χ p z = 1 := fun z hz => by
    rw [← finsum_eq_sum_of_fintype]
    exact χ.sum_eq_one hz
  have hmul : ∀ p : t, ContinuousOn (fun z => χ p z * G z) C := fun p z hz => by
    by_cases h : z ∈ O p.1
    · refine ((((hχs p).continuous.continuousOn.mul (hG'c p)).continuousAt
        ((hOo p.1).mem_nhds h)).continuousWithinAt).congr_of_eventuallyEq ?_
        (by simp [hGG' p z ⟨hz, h⟩])
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((hOo p.1).mem_nhds h)] with r hr hr'
      simp [hGG' p r ⟨hr, hr'⟩]
    · have hn : z ∉ tsupport (χ p) := fun h' => h (hχ p h')
      refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq ?_
        (by simp [image_eq_zero_of_notMem_tsupport hn])
      filter_upwards [nhdsWithin_le_nhds ((isClosed_tsupport _).isOpen_compl.mem_nhds hn)] with r hr
      simp [image_eq_zero_of_notMem_tsupport hr]
  have e : ∀ p : t, ∫ x in K, Perturbation.innerDensity g i (ν p s) b x =
      ∫ z in C, χ p z * G z := fun p => by
    rw [hνi p s hs i K hK hKreg hKinj b hb hb0,
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hC.measurableSet inter_subset_left
        fun z hz => ?_]
    · refine setIntegral_congr_fun (hCp p).measurableSet fun z hz => ?_
      rw [hGG' p z ⟨hz.1, hχ p hz.2⟩]
      simp only [G', Ψ, Finset.mul_sum, innerEnd_smul_left, mul_left_comm]
    · rw [image_eq_zero_of_notMem_tsupport fun h => hz.2 ⟨hz.1, h⟩, zero_mul]
  have hlin : ∀ x, Perturbation.innerDensity g i (∑ p, ν p s) b x =
      ∑ p, Perturbation.innerDensity g i (ν p s) b x := fun x => by
    simp only [Perturbation.innerDensity, Finset.sum_apply, innerEnd_sum_left, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun μ _ => Finset.sum_comm, Finset.sum_comm]
  calc ∫ x in K, Perturbation.innerDensity g i (∑ p, ν p s) b x
      = ∑ p, ∫ x in K, Perturbation.innerDensity g i (ν p s) b x := by
        simp only [hlin]
        exact integral_finsetSum _ fun p _ => hint _ (hν p s hs)
    _ = ∑ p, ∫ z in C, χ p z * G z := Finset.sum_congr rfl fun p _ => e p
    _ = ∫ z in C, ∑ p, χ p z * G z :=
        (integral_finsetSum _ fun p _ => (hmul p).integrableOn_compact hC).symm
    _ = ∫ z in C, G z := setIntegral_congr_fun hC.measurableSet fun z hz => by
        rw [← Finset.sum_mul, hsum z hz, one_mul]

end GaugeAnalysis

end
