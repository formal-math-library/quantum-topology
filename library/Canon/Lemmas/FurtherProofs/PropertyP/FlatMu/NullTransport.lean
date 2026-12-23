/-
Transport functions which are bounded by the curvature.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.LocalGauge
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.SegmentCurvature
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.TransportLoops
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.Weights

/-!
# Null transports

The transports of a connection along two sides of a triangle in a chart and along the third side
differ by at most the curvature.  At a point where the connection is not flat they do differ for
some triangle.  So there are transport functions which are bounded by the curvature, and at an
irreducible connection which is not flat they take all values.

## Main definition

* `FurtherProofs.PropertyP.IsNullTransport`: transport functions bounded by the curvature.

## Main results

* `FurtherProofs.PropertyP.curvature_eq_zero_of_holonomy_segment`: a connection is flat at the
  common vertex of triangles without holonomy.
* `FurtherProofs.PropertyP.exists_isNullTransport`: four null transports with independent values.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter Module FurtherProofs.PropertyP.Local

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {he : IsLocalFrameOn I E ∞ e univ}

/-- A transport function which is bounded by the curvature of the connection. -/
structure IsNullTransport (he : IsLocalFrameOn I E ∞ e univ) (q : G → ℍ[ℝ]) (x₀ : M)
    (s : (ι → M → ℍ[ℝ]) → M → ℍ[ℝ]) : Prop where
  isTransportFunction : IsTransportFunction e q x₀ s
  exists_norm_le : ∃ C, 0 ≤ C ∧ ∀ A δ, IsConnection I q A → 0 ≤ δ →
    (∀ i j x, ‖curvature he A i j x‖ ≤ δ) → ∀ x, ‖s A x‖ ≤ C * δ

/-- In small convex parts of a chart the curvature in coordinates is bounded by the curvature on the
manifold. -/
theorem exists_isConvexPart_norm_formCurvature_le (he : IsLocalFrameOn I E ∞ e univ) (q : G → ℍ[ℝ])
    (y : M) : ∃ B C, IsConvexPart I y B ∧ y ∈ chartPart I y B ∧ 0 ≤ C ∧ ∀ A δ, IsConnection I q A →
      0 ≤ δ → (∀ i j x, ‖curvature he A i j x‖ ≤ δ) → ∀ x ∈ B, ∀ v w,
        ‖formCurvature (formPullback he (extChartAt I y).symm A) x v w‖ ≤ C * δ * ‖v‖ * ‖w‖ := by
  classical
  obtain ⟨B, hB, hy, -⟩ := exists_isConvexPart (I := I) isOpen_univ (mem_univ y)
  set p := (extChartAt I y).symm
  have hp : ContMDiffOn 𝓘(ℝ, E) I ∞ p B := (contMDiffOn_extChartAt_symm y).mono hB.subset_target
  let L : ι → E → E →L[ℝ] ℍ[ℝ] := fun i => formPullback he p fun j _ => if j = i then 1 else 0
  have hL : ∀ i x v, ‖L i x v‖ = |he.coeff i (p x) (mfderiv 𝓘(ℝ, E) I p x v)| := fun i x v => by
    simp only [L, formPullback_apply, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, norm_smul, norm_one, mul_one, Real.norm_eq_abs]
  have hc : ∀ i, ContinuousOn (fun x => ‖L i x‖) B := fun i =>
    (continuous_norm (E := E →L[ℝ] ℍ[ℝ])).comp_continuousOn
      (contDiffOn_formPullback hB.isOpen hp fun _ => contMDiff_const).continuousOn
  set x₀ := extChartAt I y y
  have hb : ∀ᶠ x in 𝓝 x₀, x ∈ B ∧ ∀ i, ‖L i x‖ < ‖L i x₀‖ + 1 :=
    (hB.isOpen.eventually_mem hy.2).and (eventually_all.2 fun i =>
      ((hc i).continuousAt (hB.isOpen.mem_nhds hy.2)).eventually_lt_const (lt_add_one _))
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 hb
  refine ⟨Metric.ball x₀ r, (∑ i, (‖L i x₀‖ + 1)) ^ 2, ⟨convex_ball _ _, Metric.isOpen_ball,
    fun x hx => hB.subset_target (hb x hx).1⟩, ⟨mem_extChartAt_source y, Metric.mem_ball_self hr⟩,
    by positivity, fun A δ hA _ hδ x hx v w => ?_⟩
  have hv : ∀ i (v : E), |he.coeff i (p x) (mfderiv 𝓘(ℝ, E) I p x v)| ≤ (‖L i x₀‖ + 1) * ‖v‖ :=
    fun i v => (hL i x v).symm.trans_le ((L i x).le_of_opNorm_le ((hb x hx).2 i).le v)
  rw [curvature_formPullback hB.isOpen hp (fun i => (hA i).1) (hb x hx).1]
  calc _ ≤ ∑ i, ∑ j, ((‖L i x₀‖ + 1) * ‖v‖) * ((‖L j x₀‖ + 1) * ‖w‖) * δ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun j _ => ?_))
        rw [norm_smul, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (mul_le_mul (hv i v) (hv j w) (abs_nonneg _) (by positivity)) (hδ i j _)
          (norm_nonneg _) (by positivity)
    _ = _ := by
        rw [sq, Finset.sum_mul_sum]
        simp only [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

variable (ht : IsTwist e q) {A : ι → M → ℍ[ℝ]} {y z : M} {B : Set E}

/-- **Triangles without holonomy**: a connection is flat at a point `y` if the transports from `y`
along two sides of small triangles are those along the third side. -/
theorem curvature_eq_zero_of_holonomy_segment [T2Space M] (hA : IsConnection I q A)
    (hB : IsConvexPart I y B) (hy : y ∈ chartPart I y B)
    (h : ∀ z (hz : z ∈ chartPart I y B), ∀ x ∈ chartPart I y B,
      (PathSystem.segment he ht hB hz 1).holonomy q A x *
        (PathSystem.segment he ht hB hy 1).holonomy q A z =
          (q 1)⁻¹ * (PathSystem.segment he ht hB hy 1).holonomy q A x) (i j : ι) :
    curvature he A i j y = 0 := by
  set u := (PathSystem.segment he ht hB hy 1).holonomy q A
  have hO : IsOpen (chartPart I y B) := isOpen_extChartAt_preimage' y hB.isOpen
  have hs : ∀ z (hz : z ∈ chartPart I y B), ∀ x ∈ chartPart I y B, ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞
      ((PathSystem.segment he ht hB hz 1).holonomy q A) x := fun z hz x hx =>
    PathSystem.contMDiffAt_holonomy_of_isConnection hA
      (show (1 : G) • x ∈ chartPart I y B by rwa [one_smul])
  have hu : ContMDiffOn I 𝓘(ℝ, ℍ[ℝ]) ∞ u (chartPart I y B) := fun x hx =>
    (hs y hy x hx).contMDiffWithinAt
  have hu1 : ∀ x, ‖u x‖ = 1 := fun x =>
    PathSystem.norm_holonomy (ht.norm_eq_one _) (fun i => (hA i).2.1) x
  have hu0 : ∀ x, u x ≠ 0 := fun x => norm_ne_zero_iff.1 (by simp [hu1])
  have h0 := ht.ne_zero 1
  have hd : ∀ k, ∀ z ∈ chartPart I y B, gaugeTransform e u A k z = 0 := fun k z hz => by
    have h1 : u =ᶠ[𝓝 z] fun x => q 1 *
        ((PathSystem.segment he ht hB hz 1).holonomy q A x * u z) :=
      (hO.eventually_mem hz).mono fun x hx =>
        (mul_inv_cancel_left₀ h0 (u x)).symm.trans (congrArg (q 1 * ·) (h z hz x hx).symm)
    have h2 : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) ((PathSystem.segment he ht hB hz 1).holonomy q A) z :=
      (hs z hz z hz).mdifferentiableAt (by simp)
    have h3 : frameDeriv e k u z = -(A k z * u z) := by
      have h4 : frameDeriv e k u z = frameDeriv e k (fun x => q 1 *
          ((PathSystem.segment he ht hB hz 1).holonomy q A x * u z)) z := by
        unfold frameDeriv
        rw [h1.mfderiv_eq]
        rfl
      have h5 := frameDeriv_clm_apply e k (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (q 1) (u z)) h2
      rw [PathSystem.frameDeriv_holonomy_segment hB hz hA] at h5
      simp only [ContinuousLinearMap.mulLeftRight_apply] at h5
      simp only [← mul_assoc] at h4
      rw [h4, h5]
      simp [h0]
    rw [gaugeTransform, h3, mul_neg, mul_assoc, add_neg_cancel]
  have h1 := curvature_gaugeTransform_of_contMDiffOn he hO hu (fun x _ => hu1 x) hy
    (fun i => (hA i).1) i j
  rw [curvature_congr he (B := 0) fun k => (hO.eventually_mem hy).mono (hd k)] at h1
  have h2 : curvature he (0 : ι → M → ℍ[ℝ]) i j y = 0 := by
    have h3 : ∀ k, frameDeriv e k (0 : M → ℍ[ℝ]) y = 0 := fun k =>
      frameDeriv_fun_const e k (0 : ℍ[ℝ]) y
    simp [curvature, extDeriv, h3, Ring.lie_def]
  rw [h2] at h1
  simpa [hu0] using h1.symm

/-- **The holonomies of triangles** in small convex parts of charts are bounded by the curvature. -/
theorem exists_isConvexPart_norm_holonomy_sub_le (y : M) : ∃ B, ∃ hB : IsConvexPart I y B,
    ∃ hy : y ∈ chartPart I y B, ∀ z (hz : z ∈ chartPart I y B), ∀ x ∈ chartPart I y B, ∃ C, 0 ≤ C ∧
      ∀ A δ, IsConnection I q A → 0 ≤ δ → (∀ i j x, ‖curvature he A i j x‖ ≤ δ) →
        ‖(PathSystem.segment he ht hB hz 1).holonomy q A x *
          (PathSystem.segment he ht hB hy 1).holonomy q A z -
            (q 1)⁻¹ * (PathSystem.segment he ht hB hy 1).holonomy q A x‖ ≤ C * δ := by
  obtain ⟨B, C, hB, hy, hC, hb⟩ := exists_isConvexPart_norm_formCurvature_le he q y
  set φ := extChartAt I y
  refine ⟨B, hB, hy, fun z hz x hx => ⟨C * (‖φ z - φ y‖ + ‖φ x - φ y‖) * ‖φ x - φ z‖, by positivity,
    fun A δ hA hδ0 hδ => ?_⟩⟩
  have hs : ∀ {z} x (hz : z ∈ chartPart I y B), (PathSystem.segment he ht hB hz 1).holonomy q A x =
      (q 1)⁻¹ * segmentTransport (formPullback he φ.symm A) (φ z) (φ x) := fun {z} x hz =>
    (congrArg (fun w => (q 1)⁻¹ * segmentTransport (formPullback he φ.symm A) (φ z) (φ w))
      (one_smul G x) :)
  have hα : IsConnectionOn (formPullback he φ.symm A) B :=
    ⟨contDiffOn_formPullback hB.isOpen ((contMDiffOn_extChartAt_symm y).mono hB.subset_target)
      fun i => (hA i).1, fun x v _ => re_formPullback (fun i => (hA i).2.1) v⟩
  have h := norm_segmentTransport_mul_sub_le hα hB.isOpen hB.convex (mul_nonneg hC hδ0)
    (hb A δ hA hδ0 hδ) hy.2 hz.2 hx.2 (R := ‖φ z - φ y‖ + ‖φ x - φ y‖)
    (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  have h1 : ∀ a b c : ℍ[ℝ], (q 1)⁻¹ * a * ((q 1)⁻¹ * b) - (q 1)⁻¹ * ((q 1)⁻¹ * c) = a * b - c :=
    fun a b c => by rcases ht.apply_one with h | h <;> simp [h, inv_neg]
  rw [hs, hs, hs, h1]
  exact h.trans_eq (by ring)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M] in
/-- A transport function from one path system. -/
theorem PathSystem.isTransportFunction_smul_holonomy {x₀ : M} (γ : PathSystem e G x₀) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hγ : tsupport f ⊆ γ.source) :
    IsTransportFunction e q x₀ fun A x => f x • γ.holonomy q A x :=
  ⟨Unit, inferInstance, fun _ => γ, fun _ => f, ⟨fun _ => hf, fun _ => hγ⟩,
    fun A _ x => by simp [transportSum]⟩

include ht in
/-- **Null transports take all values** at connections which are irreducible and not flat. -/
theorem exists_isNullTransport [T2Space M] [ConnectedSpace M]
    (hA : IsConnection I q A) (hirr : IsIrreducibleOn I e q A univ)
    (hF : ∃ i j x, curvature he A i j x ≠ 0) (x₀ x : M) :
    ∃ s : Fin 4 → (ι → M → ℍ[ℝ]) → M → ℍ[ℝ], (∀ k, IsNullTransport he q x₀ (s k)) ∧
      LinearIndependent ℝ fun k => s k A x := by
  obtain ⟨i, j, y, hF⟩ := hF
  obtain ⟨B, hB, hy, hb⟩ := exists_isConvexPart_norm_holonomy_sub_le (he := he) ht y
  obtain ⟨z, hz, x₁, hx₁, hD⟩ : ∃ z, ∃ hz : z ∈ chartPart I y B, ∃ x ∈ chartPart I y B,
      (PathSystem.segment he ht hB hz 1).holonomy q A x *
        (PathSystem.segment he ht hB hy 1).holonomy q A z ≠
          (q 1)⁻¹ * (PathSystem.segment he ht hB hy 1).holonomy q A x := by
    by_contra! h
    exact hF (curvature_eq_zero_of_holonomy_segment ht hA hB hy h i j)
  obtain ⟨C, hC, hb⟩ := hb z hz x₁ hx₁
  have hs : ∀ {z x} (hz : z ∈ chartPart I y B), x ∈ chartPart I y B →
      x ∈ (PathSystem.segment he ht hB hz 1).source := fun {z x} _ hx =>
    show (1 : G) • x ∈ chartPart I y B by rwa [one_smul]
  have hu := hs hz hx₁
  have hv := hs hy hz
  have hv' := hs hy hx₁
  set u := PathSystem.segment he ht hB hz 1
  set v := PathSystem.segment he ht hB hy 1
  obtain ⟨γ, hγ, hli⟩ := exists_linearIndependent_transports he ht isOpen_univ
    (fun _ _ _ => mem_univ _) isPreconnected_univ (subset_univ _) (fun x _ => ⟨1, mem_univ _⟩) hA
    hirr (mem_univ x₁) (mem_univ x)
  obtain ⟨_, c, hc, -⟩ := transportsIn_nonempty he ht isOpen_univ (fun _ _ _ => mem_univ _)
    isPreconnected_univ (subset_univ _) (fun x _ => ⟨1, mem_univ _⟩) hA (mem_univ x₀) (mem_univ y)
  obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.1
    (Filter.iInter_mem.2 fun k => (γ k).isOpen_source.mem_nhds (hγ k).1)
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, ∀ a : ℍ[ℝ], (q 1)⁻¹ * a = σ • a := by
    rcases ht.apply_one with h | h
    exacts [⟨1, by simp [h]⟩, ⟨-1, by simp [h, inv_neg]⟩]
  let D : (ι → M → ℍ[ℝ]) → ℍ[ℝ] := fun A =>
    u.holonomy q A x₁ * v.holonomy q A z - (q 1)⁻¹ * v.holonomy q A x₁
  refine ⟨fun k A p => f p • (γ k).holonomy q A p * (D A * c.holonomy q A y),
    fun k => ⟨?_, C, hC, fun A δ hA hδ0 hδ p => ?_⟩, ?_⟩
  · have h1 := (γ k).isTransportFunction_smul_holonomy (q := q) f.contMDiff
      (hf.trans (iInter_subset _ k))
    have h2 := (((h1.mul_holonomy ht (u.path hu)).mul_holonomy ht (v.path hv)).mul_holonomy ht
      (c.path hc)).add (((h1.mul_holonomy ht (v.path hv')).mul_holonomy ht (c.path hc)).smul
        (f := fun _ => -σ) contMDiff_const)
    refine (congrArg (IsTransportFunction e q x₀) (funext₂ fun A p => ?_)).mp h2
    show f p • (γ k).holonomy q A p * u.holonomy q A x₁ * v.holonomy q A z * c.holonomy q A y +
      -σ • (f p • (γ k).holonomy q A p * v.holonomy q A x₁ * c.holonomy q A y) = _
    simp only [D, hσ, sub_mul, mul_sub, mul_assoc, smul_mul_assoc, mul_smul_comm, neg_smul,
      smul_comm σ, ← sub_eq_add_neg]
  · have h1 : ∀ {y} (γ : PathSystem e G y) p, ‖γ.holonomy q A p‖ = 1 := fun γ p =>
      PathSystem.norm_holonomy (ht.norm_eq_one _) (fun i => (hA i).2.1) p
    rw [norm_mul, norm_mul, norm_smul, h1, h1, mul_one, mul_one, Real.norm_of_nonneg f.nonneg]
    exact (mul_le_of_le_one_left (norm_nonneg _) f.le_one).trans (hb A δ hA hδ0 hδ)
  · have h1 : c.holonomy q A y ≠ 0 := norm_ne_zero_iff.1 (by
      simp [PathSystem.norm_holonomy (ht.norm_eq_one _) fun i => (hA i).2.1])
    exact linearIndependent_of_eq_or_eq_neg one_ne_zero (mul_ne_zero (sub_ne_zero.2 hD) h1)
      (fun k => .inl (by simp [D])) hli

end FurtherProofs.PropertyP
