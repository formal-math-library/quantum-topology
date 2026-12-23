import Canon.Lemmas.FurtherTheory.Faithful.Charts.HolomorphicFrame
import Canon.Lemmas.FurtherTheory.Faithful.Hormander.FrameForm
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.Kahler
import Canon.Lemmas.FurtherTheory.Faithful.Rigidity.Coordinates

/-!
# The positive line bundle of a circle bundle

Let `P` be a circle bundle over `M` with a connection, and let `J` be complex structures on `M` with
holomorphic coordinates, for which the curvature is a positive form of type `(1, 1)`.  Then `P` is
the circle bundle of a positive holomorphic line bundle, in the sense of charts and frames.

## Main results

* `FurtherTheory.Faithful.IsCircleConnection.exists_positiveLine`
-/

open Set Filter Module QuantumRep.SUn Disproofs
open scoped Manifold ContDiff ComplexOrder Topology

noncomputable section

namespace FurtherTheory.Faithful

variable {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {P M : Type*} [TopologicalSpace P] [ChartedSpace F P]
  [TopologicalSpace M] [ChartedSpace E M]

/-- The function `f` on a circle bundle is a holomorphic frame over `S` of its line bundle. -/
structure IsHolomorphicFrameOn (r : ℝ → P → P) (π : P → M)
    (θ : Π p : P, TangentSpace 𝓘(ℝ, F) p →L[ℝ] ℝ) (J : M → E → E) (S : Set M) (f : P → ℂ) :
    Prop where
  contMDiffAt : ∀ p, π p ∈ S → ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, ℂ) ∞ f p
  rotation : ∀ τ p, π p ∈ S → f (r τ p) * Complex.exp (τ * Complex.I) = f p
  ne_zero : ∀ p, π p ∈ S → f p ≠ 0
  linear : ∀ p, π p ∈ S → IsComplexLinearOver (rawDeriv 𝓘(ℝ, F) 𝓘(ℝ, E) π p) (J (π p))
    (covDeriv 𝓘(ℝ, F) θ 1 f p)

variable {r : ℝ → P → P} {π : P → M} {θ : Π p : P, TangentSpace 𝓘(ℝ, F) p →L[ℝ] ℝ}
  {J : M → E → E} {S : Set M} {f s : P → ℂ} {k : ℕ} {p q : P}

/-- The quotient of a section by the power of a frame is constant on the fibres. -/
theorem IsHolomorphicFrameOn.div_eq [IsManifold 𝓘(ℝ, F) ∞ P] (hf : IsHolomorphicFrameOn r π θ J S f)
    (h : IsCircleConnection (E := E) r π θ)
    (hs : ∀ τ, s (r τ p) * Complex.exp (τ * Complex.I) ^ k = s p) (hp : π p ∈ S)
    (hpq : π p = π q) : s q / f q ^ k = s p / f p ^ k := by
  obtain ⟨τ, rfl⟩ := (h.proj_eq_iff p q).1 hpq
  rw [← hs τ, ← hf.rotation τ p hp, mul_pow,
    mul_div_mul_right _ _ (pow_ne_zero k (Complex.exp_ne_zero _))]

/-- The derivative of the quotient of a section by the power of a frame. -/
theorem rawDeriv_div_pow (θ : Π p : P, TangentSpace 𝓘(ℝ, F) p →L[ℝ] ℝ)
    (hs : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, ℂ) s p) (hf : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, ℂ) f p)
    (h0 : f p ≠ 0) (v : F) :
    rawDeriv 𝓘(ℝ, F) 𝓘(ℝ, ℂ) (fun q => s q / f q ^ k) p v =
      covDeriv 𝓘(ℝ, F) θ k s p v / f p ^ k -
        k * s p * covDeriv 𝓘(ℝ, F) θ 1 f p v / f p ^ (k + 1) := by
  have h1 : HasDerivAt (fun c : ℂ => (c ^ k)⁻¹) (-(k * f p ^ (k - 1)) / (f p ^ k) ^ 2) (f p) :=
    (hasDerivAt_pow k (f p)).inv (pow_ne_zero k h0)
  have h2 := hs.hasMFDerivAt.mul
    ((h1.hasFDerivAt.restrictScalars ℝ).hasMFDerivAt.comp p hf.hasMFDerivAt)
  have h3 : rawDeriv 𝓘(ℝ, F) 𝓘(ℝ, ℂ) (fun q => s q / f q ^ k) p v =
      s p * ((rawDeriv 𝓘(ℝ, F) 𝓘(ℝ, ℂ) f p v) * (-(k * f p ^ (k - 1)) / (f p ^ k) ^ 2)) +
        (f p ^ k)⁻¹ * rawDeriv 𝓘(ℝ, F) 𝓘(ℝ, ℂ) s p v :=
    congrArg (fun L : F →L[ℝ] ℂ => L v) h2.mfderiv
  have h4 : ∀ (j : ℕ) (u : P → ℂ), covDeriv 𝓘(ℝ, F) θ j u p v =
      rawDeriv 𝓘(ℝ, F) 𝓘(ℝ, ℂ) u p v + (j * θ p v : ℝ) * Complex.I * u p := fun j u => rfl
  rw [h3, h4, h4]
  rcases k with _ | k
  · simp
  · rw [Nat.add_sub_cancel]
    push_cast
    field_simp
    ring

variable [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, F) ∞ P]
  [IsManifold 𝓘(ℝ, E) ∞ M]

/-- A map on the base is smooth where its composition with the projection is. -/
theorem IsCircleConnection.contMDiffAt_of_comp (h : IsCircleConnection (E := E) r π θ)
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {u : M → G} {g : P → G}
    (hg : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, G) ∞ g p) (hu : ∀ᶠ q in 𝓝 p, u (π q) = g q) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, G) ∞ u (π p) ∧ ∀ v,
      rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, G) u (π p) (rawDeriv 𝓘(ℝ, F) 𝓘(ℝ, E) π p v) =
        rawDeriv 𝓘(ℝ, F) 𝓘(ℝ, G) g p v := by
  obtain ⟨σ, hσp, hσ, hπσ⟩ := Manifold.exists_contMDiffAt_section_of_surjective_mfderiv
    h.contMDiff_proj (h.surjective_proj p)
  have hσc : Tendsto σ (𝓝 (π p)) (𝓝 p) := by
    simpa only [hσp] using hσ.self_of_nhds.continuousAt.tendsto
  have hus : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, G) ∞ u (π p) := by
    refine (ContMDiffAt.comp (π p) (by rwa [hσp]) hσ.self_of_nhds).congr_of_eventuallyEq
      (f := g ∘ σ) ?_
    filter_upwards [hσc.eventually hu, hπσ] with y hy hy'
    rw [Function.comp_apply, ← hy, hy']
  refine ⟨hus, fun v => ?_⟩
  have h1 := (hus.mdifferentiableAt (by simp)).hasMFDerivAt.comp p
    (h.contMDiff_proj.mdifferentiableAt (by simp)).hasMFDerivAt
  exact congrArg (fun L : F →L[ℝ] G => L v)
    (h1.mfderiv.symm.trans (show u ∘ π =ᶠ[𝓝 p] g from hu).mfderiv_eq)

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, F) ∞ P]
  [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- The quotient of a section by the power of a frame is smooth. -/
theorem IsHolomorphicFrameOn.contMDiffAt_div (hf : IsHolomorphicFrameOn r π θ J S f) (hp : π p ∈ S)
    (hs : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, ℂ) ∞ s p) (k : ℕ) :
    ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, ℂ) ∞ (fun q => s q / f q ^ k) p := by
  have h1 : ContDiffAt ℝ ∞ (fun c : ℂ × ℂ => c.1 / c.2 ^ k) (s p, f p) := by
    simp only [div_eq_mul_inv]
    exact contDiffAt_fst.mul ((contDiffAt_snd.pow k).inv (pow_ne_zero k (hf.ne_zero p hp)))
  exact ContMDiffAt.comp (g := fun c : ℂ × ℂ => c.1 / c.2 ^ k) p h1.contMDiffAt
    (hs.prodMk_space (hf.contMDiffAt p hp))

/-- The coefficient of a section in a holomorphic frame is holomorphic where the section is. -/
theorem IsHolomorphicFrameOn.isHolomorphicFunctionAt_iff (hf : IsHolomorphicFrameOn r π θ J S f)
    (h : IsCircleConnection (E := E) r π θ) (hp : π p ∈ S)
    (hs : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, ℂ) ∞ s p) {u : M → ℂ}
    (hu : ∀ᶠ q in 𝓝 p, u (π q) = s q / f q ^ k) :
    IsHolomorphicFunctionAt 𝓘(ℝ, E) J u (π p) ↔
      IsComplexLinearOver (rawDeriv 𝓘(ℝ, F) 𝓘(ℝ, E) π p) (J (π p)) (covDeriv 𝓘(ℝ, F) θ k s p) := by
  have hfp := hf.contMDiffAt p hp
  have h0 := hf.ne_zero p hp
  obtain ⟨hus, hud⟩ := h.contMDiffAt_of_comp (hf.contMDiffAt_div hp hs k) hu
  have hd : ∀ v, dComplex 𝓘(ℝ, E) u (π p) (rawDeriv 𝓘(ℝ, F) 𝓘(ℝ, E) π p v) =
      covDeriv 𝓘(ℝ, F) θ k s p v / f p ^ k -
        k * s p * covDeriv 𝓘(ℝ, F) θ 1 f p v / f p ^ (k + 1) := fun v =>
    (hud v).trans (rawDeriv_div_pow θ (hs.mdifferentiableAt (by simp))
      (hfp.mdifferentiableAt (by simp)) h0 v)
  refine ⟨fun hu v w hvw => ?_, fun hlin => ⟨hus, fun v => ?_⟩⟩
  · have h1 := hu.2 (rawDeriv 𝓘(ℝ, F) 𝓘(ℝ, E) π p v)
    rw [← hvw, hd, hd, hf.linear p hp v w hvw] at h1
    have h2 : (covDeriv 𝓘(ℝ, F) θ k s p w - Complex.I * covDeriv 𝓘(ℝ, F) θ k s p v) / f p ^ k =
        0 := by linear_combination h1
    exact sub_eq_zero.1 ((div_eq_zero_iff.1 h2).resolve_right (pow_ne_zero k h0))
  · obtain ⟨v, rfl⟩ : ∃ v', rawDeriv 𝓘(ℝ, F) 𝓘(ℝ, E) π p v' = v := h.surjective_proj p v
    obtain ⟨w, hw⟩ : ∃ w, rawDeriv 𝓘(ℝ, F) 𝓘(ℝ, E) π p w =
      J (π p) (rawDeriv 𝓘(ℝ, F) 𝓘(ℝ, E) π p v) := h.surjective_proj p _
    rw [← hw, hd, hd, hlin v w hw, hf.linear p hp v w hw]
    ring

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- A holomorphic chart is differentiable in both directions. -/
theorem IsHolomorphicChart.mdifferentiable {m : ℕ} {z : OpenPartialHomeomorph M (Fin m → ℂ)}
    (hz : IsHolomorphicChart 𝓘(ℝ, E) J z) : z.MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, Fin m → ℂ) :=
  ⟨fun x hx => ((contMDiffAt_pi_space.2 fun a =>
    (hz.holomorphic x hx a).1).mdifferentiableAt (by simp)).mdifferentiableWithinAt,
    hz.contMDiffOn_symm.mdifferentiableOn (by simp)⟩

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- The differential of a holomorphic chart is complex linear. -/
theorem IsHolomorphicChart.rawDeriv_J {m : ℕ} {z : OpenPartialHomeomorph M (Fin m → ℂ)}
    (hz : IsHolomorphicChart 𝓘(ℝ, E) J z) {y : M} (hy : y ∈ z.source) (v : E) :
    rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, Fin m → ℂ) z y (J y v) =
      Complex.I • rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, Fin m → ℂ) z y v := by
  have h1 : ∀ v a, rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, Fin m → ℂ) z y v a =
      dComplex 𝓘(ℝ, E) (fun y => z y a) y v := fun v a =>
    (congrArg (fun L : E →L[ℝ] ℂ => L v) ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin m => ℂ) a).hasMFDerivAt.comp y
        (hz.mdifferentiable.mdifferentiableAt hy).hasMFDerivAt).mfderiv).symm
  funext a
  rw [h1, (hz.holomorphic y hy a).2, ← h1, Pi.smul_apply, smul_eq_mul]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- The coordinate vectors of a holomorphic chart. -/
theorem IsHolomorphicChart.rawDeriv_symm_I_smul {m : ℕ} {z : OpenPartialHomeomorph M (Fin m → ℂ)}
    (hz : IsHolomorphicChart 𝓘(ℝ, E) J z) {c : Fin m → ℂ} (hc : c ∈ z.target) (w : Fin m → ℂ) :
    rawDeriv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, E) z.symm c (Complex.I • w) =
      J (z.symm c) (rawDeriv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, E) z.symm c w) := by
  have hm := z.map_target hc
  have hid : ∀ w, rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, Fin m → ℂ) z (z.symm c)
      (rawDeriv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, E) z.symm c w) = w := fun w =>
    congrArg (fun L : (Fin m → ℂ) →L[ℝ] Fin m → ℂ => L w) (hz.mdifferentiable.comp_symm_deriv hc)
  refine (hz.mdifferentiable.mfderiv hm).injective
    (show rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, Fin m → ℂ) z (z.symm c) _ =
      rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, Fin m → ℂ) z (z.symm c) _ from ?_)
  rw [hid, hz.rawDeriv_J hm, hid]

section Levi

variable [T2Space P] (hf : IsHolomorphicFrameOn r π θ J S f)
  (h : IsCircleConnection (E := E) r π θ) {Ω : M → E →L[ℝ] E →L[ℝ] ℝ}
  (hΩ : HasCurvatureForm 𝓘(ℝ, F) θ fun p v w =>
    Ω (π p) (rawDeriv 𝓘(ℝ, F) 𝓘(ℝ, E) π p v) (rawDeriv 𝓘(ℝ, F) 𝓘(ℝ, E) π p w))
  (hJ : ∀ y v w, Ω y (J y v) (J y w) = Ω y v w) (hpos : ∀ y v, v ≠ 0 → 0 < Ω y v (J y v))
  {m : ℕ} {z : OpenPartialHomeomorph M (Fin m → ℂ)} (hz : IsHolomorphicChart 𝓘(ℝ, E) J z)
  (hzS : z.source ⊆ S) {φ : (Fin m → ℂ) → ℝ}
  (hφ : ∀ q, π q ∈ z.source → φ (z (π q)) = -Real.log (‖f q‖ ^ 2))
include hf h hΩ hJ hpos hz hzS hφ

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- The Levi form of the potential of a holomorphic frame, read on a slice of the circle bundle. -/
theorem IsHolomorphicFrameOn.levi_eq_of_isAdaptedChart {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [FiniteDimensional ℝ W] {e : OpenPartialHomeomorph P (W × E)}
    {b : OpenPartialHomeomorph M E} (hec : IsAdaptedChart 𝓘(ℝ, F) π e b) {c : Fin m → ℂ}
    (hc : c ∈ z.target) (hcb : z.symm c ∈ b.source) {s₀ : W}
    (hce : (s₀, b (z.symm c)) ∈ e.target) :
    levi φ c = kahlerMatrix 𝓘(ℝ, E) (fun y v w => Ω y v w) z.symm c ∧ (levi φ c).PosDef := by
  set τ : (Fin m → ℂ) → E := fun y => b (z.symm y) with hτ
  set U : Set (Fin m → ℂ) := {y | y ∈ z.target ∧ z.symm y ∈ b.source ∧ (s₀, τ y) ∈ e.target}
  have hU : IsOpen U := by
    have h1 : IsOpen (z.target ∩ z.symm ⁻¹' b.source) := z.symm.isOpen_inter_preimage b.open_source
    have h2 : ContinuousOn (fun y => (s₀, τ y)) (z.target ∩ z.symm ⁻¹' b.source) :=
      continuousOn_const.prodMk
        (b.continuousOn.comp (z.continuousOn_symm.mono inter_subset_left) fun y hy => hy.2)
    convert h2.isOpen_inter_preimage h1 e.open_target using 1
    ext y
    simp only [U, mem_ofPred_eq, mem_inter_iff, mem_preimage, and_assoc]
  have hcU : c ∈ U := ⟨hc, hcb, hce⟩
  have hbτ : ∀ y ∈ U, b.symm (τ y) = z.symm y := fun y hy => b.left_inv hy.2.1
  have hτs : ∀ y ∈ U, ContDiffAt ℝ ∞ τ y := fun y hy =>
    ((hec.contMDiffOn_base.contMDiffAt (b.open_source.mem_nhds hy.2.1)).comp y
      (hz.contMDiffOn_symm.contMDiffAt (z.open_target.mem_nhds hy.1))).contDiffAt
  have hπe : ∀ y ∈ U, π (e.symm (s₀, τ y)) = z.symm y := fun y hy =>
    (hec.proj_symm hy.2.2).trans (hbτ y hy)
  have hd : ∀ y ∈ U, ∀ v, rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, E) b.symm (τ y) (fderiv ℝ τ y v) =
      rawDeriv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, E) z.symm y v := fun y hy v => by
    have h1 : b.symm ∘ τ =ᶠ[𝓝 y] z.symm := by
      filter_upwards [hU.mem_nhds hy] with w hw using hbτ w hw
    have h2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) b.symm (τ y) :=
      (hec.contMDiffOn_base_symm.contMDiffAt
        (b.open_target.mem_nhds (b.map_source hy.2.1))).mdifferentiableAt (by simp)
    have h3 := h2.hasMFDerivAt.comp y
      ((hτs y hy).differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt
    exact congrArg (fun L : (Fin m → ℂ) →L[ℝ] E => L v) (h3.mfderiv.symm.trans h1.mfderiv_eq)
  set A : (Fin m → ℂ) → (Fin m → ℂ) →L[ℝ] ℝ := fun y =>
    (sliceForm θ e s₀ (τ y)).comp (fderiv ℝ τ y) with hA
  set G : (Fin m → ℂ) → ℂ := fun y => f (e.symm (s₀, τ y)) with hG
  have hfe : ∀ y ∈ U, ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, ℂ) ∞ f (e.symm (s₀, τ y)) := fun y hy =>
    hf.contMDiffAt _ (by rw [hπe y hy]; exact hzS (z.map_target hy.1))
  have hfs : ∀ y ∈ U, ContDiffAt ℝ ∞ (fun x => f (e.symm (s₀, x))) (τ y) := fun y hy =>
    ((hfe y hy).comp (τ y) ((hec.contMDiffOn_symm.contMDiffAt (e.open_target.mem_nhds hy.2.2)).comp
      (τ y) (contDiffAt_const.prodMk contDiffAt_id).contMDiffAt)).contDiffAt
  have hcov : ∀ y ∈ U, ∀ v, frameCov A 1 G y v = covDeriv 𝓘(ℝ, F) θ 1 f (e.symm (s₀, τ y))
      (rawDeriv 𝓘(ℝ, W × E) 𝓘(ℝ, F) e.symm (s₀, τ y) (0, fderiv ℝ τ y v)) := fun y hy v => by
    have h3 := ((hfs y hy).differentiableAt (by simp)).hasFDerivAt.comp y
      ((hτs y hy).differentiableAt (by simp)).hasFDerivAt
    rw [hec.covDeriv_slice hy.2.2 θ ((hfe y hy).mdifferentiableAt (by simp)), frameCov, frameCov,
      show fderiv ℝ G y = _ from h3.fderiv]
    rfl
  have hs : ∀ y ∈ U, ContDiffAt ℝ ∞ (sliceForm θ e s₀) (τ y) := fun y hy =>
    hec.contDiffAt_sliceForm hy.2.2 h.contMDiff_form
  have hA' : ContDiffOn ℝ ∞ A U := fun y hy =>
    (((hs y hy).comp y (hτs y hy)).clm_comp
      ((hτs y hy).fderiv_right (m := ∞) (by simp))).contDiffWithinAt
  have hG' : ContDiffOn ℝ ∞ G U := fun y hy =>
    ((hfs y hy).comp y (hτs y hy)).contDiffWithinAt
  have h0 : ∀ y ∈ U, G y ≠ 0 := fun y hy =>
    hf.ne_zero _ (by rw [hπe y hy]; exact hzS (z.map_target hy.1))
  have hol : ∀ y ∈ U, ∀ v, frameCov A 1 G y (Complex.I • v) = Complex.I * frameCov A 1 G y v :=
    fun y hy v => by
      rw [hcov y hy, hcov y hy]
      refine hf.linear _ (by rw [hπe y hy]; exact hzS (z.map_target hy.1)) _ _ ?_
      rw [hec.rawDeriv_proj hy.2.2 h.contMDiff_proj, hec.rawDeriv_proj hy.2.2 h.contMDiff_proj,
        hπe y hy, hd y hy, hd y hy, hz.rawDeriv_symm_I_smul hy.1]
  have hφ' : ∀ y ∈ U, φ y = -Real.log (‖G y‖ ^ 2) := fun y hy => by
    rw [← hφ _ (by rw [hπe y hy]; exact z.map_target hy.1), hπe y hy, z.right_inv hy.1]
  set D := rawDeriv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, E) z.symm c with hD
  have hC : ∀ v w, 2 * Real.pi * Ω (z.symm c) (D v) (D w) =
      fderiv ℝ A c w v - fderiv ℝ A c v w := fun v w => by
    have h1 := fderiv_pullback_sub (α := sliceForm θ e s₀) ((hs c hcU).differentiableAt (by simp))
      ((hτs c hcU).of_le (by norm_cast)) v w
    have h2 := hec.fderiv_sliceForm_sub hce h.contMDiff_form h.contMDiff_proj hΩ
      (fderiv ℝ τ c v) (fderiv ℝ τ c w)
    rw [hd c hcU, hd c hcU, hbτ c hcU] at h2
    linarith
  have hI : ∀ v, D (Complex.I • v) = J (z.symm c) (D v) := hz.rawDeriv_symm_I_smul hc
  refine ⟨?_, posDef_levi hU hA' hG' h0 hol hφ' hcU hC (fun v w => ?_) fun v hv => ?_⟩
  · ext a d
    have h1 := sum_levi_mul_eq hU hA' hG' h0 hol hφ' hcU hC (Pi.single a 1) (Pi.single d 1)
    have h2 : kahlerMatrix 𝓘(ℝ, E) (fun y v w => Ω y v w) z.symm c a d =
        Real.pi * ((Ω (z.symm c) (D (Pi.single a 1)) (D (Complex.I • Pi.single d 1)) : ℝ) -
          Complex.I * (Ω (z.symm c) (D (Pi.single a 1)) (D (Pi.single d 1)) : ℝ)) := rfl
    rw [h2]
    refine Eq.trans (by simp [Pi.single_apply]) (h1.trans ?_)
    push_cast
    ring
  · rw [hI, hI, hJ]
  · rw [hI]
    exact mul_pos (by positivity) (hpos _ _ fun h0 => hv
      ((hz.mdifferentiable.symm.mfderiv hc).map_eq_zero_iff.1 h0))

/-- **The Levi form of the potential of a holomorphic frame** is the matrix of the curvature in
holomorphic coordinates. -/
theorem IsHolomorphicFrameOn.levi_eq (hp : π p ∈ z.source) :
    levi φ (z (π p)) = kahlerMatrix 𝓘(ℝ, E) (fun y v w => Ω y v w) z.symm (z (π p)) ∧
      (levi φ (z (π p))).PosDef := by
  obtain ⟨e, hpe, hec⟩ := exists_isAdaptedChart h.contMDiff_proj (h.surjective_proj p)
  have h1 : z.symm (z (π p)) = π p := z.left_inv hp
  refine hf.levi_eq_of_isAdaptedChart h hΩ hJ hpos hz hzS hφ hec (s₀ := (e p).1)
    (z.map_source hp) (h1.symm ▸ hec.mem_source p hpe) ?_
  rw [h1, ← hec.snd_eq p hpe]
  exact e.map_source hpe

end Levi

/-- Near every point there is a holomorphic frame. -/
theorem IsCircleConnection.exists_isHolomorphicFrame [T2Space P]
    (h : IsCircleConnection (E := E) r π θ) (hdim : finrank ℝ F = finrank ℝ E + 1)
    {Ω : M → E →L[ℝ] E →L[ℝ] ℝ} (hΩ : HasCurvatureForm 𝓘(ℝ, F) θ fun p v w =>
      Ω (π p) (rawDeriv 𝓘(ℝ, F) 𝓘(ℝ, E) π p v) (rawDeriv 𝓘(ℝ, F) 𝓘(ℝ, E) π p w))
    (hJ : ∀ y v w, Ω y (J y v) (J y w) = Ω y v w) {m : ℕ}
    {z : OpenPartialHomeomorph M (Fin m → ℂ)} (hz : IsHolomorphicChart 𝓘(ℝ, E) J z)
    (hp : π p ∈ z.source) : ∃ (S : Set M) (f : P → ℂ), IsOpen S ∧ π p ∈ S ∧
      IsHolomorphicFrameOn r π θ J S f := by
  have hsnd : Tendsto (fun x : ℝ × M => x.2) (𝓝 (0, π p)) (𝓝 (π p)) := continuousAt_snd
  have hzs := z.open_source.mem_nhds hp
  obtain ⟨V, U, f, hVo, hV, hU, hpU, hf, hfr, hfJ⟩ := h.exists_frame hdim hΩ (t₀ := (0 : ℝ))
    (p₀ := p) (J := fun _ => J) (ζ := fun _ => z)
    ((hsnd.eventually hzs).mono fun x hx =>
      (contMDiffAt_pi_space.2 fun a => (hz.holomorphic _ hx a).1).comp x contMDiffAt_snd)
    (hz.mdifferentiable.mfderiv hp).bijective
    ((hsnd.eventually hzs).mono fun x hx v => hz.rawDeriv_J hx v)
    (.of_forall fun x => hJ x.2)
  refine ⟨π '' U, f 0, ?_, ⟨p, hpU, rfl⟩, ?_⟩
  · refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨σ, hσq, hσ, hπσ⟩ := Manifold.exists_contMDiffAt_section_of_surjective_mfderiv
      h.contMDiff_proj (h.surjective_proj q)
    have hσc : Tendsto σ (𝓝 (π q)) (𝓝 q) := by
      simpa only [hσq] using hσ.self_of_nhds.continuousAt.tendsto
    filter_upwards [hσc.eventually (hU.mem_nhds hq), hπσ] with y hy hy' using ⟨σ y, hy, hy'⟩
  · have hmem : ∀ q, π q ∈ π '' U → q ∈ U := by
      rintro q ⟨q', hq', hqq'⟩
      obtain ⟨τ, rfl⟩ := (h.proj_eq_iff _ _).1 hqq'
      exact (hfr τ q' hq').1
    refine ⟨fun q hq => ?_, fun τ q hq => (hfr τ q (hmem q hq)).2 0,
      fun q hq => (hfJ 0 hV q (hmem q hq)).1, fun q hq => (hfJ 0 hV q (hmem q hq)).2⟩
    exact ContMDiffAt.comp (g := fun x : ℝ × P => f x.1 x.2) q
      (hf.contMDiffAt (prod_mem_nhds (hVo.mem_nhds hV) (hU.mem_nhds (hmem q hq))))
      (contMDiffAt_const.prodMk contMDiffAt_id)

section Line

variable {n m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {π : P → M} {J : M → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}

omit [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ, F) ∞ P] in
/-- The positive line bundle `L` is that of the circle bundle `P` with its connection, for the
complex structures `J`. -/
structure PositiveLine.IsLineOf (L : PositiveLine n m M P) (r : ℝ → P → P) (π : P → M)
    (θ : Π p : P, TangentSpace 𝓘(ℝ, F) p →L[ℝ] ℝ)
    (J : M → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop where
  proj_eq : L.proj = π
  chart : ∀ x, IsHolomorphicChart (𝓡 n) J (L.chart x)
  frame : ∀ x, IsHolomorphicFrameOn r π θ J (L.chart x).source (L.frame x)

variable [IsManifold (𝓡 n) ∞ M] [T2Space P]
  (h : IsCircleConnection (E := EuclideanSpace ℝ (Fin n)) r π θ)
  {Ω : M → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
  (hΩ : HasCurvatureForm 𝓘(ℝ, F) θ fun p v w =>
    Ω (π p) (rawDeriv 𝓘(ℝ, F) (𝓡 n) π p v) (rawDeriv 𝓘(ℝ, F) (𝓡 n) π p w))
  (hJ : ∀ y v w, Ω y (J y v) (J y w) = Ω y v w) (hpos : ∀ y v, v ≠ 0 → 0 < Ω y v (J y v))
include h hΩ hJ hpos

/-- **The positive line bundle of a circle bundle.** -/
theorem IsCircleConnection.exists_positiveLine (hπ : Function.Surjective π)
    (hdim : finrank ℝ F = n + 1) (hchart : ∀ x, ∃ z : OpenPartialHomeomorph M (Fin m → ℂ),
      x ∈ z.source ∧ IsHolomorphicChart (𝓡 n) J z) :
    ∃ L : PositiveLine n m M P, L.IsLineOf r π θ J := by
  have hdata : ∀ x, ∃ (z : OpenPartialHomeomorph M (Fin m → ℂ)) (f : P → ℂ), x ∈ z.source ∧
      IsHolomorphicChart (𝓡 n) J z ∧ IsHolomorphicFrameOn r π θ J z.source f := fun x => by
    obtain ⟨z, hx, hz⟩ := hchart x
    obtain ⟨p, rfl⟩ := hπ x
    obtain ⟨S, f, hS, hpS, hf⟩ := h.exists_isHolomorphicFrame (by simpa using hdim) hΩ hJ hz hx
    refine ⟨z.restrOpen S hS, f, ⟨hx, hpS⟩, ⟨fun y hy => hz.holomorphic y hy.1, ?_⟩,
      fun p hp => hf.contMDiffAt p hp.2, fun τ p hp => hf.rotation τ p hp.2,
      fun p hp => hf.ne_zero p hp.2, fun p hp => hf.linear p hp.2⟩
    exact hz.contMDiffOn_symm.mono fun c hc => hc.1
  choose z f hx hz hf using hdata
  have hπc := h.contMDiff_proj.continuous
  set l := Function.surjInv hπ
  have hl : ∀ x, π (l x) = x := Function.surjInv_eq hπ
  have hnorm : ∀ x q, π q ∈ (z x).source → ‖f x (l (π q))‖ = ‖f x q‖ := fun x q hq => by
    obtain ⟨τ, hτ⟩ := (h.proj_eq_iff q (l (π q))).1 (hl (π q)).symm
    rw [← (hf x).rotation τ q hq, hτ, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hφ : ∀ x q, π q ∈ (z x).source →
      -Real.log (‖f x (l ((z x).symm (z x (π q))))‖ ^ 2) = -Real.log (‖f x q‖ ^ 2) :=
    fun x q hq => by rw [(z x).left_inv hq, hnorm x q hq]
  have hG : ∀ x y q, π q ∈ (z x).source → π q ∈ (z y).source →
      f y (l (π q)) / f x (l (π q)) ^ 1 = f y q / f x q ^ 1 := fun x y q hqx hqy =>
    (hf x).div_eq h (fun τ => by rw [pow_one]; exact (hf y).rotation τ q hqy) hqx (hl _).symm
  refine ⟨{
    proj := π
    surjective_proj := hπ
    chart := z
    mem_source := hx
    contMDiffOn_chart := fun x y hy =>
      (contMDiffAt_pi_space.2 fun a => ((hz x).holomorphic y hy a).1).contMDiffWithinAt
    contMDiffOn_symm := fun x => (hz x).contMDiffOn_symm
    differentiableOn_change := fun x y c hc => by
      refine (differentiableAt_pi.2 fun a => ?_).differentiableWithinAt
      have h1 := (hz x).differentiableAt ((z x).map_target hc.1) ((hz y).holomorphic _ hc.2 a)
      rwa [(z x).right_inv hc.1] at h1
    frame := f
    frame_ne_zero := fun x => (hf x).ne_zero
    exists_frame_change := fun x y => by
      refine ⟨fun c => f y (l ((z x).symm c)) / f x (l ((z x).symm c)) ^ 1, fun c hc => ?_,
        fun p hpx hpy => ?_⟩
      · have hcx := (z x).map_target hc.1
        have hcy : (z x).symm c ∈ (z y).source := hc.2
        have hlx : π (l ((z x).symm c)) ∈ (z x).source := by rwa [hl]
        have hly : π (l ((z x).symm c)) ∈ (z y).source := by rwa [hl]
        have hu : ∀ᶠ q in 𝓝 (l ((z x).symm c)),
            f y (l (π q)) / f x (l (π q)) ^ 1 = f y q / f x q ^ 1 := by
          filter_upwards [hπc.continuousAt.eventually ((z x).open_source.mem_nhds hlx),
            hπc.continuousAt.eventually ((z y).open_source.mem_nhds hly)] with q hqx hqy
              using hG x y q hqx hqy
        have h1 := ((hf x).isHolomorphicFunctionAt_iff h
          (u := fun y' => f y (l y') / f x (l y') ^ 1) hlx ((hf y).contMDiffAt _ hly) hu).2
            ((hf y).linear _ hly)
        rw [hl] at h1
        have h2 := (hz x).differentiableAt hcx h1
        rw [(z x).right_inv hc.1] at h2
        exact h2.differentiableWithinAt
      · beta_reduce
        rw [(z x).left_inv hpx, hG x y p hpx hpy, pow_one,
          div_mul_cancel₀ _ ((hf x).ne_zero p hpx)]
    weight := fun x c => -Real.log (‖f x (l ((z x).symm c))‖ ^ 2)
    contDiffOn_weight := fun x c hc => by
      have hcx := (z x).map_target hc
      have hlx : π (l ((z x).symm c)) ∈ (z x).source := by rwa [hl]
      have h1 : ContDiffAt ℝ ∞ (fun a : ℂ => -Real.log (‖a‖ ^ 2)) (f x (l ((z x).symm c))) :=
        ((contDiff_norm_sq ℝ).contDiffAt.log (by simpa using (hf x).ne_zero _ hlx)).neg
      have h2 := (h.contMDiffAt_of_comp (u := fun y => -Real.log (‖f x (l y)‖ ^ 2))
        (h1.contMDiffAt.comp _ ((hf x).contMDiffAt _ hlx)) (by
          filter_upwards [hπc.continuousAt.eventually ((z x).open_source.mem_nhds hlx)] with q hq
          rw [Function.comp_apply, hnorm x q hq])).1
      rw [hl] at h2
      exact (h2.comp c ((hz x).contMDiffOn_symm.contMDiffAt
        ((z x).open_target.mem_nhds hc))).contDiffAt.contDiffWithinAt
    norm_frame := fun x p hp => by
      rw [hφ x p hp, neg_neg, Real.exp_log]
      have := norm_pos_iff.2 ((hf x).ne_zero p hp)
      positivity
    posDef_levi := fun x c hc => by
      have hcs := (z x).map_target hc
      have h1 := ((hf x).levi_eq (p := l ((z x).symm c)) h hΩ hJ hpos (hz x) subset_rfl
        (φ := fun c => -Real.log (‖f x (l ((z x).symm c))‖ ^ 2)) (hφ x) (by rwa [hl])).2
      rwa [hl, (z x).right_inv hc] at h1 }, rfl, hz, hf⟩

end Line

namespace PositiveLine.IsLineOf

variable {n m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {π : P → M} {J : M → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {L : PositiveLine n m M P} (hL : L.IsLineOf r π θ J)
  [IsManifold (𝓡 n) ∞ M] (h : IsCircleConnection (E := EuclideanSpace ℝ (Fin n)) r π θ)
include hL h

omit [FiniteDimensional ℝ F] [IsManifold (𝓡 n) ∞ M] in
/-- The coefficient of a section at a point. -/
theorem coeff_eq (hs : ∀ τ p, s (r τ p) * Complex.exp (τ * Complex.I) ^ k = s p) {x : M}
    (hp : π p ∈ (L.chart x).source) :
    L.coeff k s x (L.chart x (π p)) = s p / L.frame x p ^ k := by
  obtain rfl := hL.proj_eq
  rw [PositiveLine.coeff, (L.chart x).left_inv hp]
  exact (hL.frame x).div_eq h (fun τ => hs τ p) hp (L.proj_lift _).symm

/-- **The smooth sections** of the powers of the line bundle are the smooth functions on the circle
bundle of the weight given by the power. -/
theorem mem_smoothSections_iff : s ∈ L.smoothSections k ↔ ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℂ) ∞ s ∧
    ∀ τ p, s (r τ p) * Complex.exp (τ * Complex.I) ^ k = s p := by
  have hc := fun p (hs : ∀ τ p, s (r τ p) * Complex.exp (τ * Complex.I) ^ k = s p) x hp =>
    hL.coeff_eq h (p := p) (x := x) hs hp
  obtain rfl := hL.proj_eq
  have hev : ∀ x p, L.proj p ∈ (L.chart x).source → ∀ᶠ q in 𝓝 p, L.proj q ∈ (L.chart x).source :=
    fun x p hp => h.contMDiff_proj.continuous.continuousAt.eventually
      ((L.chart x).open_source.mem_nhds hp)
  refine ⟨fun hs => ⟨fun p => ?_, fun τ p => ?_⟩, fun hs => ⟨fun x p hp => ?_, fun x c hx => ?_⟩⟩
  · have hp := L.mem_source (L.proj p)
    have h1 : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, ℂ) ∞
        (fun q => L.coeff k s (L.proj p) (L.chart (L.proj p) (L.proj q))) p :=
      ((hs.2 _).contDiffAt ((L.chart _).open_target.mem_nhds
        ((L.chart _).map_source hp))).contMDiffAt.comp p
          (((L.contMDiffOn_chart _).contMDiffAt ((L.chart _).open_source.mem_nhds hp)).comp p
            h.contMDiff_proj.contMDiffAt)
    have h2 : ContDiffAt ℝ ∞ (fun c : ℂ × ℂ => c.1 * c.2 ^ k)
        (L.coeff k s (L.proj p) (L.chart (L.proj p) (L.proj p)), L.frame (L.proj p) p) :=
      contDiffAt_fst.mul (contDiffAt_snd.pow k)
    refine (ContMDiffAt.comp (g := fun c : ℂ × ℂ => c.1 * c.2 ^ k) p h2.contMDiffAt
      (h1.prodMk_space ((hL.frame _).contMDiffAt p hp))).congr_of_eventuallyEq ?_
    filter_upwards [hev _ p hp] with q hq using hs.1 _ q hq
  · have hp := L.mem_source (L.proj p)
    have h1 : L.proj (r τ p) = L.proj p := ((h.proj_eq_iff _ _).2 ⟨τ, rfl⟩).symm
    rw [hs.1 (L.proj p) (r τ p) (by rwa [h1]), hs.1 (L.proj p) p hp, h1, mul_assoc, ← mul_pow,
      (hL.frame _).rotation τ p hp]
  · rw [hc p hs.2 x hp, div_mul_cancel₀ _ (pow_ne_zero k ((hL.frame x).ne_zero p hp))]
  · have hlx : L.proj (L.lift ((L.chart x).symm c)) ∈ (L.chart x).source := by
      rw [PositiveLine.proj_lift]
      exact (L.chart x).map_target hx
    have h1 := (h.contMDiffAt_of_comp (u := fun y => L.coeff k s x (L.chart x y))
      ((hL.frame x).contMDiffAt_div hlx hs.1.contMDiffAt k)
      ((hev x _ hlx).mono fun q hq => hc q hs.2 x hq)).1
    rw [PositiveLine.proj_lift] at h1
    have h2 := (h1.comp c ((L.contMDiffOn_symm x).contMDiffAt
      ((L.chart x).open_target.mem_nhds hx))).contDiffAt
    refine (h2.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [(L.chart x).open_target.mem_nhds hx] with w hw
    rw [Function.comp_apply, (L.chart x).right_inv hw]

/-- **The holomorphic sections** are those with complex linear covariant derivative. -/
theorem mem_holomorphicSections_iff : s ∈ L.holomorphicSections k ↔ s ∈ L.smoothSections k ∧
    ∀ p, IsComplexLinearOver (rawDeriv 𝓘(ℝ, F) (𝓡 n) π p) (J (π p))
      (covDeriv 𝓘(ℝ, F) θ k s p) := by
  have hc := fun p (hs : ∀ τ p, s (r τ p) * Complex.exp (τ * Complex.I) ^ k = s p) x hp =>
    hL.coeff_eq h (p := p) (x := x) hs hp
  have hiff := hL.mem_smoothSections_iff h (s := s) (k := k)
  obtain rfl := hL.proj_eq
  refine and_congr_right fun hs => ?_
  have hs' := hiff.1 hs
  have hu : ∀ x p, L.proj p ∈ (L.chart x).source →
      (IsHolomorphicFunctionAt (𝓡 n) J (fun y => L.coeff k s x (L.chart x y)) (L.proj p) ↔
        IsComplexLinearOver (rawDeriv 𝓘(ℝ, F) (𝓡 n) L.proj p) (J (L.proj p))
          (covDeriv 𝓘(ℝ, F) θ k s p)) := fun x p hp =>
    (hL.frame x).isHolomorphicFunctionAt_iff h hp hs'.1.contMDiffAt
      ((h.contMDiff_proj.continuous.continuousAt.eventually
        ((L.chart x).open_source.mem_nhds hp)).mono fun q hq => hc q hs'.2 x hq)
  refine ⟨fun hd p => (hu _ p (L.mem_source _)).1 ?_, fun hlin x c hx => ?_⟩
  · have hp := L.mem_source (L.proj p)
    exact .comp (StableMappingClass.Moduli.analyticOnNhd_of_differentiableOn
      (L.chart _).open_target (hd _) _ ((L.chart _).map_source hp))
        fun a => (hL.chart _).holomorphic _ hp a
  · have hcx := (L.chart x).map_target hx
    have h1 := (hu x (L.lift ((L.chart x).symm c)) (by rwa [PositiveLine.proj_lift])).2 (hlin _)
    rw [PositiveLine.proj_lift] at h1
    have h2 := (hL.chart x).differentiableAt hcx h1
    rw [(L.chart x).right_inv hx] at h2
    refine (h2.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [(L.chart x).open_target.mem_nhds hx] with w hw
    rw [(L.chart x).right_inv hw]

/-- **The Levi form** of the potential is the matrix of the curvature. -/
theorem levi_weight [T2Space P]
    {Ω : M → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hΩ : HasCurvatureForm 𝓘(ℝ, F) θ fun p v w =>
      Ω (π p) (rawDeriv 𝓘(ℝ, F) (𝓡 n) π p v) (rawDeriv 𝓘(ℝ, F) (𝓡 n) π p w))
    (hJ : ∀ y v w, Ω y (J y v) (J y w) = Ω y v w) (hpos : ∀ y v, v ≠ 0 → 0 < Ω y v (J y v)) {x : M}
    {c : Fin m → ℂ} (hc : c ∈ (L.chart x).target) :
    levi (L.weight x) c = kahlerMatrix (𝓡 n) (fun y v w => Ω y v w) (L.chart x).symm c := by
  obtain rfl := hL.proj_eq
  have h1 := ((hL.frame x).levi_eq (p := L.lift ((L.chart x).symm c)) h hΩ hJ hpos (hL.chart x)
    subset_rfl (φ := L.weight x)
    (fun q hq => by rw [L.norm_frame x q hq, Real.log_exp, neg_neg])
    (by rw [PositiveLine.proj_lift]; exact (L.chart x).map_target hc)).1
  rwa [PositiveLine.proj_lift, (L.chart x).right_inv hc] at h1

end PositiveLine.IsLineOf

end FurtherTheory.Faithful
