/-
The normal frame of the core of two sphere bundles over three close points.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Index.KahlerPhases
import Canon.Lemmas.FurtherProofs.SeidelSmith.Section.AmbientVectors
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.BlockFrame
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.CoreFrame
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.ClusterCore
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.ClusterExact

/-!
# The normal frame of the core over three close points

The vectors at the core that are normal to it are the mixed blocks of a matrix.  With two dimensions
added they have a frame, in which the tangent vectors of the two sphere bundles are the imaginary
and the real vectors.

## Main definitions and results

* `SeidelSmith.coreVector`: the vectors at the core by their matrices.
* `SeidelSmith.exists_mem_tangentVectors_clusterSphere`: the tangent vectors of the sphere bundles.
* `SeidelSmith.IsClusterRegion.exists_isCoreFrame`: the frame.
-/

open EmbeddedKahler FurtherTheory.SymplecticKhovanov Function HeegaardFloer Manifold Matrix
  FurtherProofs.SeidelSmith Set SymplecticKhovanov Filter FloerAnalysis.Orientation
open scoped ContDiff Matrix.Norms.Frobenius Topology

noncomputable section

namespace SeidelSmith

variable {n : ℕ} {i : Fin n} {ε η : ℝ} {O : Set (Slice (n + 1))} {A S T : Set (Slice n)}
  {G : Slice (n + 1) → Slice n × Matrix (Fin 2) (Fin 2) ℂ} {Q : Slice n}

/-- The vector at a point of the core with a given matrix as coordinate. -/
def coreVector (i : Fin n) (η : ℝ) (Q : Slice n) : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Slice (n + 1) :=
  (fderiv ℂ (coreChart i) (Q, -η ^ 2 • coreProjection i Q)).comp (ContinuousLinearMap.inr ℂ _ _)

/-- The vector in terms of the real derivative. -/
theorem coreVector_apply (m : Matrix (Fin 2) (Fin 2) ℂ) : coreVector i η Q m =
    fderiv ℝ (coreChart i) (Q, -η ^ 2 • coreProjection i Q) (0, m) :=
  (DFunLike.congr_fun (((contDiff_coreChart i).differentiable (by simp)
    (Q, -η ^ 2 • coreProjection i Q)).fderiv_restrictScalars ℝ) (0, m)).symm

/-- The vector depends smoothly on the point. -/
theorem contDiff_coreVector (i : Fin n) (η : ℝ) : ContDiff ℝ ∞
    fun p : Slice n × Matrix (Fin 2) (Fin 2) ℂ => coreVector i η p.1 p.2 := by
  have h1 : ContDiff ℝ ∞ (coreChart i) := ((contDiff_coreChart i).restrict_scalars ℝ).of_le le_top
  have h2 : ContDiff ℝ ∞ (coreProjection i) :=
    ((contDiff_coreProjection i).restrict_scalars ℝ).of_le le_top
  have h3 : ContDiff ℝ ∞ fun p : Slice n × Matrix (Fin 2) (Fin 2) ℂ =>
      (p.1, -η ^ 2 • coreProjection i p.1) :=
    contDiff_fst.prodMk ((h2.comp contDiff_fst).const_smul _)
  have h4 := ((h1.fderiv_right (m := ∞) (by simp)).comp h3).clm_apply
    ((contDiff_const (c := (0 : Slice n))).prodMk contDiff_snd)
  simp only [coreVector_apply]
  exact h4

/-- The coordinates of the vector. -/
theorem IsClusterRegion.fderiv_coreVector (h : IsClusterRegion i O G)
    (hi : Injective (withPoint i 0)) (hη : η ≠ 0)
    (hη' : ∀ k, withPoint i 0 k ≠ η ∧ withPoint i 0 k ≠ -η) (hQ : Q ∈ fibre n (withPoint i 0))
    (hO : clusterCore i η Q ∈ O) (m : Matrix (Fin 2) (Fin 2) ℂ) :
    fderiv ℝ G (clusterCore i η Q) (coreVector i η Q m) = (0, m) := by
  have hG := h.apply_clusterCore hi hη hη' hQ hO
  have h1 := h.isOpen.mem_nhds hO
  have h2 : DifferentiableAt ℝ G (clusterCore i η Q) :=
    (h.contDiffOn.contDiffAt h1).differentiableAt (by simp)
  have h3 : ∀ w, fderiv ℝ (coreChart i) (Q, -η ^ 2 • coreProjection i Q)
      (fderiv ℝ G (clusterCore i η Q) w) = w := fun w => by
    have h3 := h.fderiv_coreChart hO w
    rw [hG] at h3
    exact (congrArg _ (congrArg (· w) (h2.fst.fderiv_prodMk h2.snd))).trans h3
  have h4 : Module.finrank ℝ (Slice n × Matrix (Fin 2) (Fin 2) ℂ) =
      Module.finrank ℝ (Slice (n + 1)) := by
    have h4 := (isCoreChart_coreChart hi).bijective 0 ⟨le_rfl, zero_le_one⟩ Q hQ
    exact (LinearEquiv.ofBijective ((fderiv ℂ (coreChart i) (Q, 0)).restrictScalars ℝ).toLinearMap
      h4).finrank_eq
  have h5 : Injective (fderiv ℝ (coreChart i) (Q, -η ^ 2 • coreProjection i Q)) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ (coreChart i) (Q, -η ^ 2 • coreProjection i Q)).toLinearMap) h4).2
        fun w => ⟨_, h3 w⟩
  rw [coreVector_apply]
  exact h5 (h3 _)

/-- The derivatives of the mixed blocks. -/
theorem IsClusterRegion.hasFDerivAt_mixedBlocks (h : IsClusterRegion i O G)
    (hi : Injective (withPoint i 0)) (hη : η ≠ 0)
    (hη' : ∀ k, withPoint i 0 k ≠ η ∧ withPoint i 0 k ≠ -η) (hQ : Q ∈ fibre n (withPoint i 0))
    (hO : clusterCore i η Q ∈ O) : ∃ U L : Slice (n + 1) →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ,
      HasFDerivAt (upperBlock i G) U (clusterCore i η Q) ∧
      HasFDerivAt (lowerBlock i G) L (clusterCore i η Q) ∧ ∀ m,
        U (coreVector i η Q m) = coreProjection i Q * m * (1 - coreProjection i Q) ∧
          L (coreVector i η Q m) = (1 - coreProjection i Q) * m * coreProjection i Q := by
  have hG := h.apply_clusterCore hi hη hη' hQ hO
  have h1 : DifferentiableAt ℝ G (clusterCore i η Q) :=
    (h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hO)).differentiableAt (by simp)
  have hp' : DifferentiableAt ℝ (coreProjection i) (G (clusterCore i η Q)).1 :=
    ((contDiff_coreProjection i).differentiable (by simp) _).restrictScalars ℝ
  have hp : DifferentiableAt ℝ (fun y => coreProjection i (G y).1) (clusterCore i η Q) :=
    DifferentiableAt.comp (g := coreProjection i) _ hp' h1.fst
  have hu : DifferentiableAt ℝ (upperBlock i G) (clusterCore i η Q) :=
    (hp.mul h1.snd).mul (hp.const_sub 1)
  have hl : DifferentiableAt ℝ (lowerBlock i G) (clusterCore i η Q) :=
    ((hp.const_sub 1).mul h1.snd).mul hp
  refine ⟨_, _, hu.hasFDerivAt, hl.hasFDerivAt, fun m => ?_⟩
  have h2 := (h1.fst.fderiv_prodMk h1.snd).symm.trans (by rfl : _ = fderiv ℝ G (clusterCore i η Q))
  have h3 := (congrArg (· (coreVector i η Q m)) h2).trans (h.fderiv_coreVector hi hη hη' hQ hO m)
  obtain ⟨h4, h5⟩ := Prod.ext_iff.1 h3
  have dp : HasDerivAt (fun t : ℝ => coreProjection i
      (G (clusterCore i η Q + t • coreVector i η Q m)).1) 0 0 := by
    refine HasDerivAt.congr_deriv (hp.hasFDerivAt.hasLineDerivAt _) ?_
    exact (congrArg (· (coreVector i η Q m)) (fderiv_comp (g := coreProjection i)
      (f := fun y => (G y).1) (clusterCore i η Q) hp' h1.fst)).trans
        ((congrArg (fderiv ℝ (coreProjection i) (G (clusterCore i η Q)).1) h4).trans (map_zero _))
  have dm := HasDerivAt.congr_deriv (h1.snd.hasFDerivAt.hasLineDerivAt (coreVector i η Q m)) h5
  have du := (hu.hasFDerivAt.hasLineDerivAt (coreVector i η Q m)).unique
    (HasDerivAt.mul (HasDerivAt.mul dp dm) (HasDerivAt.const_sub 1 dp))
  have dl := (hl.hasFDerivAt.hasLineDerivAt (coreVector i η Q m)).unique
    (HasDerivAt.mul (HasDerivAt.mul (HasDerivAt.const_sub 1 dp) dm) dp)
  simp only [zero_smul, add_zero, hG, mul_zero, zero_mul, zero_add, neg_zero] at du dl
  exact ⟨du, dl⟩

/-- **The tangent vectors of the spheres** at the core. -/
theorem exists_mem_tangentVectors_clusterSphere (hi : Injective (withPoint i 0)) (hη : 0 < η)
    (hε : ε = 1 ∨ ε = -1) (hA : A ⊆ fibre n (withPoint i 0)) (hQ : Q ∈ A) {X : Type*}
    [TopologicalSpace X] [ChartedSpace (Fin (2 * (n + 1)) → ℂ) X] {ι : X → Slice (n + 1)}
    (hι : IsKahlerEmbedding (d := 2 * (n + 1)) ι)
    (hr : range ι = fibre (n + 1) (insertPair (withPoint i (-η : ℂ)) 0 (η : ℂ))) {x : X}
    (hx : ι x = clusterCore i η Q) {b : Matrix (Fin 2) (Fin 2) ℂ}
    (hb : coreProjection i Q * b * (1 - coreProjection i Q) = b) :
    ∃ v ∈ tangentVectors (d := 2 * (n + 1)) (ι ⁻¹' clusterSphere i ε η A) x,
      differentialAt (d := 2 * (n + 1)) ι x v =
        coreVector i η Q (b + ε • blockAdjoint (coreProjection i Q) b) := by
  obtain ⟨htr, hdet⟩ := coreProjection_spec hi (hA hQ)
  obtain ⟨m, hms, m0, hm, hm'⟩ := exists_isClusterMatrix_curve htr hdet hη hε hb
  have h1 : ContDiff ℝ ∞ (coreChart i) := ((contDiff_coreChart i).restrict_scalars ℝ).of_le le_top
  refine exists_mem_tangentVectors_of_curve hι (c := fun t => coreChart i (Q, m t)) ?_
    (h1.comp (contDiff_const.prodMk hms)) (fun t => mem_clusterSphere_iff.2 ⟨Q, hQ, m t, hm t, rfl⟩)
    ?_ ?_
  · rw [hr, clusterSphere_eq_image hi hε hη hA]
    rintro _ ⟨z, hz, rfl⟩
    exact coreChart_clusterMatrix_mem hi hε hη ⟨hA hz.1, hz.2⟩
  · rw [hx, m0, clusterCore]
  · have h2 := (h1.differentiable (by simp) (Q, m 0)).hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_const 0 Q).prodMk hm')
    rw [m0] at h2
    rw [coreVector_apply]
    exact h2

/-- The terms of second order in an equation between products. -/
theorem trace_mul_eq_of_hasDerivAt {z : ℝ → ℂ × ℂ} {U L : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {z' : ℂ × ℂ} {U' L' : Matrix (Fin 2) (Fin 2) ℂ} {c : ℂ} (hz : HasDerivAt z z' 0)
    (hU : HasDerivAt U U' 0) (hL : HasDerivAt L L' 0) (hz0 : z 0 = 0) (hU0 : U 0 = 0)
    (hL0 : L 0 = 0)
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), (U t * L t).trace =
      (z t).1 * (z t).2 * (((z t).1 * (z t).2) ^ 2 - c)) :
    (U' * L').trace = -c * (z'.1 * z'.2) := by
  have hs : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℝ → V} {f' : V},
      HasDerivAt f f' 0 → f 0 = 0 → Tendsto (fun t => t⁻¹ • f t) (𝓝[≠] 0) (𝓝 f') :=
    fun {V} _ _ {f f'} hf h0 => by
      have h1 := hasDerivAt_iff_tendsto_slope_zero.1 hf
      simpa only [zero_add, h0, sub_zero] using h1
  have h1 := (hs hU hU0).mul (hs hL hL0)
  have h2 := hs hz hz0
  have h3 : Tendsto z (𝓝[≠] 0) (𝓝 0) := hz0 ▸ hz.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h4 : Tendsto (fun t => (t⁻¹ • U t * t⁻¹ • L t).trace) (𝓝[≠] 0) (𝓝 (U' * L').trace) :=
    (continuous_id.matrix_trace.tendsto _).comp h1
  have h5 := (h2.fst_nhds.mul h2.snd_nhds).mul
    (((h3.fst_nhds.mul h3.snd_nhds).pow 2).sub_const c)
  refine (tendsto_nhds_unique h4 (h5.congr' ?_)).trans (by simp; ring)
  filter_upwards [nhdsWithin_le_nhds h] with t ht
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, ht]
  simp
  ring

/-- The real vectors are the imaginary ones multiplied with `√-1`. -/
theorem image_smul_imaginaryVectors (k : ℕ) :
    (fun w : Fin k → ℂ => Complex.I • w) '' imaginaryVectors k = realVectors k := by
  refine Subset.antisymm (image_subset_iff.2 fun w hw => hw) fun w hw =>
    ⟨-(Complex.I • w), fun a => ?_, ?_⟩
  · simpa using hw a
  · simp [smul_smul]

/-- Multiplication with `√-1` carries the self-adjoint mixed blocks to the others. -/
theorem image_smul_add_blockAdjoint (P : Matrix (Fin 2) (Fin 2) ℂ) :
    (fun m : Matrix (Fin 2) (Fin 2) ℂ => Complex.I • m) ''
      {m | ∃ b, P * b * (1 - P) = b ∧ m = b + blockAdjoint P b} =
        {m | ∃ b, P * b * (1 - P) = b ∧ m = b + (-1 : ℝ) • blockAdjoint P b} := by
  have h1 : ∀ b : Matrix (Fin 2) (Fin 2) ℂ, blockAdjoint P (Complex.I • b) =
      -(Complex.I • blockAdjoint P b) := fun b => by
    simp [blockAdjoint, Matrix.conjTranspose_smul]
  ext m
  constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    refine ⟨Complex.I • b, by rw [Matrix.mul_smul, Matrix.smul_mul, hb], ?_⟩
    simp [h1]
  · rintro ⟨b, hb, rfl⟩
    refine ⟨_, ⟨-(Complex.I • b), ?_, rfl⟩, ?_⟩
    · rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, hb]
    · have h2 : blockAdjoint P (-(Complex.I • b)) = Complex.I • blockAdjoint P b := by
        rw [← neg_one_smul ℝ, blockAdjoint_smul, h1]
        simp
      simp [h2, smul_smul]

/-- **The core of the two sphere bundles over three close points has a normal frame.** -/
theorem IsClusterRegion.exists_isCoreFrame (h : IsClusterRegion i O G)
    (hi : Injective (withPoint i 0)) (hη : 0 < η)
    (hη' : ∀ k, withPoint i 0 k ≠ η ∧ withPoint i 0 k ≠ -η) (hS : S ⊆ fibre n (withPoint i 0))
    (hT : T ⊆ fibre n (withPoint i 0)) (hKS : LiesInRegion i O G 1 η S)
    (hKT : LiesInRegion i O G (-1) η T) {Z X : Type*}
    [TopologicalSpace Z] [ChartedSpace (Fin (2 * n) → ℂ) Z] [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ Z]
    [TopologicalSpace X] [ChartedSpace (Fin (2 * (n + 1)) → ℂ) X]
    [IsManifold 𝓘(ℝ, Fin (2 * (n + 1)) → ℂ) ∞ X] {ι' : Z → Slice n}
    (hι' : IsKahlerEmbedding (d := 2 * n) ι') (hr' : range ι' = fibre n (withPoint i 0))
    {ι : X → Slice (n + 1)} (hι : IsKahlerEmbedding (d := 2 * (n + 1)) ι)
    (hr : range ι = fibre (n + 1) (insertPair (withPoint i (-η : ℂ)) 0 (η : ℂ))) {j : C(Z, X)}
    {π : X → Z} (hj : ∀ ζ, ι (j ζ) = clusterCore i η (ι' ζ))
    (hπ : ∀ x, ι x ∈ O → ι' (π x) = (G (ι x)).1) :
    ∃ ν, IsCoreFrame (2 * n) (2 * (n + 1)) j π (fun x => blockValue i (G (ι x))) (ι ⁻¹' O)
      (ι ⁻¹' clusterSphere i 1 η S) (ι ⁻¹' clusterSphere i (-1) η T) ν := by
  obtain ⟨F, hF, hF'⟩ := exists_blockFrame hη
  have hz : ∀ ζ, ι' ζ ∈ fibre n (withPoint i 0) := fun ζ => hr' ▸ mem_range_self ζ
  have hP := fun ζ => coreProjection_spec hi (hz ζ)
  replace hF' := fun ζ => hF' _ (hP ζ).1 (hP ζ).2
  -- the frame in the ambient space is tangent to the fibre
  have h1 : ∀ ζ, ∀ w ∈ imaginaryVectors 4, ∃ v : Fin (2 * (n + 1)) → ℂ,
      complexDifferential hι (j ζ) v = coreVector i η (ι' ζ) (F (coreProjection i (ι' ζ)) w).1 :=
    fun ζ w hw => by
      obtain ⟨⟨b, hb, h2⟩, -⟩ := (hF' ζ).2.2 ▸ mem_image_of_mem _ hw
      obtain ⟨v, -, hv⟩ := exists_mem_tangentVectors_clusterSphere hi hη (.inl rfl)
        subset_rfl (hz ζ) hι hr (hj ζ) hb
      rw [h2]
      rw [one_smul] at hv
      exact ⟨v, hv⟩
  have h2 : ∀ ζ w, ∃ v : Fin (2 * (n + 1)) → ℂ,
      complexDifferential hι (j ζ) v = coreVector i η (ι' ζ) (F (coreProjection i (ι' ζ)) w).1 :=
    fun ζ w => by
      obtain ⟨v, hv⟩ := h1 ζ (fun k => (w k).im * Complex.I) fun k => by simp
      obtain ⟨v', hv'⟩ := h1 ζ (fun k => (w k).re * Complex.I) fun k => by simp
      have h3 : w = (fun k => (w k).im * Complex.I) - Complex.I • fun k => (w k).re * Complex.I :=
        funext fun k => by
          rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_left_comm, Complex.I_mul_I]
          exact (Complex.re_add_im (w k)).symm.trans (by ring)
      refine ⟨v - Complex.I • v', ?_⟩
      conv_rhs => rw [h3]
      rw [map_sub, map_smul, hv, hv', map_sub, map_smul, Prod.fst_sub, Prod.smul_fst, map_sub,
        map_smul]
  have h3 : ∀ x : X, ∃ R : Slice (n + 1) →L[ℂ] (Fin (2 * (n + 1)) → ℂ), ∀ v,
      R (complexDifferential hι x v) = v := fun x => by
    obtain ⟨R, hR⟩ := (complexDifferential hι x).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 (injective_mfderiv_of_isKahlerEmbedding hι x))
    exact ⟨LinearMap.toContinuousLinearMap R, DFunLike.congr_fun hR⟩
  choose R hR using h3
  let Φ : Z → Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] (Fin (2 * (n + 1)) → ℂ) := fun ζ =>
    (R (j ζ)).comp (coreVector i η (ι' ζ))
  let ν : Z → (Fin 4 → ℂ) →L[ℂ] (Fin (2 * (n + 1)) → ℂ) × (Fin 2 → ℂ) := fun ζ =>
    ((Φ ζ).prodMap (.id ℂ _)).comp (F (coreProjection i (ι' ζ)))
  have hν : ∀ ζ w, differentialAt (d := 2 * (n + 1)) ι (j ζ) (ν ζ w).1 =
      coreVector i η (ι' ζ) (F (coreProjection i (ι' ζ)) w).1 := fun ζ w => by
    obtain ⟨v, hv⟩ := h2 ζ w
    have h3 : (ν ζ w).1 = v := (congrArg (R (j ζ)) hv).symm.trans (hR _ v)
    rw [h3]
    exact hv
  -- smoothness
  have hFs : ContDiff ℝ ∞ fun p : Slice n × (Fin 4 → ℂ) => F (coreProjection i p.1) p.2 :=
    hF.comp ((((contDiff_coreProjection i).restrict_scalars ℝ).of_le le_top).prodMap contDiff_id)
  have hFs' : ContMDiff (𝓘(ℝ, Fin (2 * n) → ℂ).prod 𝓘(ℝ, Fin 4 → ℂ))
      𝓘(ℝ, Slice n × (Fin 4 → ℂ)) ∞ fun p : Z × (Fin 4 → ℂ) => (ι' p.1, p.2) :=
    (hι'.1.contMDiff.comp contMDiff_fst).prodMk_space contMDiff_snd
  have hjs : ContMDiff 𝓘(ℝ, Fin (2 * n) → ℂ) 𝓘(ℝ, Fin (2 * (n + 1)) → ℂ) ∞ j := by
    refine (ContMDiff.iff_comp_isImmersion hι.1.isImmersion).2 ⟨j.continuous, ?_⟩
    have h3 : ContDiff ℝ ∞ (clusterCore i η) :=
      (((contDiff_coreChart i).restrict_scalars ℝ).of_le le_top).comp
        (contDiff_id.prodMk ((((contDiff_coreProjection i).restrict_scalars ℝ).of_le
          le_top).const_smul _))
    rw [show ι ∘ j = clusterCore i η ∘ ι' from funext hj]
    exact h3.contMDiff.comp hι'.1.contMDiff
  have hπd : ∀ ζ, ι (j ζ) ∈ O → ∀ v, differentialAt (d := 2 * n) ι' (π (j ζ))
      (mfderiv 𝓘(ℝ, Fin (2 * (n + 1)) → ℂ) 𝓘(ℝ, Fin (2 * n) → ℂ) π (j ζ) v : Fin (2 * n) → ℂ) =
        (fderiv ℝ G (ι (j ζ)) (differentialAt (d := 2 * (n + 1)) ι (j ζ) v)).1 := fun ζ hζ v => by
    have ho := h.isOpen.preimage hι.1.contMDiff.continuous
    have h3 := ((hι'.1.contMDiff (π (j ζ))).mdifferentiableAt (by simp)).hasMFDerivAt.comp (j ζ)
      (((contMDiffOn_of_ambient hι' hι h.isOpen h.contDiffOn.fst hπ).contMDiffAt
        (ho.mem_nhds hζ)).mdifferentiableAt (by simp)).hasMFDerivAt
    have h4 := ((h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hζ)).differentiableAt
      (by simp)).hasFDerivAt.fst
    exact DFunLike.congr_fun (hasMFDerivAt_unique h3 ((hasMFDerivAt_comp_embedding hι
      h4).congr_of_eventuallyEq ((ho.eventually_mem hζ).mono hπ))) v
  have hG : ∀ ζ, ι (j ζ) ∈ O → ∀ m, fderiv ℝ G (ι (j ζ)) (coreVector i η (ι' ζ) m) = (0, m) :=
    fun ζ hζ m => by
      rw [hj] at hζ ⊢
      exact h.fderiv_coreVector hi hη.ne' hη' (hz ζ) hζ m
  -- the normal tangent vectors of the sphere bundles
  have himage : ∀ {ε : ℝ} {U : Set (Slice n)}, ε = 1 ∨ ε = -1 → U ⊆ fibre n (withPoint i 0) →
      LiesInRegion i O G ε η U → ∀ ζ, j ζ ∈ ι ⁻¹' clusterSphere i ε η U →
        Φ ζ '' {m | ∃ b, coreProjection i (ι' ζ) * b * (1 - coreProjection i (ι' ζ)) = b ∧
          m = b + ε • blockAdjoint (coreProjection i (ι' ζ)) b} =
        {v : Fin (2 * (n + 1)) → ℂ | v ∈ tangentVectors (ι ⁻¹' clusterSphere i ε η U) (j ζ) ∧
          (mfderiv 𝓘(ℝ, Fin (2 * (n + 1)) → ℂ) 𝓘(ℝ, Fin (2 * n) → ℂ) π (j ζ) v :
            Fin (2 * n) → ℂ) = 0} := by
    intro ε U hε hU hK ζ hζ
    obtain ⟨hO, hQ, -⟩ := hK _ hζ
    have hO' : clusterCore i η (ι' ζ) ∈ O := hj ζ ▸ hO
    rw [hj, h.apply_clusterCore hi hη.ne' hη' (hz ζ) hO'] at hQ
    ext v
    constructor
    · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
      obtain ⟨v, hv, hv'⟩ := exists_mem_tangentVectors_clusterSphere hi hη hε hU hQ hι hr (hj ζ) hb
      have h3 : Φ ζ (b + ε • blockAdjoint (coreProjection i (ι' ζ)) b) = v :=
        (congrArg (R (j ζ)) hv').symm.trans (hR _ v)
      rw [h3]
      refine ⟨hv, injective_mfderiv_of_isKahlerEmbedding hι' (π (j ζ)) ((hπd ζ hO _).trans ?_)⟩
      rw [hv', hG ζ hO]
      exact (map_zero _).symm
    · rintro ⟨hv, hv0⟩
      have h3 := differentialAt_mem_tangent hι hv
      rw [hj] at h3
      obtain ⟨-, h4, h5, h6⟩ := h.fderiv_of_mem_tangent hi hη hη' hU hK hQ h3
      have h7 := ((h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hO')).differentiableAt
        (by simp)).hasFDerivAt.fst.fderiv
      have h8 := hπd ζ hO v
      rw [hv0, hj] at h8
      have h9 := h6 ((DFunLike.congr_fun h7 _).trans (h8.symm.trans (map_zero _)))
      rw [h4, ← coreVector_apply] at h9
      exact ⟨_, ⟨_, h5, rfl⟩, (congrArg (R (j ζ)) h9).trans (hR _ v)⟩
  refine ⟨ν, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (contMDiffOn_mk_of_differentialAt hι (hjs.comp contMDiff_fst).contMDiffOn ?_)
    simp only [hν]
    exact (((contDiff_coreVector i η).comp (contDiff_fst.prodMk
      (contDiff_fst.comp hFs))).contMDiff.comp hFs').contMDiffOn
  · exact ((contDiff_snd.comp hFs).contMDiff.comp hFs').contMDiffOn
  · intro ζ hζ w
    refine injective_mfderiv_of_isKahlerEmbedding hι' (π (j ζ)) ((hπd ζ hζ _).trans ?_)
    rw [hν, hG ζ hζ]
    exact (map_zero _).symm
  · intro ζ hζ z N hN hzN w
    have hζ' : clusterCore i η (ι' ζ) ∈ O := hj ζ ▸ hζ
    obtain ⟨U, L, hU, hL, hUL⟩ := h.hasFDerivAt_mixedBlocks hi hη.ne' hη' (hz ζ) hζ'
    have hG0 := h.apply_clusterCore hi hη.ne' hη' (hz ζ) hζ'
    have hPP := mul_self_of_trace_eq_one (hP ζ).1 (hP ζ).2
    rw [← hj] at hU hL hG0
    have h3 := hasDerivAt_comp_chart_line (hzN.hasMFDerivAt hN) (ν ζ w).1
    have h4 := (hasDerivAt_comp_chart_line (hasMFDerivAt_comp_embedding hι hU)
      (ν ζ w).1).congr_deriv ((congrArg U (hν ζ w)).trans (hUL _).1)
    have h5 := (hasDerivAt_comp_chart_line (hasMFDerivAt_comp_embedding hι hL)
      (ν ζ w).1).congr_deriv ((congrArg L (hν ζ w)).trans (hUL _).2)
    have h6 := trace_mul_eq_of_hasDerivAt (c := (η : ℂ) ^ 2) h3 h4 h5 ?_ ?_ ?_ ?_
    · refine (congrArg (· + _) ?_).trans ((hF' ζ).2.1 w)
      rw [h6, neg_mul, neg_neg]
      exact (mul_div_cancel_left₀ _ (pow_ne_zero 2 (Complex.ofReal_ne_zero.2 hη.ne'))).symm
    · rw [zero_smul, add_zero, extChartAt_to_inv]
      exact (hzN.mem_range_iff _ hN).1 (mem_range_self ζ)
    · rw [zero_smul, add_zero, extChartAt_to_inv, upperBlock, hG0]
      simp [hPP, mul_one_sub_self hPP]
    · rw [zero_smul, add_zero, extChartAt_to_inv, lowerBlock, hG0]
      simp [one_sub_mul_self hPP]
    · have ho := hzN.isProductRegion.isOpen.inter (h.isOpen.preimage hι.1.contMDiff.continuous)
      have h6 : Tendsto (fun t : ℝ => (extChartAt 𝓘(ℝ, Fin (2 * (n + 1)) → ℂ) (j ζ)).symm
          (extChartAt 𝓘(ℝ, Fin (2 * (n + 1)) → ℂ) (j ζ) (j ζ) + t • (ν ζ w).1)) (𝓝 0)
          (𝓝 (j ζ)) := by
        have h7 := continuousAt_extChartAt_symm (I := 𝓘(ℝ, Fin (2 * (n + 1)) → ℂ)) (j ζ)
        have h8 : Continuous fun t : ℝ =>
            extChartAt 𝓘(ℝ, Fin (2 * (n + 1)) → ℂ) (j ζ) (j ζ) + t • (ν ζ w).1 := by fun_prop
        have h9 := h7.tendsto.comp (h8.tendsto' 0 _ (by rw [zero_smul, add_zero]))
        rwa [extChartAt_to_inv] at h9
      filter_upwards [h6.eventually (ho.mem_nhds ⟨hN, hζ⟩)] with t ht
      generalize (extChartAt 𝓘(ℝ, Fin (2 * (n + 1)) → ℂ) (j ζ)).symm
        (extChartAt 𝓘(ℝ, Fin (2 * (n + 1)) → ℂ) (j ζ) (j ζ) + t • (ν ζ w).1) = x at ht ⊢
      obtain ⟨hxN, hxO⟩ := ht
      have hx : ι x ∈ fibre (n + 1) (insertPair (withPoint i (-η : ℂ)) 0 (η : ℂ)) :=
        hr ▸ mem_range_self x
      have hQ := h.mem_fibre η _ ⟨hxO, hx⟩
      obtain ⟨h7, h8⟩ := coreProjection_spec hi hQ
      rw [← h.coreChart_apply _ hxO] at hx
      obtain ⟨h9, h10⟩ := (coreChart_mem_fibre_iff hi hQ _).1 hx
      have h11 := trace_mixed_mul_mixed h7 h8 h10
      rw [h9] at h11
      rw [← hzN.apply_eq x hxN]
      exact h11
  · intro ζ hζ
    have h3 : (ν ζ : (Fin 4 → ℂ) → _) = Prod.map (Φ ζ) id ∘ F (coreProjection i (ι' ζ)) := rfl
    rw [h3, image_comp, (hF' ζ).2.2, prodMap_image_prod, image_id, ← himage (.inl rfl) hS hKS ζ hζ]
    simp only [one_smul]
  · intro ζ hζ
    have h3 : (ν ζ : (Fin 4 → ℂ) → _) = Prod.map (Φ ζ) id ∘ F (coreProjection i (ι' ζ)) := rfl
    have h4 : F (coreProjection i (ι' ζ)) '' realVectors 4 =
        {m | ∃ b, coreProjection i (ι' ζ) * b * (1 - coreProjection i (ι' ζ)) = b ∧
          m = b + (-1 : ℝ) • blockAdjoint (coreProjection i (ι' ζ)) b} ×ˢ realVectors 2 := by
      rw [← image_smul_imaginaryVectors, image_comm (f' := F (coreProjection i (ι' ζ)))
        (g' := fun p => Complex.I • p) fun w => map_smul _ _ _, (hF' ζ).2.2,
        ← image_smul_imaginaryVectors, ← image_smul_add_blockAdjoint, ← prodMap_image_prod]
      rfl
    rw [h3, image_comp, h4, prodMap_image_prod, image_id, himage (.inr rfl) hT hKT ζ hζ]

end SeidelSmith
