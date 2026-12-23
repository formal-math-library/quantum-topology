import Canon.Bridge.Proofs.Manifold3.HeegaardSplitting
import Canon.Lemmas.Checks.Heegaard.ComplexOrientation
import Canon.Lemmas.Links3.Proofs.Heegaard.PointedDiagram
import Canon.Lemmas.Links3.Proofs.Manifold.BoundaryOrientation

/-!
# The normal orientation of a Heegaard surface

A Heegaard surface of an oriented 3-manifold is oriented as the boundary of the lower side: a vector
pointing to the upper side, followed by a positive frame of the surface, is positive. This can be
asked of one straight normal direction at every point, on a smooth surface, or of all paths that
enter the upper side, on a Riemann surface. The two say the same.

## Main results

* `Published3.Links.Heegaard.isSurfaceComplexStructure_iff`: the two conditions agree.
-/

open Set Filter Function Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.Heegaard

open Canon Canon.Floer.Heegaard Sutured.Nice HeegaardFloer

/-- Two bases of space with the same two last vectors have the same orientation as soon as their
first vectors lie on one side of the plane of these two. -/
theorem orientation_eq_of_height {E : Type*} [AddCommGroup E] [Module ℝ E] {h : E →ₗ[ℝ] ℝ}
    (hh : h ≠ 0) {B B' : Basis (Fin 3) ℝ E} (h1 : B' 1 = B 1) (h2 : B' 2 = B 2)
    (hB1 : h (B 1) = 0) (hB2 : h (B 2) = 0) (hB : 0 ≤ h (B 0)) (hB' : 0 ≤ h (B' 0)) :
    B.orientation = B'.orientation := by
  have hpos : ∀ {C : Basis (Fin 3) ℝ E}, h (C 1) = 0 → h (C 2) = 0 → 0 ≤ h (C 0) → 0 < h (C 0) :=
    fun {C} hC1 hC2 hC => hC.lt_of_ne' fun h0 => hh (C.ext fun i => by
      fin_cases i
      exacts [h0, hC1, hC2])
  refine (B.orientation_eq_iff_det_pos B').2 ?_
  have hr := congrArg h (B.sum_repr (B' 0))
  simp only [Fin.sum_univ_three, map_add, map_smul, hB1, hB2, smul_eq_mul, mul_zero,
    add_zero] at hr
  have hd : B.det B' = B.repr (B' 0) 0 := by
    rw [Basis.det_apply, Matrix.det_fin_three]
    simp [Basis.toMatrix_apply, h1, h2]
  rw [hd]
  exact pos_of_mul_pos_left (hr ▸ hpos (h1 ▸ hB1) (h2 ▸ hB2) hB') hB

/-- A vector off a plane, followed by a basis of this plane, is a basis of space. -/
theorem exists_basis_of_height {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F]
    [Module ℝ F] (hE : finrank ℝ E = 3) {h : E →ₗ[ℝ] ℝ} {L : F →ₗ[ℝ] E} (hL : Injective L)
    (hhL : ∀ v, h (L v) = 0) (b : Basis (Fin 2) ℝ F) {ν : E} (hν : h ν ≠ 0) :
    ∃ B : Basis (Fin 3) ℝ E, B 0 = ν ∧ B 1 = L (b 0) ∧ B 2 = L (b 1) := by
  have hli : LinearIndependent ℝ (Fin.cons ν (L ∘ b) : Fin 3 → E) := by
    refine linearIndependent_finCons.2 ⟨b.linearIndependent.map' L (LinearMap.ker_eq_bot.2 hL),
      fun hmem => hν ?_⟩
    have hle : Submodule.span ℝ (range (L ∘ b)) ≤ LinearMap.ker h :=
      Submodule.span_le.2 (range_subset_iff.2 fun i => hhL (b i))
    exact hle hmem
  have := Module.finite_of_finrank_eq_succ hE
  refine ⟨basisOfLinearIndependentOfCardEqFinrank hli (by simp [hE]), ?_, ?_, ?_⟩
  all_goals rw [coe_basisOfLinearIndependentOfCardEqFinrank]; rfl

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {g : ℕ} {U V : Set M}

/-- Near a point of a smooth Heegaard surface, a function with non-zero derivative at this point
tells the two sides apart. -/
theorem exists_height {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]
    {ι : S → M} (hs : Manifold3.IsHeegaardSplitting g U V)
    (hι : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι) (hr : range ι = U ∩ V) (x : S) :
    ∃ (G : EuclideanSpace ℝ (Fin 3) → ℝ) (h : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ), h ≠ 0 ∧
      HasFDerivAt G h (extChartAt (𝓡 3) (ι x) (ι x)) ∧
      ∀ᶠ v in 𝓝 (extChartAt (𝓡 3) (ι x) (ι x)),
        ((extChartAt (𝓡 3) (ι x)).symm v ∈ U ↔ G v ≤ 0) ∧
          ((extChartAt (𝓡 3) (ι x)).symm v ∈ V ↔ 0 ≤ G v) := by
  obtain ⟨ψ, hψ, -, h0, -, hiff⟩ := FloerAnalysis.exists_ball_inter_range hι.isEmbedding
    hι.contMDiff (hι.isImmersion.injective_mfderiv (by simp)) x univ_mem
  rw [hr] at hiff
  set χ := extChartAt (𝓡 3) (ι x)
  let e := (hψ 0).localInverse
  have hx : ι x ∈ e.source := h0 ▸ (hψ 0).localInverse_mem_source
  have hχ : χ.symm (χ (ι x)) = ι x := extChartAt_to_inv (ι x)
  -- the coordinates of the ball
  let K : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun v => e (χ.symm v)
  have hKψ : ∀ᶠ v in 𝓝 (χ (ι x)), ψ (K v) = χ.symm v := by
    filter_upwards [(continuousAt_extChartAt_symm (I := 𝓡 3) (ι x)).preimage_mem_nhds
      (e.open_source.mem_nhds (hχ.symm ▸ hx))] with v hv
    exact (hψ 0).localInverse_right_inv hv
  have hK : HasFDerivAt K (fderiv ℝ K (χ (ι x))) (χ (ι x)) := by
    refine DifferentiableAt.hasFDerivAt (ContDiffAt.differentiableAt (n := ∞)
      (contMDiffAt_iff_contDiffAt.1 ?_) (by simp))
    exact ContMDiffAt.comp _ ((hψ 0).localInverse_contMDiffOn.contMDiffAt
      (e.open_source.mem_nhds (hχ.symm ▸ hx))) ((contMDiffOn_extChartAt_symm (ι x)).contMDiffAt
        (extChartAt_target_mem_nhds _))
  have hd : HasFDerivAt (fun v => K v 2)
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).comp (fderiv ℝ K (χ (ι x)))) (χ (ι x)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp _ hK
  have hne : (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).comp (fderiv ℝ K (χ (ι x))) ≠ 0 := by
    have h1 : DifferentiableAt ℝ (fun v => χ (ψ v)) 0 := by
      refine ContDiffAt.differentiableAt (n := ∞) (contMDiffAt_iff_contDiffAt.1 ?_) (by simp)
      exact ContMDiffAt.comp_of_eq contMDiffAt_extChartAt (hψ.contMDiff 0) h0
    have h2 : K ∘ (fun v => χ (ψ v)) =ᶠ[𝓝 0] id := by
      filter_upwards [(hψ 0).localInverse_eventuallyEq_left,
        hψ.contMDiff.continuous.continuousAt.eventually_mem (show χ.source ∈ 𝓝 (ψ 0) from by
          rw [h0]
          exact extChartAt_source_mem_nhds _)] with v hv hv'
      exact (congrArg e (χ.left_inv hv')).trans hv
    have hK' : HasFDerivAt K (fderiv ℝ K (χ (ι x))) (χ (ψ 0)) := by rwa [h0]
    have h3 := (hK'.comp (0 : EuclideanSpace ℝ (Fin 3)) h1.hasFDerivAt).unique
      ((hasFDerivAt_id 0).congr_of_eventuallyEq h2)
    intro h4
    have h5 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2)
      (DFunLike.congr_fun h3 (EuclideanSpace.single 2 1))
    have h6 := DFunLike.congr_fun h4
      (fderiv ℝ (fun v => χ (ψ v)) 0 (EuclideanSpace.single 2 1))
    simp at h5
    exact one_ne_zero (h5.symm.trans h6)
  rcases FloerAnalysis.sides_of_ball_inter_range hs hψ hiff with hsd | hsd
  · refine ⟨_, _, hne, hd, hKψ.mono fun v hv => ?_⟩
    rw [← hv]
    exact hsd _
  · refine ⟨_, _, neg_ne_zero.2 hne, hd.neg, hKψ.mono fun v hv => ?_⟩
    rw [← hv, Pi.neg_apply, neg_nonpos, neg_nonneg]
    exact hsd _

/-- At a point of a smooth Heegaard surface some linear form vanishes on the surface and is not
negative on the velocities of the paths that enter the upper side; where it is positive, straight
lines cross from the lower side to the upper. -/
theorem exists_heightForm {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℝ, ℂ) ∞ S] {ι : S → M} (hs : Manifold3.IsHeegaardSplitting g U V)
    (hι : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι) (hr : range ι = U ∩ V) (x : S) :
    ∃ h : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ, h ≠ 0 ∧
      (∀ v, h (differential 𝓘(ℝ, ℂ) (𝓡 3) ι x v) = 0) ∧
      (∀ (c : ℝ → M) (w : EuclideanSpace ℝ (Fin 3)), ContinuousAt c 0 → c 0 = ι x →
        (∀ᶠ t in 𝓝[>] 0, c t ∈ V) →
        HasDerivAt (fun t => extChartAt (𝓡 3) (ι x) (c t)) w 0 → 0 ≤ h w) ∧
      ∀ ν, 0 < h ν →
        (∀ᶠ t : ℝ in 𝓝[>] 0, (extChartAt (𝓡 3) (ι x)).symm
          (extChartAt (𝓡 3) (ι x) (ι x) + t • ν) ∈ V \ U) ∧
        ∀ᶠ t : ℝ in 𝓝[<] 0, (extChartAt (𝓡 3) (ι x)).symm
          (extChartAt (𝓡 3) (ι x) (ι x) + t • ν) ∈ U \ V := by
  obtain ⟨G, h, h0, hG, hUV⟩ := exists_height hs hι hr x
  set χ := extChartAt (𝓡 3) (ι x)
  have hχ : ∀ᶠ z in 𝓝 (ι x), (z ∈ U ↔ G (χ z) ≤ 0) ∧ (z ∈ V ↔ 0 ≤ G (χ z)) := by
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 3) (ι x),
      (continuousAt_extChartAt (I := 𝓡 3) (ι x)).eventually hUV] with z hz hz'
    rwa [χ.left_inv hz] at hz'
  have hzero : ∀ᶠ z in 𝓝 x, G (χ (ι z)) = 0 := by
    filter_upwards [hι.isEmbedding.continuous.continuousAt.eventually hχ] with z hz
    have h1 : ι z ∈ U ∩ V := hr ▸ mem_range_self z
    exact le_antisymm (hz.1.1 h1.1) (hz.2.1 h1.2)
  refine ⟨h, h0, fun v => ?_, fun c w hc hc0 hcV hw => ?_, fun ν hν => ?_⟩
  · have h1 : HasFDerivWithinAt (writtenInExtChartAt 𝓘(ℝ, ℂ) (𝓡 3) x ι)
        (differential 𝓘(ℝ, ℂ) (𝓡 3) ι x) (range 𝓘(ℝ, ℂ)) (extChartAt 𝓘(ℝ, ℂ) x x) :=
      (hι.contMDiff.mdifferentiable (by simp) x).hasMFDerivAt.2
    rw [modelWithCornersSelf_coe, range_id, hasFDerivWithinAt_univ] at h1
    have h2 : χ (ι x) = writtenInExtChartAt 𝓘(ℝ, ℂ) (𝓡 3) x ι (extChartAt 𝓘(ℝ, ℂ) x x) :=
      congrArg (fun z => χ (ι z)) (extChartAt_to_inv x).symm
    refine DFunLike.congr_fun (((h2 ▸ hG).comp _ h1).unique
      ((hasFDerivAt_const (0 : ℝ) _).congr_of_eventuallyEq ?_)) v
    exact (continuousAt_extChartAt_symm (I := 𝓘(ℝ, ℂ)) x).eventually
      (by rwa [extChartAt_to_inv])
  · refine Checks.Heegaard.deriv_nonneg_of_eventually_nonneg
      (f := fun t => G (χ (c t))) ?_ ?_ ?_
    · exact hG.comp_hasDerivAt_of_eq (0 : ℝ) hw (congrArg χ hc0).symm
    · simp only [hc0]
      exact hzero.self_of_nhds
    · filter_upwards [nhdsWithin_le_nhds (hc.eventually (by rwa [hc0])), hcV] with t h1 h2
      exact h1.2.1 h2
  · have hl : HasDerivAt (fun t : ℝ => χ (ι x) + t • ν) ν 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ν).const_add (χ (ι x))
    have hd := hG.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
    have hsign := eventually_nhdsWithin_sign_eq_of_deriv_pos (hν.trans_eq hd.deriv.symm)
      (by simpa using hzero.self_of_nhds)
    have hside : ∀ᶠ t : ℝ in 𝓝 0, (χ.symm (χ (ι x) + t • ν) ∈ U ↔ G (χ (ι x) + t • ν) ≤ 0) ∧
        (χ.symm (χ (ι x) + t • ν) ∈ V ↔ 0 ≤ G (χ (ι x) + t • ν)) :=
      hl.continuousAt.eventually (show ∀ᶠ v in 𝓝 (χ (ι x) + (0 : ℝ) • ν), _ from by
        rwa [zero_smul, add_zero])
    constructor
    · filter_upwards [nhdsWithin_le_nhds hsign, nhdsWithin_le_nhds hside, self_mem_nhdsWithin]
        with t h1 h2 (h3 : 0 < t)
      rw [sub_zero, sign_pos h3, sign_eq_one_iff] at h1
      exact ⟨h2.2.2 h1.le, fun h4 => (h2.1.1 h4).not_gt h1⟩
    · filter_upwards [nhdsWithin_le_nhds hsign, nhdsWithin_le_nhds hside, self_mem_nhdsWithin]
        with t h1 h2 (h3 : t < 0)
      rw [sub_zero, sign_neg h3, sign_eq_neg_one_iff] at h1
      exact ⟨h2.1.2 h1.le, fun h4 => (h2.2.1 h4).not_gt h1⟩

/-- A diffeomorphism followed by a smooth embedding is a smooth embedding. -/
theorem isSmoothEmbedding_comp_diffeomorph {E E' E'' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
    {X Y N : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
    [TopologicalSpace Y] [ChartedSpace E' Y] [IsManifold 𝓘(ℝ, E') ∞ Y]
    [TopologicalSpace N] [ChartedSpace E'' N] [IsManifold 𝓘(ℝ, E'') ∞ N] {f : Y → N}
    (hf : Manifold.IsSmoothEmbedding 𝓘(ℝ, E') 𝓘(ℝ, E'') ∞ f) (e : X ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E')⟯ Y) :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, E'') ∞ (f ∘ e) := by
  refine ⟨Manifold.isImmersion_of_injective_mfderiv (by simp) (hf.contMDiff.comp e.contMDiff)
    fun x => ?_, hf.isEmbedding.comp e.toHomeomorph.isEmbedding⟩
  rw [mfderiv_comp x (hf.contMDiff.mdifferentiable (by simp) _)
    (e.contMDiff.mdifferentiable (by simp) x)]
  refine (hf.isImmersion.injective_mfderiv (by simp) (e x)).comp
    (f := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') e x) ?_
  rw [← e.mfderivToContinuousLinearEquiv_coe (by simp)]
  exact (e.mfderivToContinuousLinearEquiv (by simp) x).injective

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- The differential of a map of a smooth surface, read on a diffeomorphic Riemann surface. -/
theorem differential_eq {X S : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [TopologicalSpace S] [ChartedSpace ℂ S]
    {Φ : X ≃ₘ⟮𝓡 2, 𝓘(ℝ, ℂ)⟯ S} {ι : X → M} (hι : ContMDiff (𝓡 2) (𝓡 3) ∞ ι) (x : S)
    (u : EuclideanSpace ℝ (Fin 2)) :
    differential (𝓡 2) (𝓡 3) ι (Φ.symm x) u = differential 𝓘(ℝ, ℂ) (𝓡 3) (ι ∘ Φ.symm) x
      (differential (𝓡 2) 𝓘(ℝ, ℂ) Φ (Φ.symm x) u) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 3) (ι ∘ Φ.symm) (Φ (Φ.symm x)) :=
    (hι.comp Φ.symm.contMDiff).mdifferentiable (by simp) _
  have h2 := h1.hasMFDerivAt.comp _ (Φ.contMDiff.mdifferentiable (by simp) (Φ.symm x)).hasMFDerivAt
  rw [show (ι ∘ Φ.symm) ∘ Φ = ι from funext fun z => congrArg ι (Φ.symm_apply_apply z)] at h2
  have h3 : ∀ z, z = x → ∀ w : ℂ, (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (ι ∘ Φ.symm) z w :
      EuclideanSpace ℝ (Fin 3)) = mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (ι ∘ Φ.symm) x w := by
    rintro _ rfl _
    rfl
  exact (DFunLike.congr_fun h2.mfderiv u).trans (h3 _ (Φ.apply_symm_apply x) _)

section Surface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X] {oX : Canon.ManifoldOrientation (𝓡 2) X}
  {o : Canon.ManifoldOrientation (𝓡 3) M}
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [PreconnectedSpace S] {Φ : X ≃ₘ⟮𝓡 2, 𝓘(ℝ, ℂ)⟯ S} {ι : X → M}

/-- Positive frames of a Riemann surface come from positive frames of the oriented smooth surface
that underlies it. -/
theorem exists_basis_orientation_eq
    (hΦ : IsOrientationPreserving oX (wholeFrame S).orientation (Φ.trans (toPlane S))) (y : X)
    {v v' : ℂ} (hv : 0 < ((starRingEnd ℂ) v * v').im) :
    ∃ b : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)),
      (b.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)).orientation = oX.orient y ∧
        differential (𝓡 2) 𝓘(ℝ, ℂ) Φ y (b 0) = v ∧ differential (𝓡 2) 𝓘(ℝ, ℂ) Φ y (b 1) = v' := by
  have hdet : Complex.basisOneI.det ![v, v'] = ((starRingEnd ℂ) v * v').im := by
    rw [Basis.det_apply, Matrix.det_fin_two]
    simp [Basis.toMatrix_apply]
    ring
  obtain ⟨hli, hsp⟩ := Complex.basisOneI.is_basis_iff_det.2 (hdet ▸ hv.ne'.isUnit)
  let w := Basis.mk hli hsp.ge
  let T : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ := Φ.mfderivToContinuousLinearEquiv (by simp) y
  have hT : ∀ u, differential (𝓡 2) 𝓘(ℝ, ℂ) Φ y (T.symm u) = u := fun u => T.apply_symm_apply u
  refine ⟨w.map T.symm.toLinearEquiv, ?_, ?_, ?_⟩
  · obtain ⟨h0, h⟩ := hΦ y
    refine ((isPositiveFrame_basis_iff _ _).1 ((h _).2 ?_)).symm
    have hd : ∀ u, differential (𝓡 2) (𝓡 2) (toPlane S ∘ Φ) y (T.symm u) =
        Frame.toPlane u := fun u => by
      have h1 := ((hasMFDerivAt_toPlane (Φ y)).comp y
        (Φ.contMDiff.mdifferentiable (by simp) y).hasMFDerivAt).mfderiv
      exact (DFunLike.congr_fun h1 (T.symm u)).trans (congrArg Frame.toPlane (hT u))
    change IsPositiveFrame (euclideanOrientation 2) _
    rw [euclideanOrientation, Basis.isPositiveFrame_orientation, Basis.det_reindex]
    refine hv.trans_eq ?_
    rw [Basis.det_apply, Matrix.det_fin_two]
    simp [Basis.toMatrix_apply, frameMap, hd, w, Frame.toPlane]
    ring
  · simp [hT, w]
  · simp [hT, w]

omit [T2Space M] in
/-- A vector off the surface, followed by the image of a positive frame of the Riemann surface, is a
frame that decides on the orientation. -/
theorem exists_basis_preservesOrientation_iff
    (hΦ : IsOrientationPreserving oX (wholeFrame S).orientation (Φ.trans (toPlane S)))
    (hι : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ ι) (x : S)
    {h : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (hT : ∀ v, h (differential 𝓘(ℝ, ℂ) (𝓡 3) (ι ∘ Φ.symm) x v) = 0)
    {ν : EuclideanSpace ℝ (Fin 3)} (hν : h ν ≠ 0) {v v' : ℂ}
    (hv : 0 < ((starRingEnd ℂ) v * v').im) :
    ∃ B : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)), B 0 = ν ∧
      B 1 = differential 𝓘(ℝ, ℂ) (𝓡 3) (ι ∘ Φ.symm) x v ∧
      B 2 = differential 𝓘(ℝ, ℂ) (𝓡 3) (ι ∘ Φ.symm) x v' ∧
      (PreservesOrientation (normalFirstMap (𝓡 3) (𝓡 2) ι (Φ.symm x) ν).toLinearMap
          (prodOrientation realOrientation (oX.orient (Φ.symm x))) (o.orient (ι (Φ.symm x))) ↔
        (B.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)).orientation =
          o.orient (ι (Φ.symm x))) := by
  set L := differential (𝓡 2) (𝓡 3) ι (Φ.symm x) with hL
  have hchain := differential_eq (Φ := Φ) hι.contMDiff x
  obtain ⟨b, hb, hb0, hb1⟩ := exists_basis_orientation_eq hΦ (Φ.symm x) hv
  obtain ⟨B, hB0, hB1, hB2⟩ := exists_basis_of_height finrank_euclideanSpace_fin
    (h := h.toLinearMap) (L := L.toLinearMap) (hι.isImmersion.injective_mfderiv (by simp) _)
    (fun u => (congrArg h (hchain u)).trans (hT _)) b hν
  refine ⟨B, hB0, hB1.trans ((hchain _).trans (by rw [hb0])),
    hB2.trans ((hchain _).trans (by rw [hb1])), ?_⟩
  refine (BoundaryOrientation.preservesOrientation_normal_iff L _ _ (by simp)
    (b.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm))
    (B.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)) ?_ ?_).trans
      (iff_true_left hb)
  · exact (B.reindex_apply _ _).trans hB0
  · intro i
    obtain ⟨j, rfl⟩ := (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm).surjective i
    rw [b.reindex_apply, B.reindex_apply, Equiv.symm_apply_apply]
    fin_cases j
    exacts [hB1, hB2]

/-- **The orientation of a Heegaard surface.** A smooth surface is embedded as the Heegaard surface
of a splitting, and at every point a straight direction from the lower side to the upper, followed
by a positive frame of the surface, is positive, exactly when the Riemann surface on it is a complex
structure on the Heegaard surface. -/
theorem isSurfaceComplexStructure_iff
    (hΦ : IsOrientationPreserving oX (wholeFrame S).orientation (Φ.trans (toPlane S))) :
    IsSurfaceComplexStructure (Manifold.Orientation.ofOther o) g U V (ι ∘ Φ.symm) ↔
      Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ ι ∧ Canon.IsHeegaardSplitting g U V ∧
        range ι = U ∩ V ∧ ∀ y, ∃ ν : EuclideanSpace ℝ (Fin 3),
          (∀ᶠ t : ℝ in 𝓝[>] 0, (extChartAt (𝓡 3) (ι y)).symm
            (extChartAt (𝓡 3) (ι y) (ι y) + t • ν) ∈ V \ U) ∧
          (∀ᶠ t : ℝ in 𝓝[<] 0, (extChartAt (𝓡 3) (ι y)).symm
            (extChartAt (𝓡 3) (ι y) (ι y) + t • ν) ∈ U \ V) ∧
          PreservesOrientation (normalFirstMap (𝓡 3) (𝓡 2) ι y ν).toLinearMap
            (prodOrientation realOrientation (oX.orient y)) (o.orient (ι y)) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := SmoothEmbedding.isManifold_real S
  have hr : range (ι ∘ Φ.symm) = range ι := Φ.symm.surjective.range_comp ι
  have he : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓡 3) ∞ (ι ∘ Φ.symm) ↔
      Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ ι :=
    ⟨fun h => by
      simpa [comp_def] using isSmoothEmbedding_comp_diffeomorph h Φ,
      fun h => isSmoothEmbedding_comp_diffeomorph h Φ.symm⟩
  have hline : ∀ {p : M} (ν : EuclideanSpace ℝ (Fin 3)),
      ContinuousAt (fun t : ℝ => (extChartAt (𝓡 3) p).symm (extChartAt (𝓡 3) p p + t • ν)) 0 ∧
      (extChartAt (𝓡 3) p).symm (extChartAt (𝓡 3) p p + (0 : ℝ) • ν) = p ∧
      HasDerivAt (fun t : ℝ => extChartAt (𝓡 3) p
        ((extChartAt (𝓡 3) p).symm (extChartAt (𝓡 3) p p + t • ν))) ν 0 := fun {p} ν => by
    have h0 : extChartAt (𝓡 3) p p + (0 : ℝ) • ν = extChartAt (𝓡 3) p p := by simp
    have h1 : HasDerivAt (fun t : ℝ => extChartAt (𝓡 3) p p + t • ν) ν 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ν).const_add (extChartAt (𝓡 3) p p)
    refine ⟨ContinuousAt.comp_of_eq (continuousAt_extChartAt_symm p) h1.continuousAt h0,
      (congrArg _ h0).trans (extChartAt_to_inv p), h1.congr_of_eventuallyEq ?_⟩
    filter_upwards [h1.continuousAt.eventually_mem
      (by
        rw [h0]
        exact extChartAt_target_mem_nhds p)] with t ht
    exact (extChartAt (𝓡 3) p).right_inv ht
  rw [Checks.Heegaard.isSurfaceComplexStructure_iff, he, hr]
  constructor
  · rintro ⟨hs, hι, hUV, hc⟩
    refine ⟨hι, Bridge.isHeegaardSplitting_iff_other.1 hs, hUV, fun y => ?_⟩
    obtain ⟨x, rfl⟩ := Φ.symm.surjective y
    obtain ⟨h, h0, hT, -, hν⟩ := exists_heightForm hs (he.2 hι) (hr.trans hUV) x
    obtain ⟨u, hu⟩ := DFunLike.ne_iff.1 h0
    have hpos : 0 < h (h u • u) := by
      rw [map_smul]
      exact mul_self_pos.2 hu
    refine ⟨h u • u, (hν _ hpos).1, (hν _ hpos).2, ?_⟩
    obtain ⟨B, hB0, hB1, hB2, hB⟩ := exists_basis_preservesOrientation_iff (o := o) hΦ hι x hT
      hpos.ne' (v := 1) (v' := Complex.I) (by simp)
    refine hB.2 (hc x 1 Complex.I (fun t => (extChartAt (𝓡 3) (ι (Φ.symm x))).symm
      (extChartAt (𝓡 3) (ι (Φ.symm x)) (ι (Φ.symm x)) + t • (h u • u))) B (by simp) ?_ ?_ ?_ ?_
        hB1 hB2)
    · exact (hline _).1
    · exact (hline _).2.1
    · exact (hν _ hpos).1.mono fun _ => And.left
    · exact hB0 ▸ (hline _).2.2
  · rintro ⟨hι, hs, hUV, hc⟩
    have hs' := Bridge.isHeegaardSplitting_iff_other.2 hs
    refine ⟨hs', hι, hUV, fun x v v' c B hv hcc hc0 hcV hcd hB1 hB2 => ?_⟩
    obtain ⟨h, h0, hT, hpath, -⟩ := exists_heightForm hs' (he.2 hι) (hr.trans hUV) x
    obtain ⟨ν, hνV, -, hν⟩ := hc (Φ.symm x)
    have hν0 : h ν ≠ 0 := fun h1 => h0 (ContinuousLinearMap.ext fun w => by
      obtain ⟨⟨t, u⟩, rfl⟩ := hν.bijective.2 w
      simp [normalFirstMap, h1, differential_eq hι.contMDiff, hT])
    have hνpos := hpath _ _ (hline ν).1 (hline ν).2.1 (hνV.mono fun _ => And.left) (hline ν).2.2
    obtain ⟨B', hB0', hB1', hB2', hB'⟩ := exists_basis_preservesOrientation_iff (o := o) hΦ hι x hT
      hν0 hv
    refine Eq.trans ?_ (hB'.1 hν)
    rw [Basis.orientation_reindex, Basis.orientation_reindex]
    refine congrArg _ (orientation_eq_of_height (h := h.toLinearMap)
      (fun h1 => h0 (ContinuousLinearMap.coe_injective h1)) ?_ ?_ ?_ ?_ ?_ ?_)
    · exact hB1'.trans hB1.symm
    · exact hB2'.trans hB2.symm
    · exact (congrArg h hB1).trans (hT v)
    · exact (congrArg h hB2).trans (hT v')
    · exact hpath c _ hcc hc0 hcV hcd
    · exact hνpos.trans_eq (congrArg h hB0').symm

end Surface

end Published3.Links.Heegaard
