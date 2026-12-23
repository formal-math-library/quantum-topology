/-
The core of a handle, capped off in the 0-handle, in the coordinates of the handle cores.
-/
import Canon.Lemmas.Lasagna.HandleClass.Coordinates

/-!
# The core of a handle capped off by a surface

The coordinates of the handle cores are given by fillings by parallel cores, whose input balls
stand for what caps the cores off.  In place of such a filling one may take any closed surface
which is the core of the handle on a disc and lies in the 0-handle elsewhere: the core capped off
by a Seifert surface of the attaching circle, pushed into the 0-handle.

## Main results

* `Lasagna.IsHandleCoordinates.apply_eq_neg_degree`: the coordinates as degrees of maps to the
  sphere.
* `Lasagna.IsHandleCoordinates.apply_cappedCore`: the `i`-th core capped off is the `i`-th unit
  vector.
-/

open Set Metric Function Filter Topology Module AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace Lasagna

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {o : Manifold.Orientation (𝓡∂ 4) W} {T : Knot.Tube L}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W}

/-- On the 0-handle the reading of a handle does not take the values of the inner disc. -/
theorem IsHandleMaps.handleReading_ball_ne (h : IsHandleMaps o T g η) (l : Fin m)
    {p : EuclideanSpace ℝ (Fin 4)} (hp : ‖p‖ ≤ 1) {u : ℂ} (hu : ‖u‖ < 1) :
    handleReading T g η l 1 (g p) ≠ planeCollapse u := by
  obtain ⟨ρ, hρ, y, rfl⟩ : ∃ ρ ∈ Icc (0 : ℝ) 1, ∃ y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      p = ρ • (y : EuclideanSpace ℝ (Fin 4)) := by
    rcases eq_or_ne p 0 with h0 | h0
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, ⟨EuclideanSpace.single 0 1, by simp⟩, by simp [h0]⟩
    · exact ⟨‖p‖, ⟨norm_nonneg _, hp⟩, ⟨‖p‖⁻¹ • p, by simp [norm_smul, h0]⟩,
        (smul_inv_smul₀ (norm_ne_zero_iff.2 h0) p).symm⟩
  set s := ‖tubeGap T l y‖
  have hs : s ∈ Icc (0 : ℝ) 1 := ⟨norm_nonneg _, norm_tubeGap_le_one T l y⟩
  have he : tubeGap T l y = s • (Circle.exp (Complex.arg (tubeGap T l y)) : ℂ) := by
    rw [Circle.coe_exp, Complex.real_smul, Complex.norm_mul_exp_arg_mul_I]
  have hρs : ρ * s ≤ 1 := mul_le_one₀ hρ.2 hs.1 hs.2
  rw [h.handleReading_ball l 1 hρ, he, smul_smul, one_mul, gapMap_shrink_smul
    (sub_nonneg.2 hρ.2) (mul_nonneg hρ.1 hs.1) (by linarith) (Circle.norm_coe _)]
  intro e
  have hn := congrArg norm (eq_of_planeCollapse_eq (hu.trans one_lt_two) e)
  rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (by linarith [hρ.2])] at hn
  linarith [hρ.2]

variable [T2Space W] {κ : (singularHomologyB ℤ 2).obj (TopCat.of W) ≃ₗ[ℤ] (Fin m → ℤ)}

/-- The coordinates of the handle cores are the degrees of the readings of the handles, with the
sign `-1`. -/
theorem IsHandleCoordinates.apply_eq_neg_degree (hκ : IsHandleCoordinates o g η T κ)
    {o' : Manifold.Orientation (𝓡 2) S2}
    (ho' : ∀ u : ℂ, u ≠ 0 → ‖u‖ < 2 → planeOrientation.PreservesAt o' planeCollapse u)
    {μ : singularChain S2 2} (hμ : Manifold.IsFundamentalCycle o' μ)
    {ℓ : (singularChainComplexB ℤ S2).homology 2 →ₗ[ℤ] ℤ}
    (hℓ : ℓ (cycleClass ℤ (singularChainComplexB ℤ S2) 2
      ((singularChainLinearEquivFinsupp ℤ S2 2).symm μ)) = 1)
    (x : (singularHomologyB ℤ 2).obj (TopCat.of W)) (l : Fin m) :
    κ x l = -ℓ ((HomologicalComplex.homologyMap
      (singularChainMap ℤ (hκ.1.handleReadingMap l 1)) 2).hom x) := by
  classical
  obtain ⟨h, hex, hval⟩ := hκ
  let δ : (singularHomologyB ℤ 2).obj (TopCat.of W) →ₗ[ℤ] ℤ :=
    -(ℓ.comp (HomologicalComplex.homologyMap (singularChainMap ℤ (h.handleReadingMap l 1)) 2).hom)
  have key : δ.comp κ.symm.toLinearMap = LinearMap.proj l := by
    refine (Pi.basisFun ℤ (Fin m)).ext fun i => ?_
    obtain ⟨F, hF, y, hy⟩ := hex (Pi.single i 1, 0)
    have hκy : κ y = Pi.basisFun ℤ (Fin m) i := by
      rw [hval _ F y hF hy, Pi.basisFun_apply]
      funext t
      rcases eq_or_ne t i with rfl | ht
      · simp
      · simp [ht]
    obtain ⟨r, hr, hball, D, hDc, hD, hcar⟩ := h.isRayFilling_of_isCoreFilling hF
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, ← hκy, κ.symm_apply_apply]
    show -ℓ _ = κ y l
    rw [h.homologyMap_handleReading_of_rays ho' hμ hr hball hDc hD hcar hy l, map_zsmul, hℓ,
      smul_eq_mul, mul_one, neg_sub, hval _ F y hF hy]
  have := LinearMap.congr_fun key (κ x)
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, κ.symm_apply_apply] at this
  exact this.symm

/-- **The `i`-th core capped off is the `i`-th unit vector.**  Let `S` be a closed oriented
surface and `f : S → W` a map which is the core of the `i`-th handle on an open disc `φ` and takes
all other points to the 0-handle.  If the rest of the surface induces on its boundary the direction
of the attaching circle, so that `φ` reverses orientation, then the class of `f` has the `i`-th unit
vector as coordinates. -/
theorem IsHandleCoordinates.apply_cappedCore (hκ : IsHandleCoordinates o g η T κ) (i : Fin m)
    {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    {oS : Manifold.Orientation (𝓡 2) S} {z : singularChain S 2}
    (hz : Manifold.IsFundamentalCycle oS z) (f : C(S, W)) {φ : ℂ → S}
    (hφ : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ φ (ball 0 1))
    (hφo : ∀ w ∈ ball (0 : ℂ) 1, planeOrientation.PreservesAt (-oS) φ w)
    (hcore : ∀ w ∈ ball (0 : ℂ) 1, f (φ w) = η i (w, 0))
    (hcap : ∀ s ∉ φ '' ball (0 : ℂ) 1, f s ∈ g '' closedBall 0 1) :
    κ (cycleClass ℤ (singularChainComplexB ℤ W) 2 (complexChain (singularChainPush 2 f z))) =
      Pi.single i 1 := by
  classical
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have : ConnectedSpace S2 := isConnected_iff_connectedSpace.1 (isConnected_sphere
    (by rw [← Nat.cast_one, ← finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) _ zero_le_one)
  obtain ⟨o', ho'⟩ := exists_collapseOrientation
  obtain ⟨μ, hμ⟩ := Manifold.exists_isFundamentalCycle_of_compactSpace o'
    (n := 2) finrank_euclideanSpace_fin
  obtain ⟨ℓ, hℓ⟩ := exists_sphereDegree hμ
  have h := hκ.1
  have hcyc : singularChainBoundary W 2 (singularChainPush 2 f z) = 0 := by
    rw [singularChainBoundary_singularChainPush, hz.boundary_eq_zero, map_zero]
  funext l
  set F : C(S, S2) := (h.handleReadingMap l 1).comp f with hF
  have hcyc' : singularChainBoundary S2 2 (singularChainPush 2 F z) = 0 := by
    rw [singularChainBoundary_singularChainPush, hz.boundary_eq_zero, map_zero]
  -- a point of the inner disc
  set a : ℂ := 1 / 2 with ha
  have han : ‖a‖ < 1 := by norm_num [ha]
  have ha0 : a ≠ 0 := by norm_num [ha]
  have haB : a ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 han
  have ha2 : ‖a‖ < 2 := han.trans one_lt_two
  have hmem : ∀ w ∈ ball (0 : ℂ) 1,
      ((w, 0) : ℂ × ℂ) ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1 :=
    fun w hw => ⟨ball_subset_closedBall hw, mem_closedBall_self zero_le_one⟩
  have hout : ∀ s ∉ φ '' ball (0 : ℂ) 1, F s ≠ planeCollapse a := fun s hs => by
    obtain ⟨p, hp, e⟩ := hcap s hs
    show handleReading T g η l 1 (f s) ≠ _
    rw [← e]
    exact h.handleReading_ball_ne l (mem_closedBall_zero_iff.1 hp) han
  have hrel : HomologousRel {planeCollapse a}ᶜ (singularChainPush 2 F z)
      ((-(Pi.single i 1 : Fin m → ℤ) l) • μ) := by
    rcases eq_or_ne l i with rfl | hl
    · have hFφ : ∀ w ∈ ball (0 : ℂ) 1, F (φ w) = planeCollapse w := fun w hw => by
        show handleReading T g η l 1 (f (φ w)) = _
        rw [hcore w hw, h.handleReading_handle l 1 (hmem w hw), norm_zero, add_zero, one_smul]
      have hφa : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ φ a := hφ.contMDiffAt (isOpen_ball.mem_nhds haB)
      have hev : F ∘ φ =ᶠ[𝓝 a] planeCollapse := by
        filter_upwards [isOpen_ball.mem_nhds haB] with w hw using hFφ w hw
      -- near this point the disc is a coordinate
      have hbij : Bijective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) φ a) := by
        obtain ⟨A, hA, -⟩ := hφo a haB
        exact (funext hA : (A : _ → _) = _) ▸ A.bijective
      have hloc := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
        BoundarylessManifold.isInteriorPoint ((isOpen_ball.eventually_mem haB).mono fun w hw =>
          hφ.contMDiffAt (isOpen_ball.mem_nhds hw)) hbij
      have hFd : MDifferentiableAt (𝓡 2) (𝓡 2) F (φ a) := by
        have hinv : hloc.localInverse (φ a) = a := hloc.localInverse_eventuallyEq_left.self_of_nhds
        refine MDifferentiableAt.congr_of_eventuallyEq (f := planeCollapse ∘ hloc.localInverse)
          (MDifferentiableAt.comp (φ a) (hinv.symm ▸
            (contMDiffAt_planeCollapse ha0 ha2).mdifferentiableAt (by simp))
            (hloc.localInverse_contMDiffAt.mdifferentiableAt (by simp))) ?_
        have hc : Tendsto hloc.localInverse (𝓝 (φ a)) (𝓝 a) := by
          have := hloc.localInverse_contMDiffAt.continuousAt
          rwa [ContinuousAt, hinv] at this
        filter_upwards [hloc.localInverse_eventuallyEq_right, hc.eventually hev] with s hs hs'
        exact (congrArg F hs).symm.trans hs'
      have hFo : oS.PreservesAt (-o') F (φ a) := by
        have := ((hφo a haB).of_comp_right ((ho' a ha0 ha2).congr_of_eventuallyEq hev.symm) hFd
          (hφa.mdifferentiableAt (by simp))).neg
        rwa [Manifold.Orientation.neg_neg] at this
      have := Manifold.homologousRel_push_sum_signs (o := oS) (o' := o') (x := fun _ : Unit => φ a)
        finrank_euclideanSpace_fin finrank_euclideanSpace_fin (injective_of_subsingleton _)
        (fun _ => BoundarylessManifold.isInteriorPoint)
        (hz.boundary_eq_zero ▸ Submodule.zero_mem _)
        (fun _ => hz.2.2 _ BoundarylessManifold.isInteriorPoint) F
        (q := planeCollapse a) BoundarylessManifold.isInteriorPoint (fun _ => hFφ a haB)
        (fun s hs => by
          obtain ⟨w, hw, rfl⟩ := not_not.1 fun hn => hout s hn hs
          exact ⟨(), congrArg φ (eq_of_planeCollapse_eq ha2 ((hFφ w hw).symm.trans hs)).symm⟩)
        (fun _ => hFd) (ε := fun _ => -1) (fun _ => Or.inr ⟨rfl, hFo⟩)
        (hμ.2.2 _ BoundarylessManifold.isInteriorPoint)
      simpa using this
    · rw [Pi.single_eq_of_ne hl, neg_zero, zero_smul]
      refine HomologousRel.of_mem (singularChainPush_mem_singularChainsIn 2 F (S := univ)
        (T := {planeCollapse a}ᶜ) (fun s _ hs => ?_)
        ((mem_singularChainsIn_iff z).2 fun _ _ _ => mem_univ _))
      by_cases hsφ : s ∈ φ '' ball (0 : ℂ) 1
      · obtain ⟨w, hw, rfl⟩ := hsφ
        change handleReading T g η l 1 (f (φ w)) = _ at hs
        rw [hcore w hw, h.handleReading_handle_of_ne hl.symm 1 (hmem w hw)] at hs
        exact planeCollapse_ne_northPole ha2 hs.symm
      · exact hout s hsφ hs
  obtain ⟨w, hw⟩ := hμ.cycleClass_eq_zsmul_of_homologousRel hcyc' hrel
  refine (hκ.apply_eq_neg_degree ho' hμ hℓ _ l).trans ?_
  rw [complexChain_eq, homologyMap_cycleClass_symm _ _ hcyc, ← singularChainPush_comp, ← hF,
    (cycleClass_symm_eq_iff _ _ hcyc' (by rw [map_zsmul, hμ.boundary_eq_zero, smul_zero])).2
      ⟨w, hw⟩, cycleClass_symm_zsmul _ _ hμ.boundary_eq_zero, map_zsmul, hℓ, smul_eq_mul, mul_one,
    neg_neg]

end Lasagna

end
