/-
The coordinates of the handle cores are those given by the capped-off cores.
-/
import Canon.Lemmas.Lasagna.CoreFilling.HandleMaps
import Canon.Lemmas.Lasagna.HandleClass.CappedCore
import Mathlib.Analysis.Complex.Tietze

/-!
# The capped-off cores are the basis of the coordinates

In a 2-handlebody the core of every handle is capped off in the 0-handle by a disc, to a sphere.
The coordinates of the handle cores are the isomorphism `H₂(W; ℤ) ≅ ℤᵐ` which takes the class of the
`i`-th of these spheres to the `i`-th unit vector.

## Main results

* `Lasagna.IsHandleMaps.exists_cappedCore`: a core capped off.
* `Lasagna.isHandleCoordinates_iff_cappedCore`: the coordinates in terms of capped-off cores.
* `Lasagna.IsHandleMaps.exists_spheres_isHandleCoordinates_iff`: the cores capped off to spheres.
-/

open Set Metric Function Filter Topology Module AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace Lasagna

/-- The plane is an open disc of the sphere, with either orientation. -/
theorem exists_sphereDisc : ∃ (o : Manifold.Orientation (𝓡 2) S2) (φ : ℂ → S2),
    ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ φ ∧ IsOpenEmbedding φ ∧ ∀ w, planeOrientation.PreservesAt o φ w := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let e := (chartAt (EuclideanSpace ℝ (Fin 2)) northPole).symm
  let A : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
  have hs : e.source = univ := stereographic'_target _
  have hes : ContMDiff (𝓡 2) (𝓡 2) ∞ e := by
    rw [← contMDiffOn_univ, ← hs]
    exact contMDiffOn_chart_symm
  have hA : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ A := A.contDiff.contMDiff
  have hφ : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ (e ∘ A) := hes.comp hA
  have hbij : ∀ w, Bijective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (e ∘ A) w) := fun w => by
    have hd : e.MDifferentiable (𝓡 2) (𝓡 2) := (mdifferentiable_chart northPole).symm
    rw [mfderiv_comp w (hes.mdifferentiable (by simp) _) (hA.mdifferentiable (by simp) w),
      mfderiv_eq_fderiv, A.fderiv]
    exact (hd.mfderiv_bijective (hs ▸ mem_univ (A w))).comp A.bijective
  have hemb : IsOpenEmbedding (e ∘ A) :=
    (e.isOpenEmbedding hs).comp A.toHomeomorph.isOpenEmbedding
  rcases Manifold.Orientation.preservesAt_or_neg planeOrientation (Manifold.sphereOrientation 2)
    (hbij 0) with h | h
  all_goals exact ⟨_, _, hφ, hemb, fun w =>
    Manifold.Orientation.carriesOrientation_mfderiv_of_isPreconnected isOpen_univ
      isPreconnected_univ (hφ.of_le (by simp)).contMDiffOn (fun w _ => hbij w) (mem_univ 0) h
        (mem_univ w)⟩

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {o : Manifold.Orientation (𝓡∂ 4) W} {T : Knot.Tube L}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W}

/-- **A core can be capped off**: for every disc of a closed surface there is a map of the surface
which is the core of the `i`-th handle on the disc and takes all other points to the 0-handle. -/
theorem IsHandleMaps.exists_cappedCore (h : IsHandleMaps o T g η) (i : Fin m) {S : Type}
    [TopologicalSpace S] [T4Space S] {φ : ℂ → S} (hφ : IsOpenEmbedding φ) :
    ∃ f : C(S, W), (∀ w ∈ closedBall (0 : ℂ) 1, f (φ w) = η i (w, 0)) ∧
      ∀ s ∉ φ '' ball (0 : ℂ) 1, f s ∈ g '' closedBall 0 1 := by
  classical
  have he : IsClosedEmbedding fun w : Circle => φ w :=
    Continuous.isClosedEmbedding (X := Circle) (hφ.continuous.comp (by fun_prop))
      (hφ.injective.comp Circle.coe_injective)
  have hc : Continuous fun w : Circle =>
      (T i (Complex.arg w, 0) : EuclideanSpace ℝ (Fin 4)) := by
    have := (T.continuous_apply_int_mul_arg i 1).comp
      (f := fun w : Circle => (w, (0 : ℂ))) (by fun_prop)
    simp only [comp_def, Int.cast_one, one_mul] at this
    exact continuous_subtype_val.comp this
  have := Metric.instTietzeExtensionClosedBall ℝ (0 : EuclideanSpace ℝ (Fin 4)) one_pos
  obtain ⟨b, hb, hbe⟩ := ContinuousMap.exists_extension_forall_mem he ⟨_, hc⟩
    (t := closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)
    fun w => sphere_subset_closedBall (T i (Complex.arg w, 0)).2
  let E := hφ.toOpenPartialHomeomorph φ
  have hE : ∀ w, E.symm (φ w) = w := fun w => E.left_inv (mem_univ w)
  let f : S → W := fun s => if s ∈ φ '' closedBall 0 1 then η i (E.symm s, 0) else g (b s)
  have hfK : ∀ w ∈ closedBall (0 : ℂ) 1, f (φ w) = η i (w, 0) := fun w hw => by
    simp only [f, if_pos (mem_image_of_mem φ hw), hE]
  have hfA : ∀ s ∉ φ '' ball (0 : ℂ) 1, f s = g (b s) := fun s hs => by
    by_cases hK : s ∈ φ '' closedBall 0 1
    · obtain ⟨w, hw, rfl⟩ := hK
      have hn : ‖w‖ = 1 := (mem_closedBall_zero_iff.1 hw).eq_of_not_lt fun hlt =>
        hs ⟨w, mem_ball_zero_iff.2 hlt, rfl⟩
      have e := DFunLike.congr_fun hbe (⟨w, mem_sphere_zero_iff_norm.2 hn⟩ : Circle)
      have e' : b (φ w) = T i (Complex.arg w, 0) := e
      have hw' : (Circle.exp (Complex.arg w) : ℂ) = w := by
        simpa [hn] using Complex.norm_mul_exp_arg_mul_I w
      rw [hfK w hw, e', h.ball_tube i _ (by simp), hw']
    · simp only [f, if_neg hK]
  have hK : IsClosed (φ '' closedBall (0 : ℂ) 1) :=
    ((isCompact_closedBall 0 1).image hφ.continuous).isClosed
  have hA : IsClosed (φ '' ball (0 : ℂ) 1)ᶜ := (hφ.isOpenMap _ isOpen_ball).isClosed_compl
  have hf : Continuous f := by
    rw [← continuousOn_univ, ← (eq_univ_of_forall fun s => (em (s ∈ φ '' ball (0 : ℂ) 1)).imp
      (fun h => image_mono ball_subset_closedBall h) id :
        φ '' closedBall (0 : ℂ) 1 ∪ (φ '' ball (0 : ℂ) 1)ᶜ = univ)]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hK hA
    · have hEc : ContinuousOn E.symm (φ '' closedBall 0 1) :=
        E.continuousOn_symm.mono (by rintro _ ⟨w, -, rfl⟩; exact E.map_source (mem_univ w))
      refine ((h.continuousOn_handle i).comp (hEc.prodMk continuousOn_const)
        fun s hs => ?_).congr fun s hs => if_pos hs
      obtain ⟨w, hw, rfl⟩ := hs
      exact ⟨(hE w).symm ▸ hw, mem_closedBall_self zero_le_one⟩
    · exact (h.continuousOn_ball.comp b.continuous.continuousOn fun s _ => hb s).congr hfA
  exact ⟨⟨f, hf⟩, hfK, fun s hs => ⟨b s, hb s, (hfA s hs).symm⟩⟩

variable [T2Space W] {κ : (singularHomologyB ℤ 2).obj (TopCat.of W) ≃ₗ[ℤ] (Fin m → ℤ)}

/-- **The coordinates of the handle cores** are those in which the class of the `i`-th core, capped
off in the 0-handle, is the `i`-th unit vector.  The cores are capped off to maps `f i` of a closed
oriented surface `S`, which are the core of the `i`-th handle on an open disc `φ` and take all other
points to the 0-handle; the rest of the surface induces on its boundary the direction of the
attaching circle, so `φ` reverses orientation. -/
theorem isHandleCoordinates_iff_cappedCore (h : IsHandleMaps o T g η) {S : Type}
    [TopologicalSpace S] [T2Space S] [CompactSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] {oS : Manifold.Orientation (𝓡 2) S} {z : singularChain S 2}
    (hz : Manifold.IsFundamentalCycle oS z) {φ : ℂ → S}
    (hφ : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ φ (ball 0 1))
    (hφo : ∀ w ∈ ball (0 : ℂ) 1, planeOrientation.PreservesAt (-oS) φ w) {f : Fin m → C(S, W)}
    (hcore : ∀ i, ∀ w ∈ ball (0 : ℂ) 1, f i (φ w) = η i (w, 0))
    (hcap : ∀ i, ∀ s ∉ φ '' ball (0 : ℂ) 1, f i s ∈ g '' closedBall 0 1) :
    IsHandleCoordinates o g η T κ ↔ ∀ i, κ (cycleClass ℤ (singularChainComplexB ℤ W) 2
      (complexChain (singularChainPush 2 (f i) z))) = Pi.single i 1 := by
  refine ⟨fun hκ i => hκ.apply_cappedCore i hz (f i) hφ hφo (hcore i) (hcap i), fun hκ => ?_⟩
  obtain ⟨κ₀, hκ₀, -⟩ := h.exists_isHandleCoordinates
  obtain ⟨x, hx⟩ : ∃ x : Fin m → (singularHomologyB ℤ 2).obj (TopCat.of W),
      ∀ i, κ₀ (x i) = Pi.single i 1 ∧ κ (x i) = Pi.single i 1 :=
    ⟨_, fun i => ⟨hκ₀.apply_cappedCore i hz (f i) hφ hφo (hcore i) (hcap i), hκ i⟩⟩
  have e : κ₀.symm.trans κ = LinearEquiv.refl ℤ (Fin m → ℤ) :=
    LinearEquiv.toLinearMap_injective ((Pi.basisFun ℤ (Fin m)).ext fun i => by
      rw [Pi.basisFun_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply, ← (hx i).1,
        κ₀.symm_apply_apply, (hx i).2, (hx i).1, LinearEquiv.coe_coe, LinearEquiv.refl_apply])
  obtain rfl : κ = κ₀ := LinearEquiv.ext fun y => by
    simpa using LinearEquiv.congr_fun e (κ₀ y)
  exact hκ₀

/-- **The coordinates of the handle cores by spheres.**  In a 2-handlebody every core, capped off in
the 0-handle, is a sphere `f i`.  The coordinates are the isomorphism `H₂(W; ℤ) ≅ ℤᵐ` which takes
the class of the `i`-th sphere to the `i`-th unit vector. -/
theorem IsHandleMaps.exists_spheres_isHandleCoordinates_iff (h : IsHandleMaps o T g η) :
    ∃ (oS : Manifold.Orientation (𝓡 2) S2) (φ : ℂ → S2) (f : Fin m → C(S2, W)),
      ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ φ ∧ IsOpenEmbedding φ ∧
      (∀ w, planeOrientation.PreservesAt (-oS) φ w) ∧
      (∀ i, (∀ w ∈ closedBall (0 : ℂ) 1, f i (φ w) = η i (w, 0)) ∧
        ∀ s ∉ φ '' ball (0 : ℂ) 1, f i s ∈ g '' closedBall 0 1) ∧
      ∀ z, Manifold.IsFundamentalCycle oS z →
        ∀ κ : (singularHomologyB ℤ 2).obj (TopCat.of W) ≃ₗ[ℤ] (Fin m → ℤ),
          IsHandleCoordinates o g η T κ ↔ ∀ i, κ (cycleClass ℤ (singularChainComplexB ℤ W) 2
            (complexChain (singularChainPush 2 (f i) z))) = Pi.single i 1 := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨oS, φ, hφ, he, hφo⟩ := exists_sphereDisc
  choose f hf using fun i => h.exists_cappedCore i he
  have hφo' : ∀ w, planeOrientation.PreservesAt (- -oS) φ w := fun w => by
    rw [Manifold.Orientation.neg_neg]
    exact hφo w
  exact ⟨-oS, φ, f, hφ, he, hφo', hf, fun z hz κ =>
    isHandleCoordinates_iff_cappedCore h hz hφ.contMDiffOn (fun w _ => hφo' w)
      (fun i w hw => (hf i).1 w (ball_subset_closedBall hw)) fun i => (hf i).2⟩

end Lasagna

end
