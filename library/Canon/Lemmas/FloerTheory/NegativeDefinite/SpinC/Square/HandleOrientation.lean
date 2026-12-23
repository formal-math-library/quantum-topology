/-
The handle of a trace is positively oriented by its coordinates.
-/
import Canon.Lemmas.Bordism.EndsBoundary
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Square.Handle
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Square.WithinOrientation
import Canon.Lemmas.Manifold.Orientation.AnnulusMap
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.Orientation.SphereFrame

/-!
# The orientation of the handle

The interior of the handle `D² × D²` of the trace of a surgery along a framed circle has, from
the bordism, the orientation of its four coordinates in their order.  It is computed at a point
of `D² × S¹`, where the outgoing end is oriented through the identification and the framed
circle and where the second radial direction points outward.

## Main results

* `FloerTheory.NegativeDefinite.TraceSquare.preservesAt_handle`.
-/

open Set Metric Filter Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.NegativeDefinite.TraceSquare

open Manifold (anglePoint)

/-- Four coordinates as two pairs. -/
def planes : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] Plane × Plane :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun q => (!₂[q 0, q 1], !₂[q 2, q 3])
      invFun := fun p => !₂[p.1 0, p.1 1, p.2 0, p.2 1]
      map_add' := fun a b => by
        refine Prod.ext ?_ ?_ <;> ext k <;> fin_cases k <;> simp
      map_smul' := fun r a => by
        refine Prod.ext ?_ ?_ <;> ext k <;> fin_cases k <;> simp
      left_inv := fun q => by ext k; fin_cases k <;> simp
      right_inv := fun p => by
        refine Prod.ext ?_ ?_ <;> ext k <;> fin_cases k <;> simp }

theorem planes_apply (q : EuclideanSpace ℝ (Fin 4)) :
    planes q = (!₂[q 0, q 1], !₂[q 2, q 3]) :=
  rfl

/-- A point of the torus of the handle from an angle, a radius and minus an angle. -/
def polarPair (p : EuclideanSpace ℝ (Fin 1) × Plane) : Plane × sphere (0 : Plane) 1 :=
  (p.2 0 • (anglePoint p.1 : Plane), anglePoint (EuclideanSpace.single 0 (-(p.2 1))))

/-- Polar coordinates of the plane with the angle reversed. -/
def polarFlip (w : Plane) : Plane := !₂[w 0 * Real.cos (w 1), -(w 0 * Real.sin (w 1))]

/-- The same point of the handle as `polarPair`, in four coordinates. -/
def handleCurve (p : EuclideanSpace ℝ (Fin 1) × Plane) : EuclideanSpace ℝ (Fin 4) :=
  !₂[p.2 0 * Real.cos (p.1 0), p.2 0 * Real.sin (p.1 0), Real.cos (p.2 1), -Real.sin (p.2 1)]

theorem planes_handleCurve (p : EuclideanSpace ℝ (Fin 1) × Plane) :
    planes (handleCurve p) = ((polarPair p).1, ((polarPair p).2 : Plane)) := by
  rw [planes_apply]
  refine Prod.ext ?_ ?_ <;> ext k <;> fin_cases k <;> simp [handleCurve, polarPair, anglePoint]

/-- The differential in one direction from the derivative along a line. -/
theorem fderiv_apply_eq_of_hasDerivAt {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}
    {f : V → EuclideanSpace ℝ (Fin n)} {x v : V} {d : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f x)
    (hd : ∀ i, HasDerivAt (fun t : ℝ => f (x + t • v) i) (d i) 0) : fderiv ℝ f x v = d := by
  have h1 : HasDerivAt (fun t : ℝ => f (x + t • v)) (fderiv ℝ f x v) 0 := by
    have h2 : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have h3 : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by simpa using hf.hasFDerivAt
    exact h3.comp_hasDerivAt 0 h2
  ext i
  exact ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0 h1).unique (hd i)

theorem contDiff_polarFlip : ContDiff ℝ ∞ polarFlip := by
  refine contDiff_piLp' 2 fun i => ?_
  fin_cases i
  · exact (EuclideanSpace.proj (0 : Fin 2)).contDiff.mul
      (Real.contDiff_cos.comp (EuclideanSpace.proj (1 : Fin 2)).contDiff)
  · exact ((EuclideanSpace.proj (0 : Fin 2)).contDiff.mul
      (Real.contDiff_sin.comp (EuclideanSpace.proj (1 : Fin 2)).contDiff)).neg

/-- The reversed polar coordinates reverse orientation. -/
theorem preservesAt_polarFlip :
    (Manifold.Orientation.euclidean 2).PreservesAt (-Manifold.Orientation.euclidean 2) polarFlip
      !₂[1 / 2, 0] := by
  refine Manifold.Orientation.preservesAt_neg_of_basis_det_neg finrank_euclideanSpace_fin
    finrank_euclideanSpace_fin (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (Basis.orientation_reindex _ _).symm
    (Basis.orientation_reindex _ _).symm ?_
  have hd : DifferentiableAt ℝ polarFlip !₂[1 / 2, 0] :=
    (contDiff_polarFlip.differentiable (by simp)) _
  have e0 : fderiv ℝ polarFlip !₂[1 / 2, 0] (EuclideanSpace.single 0 1) = !₂[1, 0] :=
    fderiv_apply_eq_of_hasDerivAt hd fun i => by
      fin_cases i
      · simpa [polarFlip] using (hasDerivAt_id (0 : ℝ)).const_add (1 / 2 : ℝ)
      · simpa [polarFlip] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have e1 : fderiv ℝ polarFlip !₂[1 / 2, 0] (EuclideanSpace.single 1 1) = !₂[0, -(1 / 2)] :=
    fderiv_apply_eq_of_hasDerivAt hd fun i => by
      fin_cases i
      · simpa [polarFlip] using (Real.hasDerivAt_cos 0).const_mul (1 / 2 : ℝ)
      · simpa [polarFlip, Pi.neg_def] using ((Real.hasDerivAt_sin 0).const_mul (1 / 2 : ℝ)).neg
  show (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det (fun i =>
    (mfderiv (𝓡 2) (𝓡 2) polarFlip !₂[1 / 2, 0] : Plane →L[ℝ] Plane)
      ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis i)) < 0
  have key : ∀ u : Fin 2 → Plane, u 0 0 * u 1 1 - u 1 0 * u 0 1 < 0 →
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det u < 0 := by
    intro u hu
    rw [Basis.det_apply, Matrix.det_fin_two]
    simpa [Basis.toMatrix_apply] using hu
  have := key (fun i => fderiv ℝ polarFlip !₂[1 / 2, 0] (EuclideanSpace.single i 1))
    (by simp only [e0, e1]; norm_num)
  simp only [mfderiv_eq_fderiv, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  exact this

theorem contMDiff_polarPair :
    ContMDiff ((𝓡 1).prod (𝓡 2)) ((𝓡 2).prod (𝓡 1)) ∞ polarPair := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (1 + 1))
  refine ContMDiff.prodMk ?_ ?_
  · have h1 : ContMDiff ((𝓡 1).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞
        fun p : EuclideanSpace ℝ (Fin 1) × Plane => p.2 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contMDiff.comp contMDiff_snd
    exact h1.smul ((contMDiff_coe_sphere (n := 1)).comp
      (Manifold.contMDiff_anglePoint.comp contMDiff_fst))
  · refine Manifold.contMDiff_anglePoint.comp ?_
    have h2 : ContDiff ℝ ∞ fun w : Plane => (EuclideanSpace.single 0 (-(w 1)) :
        EuclideanSpace ℝ (Fin 1)) := by
      refine contDiff_piLp' 2 fun i => ?_
      fin_cases i
      simpa using (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.neg
    exact h2.contMDiff.comp contMDiff_snd

theorem contMDiff_handleCurve :
    ContMDiff ((𝓡 1).prod (𝓡 2)) (𝓡 4) ∞ handleCurve := by
  have h : ∀ i, ContMDiff ((𝓡 1).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ fun p => handleCurve p i := by
    have a : ContMDiff ((𝓡 1).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞
        fun p : EuclideanSpace ℝ (Fin 1) × Plane => p.1 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.contMDiff.comp contMDiff_fst
    have b : ∀ j, ContMDiff ((𝓡 1).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞
        fun p : EuclideanSpace ℝ (Fin 1) × Plane => p.2 j := fun j =>
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contMDiff.comp contMDiff_snd
    intro i
    fin_cases i
    · exact (b 0).smul (Real.contDiff_cos.contMDiff.comp a)
    · exact (b 0).smul (Real.contDiff_sin.contMDiff.comp a)
    · exact Real.contDiff_cos.contMDiff.comp (b 1)
    · exact (Real.contDiff_sin.contMDiff.comp (b 1)).neg
  exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℝ).symm.contDiff.contMDiff.comp
    (contMDiff_pi_space.2 h)

/-- The differential of the curve at the base point. -/
theorem mfderiv_handleCurve (a : EuclideanSpace ℝ (Fin 1)) (b : Plane) :
    (mfderiv ((𝓡 1).prod (𝓡 2)) (𝓡 4) handleCurve (0, !₂[1 / 2, 0]) (a, b) :
      EuclideanSpace ℝ (Fin 4)) = !₂[b 0, a 0 / 2, 0, -(b 1)] := by
  refine (mfderiv_prod_eq_add_apply
    ((contMDiff_handleCurve _).mdifferentiableAt (by simp))).trans ?_
  simp only [mfderiv_eq_fderiv]
  show (fderiv ℝ (fun z => handleCurve (z, !₂[1 / 2, 0])) 0 a +
    fderiv ℝ (fun z => handleCurve (0, z)) !₂[1 / 2, 0] b : EuclideanSpace ℝ (Fin 4)) = _
  have e₁ : fderiv ℝ (fun z => handleCurve (z, !₂[1 / 2, 0])) 0 a = !₂[0, a 0 / 2, 0, 0] := by
    refine fderiv_apply_eq_of_hasDerivAt (mdifferentiableAt_iff_differentiableAt.1
      (((contMDiff_handleCurve _).comp _ (contMDiff_id.prodMk contMDiff_const).contMDiffAt
        ).mdifferentiableAt (by simp))) fun i => ?_
    fin_cases i
    · have := (Real.hasDerivAt_cos _).comp (0 : ℝ) (hasDerivAt_mul_const (x := (0 : ℝ)) (a 0))
      simpa [handleCurve, Function.comp_def] using this.const_mul (1 / 2 : ℝ)
    · have := (Real.hasDerivAt_sin _).comp (0 : ℝ) (hasDerivAt_mul_const (x := (0 : ℝ)) (a 0))
      simpa [handleCurve, Function.comp_def, div_eq_mul_inv, mul_comm] using
        this.const_mul (1 / 2 : ℝ)
    · simpa [handleCurve] using hasDerivAt_const (0 : ℝ) (1 : ℝ)
    · simpa [handleCurve] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have e₂ : fderiv ℝ (fun z => handleCurve (0, z)) !₂[1 / 2, 0] b = !₂[b 0, 0, 0, -(b 1)] := by
    refine fderiv_apply_eq_of_hasDerivAt (mdifferentiableAt_iff_differentiableAt.1
      (((contMDiff_handleCurve _).comp _ (contMDiff_const.prodMk contMDiff_id).contMDiffAt
        ).mdifferentiableAt (by simp))) fun i => ?_
    have h0 := (hasDerivAt_mul_const (x := (0 : ℝ)) (b 0)).const_add (1 / 2 : ℝ)
    have h1 := hasDerivAt_mul_const (x := (0 : ℝ)) (b 1)
    fin_cases i
    · simpa [handleCurve, mul_comm] using h0
    · simpa [handleCurve] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    · simpa [handleCurve, Function.comp_def] using (Real.hasDerivAt_cos _).comp (0 : ℝ) h1
    · simpa [handleCurve, Function.comp_def, Pi.neg_def] using
        ((Real.hasDerivAt_sin _).comp (0 : ℝ) h1).neg
  rw [e₁, e₂]
  ext k
  fin_cases k <;> simp

variable {M N : BordismB.ClosedOrientedManifold 3} {W : BordismB M N}
  {S : Manifold.FramedSphere.Embedding M.orientation 1 2}
  {c : M.carrier × unitInterval → W.carrier} {h : Plane × Plane → W.carrier}

/-- The map `h` is smooth on the handle off the corners, with injective differentials. -/
def IsSmoothHandle (h : Plane × Plane → W.carrier) : Prop :=
  ∀ q ∈ fullHandle, ¬(‖q.1‖ = 1 ∧ ‖q.2‖ = 1) →
    ContMDiffWithinAt 𝓘(ℝ, Plane × Plane) (𝓡∂ 4) ∞ h fullHandle q ∧
      Function.Injective (mfderivWithin 𝓘(ℝ, Plane × Plane) (𝓡∂ 4) h fullHandle q)

/-- On `int D² × S¹` the map `h` is the outgoing end, read through a smooth map which is carried to
the framed circle `S` by an orientation preserving map of the outgoing to the incoming end. -/
def HasBeltChart (S : Manifold.FramedSphere.Embedding M.orientation 1 2)
    (h : Plane × Plane → W.carrier) : Prop :=
  ∃ (g : Plane × sphere (0 : Plane) 1 → N.carrier) (i : N.carrier → M.carrier) (U : Set N.carrier),
    (∀ z ∈ ball (0 : Plane) 1, ∀ v : sphere (0 : Plane) 1,
      W.outEnd (g (z, v)) = h (z, v) ∧ ContMDiffAt ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞ g (z, v)) ∧
    (∀ (u v : sphere (0 : Plane) 1) (w : closedBall (0 : Plane) 1) (θ : ℝ), θ ∈ Ioo (0 : ℝ) 1 →
      (w : Plane) = θ • (v : Plane) →
        g (θ • (u : Plane), v) ∈ U ∧ i (g (θ • (u : Plane), v)) = S.toFun (u, w)) ∧
    IsOpen U ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ i U ∧
    ∀ y ∈ U, N.orientation.PreservesAt M.orientation i y

/-- The handle in four coordinates is smooth off the corners, with injective differential. -/
theorem contMDiffWithinAt_handle (hh : IsSmoothHandle h) {q : EuclideanSpace ℝ (Fin 4)}
    (hq : q ∈ planes ⁻¹' fullHandle) (hc : ¬(‖(planes q).1‖ = 1 ∧ ‖(planes q).2‖ = 1)) :
    ContMDiffWithinAt (𝓡 4) (𝓡∂ 4) ∞ (fun x => h (planes x)) (planes ⁻¹' fullHandle) q ∧
      Function.Injective
        (mfderivWithin (𝓡 4) (𝓡∂ 4) (fun x => h (planes x)) (planes ⁻¹' fullHandle) q) := by
  obtain ⟨hs, hi⟩ := hh (planes q) hq hc
  have hp : ContMDiff (𝓡 4) 𝓘(ℝ, Plane × Plane) ∞ planes := planes.contDiff.contMDiff
  refine ⟨hs.comp q hp.contMDiffAt.contMDiffWithinAt fun x hx => hx, ?_⟩
  have hu : UniqueMDiffWithinAt (𝓡 4) (planes ⁻¹' fullHandle) q := by
    refine uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 ?_
    exact uniqueDiffOn_convex (((convex_closedBall _ _).prod
      (convex_closedBall _ _)).linear_preimage planes.toLinearMap)
        ⟨0, interior_maximal (s := planes ⁻¹' fullHandle)
        (t := planes ⁻¹' (ball 0 1 ×ˢ ball 0 1))
        (preimage_mono (prod_mono ball_subset_closedBall ball_subset_closedBall))
        ((isOpen_ball.prod isOpen_ball).preimage planes.continuous) (by simp)⟩ _ hq
  show Function.Injective (mfderivWithin (𝓡 4) (𝓡∂ 4) (h ∘ planes) (planes ⁻¹' fullHandle) q)
  rw [mfderivWithin_comp q (hs.mdifferentiableWithinAt (by simp))
    (hp.contMDiffAt.mdifferentiableAt (by simp)).mdifferentiableWithinAt (fun x hx => hx) hu]
  refine hi.comp ?_
  rw [mfderivWithin_eq_fderivWithin, planes.fderivWithin
    (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.1 hu)]
  exact planes.injective

/-- **At a point of the belt torus.** -/
theorem carriesOrientation_handle_base (hh : IsSmoothHandle h) (hbelt : HasBeltChart S h) :
    Manifold.CarriesOrientation (E := EuclideanSpace ℝ (Fin 4)) (E' := EuclideanSpace ℝ (Fin 4))
      ((Manifold.Orientation.euclidean 4).toFun !₂[1 / 2, 0, 1, 0])
      (W.orientation.toFun (h (planes !₂[1 / 2, 0, 1, 0])))
      (mfderivWithin (𝓡 4) (𝓡∂ 4) (fun x => h (planes x)) (planes ⁻¹' fullHandle)
        !₂[1 / 2, 0, 1, 0]) := by
  obtain ⟨g, i, U, hg, hgS, hU, his, hio⟩ := hbelt
  obtain ⟨F, hF, hFS, hFo⟩ := S.exists_extension'
  set p₀ : EuclideanSpace ℝ (Fin 1) × Plane := (0, !₂[1 / 2, 0])
  have hq₀ : handleCurve p₀ = !₂[1 / 2, 0, 1, 0] := by
    ext k; fin_cases k <;> simp [handleCurve, p₀]
  -- near the base point
  have hev : ∀ᶠ p in 𝓝 p₀, p.2 0 ∈ Ioo (0 : ℝ) 1 := by
    refine ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp
      continuous_snd).continuousAt.eventually (isOpen_Ioo.mem_nhds ?_)
    show (!₂[(1 : ℝ) / 2, 0] : Plane) 0 ∈ Ioo (0 : ℝ) 1
    norm_num
  have hball : ∀ p : EuclideanSpace ℝ (Fin 1) × Plane, p.2 0 ∈ Ioo (0 : ℝ) 1 →
      (polarPair p).1 ∈ ball (0 : Plane) 1 := fun p hp => by
    rw [mem_ball_zero_iff]
    show ‖p.2 0 • (anglePoint p.1 : Plane)‖ < 1
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hp.1.le]
    exact hp.2
  have hp₀ : p₀.2 0 ∈ Ioo (0 : ℝ) 1 := hev.self_of_nhds
  have hgd := (hg _ (hball p₀ hp₀) (polarPair p₀).2).2
  have hGd : MDifferentiableAt ((𝓡 1).prod (𝓡 2)) (𝓡 3) (g ∘ polarPair) p₀ :=
    ((hgd.mdifferentiableAt (by simp)).comp p₀
      ((contMDiff_polarPair p₀).mdifferentiableAt (by simp)))
  -- through the framed circle
  have hFG : F ∘ Prod.map anglePoint polarFlip =ᶠ[𝓝 p₀] i ∘ (g ∘ polarPair) := by
    filter_upwards [hev] with p hp
    let w : closedBall (0 : Plane) 1 := ⟨p.2 0 • ((polarPair p).2 : Plane),
      mem_closedBall_zero_iff.2 (by
        rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hp.1.le]; exact hp.2.le)⟩
    refine ((hgS (anglePoint p.1) (polarPair p).2 w (p.2 0) hp rfl).2.trans ?_).symm
    rw [← hFS]
    refine congrArg F (Prod.ext rfl ?_)
    show p.2 0 • ((polarPair p).2 : Plane) = polarFlip p.2
    ext k; fin_cases k <;> simp [polarPair, polarFlip, anglePoint]
  have hnot : g (polarPair p₀) ∈ U :=
    (hgS (anglePoint p₀.1) (polarPair p₀).2 ⟨p₀.2 0 • ((polarPair p₀).2 : Plane),
      mem_closedBall_zero_iff.2 (by
        rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hp₀.1.le]
        exact hp₀.2.le)⟩ (p₀.2 0) hp₀ rfl).1
  have hid : MDifferentiableAt (𝓡 3) (𝓡 3) i (g (polarPair p₀)) :=
    (his.contMDiffAt (hU.mem_nhds hnot)).mdifferentiableAt (by simp)
  have hflat : ((Manifold.Orientation.euclidean 1).prod
      (Manifold.Orientation.euclidean 2)).PreservesAt M.orientation (i ∘ (g ∘ polarPair)) p₀ := by
    have h1 := Manifold.Orientation.PreservesAt.prodMap (p := p₀)
      (Manifold.preservesAt_anglePoint 0) preservesAt_polarFlip
      ((Manifold.contMDiff_anglePoint _).mdifferentiableAt (by simp))
      ((contDiff_polarFlip.contMDiff _).mdifferentiableAt (by simp))
    have hb : polarFlip !₂[1 / 2, 0] ∈ closedBall (0 : Plane) 1 := by
      rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two,
        Real.sqrt_le_one]
      simp [polarFlip]
      norm_num
    have h2 := (hFo (anglePoint 0, ⟨_, hb⟩)).neg_neg
    rw [← Manifold.Orientation.prod_neg, Manifold.Orientation.neg_neg] at h2
    refine (Manifold.Orientation.PreservesAt.comp (f := Prod.map anglePoint polarFlip) (x := p₀)
      (g := F) h2 h1 ?_ ?_).congr_of_eventuallyEq hFG
    · exact (hF _).mdifferentiableAt (by simp)
    · exact MDifferentiableAt.prodMap
        ((Manifold.contMDiff_anglePoint _).mdifferentiableAt (by simp))
        ((contDiff_polarFlip.contMDiff _).mdifferentiableAt (by simp))
  -- the chart of the outgoing end preserves orientation
  have hinj : Function.Injective (mfderiv ((𝓡 1).prod (𝓡 2)) (𝓡 3) (g ∘ polarPair) p₀) := by
    obtain ⟨A, hA, -⟩ := hflat
    intro v w hvw
    refine A.injective ?_
    rw [hA, hA, mfderiv_comp p₀ hid hGd]
    exact congrArg (mfderiv (𝓡 3) (𝓡 3) i ((g ∘ polarPair) p₀)) hvw
  have hbij : Function.Bijective (mfderiv ((𝓡 1).prod (𝓡 2)) (𝓡 3) (g ∘ polarPair) p₀) := by
    let L : EuclideanSpace ℝ (Fin 1) × Plane →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv ((𝓡 1).prod (𝓡 2)) (𝓡 3) (g ∘ polarPair) p₀
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap)
      (by simp)).1 hinj⟩
  obtain ⟨A, hA, hAo⟩ := (Manifold.Orientation.preservesAt_or_neg
    ((Manifold.Orientation.euclidean 1).prod (Manifold.Orientation.euclidean 2))
    N.orientation hbij).resolve_right fun hneg =>
      hflat.not_neg (Manifold.Orientation.PreservesAt.comp (f := g ∘ polarPair) (x := p₀) (g := i)
        (Manifold.Orientation.PreservesAt.neg_neg (hio _ hnot)) hneg hid hGd)
  -- a positive basis of the outgoing end, and one of the bordism
  have h₁ : finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
  have h₂ : finrank ℝ Plane = 2 := finrank_euclideanSpace_fin
  obtain ⟨B₀, hB₀, hBl, hBr⟩ := Manifold.Orientation.exists_basis_prod
    (Manifold.Orientation.euclidean 1) (Manifold.Orientation.euclidean 2)
    p₀.1 p₀.2 ((EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.reindex (finCongr h₁.symm))
    (Basis.orientation_reindex _ _)
    ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex (finCongr h₂.symm))
    (Basis.orientation_reindex _ _)
  set b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ
      (TangentSpace (𝓡 3) ((g ∘ polarPair) p₀)) :=
    (B₀.map A).reindex (finCongr A.finrank_eq) with hbdef
  have hb : b.orientation = N.orientation.toFun ((g ∘ polarPair) p₀) := by
    rw [hbdef, Basis.orientation_reindex, Basis.orientation_map, hB₀]
    exact hAo
  have h43 : finrank ℝ (EuclideanSpace ℝ (Fin 3)) + 1 = finrank ℝ (EuclideanSpace ℝ (Fin 4)) := by
    simp
  obtain ⟨C, hC, hC0, hCs⟩ := W.exists_outward_basis _ h43 b hb
  -- the differential of the handle
  set f : EuclideanSpace ℝ (Fin 4) → W.carrier := fun x => h (planes x) with hfdef
  set q₀ : EuclideanSpace ℝ (Fin 4) := !₂[1 / 2, 0, 1, 0]
  set s : Set (EuclideanSpace ℝ (Fin 4)) := planes ⁻¹' fullHandle
  have hcurve : ∀ p : EuclideanSpace ℝ (Fin 1) × Plane, p.2 0 ∈ Ioo (0 : ℝ) 1 →
      handleCurve p ∈ s ∧ f (handleCurve p) = W.outEnd (g (polarPair p)) := fun p hp => by
    refine ⟨?_, ?_⟩
    · show planes (handleCurve p) ∈ fullHandle
      rw [planes_handleCurve]
      exact ⟨ball_subset_closedBall (hball p hp), sphere_subset_closedBall (polarPair p).2.2⟩
    · show h (planes (handleCurve p)) = _
      rw [planes_handleCurve]
      exact ((hg _ (hball p hp) (polarPair p).2).1).symm
  have hq₀s : q₀ ∈ s := hq₀ ▸ (hcurve p₀ hp₀).1
  have hq₀c : ¬(‖(planes q₀).1‖ = 1 ∧ ‖(planes q₀).2‖ = 1) := fun hh => by
    have h1 := mem_ball_zero_iff.1 (hball p₀ hp₀)
    rw [← hq₀, planes_handleCurve] at hh
    exact h1.ne hh.1
  obtain ⟨hfd, hfi⟩ := contMDiffWithinAt_handle hh hq₀s hq₀c
  have hfq : f q₀ = W.outEnd ((g ∘ polarPair) p₀) := hq₀ ▸ (hcurve p₀ hp₀).2
  let D : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    mfderivWithin (𝓡 4) (𝓡∂ 4) f s q₀
  have hDc : ∀ v : EuclideanSpace ℝ (Fin 1) × Plane,
      @id (EuclideanSpace ℝ (Fin 4)) (mfderiv (𝓡 3) (𝓡∂ 4) W.outEnd ((g ∘ polarPair) p₀)
        (mfderiv ((𝓡 1).prod (𝓡 2)) (𝓡 3) (g ∘ polarPair) p₀ v)) =
      D (!₂[v.2 0, v.1 0 / 2, 0, -(v.2 1)]) := by
    intro v
    have hT : HasMFDerivWithinAt (𝓡 4) (𝓡∂ 4) f s (handleCurve p₀) D := by
      rw [hq₀]
      exact (hfd.mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
    have h1 : HasMFDerivAt ((𝓡 1).prod (𝓡 2)) (𝓡∂ 4) (f ∘ handleCurve) p₀
        (D.comp (mfderiv ((𝓡 1).prod (𝓡 2)) (𝓡 4) handleCurve p₀)) := by
      refine HasMFDerivWithinAt.hasMFDerivAt (hT.comp p₀
        (((contMDiff_handleCurve p₀).mdifferentiableAt (by simp)).hasMFDerivAt.hasMFDerivWithinAt)
        (subset_refl _)) ?_
      filter_upwards [hev] with p hp using (hcurve p hp).1
    have h2 : W.outEnd ∘ (g ∘ polarPair) =ᶠ[𝓝 p₀] f ∘ handleCurve := by
      filter_upwards [hev] with p hp using ((hcurve p hp).2).symm
    have hod : MDifferentiableAt (𝓡 3) (𝓡∂ 4) W.outEnd ((g ∘ polarPair) p₀) :=
      W.contMDiff_outEnd.contMDiffAt.mdifferentiableAt (by simp)
    have h3 := congrArg (fun L : EuclideanSpace ℝ (Fin 1) × Plane →L[ℝ] EuclideanSpace ℝ (Fin 4) =>
      L v) ((mfderiv_comp p₀ hod hGd).symm.trans (h2.mfderiv_eq.trans h1.mfderiv))
    exact h3.trans (congrArg D (mfderiv_handleCurve v.1 v.2))
  let ℓ : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 4)
  have hbd : (𝓡∂ 4).IsBoundaryPoint (W.outEnd ((g ∘ polarPair) p₀)) := W.isBoundaryPoint_outEnd _
  have hℓC : ∀ i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))),
      ℓ (C (Fin.cast h43 i.succ)) = 0 := fun i => by
    rw [hCs i]
    exact Manifold.mfderiv_apply_zero_eq_zero
      (W.contMDiff_outEnd.contMDiffAt.mdifferentiableAt (by simp))
      BoundarylessManifold.isInteriorPoint hbd (b i)
  -- the vectors in the source and their images
  let v : Fin 4 → EuclideanSpace ℝ (Fin 4) :=
    ![EuclideanSpace.single 2 1, (1 / 2 : ℝ) • EuclideanSpace.single 1 1, EuclideanSpace.single 0 1,
      -EuclideanSpace.single 3 1]
  have hvdet : 0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det v := by
    rw [Basis.det_apply]
    simp [v, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Basis.toMatrix_apply, Fin.succAbove]
  have hDbij : Function.Bijective D :=
    ⟨hfi, (LinearMap.injective_iff_surjective (f := D.toLinearMap)).1 hfi⟩
  let A₄ : EuclideanSpace ℝ (Fin 4) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    LinearEquiv.ofBijective D.toLinearMap hDbij
  obtain ⟨hvli, hvsp⟩ := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.is_basis_iff_det.2
    (isUnit_iff_ne_zero.2 hvdet.ne')
  let bv : Basis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)) := Basis.mk hvli hvsp.ge
  have hbv : ∀ k, bv k = v k := fun k => by simp [bv]
  let C₀ : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) ℝ (EuclideanSpace ℝ (Fin 4)) := C
  let C₄ : Basis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)) :=
    C₀.reindex (finCongr finrank_euclideanSpace_fin)
  have hC₄ : ∀ k : Fin 3, C₄ k.succ =
      C₀ (Fin.cast h43 (Fin.cast finrank_euclideanSpace_fin.symm k).succ) := fun k => by
    show C₀.reindex _ k.succ = _
    rw [Basis.reindex_apply]
    rfl
  have bb₁ : ∀ i, (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.reindex (finCongr h₁.symm) i =
      EuclideanSpace.single (Fin.cast h₁ i) (1 : ℝ) := fun i => by
    rw [Basis.reindex_apply, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]; rfl
  have bb₂ : ∀ i, (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex (finCongr h₂.symm) i =
      EuclideanSpace.single (Fin.cast h₂ i) (1 : ℝ) := fun i => by
    rw [Basis.reindex_apply, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]; rfl
  have hsucc : ∀ k : Fin 3, C₄ k.succ = D (v k.succ) := fun k => by
    rw [hC₄]
    refine (hCs _).trans ?_
    rw [hbdef, Basis.reindex_apply, Basis.map_apply, hA]
    refine (hDc _).trans (congrArg D ?_)
    fin_cases k
    · rw [hBl ⟨0, by simp⟩ _ rfl]
      refine (congrArg (fun w : EuclideanSpace ℝ (Fin 1) =>
        (!₂[(0 : ℝ), w 0 / 2, 0, -(0 : ℝ)] : EuclideanSpace ℝ (Fin 4))) (bb₁ _)).trans ?_
      ext j; fin_cases j <;> simp [v]
    · rw [hBr ⟨0, by simp⟩ _ (by simp [finCongr])]
      refine (congrArg (fun w : Plane =>
        (!₂[w 0, (0 : ℝ) / 2, 0, -(w 1)] : EuclideanSpace ℝ (Fin 4))) (bb₂ _)).trans ?_
      ext j; fin_cases j <;> simp [v]
    · rw [hBr ⟨1, by simp⟩ _ (by simp [finCongr])]
      refine (congrArg (fun w : Plane =>
        (!₂[w 0, (0 : ℝ) / 2, 0, -(w 1)] : EuclideanSpace ℝ (Fin 4))) (bb₂ _)).trans ?_
      ext j; fin_cases j <;> simp [v]
  -- the radial direction points outward
  have hneg : ℓ (D (v 0)) < 0 := by
    have hle : ℓ (D (v 0)) ≤ 0 := by
      have hd : HasFDerivWithinAt (writtenInExtChartAt (𝓡 4) (𝓡∂ 4) q₀ f) D s q₀ := by
        have := (hfd.mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt.2
        simp only [PartialEquiv.refl_symm, PartialEquiv.refl_coe,
          extChartAt_model_space_eq_id, preimage_id, range_id, inter_univ, id_eq,
          modelWithCornersSelf_coe] at this
        exact this
      have hmin : IsLocalMinOn (fun y => ℓ (writtenInExtChartAt (𝓡 4) (𝓡∂ 4) q₀ f y)) s q₀ := by
        refine Eventually.of_forall fun y => ?_
        have hb' := hbd
        rw [← hfq, ModelWithCorners.isBoundaryPoint_iff,
          frontier_range_modelWithCornersEuclideanHalfSpace] at hb'
        have h0 : ℓ (writtenInExtChartAt (𝓡 4) (𝓡∂ 4) q₀ f q₀) = 0 := by
          simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_model_space_eq_id,
            PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq, ℓ]
          exact hb'.symm
        show ℓ (writtenInExtChartAt (𝓡 4) (𝓡∂ 4) q₀ f q₀) ≤ _
        rw [h0]
        have hr : writtenInExtChartAt (𝓡 4) (𝓡∂ 4) q₀ f y ∈ range (𝓡∂ 4) := by
          simp only [writtenInExtChartAt, Function.comp_apply, extChartAt,
            OpenPartialHomeomorph.extend, PartialEquiv.coe_trans,
            ModelWithCorners.toPartialEquiv_coe, OpenPartialHomeomorph.toFun_eq_coe]
          exact mem_range_self _
        rw [range_modelWithCornersEuclideanHalfSpace] at hr
        exact hr
      have hcone : -(v 0) ∈ posTangentConeAt s q₀ := by
        refine mem_posTangentConeAt_of_segment_subset ?_
        have hconv : Convex ℝ s :=
          ((convex_closedBall _ _).prod (convex_closedBall _ _)).linear_preimage planes.toLinearMap
        refine hconv.segment_subset hq₀s ?_
        show planes (q₀ + -(v 0)) ∈ fullHandle
        constructor <;> rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two,
          Real.sqrt_le_one] <;> simp [planes_apply, q₀, v] <;> norm_num
      have h0 := hmin.hasFDerivWithinAt_nonneg (ℓ.hasFDerivAt.comp_hasFDerivWithinAt q₀ hd) hcone
      simpa using h0
    refine lt_of_le_of_ne hle fun h0 => ?_
    have hall : ∀ k, ℓ (A₄ (bv k)) = 0 := by
      intro k
      show ℓ (D (bv k)) = 0
      rw [hbv]
      rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
      · exact h0
      · rw [← hsucc, hC₄]
        exact hℓC _
    have hℓ0 : ℓ.toLinearMap ∘ₗ A₄.toLinearMap = 0 := bv.ext fun k => hall k
    obtain ⟨x, hx⟩ := A₄.surjective (EuclideanSpace.single 0 1)
    have := LinearMap.congr_fun hℓ0 x
    simp [hx, ℓ] at this
  have hor : (bv.map A₄).orientation = C₄.orientation := by
    refine Basis.orientation_eq_of_forall_ne _ _ 0 (fun k hk => ?_) ℓ.toLinearMap (fun k hk => ?_)
      ?_ ?_
    · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hk
      rw [Basis.map_apply, hbv, hsucc]
      rfl
    · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hk
      rw [hC₄]
      exact hℓC _
    · rw [Basis.map_apply, hbv]
      exact hneg
    · show ℓ (C₀.reindex _ 0) < 0
      rw [Basis.reindex_apply]
      exact ((Manifold.isOutwardPointing_iff_apply_zero_neg _ _).1 hC0).2
  refine ⟨A₄, fun x => rfl, ?_⟩
  have hstd : (Manifold.Orientation.euclidean 4).toFun q₀ =
      (bv.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation := by
    rw [Basis.orientation_reindex]
    refine congrArg (_root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 4))
      (finCongr finrank_euclideanSpace_fin.symm)) ?_
    rw [Basis.orientation_eq_iff_det_pos]
    rwa [show (bv : Fin 4 → EuclideanSpace ℝ (Fin 4)) = v from funext hbv]
  have hW : @Eq (_root_.Orientation ℝ (EuclideanSpace ℝ (Fin 4))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4))))) (W.orientation.toFun (f q₀))
      (C₄.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation := by
    have hCC : C₄.reindex (finCongr finrank_euclideanSpace_fin.symm) = C₀ :=
      Basis.eq_of_apply_eq fun k => by simp [C₄]
    rw [hCC, hfq]
    exact hC.symm
  rw [hstd, show W.orientation.toFun (h (planes q₀)) = W.orientation.toFun (f q₀) from rfl, hW]
  refine (Manifold.reindex_map_orientation_eq_iff finrank_euclideanSpace_fin
    finrank_euclideanSpace_fin _ bv C₄ A₄).2 ?_
  exact (Basis.orientation_eq_iff_det_pos _ _).1 hor.symm

/-- **A handle with a belt chart has the orientation of its coordinates.** -/
theorem preservesAt_of_hasBeltChart (hh : IsSmoothHandle h) (hbelt : HasBeltChart S h)
    {q : EuclideanSpace ℝ (Fin 4)}
    (hq : planes q ∈ ball (0 : Plane) 1 ×ˢ ball (0 : Plane) 1) :
    MDifferentiableAt (𝓡 4) (𝓡∂ 4) (fun x => h (planes x)) q ∧
      (Manifold.Orientation.euclidean 4).PreservesAt W.orientation (fun x => h (planes x)) q := by
  set s : Set (EuclideanSpace ℝ (Fin 4)) := planes ⁻¹' fullHandle
  set U : Set (EuclideanSpace ℝ (Fin 4)) := planes ⁻¹' (ball 0 1 ×ˢ ball 0 1)
  set f : EuclideanSpace ℝ (Fin 4) → W.carrier := fun x => h (planes x)
  set q₀ : EuclideanSpace ℝ (Fin 4) := !₂[1 / 2, 0, 1, 0]
  have hU : IsOpen U := (isOpen_ball.prod isOpen_ball).preimage planes.continuous
  have hUs : U ⊆ s := preimage_mono (prod_mono ball_subset_closedBall ball_subset_closedBall)
  have hconv : Convex ℝ s :=
    ((convex_closedBall _ _).prod (convex_closedBall _ _)).linear_preimage planes.toLinearMap
  have hUc : IsPreconnected U :=
    (((convex_ball _ _).prod (convex_ball _ _)).linear_preimage planes.toLinearMap).isPreconnected
  have hne : (interior s).Nonempty := ⟨0, interior_maximal hUs hU (by simp [U])⟩
  have hat : ∀ x ∈ U, ContMDiffAt (𝓡 4) (𝓡∂ 4) ∞ f x ∧
      mfderivWithin (𝓡 4) (𝓡∂ 4) f s x = mfderiv (𝓡 4) (𝓡∂ 4) f x ∧
      Function.Bijective (mfderiv (𝓡 4) (𝓡∂ 4) f x) := fun x hx => by
    have hn : s ∈ 𝓝 x := Filter.mem_of_superset (hU.mem_nhds hx) hUs
    obtain ⟨h1, h2⟩ := contMDiffWithinAt_handle hh (hUs hx)
      fun hh => (mem_ball_zero_iff.1 hx.1).ne hh.1
    have he : mfderivWithin (𝓡 4) (𝓡∂ 4) f s x = mfderiv (𝓡 4) (𝓡∂ 4) f x :=
      mfderivWithin_of_mem_nhds hn
    rw [he] at h2
    refine ⟨h1.contMDiffAt hn, he, h2, ?_⟩
    let L : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
      mfderiv (𝓡 4) (𝓡∂ 4) f x
    exact (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 h2
  have hq₀ : q₀ ∈ s ∧ ‖(planes q₀).1‖ ≠ 1 := by
    have h1 : ‖(planes q₀).1‖ = 1 / 2 := by
      simp [planes_apply, q₀, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    refine ⟨⟨mem_closedBall_zero_iff.2 (h1 ▸ by norm_num), ?_⟩, by rw [h1]; norm_num⟩
    simp [planes_apply, q₀, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have hclos : q₀ ∈ closure U := by
    have h1 : q₀ ∈ closure (interior s) := by
      rw [hconv.closure_interior_eq_closure_of_nonempty_interior hne]
      exact subset_closure hq₀.1
    refine closure_mono ?_ h1
    intro x hx
    have hx' : planes x ∈ interior fullHandle := by
      have h2 : x ∈ interior (planes.toHomeomorph ⁻¹' fullHandle) := hx
      rw [← planes.toHomeomorph.preimage_interior fullHandle] at h2
      exact h2
    rwa [interior_prod_eq, interior_closedBall _ one_ne_zero] at hx'
  have hev := Manifold.Orientation.eventually_carriesOrientation_mfderivWithin
    (o := Manifold.Orientation.euclidean 4) (o' := W.orientation)
    ((contMDiffWithinAt_handle hh hq₀.1 fun h1 => hq₀.2 h1.1).1.of_le (by simp))
    (uniqueMDiffOn_iff_uniqueDiffOn.2 (uniqueDiffOn_convex hconv hne)) hq₀.1
    (carriesOrientation_handle_base hh hbelt)
  have hne' : (𝓝[U] q₀).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hclos
  obtain ⟨x₀, hx₀, hxU⟩ :=
    ((hev.filter_mono (nhdsWithin_mono _ hUs)).and self_mem_nhdsWithin).exists
  rw [(hat x₀ hxU).2.1] at hx₀
  refine ⟨(hat q hq).1.mdifferentiableAt (by simp), ?_⟩
  exact Manifold.Orientation.PreservesAt.of_isPreconnected hUc
    (fun x hx => (hat x hx).1.of_le (by simp)) (fun x hx => (hat x hx).2.2) hxU hx₀ hq

/-- **The handle has the orientation of its coordinates.** -/
theorem preservesAt_handle (hS : S.IsTraceWith N.orientation W.orientation
    (Sum.elim W.inEnd W.outEnd) c h) {q : EuclideanSpace ℝ (Fin 4)}
    (hq : planes q ∈ ball (0 : Plane) 1 ×ˢ ball (0 : Plane) 1) :
    MDifferentiableAt (𝓡 4) (𝓡∂ 4) (fun x => h (planes x)) q ∧
      (Manifold.Orientation.euclidean 4).PreservesAt W.orientation (fun x => h (planes x)) q := by
  obtain ⟨g, i, B, hg, hgS, hB, his, hio, -⟩ := exists_beltChart hS
  exact preservesAt_of_hasBeltChart (S := S) hS.2.2.2.2.2.2.2.1
    ⟨g, i, Bᶜ, fun z hz v => ⟨(hg z hz v).1, (hg z hz v).2.1⟩, hgS, hB, his, hio⟩ hq

end FloerTheory.NegativeDefinite.TraceSquare

end
