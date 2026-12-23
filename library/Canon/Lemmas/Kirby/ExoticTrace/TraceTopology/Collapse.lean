/-
A degree one map of a knot trace onto the trace of a tube of the great circle.
-/
import Canon.Lemmas.Kirby.ExoticTrace.CocoreSurface.BallProjection
import Canon.Lemmas.Kirby.ExoticTrace.TraceTopology.ExteriorMap
import Canon.Lemmas.Kirby.KnotTraceData
import Canon.Lemmas.Kirby.ZeroTrace.Boundary
import Canon.Lemmas.Knot.SphereTubeOrientation
import Canon.Lemmas.DehnSurgery.ConjugateTube
import Canon.Lemmas.Knot.TubeCone
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold3.FlatCrossing

/-!
# The collapse of a knot trace onto the trace of the unknot

For a knot `K` with framing `n` let `G` be the map of the sphere which carries a tube of `K` to
the tube `tube n` of the great circle and exterior into exterior.  The cone on `G` on the ball and
the identity of the handle, up to a reflection, give a map of traces.  It carries boundary into
boundary, and over a point of the open ball above the core of the tube it is one to one, smooth
and preserves orientation.

## Main results

* `Kirby.ExoticTrace.mdifferentiableAt_and_preservesAt_ballCone`: the cone near the core.
* `Kirby.ExoticTrace.exists_collapse`: the map of traces.
-/

open Set Metric Function Filter Module
open scoped Topology Manifold ContDiff

noncomputable section

namespace Kirby.ExoticTrace

open Classical in
/-- The cone on a map of the sphere. -/
def ballCone
    (G : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  if hx : x = 0 then 0 else
    ‖x‖ • (G ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hx)⟩ :
      EuclideanSpace ℝ (Fin 4))

variable {G : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- The cone keeps the norm. -/
theorem norm_ballCone (x : EuclideanSpace ℝ (Fin 4)) : ‖ballCone G x‖ = ‖x‖ := by
  rw [ballCone]
  split_ifs with h
  · rw [h]
  · rw [norm_smul, norm_norm, mem_sphere_zero_iff_norm.1 (Subtype.prop _), mul_one]

/-- The cone is homogeneous. -/
theorem ballCone_smul {s : ℝ} (hs : 0 < s) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ballCone G (s • (x : EuclideanSpace ℝ (Fin 4))) = s • (G x : EuclideanSpace ℝ (Fin 4)) := by
  have hn : ‖s • (x : EuclideanSpace ℝ (Fin 4))‖ = s := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs, mem_sphere_zero_iff_norm.1 x.2, mul_one]
  have hne : s • (x : EuclideanSpace ℝ (Fin 4)) ≠ 0 := fun h => by
    rw [h, norm_zero] at hn
    exact hs.ne hn
  have hd : ‖s • (x : EuclideanSpace ℝ (Fin 4))‖⁻¹ • s • (x : EuclideanSpace ℝ (Fin 4)) = x := by
    rw [hn, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
  rw [ballCone, dif_neg hne]
  exact congrArg₂ (· • ·) hn (congrArg (fun y => (G y : EuclideanSpace ℝ (Fin 4))) (Subtype.ext hd))

/-- The cone is the map on the sphere. -/
theorem ballCone_coe (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ballCone G (x : EuclideanSpace ℝ (Fin 4)) = G x := by
  simpa using ballCone_smul (G := G) one_pos x

/-- The cone on a continuous map is continuous. -/
theorem continuous_ballCone (hG : Continuous G) : Continuous (ballCone G) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  rcases eq_or_ne x 0 with rfl | hx
  · have h0 : ballCone G 0 = 0 := by simp [ballCone]
    rw [ContinuousAt, h0]
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    simpa [norm_ballCone] using (continuous_norm.tendsto (0 : EuclideanSpace ℝ (Fin 4)))
  · have hS : IsOpen {y : EuclideanSpace ℝ (Fin 4) | y ≠ 0} := isOpen_ne
    have hc : ContinuousOn (ballCone G) {y | y ≠ 0} := by
      rw [continuousOn_iff_continuous_domRestrict]
      let dir : {y : EuclideanSpace ℝ (Fin 4) | y ≠ 0} → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
        fun y => ⟨‖y.1‖⁻¹ • y.1, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm y.2)⟩
      have hdir : Continuous dir :=
        ((continuous_subtype_val.norm.inv₀ fun y => norm_ne_zero_iff.2 y.2).smul
          continuous_subtype_val).subtype_mk _
      have hcont : Continuous fun y : {y : EuclideanSpace ℝ (Fin 4) | y ≠ 0} =>
          ‖y.1‖ • (G (dir y) : EuclideanSpace ℝ (Fin 4)) :=
        continuous_subtype_val.norm.smul (continuous_subtype_val.comp (hG.comp hdir))
      refine hcont.congr fun y => ?_
      rw [domRestrict_apply, ballCone, dif_neg (show (y : EuclideanSpace ℝ (Fin 4)) ≠ 0 from y.2)]
    exact hc.continuousAt (hS.mem_nhds hx)

variable {m k : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

/-- The cone over a positive tube preserves orientation and is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_cone (T : Knot.Tube L)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) (i : Fin m)
    {u : EuclideanSpace ℝ (Fin 4)} (hu : 0 < u 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
        (T.cone i) u ∧
      (Manifold.Orientation.euclidean 4).PreservesAt (Manifold.Orientation.euclidean 4)
        (T.cone i) u := by
  have hsm : ContDiff ℝ ∞ (T.cone i) := by
    rw [Knot.Tube.cone_eq]
    exact (EuclideanSpace.proj (0 : Fin 4)).contDiff.smul
      ((T.contDiff_coe i).comp Knot.Tube.coneProj.contDiff)
  have hA : HasFDerivAt (T.cone i) (fderiv ℝ (T.cone i) u) u :=
    (hsm.differentiable (by simp) u).hasFDerivAt
  have hcol : ∀ a j : Fin 4,
      fderiv ℝ (T.cone i) u (EuclideanSpace.single j 1) a = T.coneJacobian i u a j := fun a j => by
    have h := ((EuclideanSpace.proj (𝕜 := ℝ) a).hasFDerivAt.comp u hA).unique
      (T.hasFDerivAt_cone_apply i u a)
    have h' := DFunLike.congr_fun h (EuclideanSpace.single j (1 : ℝ))
    simpa [Finset.sum_ite_eq', Pi.single_apply] using h'
  have hdet : 0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
      fun j => fderiv ℝ (T.cone i) u (EuclideanSpace.single j (1 : ℝ)) := by
    have hJ : 0 < (T.coneJacobian i u).det := by
      rw [T.det_coneJacobian]
      exact mul_pos (pow_pos hu 3) ((Knot.Tube.preservesOrientation_sphere_iff T).1 hT i _)
    refine lt_of_lt_of_eq hJ ?_
    rw [Basis.det_apply]
    congr 1
    ext a j
    simp [Basis.toMatrix_apply, hcol]
  refine ⟨?_, Manifold.Orientation.euclidean_preservesAt_iff_det_pos.2 hdet⟩
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => hsm.contMDiff y) ?_
  rw [mfderiv_eq_fderiv]
  have hli := ((Basis.is_basis_iff_det (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis).2
    hdet.ne'.isUnit)
  have hsurj : Surjective (fderiv ℝ (T.cone i) u).toLinearMap := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hli.2]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨j, rfl⟩
    exact LinearMap.mem_range_self _ _
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ (T.cone i) u).toLinearMap) rfl).2 hsurj, hsurj⟩

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The cone of a map carrying one positive tube to another, above the core of the tube. -/
theorem mdifferentiableAt_and_preservesAt_ballCone (T : Knot.Tube K) (V : Knot.Tube K')
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (hV : V.PreservesOrientation (Manifold.sphereOrientation 3))
    (hG : ∀ t w, ‖w‖ ≤ 1 → G (T 0 (t, w)) = V 0 (t, w)) :
    MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (ballCone G)
        ((1 / 2 : ℝ) • (T 0 (0, 0) : EuclideanSpace ℝ (Fin 4))) ∧
      (Manifold.Orientation.euclidean 4).PreservesAt (Manifold.Orientation.euclidean 4)
        (ballCone G) ((1 / 2 : ℝ) • (T 0 (0, 0) : EuclideanSpace ℝ (Fin 4))) := by
  set u : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 (1 / 2) with hu_def
  have hu : 0 < u 0 := by simp [hu_def]
  have hTu : T.cone 0 u = (1 / 2 : ℝ) • (T 0 (0, 0) : EuclideanSpace ℝ (Fin 4)) := by
    simp [Knot.Tube.cone, hu_def]
    congr
  obtain ⟨hd, ho⟩ := isLocalDiffeomorphAt_cone T hT 0 hu
  obtain ⟨hd', ho'⟩ := isLocalDiffeomorphAt_cone V hV 0 hu
  have hev : ∀ᶠ v in 𝓝 u, ballCone G (T.cone 0 v) = V.cone 0 v := by
    have hc : Continuous fun v : EuclideanSpace ℝ (Fin 4) => (v 0, v 2 ^ 2 + v 3 ^ 2) := by fun_prop
    have hmem : (Ioi (0 : ℝ) ×ˢ Iio (1 : ℝ)) ∈ 𝓝 (u 0, u 2 ^ 2 + u 3 ^ 2) :=
      (isOpen_Ioi.prod isOpen_Iio).mem_nhds ⟨hu, by simp [hu_def]⟩
    filter_upwards [hc.continuousAt.eventually_mem hmem] with v hv
    have hw : ‖(⟨v 2, v 3⟩ : ℂ)‖ ≤ 1 := by
      rw [← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.normSq_mk]
      have h2 : v 2 ^ 2 + v 3 ^ 2 < 1 := hv.2
      nlinarith [h2]
    rw [Knot.Tube.cone, ballCone_smul hv.1, hG _ _ hw]
    rfl
  have hC : ballCone G =ᶠ[𝓝 (T.cone 0 u)] V.cone 0 ∘ hd.localInverse := by
    have hinv : hd.localInverse (T.cone 0 u) = u := hd.localInverse_left_inv hd.localInverse_mem_target
    have hct : Tendsto hd.localInverse (𝓝 (T.cone 0 u)) (𝓝 u) := by
      have := hd.localInverse_contMDiffAt.continuousAt.tendsto
      rwa [hinv] at this
    filter_upwards [hct.eventually hev, hd.localInverse_eventuallyEq_right] with y hy hy'
    rw [comp_apply, ← hy]
    exact congrArg (ballCone G) hy'.symm
  have hCd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (ballCone G) (T.cone 0 u) := by
    have hinv : hd.localInverse (T.cone 0 u) = u := hd.localInverse_left_inv hd.localInverse_mem_target
    exact ((hinv.symm ▸ hd'.mdifferentiableAt (by simp) :
      MDifferentiableAt _ _ (V.cone 0) (hd.localInverse (T.cone 0 u))).comp _
        (hd.localInverse_contMDiffAt.mdifferentiableAt (by simp))).congr_of_eventuallyEq hC
  rw [← hTu]
  exact ⟨hCd, ho.of_comp_right (ho'.congr_of_eventuallyEq (hev.mono fun v hv => hv.symm))
    hCd (hd.mdifferentiableAt (by simp))⟩

/-- The disc coordinate of a possibly reflected tube. -/
def discReflect (c : Bool) : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1) :=
  ⟨fun b => ⟨(Knot.Tube.discConjIf c ((0 : ℝ), (b : ℂ))).2, mem_closedBall_zero_iff.2 (by
      rw [Knot.Tube.norm_discConjIf_snd]
      exact mem_closedBall_zero_iff.1 b.2)⟩,
    ((Knot.Tube.discConjIf c).continuous.comp
      (continuous_const.prodMk continuous_subtype_val)).snd.subtype_mk _⟩

/-- The reflection keeps the norm. -/
theorem norm_discReflect (c : Bool) (b : closedBall (0 : ℂ) 1) :
    ‖(discReflect c b : ℂ)‖ = ‖(b : ℂ)‖ :=
  Knot.Tube.norm_discConjIf_snd c _

/-- The reflection of a point of the solid torus. -/
theorem discConjIf_eq (c : Bool) (t : ℝ) (w : ℂ) :
    Knot.Tube.discConjIf c (t, w) = (t, (Knot.Tube.discConjIf c ((0 : ℝ), w)).2) := by
  cases c <;> rfl

variable {n : ℤ} {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) 1 X] {o : Manifold.Orientation (𝓡∂ 4) X}
  {U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanHalfSpace 4) U]
  [IsManifold (𝓡∂ 4) ∞ U] [IsManifold (𝓡∂ 4) 1 U] {oU : Manifold.Orientation (𝓡∂ 4) U}

/-- **The collapse.**  An `n`-trace maps onto a manifold glued along the tube `tube n` of the great
circle, boundary into boundary, so that some interior point of the target has one preimage, near
which the map is differentiable and preserves orientation. -/
theorem exists_collapse (h : IsKnotTrace K n X o)
    (H : TraceGluing (Knot.SphereTube.tube n) U)
    (hH : ∀ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (Manifold.Orientation.euclidean 4).PreservesAt oU H.ball p) :
    ∃ f : C(X, U), (∀ x ∈ (𝓡∂ 4).boundary X, f x ∈ (𝓡∂ 4).boundary U) ∧
      ∃ x, (𝓡∂ 4).IsInteriorPoint x ∧ (𝓡∂ 4).IsInteriorPoint (f x) ∧
        MDifferentiableAt (𝓡∂ 4) (𝓡∂ 4) f x ∧ o.PreservesAt oU f x ∧
        ∀ y, f y = f x → y = x := by
  obtain ⟨hX, T, hlk, φ, g, η, hg, hη, hgd, hηd, hor⟩ := isKnotTrace_iff.1 h
  let D : TraceGluing T X := ⟨φ, g, η, hg, hη, hgd, hηd⟩
  obtain ⟨c, hc⟩ := T.exists_conjOn_preserves (Manifold.sphereOrientation 3)
  have hlk' : ((T.conjOn c).corePair 0).sphereLinkingNumber 0 1 = n := by
    rw [← hlk]
    congr 1
    refine Knot.Link.ext fun j t => ?_
    fin_cases j
    · exact ((T.conjOn c).corePair_zero 0 t).trans (T.corePair_zero 0 t).symm
    · exact ((T.conjOn c).corePair_one 0 t).trans ((T.conjOn_apply_one c 0 t).trans
        (T.corePair_one 0 t).symm)
  obtain ⟨S, hS, hSext⟩ := exists_sphereMap_framing (T.conjOn c) hc hlk'
  have hV : (Knot.SphereTube.tube n).PreservesOrientation (Manifold.sphereOrientation 3) :=
    (Knot.Tube.preservesOrientation_sphere_iff _).2 fun i x =>
      Knot.SphereTube.frameDet_tube_pos n i x
  have hST : ∀ (a : Circle) (b : closedBall (0 : ℂ) 1),
      S (attachingMap T 0 (a, b)) =
        attachingMap (Knot.SphereTube.tube n) 0 (a, discReflect (c 0) b) := fun a b => by
    show S (T 0 (Complex.arg (a : ℂ), (b : ℂ))) =
      Knot.SphereTube.tube n 0 (Complex.arg (a : ℂ), (discReflect (c 0) b : ℂ))
    have he : T 0 (Complex.arg (a : ℂ), (b : ℂ)) =
        T.conjOn c 0 (Complex.arg (a : ℂ), (discReflect (c 0) b : ℂ)) := by
      rw [T.conjOn_apply]
      refine congrArg (T 0) ?_
      have hh := Knot.Tube.discConjIf_discConjIf (c 0) (Complex.arg (a : ℂ), (b : ℂ))
      rw [discConjIf_eq (c 0) _ (b : ℂ)] at hh
      exact hh.symm
    rw [he]
    exact hS _ _ (mem_closedBall_zero_iff.1 (discReflect (c 0) b).2)
  -- the map of traces
  set C := ballCone (G := fun x => S x) with hC
  have hCb : ∀ p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, C p ∈ closedBall 0 1 := fun p =>
    mem_closedBall_zero_iff.2 ((norm_ballCone _).trans_le (mem_closedBall_zero_iff.1 p.2))
  let Φ : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊕
      Fin 1 × closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1 → Trace (attachingMap (Knot.SphereTube.tube n)) :=
    Sum.elim (fun p => Trace.ball _ ⟨C p, hCb p⟩)
      fun q => Trace.handle _ 0 (q.2.1, discReflect (c 0) q.2.2)
  have hΦc : Continuous Φ := continuous_sum_dom.2
    ⟨(Trace.continuous_ball _).comp
        (((continuous_ballCone S.continuous).comp continuous_subtype_val).subtype_mk _),
      (Trace.continuous_handle _ 0).comp (((continuous_fst.comp continuous_snd)).prodMk
        ((discReflect (c 0)).continuous.comp (continuous_snd.comp continuous_snd)))⟩
  have hrel : ∀ x y, traceRel (attachingMap T) x y → Φ x = Φ y := by
    rintro _ _ ⟨i, a, b, rfl, rfl⟩
    obtain rfl := Subsingleton.elim i 0
    refine Eq.trans (congrArg (Trace.ball _) (Subtype.ext ?_))
      (Trace.ball_tube (attachingMap (Knot.SphereTube.tube n)) 0 a (discReflect (c 0) b))
    show C (attachingMap T 0 (a, b) : EuclideanSpace ℝ (Fin 4)) = _
    rw [hC, ballCone_coe]
    exact congrArg Subtype.val (hST a b)
  let f : C(X, U) := ⟨fun x => H.toHomeomorph (Quot.lift Φ hrel (D.toHomeomorph.symm x)),
    H.toHomeomorph.continuous.comp
      ((continuous_quot_lift hrel hΦc).comp D.toHomeomorph.symm.continuous)⟩
  have hfb : ∀ p, ‖p‖ ≤ 1 → f (D.ball p) = H.ball (C p) := fun p hp => by
    rw [D.ball_eq ⟨p, mem_closedBall_zero_iff.2 hp⟩,
      H.ball_eq ⟨C p, hCb ⟨p, mem_closedBall_zero_iff.2 hp⟩⟩]
    exact congrArg (fun z => H.toHomeomorph (Quot.lift Φ hrel z))
      (D.toHomeomorph.symm_apply_apply _)
  have hfh : ∀ q : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1,
      f (D.handle ((q.1 : ℂ), (q.2 : ℂ))) = H.handle ((q.1 : ℂ), (discReflect (c 0) q.2 : ℂ)) :=
    fun q => by
      rw [D.handle_eq q, H.handle_eq (q.1, discReflect (c 0) q.2)]
      exact congrArg (fun z => H.toHomeomorph (Quot.lift Φ hrel z))
        (D.toHomeomorph.symm_apply_apply _)
  refine ⟨f, fun x hx => ?_, ?_⟩
  · rw [D.boundary_eq] at hx
    obtain ⟨z, hz | hz, rfl⟩ := hx
    · obtain ⟨y, hy, rfl⟩ := hz
      have hyT : y ∉ (T.conjOn c).openTube := by
        rw [T.openTube_conjOn c]
        intro hmem
        obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, e⟩ := mem_iUnion.1 hmem
        obtain rfl := Subsingleton.elim i 0
        refine hy 0 (Circle.exp t) ⟨w, ball_subset_closedBall hw⟩ (mem_ball_zero_iff.1 hw) ?_
        rw [attachingMap_exp]
        exact e
      rw [H.boundary_eq]
      refine ⟨Trace.ball _ ⟨S y, sphere_subset_closedBall (S y).2⟩, Or.inl ⟨S y, ?_, rfl⟩, ?_⟩
      · intro i a b hb e
        exact hSext y hyT (e ▸ (Knot.Tube.apply_mem_openTube_iff _).2 hb)
      · refine congrArg H.toHomeomorph ?_
        show _ = Quot.lift Φ hrel (D.toHomeomorph.symm (D.toHomeomorph _))
        rw [Homeomorph.symm_apply_apply]
        exact congrArg (Trace.ball _) (Subtype.ext (ballCone_coe (G := fun x => S x) y).symm)
    · obtain ⟨i, ⟨a, b⟩, hb, rfl⟩ := mem_iUnion.1 hz
      obtain rfl := Subsingleton.elim i 0
      rw [← D.handle_eq (a, b), hfh (a, b)]
      exact H.handle_mem_boundary (mem_closedBall_zero_iff.1 a.2)
        ((norm_discReflect _ b).trans hb)
  -- the point above the core
  set p : EuclideanSpace ℝ (Fin 4) :=
    (1 / 2 : ℝ) • (T.conjOn c 0 (0, 0) : EuclideanSpace ℝ (Fin 4)) with hp_def
  have hp : ‖p‖ < 1 := by
    rw [hp_def, norm_smul, mem_sphere_zero_iff_norm.1 (T.conjOn c 0 (0, 0)).2]
    norm_num
  have hCp : C p = (1 / 2 : ℝ) • (Knot.SphereTube.tube n 0 (0, 0) : EuclideanSpace ℝ (Fin 4)) := by
    rw [hC, hp_def, ballCone_smul (by norm_num)]
    exact congrArg ((1 / 2 : ℝ) • ·) (congrArg Subtype.val (hS 0 0 (by simp)))
  have hCp1 : ‖C p‖ < 1 := (norm_ballCone p).trans_lt hp
  obtain ⟨hCd, hCo⟩ := mdifferentiableAt_and_preservesAt_ballCone (G := fun x => S x)
    (T.conjOn c) (Knot.SphereTube.tube n) hc hV fun t w hw => hS t w hw
  have hgp := isLocalDiffeomorphAt_ball D hp
  have hHp := isLocalDiffeomorphAt_ball H hCp1
  have hint : ∀ {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
      [IsManifold (𝓡∂ 4) ∞ W] {K₀ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
      {T₀ : Knot.Tube K₀} (E : TraceGluing T₀ W) {q : EuclideanSpace ℝ (Fin 4)}, ‖q‖ < 1 →
      (𝓡∂ 4).IsInteriorPoint (E.ball q) := by
    intro W _ _ _ K₀ T₀ E q hq
    refine ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hb => ?_
    have hb' : E.ball q ∈ (𝓡∂ 4).boundary W := hb
    rw [E.boundary_eq] at hb'
    obtain ⟨z, hz, hzq⟩ := hb'
    rw [E.ball_eq ⟨q, mem_closedBall_zero_iff.2 hq.le⟩] at hzq
    obtain rfl := E.toHomeomorph.injective hzq
    rcases hz with ⟨y, -, hy⟩ | hz
    · have hyq : (y : EuclideanSpace ℝ (Fin 4)) = q :=
        congrArg Subtype.val (Trace.ball_injective _ hy)
      exact hq.ne (hyq ▸ mem_sphere_zero_iff_norm.1 y.2)
    · obtain ⟨i, q', -, hq'⟩ := mem_iUnion.1 hz
      obtain ⟨h1, h2⟩ := (Trace.ball_eq_handle_iff _).1 hq'.symm
      rw [Trace.attach_of_norm_eq_one _ (q := (i, q')) h1] at h2
      exact hq.ne ((congrArg norm (congrArg Subtype.val h2)).trans
        (mem_sphere_zero_iff_norm.1 (attachingMap T₀ i _).2))
  have hgdiff : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡∂ 4) D.ball p :=
    hgp.mdifferentiableAt (by simp)
  have hloc : ∀ᶠ y in 𝓝 p, f (D.ball y) = H.ball (C y) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hp)] with y hy
    exact hfb y (mem_ball_zero_iff.1 hy).le
  have hHCd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡∂ 4) (H.ball ∘ C) p :=
    MDifferentiableAt.comp p (hHp.mdifferentiableAt (by simp)) hCd
  have hfd : MDifferentiableAt (𝓡∂ 4) (𝓡∂ 4) f (D.ball p) := by
    have hinv : hgp.localInverse (D.ball p) = p :=
      hgp.localInverse_left_inv hgp.localInverse_mem_target
    have hct : Tendsto hgp.localInverse (𝓝 (D.ball p)) (𝓝 p) := by
      have := hgp.localInverse_contMDiffAt.continuousAt.tendsto
      rwa [hinv] at this
    refine ((hinv.symm ▸ hHCd : MDifferentiableAt _ (𝓡∂ 4) (H.ball ∘ C)
      (hgp.localInverse (D.ball p))).comp _
        (hgp.localInverse_contMDiffAt.mdifferentiableAt (by simp))).congr_of_eventuallyEq ?_
    filter_upwards [hct.eventually hloc, hgp.localInverse_eventuallyEq_right] with y hy hy'
    exact (congrArg f hy'.symm).trans hy
  refine ⟨D.ball p, hint D hp, hfb p hp.le ▸ hint H hCp1, hfd, ?_, fun y hy => ?_⟩
  · refine (hor p (mem_ball_zero_iff.2 hp)).of_comp_right ?_ hfd hgdiff
    exact (Manifold.Orientation.PreservesAt.comp (hH _ (mem_ball_zero_iff.2 hCp1)) hCo
      (hHp.mdifferentiableAt (by simp)) hCd).congr_of_eventuallyEq
        (hloc.mono fun z hz => hz.symm)
  rw [hfb p hp.le] at hy
  rcases D.exists_ball_or_handle y with ⟨q, hq, rfl⟩ | ⟨q, h1, h2, rfl⟩
  · rw [hfb q hq] at hy
    have hqC : C q = C p :=
      H.injOn_ball (hCb ⟨q, mem_closedBall_zero_iff.2 hq⟩)
        (mem_closedBall_zero_iff.2 hCp1.le) hy
    have hnq : ‖q‖ = 1 / 2 := by
      rw [← norm_ballCone (G := fun x => S x) q, ← hC, hqC, hC, norm_ballCone, hp_def, norm_smul,
        mem_sphere_zero_iff_norm.1 (T.conjOn c 0 (0, 0)).2]
      norm_num
    let z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := ⟨(2 : ℝ) • q, mem_sphere_zero_iff_norm.2 (by
      rw [norm_smul, hnq]; norm_num)⟩
    have hqz : q = (1 / 2 : ℝ) • (z : EuclideanSpace ℝ (Fin 4)) := by
      simp [z, smul_smul]
    have hSz : S z = Knot.SphereTube.tube n 0 (0, 0) := by
      refine Subtype.ext (smul_right_injective _ (by norm_num : (1 / 2 : ℝ) ≠ 0) ?_)
      show (1 / 2 : ℝ) • (S z : EuclideanSpace ℝ (Fin 4)) =
        (1 / 2 : ℝ) • (Knot.SphereTube.tube n 0 (0, 0) : EuclideanSpace ℝ (Fin 4))
      rw [← hCp, ← hqC, hqz, hC, ballCone_smul (by norm_num)]
    by_cases hz : z ∈ (T.conjOn c).openTube
    · obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, e⟩ := mem_iUnion.1 hz
      obtain rfl := Subsingleton.elim i 0
      rw [← e, hS t w (mem_ball_zero_iff.1 hw).le] at hSz
      obtain ⟨-, hw0, k, hk⟩ := (Knot.SphereTube.tube n).injective hSz
      refine congrArg D.ball ?_
      rw [hqz, hp_def, ← e, hw0, show t = 0 + k * (2 * Real.pi) by linarith,
        (T.conjOn c).periodic_int]
    · exact absurd (hSz ▸ (Knot.Tube.apply_mem_openTube_iff _).2 (by simp)) (hSext z hz)
  · rw [hfh (⟨q.1, mem_closedBall_zero_iff.2 h1⟩, ⟨q.2, mem_closedBall_zero_iff.2 h2⟩)] at hy
    obtain ⟨a, -, ha⟩ := (H.ball_eq_handle_iff hCp1.le
      (q := (q.1, (discReflect (c 0) ⟨q.2, mem_closedBall_zero_iff.2 h2⟩ : ℂ))) h1
      (mem_closedBall_zero_iff.1
        (discReflect (c 0) ⟨q.2, mem_closedBall_zero_iff.2 h2⟩).2)).1 hy.symm
    exact absurd ((congrArg norm ha).trans (norm_tubePoint _ _)) hCp1.ne

end Kirby.ExoticTrace

end
