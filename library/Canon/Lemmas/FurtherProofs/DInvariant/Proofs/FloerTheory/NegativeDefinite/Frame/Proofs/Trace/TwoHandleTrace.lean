import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bordism.EndsBoundary
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bordism.SaddlePotential
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Frame.Proofs.Trace.AdaptedHeight
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Frame.Proofs.Trace.HandleCylinder
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.CobordismMaps.TraceSphere
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.OneTwo

/-!
# A bordism of one two-handle is the trace of a surgery

The cylinder and the handle of a saddle flow make the bordism the trace of the surgery along the
framed circle of the low feet, its second coordinate conjugated against a positively oriented
tube.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.IsSaddleFlow.isTraceWith`: the trace of a
  saddle flow.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.IsSaddleFlow.exists_trace`: with the
  surgery, from any saddle flow.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_isSaddleFlow_of_hasTwoHandles`,
  `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_trace_of_hasTwoHandles`: a bordism
  of one two-handle. -/

open Set Filter Function Topology Manifold

open Canon (coreCircle exchangeCircles circleDir)

open FurtherProofs.DInvariant.BordismPresentation.Signature (orbitPoint)

open FloerAnalysis (BasedThreeManifold)
open FurtherProofs.DInvariant.FloerAnalysis (Piece planeIso traceSphere HasTwoHandles)

open scoped Manifold ContDiff ComplexConjugate

noncomputable section

attribute [local instance] finrank_real_complex_fact'

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open FurtherProofs.DInvariant

/-- A point of the handle in the coordinates of two planes. -/
def handlePlanes :
    (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] (ℂ × ℂ) :=
  planeIso.toContinuousLinearEquiv.prodCongr planeIso.toContinuousLinearEquiv

/-- The coordinates of two planes keep the handle. -/
theorem handlePlanes_mem {q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)} :
    handlePlanes q ∈ handleDisc ↔ q ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [mem_handleDisc, show (handlePlanes q).1 = planeIso q.1 from rfl,
    show (handlePlanes q).2 = planeIso q.2 from rfl, LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.norm_map, Set.mem_prod, mem_closedBall_zero_iff, mem_closedBall_zero_iff]

/-- The complex coordinate of a point of the unit circle of the plane has norm one. -/
theorem norm_plane_circle (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ‖planeIso (u : EuclideanSpace ℝ (Fin 2))‖ = 1 :=
  (LinearIsometryEquiv.norm_map _ _).trans (mem_sphere_zero_iff_norm.1 u.2)

/-- The complex coordinate of a point of the unit circle of the plane is a phase. -/
theorem exists_plane_circle_eq (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ∃ t : ℝ, planeIso (u : EuclideanSpace ℝ (Fin 2)) = Complex.exp (t * Complex.I) :=
  let ⟨t, ht⟩ := Complex.norm_eq_one_iff _ |>.1 (norm_plane_circle u)
  ⟨t, ht.symm⟩

/-- A point of the unit circle of the plane is its own direction. -/
theorem coe_circleDir_planeIso (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    (circleDir (planeIso (u : EuclideanSpace ℝ (Fin 2))) : ℂ) =
      planeIso (u : EuclideanSpace ℝ (Fin 2)) := by
  have h := norm_plane_circle u
  rw [Canon.circleDir_coe (norm_ne_zero_iff.1 (h.trans_ne one_ne_zero)), h, Complex.ofReal_one,
    inv_one, one_mul]

variable {M N : BordismB.ClosedOrientedManifold 3} {U : Type} [TopologicalSpace U]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U] [IsManifold (𝓡 4) ∞ U] {W : BordismB M N}
  {ι : U → W.carrier} {φ : ℝ → U → U} {X : U → EuclideanSpace ℝ (Fin 4)} {b : ℂ × ℂ → U} {p : U}
  {κ : M.carrier → U} {κ' : N.carrier → U} {oU : Manifold.Orientation (𝓡 4) U}
  {C : EuclideanHalfSpace 1 × M.carrier → W.carrier}
  {C' : EuclideanHalfSpace 1 × N.carrier → W.carrier}

/-- The framed circle `Sp` is made of the low feet of the box. -/
def IsLowSphere [Nonempty M.carrier] (φ : ℝ → U → U) (κ : M.carrier → U) (b : ℂ × ℂ → U)
    (Sp : Manifold.FramedSphere.Embedding M.orientation 1 2) : Prop :=
  ∀ (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (v : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1),
    Sp.toFun (u, v) = lowFoot φ κ b (circleDir (planeIso (u : EuclideanSpace ℝ (Fin 2))),
      planeIso (v : EuclideanSpace ℝ (Fin 2)))

namespace IsSaddleFlow

variable [Nonempty M.carrier] [Nonempty N.carrier]
  (S : IsSaddleFlow W ι φ X b p κ κ' oU C C')

include S

/-- The high feet over the core, with the disc of the core, are the belt sphere. -/
theorem isBeltSphere_highFoot {Sp : Manifold.FramedSphere.Embedding M.orientation 1 2}
    (hSp : IsLowSphere φ κ b Sp) :
    Sp.IsBeltSphere (crossMap φ κ' κ) (coreCircle (highFoot φ κ' b)) := by
  obtain ⟨hd, he⟩ := S.isOpenEmbedding_highFoot
  let j : EuclideanSpace ℝ (Fin 2) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → Circle × ℂ :=
    fun q => (circleDir (planeIso (q.2 : EuclideanSpace ℝ (Fin 2))), planeIso q.1)
  have hne : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      planeIso (u : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun u => by
    rw [← norm_ne_zero_iff, norm_plane_circle]
    exact one_ne_zero
  have hdir := coe_circleDir_planeIso
  have hji : Injective j := fun q q' h => by
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    exact Prod.ext (planeIso.injective h₂) (Subtype.ext (planeIso.injective ((hdir q.2).symm.trans
      ((congrArg (fun z : Circle => (z : ℂ)) h₁).trans (hdir q'.2)))))
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 2)
  have hI : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℂ) ∞ planeIso :=
    planeIso.toContinuousLinearEquiv.contDiff.contMDiff
  have hu : ContMDiff ((𝓡 2).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞
      fun q : EuclideanSpace ℝ (Fin 2) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 =>
        planeIso (q.2 : EuclideanSpace ℝ (Fin 2)) :=
    hI.comp ((contMDiff_coe_sphere (n := 1)).comp contMDiff_snd)
  have hj : ∀ q, ContMDiffAt ((𝓡 2).prod (𝓡 1)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ j q := fun q =>
    ((Canon.RokhlinTrace.contMDiffOn_circleDir.contMDiffAt
      (isOpen_compl_singleton.mem_nhds (hne q.2))).comp q (hu q)).prodMk
        ((hI.comp contMDiff_fst) q)
  refine ⟨highFoot φ κ' b ∘ j, (he.injective.comp hji).injOn,
    fun q _ => ((hd _).contMDiffAt.comp q (hj q)).contMDiffWithinAt, fun q _ => ?_, ?_,
    fun u v w θ hθ hw => ?_⟩
  · have hjd : Injective (mfderiv ((𝓡 2).prod (𝓡 1)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) j q) := by
      let P : Circle × ℂ → ℂ × ℂ := fun x => ((x.1 : ℂ), x.2)
      let Φ : EuclideanSpace ℝ (Fin 2) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℂ × ℂ :=
        fun q => (planeIso (q.2 : EuclideanSpace ℝ (Fin 2)), planeIso q.1)
      have hP : MDifferentiableAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) P (j q) :=
        (((contMDiff_coe_sphere (n := 1) (m := ∞)).comp contMDiff_fst).prodMk
          contMDiff_snd).mdifferentiableAt (by simp)
      refine Manifold.injective_mfderiv_of_comp_eventuallyEq
        ((hj q).mdifferentiableAt (by simp)) hP (Φ := Φ)
        (Eventually.of_forall fun x => Prod.ext (hdir x.2) rfl) ?_
      have hI' : ∀ x : EuclideanSpace ℝ (Fin 2), HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          𝓘(ℝ, ℂ) planeIso x
          (planeIso.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) :=
        fun x => planeIso.toContinuousLinearEquiv.hasFDerivAt.hasMFDerivAt
      have hv : MDifferentiableAt (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2)) q.2 :=
        (contMDiff_coe_sphere (n := 1) (m := 1) q.2).mdifferentiableAt one_ne_zero
      have h' : HasMFDerivAt ((𝓡 2).prod (𝓡 1)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) Φ q _ :=
        ((hI' (q.2 : EuclideanSpace ℝ (Fin 2))).comp q
          (hv.hasMFDerivAt.comp q (hasMFDerivAt_snd (I := 𝓡 2) (I' := 𝓡 1) q))).prodMk
          ((hI' q.1).comp q (hasMFDerivAt_fst (I := 𝓡 2) (I' := 𝓡 1) q))
      rw [h'.mfderiv]
      intro v w hvw
      refine Prod.ext (planeIso.injective (Prod.mk.inj hvw).2) ?_
      exact injective_mvfderiv_subtypeVal_sphere q.2 (planeIso.injective (Prod.mk.inj hvw).1)
    have hmd := (hd (j q)).mdifferentiableAt (by simp)
    rw [mfderiv_comp q hmd ((hj q).mdifferentiableAt (by simp))]
    have hinj : Injective ((mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) (highFoot φ κ' b) (j q)).comp
        (mfderiv ((𝓡 2).prod (𝓡 1)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) j q)) := fun v w hvw =>
      hjd (((hd (j q)).mfderivToContinuousLinearEquiv (by simp)).injective hvw)
    let L : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) (highFoot φ κ' b) (j q)).comp
        (mfderiv ((𝓡 2).prod (𝓡 1)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) j q)
    refine ⟨hinj,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap) ?_).1 hinj⟩
    simp
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, rfl⟩
      have hz : planeIso.symm (z : ℂ) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
        rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, Circle.norm_coe]
      refine ⟨(0, ⟨_, hz⟩), ⟨rfl, mem_univ _⟩, congrArg (highFoot φ κ' b) (Prod.ext ?_ ?_)⟩
      · show circleDir (planeIso (planeIso.symm (z : ℂ))) = z
        rw [LinearIsometryEquiv.apply_symm_apply, circleDir_coe_circle]
      · exact map_zero planeIso
    · rintro _ ⟨⟨x, v⟩, ⟨rfl : x = 0, -⟩, rfl⟩
      exact ⟨circleDir (planeIso (v : EuclideanSpace ℝ (Fin 2))),
        congrArg (highFoot φ κ' b) (Prod.ext rfl (map_zero planeIso).symm)⟩
  · set a := planeIso (u : EuclideanSpace ℝ (Fin 2))
    set c := planeIso (v : EuclideanSpace ℝ (Fin 2))
    have hθc : (θ : ℂ) * c ≠ 0 := mul_ne_zero (by exact_mod_cast hθ.1.ne') (hne v)
    have hn : ‖(θ : ℂ) * c‖ = θ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hθ.1.le,
        norm_plane_circle, mul_one]
    have hex : exchangeCircles (circleDir a, (θ : ℂ) * c) =
        j (θ • (u : EuclideanSpace ℝ (Fin 2)), v) := by
      refine Prod.ext ?_ ?_
      · refine Circle.ext ?_
        show ((Circle.exp ((θ : ℂ) * c).arg : Circle) : ℂ) = (circleDir c : ℂ)
        rw [Complex.arg_real_mul _ hθ.1, hdir, Circle.coe_exp]
        have h := Complex.norm_mul_exp_arg_mul_I c
        rwa [norm_plane_circle, Complex.ofReal_one, one_mul] at h
      · show (‖(θ : ℂ) * c‖ : ℂ) * (circleDir a : ℂ) = planeIso (θ • _)
        rw [hn, hdir, map_smul, Complex.real_smul]
    have hfoot : lowFoot φ κ b (circleDir a, (θ : ℂ) * c) ∉ coreCircle (lowFoot φ κ b) :=
      fun ⟨z, hz⟩ => hθc (congrArg Prod.snd (S.isOpenEmbedding_lowFoot.2.injective hz)).symm
    show crossMap φ κ' κ (highFoot φ κ' b (j _)) = _
    rw [← hex, ← S.crossMap_lowFoot (show ((circleDir a, (θ : ℂ) * c) : Circle × ℂ).2 ≠ 0 from hθc),
      (S.crossMap_back hfoot).2, hSp, hw, map_smul, Complex.real_smul]

omit [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U] [IsManifold (𝓡 4) ∞ U]
  [Nonempty N.carrier] S in
/-- Every point of the closed unit tube is on the framed circle. -/
theorem exists_toFun_eq {Sp : Manifold.FramedSphere.Embedding M.orientation 1 2}
    (hSp : IsLowSphere φ κ b Sp) {q : Circle × ℂ} (hq : ‖q.2‖ ≤ 1) :
    ∃ z, Sp.toFun z = lowFoot φ κ b q ∧ ‖(z.2 : EuclideanSpace ℝ (Fin 2))‖ = ‖q.2‖ := by
  have hz : planeIso.symm (q.1 : ℂ) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, Circle.norm_coe]
  have hw : planeIso.symm q.2 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rwa [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
  refine ⟨(⟨_, hz⟩, ⟨_, hw⟩), (hSp _ _).trans (congrArg (lowFoot φ κ b) (Prod.ext ?_ ?_)),
    LinearIsometryEquiv.norm_map _ _⟩
  · show circleDir (planeIso (planeIso.symm (q.1 : ℂ))) = q.1
    rw [LinearIsometryEquiv.apply_symm_apply, circleDir_coe_circle]
  · exact planeIso.apply_symm_apply q.2

omit [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U] [IsManifold (𝓡 4) ∞ U]
  [Nonempty N.carrier] S in
/-- The core of the framed circle is the core of the low feet. -/
theorem core_eq {Sp : Manifold.FramedSphere.Embedding M.orientation 1 2}
    (hSp : IsLowSphere φ κ b Sp) : Sp.core = coreCircle (lowFoot φ κ b) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨u, rfl⟩
    have h0 := hSp u ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    rw [map_zero] at h0
    exact ⟨_, h0.symm⟩
  · rintro _ ⟨z, rfl⟩
    obtain ⟨⟨u, v⟩, hu, hn⟩ := exists_toFun_eq hSp (q := (z, 0)) (by simp)
    obtain ⟨v, hv⟩ := v
    obtain rfl : v = 0 := norm_eq_zero.1 (hn.trans norm_zero)
    exact ⟨u, hu⟩

omit [Nonempty M.carrier] in
/-- In the coordinates of two planes the handle is smooth within itself, and an immersion. -/
theorem contMDiffWithinAt_handle {q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ContMDiffWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) (𝓡∂ 4) ∞
        (handleMap ι φ κ' b C' ∘ handlePlanes)
        (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1) q ∧
      Injective (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) (𝓡∂ 4)
        (handleMap ι φ κ' b C' ∘ handlePlanes)
        (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1) q) := by
  set D := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
  have hmaps : MapsTo handlePlanes D handleDisc := fun x hx => handlePlanes_mem.2 hx
  obtain ⟨hs, hi⟩ := S.contMDiffWithinAt_handleMap (hmaps hq)
  have hL : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℂ × ℂ) ∞
      handlePlanes := handlePlanes.contDiff.contMDiff
  refine ⟨hs.comp q (hL q).contMDiffWithinAt hmaps, ?_⟩
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) D q := by
    refine uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2
      (uniqueDiffWithinAt_convex ((convex_closedBall 0 1).prod (convex_closedBall 0 1)) ?_
        (subset_closure hq))
    exact ⟨0, mem_interior.2 ⟨Metric.ball 0 1 ×ˢ Metric.ball 0 1,
      prod_mono Metric.ball_subset_closedBall Metric.ball_subset_closedBall,
      Metric.isOpen_ball.prod Metric.isOpen_ball, by simp⟩⟩
  rw [mfderivWithin_comp q (hs.mdifferentiableWithinAt (by simp))
    ((hL q).mdifferentiableAt (by simp)).mdifferentiableWithinAt hmaps hu,
    mfderivWithin_eq_mfderiv hu ((hL q).mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
  intro v w hvw
  have h := hi hvw
  rw [handlePlanes.fderiv] at h
  exact handlePlanes.injective h

/-- On the punctured tube the outgoing end is the outer side of the handle. -/
theorem outEnd_eq_handle {Sp : Manifold.FramedSphere.Embedding M.orientation 1 2}
    (hSp : IsLowSphere φ κ b Sp) {z : N.carrier} (hz : z ∉ coreCircle (highFoot φ κ' b))
    {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1}
    {v : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1}
    (hw : Sp.toFun (u, v) = crossMap φ κ' κ z) :
    W.outEnd z = handleMap ι φ κ' b C' (handlePlanes
      (‖(v : EuclideanSpace ℝ (Fin 2))‖ • (u : EuclideanSpace ℝ (Fin 2)),
        ‖(v : EuclideanSpace ℝ (Fin 2))‖⁻¹ • (v : EuclideanSpace ℝ (Fin 2)))) := by
  rw [hSp] at hw
  set a := planeIso (u : EuclideanSpace ℝ (Fin 2))
  set c := planeIso (v : EuclideanSpace ℝ (Fin 2))
  have hc : c ≠ 0 := fun h0 => (S.crossMap_back' hz).1
    ⟨circleDir a, by rw [← hw, h0]⟩
  have hcn : ‖c‖ = ‖(v : EuclideanSpace ℝ (Fin 2))‖ := LinearIsometryEquiv.norm_map _ _
  have hc1 : ‖c‖ ≤ 1 := hcn ▸ mem_closedBall_zero_iff.1 v.2
  have ha : ‖a‖ = 1 := norm_plane_circle u
  have e : handlePlanes (‖(v : EuclideanSpace ℝ (Fin 2))‖ • (u : EuclideanSpace ℝ (Fin 2)),
      ‖(v : EuclideanSpace ℝ (Fin 2))‖⁻¹ • (v : EuclideanSpace ℝ (Fin 2))) =
        (‖c‖ • a, ‖c‖⁻¹ • c) := by
    rw [hcn]
    exact Prod.ext (map_smul planeIso _ _) (map_smul planeIso _ _)
  have ha' : ‖‖c‖ • a‖ = ‖c‖ := by rw [norm_smul, norm_norm, ha, mul_one]
  have hc' : ‖‖c‖⁻¹ • c‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hc)]
  rw [e, S.handleMap_eq_outEnd_crossMap (ha'.trans_le hc1)
    (smul_ne_zero (norm_ne_zero_iff.2 hc) (norm_ne_zero_iff.1 (ha.trans_ne one_ne_zero))) hc',
    ha']
  conv_lhs => rw [← (S.crossMap_back' hz).2, ← hw]
  refine congrArg (fun x => W.outEnd (crossMap φ κ κ' (lowFoot φ κ b x))) (Prod.ext ?_ ?_)
  · show circleDir a = circleDir (‖c‖ • a)
    rw [Complex.real_smul, show a = (circleDir a : ℂ) from (coe_circleDir_planeIso u).symm,
      Canon.circleDir_mul (norm_pos_iff.2 hc), circleDir_coe_circle]
  · show c = (‖c‖ : ℂ) * (‖c‖⁻¹ • c)
    rw [Complex.real_smul, Complex.ofReal_inv, mul_inv_cancel_left₀ (by simpa using hc)]

/-- **The trace of a saddle flow.**  The cylinder and the handle of a saddle flow exhibit the
bordism as the trace of the surgery along the framed circle of the low feet. -/
theorem isTraceWith {Sp : Manifold.FramedSphere.Embedding M.orientation 1 2}
    (hSp : IsLowSphere φ κ b Sp) :
    Sp.IsTraceWith N.orientation W.orientation (Sum.elim W.inEnd W.outEnd)
      (cylinderMap W φ κ κ' b C) (handleMap ι φ κ' b C' ∘ handlePlanes) := by
  refine ⟨S.isClosedEmbedding_cylinderMap,
    fun q hq => (S.contMDiffWithinAt_handle hq).1.continuousWithinAt,
    S.injOn_handleMap.comp handlePlanes.injective.injOn fun q hq => handlePlanes_mem.2 hq, ?_,
    fun z => ?_, fun z q hq e => ?_, fun z hz => ?_,
    fun q hq _ => S.contMDiffWithinAt_handle hq, fun x => (S.cylinderMap_zero x).symm,
    W.contMDiff_sumElim_ends, W.isBoundary_sumElim_ends, by simp, crossMap φ κ' κ,
    coreCircle (highFoot φ κ' b), S.isBeltSphere_highFoot hSp,
    fun z hz => (S.crossMap_back_spec hz).1.contMDiffWithinAt, ?_,
    fun z hz => (S.crossMap_back_spec hz).2, ?_, fun z hz hz' => ?_,
    fun z hz w hw => S.outEnd_eq_handle hSp hz hw⟩
  · refine eq_univ_of_forall fun x => ?_
    rcases S.range_cylinderMap_union.symm ▸ mem_univ x with h | ⟨q, hq, rfl⟩
    · exact .inl h
    · refine .inr ⟨handlePlanes.symm q, handlePlanes_mem.1 ?_, ?_⟩
      · rwa [ContinuousLinearEquiv.apply_symm_apply]
      · rw [comp_apply, ContinuousLinearEquiv.apply_symm_apply]
  · rw [hSp, comp_apply, ← S.handleMap_rim _ (by
      rw [LinearIsometryEquiv.norm_map]; exact mem_closedBall_zero_iff.1 z.2.2),
      coe_circleDir_planeIso]
    rfl
  · have h : ‖(handlePlanes q).1‖ = 1 := S.norm_fst_eq_one_of_eq (handlePlanes_mem.2 hq) e
    exact (LinearIsometryEquiv.norm_map planeIso q.1).symm.trans h
  · refine S.contMDiffAt_cylinderMap (not_and_or.1 fun h => hz ⟨Subtype.ext h.2, ?_⟩)
    obtain ⟨w, hw, hwz⟩ := S.exists_of_tubeHeight_nonneg h.1.ge
    obtain ⟨x, hx, hxn⟩ := exists_toFun_eq hSp hw
    refine ⟨x, ?_, hx.trans hwz⟩
    have h0 := h.1
    rw [← hwz, S.tubeHeight_lowFoot, sideHeight_of_le hw, mul_eq_zero] at h0
    rw [hxn]
    nlinarith [h0.resolve_left (Real.exp_ne_zero _), norm_nonneg w.2]
  · intro z hz z' hz' e
    rw [← (S.crossMap_back' hz).2, ← (S.crossMap_back' hz').2, e]
  · rw [core_eq hSp]
    refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact (S.crossMap_back' hz).1
    · exact ⟨_, (S.crossMap_back hy).1, (S.crossMap_back hy).2⟩
  · have hA : tubeHeight φ κ b (crossMap φ κ' κ z) ≤ 0 := by
      by_contra h
      obtain ⟨w, hw, hwz⟩ := S.exists_of_tubeHeight_nonneg (not_le.1 h).le
      obtain ⟨x, hx, -⟩ := exists_toFun_eq hSp hw
      exact hz' ⟨x, hx.trans hwz⟩
    show W.outEnd z = _
    rw [cylinderMap_one_of_nonpos hA, (S.crossMap_back' hz).2]

end IsSaddleFlow

/-- **A saddle flow between connected ends is the trace of a surgery.**  For some narrow box of
the flow a positively oriented tube `T` gives the outgoing end as the surgery with coefficient
zero, and the framed circle of the low feet is `T` with its disc conjugated. -/
theorem IsSaddleFlow.exists_trace [ConnectedSpace M.carrier] [Nonempty N.carrier]
    (S : IsSaddleFlow W ι φ X b p κ κ' oU C C') :
    ∃ (b₀ : ℂ × ℂ → U) (K : Knot.Link (𝓡 3) M.carrier 1) (T : Knot.Tube K),
      IsSaddleFlow W ι φ X b₀ p κ κ' oU C C' ∧ T.PreservesOrientation M.orientation ∧
      Manifold3.IsOrientedDehnSurgery M.orientation T (fun _ => 0) (fun _ => 1) N.orientation ∧
      ∃ Sp : Manifold.FramedSphere.Embedding M.orientation 1 2, IsLowSphere φ κ b₀ Sp ∧
        (∀ (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
          (v : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) (t : ℝ),
          u.1 0 = Real.cos t → u.1 1 = Real.sin t →
          Sp.toFun (u, v) = T 0 (t, ⟨v.1 0, -(v.1 1)⟩)) ∧
        Sp.IsTraceWith N.orientation W.orientation (Sum.elim W.inEnd W.outEnd)
          (cylinderMap W φ κ κ' b₀ C) (handleMap ι φ κ' b₀ C' ∘ handlePlanes) := by
  obtain ⟨b₁, hb₁, hτ⟩ := exists_box_isOrientedTube (Y := M) S.isFlow S.isNarrowBox
    S.isLocalDiffeomorph_low S.injective_low S.mem_range_low
  have hS₀ : IsSaddleFlow W ι φ X (fun z => b₁ (z.1, Canon.Link.discFlip true z.2)) p κ
      κ' oU C C' :=
    { S with isNarrowBox := isNarrowBox_discFlip hb₁ true }
  have g := isFramedSurgeryGluing_of_saddle (Y := M) (Y' := N) S.isFlow hb₁ S.isLocalDiffeomorph_low
    S.injective_low S.preserves_low S.mem_range_low S.isLocalDiffeomorph_high S.injective_high
    S.preserves_high S.mem_range_high hτ
  obtain ⟨K, T, hT, hTe, hTc⟩ := g.link.exists_tube
  refine ⟨_, K, T, hS₀, hT,
    Manifold3.isOrientedDehnSurgery_of_isFramedSurgeryGluing T hT (hTc.symm ▸ g), ?_⟩
  let B : BasedThreeManifold := { M with basepoint := Classical.arbitrary M.carrier }
  let Sp : Manifold.FramedSphere.Embedding M.orientation 1 2 := traceSphere (X := B) T hT
  have hlow : IsLowSphere φ κ (fun z => b₁ (z.1, Canon.Link.discFlip true z.2)) Sp := fun u v => by
    obtain ⟨t, ht⟩ := exists_plane_circle_eq u
    show FloerAnalysis.attach (X := B) T (planeIso (u : EuclideanSpace ℝ (Fin 2)),
      planeIso (v : EuclideanSpace ℝ (Fin 2))) = _
    rw [ht, FloerAnalysis.attach_exp (X := B), hTe 0, lowFoot,
      BordismPresentation.Signature.sideCoord_discFlip,
      show Complex.exp ((t : ℂ) * Complex.I) = ((Circle.exp t : Circle) : ℂ) from
        (Circle.coe_exp t).symm, circleDir_coe_circle]
    rfl
  exact ⟨Sp, hlow, fun u v t h0 h1 =>
    FloerAnalysis.traceSphere_apply_of_cos_sin (X := B) T hT u v h0 h1, hS₀.isTraceWith hlow⟩

/-- **A bordism of one two-handle between connected ends has a saddle flow.** -/
theorem exists_isSaddleFlow_of_hasTwoHandles {M N : BordismB.ClosedOrientedManifold 3}
    [ConnectedSpace M.carrier] [ConnectedSpace N.carrier] (W : BordismB M N)
    (h : HasTwoHandles W 1) :
    ∃ (U : Type) (_ : TopologicalSpace U) (_ : T2Space U)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 4)) U) (_ : IsManifold (𝓡 4) ∞ U)
      (ι : U → W.carrier) (φ : ℝ → U → U) (Z : U → EuclideanSpace ℝ (Fin 4))
      (b : ℂ × ℂ → U) (p : U) (κ : M.carrier → U) (κ' : N.carrier → U)
      (oU : Manifold.Orientation (𝓡 4) U)
      (C : EuclideanHalfSpace 1 × M.carrier → W.carrier)
      (C' : EuclideanHalfSpace 1 × N.carrier → W.carrier),
      IsSaddleFlow W ι φ Z b p κ κ' oU C C' := by
  obtain ⟨F, hF, hcard⟩ := h
  obtain ⟨p₀, hp₀⟩ := Set.ncard_eq_one.1 hcard
  -- the bordism is connected
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M.carrier
  have hMp : PathConnectedSpace M.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  let m₀ := Classical.arbitrary M.carrier
  let n₀ := Classical.arbitrary N.carrier
  have : PathConnectedSpace W.carrier := by
    refine ⟨⟨W.inEnd m₀⟩, fun x y => ?_⟩
    obtain ⟨a, ha⟩ := F.exists_joined_inEnd (fun w hw => (hF w hw).ge) x
    obtain ⟨b, hb⟩ := F.exists_joined_inEnd (fun w hw => (hF w hw).ge) y
    exact (ha.symm.trans ((hMp.joined a b).map W.inEnd.continuous)).trans hb
  let X : BasedThreeManifold := { M with basepoint := m₀ }
  let X' : BasedThreeManifold := { N with basepoint := n₀ }
  let P : Piece X X' :=
    { cob := { bordism := W, arc := (PathConnectedSpace.joined _ _).somePath }, fn := F.toFun }
  exact Piece.HasIndices.exists_isSaddleFlow (P := P)
    ⟨Piece.isHeight_toFun P.cob F, fun x hx => Set.mem_singleton_iff.2 (hF x hx)⟩
    (show p₀ ∈ {x | Manifold.IsCriticalPoint (𝓡∂ 4) F.toFun x} by rw [hp₀]; rfl)
    fun x hx => hp₀.le hx

/-- **A bordism of one two-handle between connected ends is the trace of a surgery.** -/
theorem exists_trace_of_hasTwoHandles {M N : BordismB.ClosedOrientedManifold 3}
    [ConnectedSpace M.carrier] [ConnectedSpace N.carrier] (W : BordismB M N)
    (h : HasTwoHandles W 1) :
    ∃ (K : Knot.Link (𝓡 3) M.carrier 1) (T : Knot.Tube K), T.PreservesOrientation M.orientation ∧
      Manifold3.IsOrientedDehnSurgery M.orientation T (fun _ => 0) (fun _ => 1) N.orientation ∧
      ∃ (Sp : Manifold.FramedSphere.Embedding M.orientation 1 2)
        (c : M.carrier × unitInterval → W.carrier)
        (hd : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → W.carrier),
        (∀ (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
          (v : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) (t : ℝ),
          u.1 0 = Real.cos t → u.1 1 = Real.sin t →
          Sp.toFun (u, v) = T 0 (t, ⟨v.1 0, -(v.1 1)⟩)) ∧
        Sp.IsTraceWith N.orientation W.orientation (Sum.elim W.inEnd W.outEnd) c hd := by
  obtain ⟨U, _, _, _, _, ι, φ, Z, b, p, κ, κ', oU, C, C', hS⟩ :=
    exists_isSaddleFlow_of_hasTwoHandles W h
  obtain ⟨b₀, K, T, -, hT, hN, Sp, -, hu, htr⟩ :=
    IsSaddleFlow.exists_trace (M := M) (N := N) (W := W) hS
  exact ⟨K, T, hT, hN, Sp, _, _, hu, htr⟩

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
