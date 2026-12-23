/-
The bundle of a model connection over the product of the line and the three-sphere with cone angle
`π` along a surface.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Invariant.ExtendedBundle
import Canon.Lemmas.FurtherProofs.SingularCobordism.ModelFrames
import Canon.Lemmas.FurtherProofs.SingularCobordism.Orbifold

/-!
# The bundle of singular connections over a cobordism

A model connection over `ℝ × S³` for a surface and a sheet is a smooth connection on a bundle over
the orbifold of a metric with cone angle `π` along the surface.

## Main result

* `FurtherProofs.Orbifold.IsStructureOf.exists_quaternionBundle`: the bundle.
-/

open scoped ContDiff Quaternion Topology
open Set Manifold SingularInstanton
open Metric (sphere)
open FurtherProofs.InstantonKnot (IsSmoothFrame cylinderForm component)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace ConeManifold

attribute [local instance] fact_finrank_four

/-- Closed subsets of thin sets are thin. -/
theorem _root_.FurtherProofs.InstantonKnot.IsThin.subset {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] {n : ℕ}
    {T : InstantonKnot.MetricFrame I M n} {S S' : Set M} (h : InstantonKnot.IsThin T S)
    (hS' : IsClosed S') (hS : S' ⊆ S) : InstantonKnot.IsThin T S' where
  isClosed := hS'
  exists_bound := h.exists_bound.imp fun _ hC ε hε => (hC ε hε).imp fun _ hη =>
    ⟨hη.1, hη.2.1, hη.2.2.1.filter_mono (nhdsSet_mono hS), hη.2.2.2⟩

variable {S P : Set (ℝ × ℍ[ℝ])} {G R : Gram4} {A : PairPath}
  {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {C : InstantonKnot.FrameCover 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3))
    (Cover 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D)) 4} {k : C.Index}
  (hD : IsStructureOf D S G) (hP : IsSheet S P) (hA : IsSingularModelAlong S P A)
  (hr : ∀ y ∉ coverComplement D S P, ∃ r,
    IsSmoothFrame (liftedForm D A) (coverComplement D S P) r y)
include hD hP hA

include hr in
/-- The moves carry the frames in which the connection extends smoothly to each other. -/
theorem IsStructureOf.isFrameInvariant (hk : C.source k = coverComplement D S P)
    (hC : ∀ y ∈ coverComplement D S P, ∀ μ, C.frame k μ y = liftedFrame D R μ y) :
    IsFrameInvariant (X := ConeManifold D) (C := C) k
      {x : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | cylinderPoint x ∉ S ∪ P} (liftedForm D A)
        (IsSmoothFrame (liftedForm D A) (coverComplement D S P)) := by
  have hp := contMDiff_cylinderPoint.comp (contMDiff_toManifold (D := D))
  have h1 {m : Move 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D)} {y}
      (hm : y ∈ (move m).source) (hy : y ∈ coverComplement D S P) :
      move m y ∈ coverComplement D S P := fun h =>
    hy ((congrArg (cylinderPoint · ∈ S ∪ P) (proj_move m hm)).mp h)
  have hPc : IsClosed (cylinderPoint ⁻¹' P) := hP.1.preimage contMDiff_cylinderPoint.continuous
  refine ⟨hD.isOpen_coverComplement hP, hD.dense_coverComplement hP, fun l i x hx =>
    ContMDiffAt.contMDiffWithinAt ?_, hk.ge, fun m i y hm hy => ?_, fun m y v hm _ =>
      liftedForm_move hm v, ⟨id, fun h => h.eventually, fun hy => hr _ hy,
        fun _ hr hs => hD.hasSmoothChange hP hA hr hs⟩, fun m r y hm h => ?_⟩
  · have h3 := InstantonKnot.contMDiffAt_frameDeriv (i := i)
      ((C.isLocalFrameOn l).contMDiffAt (C.isOpen_source l) hx.1 i) (hp.contMDiffAt (x := x))
    have h4 : ContDiffAt ℝ ∞ (cylinderForm A) (cylinderPoint (toManifold x)) :=
      InstantonKnot.contDiffAt_cylinderForm (isSmoothOver_component hA.1)
        (isOpen_sliceComplement hD.isClosed_preimage hPc) (fun q hq => ⟨fun h => by
          simpa [h] using hq.1, hq⟩) (by
            simpa [cylinderPoint, norm_toQuaternion_coe] using
              mem_sliceComplement (show x ∈ coverComplement D S P from hx.2))
    exact (h4.contMDiffAt.comp x hp.contMDiffAt).clm_apply h3
  · exact (congrArg _ (hC y hy i)).trans ((liftedFrame_move hm (hD.mem_regular_iff.2 fun h =>
      hy (.inl h)) i).trans (hC _ (h1 hm hy) i).symm)
  · refine h.comp (.refl ℝ _) ?_ ?_ <;> filter_upwards [(move m).open_source.mem_nhds hm] with z hz
    · exact (contMDiffOn_move m).contMDiffAt ((move m).open_source.mem_nhds hz)
    · exact fun hzD =>
        ⟨h1 hz hzD, .rfl, ContinuousLinearMap.ext fun v => (liftedForm_move hz v).symm⟩

include hr in
/-- The bundle of a model connection which extends smoothly over the surface and the sheet. -/
theorem IsStructureOf.exists_isCobordism_of_isSmoothFrame
    (hR : IsCobordismFrame (sliceComplement S P) G R) :
    ∃ (T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4)
      (F : QuaternionBundle T), IsCobordism (sliceComplement S P) G A R F
        fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2) := by
  have hPc : IsClosed (cylinderPoint ⁻¹' P) := hP.1.preimage contMDiff_cylinderPoint.continuous
  obtain ⟨C, k, hk, hC⟩ := hD.exists_frameCover hPc hR
  obtain ⟨T, F, l, hl, h⟩ := (hD.isFrameInvariant hP hA hr hk hC).exists_quaternionBundle
  have hp := contMDiff_cylinderPoint.comp (contMDiff_toManifold (D := D))
  have h1 {y} (hy : y ∈ coverComplement D S P) (μ : Fin 4) :
      mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℝ × ℍ[ℝ]) (cylinderPoint ∘ toManifold) y
        (C.frame k μ y) = (onCylinder R (toManifold y) μ 0, ∑ a : Fin 3,
          onCylinder R (toManifold y) μ a.succ • (toQuaternion (toManifold y).2 * imUnit a)) := by
    rw [hC y hy μ, mfderiv_comp_apply (I' := 𝓘(ℝ, ℝ).prod (𝓡 3)) y
      (contMDiff_cylinderPoint.mdifferentiable (by simp) _)
      (contMDiff_toManifold.mdifferentiable (by simp) y), mfderiv_liftedFrame
        (hD.mem_regular_iff.2 fun h => hy (.inl h)), mfderiv_cylinderPoint_sum_frame]
  refine ⟨T, F, ⟨hp, fun y => norm_toQuaternion_coe _,
    isOpen_sliceComplement hD.isClosed_preimage hPc, hR.isSmoothOver, hR.mul_mul_transpose,
    hR.det_pos, hR.apply_zero_succ, fun {y} μ hy => ?_, fun {y} hy => ⟨l, ?_, fun z hz => ?_⟩⟩,
    isClosedEmbedding_cylinderPoint.injective, fun hx => exists_cylinderPoint_eq hx.1,
    fun {K} hK => ?_, isSmoothOver_component hA.1, fun μ t x hx => re_component hA.1 μ hx⟩
  · have hy' : y ∈ coverComplement D S P := not_or_intro hy.2.1 hy.2.2
    exact (congrArg _ ((h y hy').2.2 μ).1).trans (h1 hy' μ)
  · exact hl ▸ (not_or_intro hy.2.1 hy.2.2 : y ∈ coverComplement D S P)
  · have hz' : z ∈ coverComplement D S P := hl.subset hz
    refine ⟨mem_sliceComplement hz', (h z hz').1, (h z hz').2.1, fun μ => ?_⟩
    have h2 : liftedForm D A z (C.frame k μ z) =
        InstantonKnot.readPath R (cylinderPoint ∘ toManifold) A z μ :=
      (congrArg (cylinderForm A (cylinderPoint (toManifold z))) (h1 hz' μ)).trans
        (InstantonKnot.cylinderForm_frame A (norm_toQuaternion_coe _) _)
    have h3 : (liftedForm D A z (C.frame k μ z)).re = 0 :=
      (InstantonKnot.isConnectionOn_cylinderForm (isSmoothOver_component hA.1)
        (isOpen_sliceComplement hD.isClosed_preimage hPc) (fun q hq => ⟨fun h => by
          simpa [h] using hq.1, hq⟩) fun μ t x hx => re_component hA.1 μ hx).2 _ _ (by
            simpa [cylinderPoint, norm_toQuaternion_coe] using mem_sliceComplement hz')
    refine Eq.trans (sub_eq_zero.1 (InstantonKnot.QuaternionBundle.eq_zero_of_forall_lie
      (by rw [Quaternion.re_sub, h3, sub_zero]; rfl) fun q => ?_)) h2
    have h4 := (F.onCover.form_apply l μ z q).symm.trans (((h z hz').2.2 μ).2 q)
    rw [Ring.lie_def, Ring.lie_def] at h4
    rw [Ring.lie_def, sub_mul, mul_sub, sub_sub_sub_comm, h4]
    exact sub_self _
  · have h2 : {q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        toQuaternion q.2 ∉ sliceComplement S P q.1} = cylinderPoint ⁻¹' (S ∪ P) := Set.ext fun q =>
      ⟨fun hq => not_not.1 fun h => hq (mem_sliceComplement h), fun h h' => h.elim h'.2.1 h'.2.2⟩
    exact (hD.isThin hP T).subset ((hK.isClosed.inter
      (h2 ▸ hD.isClosed_preimage.union hPc)).preimage continuous_proj) fun y hy => h2.subset hy.2

/-- The bundle of a model connection which is flat near the surface and the sheet. -/
theorem IsStructureOf.exists_isCobordism (hflat : ∀ p ∈ S ∪ P, ∀ᶠ q in 𝓝 p,
      q.2 ∈ sliceComplement S P q.1 → ∀ k,
        curvatureElectric A q.1 k q.2 = 0 ∧ curvatureForm (A q.1).2 k q.2 = 0)
    (hE : ∀ p ∈ P \ S, ∃ V ζ, p ∈ V ∧ IsSurfaceFunctionOn P V ζ)
    (hR : IsCobordismFrame (sliceComplement S P) G R) :
    ∃ (T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4)
      (F : QuaternionBundle T), IsCobordism (sliceComplement S P) G A R F
        fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2) :=
  hD.exists_isCobordism_of_isSmoothFrame hP hA (fun _ hy =>
    (hD.hasAdjointFrames hP hA hflat hE (not_not.1 hy)).exists_frame.imp fun _ hr =>
      hr.isSmoothFrame (contMDiff_cylinderPoint.comp contMDiff_toManifold)) hR

/-- **The bundle of a cobordism**: `ℝ × S³` with cone angle `π` along the surface `S` is an orbifold
with a bundle on which the model connection is a smooth connection. -/
theorem IsStructureOf.exists_quaternionBundle (hR : IsCobordismFrame (sliceComplement S P) G R) :
    ∃ (T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4)
      (F : QuaternionBundle T), IsCobordism (sliceComplement S P) G A R F
        fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2) :=
  hD.exists_isCobordism_of_isSmoothFrame hP hA (fun y _ => hD.exists_isSmoothFrame hP hA y) hR

end FurtherProofs.Orbifold
