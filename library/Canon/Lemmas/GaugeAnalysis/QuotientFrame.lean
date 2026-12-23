/-
The quaternion frame of the orbit spaces of the three-sphere.
-/
import Canon.InstantonFloer.Closed.Connection
import Canon.Lemmas.Manifold.FrameIdentification
import Canon.Lemmas.Manifold.RoundSphereQuaternionFrame
import Canon.Lemmas.InstantonFloer.Closed.SphereModel
import Canon.Lemmas.Manifold3.SphereCover

/-!
# The quaternion frame of `S³ / G`

For a finite group `G` of unit quaternions, acting on the left, the fields `p ↦ p i, p j, p k` of
the three-sphere are invariant, so they descend to a positively oriented frame of the orbit space.
Derivatives and structure functions of the frame are read on the sphere.

## Main results

* `GaugeAnalysis.exists_orientedFrame_sphereQuotient`: the frame.
* `GaugeAnalysis.deriv_comp_sphereCover`, `GaugeAnalysis.structureFunction_sphereQuotient`: the calculus of
  a frame with this property.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Metric Module Manifold3 InstantonFloer.Closed

noncomputable section

namespace GaugeAnalysis

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.fact_finrank_euclideanSpace_four Quaternion.connectedSpace_sphere

variable (G : Subgroup (sphere (0 : ℍ[ℝ]) 1)) [Finite G]

/-- The projection of the three-sphere to an orbit space is a local diffeomorphism. -/
theorem isLocalDiffeomorph_sphereCover :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (sphereCover G) := fun x => by
  have h2 : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (SphereQuotient.mk G)
      (Quaternion.unitSphereHomeomorph.symm x) := by
    obtain ⟨Φ, hx, heq⟩ :=
      SphereQuotient.isLocalDiffeomorph_mk G (Quaternion.unitSphereHomeomorph.symm x)
    exact ⟨{ toPartialEquiv := Φ.toPartialEquiv
             open_source := Φ.open_source
             open_target := Φ.open_target
             contMDiffOn_toFun := Φ.contMDiffOn_toFun.of_le (by simp)
             contMDiffOn_invFun := Φ.contMDiffOn_invFun.of_le (by simp) }, hx, heq⟩
  exact (unitSphereDiffeomorph.symm.isLocalDiffeomorph x).comp (𝓡 3) _ h2

omit [Finite G] in
/-- Two points of the sphere lie over one point exactly when their quaternions differ by an element
of the group on the left. -/
theorem sphereCover_eq_iff (x y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    sphereCover G x = sphereCover G y ↔ ∃ g ∈ G,
      Quaternion.unitSphereHomeomorph.symm y = g * Quaternion.unitSphereHomeomorph.symm x :=
  SphereQuotient.mk_eq_mk_iff G

omit [Finite G] in
/-- The projection of the three-sphere is surjective. -/
theorem surjective_sphereCover : Function.Surjective (sphereCover G) :=
  (SphereQuotient.mk_surjective G).comp Quaternion.unitSphereHomeomorph.symm.surjective

/-- A map on the orbit space is smooth when its composite with the projection is. -/
theorem contMDiff_of_comp_sphereCover {E' H' P : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace P]
    [ChartedSpace H' P] {g : SphereQuotient G → P}
    (h : ContMDiff (𝓡 3) J ∞ fun x => g (sphereCover G x)) : ContMDiff (𝓡 3) J ∞ g := by
  intro y
  obtain ⟨x, rfl⟩ := surjective_sphereCover G y
  have hf := isLocalDiffeomorph_sphereCover G x
  refine ((h _).comp _ hf.localInverse_contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [hf.localInverse_eventuallyEq_right] with z hz
  exact (congrArg g hz).symm

/-- Left multiplication by a quaternion commutes with right multiplication by an imaginary one. -/
theorem linearIsometryEquivTuple_mul_quatMul (g : ℍ[ℝ]) (x : EuclideanSpace ℝ (Fin 4))
    (a : EuclideanSpace ℝ (Fin 3)) :
    Quaternion.linearIsometryEquivTuple
        (g * Quaternion.linearIsometryEquivTuple.symm (Manifold.quatMul x a)) =
      Manifold.quatMul (Quaternion.linearIsometryEquivTuple
        (g * Quaternion.linearIsometryEquivTuple.symm x)) a := by
  let u : ℍ[ℝ] := ⟨0, a 0, a 1, a 2⟩
  have hu : u.re = 0 ∧ u.imI = a 0 ∧ u.imJ = a 1 ∧ u.imK = a 2 := ⟨rfl, rfl, rfl, rfl⟩
  have key : ∀ p : ℍ[ℝ], Manifold.quatMul (Quaternion.linearIsometryEquivTuple p) a =
      Quaternion.linearIsometryEquivTuple (p * u) := fun p => by
    ext i
    fin_cases i <;>
      simp [Manifold.quatMul_apply_zero, Manifold.quatMul_apply_one, Manifold.quatMul_apply_two,
        Manifold.quatMul_apply_three, hu] <;> ring
  obtain ⟨p, rfl⟩ := Quaternion.linearIsometryEquivTuple.surjective x
  rw [key, LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply, key,
    mul_assoc]

/-- The images of the quaternion frame at two points over one point agree. -/
theorem mfderiv_sphereCover_quatFrame_eq {x y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h : sphereCover G x = sphereCover G y) (a : EuclideanSpace ℝ (Fin 3)) :
    (mfderiv (𝓡 3) (𝓡 3) (sphereCover G) x (Manifold.quatFrame x a) :
        EuclideanSpace ℝ (Fin 3)) =
      mfderiv (𝓡 3) (𝓡 3) (sphereCover G) y (Manifold.quatFrame y a) := by
  obtain ⟨g, hg, hy⟩ := (sphereCover_eq_iff G x y).1 h
  set L : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun z => Quaternion.unitSphereHomeomorph (g * Quaternion.unitSphereHomeomorph.symm z) with hLdef
  have hL : ContMDiff (𝓡 3) (𝓡 3) ω L :=
    Quaternion.contMDiff_unitSphereHomeomorph.comp
      ((Quaternion.contMDiff_mul_left g).comp Quaternion.contMDiff_unitSphereHomeomorph_symm)
  have hπ : sphereCover G ∘ L = sphereCover G := funext fun z => by
    refine ((sphereCover_eq_iff G z (L z)).2 ⟨g, hg, ?_⟩).symm
    simp [hLdef]
  have hyx : L x = y := by simp [hLdef, ← hy]
  let T : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (Quaternion.linearIsometryEquivTuple.toContinuousLinearEquiv :
        ℍ[ℝ] →L[ℝ] EuclideanSpace ℝ (Fin 4)).comp
      ((ContinuousLinearMap.mul ℝ ℍ[ℝ] (g : ℍ[ℝ])).comp
        (Quaternion.linearIsometryEquivTuple.symm.toContinuousLinearEquiv :
          EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ]))
  have hι : ∀ z, MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) z :=
    fun z => (contMDiff_coe_sphere (m := 1) z).mdifferentiableAt one_ne_zero
  have hLd : MDifferentiableAt (𝓡 3) (𝓡 3) L x := (hL x).mdifferentiableAt (by simp)
  have hframe : mfderiv (𝓡 3) (𝓡 3) L x (Manifold.quatFrame x a) =
      Manifold.quatFrame (L x) a := by
    refine Manifold.injective_mvfderiv_coe_sphere_three (L x) ?_
    have h1 := Manifold.mvfderiv_comp_mfderiv (hι (L x)) hLd
    have h2 := Manifold.mvfderiv_clm_comp T (hι x)
    have h3 : (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) ∘ L
        = fun z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => T (z : EuclideanSpace ℝ (Fin 4)) := rfl
    rw [h3, h2] at h1
    refine (congrArg (fun S : TangentSpace (𝓡 3) x →L[ℝ] EuclideanSpace ℝ (Fin 4) =>
      S (Manifold.quatFrame x a)) h1).symm.trans ?_
    refine (congrArg T (Manifold.mvfderiv_coe_quatFrame x a)).trans ?_
    refine (linearIsometryEquivTuple_mul_quatMul (g : ℍ[ℝ]) _ a).trans ?_
    exact (Manifold.mvfderiv_coe_quatFrame (L x) a).symm
  have hc := mfderiv_comp x
    (((isLocalDiffeomorph_sphereCover G).contMDiff (L x)).mdifferentiableAt (by simp)) hLd
  rw [hπ] at hc
  subst hyx
  rw [← hframe]
  exact congrArg (fun S : TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) (sphereCover G (L x)) =>
    S (Manifold.quatFrame x a)) hc

/-- **The quaternion frame descends**: the orbit space has a positively oriented frame whose
fields are the images of `p i`, `p j`, `p k`. -/
theorem exists_orientedFrame_sphereQuotient :
    ∃ e : OrientedFrame (SphereQuotient.orientation G), ∀ a x,
      mfderiv (𝓡 3) (𝓡 3) (sphereCover G) x (sphereModel.toFun a x) =
        e.toFun a (sphereCover G x) := by
  have hf := isLocalDiffeomorph_sphereCover G
  let s := Function.surjInv (surjective_sphereCover G)
  let fld : Fin 3 → (y : SphereQuotient G) → TangentSpace (𝓡 3) y := fun a y =>
    (mfderiv (𝓡 3) (𝓡 3) (sphereCover G) (s y) (sphereModel.toFun a (s y)) :
      EuclideanSpace ℝ (Fin 3))
  have happly : ∀ a x, mfderiv (𝓡 3) (𝓡 3) (sphereCover G) x (sphereModel.toFun a x) =
      fld a (sphereCover G x) := fun a x =>
    mfderiv_sphereCover_quatFrame_eq G (Function.surjInv_eq (surjective_sphereCover G) _).symm _
  have hbase : ∀ x, ∃ A : TangentSpace (𝓡 3) x ≃L[ℝ] TangentSpace (𝓡 3) (sphereCover G x),
      ∀ a, A (sphereModel.toFun a x) = fld a (sphereCover G x) := fun x =>
    ⟨(hf x).mfderivToContinuousLinearEquiv (by simp), fun a => happly a x⟩
  have hframe : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ fld univ := by
    refine ⟨fun {y} _ => ?_, fun {y} _ => ?_, fun a => ContMDiff.contMDiffOn ?_⟩
    · obtain ⟨x, rfl⟩ := surjective_sphereCover G y
      obtain ⟨A, hA⟩ := hbase x
      have h2 : (fld · (sphereCover G x)) = A.toLinearEquiv.toLinearMap ∘ (sphereModel.toFun · x) :=
        funext fun a => (hA a).symm
      rw [h2]
      exact (sphereModel.isFrame.linearIndependent (mem_univ x)).map' _
        (LinearMap.ker_eq_bot.2 A.injective)
    · obtain ⟨x, rfl⟩ := surjective_sphereCover G y
      obtain ⟨A, hA⟩ := hbase x
      have h2 : range (fld · (sphereCover G x)) =
          A.toLinearEquiv.toLinearMap '' range (sphereModel.toFun · x) := by
        rw [← range_comp]
        exact congrArg range (funext fun a => (hA a).symm)
      rw [h2, Submodule.span_image,
        top_le_iff.1 (sphereModel.isFrame.generating (mem_univ x)), Submodule.map_top,
        LinearMap.range_eq_top.2 A.surjective]
    · refine contMDiff_of_comp_sphereCover G ?_
      have h1 : ContMDiff ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
          ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞ (tangentMap (𝓡 3) (𝓡 3) (sphereCover G)) :=
        hf.contMDiff.contMDiff_tangentMap (by simp)
      refine (h1.comp (contMDiffOn_univ.1 (sphereModel.isFrame.contMDiffOn a))).congr fun x => ?_
      exact congrArg (Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) (sphereCover G x))
        (happly a x).symm
  refine ⟨⟨fld, hframe, fun y => ?_⟩, happly⟩
  obtain ⟨x, rfl⟩ := surjective_sphereCover G y
  obtain ⟨A, hA, hAo⟩ := preserves_sphereCover G x
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  rw [← hAo, ← sphereModel.positive x]
  refine ((Manifold.reindex_map_orientation_eq_iff hn hn _
    (sphereModel.isFrame.toBasisAt (mem_univ x))
    (hframe.toBasisAt (mem_univ (sphereCover G x))) A).2 ?_).symm
  have h2 : (fun a => A (sphereModel.isFrame.toBasisAt (mem_univ x) a)) =
      hframe.toBasisAt (mem_univ (sphereCover G x)) := by
    funext a
    rw [IsLocalFrameOn.toBasisAt_coe, IsLocalFrameOn.toBasisAt_coe, hA]
    exact happly a x
  rw [h2, Basis.det_self]
  exact zero_lt_one

variable {G} {e : OrientedFrame (SphereQuotient.orientation G)}
  (he : ∀ a x, mfderiv (𝓡 3) (𝓡 3) (sphereCover G) x (sphereModel.toFun a x) =
    e.toFun a (sphereCover G x))

include he in
/-- Derivatives along the descended frame are those along the frame of the sphere. -/
theorem deriv_comp_sphereCover (a : Fin 3) {f : SphereQuotient G → ℍ[ℝ]}
    (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) f (sphereCover G x)) :
    sphereModel.deriv a (fun z => f (sphereCover G z)) x = e.deriv a f (sphereCover G x) := by
  change mfderiv (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (f ∘ sphereCover G) x (sphereModel.toFun a x) = _
  rw [mfderiv_comp x hf (((isLocalDiffeomorph_sphereCover G).contMDiff x).mdifferentiableAt
    (by simp))]
  exact congrArg (mfderiv (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) f (sphereCover G x)) (he a x)

include he in
/-- Near every point the projection identifies the frame of the sphere with the descended one. -/
theorem exists_isFrameIdentification (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ∃ j : OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (SphereQuotient G),
      x ∈ j.source ∧ EqOn (sphereCover G) j j.source ∧
        Manifold.IsFrameIdentification sphereModel.toFun e.toFun j := by
  obtain ⟨Φ, hx, heq⟩ := isLocalDiffeomorph_sphereCover G x
  refine ⟨Φ.toOpenPartialHomeomorph, hx, heq, Φ.contMDiffOn_toFun, Φ.contMDiffOn_invFun,
    fun z hz a => ?_⟩
  have hev : (Φ.toOpenPartialHomeomorph : _ → _) =ᶠ[𝓝 z] sphereCover G := by
    filter_upwards [Φ.open_source.mem_nhds hz] with w hw
    exact (heq hw).symm
  rw [hev.mfderiv_eq]
  refine (he a z).trans ?_
  exact congrArg (fun y => (e.toFun a y : EuclideanSpace ℝ (Fin 3))) (heq hz)

include he in
/-- **The structure functions of the descended frame**: `[e (a+1), e (a+2)] = 2 e a`. -/
theorem structureFunction_sphereQuotient (a k : Fin 3) (y : SphereQuotient G) :
    Manifold.structureFunction e.isFrame (a + 1) (a + 2) k y = if k = a then 2 else 0 := by
  obtain ⟨x, rfl⟩ := surjective_sphereCover G y
  obtain ⟨Φ, hx, heq, hΦ⟩ := exists_isFrameIdentification he x
  rw [heq hx, ← hΦ.structureFunction_eq (he' := sphereModel.isFrame) hx (a + 1) (a + 2) k]
  refine (Manifold.structureFunction_quatFrame (a + 1) (a + 2) k x).trans ?_
  fin_cases a <;> fin_cases k <;> simp [Manifold.epsVec]

end GaugeAnalysis

end
