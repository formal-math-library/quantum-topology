import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Square.Handle
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.BordismPresentation.Signature.Proofs.FourBound.HandleEnds
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Cancel.Proofs.Trace.Cylinder
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.CobordismMaps.TraceMaps

/-!
# The square and the new solid torus

The square of the handle meets the cylinder in the attaching tube and the top of the band in the
new solid torus, whose middle is the new core.

## Main definitions

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.Trace.squarePoint`: the square in the
  handles.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.Trace.beltPoint`: the new solid torus.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.Trace.squarePoint_of_norm_fst`: the side on
  the cylinder.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.Trace.topPoint_beltPoint`: the side on the
  top. -/

open scoped Manifold ContDiff Topology ComplexConjugate

open Set Function Filter Manifold BordismPresentation.Signature
  BordismPresentation.Signature.HandleCobordism
  FurtherProofs.DInvariant.BordismPresentation.Signature.HandleCobordism

open Canon (IsFramedSurgeryGluing coreCircle circleDir circleDir_coe)

open Canon.RokhlinTrace (handleTube handleUntube)

open FurtherProofs.DInvariant.FloerAnalysis (planeIso)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.Trace

open FloerTheory.NegativeDefinite.TraceSquare (Plane)

local instance : Fact (Module.finrank ℝ Plane = 1 + 1) := ⟨finrank_euclideanSpace_fin⟩

/-- The square of two discs of the plane in the coordinates of the handle. -/
def planeSquare (q : Plane × Plane) : ℂ × ℂ := squareMap (planeIso q.1, planeIso q.2)

/-- It is smooth. -/
theorem contDiff_planeSquare : ContDiff ℝ ∞ planeSquare :=
  contDiff_squareMap.comp ((planeIso.toContinuousLinearEquiv.contDiff.comp contDiff_fst).prodMk
    (planeIso.toContinuousLinearEquiv.contDiff.comp contDiff_snd))

/-- It is injective. -/
theorem injective_planeSquare : Injective planeSquare :=
  injective_squareMap.comp (planeIso.injective.prodMap planeIso.injective)

/-- Its differential is injective. -/
theorem injective_fderiv_planeSquare (q : Plane × Plane) : Injective (fderiv ℝ planeSquare q) := by
  let L : (Plane × Plane) ≃L[ℝ] ℂ × ℂ :=
    planeIso.toContinuousLinearEquiv.prodCongr planeIso.toContinuousLinearEquiv
  rw [show planeSquare = squareMap ∘ L from rfl,
    fderiv_comp q (contDiff_squareMap.differentiable (by simp) _) L.differentiableAt, L.fderiv]
  exact (injective_fderiv_squareMap _).comp L.injective

/-- The height on the square lies in the band. -/
theorem height_planeSquare_mem {q : Plane × Plane} (h₁ : ‖q.1‖ ≤ 1) (h₂ : ‖q.2‖ ≤ 1) :
    ‖(planeSquare q).2‖ ^ 2 - ‖(planeSquare q).1‖ ^ 2 ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) := by
  have ha := (norm_squareMap_fst_le_iff (planeIso q.1, planeIso q.2)).2
    (by rwa [LinearIsometryEquiv.norm_map])
  refine ⟨?_, (height_squareMap_le_iff _).2 (by rwa [LinearIsometryEquiv.norm_map])⟩
  have h := mul_le_mul ha ha (norm_nonneg _) (by norm_num)
  rw [show planeSquare q = squareMap (planeIso q.1, planeIso q.2) from rfl]
  nlinarith [sq_nonneg ‖(squareMap (planeIso q.1, planeIso q.2)).2‖]

variable {N N' : BordismB.ClosedOrientedManifold 3} {K : Knot.Link (𝓡 3) N.carrier 1}
  {T : Knot.Tube K} {σ : Fin 1 → Circle × ℂ → N'.carrier} {ψ : N.carrier → N'.carrier}
  (g : IsFramedSurgeryGluing N.toOther.orientation N'.toOther.orientation
    (fun _ : Fin 1 => T.circleTube 0) σ ψ)

/-- The point of the attaching tube of two vectors of the plane. -/
def attachPointOf (T : Knot.Tube K) (u v : Plane) : N.carrier :=
  T.circleTube 0 (circleDir (planeIso u), (squareRadius : ℂ) * conj (planeIso v))

/-- The depth at the attaching tube. -/
theorem depth_attachPointOf (T : Knot.Tube K) (u : Plane) {v : Plane} (hv : ‖v‖ ≤ 1) :
    depth T (attachPointOf T u v) = 3 / 4 * (1 - ‖v‖ ^ 2) := by
  have hn : ‖(squareRadius : ℂ) * conj (planeIso v)‖ = squareRadius * ‖v‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg squareRadius_pos.le, Complex.norm_conj,
      LinearIsometryEquiv.norm_map]
  rw [attachPointOf, depth_circleTube_of_le T
    (by rw [hn]; exact mul_le_of_le_one_right squareRadius_pos.le hv), hn, mul_pow, squareRadius_sq]
  ring

variable [Nonempty N.carrier]

/-- The square in the handles. -/
def squarePoint (q : Plane × Plane) : Carrier g := handle g 0 (planeSquare q)

/-- Its height. -/
theorem height_squarePoint {q : Plane × Plane} (h₁ : ‖q.1‖ ≤ 1) (h₂ : ‖q.2‖ ≤ 1) :
    height g (squarePoint g q) ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) := by
  rw [squarePoint, height_handle]
  exact height_planeSquare_mem h₁ h₂

/-- Off the middle the square is on the levels, over the tube. -/
theorem squarePoint_eq_level {q : Plane × Plane} (hq : q.1 ≠ 0) :
    squarePoint g q = level g (‖(planeSquare q).2‖ ^ 2 - ‖(planeSquare q).1‖ ^ 2,
      T.circleTube 0 (circleDir (planeIso q.1),
        ((squareRadius * ‖q.1‖ : ℝ) : ℂ) * conj (planeIso q.2))) := by
  have hA : planeIso q.1 ≠ 0 := fun h => hq (planeIso.injective (h.trans (map_zero _).symm))
  have hne : (planeSquare q).1 ≠ 0 := by
    refine fun h => hA ?_
    have := congrArg Prod.fst (squareInv_squareMap (planeIso q.1, planeIso q.2))
    rw [show squareMap (planeIso q.1, planeIso q.2) = planeSquare q from rfl] at this
    simpa [squareInv, h] using this.symm
  rw [squarePoint, handle_eq_level g 0 hne]
  refine congrArg (fun p => level g (_, T.circleTube 0 p)) ?_
  show (handleTube (squareMap (planeIso q.1, planeIso q.2))).1 = _
  rw [handleTube_squareMap hA, LinearIsometryEquiv.norm_map, squareRadius]

/-- **The side on the cylinder** is its top over the attaching tube. -/
theorem squarePoint_of_norm_fst {q : Plane × Plane} (h₁ : ‖q.1‖ = 1) (h₂ : ‖q.2‖ ≤ 1) :
    squarePoint g q = level g (cylinderTime T (attachPointOf T q.1 q.2, 1)) := by
  rw [squarePoint_eq_level g (norm_ne_zero_iff.1 (by rw [h₁]; exact one_ne_zero)),
    cylinderTime_one, depth_attachPointOf T _ h₂,
    max_eq_left (by nlinarith [norm_nonneg q.2]), h₁, mul_one]
  refine congrArg (fun t => level g (t, _)) ?_
  rw [show planeSquare q = squareMap (planeIso q.1, planeIso q.2) from rfl, height_squareMap,
    LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, h₁]
  norm_num
  ring

/-- The new solid torus in the surgered manifold. -/
def beltPoint (σ : Fin 1 → Circle × ℂ → N'.carrier)
    (q : Plane × Metric.sphere (0 : Plane) 1) : N'.carrier :=
  σ 0 (circleDir (conj (planeIso q.2)), (squareRadius : ℂ) * planeIso q.1)

omit [Nonempty N.carrier] in
/-- The circle coordinate of the new solid torus is not zero. -/
theorem conj_planeIso_ne_zero (v : Metric.sphere (0 : Plane) 1) :
    conj (planeIso (v : Plane)) ≠ 0 := by
  rw [← norm_ne_zero_iff, Complex.norm_conj, LinearIsometryEquiv.norm_map,
    norm_eq_of_mem_sphere]
  exact one_ne_zero

/-- **The side on the top** is the new solid torus. -/
theorem topPoint_beltPoint (q : Plane × Metric.sphere (0 : Plane) 1) :
    topPoint g (1 / 2, beltPoint σ q) = squarePoint g (q.1, (q.2 : Plane)) := by
  rw [beltPoint, topPoint_newTube, squarePoint]
  congr 1
  set U := planeIso q.1
  set W := conj (planeIso (q.2 : Plane))
  have hW : ‖W‖ = 1 := by
    rw [Complex.norm_conj, LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere]
  have hr : Canon.RokhlinTrace.coreRadius ((circleDir W, (squareRadius : ℂ) * U), -(1 / 2 : ℝ)) =
      squareFactor U / 2 := by
    have hs : ‖(squareRadius : ℂ) * U‖ ^ 2 = 3 / 16 * ‖U‖ ^ 2 := by
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, squareRadius_sq]
    simp only [Canon.RokhlinTrace.coreRadius, hs, squareFactor]
    rw [show (-(1 / 2 : ℝ)) ^ 2 + 4 * (3 / 16 * ‖U‖ ^ 2) = (1 / 2) ^ 2 * (1 + 3 * ‖U‖ ^ 2) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num),
      show (- -(1 / 2 : ℝ) + 1 / 2 * √(1 + 3 * ‖U‖ ^ 2)) / 2 =
        (1 / 2) ^ 2 * (√(1 + 3 * ‖U‖ ^ 2) + 1) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    ring
  refine Prod.ext ?_ ?_
  · show ((Canon.RokhlinTrace.coreRadius _)⁻¹ : ℝ) * ((squareRadius : ℂ) * U) =
      (√3 / (2 * squareFactor U)) • U
    rw [hr, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, squareRadius]
    congr 2
    field_simp
    ring
  · show ((Canon.RokhlinTrace.coreRadius _ : ℝ) : ℂ) * (circleDir W : ℂ) =
      (squareFactor U / 2) • W
    rw [hr, Complex.real_smul, circleDir_coe (conj_planeIso_ne_zero q.2), hW, Complex.ofReal_one,
      inv_one, one_mul]

include g in
/-- The new solid torus is smooth with bijective differential. -/
theorem beltPoint_spec (q : Plane × Metric.sphere (0 : Plane) 1) :
    ContMDiffAt ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞ (beltPoint σ) q ∧
      Bijective (mfderiv ((𝓡 2).prod (𝓡 1)) (𝓡 3) (beltPoint σ) q) := by
  have hv : ContMDiff ((𝓡 2).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞
      fun p : Plane × Metric.sphere (0 : Plane) 1 => (p.2 : Plane) :=
    contMDiff_coe_sphere.comp contMDiff_snd
  have hc : ContMDiffAt ((𝓡 2).prod (𝓡 1)) (𝓡 1) ∞
      (fun p : Plane × Metric.sphere (0 : Plane) 1 =>
        circleDir (conj (planeIso (p.2 : Plane)))) q :=
    (Canon.RokhlinTrace.contMDiffOn_circleDir.contMDiffAt
      (isOpen_compl_singleton.mem_nhds (conj_planeIso_ne_zero q.2))).comp q
      (((Complex.conjCLE.contDiff.comp planeIso.toContinuousLinearEquiv.contDiff).contMDiff.comp
        hv).contMDiffAt)
  have hu : ContMDiff ((𝓡 2).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞
      fun p : Plane × Metric.sphere (0 : Plane) 1 => (squareRadius : ℂ) * planeIso p.1 :=
    (contDiff_const.mul planeIso.toContinuousLinearEquiv.contDiff).contMDiff.comp contMDiff_fst
  have hs : ContMDiffAt ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞ (beltPoint σ) q :=
    (g.newTube_isLocalDiffeomorph 0 _).contMDiffAt.comp q (hc.prodMk hu.contMDiffAt)
  refine ⟨hs, ?_⟩
  have hΦ : Injective (mfderiv ((𝓡 2).prod (𝓡 1)) (𝓡 4)
      (fun p : Plane × Metric.sphere (0 : Plane) 1 => squarePoint g (p.1, (p.2 : Plane))) q) := by
    set f : Plane × Metric.sphere (0 : Plane) 1 → Plane × Plane := fun p => (p.1, (p.2 : Plane))
    have hf : MDifferentiableAt ((𝓡 2).prod (𝓡 1)) 𝓘(ℝ, Plane × Plane) f q :=
      ((contMDiff_fst.prodMk_space hv) q).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have hfinj : Injective (mfderiv ((𝓡 2).prod (𝓡 1)) 𝓘(ℝ, Plane × Plane) f q) := by
      intro v w hvw
      have h₁ :=
        (((ContinuousLinearMap.fst ℝ Plane Plane).hasFDerivAt (x := f q)).hasMFDerivAt.comp q
        hf.hasMFDerivAt)
      have h₂ :=
        (((ContinuousLinearMap.snd ℝ Plane Plane).hasFDerivAt (x := f q)).hasMFDerivAt.comp q
        hf.hasMFDerivAt)
      have e₁ := hasMFDerivAt_unique h₁ (hasMFDerivAt_fst q)
      have e₂ := hasMFDerivAt_unique h₂
        (((contMDiff_coe_sphere (n := 1) (m := 1) q.2).mdifferentiableAt
          one_ne_zero).hasMFDerivAt.comp q (hasMFDerivAt_snd q))
      refine Prod.ext ?_ (injective_mvfderiv_subtypeVal_sphere q.2 ?_)
      · exact (DFunLike.congr_fun e₁ v).symm.trans ((congrArg Prod.fst hvw).trans
          (DFunLike.congr_fun e₁ w))
      · exact (DFunLike.congr_fun e₂ v).symm.trans ((congrArg Prod.snd hvw).trans
          (DFunLike.congr_fun e₂ w))
    have hh := isLocalDiffeomorph_handle g 0 (planeSquare (f q))
    have hd : MDifferentiableAt 𝓘(ℝ, Plane × Plane) 𝓘(ℝ, ℂ × ℂ) planeSquare (f q) :=
      (contDiff_planeSquare.differentiable (by simp) (f q)).mdifferentiableAt
    rw [show (fun p : Plane × Metric.sphere (0 : Plane) 1 => squarePoint g (p.1, (p.2 : Plane))) =
      handle g 0 ∘ planeSquare ∘ f from rfl,
      mfderiv_comp q (g := handle g 0) (hh.mdifferentiableAt (by simp)) (hd.comp q hf),
      mfderiv_comp q hd hf, mfderiv_eq_fderiv]
    exact (hh.mfderivToContinuousLinearEquiv (by simp)).injective.comp
      ((injective_fderiv_planeSquare _).comp hfinj)
  have htop : MDifferentiableAt (𝓡 3) (𝓡 4) (fun y : N'.carrier => topPoint g (1 / 2, y))
      (beltPoint σ q) :=
    ((isLocalDiffeomorphAt_topPoint g (q := ((1 / 2 : ℝ), beltPoint σ q))
      (by norm_num)).mdifferentiableAt (by simp)).comp _
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  have hi : Injective (mfderiv ((𝓡 2).prod (𝓡 1)) (𝓡 3) (beltPoint σ) q) :=
    Manifold.injective_mfderiv_of_comp_eventuallyEq (hs.mdifferentiableAt (by simp)) htop
      (Eventually.of_forall fun p => topPoint_beltPoint g p) hΦ
  let A : Plane × EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv ((𝓡 2).prod (𝓡 1)) (𝓡 3) (beltPoint σ) q
  exact ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := A.toLinearMap) (by simp)).1 hi⟩

include g in
omit [Nonempty N.carrier] in
/-- The new solid torus over a point of the attaching tube. -/
theorem surgeryMap_attachPointOf (u v : Metric.sphere (0 : Plane) 1) {θ : ℝ} (hθ : 0 < θ) :
    ψ (attachPointOf T u (θ • (v : Plane))) = beltPoint σ (θ • (u : Plane), v) := by
  have hv := conj_planeIso_ne_zero v
  have hnv : ‖conj (planeIso (v : Plane))‖ = 1 := by
    rw [Complex.norm_conj, LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere]
  have hnu : ‖planeIso (u : Plane)‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere]
  have hu : planeIso (u : Plane) ≠ 0 := norm_ne_zero_iff.1 (by rw [hnu]; exact one_ne_zero)
  have hc : 0 < squareRadius * θ := mul_pos squareRadius_pos hθ
  have hx : (squareRadius : ℂ) * conj (planeIso (θ • (v : Plane))) =
      ((squareRadius * θ : ℝ) : ℂ) * conj (planeIso (v : Plane)) := by
    rw [map_smul, Complex.real_smul, map_mul, Complex.conj_ofReal, ← mul_assoc,
      Complex.ofReal_mul]
  rw [attachPointOf, hx, g.gluing 0 _ _ (mul_ne_zero (Complex.ofReal_ne_zero.2 hc.ne') hv)]
  refine congrArg (σ 0) (Prod.ext (Circle.ext ?_) ?_)
  · show (Circle.exp (((squareRadius * θ : ℝ) : ℂ) * conj (planeIso (v : Plane))).arg : ℂ) =
      ((circleDir (conj (planeIso (v : Plane))) : Circle) : ℂ)
    rw [Complex.arg_real_mul _ hc, Circle.coe_exp, circleDir_coe hv, hnv]
    have h := Complex.norm_mul_exp_arg_mul_I (conj (planeIso (v : Plane)))
    rw [hnv] at h
    simpa using h
  · show (‖((squareRadius * θ : ℝ) : ℂ) * conj (planeIso (v : Plane))‖ : ℂ) *
        ((circleDir (planeIso (u : Plane)) : Circle) : ℂ) =
      (squareRadius : ℂ) * planeIso (θ • (u : Plane))
    rw [norm_mul, hnv, Complex.norm_real, Real.norm_of_nonneg hc.le, circleDir_coe hu, hnu,
      map_smul, Complex.real_smul]
    push_cast
    ring

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.Trace

end
