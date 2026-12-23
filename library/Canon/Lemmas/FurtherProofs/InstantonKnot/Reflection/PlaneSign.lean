/-
The reflections in the lines of the projective plane reverse orientations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.ClosedIndex
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.Squares
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Paste
import Canon.Lemmas.FurtherProofs.InstantonKnot.Reflection.ClosedSign
import Canon.Lemmas.FurtherProofs.InstantonKnot.Reflection.Conjugate
import Canon.Lemmas.FurtherProofs.InstantonKnot.Reflection.ConjugateConnection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Symmetric.OddPlane

/-!
# The sign of the reflections of the projective plane

The reflection in a line of the projective plane is isotopic to complex conjugation.  This is an
isometry, it keeps the standard connection of the odd bundle and reverses the parallel section which
spans the cokernel.  So the reflections reverse the orientations of the linearised equations of
anti-self-duality.

## Main results

* `FurtherProofs.InstantonKnot.projectsOnto_latitudeVector`,
  `FurtherProofs.InstantonKnot.isSmooth_latitudeVector`: the unit vectors of the lines.
* `FurtherProofs.InstantonKnot.Circuit.isReversing_plane`: **the sign**, for all metrics and all
  bundles which are isomorphic to the standard one.
-/

open scoped Manifold ContDiff Quaternion Topology ComplexConjugate
open Set Manifold MeasureTheory Filter
open Kirby (ProjectivePlane)
open FurtherProofs.PropertyP (FormSpace stabilised)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Isomorphisms carry operators with one more unknown. -/
private theorem isInvertible_stabilised {X Y X' Y' : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup X']
    [NormedSpace ℝ X'] [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] {D : X →L[ℝ] Y}
    {D' : X' →L[ℝ] Y'} {a : X ≃L[ℝ] X'} {b : Y ≃L[ℝ] Y'} (h : ∀ x, D' (a x) = b (D x)) {q : Y}
    (hq : (stabilised D ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ)
      0).smulRight q) (0 : X →L[ℝ] Fin 0 → ℝ)).IsInvertible) :
    (stabilised D' ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ)
      0).smulRight (b q)) (0 : X' →L[ℝ] Fin 0 → ℝ)).IsInvertible := by
  convert isInvertible_carried (a := a) (b := b) hq using 1
  refine ContinuousLinearMap.ext fun x => Prod.ext ?_ (Subsingleton.elim _ _)
  obtain ⟨y, hy⟩ := a.surjective x.1
  simp [carried, PropertyP.stabilised_apply, ← hy, h]

namespace QuaternionBundle.IsEquivalence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [I.Boundaryless] [SigmaCompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] [MeasurableSpace N] [BorelSpace N] [I'.Boundaryless]
  [SigmaCompactSpace N] [T2Space N] {T : MetricFrame I M 4} {T' : MetricFrame I' N 4}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph N M}
  {U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {K : Set N} (h : F'.IsEquivalence F j U K)

/-- **One more unknown** for equivalent bundles. -/
theorem exists_isInvertible {G : T.Stretch} {A : M → FormSpace} (hA : F.IsConnection A)
    {D : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume} (hD : F.IsDeformation G A D)
    {D' : F'.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T'.volume}
    (hD' : F'.IsDeformation (G.comap h.contMDiff h.det_derivMatrix_pos) (h.carry A) D')
    {q : Lp (ImaginaryForm 4) 2 T.volume}
    (hq : (stabilised D ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ)
      0).smulRight q) (0 : _ →L[ℝ] Fin 0 → ℝ)).IsInvertible) {φ : M → ℍ[ℝ]}
    (hqφ : ∀ᵐ x ∂T.volume, toForm (q x) = WithLp.toLp 2 (Pi.single 0 (φ x))) :
    ∃ q' : Lp (ImaginaryForm 4) 2 T'.volume,
      (stabilised D' ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ)
        0).smulRight q') (0 : _ →L[ℝ] Fin 0 → ℝ)).IsInvertible ∧
      ∀ᵐ x ∂T'.volume, toForm (q' x) = WithLp.toLp 2 (Pi.single 0 ((U x).symm (φ (j x)))) := by
  have hP := h.isImage_comap fun _ : ℝ => G
  have hc (x : M) : Continuous fun l => ((F.metricProblem fun _ : ℝ => G).metric l).toFun x :=
    continuous_const (y := G.toFun x)
  have hc' (x : N) : Continuous fun l => ((F'.metricProblem fun _ : ℝ =>
      G.comap h.contMDiff h.det_derivMatrix_pos).metric l).toFun x :=
    continuous_const (y := (G.comap h.contMDiff h.det_derivMatrix_pos).toFun x)
  refine ⟨_, isInvertible_stabilised (hP.deformation_jets hc hc' (l := 0) hA hD hD') hq, ?_⟩
  filter_upwards [hP.coeFn_values hc hc' 0 q, (h.ae_iff _).2 hqφ] with x h1 h2
  rw [h1, hP.toForm_value, h2]
  exact formMap_valueTurn_single _ _ _

end QuaternionBundle.IsEquivalence

private theorem mem_first (x : ProjectivePlane) :
    x ∈ latitudeCover.source ((latitudeCover.toFrameCover (by simp)).first x) :=
  (latitudeCover.toFrameCover (by simp)).mem_source_first x

/-- Unit vectors of the lines. -/
theorem projectsOnto_latitudeVector (x : ProjectivePlane) :
    ProjectsOnto (Circuit.tautological x) (latitudeVector x) := by
  obtain ⟨i, hi⟩ := Kirby.ProjectivePlane.exists_mem_affine x
  obtain ⟨v, hv, h, h1, r, hr, h2⟩ := exists_norm_eq_one hi
  have h3 : latitudeCover.lift (some i) x planeBasis.point = WithLp.toLp 2 v :=
    h ▸ lift_planeCover_point hv h1 hr h2
  refine ⟨?_, fun a b => ?_⟩
  · have h := (latitudeCover.lift ((latitudeCover.toFrameCover (by simp)).first x)
      x).inner_map_map planeBasis.point planeBasis.point
    rw [planeBasis.inner_point_point, PiLp.inner_apply] at h
    exact h
  · have h4 : Circuit.tautological x a b = v a * conj (v b) := by
      rw [← h]
      exact Circuit.pairing_mk hv (by rwa [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h1) a b
    have h5 (a : Fin 3) : v a = latitudeCover.change
        ((latitudeCover.toFrameCover (by simp)).first x) (some i) x * latitudeVector x a :=
      congrArg (fun w : EuclideanSpace ℂ (Fin 3) => w a) (h3.symm.trans
        (ProjectiveCover.lift_point_eq_change (C := latitudeCover) (l := some i) (mem_first x) hi))
    rw [h4, h5, h5, map_mul]
    linear_combination latitudeVector x a * conj (latitudeVector x b) * conj_mul_circle
      (latitudeCover.change ((latitudeCover.toFrameCover (by simp)).first x) (some i) x)

/-- The odd bundle and its unit vectors. -/
theorem isSmooth_latitudeVector (a : Fin 3) :
    latitudeBundle.IsSmooth fun x => ofPair 0 (conj (latitudeVector x a)) := fun k => by
  have h1 (x : ProjectivePlane) (hx : x ∈ latitudeCover.source k) :
      (latitudeCover.phase (by simp) k x : ℂ) * conj (latitudeVector x a) =
        conj (latitudeCover.lift k x planeBasis.point a) := by
    rw [ProjectiveCover.phase_of_mem hx, latitudeVector,
      ProjectiveCover.lift_point_eq_change hx (mem_first x)]
    simp only [PiLp.smul_apply, smul_eq_mul, map_mul]
    linear_combination conj (latitudeCover.lift k x planeBasis.point a) *
      conj_mul_circle (latitudeCover.change k ((latitudeCover.toFrameCover (by simp)).first x) x)
  have h2 : ContDiff ℝ ∞ fun v : EuclideanSpace ℂ (Fin 3) => ofPair 0 (conj (v a)) :=
    contDiff_ofPair.comp (contDiff_const.prodMk (Complex.conjCLE.contDiff.comp
      ((EuclideanSpace.proj a : _ →L[ℂ] ℂ).restrictScalars ℝ).contDiff))
  exact (h2.contMDiff.comp_contMDiffOn (latitudeCover.contMDiffOn_lift k planeBasis.point)).congr
    fun x hx => (lineTurn_ofPair _ _ _).trans (congrArg (ofPair 0) (h1 x hx))

namespace Circuit

/-- The lifts to isomorphic bundles. -/
theorem planeLift_apply_apply (V : ProjectivePlane → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
    (s : ProjectivePlane → Fin 3 → ℂ) (k : Fin 3) (u : ℝ → Circle) (p : ProjectivePlane)
    (v : ℍ[ℝ]) : planeLift V s k u p (V p v) =
      V (planeEquiv k u p) (planeLift (fun _ => .refl ℝ ℍ[ℝ]) s k u p v) := by
  simp [planeLift, axisMap, lineCoordinate]

variable {T : MetricFrame (𝓡 4) ProjectivePlane 4} {F : QuaternionBundle T}
  {V : ProjectivePlane → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hT : latitudeFrame.IsPositive T (.refl _))
  (hV : ∀ x p q, V x (p * q) = V x p * V x q)
  (hc : latitudeBundle.IsCovered F.toMetricBundle (.refl _) V)

include hT hV hc

/-- Isomorphic bundles are equivalent. -/
private theorem isEquivalence :
    F.IsEquivalence latitudeBundle (.refl _) (fun x => (V x).symm) univ :=
  .of_compactSpace rfl rfl hT.symm (fun x p q => (V x).injective (by simp [hV]))
    (MetricBundle.IsCovered.symm hc contMDiff_id.contMDiffOn)

/-- Sections which correspond. -/
private theorem isSmooth_apply {φ : ProjectivePlane → ℍ[ℝ]} (hφ : latitudeBundle.IsSmooth φ) :
    F.IsSmooth fun x => V x (φ x) :=
  MetricBundle.isSmooth_iff.2 fun x => (isEquivalence hT hV hc).isBundleMap.isSmoothAt_comp
    (mem_univ x) (hφ.isSmoothAt x)

/-- **The isotopy from complex conjugation** to a map which is the identity off the points near the
line, for all odd bundles. -/
theorem isSymmetry_plane (k : Fin 3) (b : ℝ) :
    F.IsSymmetry (fun l => planeEquiv k fun t => phase l (b * t))
      (fun l => planeLift V latitudeVector k fun t => phase l (b * t)) univ :=
  isSymmetry_planeLift (u := fun l t => phase l (b * t)) hV projectsOnto_latitudeVector
    (isSmooth_apply hT hV hc (LineBundle.isSmooth_ofPair_I _))
      (fun a => isSmooth_apply hT hV hc (isSmooth_latitudeVector a))
        (contDiff_phase.comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)))
          (fun l => by
            have h1 : Continuous fun q : ℝ × ℝ => b * q.2 := by fun_prop
            filter_upwards [(h1.tendsto' (l, 0) 0 (mul_zero b)).eventually_lt_const
              (by norm_num : (0 : ℝ) < 1 / 10)] with q hq using phase_of_le _ hq.le)
            fun _ p hp => absurd (mem_univ p) hp

/-- The first metric and the standard connection on the isomorphic bundle. -/
private def metric : T.Stretch := (1 : latitudeFrame.Stretch).comap
  (isEquivalence hT hV hc).contMDiff (isEquivalence hT hV hc).det_derivMatrix_pos

private theorem posDef_metric (x : ProjectivePlane) : ((metric hT hV hc).toFun x).PosDef :=
  (1 : latitudeFrame.Stretch).posDef_comap _ _ x

omit hT hV hc in
/-- Complex conjugation. -/
private theorem isSymmetry_conjugate (k : Fin 3) : latitudeBundle.IsSymmetry
    (fun l => planeEquiv k (phase l))
      (fun l => planeLift (fun _ => .refl ℝ ℍ[ℝ]) latitudeVector k (phase l)) univ :=
  isSymmetry_isotopy (F := latitudeBundle) (U := fun _ => .refl ℝ ℍ[ℝ]) k
    (fun _ _ _ => rfl) projectsOnto_latitudeVector (LineBundle.isSmooth_ofPair_I _)
      isSmooth_latitudeVector

omit hT hV hc in
private theorem phase_zero_mul (b : ℝ) : (fun t => phase 0 (b * t)) = phase 0 := funext fun _ =>
  Circle.ext ((phase_zero _).trans (phase_zero _).symm)

private theorem comap_metric (k : Fin 3) (b : ℝ) :
    (metric hT hV hc).comap ((isSymmetry_plane hT hV hc k b).contMDiff_apply 0)
      ((isSymmetry_plane hT hV hc k b).det_derivMatrix_pos 0) = metric hT hV hc := by
  set e := isEquivalence hT hV hc
  have hL := isSymmetry_conjugate k
  have h1 : (1 : latitudeFrame.Stretch).comap (hL.contMDiff_apply 0)
      (hL.det_derivMatrix_pos 0) = 1 :=
    MetricFrame.comap_one _ _ fun x => by
      have h2 : ⇑(planeEquiv k (phase 0)) = conjugate :=
        funext fun p => planeTurn_eq_conjugate (phase_zero _)
      exact h2 ▸ derivMatrix_conjugate_mem x
  refine (MetricFrame.comap_comap_eq 1 _ _ e.contMDiff (hL.contMDiff_apply 0) _ _
    e.det_derivMatrix_pos (hL.det_derivMatrix_pos 0) ?_).trans ?_
  · rw [phase_zero_mul]
    rfl
  · rw [h1]
    rfl

private theorem carry_zero (k : Fin 3) (b : ℝ) :
    ((isSymmetry_plane hT hV hc k b).isEquivalence 0 isCompact_univ).carry
      ((isEquivalence hT hV hc).carry 0) = (isEquivalence hT hV hc).carry 0 := by
  set e := isEquivalence hT hV hc
  have hL := isSymmetry_conjugate k
  have h1 : (hL.isEquivalence 0 isCompact_univ).carry 0 = 0 := funext fun x => by
    rw [QuaternionBundle.IsEquivalence.carry_apply, shift_conjugate k projectsOnto_latitudeVector
      (LineBundle.isSmooth_ofPair_I _) isSmooth_latitudeVector x, add_zero]
    exact map_zero _
  refine (((isSymmetry_plane hT hV hc k b).isEquivalence 0 isCompact_univ).carry_carry_eq e e
    (hL.isEquivalence 0 isCompact_univ) (fun x => ?_) (fun x v => ?_)
      QuaternionBundle.isConnection_zero).trans (congrArg e.carry h1)
  · show planeEquiv k (fun t => phase 0 (b * t)) x = planeEquiv k (phase 0) x
    rw [phase_zero_mul]
  · show (V (planeEquiv k (fun t => phase 0 (b * t)) x)).symm
        (planeLift V latitudeVector k (fun t => phase 0 (b * t)) x v) =
          planeLift (fun _ => .refl ℝ ℍ[ℝ]) latitudeVector k (phase 0) x ((V x).symm v)
    rw [phase_zero_mul, LinearIsometryEquiv.symm_apply_eq, ← planeLift_apply_apply,
      LinearIsometryEquiv.apply_symm_apply]

omit hT hV hc in
/-- The imaginary unit is reversed. -/
private theorem planeLift_symm_apply (k : Fin 3) (b : ℝ) (x : ProjectivePlane) :
    (planeLift V latitudeVector k (fun t => phase 0 (b * t)) x).symm
      (V (planeEquiv k (fun t => phase 0 (b * t)) x) (ofPair Complex.I 0)) =
        -V x (ofPair Complex.I 0) := by
  have h1 := planeLift_apply (U := V) (s := latitudeVector) (k := k) (u := phase 0) (p := x)
    (phase_zero _)
  rw [phase_zero_mul, LinearIsometryEquiv.symm_apply_eq, map_neg, h1, neg_neg]
  exact congrArg (V · _) (planeTurn_eq_conjugate (phase_zero _))

variable [MeasurableSpace ProjectivePlane] [BorelSpace ProjectivePlane]

omit hT hV hc in
/-- **The standard connection** with one more unknown. -/
private theorem exists_isInvertible : ∃ q : Lp (ImaginaryForm 4) 2 latitudeFrame.volume,
    (stabilised (latitudeBundle.imaginaryForms.diracOperator imaginarySymbol 0)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).smulRight q)
        (0 : _ →L[ℝ] Fin 0 → ℝ)).IsInvertible ∧ ∀ᵐ x ∂latitudeFrame.volume,
      toForm (q x) = WithLp.toLp 2 (Pi.single 0 (ofPair Complex.I 0)) := by
  have : IsFiniteMeasure latitudeFrame.volume := CompactSpace.isFiniteMeasure
  have : ConnectedSpace ProjectivePlane :=
    { preconnectedSpace_projectivePlane with toNonempty := ⟨Kirby.ProjectivePlane.chartInv 0 0⟩ }
  have h := (memLp_const (μ := latitudeFrame.volume) (p := 2) unitPair).coeFn_toLp
  refine ⟨_, latitudeCover.isInvertible_line (by simp) h, ?_⟩
  filter_upwards [h] with x hx
  rw [hx, toForm_unitPair]

/-- **The reflection in a line reverses orientations.** -/
theorem isReversing_plane (k : Fin 3) (b : ℝ) :
    ((isSymmetry_plane hT hV hc k b).isEquivalence 1 isCompact_univ).IsReversing := by
  have h := isSymmetry_plane hT hV hc k b
  have e := isEquivalence hT hV hc
  have hA₀ : F.IsConnection (e.carry 0) := e.isConnection_carry.2 QuaternionBundle.isConnection_zero
  obtain ⟨D₀, hD₀⟩ := F.exists_isDeformation (metric hT hV hc) hA₀
  obtain ⟨q₀, h1, h2⟩ := exists_isInvertible
  obtain ⟨q, h3, h4⟩ := e.exists_isInvertible QuaternionBundle.isConnection_zero
    QuaternionBundle.isDeformation_diracOperator hD₀ h1 h2
  exact h.isReversing (posDef_metric hT hV hc) (comap_metric hT hV hc k b) hA₀
    (carry_zero hT hV hc k b) hD₀ h3 (isSmooth_apply hT hV hc (LineBundle.isSmooth_ofPair_I _)) h4
      (planeLift_symm_apply k b)

end Circuit

end FurtherProofs.InstantonKnot
