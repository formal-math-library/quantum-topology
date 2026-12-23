/-
The frames of a four-manifold along curves of a surface, seen in charts by annuli.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.Annuli
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.MixedFrames

/-!
# Frames in annular charts

Let a surface have a tube in a four-manifold, and let an annulus be mapped to it, by a positive
local diffeomorphism at some points.  At such a point each direction of the annulus gives a frame of
the four-manifold: the two normal directions, and this direction with the one before it.

## Main definitions

* `HandleCalculus.Gompf.chartSet`: the points at which a map of an annulus is a chart.
* `HandleCalculus.Gompf.chartFrame`: the frames in a chart.

## Main results

* `HandleCalculus.Gompf.isMixable_chartFrame`: the frames in two charts along the same curve.
-/

open Set Function Filter Topology Module Canon
open HandleCalculus.Wall
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

/-! ### The frames of the model -/

/-- The frames of the model of a circle tube, turned in the plane of the last two vectors. -/
def turnedFrame : C(CircleModel × Circle, ↥(framesOn modelOrientation univ)) :=
  ⟨fun x => ⟨Manifold.OrientedFrameBundle.otherHomeomorph finrank_circleModel
    (Manifold.OrientedFrameBundle.rotationLoop (modelFrame x.1)
      (Fin.cast finrank_circleModel.symm 2) (Fin.cast finrank_circleModel.symm 3)
        (by simp [Fin.ext_iff]) x.2), trivial⟩,
    ((Homeomorph.continuous _).comp (continuous_rotationLoop modelFrame.continuous _ _
      (by simp [Fin.ext_iff]))).subtype_mk _⟩

/-- The vectors of the turned frames. -/
theorem turnedFrame_apply (q : CircleModel) (z : Circle) (i : Fin 4) :
    (turnedFrame (q, z)).1.1 i = ⟨q, ![(EuclideanSpace.single 0 1, 0),
      (EuclideanSpace.single 1 1, 0),
      ((z : ℂ).re • EuclideanSpace.single 2 1, (z : ℂ).im • Surface.circleTangent q.2),
      (-(z : ℂ).im • EuclideanSpace.single 2 1, (z : ℂ).re • Surface.circleTangent q.2)] i⟩ := by
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  show (Manifold.OrientedFrameBundle.rotatedVec (modelFrame q) (Fin.cast finrank_circleModel.symm 2)
    (Fin.cast finrank_circleModel.symm 3) z (Fin.cast finrank_circleModel.symm i) :
      EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1)) = _
  have hrot : ∀ k, (Manifold.OrientedFrameBundle.rotatedVec (modelFrame q)
      (Fin.cast finrank_circleModel.symm 2) (Fin.cast finrank_circleModel.symm 3) z k :
      EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1)) =
      if k = Fin.cast finrank_circleModel.symm 2 then
        (z : ℂ).re • coreBasis q.2 (Fin.cast finrank_circleModel.symm 2) +
          (z : ℂ).im • coreBasis q.2 (Fin.cast finrank_circleModel.symm 3)
      else if k = Fin.cast finrank_circleModel.symm 3 then
        -(z : ℂ).im • coreBasis q.2 (Fin.cast finrank_circleModel.symm 2) +
          (z : ℂ).re • coreBasis q.2 (Fin.cast finrank_circleModel.symm 3)
      else coreBasis q.2 k := fun _ => rfl
  rw [hrot, coreBasis_cast, coreBasis_cast, coreBasis_cast]
  have hc : ∀ (a b : ℝ) (u : EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 1)),
      a • (u, (0 : EuclideanSpace ℝ (Fin 1))) + b • ((0 : EuclideanSpace ℝ (Fin 3)), w) =
        (a • u, b • w) := fun _ _ _ _ => by simp
  fin_cases i
  exacts [rfl, rfl, hc _ _ _ _, hc _ _ _ _]

/-! ### Annular charts -/

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {o : Manifold.Orientation (𝓡 2) S} {M : ClosedFour}
  {t : S × EuclideanSpace ℝ (Fin 2) → M.carrier} {P P' : Circle × ℝ → S}

/-- The points at which a map of the annulus to the surface is a positive local diffeomorphism. -/
def chartSet (o : Manifold.Orientation (𝓡 2) S) (P : Circle × ℝ → S) : Set (Circle × ℝ) :=
  {p | IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 2) ∞ P p ∧
    (Surface.circleOrientation.prod Manifold.lineOrientation).PreservesAt o P p}

/-- The points of a chart form an open set. -/
theorem isOpen_chartSet : IsOpen (chartSet o P) := isOpen_iff_mem_nhds.2 fun p hp => by
  obtain ⟨Φ, hΦ, hT⟩ := id hp.1
  filter_upwards [Φ.open_source.mem_nhds hΦ, hp.2.eventually (hp.1.contMDiffAt.of_le (by simp))]
    with q hq hq'
  exact ⟨⟨Φ, hq, hT⟩, hq'⟩

/-- The point of the model of a circle tube over a point of the annulus. -/
def corePoint (p : Circle × ℝ) : CircleModel := (!₂[0, 0, -p.2], p.1)

variable (ht : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) ∞ t)
  (hto : (o.prod (Manifold.Orientation.euclidean 2)).Preserves M.orientation t)

include ht hto in
/-- **The tube of a chart** is positive where the chart is. -/
theorem annulusTube_positive {p : CircleModel} (hp : (p.2, -p.1 2) ∈ chartSet o P) :
    IsLocalDiffeomorphAt ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) ∞ (annulusTube t P) p ∧
      modelOrientation.PreservesAt M.orientation (annulusTube t P) p := by
  have h1 : IsLocalDiffeomorphAt (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) ∞
      (Prod.map P id) (modelEquiv p) :=
    hp.1.prodMap ((Diffeomorph.refl (𝓡 2) _ ∞).isLocalDiffeomorph _)
  have h2 : ((Surface.circleOrientation.prod Manifold.lineOrientation).prod
      (Manifold.Orientation.euclidean 2)).PreservesAt (o.prod (Manifold.Orientation.euclidean 2))
      (Prod.map P id) (modelEquiv p) :=
    Manifold.Orientation.PreservesAt.prodMap hp.2 (Manifold.Orientation.preservesAt_id _ _)
      (hp.1.mdifferentiableAt (by simp)) mdifferentiableAt_id
  have h3 := modelEquiv.isLocalDiffeomorph p
  exact ⟨(h3.comp _ _ h1).comp _ _ (ht _), (hto _).comp (h2.comp (isPositive_modelEquiv.2 p)
    (h1.mdifferentiableAt (by simp)) (h3.mdifferentiableAt (by simp)))
    ((ht _).mdifferentiableAt (by simp)) ((h3.comp _ _ h1).mdifferentiableAt (by simp))⟩

/-- The point of the model lies over the point of the chart. -/
theorem corePoint_mem {p : Circle × ℝ} (hp : p ∈ chartSet o P) :
    ((corePoint p).2, -(corePoint p).1 2) ∈ chartSet o P := by
  convert hp using 1
  exact Prod.ext rfl (neg_neg p.2)

/-- The point of the model depends continuously on the point of the annulus. -/
theorem continuous_corePoint : Continuous corePoint := by
  refine Continuous.prodMk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
    continuous_fst
  fin_cases i
  exacts [continuous_const, continuous_const, continuous_snd.neg]

/-- The points of the model of a circle tube over those of a chart. -/
def tubeSet (o : Manifold.Orientation (𝓡 2) S) (P : Circle × ℝ → S) : Set CircleModel :=
  {p | (p.2, -p.1 2) ∈ chartSet o P}

/-- These points form an open set. -/
theorem isOpen_tubeSet : IsOpen (tubeSet o P) := isOpen_chartSet.preimage (by fun_prop)

/-- The frames of the model at the points of a chart. -/
def chartTurn (o : Manifold.Orientation (𝓡 2) S) (P : Circle × ℝ → S) :
    C(↥(chartSet o P) × Circle, ↥(framesOn modelOrientation (tubeSet o P))) :=
  ⟨fun x => ⟨(turnedFrame (corePoint x.1, x.2)).1, corePoint_mem x.1.2⟩,
    (continuous_subtype_val.comp (turnedFrame.continuous.comp ((continuous_corePoint.comp
      (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd))).subtype_mk _⟩

include ht hto in
/-- The tube of a chart is differentiable there. -/
theorem contMDiffOn_annulusTube :
    ContMDiffOn ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) 1 (annulusTube t P) (tubeSet o P) := fun p hp =>
  ((annulusTube_positive ht hto hp).1.contMDiffAt.of_le (by simp)).contMDiffWithinAt

/-- **The frames in a chart**: the two normal directions, the direction before `z`, and `z`. -/
def chartFrame (P : Circle × ℝ → S) :
    C(↥(chartSet o P) × Circle, ↥(framesOn M.orientation (range t))) :=
  (pushOn (o := modelOrientation) (o' := M.orientation) (T := range t) (annulusTube t P)
    isOpen_tubeSet
    (contMDiffOn_annulusTube ht hto) (fun _ hp => (annulusTube_positive ht hto hp).2)
    fun _ _ => mem_range_self _).comp (chartTurn o P)

/-- The velocity of a curve, in the model of a circle tube. -/
theorem mfderiv_modelCurve {T : CircleModel → M.carrier} {κ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {α : ℝ → ℝ} {w : EuclideanSpace ℝ (Fin 3)} {a : ℝ} (hκ : HasDerivAt κ w 0)
    (hα : HasDerivAt α a 0) {p : CircleModel} (hp : p = (κ 0, Circle.exp (α 0)))
    (hT : MDifferentiableAt ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) T p) :
    (mfderiv ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) T p
      ((w, a • Surface.circleTangent p.2) : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1)) :
        EuclideanSpace ℝ (Fin 4)) =
      mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 4) (fun s => T (κ s, Circle.exp (α s))) 0 (1 : ℝ) := by
  subst hp
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) κ 0 _ := hκ.hasFDerivAt.hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 1) (fun s => Circle.exp (α s)) 0 _ :=
    ((Manifold.isLocalDiffeomorph_circleExp (n := 1) (α 0)).mdifferentiableAt
      one_ne_zero).hasMFDerivAt.comp 0 hα.hasFDerivAt.hasMFDerivAt
  refine Eq.trans (congrArg (mfderiv ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) T (κ 0, Circle.exp (α 0)))
    (Prod.ext ?_ ?_)) (congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 4) => L 1)
      (hT.hasMFDerivAt.comp (0 : ℝ) (h1.prodMk h2)).mfderiv).symm
  · exact (one_smul ℝ w).symm
  · let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (α 0)
    show a • (Surface.circleTangent (Circle.exp (α 0)) : EuclideanSpace ℝ (Fin 1)) =
      L ((1 : ℝ) • a)
    rw [Surface.circleTangent_exp, one_smul, smul_eq_mul, mul_comm, ← smul_eq_mul, L.map_smul]
    rfl

/-! ### The vectors of the frames in a chart -/

/-- The vectors of the frames in a chart. -/
theorem comps_chartFrame (p : ↥(chartSet o P)) (z : Circle) (i : Fin 4) :
    comps ((chartFrame ht hto P (p, z)).1.1 i) =
      (mfderiv ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) (annulusTube t P) (corePoint p)
        (![(EuclideanSpace.single 0 1, 0), (EuclideanSpace.single 1 1, 0),
      ((z : ℂ).re • EuclideanSpace.single 2 1, (z : ℂ).im • Surface.circleTangent p.1.1),
      (-(z : ℂ).im • EuclideanSpace.single 2 1, (z : ℂ).re • Surface.circleTangent p.1.1)] i :
      EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 4)) := by
  show comps (tangentMap ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) (annulusTube t P)
    ((turnedFrame (corePoint p, z)).1.1 i)) = _
  rw [turnedFrame_apply]
  rfl

omit [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] in
/-- The tube at the point of the model over a point of the annulus. -/
theorem annulusTube_corePoint (p : Circle × ℝ) :
    annulusTube t P (corePoint p) = t (P p, 0) := by
  have h : (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) = 0 := by ext i; fin_cases i <;> rfl
  simp [annulusTube, corePoint, h]

include ht hto in
/-- The tube of a chart is differentiable at the points over it. -/
theorem mdifferentiableAt_annulusTube (p : ↥(chartSet o P)) :
    MDifferentiableAt ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) (annulusTube t P) (corePoint p) :=
  (annulusTube_positive ht hto (corePoint_mem p.2)).1.mdifferentiableAt (by simp)

include ht hto in
/-- The normal vectors of the tube depend on the point of the surface only. -/
theorem mfderiv_annulusTube_normal (p : ↥(chartSet o P)) {w : EuclideanSpace ℝ (Fin 3)}
    (hw : w 2 = 0) :
    (mfderiv ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) (annulusTube t P) (corePoint p)
      ((w, 0) : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 4)) =
      mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 4) (fun s : ℝ => t (P p, s • !₂[w 0, w 1])) 0 (1 : ℝ) := by
  obtain ⟨a, ha⟩ := Circle.exp_surjective p.1.1
  have h1 : HasDerivAt (fun s : ℝ => !₂[0, 0, -p.1.2] + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add !₂[(0 : ℝ), 0, -p.1.2]
  have h2 := mfderiv_modelCurve (T := annulusTube t P) h1 (hasDerivAt_const (0 : ℝ) a)
    (p := corePoint p) (Prod.ext (by simp [corePoint]) ha.symm)
    (mdifferentiableAt_annulusTube ht hto p)
  have h3 : (fun s : ℝ => annulusTube t P (!₂[0, 0, -p.1.2] + s • w, Circle.exp a)) =
      fun s => t (P p, s • !₂[w 0, w 1]) := funext fun s => by
    rw [annulusTube, ha]
    congr 2
    · exact congrArg P (Prod.ext rfl (by simp [hw]))
    · ext i; fin_cases i <;> simp
  rw [h3, zero_smul] at h2
  exact h2

include ht hto in
/-- The velocity of a curve in the surface. -/
theorem mfderiv_annulusTube_curve (p : ↥(chartSet o P)) {α β : ℝ → ℝ} {a b : ℝ}
    (hα : HasDerivAt α a 0) (hβ : HasDerivAt β b 0) (hp : p.1 = (Circle.exp (α 0), β 0)) :
    (mfderiv ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) (annulusTube t P) (corePoint p)
      ((-b • EuclideanSpace.single 2 1, a • Surface.circleTangent p.1.1) :
        EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 4)) =
      mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 4) (fun s : ℝ => t (P (Circle.exp (α s), β s), 0)) 0 (1 : ℝ) := by
  have h1 : HasDerivAt (fun s : ℝ => -β s • (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)))
      (-b • EuclideanSpace.single 2 1) 0 := hβ.neg.smul_const _
  have h0 : ∀ s : ℝ, s • (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) = !₂[0, 0, s] :=
    fun s => by ext i; fin_cases i <;> simp
  have h2 := mfderiv_modelCurve (T := annulusTube t P) h1 hα
    (p := corePoint p) (Prod.ext (by rw [h0, hp]; rfl) (by rw [hp]; rfl))
    (mdifferentiableAt_annulusTube ht hto p)
  have h3 : (fun s : ℝ => annulusTube t P (-β s • EuclideanSpace.single 2 1, Circle.exp (α s))) =
      fun s => t (P (Circle.exp (α s), β s), 0) := funext fun s => by
    rw [h0]
    exact annulusTube_corePoint (Circle.exp (α s), β s)
  rw [h3] at h2
  exact h2

/-- Linear maps with a common value on multiples of two vectors. -/
private theorem eq_smul_of_smul_eq {U V W : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V]
    [Module ℝ V] [AddCommGroup W] [Module ℝ W] [TopologicalSpace U] [TopologicalSpace V]
    [TopologicalSpace W] {L L' : U × V →L[ℝ] W} {c c' a b a' b' : ℝ} {u : U} {v v' : V}
    (hc' : c' ≠ 0)
    (h : L (-(c * b) • u, (c * a) • v) = L' (-(c' * b') • u, (c' * a') • v')) :
    L' (-b' • u, a' • v') = (c'⁻¹ * c) • L (-b • u, a • v) := by
  have hs : ∀ (L : U × V →L[ℝ] W) (c a b : ℝ) (u : U) (v : V),
      L (-(c * b) • u, (c * a) • v) = c • L (-b • u, a • v) := fun L c a b u v => by
    rw [← map_smul]
    simp [smul_smul]
  rw [hs, hs] at h
  rw [mul_smul, h, inv_smul_smul₀ hc']

/-- **Frames in two charts** along the directions of curves which agree. -/
theorem isMixable_chartFrame {α β α' β' : ℝ → ℝ} {z z' : Circle} {c c' : ℝ} (hc : 0 < c)
    (hc' : 0 < c') (hα : HasDerivAt α (c * (z : ℂ).re) 0) (hβ : HasDerivAt β (c * (z : ℂ).im) 0)
    (hα' : HasDerivAt α' (c' * (z' : ℂ).re) 0) (hβ' : HasDerivAt β' (c' * (z' : ℂ).im) 0)
    {p : ↥(chartSet o P)} {p' : ↥(chartSet o P')} (hp : p.1 = (Circle.exp (α 0), β 0))
    (hp' : p'.1 = (Circle.exp (α' 0), β' 0))
    (h : ∀ᶠ s in 𝓝 0, P (Circle.exp (α s), β s) = P' (Circle.exp (α' s), β' s)) :
    IsMixable (chartFrame ht hto P (p, z)).1.1 (chartFrame ht hto P' (p', z')).1.1 := by
  have h0 : P p = P' p' := by rw [hp, hp']; exact h.self_of_nhds
  refine fun i => ⟨?_, fun hi => ?_⟩
  · exact (annulusTube_corePoint p'.1).trans ((congrArg (fun x => t (x, 0)) h0.symm).trans
      (annulusTube_corePoint p.1).symm)
  · rw [comps_chartFrame, comps_chartFrame]
    have h1 : i = 0 ∨ i = 1 ∨ i = 3 := by omega
    rcases h1 with rfl | rfl | rfl
    · refine ⟨1, one_pos, Eq.trans ?_ (one_smul ℝ _).symm⟩
      refine (mfderiv_annulusTube_normal ht hto p' (by simp)).trans (Eq.trans ?_
        (mfderiv_annulusTube_normal ht hto p (by simp)).symm)
      rw [h0]
    · refine ⟨1, one_pos, Eq.trans ?_ (one_smul ℝ _).symm⟩
      refine (mfderiv_annulusTube_normal ht hto p' (by simp)).trans (Eq.trans ?_
        (mfderiv_annulusTube_normal ht hto p (by simp)).symm)
      rw [h0]
    · have h2 := (mfderiv_annulusTube_curve ht hto p hα hβ hp).trans (Eq.trans
        (congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 4) => L 1) (EventuallyEq.mfderiv_eq
          (h.mono fun s hs => congrArg (fun x => t (x, 0)) hs)))
        (mfderiv_annulusTube_curve ht hto p' hα' hβ' hp').symm)
      exact ⟨c'⁻¹ * c, by positivity, eq_smul_of_smul_eq hc'.ne' h2⟩

end HandleCalculus.Gompf
