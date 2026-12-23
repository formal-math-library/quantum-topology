/-
The ends of the tubes of a concordance as smooth tubular neighbourhoods.
-/
import Canon.Knot.Framing
import Canon.Lemmas.Analysis.ThinTube
import Canon.Lemmas.Knot.ConcordanceComplement.Space
import Canon.Lemmas.Knot.TubeClosedCircle
import Canon.Lemmas.Knot.TubeOrientation
import Canon.Lemmas.Knot.TubePreserves

/-!
# The ends of the tubes of a concordance as tubes of the two links

The radial projection of a whole end of a tube around a cylinder is a smooth tubular
neighbourhood of the component of the link at that end. On the discs of radius one it is the end
tube, so it is zero-framed when the parallel of the end tube is null-homologous.

## Main definitions and results

* `Knot.CylinderTubes.endMap`: the radial projection of an end.
* `Knot.CylinderTubes.endLinkTube`: the tube of the link at an end.
* `Knot.CylinderTubes.isZeroFramed_endLinkTube`: its framing.
-/

open scoped Manifold ContDiff
open Set Metric Module

namespace Knot

/-- A map with nonzero frame determinant is nowhere tangent to the rays. -/
theorem eq_zero_of_frameDet_ne_zero {f : ℝ × ℂ → EuclideanSpace ℝ (Fin 4)} {x : ℝ × ℂ}
    (h : Tube.frameDet f x ≠ 0) {a : ℝ} {v : ℝ × ℂ} (he : a • f x + fderiv ℝ f x v = 0) :
    a = 0 ∧ v = 0 := by
  by_contra hne
  refine h (Matrix.exists_vecMul_eq_zero_iff.1 ⟨![a, v.1, v.2.re, v.2.im], fun hz => hne
    ⟨congrFun hz 0, Prod.ext (congrFun hz 1) (Complex.ext (congrFun hz 2) (congrFun hz 3))⟩,
    funext fun j => ?_⟩)
  have hv : v = v.1 • ((1, 0) : ℝ × ℂ) + v.2.re • ((0, 1) : ℝ × ℂ) +
      v.2.im • ((0, Complex.I) : ℝ × ℂ) := Prod.ext (by simp) (Complex.ext (by simp) (by simp))
  rw [hv, map_add, map_add, map_smul, map_smul, map_smul] at he
  have hj := congrArg (fun e : EuclideanSpace ℝ (Fin 4) => e j) he
  simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_four, add_assoc] using hj

namespace CylinderTubes

variable {m : ℕ} {p q : Fin m → ℝ → EuclideanSpace ℝ (Fin 4)} {C : ConcordanceCylinders p q}
  (T : CylinderTubes C) (i : Fin m) (u : ℝ)

/-- The radial projection of the tube around the `i`-th cylinder at the height `u`, the disc
squeezed from the plane. -/
noncomputable def endMap (x : ℝ × ℂ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨‖(T.embedding i (Circle.exp x.1, u, x.2) : EuclideanSpace ℝ (Fin 4))‖⁻¹ •
      (T.embedding i (Circle.exp x.1, u, x.2) : EuclideanSpace ℝ (Fin 4)),
    mem_sphere_zero_iff_norm.2 <| by
      rw [norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 (T.embedding i (Circle.exp x.1, u, x.2)).2)]⟩

/-- On the circles of radius one the projection is the end tube. -/
theorem endMap_circle (t : ℝ) (w : Circle) :
    T.endMap i u (t, (w : ℂ)) = T.endTube i u (torusInclusion (Circle.exp t, w)) := by
  refine Subtype.ext ?_
  simp only [endMap, endTube, embedding, coe_unitBall_circle]
  rfl

/-- The projection has period `2π`. -/
theorem endMap_periodic (t : ℝ) (w : ℂ) :
    T.endMap i u (t + 2 * Real.pi, w) = T.endMap i u (t, w) := by
  simp only [endMap, Circle.exp_add, Circle.exp_two_pi, mul_one]

/-- A point of a tube over an end is the point of the sphere far out that is its projection. -/
theorem embedding_eq_smul_endMap {s : ℝ} (hu : u = 0 ∧ s = -1 ∨ u = 1 ∧ s = 1) (t : ℝ) (w : ℂ)
    {c : ℝ} (hc : 0 ≤ s * c) :
    (T.embedding i (Circle.exp t, u + c, w) : EuclideanSpace ℝ (Fin 4)) =
      (Real.exp c * ‖(T.embedding i (Circle.exp t, u, w) : EuclideanSpace ℝ (Fin 4))‖) •
        (T.endMap i u (t, w) : EuclideanSpace ℝ (Fin 4)) := by
  have h := T.apply_add i hu (z := Circle.exp t) (mem_ball_zero_iff.1 (Homeomorph.unitBall w).2) hc
  simp only [embedding] at h ⊢
  rw [h]
  simp only [endMap, embedding]
  rw [mul_smul, smul_inv_smul₀ (norm_ne_zero_iff.2
    (T.ne_zero i _ (mem_ball_zero_iff.1 (Homeomorph.unitBall w).2)))]

/-- The projections of one end of two tubes are disjoint, and each is injective modulo the
period. -/
theorem endMap_injective {s : ℝ} (hu : u = 0 ∧ s = -1 ∨ u = 1 ∧ s = 1) {j : Fin m} {t t' : ℝ}
    {w w' : ℂ} (h : T.endMap i u (t, w) = T.endMap j u (t', w')) :
    i = j ∧ w = w' ∧ Circle.exp t = Circle.exp t' := by
  set a := ‖(T.embedding i (Circle.exp t, u, w) : EuclideanSpace ℝ (Fin 4))‖
  set b := ‖(T.embedding j (Circle.exp t', u, w') : EuclideanSpace ℝ (Fin 4))‖
  have ha : 0 < a := norm_pos_iff.2 (T.embedding i (Circle.exp t, u, w)).2
  have hb : 0 < b := norm_pos_iff.2 (T.embedding j (Circle.exp t', u, w')).2
  set c := Real.log (a / b) with hc
  have hec : Real.exp c * b = a := by
    rw [hc, Real.exp_log (div_pos ha hb), div_mul_cancel₀ _ hb.ne']
  have hec' : Real.exp (-c) * a = b := by
    rw [← hec, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hball : ∀ v : ℂ, ‖(Homeomorph.unitBall v : ℂ)‖ < 1 := fun v =>
    mem_ball_zero_iff.1 (Homeomorph.unitBall v).2
  have hinj : Function.Injective fun v : ℂ => (Homeomorph.unitBall v : ℂ) :=
    Subtype.val_injective.comp Homeomorph.unitBall.injective
  rcases le_total 0 (s * c) with hsc | hsc
  · have h1 := T.embedding_eq_smul_endMap j u hu t' w' hsc
    have h2 := T.embedding_eq_smul_endMap i u hu t w (c := 0) (by simp)
    rw [Real.exp_zero, one_mul, h] at h2
    change _ = a • _ at h2
    rw [← hec, ← h1, add_zero] at h2
    obtain ⟨e1, e2⟩ := T.injective i j _ _ (hball _) (hball _) h2
    simp only [Prod.ext_iff] at e2
    exact ⟨e1, hinj e2.2.2, e2.1⟩
  · have h1 := T.embedding_eq_smul_endMap i u hu t w (c := -c) (by linarith)
    have h2 := T.embedding_eq_smul_endMap j u hu t' w' (c := 0) (by simp)
    rw [Real.exp_zero, one_mul, ← h] at h2
    change _ = b • _ at h2
    rw [← hec', ← h1, add_zero] at h2
    obtain ⟨e1, e2⟩ := T.injective j i _ _ (hball _) (hball _) h2
    simp only [Prod.ext_iff] at e2
    exact ⟨e1.symm, hinj e2.2.2.symm, e2.1.symm⟩

/-- The projection of an end is smooth. -/
theorem contDiff_endMap (hu : u = 0 ∨ u = 1) :
    ContDiff ℝ ∞ fun x => (T.endMap i u x : EuclideanSpace ℝ (Fin 4)) := by
  have hf : ContDiff ℝ ∞ fun x : ℝ × ℂ =>
      (T.embedding i (Circle.exp x.1, u, x.2) : EuclideanSpace ℝ (Fin 4)) :=
    (T.contDiff_end i u hu).comp
      (contDiff_fst.prodMk (Homeomorph.contDiff_unitBall.comp contDiff_snd))
  exact ((hf.norm ℝ fun x => (T.embedding i (Circle.exp x.1, u, x.2)).2).inv fun x =>
    norm_ne_zero_iff.2 (T.embedding i (Circle.exp x.1, u, x.2)).2).smul hf

/-- The derivative of the projection of an end is injective. -/
theorem injective_fderiv_endMap (hu : u = 0 ∨ u = 1) (x : ℝ × ℂ) :
    Function.Injective (fderiv ℝ (fun y => (T.endMap i u y : EuclideanSpace ℝ (Fin 4))) x) := by
  let U : ℂ → ℂ := fun w => (Homeomorph.unitBall w : ℂ)
  let f : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) := fun y => T.toFun i (Circle.exp y.1, u, y.2)
  let g : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) := fun y => f (y.1, U y.2)
  have hball : ‖U x.2‖ < 1 := mem_ball_zero_iff.1 (Homeomorph.unitBall x.2).2
  have hU : Differentiable ℝ U :=
    (Homeomorph.contDiff_unitBall (n := 1)).differentiable one_ne_zero
  have hUinj : Function.Injective (fderiv ℝ U x.2) := by
    have hfun : U = OpenPartialHomeomorph.univBall (0 : ℂ) 1 := by
      funext w
      rw [OpenPartialHomeomorph.univBall, dif_pos one_pos]
      show (√(1 + ‖w‖ ^ 2))⁻¹ • w = (1 : ℝ) • ((√(1 + ‖w‖ ^ 2))⁻¹ • w) +ᵥ (0 : ℂ)
      simp
    rw [hfun]
    exact ThinTube.injective_fderiv_univBall one_pos x.2
  have hf : Differentiable ℝ f := (T.contDiff_end i u hu).differentiable (by simp)
  have hL : HasFDerivAt (fun y : ℝ × ℂ => (y.1, U y.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
        ((fderiv ℝ U x.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) x :=
    (ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.prodMk
      ((hU x.2).hasFDerivAt.comp x (ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt)
  have hg : HasFDerivAt g ((fderiv ℝ f (x.1, U x.2)).comp ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
      ((fderiv ℝ U x.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)))) x :=
    HasFDerivAt.comp (f := fun y : ℝ × ℂ => (y.1, U y.2)) x (hf (x.1, U x.2)).hasFDerivAt hL
  have hgx : g x ≠ 0 := (T.embedding i (Circle.exp x.1, u, x.2)).2
  have hn : DifferentiableAt ℝ (fun y => ‖g y‖⁻¹) x :=
    (hg.differentiableAt.norm ℝ hgx).inv (norm_ne_zero_iff.2 hgx)
  have hF : HasFDerivAt (fun y => (T.endMap i u y : EuclideanSpace ℝ (Fin 4))) _ x :=
    hn.hasFDerivAt.smul hg
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  rw [hF.fderiv] at hv
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd'] at hv
  rw [← map_smul, add_comm] at hv
  obtain ⟨-, h2⟩ := eq_zero_of_frameDet_ne_zero
    (T.frameDet_pos i u hu (x.1, U x.2) hball).ne' hv
  have hr : ‖g x‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.2 hgx)
  rw [smul_eq_zero, or_iff_right hr, Prod.ext_iff] at h2
  exact Prod.ext h2.1 (hUinj (h2.2.trans (map_zero _).symm))

/-- The projection of an end as a map into the sphere is smooth. -/
theorem contMDiff_endMap (hu : u = 0 ∨ u = 1) :
    ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (T.endMap i u) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact ContMDiff.codRestrict_sphere (contMDiff_iff_contDiff.2 (T.contDiff_endMap i u hu))
    fun x => (T.endMap i u x).2

/-- The differential of the projection of an end is injective. -/
theorem injective_mfderiv_endMap (hu : u = 0 ∨ u = 1) (x : ℝ × ℂ) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T.endMap i u) x) := by
  have hm : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T.endMap i u) x :=
    (T.contMDiff_endMap i u hu x).mdifferentiableAt (by simp)
  intro v w h
  refine T.injective_fderiv_endMap i u hu x ?_
  rw [Manifold.fderiv_coe_sphere_comp hm v, Manifold.fderiv_coe_sphere_comp hm w, h]

variable {u} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {s : ℝ}

/-- The tube of the link at an end cut out by the tubes around the cylinders. -/
noncomputable def endLinkTube (hu : u = 0 ∧ s = -1 ∨ u = 1 ∧ s = 1)
    (hL : ∀ i t, T.endMap i u (t, 0) = L i t) : Tube L where
  toFun i := T.endMap i u
  contMDiff' i := by
    have h := T.contMDiff_endMap i u (hu.imp And.left And.left)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact h
  periodic' i t w := T.endMap_periodic i u t w
  mfderiv_injective' i x := by
    have h := T.injective_mfderiv_endMap i u (hu.imp And.left And.left) x
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact h
  injective' i j a b w w' h := by
    obtain ⟨h1, h2, h3⟩ := T.endMap_injective i u hu h
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h3
    exact ⟨h1, h2, k, by linarith⟩
  core' := hL

/-- The parametrisations of the tube of an end. -/
@[simp] theorem endLinkTube_apply (hu : u = 0 ∧ s = -1 ∨ u = 1 ∧ s = 1)
    (hL : ∀ i t, T.endMap i u (t, 0) = L i t) (x : ℝ × ℂ) :
    T.endLinkTube hu hL i x = T.endMap i u x := rfl

/-- The tube of an end is zero-framed if the parallels of the end tubes are null-homologous. -/
theorem isZeroFramed_endLinkTube (hu : u = 0 ∧ s = -1 ∨ u = 1 ∧ s = 1)
    (hL : ∀ i t, T.endMap i u (t, 0) = L i t)
    (h : ∀ i, Abelianization.of ((T.isPositiveTube_endTube i hu).isTube.parallel (1, 1)) = 1) :
    (T.endLinkTube hu hL).IsZeroFramed := by
  intro i
  have key : ∀ K, (range fun t => T.endTube i u
      (Circle.exp t, ⟨0, mem_closedBall_self zero_le_one⟩)) = K →
      ∃ h' : IsTube K (T.endTube i u), Abelianization.of (h'.parallel (1, 1)) = 1 := by
    rintro _ rfl
    exact ⟨_, h i⟩
  have hK : (range fun t => T.endTube i u (Circle.exp t, ⟨0, mem_closedBall_self zero_le_one⟩)) =
      range (L i) := by
    refine congrArg range (funext fun t => ?_)
    rw [← hL i t]
    refine Subtype.ext ?_
    simp only [endMap, endTube, embedding, smul_zero, Homeomorph.coe_unitBall_apply_zero]
  obtain ⟨h', hp⟩ := key _ hK
  set T' := T.endLinkTube hu hL
  have hν : ∀ z : Circle, T.endTube i u (torusInclusion (z, 1)) = T' i (Complex.arg (z : ℂ), 1) :=
    fun z => by
      have := T.endMap_circle i u (Complex.arg (z : ℂ)) 1
      rw [Circle.exp_arg, Circle.coe_one] at this
      exact this.symm
  have hb' : h'.boundaryTorus (1, 1) = T'.framingBase i := by
    refine Subtype.ext ?_
    show T.endTube i u (torusInclusion (1, 1)) = T' i (0, 1)
    rw [hν]
    simp
  have e := FundamentalGroup.fundamentalGroupMulEquivOfPath_cast_refl hb'
    ((torusParallelLoop (1, 1)).map h'.boundaryTorus.continuous) (T'.parallelLoop i)
    fun r => Subtype.ext (by
      show T.endTube i u (torusInclusion (1 * Circle.exp (2 * Real.pi * r), 1)) =
        T' i (2 * Real.pi * r, 1)
      rw [hν, one_mul, T'.apply_arg_exp])
  show Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
    (T'.parallelLoop i))) = 1
  rw [← e, ← abelianizationCongr_of]
  exact (congrArg _ hp).trans (map_one _)

/-- The lower end as a tube of the lower link. -/
theorem endMap_zero_core (hL : ∀ i t, (L i t : EuclideanSpace ℝ (Fin 4)) = p i t) (t : ℝ) :
    T.endMap i 0 (t, 0) = L i t := by
  refine Subtype.ext ?_
  rw [hL, ← T.endTube_core_zero i t]
  simp only [endMap, endTube, embedding, smul_zero, Homeomorph.coe_unitBall_apply_zero]

/-- The upper end as a tube of the upper link. -/
theorem endMap_one_core (hL : ∀ i t, (L i t : EuclideanSpace ℝ (Fin 4)) = q i t) (t : ℝ) :
    T.endMap i 1 (t, 0) = L i t := by
  refine Subtype.ext ?_
  rw [hL, ← T.endTube_core_one i t]
  simp only [endMap, endTube, embedding, smul_zero, Homeomorph.coe_unitBall_apply_zero]

end CylinderTubes

end Knot
