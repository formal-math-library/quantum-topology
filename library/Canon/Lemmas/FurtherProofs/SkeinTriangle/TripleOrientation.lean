/-
The orientation of the branched double cover of the three changes of a crossing.
-/
import Canon.Lemmas.Manifold.CutSurgeryModel
import Canon.Lemmas.Manifold.Orientation.SphereFrame
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Orientation
import Canon.Lemmas.FurtherProofs.SkeinTriangle.ConeEquations
import Canon.Lemmas.FurtherProofs.SkeinTriangle.TripleProjection

/-!
# The orientation of the branched double cover

Off the real points the projection of the plane to the times and places of the three changes of a
crossing is a local diffeomorphism.  It carries the opposite of the complex orientation to the
standard one.  As these points are connected, it is enough to see this at one point before the
changes, where one coordinate is zero and the phases of the others differ by a quarter turn.

## Main result

* `FurtherProofs.SkeinTriangle.IsTripleCover.preservesAt_tripleProj`: the orientations.
-/

open Kirby (ProjectivePlane)
open Kirby.ProjectivePlane (pairing)
open FurtherProofs.InstantonKnot FurtherProofs.InstantonKnot.Circuit
open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter Manifold Module

noncomputable section

namespace FurtherProofs.SkeinTriangle

variable {h : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ} {τ : Fin 3 → ℝ}
  {c : PartialDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ℝ Circle ∞} {Θ : ProjectivePlane → ℝ × ProjectivePlane}
  {β : Circle × ℂ → EuclideanSpace ℝ (Fin 3)} {p : ProjectivePlane}

/-- Before the changes the levels are solid tori about the first line. -/
theorem IsClock.mem_arc_zero (hc : IsClock τ c) (h₁ : τ 2 + 1 ≤ τ 1) {t : ℝ} (ht : t ≤ τ 2) :
    c t ∈ arc 0 := by
  have h1 : (direction (-1) : ℂ) = -1 := by simpa using norm_mul_direction (-1)
  rw [hc.mem_arc_iff, tripleAxis_of_le h₁ (by linarith)]
  show (_ : ℝ) < _
  rw [Circle.coe_inv_eq_conj, h1]
  simp [coe_root]
  norm_num

namespace IsTripleCover

variable (hΘ : IsTripleCover h τ c Θ β) (hc : IsClock τ c)
include hΘ hc

/-- Before the changes the place depends only on the coordinates of the solid tori. -/
theorem tripleProj_back (h₁ : τ 2 + 1 ≤ τ 1) {t : ℝ} (ht : t ≤ τ 2) (a : Circle) (w : ℂ) :
    back 0 (c t, a, w) ∈ cutPlane ∧ tripleProj c Θ (back 0 (c t, a, w)) = (t, β (a, w)) := by
  have hz : w ≠ 0 ∨ c t ∈ arc 0 := Or.inr (hc.mem_arc_zero h₁ ht)
  have ha : angle (back 0 (c t, a, w)) = c t := angle_back hz
  have hct : c.symm (c t) = t := c.left_inv (hc.source_eq ▸ mem_univ _)
  have hT := total_pos hz
  have hp : back 0 (c t, a, w) ∈ cutPlane := by
    refine ⟨?_, ha.trans_ne (hc.target_eq.le (c.map_source (hc.source_eq ▸ mem_univ _)))⟩
    rw [imbalance_back hz]
    exact neg_ne_zero.2 (mul_ne_zero (Complex.ofReal_ne_zero.2 (by positivity)) (c t).coe_ne_zero)
  refine ⟨hp, Prod.ext ((congrArg c.symm ha).trans hct) ?_⟩
  rw [hΘ.eq_of_rest hp (Or.inl ?_), tube_back hz]
  rw [ha, hct]
  exact fun h => ht.not_gt h.1

/-- The signs of the coordinates of the place before the changes. -/
theorem exists_apply_eq (h₁ : τ 2 + 1 ≤ τ 1) (a : Circle) (w : ℂ) :
    ∃ b : Fin 3 → ℝ, (∀ k, 0 < b k) ∧ β (a, w) =
      WithLp.toLp 2 ![b 0 * (a : ℂ).re, b 1 * (a * conj w).re, b 2 * w.re] := by
  have hz : w ≠ 0 ∨ c (τ 2) ∈ arc 0 := Or.inr (hc.mem_arc_zero h₁ le_rfl)
  obtain ⟨hp, h2⟩ := hΘ.tripleProj_back hc h₁ le_rfl a w
  set z := c (τ 2)
  set p := back 0 (z, a, w)
  have hT := total_pos hz
  obtain ⟨r, hr⟩ := hΘ.exists_eq_monomial hp
  have h3 (i j) : pairing p (i, j) = coords 0 (z, a, w) i * conj (coords 0 (z, a, w) j) :=
    (congrArg (pairing · (i, j)) (back_eq (coords_two_ne_zero hz))).trans
      (pairing_mk _ (sum_norm_coords_sq hz) i j)
  have hS := sum_exp_mul_share_pos (Equiv.swap 1 2) r p
  have hl := hΘ.pos hp
  obtain ⟨h4, h5⟩ := part_pos hz
  obtain ⟨A, B, C, hA, hB, hC, h0, h1, h2'⟩ : ∃ A B C : ℝ, 0 < A ∧ 0 < B ∧ 0 < C ∧
      coords 0 (z, a, w) 0 = A * w ∧ coords 0 (z, a, w) 1 = B * a ∧
        coords 0 (z, a, w) 2 = C :=
    ⟨_, _, _, by positivity, Real.sqrt_pos.2 h4, Real.sqrt_pos.2 h5, coords_zero _, coords_one _,
      coords_two _⟩
  refine ⟨fun k => (√3)⁻¹ * (Θ p).1 * (Real.exp (r (k + 1)) * Real.exp (r (k + 2)) /
    ∑ l, Real.exp (r l) ^ 2 * share (Equiv.swap 1 2 l) p) * ![B * C, A * B, A * C] k,
    fun k => mul_pos (by positivity) (by fin_cases k <;> simp <;> positivity), ?_⟩
  refine (congrArg Prod.snd h2).symm.trans (PiLp.ext fun k => ?_)
  have h6 : (tripleProj c Θ p).2 k = (√3)⁻¹ * ((Θ p).1 * (pairing (Θ p).2 (k + 1, k + 2)).re) := rfl
  rw [h6, hr, pairing_monomial, Complex.div_ofReal_re, Complex.re_ofReal_mul, h3]
  have e0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
  have e1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
  have e2 : Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
  have e3 : (1 + 2 : Fin 3) = 0 := rfl
  have e4 : (2 + 1 : Fin 3) = 0 := rfl
  have e5 : (2 + 2 : Fin 3) = 1 := rfl
  have e6 : (1 + 1 : Fin 3) = 2 := rfl
  fin_cases k <;> simp [e0, e1, e2, e3, e4, e5, e6, h0, h1, h2']
  all_goals ring

/-- The signs of the partial derivatives at one point. -/
private theorem det_nonneg (h₁ : τ 2 + 1 ≤ τ 1) {D : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hD : HasFDerivAt (β ∘ torusWind) D (Real.pi / 2, 0)) :
    0 ≤ (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det fun j =>
      D (Manifold3.realComplexBasis j) := by
  have key (v : ℝ × ℂ) (A : Fin 3 → Set ℝ) (hA : ∀ i, IsClosed (A i))
      (hv : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ b : Fin 3 → ℝ, (∀ k, 0 < b k) → ∀ i, t⁻¹ *
        (![b 0 * (Circle.exp (Real.pi / 2 + t * v.1) : ℂ).re,
          b 1 * (Circle.exp (Real.pi / 2 + t * v.1) * conj (t * v.2)).re,
          b 2 * (t * v.2).re] i) ∈ A i) (i : Fin 3) : D v i ∈ A i := by
    have h0 : (β ∘ torusWind) (Real.pi / 2, 0) = 0 := by
      obtain ⟨b, -, hb⟩ := hΘ.exists_apply_eq hc h₁ (Circle.exp (Real.pi / 2)) 0
      refine hb.trans (PiLp.ext fun i => ?_)
      fin_cases i <;> simp
    refine apply_mem_of_hasFDerivAt hD (S := {x | x i ∈ A i}) ((hA i).preimage (by fun_prop))
      fun t ht => ?_
    obtain ⟨b, hb, hb'⟩ := hΘ.exists_apply_eq hc h₁ (Circle.exp (Real.pi / 2 + t * v.1)) (t * v.2)
    have h2 : (β ∘ torusWind) ((Real.pi / 2, 0) + t • v) = _ := Eq.trans (by simp [torusWind]) hb'
    rw [h0, h2, sub_zero]
    exact hv t ht b hb i
  have h0 := key (1, 0) ![Iic 0, {0}, {0}] (by simp [Fin.forall_fin_succ, isClosed_Iic])
    fun t ht b hb i => by
      have h1 := Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le
        (ht.2.le.trans (by linarith [Real.two_le_pi]))
      fin_cases i <;> simp
      exact mul_nonneg (inv_nonneg.2 ht.1.le) (mul_nonneg (hb 0).le h1)
  have h1 := key (0, 1) ![{0}, {0}, Ici 0] (by simp [Fin.forall_fin_succ, isClosed_Ici])
    fun t ht b hb i => by
      fin_cases i <;> simp
      exact mul_nonneg (inv_nonneg.2 ht.1.le) (mul_nonneg (hb 2).le ht.1.le)
  have h2 := key (0, Complex.I) ![{0}, Ici 0, {0}] (by simp [Fin.forall_fin_succ, isClosed_Ici])
    fun t ht b hb i => by
      fin_cases i <;> simp
      exact mul_nonneg (inv_nonneg.2 ht.1.le) (mul_nonneg (hb 1).le ht.1.le)
  rw [Basis.det_apply, Matrix.det_fin_three]
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero] at h0 h1 h2
  simp at h0 h1 h2
  simp [Basis.toMatrix_apply, Manifold3.realComplexBasis_zero, Manifold3.realComplexBasis_one,
    Manifold3.realComplexBasis_two, h0, h1, h2]
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h0.1 h2.2.1) h1.2.2

/-- The orientation of the place at one point. -/
theorem preservesAt_apply (h₁ : τ 2 + 1 ≤ τ 1)
    (hβ : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (β ∘ torusWind) (Real.pi / 2, 0))
    (h0 : ∀ v, mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (β ∘ torusWind) (Real.pi / 2, 0) v = 0 → v = 0) :
    windOrientation.PreservesAt (.euclidean 3) (β ∘ torusWind) (Real.pi / 2, 0) := by
  let b := Manifold3.realComplexBasis.reindex (finCongr Manifold3.finrank_real_prod_complex.symm)
  refine (Orientation.preservesAt_euclidean_iff_det_pos (o := windOrientation)
    (x := (Real.pi / 2, (0 : ℂ))) Manifold3.finrank_real_prod_complex b
      Manifold3.stdOrientationRealComplex_eq.symm).2 ?_
  let D : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (β ∘ torusWind) (Real.pi / 2, 0)
  have h1 := hΘ.det_nonneg hc h₁ (D := D) (by
    have h2 := hβ.differentiableAt.hasFDerivAt
    rwa [← mfderiv_eq_fderiv] at h2)
  have h2 : Function.Injective D.toLinearMap := (injective_iff_map_eq_zero _).2 h0
  let L : (ℝ × ℂ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := LinearEquiv.ofBijective D.toLinearMap
    ⟨h2, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 h2⟩
  have h3 := ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.isUnit_det
    (Manifold3.realComplexBasis.map L)).ne_zero
  have h4 (j) : b (Fin.cast Manifold3.finrank_real_prod_complex.symm j) =
    Manifold3.realComplexBasis j := Basis.reindex_apply _ _ _
  have h5 : ⇑(Manifold3.realComplexBasis.map L) = fun j => D (Manifold3.realComplexBasis j) :=
    funext fun j => Basis.map_apply _ _ _
  rw [h5] at h3
  have h6 : 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det fun j =>
      D (b (Fin.cast Manifold3.finrank_real_prod_complex.symm j)) := by
    simp only [h4]
    exact h1.lt_of_ne' h3
  exact h6

/-- Off the real points the projection is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_tripleProj (hh : IsSaddleRadius h) (h₁ : τ 2 + 1 ≤ τ 1)
    (h₀ : τ 1 + 1 ≤ τ 0) (hp : p ∈ cutPlane) (hp' : conjugate p ≠ p) :
    IsLocalDiffeomorphAt (𝓡 4) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (tripleProj c Θ) p := by
  have h1 : IsLocalDiffeomorphAt (𝓡 4) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) ∞ (tripleProj c Θ) p := by
    refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
      ?_ ?_
    · filter_upwards [isOpen_cutPlane.mem_nhds hp] with q hq using hΘ.contMDiffAt_tripleProj hc hq
    · let L : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) :=
        (mfderiv (𝓡 4) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (tripleProj c Θ) p).toLinearMap
      have h2 : Function.Injective L := (injective_iff_map_eq_zero L).2 fun v hv => by
        obtain ⟨h3, h4⟩ := hΘ.mfderiv_eq_zero_of_tripleProj hc hh h₁ h₀ hp (v := v) hv
        refine hΘ.eq_zero v hp h3 ?_
        have h5 := isLocalDiffeomorphAt_coneMap (hΘ.pos hp) ((hΘ.conjugate_snd_eq_iff hp).not.2 hp')
        exact (h5.mfderivToContinuousLinearEquiv (by simp)).injective (h4.trans (map_zero _).symm)
      have h3 : Function.Surjective L :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 h2
      exact ⟨h2, h3⟩
  rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]

/-- The orientation at one point. -/
private theorem exists_preservesAt (hh : IsSaddleRadius h) (h₁ : τ 2 + 1 ≤ τ 1)
    (h₀ : τ 1 + 1 ≤ τ 0) (ho : Manifold3.realLine.Preserves Surface.circleOrientation c) :
    ∃ p ∈ cutPlane, conjugate p ≠ p ∧ (-Kirby.ProjectivePlane.orientation).PreservesAt
      (Manifold3.realLine.prod (.euclidean 3)) (tripleProj c Θ) p := by
  obtain ⟨s, hs⟩ := Circle.exp_surjective (c (τ 2 - 1))
  have hcc (t : ℝ) : c.symm (c t) = t := c.left_inv (hc.source_eq ▸ mem_univ _)
  have hs' : Circle.exp s ∈ arc 0 := hs ▸ hc.mem_arc_zero h₁ (by linarith)
  have hst : Circle.exp s ∈ c.target := hs ▸ c.map_source (hc.source_eq ▸ mem_univ _)
  set q : ℝ × (ℝ × ℂ) := (s, (Real.pi / 2, 0))
  have hw : wrap q = back 0 (c (τ 2 - 1), Circle.exp (Real.pi / 2), 0) := by
    rw [← hs]
    exact chart_symm_eq ((chart_target 0).ge (Or.inr hs'))
  have hp : wrap q ∈ cutPlane := hw ▸ (hΘ.tripleProj_back hc h₁ (by linarith) _ 0).1
  have hp' : conjugate (wrap q) ≠ wrap q := fun h1 => by
    have hq : wrap q ∈ (chart 0).source := (chart 0).map_target ((chart_target 0).ge (Or.inr hs'))
    have h2 := ((conjugate_eq_iff hq).1 h1).1
    rw [hw, tube_back (Or.inr (hs ▸ hs'))] at h2
    have h3 := congrArg (fun z : Circle => (z : ℂ).im) h2
    simp at h3
    norm_num at h3
  have hl := hΘ.isLocalDiffeomorphAt_tripleProj hc hh h₁ h₀ hp hp'
  have hwl := isLocalDiffeomorphAt_wrap (q := q) (Or.inr hs')
  -- in the coordinates of the solid tori the projection is a product
  have hcs : ContinuousAt (fun q : ℝ × (ℝ × ℂ) => c.symm (Circle.exp q.1)) q :=
    ContinuousAt.comp (f := fun q : ℝ × (ℝ × ℂ) => Circle.exp q.1)
      (c.contMDiffOn_invFun.continuousOn.continuousAt (c.open_target.mem_nhds hst))
        (Circle.exp.continuous.comp continuous_fst).continuousAt
  have hF : tripleProj c Θ ∘ wrap =ᶠ[𝓝 q] Prod.map (c.symm ∘ Circle.exp) (β ∘ torusWind) := by
    filter_upwards [((c.open_target.preimage Circle.exp.continuous).preimage
      continuous_fst).mem_nhds hst, hcs.eventually (gt_mem_nhds (show
        c.symm (Circle.exp s) < τ 2 by rw [hs, hcc]; linarith))] with q' h2 h3
    have h4 : c (c.symm (Circle.exp q'.1)) = Circle.exp q'.1 := c.right_inv h2
    have h5 := hΘ.tripleProj_back hc h₁ h3.le (Circle.exp q'.2.1) q'.2.2
    rw [h4] at h5
    refine (congrArg (tripleProj c Θ) (chart_symm_eq ((chart_target 0).ge (Or.inr ?_)))).trans h5.2
    exact (congrArg (· ∈ arc 0) h4).mp (hc.mem_arc_zero h₁ h3.le)
  have hFl := (hwl.comp _ _ hl).congr_of_eventuallyEq hF.symm
  have hdc : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℝ) c.symm (Circle.exp s) :=
    (c.contMDiffOn_invFun.contMDiffAt (c.open_target.mem_nhds hst)).mdifferentiableAt (by simp)
  have hde : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp s :=
    isLocalDiffeomorph_circleExp.contMDiff.mdifferentiableAt (n := ∞) (by simp)
  have hd := hdc.comp s hde
  have hdβ : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (β ∘ torusWind) (Real.pi / 2, 0) :=
    (contMDiffAt_snd.comp (Real.pi / 2, (0 : ℂ)) (ContMDiffAt.comp (f := fun y => (s, y)) _
      hFl.contMDiffAt (contMDiffAt_const.prodMk contMDiffAt_id))).mdifferentiableAt (by simp)
  refine ⟨wrap q, hp, hp', (preservesAt_wrap (Or.inr hs')).of_comp_right
    ((Orientation.PreservesAt.prodMap (p := q) ?_ ?_ hd hdβ).congr_of_eventuallyEq hF.symm)
      (hl.contMDiffAt.mdifferentiableAt (by simp)) (hwl.contMDiffAt.mdifferentiableAt (by simp))⟩
  · refine Orientation.PreservesAt.comp ?_ (Surface.preserves_circleExp s) hdc hde
    rw [hs]
    refine (ho (τ 2 - 1)).of_comp_right ((Manifold3.realLine.preservesAt_id _).congr_of_eventuallyEq
      (Eventually.of_forall fun t => (hcc t).symm)) (hs ▸ hdc) ?_
    exact (c.contMDiffOn_toFun.contMDiffAt (c.open_source.mem_nhds
      (hc.source_eq ▸ mem_univ _))).mdifferentiableAt (by simp)
  · refine hΘ.preservesAt_apply hc h₁ hdβ fun v hv => ?_
    have h1 : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3))
        (Prod.map (c.symm ∘ Circle.exp) (β ∘ torusWind)) q (0, v) = 0 := by
      rw [mfderiv_prodMap hd hdβ]
      exact Prod.ext (map_zero (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (c.symm ∘ Circle.exp) s)) hv
    exact congrArg Prod.snd ((hFl.mfderivToContinuousLinearEquiv (by simp)).injective
      (h1.trans (map_zero _).symm))

/-- **The projection keeps the orientations.** -/
theorem preservesAt_tripleProj (hh : IsSaddleRadius h) (h₁ : τ 2 + 1 ≤ τ 1) (h₀ : τ 1 + 1 ≤ τ 0)
    (ho : Manifold3.realLine.Preserves Surface.circleOrientation c) (hp : p ∈ cutPlane)
    (hp' : conjugate p ≠ p) : (-Kirby.ProjectivePlane.orientation).PreservesAt
      (Manifold3.realLine.prod (.euclidean 3)) (tripleProj c Θ) p := by
  obtain ⟨q, hq, hq', h1⟩ := hΘ.exists_preservesAt hc hh h₁ h₀ ho
  exact h1.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) isPreconnected_cutPlane
    (fun x hx => hΘ.isLocalDiffeomorphAt_tripleProj hc hh h₁ h₀ hx.1 hx.2) ⟨hq, hq'⟩ ⟨hp, hp'⟩

end IsTripleCover

end FurtherProofs.SkeinTriangle
