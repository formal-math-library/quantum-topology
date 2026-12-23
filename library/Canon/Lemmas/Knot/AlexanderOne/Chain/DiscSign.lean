/-
The sign of a crossing of a disc with a chain, read in the ball.
-/
import Canon.Lemmas.Knot.AlexanderOne.Chain.DiscChain
import Canon.Lemmas.Knot.AlexanderOne.Chain.Pushoff
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Signs of the common points of discs and chains

The sign of an intersection of a map of the plane with a map of the sphere is the sign of the
determinant of the partial derivatives in radius and angle and in angle and height.  Where the
movie of a disc crosses a branch of a chain this makes the sign minus the fixed sign times the
branch sign times the sign of the crossing.

## Main results

* `Knot.AlexanderOne.Chain.intersectionSign_polar_sphereAngle`
* `Knot.AlexanderOne.Chain.DiscMovie.intersectionSign_crossing_chain`
-/

open scoped Manifold ContDiff Topology
open Set Real Function Filter Metric Module

noncomputable section

namespace Knot.AlexanderOne.Chain

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- A curve in the plane is differentiated entry by entry. -/
theorem hasDerivAt_vec2 {f g : ℝ → ℝ} {a b x : ℝ} (hf : HasDerivAt f a x)
    (hg : HasDerivAt g b x) :
    HasDerivAt (fun u => (!₂[f u, g u] : EuclideanSpace ℝ (Fin 2))) !₂[a, b] x :=
  (PiLp.hasFDerivAt_toLp (E := fun _ : Fin 2 => ℝ) (𝕜 := ℝ) 2
      ![f x, g x]).comp_hasDerivAt (f := fun u => ![f u, g u]) x
    (hasDerivAt_pi.2 fun i => by fin_cases i <;> assumption)

/-- Exchanging the first two columns changes the sign. -/
theorem det_swap (a b c d : EuclideanSpace ℝ (Fin 4)) :
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det ![b, a, c, d] =
      -(EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det ![a, b, c, d] := by
  rw [← AlternatingMap.map_swap _ ![a, b, c, d] (show (0 : Fin 4) ≠ 1 by decide)]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- **The sign of an intersection point of the plane and a sphere**: the sign of the determinant
of the partial derivatives in radius and angle, and in angle and height. -/
theorem intersectionSign_polar_sphereAngle
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4)}
    {F' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4)} {R s z' t' : ℝ}
    (hR : 0 < R) (hz' : |z'| < 1) (a' : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (ha' : (a' : EuclideanSpace ℝ (Fin 3)) = sphereAngle z' t')
    (hF : DifferentiableAt ℝ F (polarPoint R s))
    (hF' : DifferentiableAt ℝ F' (sphereAngle z' t'))
    (h : F (polarPoint R s) = F' (sphereAngle z' t')) :
    Manifold.intersectionSign (Manifold.Orientation.euclidean 2) (Manifold.sphereOrientation 2)
        (Manifold.Orientation.euclidean 4) F (fun p => F' p) (polarPoint R s) a' =
      SignType.sign ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
        ![deriv (fun r => F (polarPoint r s)) R, deriv (fun u => F (polarPoint R u)) s,
          deriv (fun u => F' (sphereAngle z' u)) t',
          deriv (fun u => F' (sphereAngle u t')) z']) := by
  set e₀ := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis with he₀
  set w : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![!₂[cos s, sin s], !₂[R * -sin s, R * cos s]] with hw
  have hdet : e₀.det w = R := by
    rw [Basis.det_apply, Matrix.det_fin_two]
    simp [Basis.toMatrix_apply, hw, he₀]
    linear_combination R * cos_sq_add_sin_sq s
  have hbas := (Basis.is_basis_iff_det e₀).2 (isUnit_iff_ne_zero.2 (hdet ▸ hR.ne'))
  let c : Fin 2 ≃ Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))) :=
    finCongr finrank_euclideanSpace_fin.symm
  let bP := Basis.mk hbas.1 hbas.2.ge
  let b₀ : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    bP.reindex c
  have hb₀ : b₀.orientation =
      (Manifold.Orientation.euclidean 2).toFun (polarPoint R s) := by
    have he : bP.orientation = e₀.orientation := by
      rw [eq_comm, Basis.orientation_eq_iff_det_pos, show ⇑bP = w from Basis.coe_mk _ _,
        hdet]
      exact hR
    show (bP.reindex c).orientation = _root_.Orientation.reindex ℝ _ c e₀.orientation
    rw [← he, Basis.orientation_reindex]
  obtain ⟨b', hb', hbv'⟩ := exists_sphereAngle_basis hz' t' a' ha'
  let b₀' : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (EuclideanSpace ℝ (Fin 2)) := b'
  have hplane : ∀ j : Fin 2, (mfderiv (𝓡 2) (𝓡 4) F (polarPoint R s) (b₀ (c j)) :
      EuclideanSpace ℝ (Fin 4)) =
        ![deriv (fun r => F (polarPoint r s)) R, deriv (fun u => F (polarPoint R u)) s] j := by
    intro j
    rw [mfderiv_eq_fderiv]
    show fderiv ℝ F (polarPoint R s) (b₀ (c j)) = _
    rw [show b₀ (c j) = w j by
      simp [b₀, Basis.reindex_apply, bP]]
    fin_cases j
    · refine (hF.hasFDerivAt.comp_hasDerivAt (f := fun r => polarPoint r s) R ?_).deriv.symm
      simpa [hw, polarPoint] using hasDerivAt_vec2 ((hasDerivAt_id R).mul_const (cos s))
        ((hasDerivAt_id R).mul_const (sin s))
    · refine (hF.hasFDerivAt.comp_hasDerivAt (f := fun u => polarPoint R u) s ?_).deriv.symm
      simpa [hw, polarPoint] using hasDerivAt_vec2 ((hasDerivAt_cos s).const_mul R)
        ((hasDerivAt_sin s).const_mul R)
  have hsphere : ∀ j : Fin 2, (mfderiv (𝓡 2) (𝓡 4)
      (fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => F' p) a' (b' (c j)) :
      EuclideanSpace ℝ (Fin 4)) =
        ![deriv (fun u => F' (sphereAngle z' u)) t',
          deriv (fun u => F' (sphereAngle u t')) z'] j := by
    intro j
    have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 3)
    have hd := hF'.hasFDerivAt
    have hd0 := hd
    rw [← ha'] at hd
    have h1 := congrArg (fun L => L (b' (c j))) (mfderiv_comp a' (I' := 𝓡 3) (g := F')
      hd.hasMFDerivAt.mdifferentiableAt
      ((contMDiff_coe_sphere (m := 1) a').mdifferentiableAt one_ne_zero))
    rw [mfderiv_eq_fderiv] at h1
    refine h1.trans ?_
    show fderiv ℝ F' a' (mvfderiv (𝓡 2) (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
      EuclideanSpace ℝ (Fin 3)) a' (b' (c j))) = _
    rw [hbv' j, ha']
    fin_cases j
    · exact (hd0.comp_hasDerivAt t'
        (hasDerivAt_sphereAngle_angle z' t').differentiableAt.hasDerivAt).deriv.symm
    · exact (hd0.comp_hasDerivAt (f := fun u => sphereAngle u t') z'
        (hasDerivAt_sphereAngle_height hz' t').differentiableAt.hasDerivAt).deriv.symm
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) = 4 := by simp
  refine (Manifold.intersectionSign_euclidean_eq_sign_det hdim b₀ b₀' hb₀ hb'
    (by rw [ha']; exact h)).trans ?_
  congr 1
  congr 1
  congr 1
  funext i
  obtain ⟨j, rfl⟩ := (finSumFinEquiv (m := 2) (n := 2)).surjective i
  have hσ : (_root_.Orientation.finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2))).symm (Fin.cast hdim.symm (finSumFinEquiv j)) = j.map c c := by
    rw [Equiv.symm_apply_eq]
    rcases j with j | j <;> ext <;>
      simp [c, _root_.Orientation.finSumFinrankEquiv, finSumFinEquiv]
  rw [Basis.reindex_apply, hσ]
  rcases j with j | j
  · simp only [Sum.map_inl, Manifold.sumDeriv, Basis.prod_apply, Sum.elim_inl,
      Function.comp_apply, LinearMap.inl_apply]
    refine Eq.trans ?_ ((hplane j).trans ?_)
    · erw [LinearMap.coprod_apply, map_zero, add_zero]
      rfl
    · fin_cases j <;> rfl
  · simp only [Sum.map_inr, Manifold.sumDeriv, Basis.prod_apply, Sum.elim_inr,
      Function.comp_apply, LinearMap.inr_apply]
    refine Eq.trans ?_ ((hsphere j).trans ?_)
    · erw [LinearMap.coprod_apply, map_zero, zero_add]
      rfl
    · fin_cases j <;> rfl

/-- The unit ball chart squeezes the rays. -/
theorem univUnitBall_polarPoint (y s : ℝ) :
    OpenPartialHomeomorph.univUnitBall (polarPoint y s) = polarPoint (y / √(1 + y ^ 2)) s := by
  have hn : ‖polarPoint y s‖ ^ 2 = y ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [polarPoint, mul_pow, sq_abs]
    linear_combination y ^ 2 * cos_sq_add_sin_sq s
  rw [OpenPartialHomeomorph.univUnitBall_apply, hn]
  ext i
  fin_cases i <;> simp [polarPoint] <;> ring

/-- The squeeze of the rays grows. -/
theorem exists_deriv_squeeze (y : ℝ) :
    ∃ d : ℝ, 0 < d ∧ HasDerivAt (fun u : ℝ => u / √(1 + u ^ 2)) d y := by
  have hp : (0 : ℝ) < 1 + y ^ 2 := by positivity
  have hs := sqrt_pos.2 hp
  refine ⟨1 / (√(1 + y ^ 2) * (1 + y ^ 2)), by positivity,
    ((hasDerivAt_id y).div (((hasDerivAt_pow 2 y).const_add 1).sqrt hp.ne') hs.ne').congr_deriv ?_⟩
  simp only [id, one_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  rw [sq_sqrt hp.le]
  ring

namespace DiscMovie

variable {D : DiscMovie} {S : ChainSystem}

/-- **The sign at a crossing** of the movie of a disc with a branch. -/
theorem intersectionSign_crossing_chain (hS : D.FitsSystem S) {B : S.Branch}
    (hb : (S.owner B).slope < (S.owner B).base) {x : ℝ × ℝ × ℝ}
    (hx : x ∈ crossings D.movie (S.movie B) (-1 / 2) 0)
    (hdet : crossingDet D.movie (S.movie B) x ≠ 0)
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4)}
    (hloc : φ =ᶠ[𝓝 (polarPoint (1 + D.slope * x.1) x.2.1)] fun p => depthPoint (D.map (p, 0))) :
    ∃ y : EuclideanSpace ℝ (Fin 2),
      OpenPartialHomeomorph.univUnitBall y = polarPoint (1 + D.slope * x.1) x.2.1 ∧
      Manifold.intersectionSign (Manifold.Orientation.euclidean 2) (Manifold.sphereOrientation 2)
          (Manifold.Orientation.euclidean 4) (fun q => φ (OpenPartialHomeomorph.univUnitBall q))
          (fun u => (S.owner B).depthMap (u, 0)) y (S.branchPoint B x.1 x.2.2) =
        depthSign * -(S.branchSign B * crossingSign D.movie (S.movie B) x) := by
  obtain ⟨hm, hmap⟩ := map_eq_point_of_crossing hS hx
  obtain ⟨⟨c, s, t⟩, rfl⟩ : ∃ x', x = x' := ⟨x, rfl⟩
  obtain ⟨hc, -, -, he⟩ := hx
  simp only at hm hmap hc he hloc ⊢
  have hA := D.slope_pos
  have habs : |c| ≤ 3 / 4 := abs_le.2 ⟨by linarith [hc.1], by linarith [hc.2]⟩
  set r := 1 + D.slope * c with hr_def
  have hr : 1 - 7 / 16 * D.slope < r := by nlinarith [hm.1]
  have hr0 : 0 < r := by linarith [D.slope_lt_one]
  have hr1 : r < 1 := by nlinarith [hm.2]
  have htime : D.time r = c := by
    rw [time, hr_def, add_sub_cancel_left, mul_div_cancel_left₀ _ hA.ne']
  -- the radius before the squeeze
  have h1r : 0 < 1 - r ^ 2 := by nlinarith
  set R := r / √(1 - r ^ 2) with hR_def
  have hR : 0 < R := div_pos hr0 (sqrt_pos.2 h1r)
  have hRr : R / √(1 + R ^ 2) = r := by
    have e : 1 + R ^ 2 = (1 - r ^ 2)⁻¹ := by
      rw [hR_def, div_pow, sq_sqrt h1r.le]
      field_simp
      ring
    rw [e, sqrt_inv, hR_def, div_inv_eq_mul, div_mul_cancel₀ _ (sqrt_pos.2 h1r).ne']
  refine ⟨polarPoint R s, by rw [univUnitBall_polarPoint, hRr], ?_⟩
  have hub : ContDiff ℝ ∞
      (OpenPartialHomeomorph.univUnitBall : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :=
    OpenPartialHomeomorph.contDiff_univUnitBall
  set F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4) :=
    fun q => flatten (D.map (OpenPartialHomeomorph.univUnitBall q, 0)) with hF_def
  have hF : ContDiff ℝ ∞ F :=
    flatten.contDiff.comp (D.contDiff_map.comp (hub.prodMk contDiff_const))
  set F' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4) :=
    fun p => flatten ((S.owner B).stripMap B.1.2 (p, 0)) with hF'_def
  obtain ⟨hy, hl⟩ := (S.eventually_valid B habs t).self_of_nhds
  simp only at hy hl
  set z := S.branchCoord B c
  have hsph : S.branchPoint B c t = spherePoint (z, t) := (S.spherePoint_branchCoord B c t).symm
  have hz2 : (spherePoint (z, t) : EuclideanSpace ℝ (Fin 3)) 2 = z := by
    rw [coe_spherePoint (y := (z, t)) hy.le]; simp [sphereAngle]
  have hne := (S.owner B).planePart_ne_zero (p := B.1.2)
    (norm_eq_of_mem_sphere (spherePoint (z, t)))
    (by rw [hz2]; exact hl)
  rw [coe_spherePoint (y := (z, t)) hy.le] at hne
  have hF' : DifferentiableAt ℝ F' (sphereAngle z t) :=
    flatten.differentiableAt.comp _ ((((S.owner B).contDiffAt_stripMap B.1.2 hne 0).comp
      (f := fun p : EuclideanSpace ℝ (Fin 3) => (p, (0 : EuclideanSpace ℝ (Fin 2)))) _
        (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp))
  -- both maps near the common point
  have heq : (fun q => φ (OpenPartialHomeomorph.univUnitBall q)) =ᶠ[𝓝 (polarPoint R s)]
      depthChange ∘ F := by
    filter_upwards [(hub.continuous.tendsto' (polarPoint R s) (polarPoint r s)
      (by rw [univUnitBall_polarPoint, hRr])).eventually hloc] with q hq
    rw [hq]
    simp [F, depthChange]
  have heq' : (fun u => (S.owner B).depthMap (u, 0)) =ᶠ[𝓝 (S.branchPoint B c t)]
      depthChange ∘ fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => F' u := by
    rw [hsph]
    filter_upwards [(((continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ)
      (2 : Fin 3)).continuous.comp continuous_subtype_val)).add continuous_const).sub
        continuous_const).abs.continuousAt.eventually_lt continuousAt_const
      (show |(S.owner B).level ((spherePoint (z, t) : EuclideanSpace ℝ (Fin 3)) 2) -
        2 * (B.1.2 : ℝ)| < 1 by rw [hz2]; exact hl)] with u hu
    simp only [MovieChain.depthMap, depthChange, Function.comp_apply, F',
      ContinuousLinearEquiv.symm_apply_apply]
    rw [(S.owner B).point_eq_stripMap (x := (u, 0)) hu]
  have hpt : F' (sphereAngle z t) = flatten ((S.owner B).point (S.branchPoint B c t, 0)) := by
    rw [hsph, (S.owner B).point_eq_stripMap (x := (spherePoint (z, t), 0))
      (by rw [hz2]; exact hl), coe_spherePoint (y := (z, t)) hy.le]
  have hFeq : F (polarPoint R s) = F' (sphereAngle z t) := by
    rw [hpt, ← hmap]
    simp only [F, univUnitBall_polarPoint, hRr]
  have hpos : 0 < (flatten.symm (F (polarPoint R s))).2 := by
    simp only [F, ContinuousLinearEquiv.symm_apply_apply, univUnitBall_polarPoint, hRr, hmap]
    exact (S.owner B).point_zero_snd_pos hb _
  have ha' : (S.branchPoint B c t : EuclideanSpace ℝ (Fin 3)) = sphereAngle z t := rfl
  refine (Manifold.intersectionSign_congr_of_eventuallyEq₂ heq heq').trans ?_
  refine (Manifold.intersectionSign_comp_euclidean (by simp) (h := depthChange) (f := F)
    (g := fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => F' u)
    (contDiff_depthChange.differentiable (by simp) _)
    (fun _ => by rw [ha']; exact hFeq)
    (hF.differentiable (by simp) _).hasFDerivAt.hasMFDerivAt.mdifferentiableAt ?_).trans ?_
  · rw [← ha'] at hF'
    exact hF'.hasFDerivAt.hasMFDerivAt.mdifferentiableAt.comp _
      ((contMDiff_coe_sphere (m := 1) _).mdifferentiableAt one_ne_zero)
  rw [sign_det_fderiv_depthChange hpos,
    intersectionSign_polar_sphereAngle hR hy (S.branchPoint B c t) ha'
      (hF.differentiable (by simp) _) hF' hFeq]
  congr 1
  -- the four derivatives
  obtain ⟨d, hd, hsq⟩ := exists_deriv_squeeze R
  have hM := D.contDiff_movie
  have hFt : deriv (fun u => F (polarPoint R u)) s = flatten (deriv (D.movie c) s, 0) := by
    refine HasDerivAt.deriv ?_
    have h1 : HasDerivAt (fun u => (D.movie c u, D.base + D.slope * c))
        (deriv (D.movie c) s, (0 : ℝ)) s :=
      ((hM.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
        s).hasDerivAt.prodMk (hasDerivAt_const s _)
    refine (flatten.hasFDerivAt.comp_hasDerivAt s h1).congr_of_eventuallyEq ?_
    filter_upwards with u
    simp only [F, Function.comp_apply, univUnitBall_polarPoint, hRr, D.map_polarPoint hr.le, htime]
  have hFr : deriv (fun y => F (polarPoint y s)) R =
      flatten ((d / D.slope) • deriv (fun u => D.movie u s) c, d / D.slope * D.slope) := by
    refine HasDerivAt.deriv ?_
    have ht' : HasDerivAt (fun y => D.time (y / √(1 + y ^ 2))) (d / D.slope) R := by
      show HasDerivAt (fun y => (y / √(1 + y ^ 2) - 1) / D.slope) _ R
      exact (hsq.sub_const 1).div_const D.slope
    have h1 : HasDerivAt (fun y => D.movie (D.time (y / √(1 + y ^ 2))) s)
        ((d / D.slope) • deriv (fun u => D.movie u s) c) R :=
      HasDerivAt.scomp (g₁ := fun u => D.movie u s) R (by
        rw [hRr, htime]
        exact ((hM.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)
          c).hasDerivAt) ht'
    have h2 : HasDerivAt (fun y => D.base + D.slope * D.time (y / √(1 + y ^ 2)))
        (d / D.slope * D.slope) R :=
      ((ht'.const_mul D.slope).const_add D.base).congr_deriv (mul_comm _ _)
    refine (flatten.hasFDerivAt.comp_hasDerivAt R (h1.prodMk h2)).congr_of_eventuallyEq ?_
    filter_upwards [(hsq.continuousAt.eventually
      (Ioi_mem_nhds (show 1 - 7 / 16 * D.slope < R / √(1 + R ^ 2) by rw [hRr]; exact hr)))]
      with y hy
    simp only [F, Function.comp_apply, univUnitBall_polarPoint, D.map_polarPoint (le_of_lt hy)]
  have hD := ((((S.owner B).contDiffAt_stripAngle B.1.2 0 (y := (z, t)) hy).comp
    (f := fun y : ℝ × ℝ => ((0 : EuclideanSpace ℝ (Fin 2)), y)) (z, t)
    (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨hBt, hBz⟩ := S.fderiv_branchStrip B hc t
  have hFt' : deriv (fun u => F' (sphereAngle z u)) t = flatten (deriv (S.movie B c) t, 0) :=
    ((hD.comp_hasDerivAt (f := fun u : ℝ => (z, u)) t
      ((hasDerivAt_const t _).prodMk (hasDerivAt_id t))).deriv).trans hBt
  have hFz' : deriv (fun u => F' (sphereAngle u t)) z = _ :=
    ((hD.comp_hasDerivAt (f := fun u : ℝ => (u, t)) z
      ((hasDerivAt_id z).prodMk (hasDerivAt_const z _))).deriv).trans hBz
  rw [hFr, hFt, hFt', hFz', det_swap, hS.slope_eq B.1.1, det_flatten]
  -- the signs
  obtain ⟨ρ, hρ, hρe⟩ : ∃ ρ : ℝ, 0 < ρ ∧
      levelSpeed ((S.owner B).level z) = -(S.branchSign B : ℝ) * ρ := by
    refine ⟨sin (π * timeOffset c) * π, mul_pos (sin_pos_of_pos_of_lt_pi
      (mul_pos pi_pos (timeOffset_pos habs)) (by nlinarith [timeOffset_lt_one habs, pi_pos]))
        pi_pos, ?_⟩
    rw [levelSpeed, S.level_branchCoord, show π * (2 * (B.1.2 : ℝ) + branchOffset B.2 c) =
      π * branchOffset B.2 c + (B.1.2 : ℕ) * (2 * π) by ring, sin_add_nat_mul_two_pi]
    cases hC : B.2 <;> simp [branchOffset, ChainSystem.branchSign, hC]
  rw [hρe]
  set K := d / D.slope * (((S.owner B).pieces + 1 / 4 : ℝ) * ρ) * D.slope with hK
  have hKpos : 0 < K := by positivity
  have e : -(-(d / D.slope * (((S.owner B).pieces + 1 / 4) * (-(S.branchSign B : ℝ) * ρ)) *
      D.slope) * tripleProduct (deriv (D.movie c) s) (deriv (S.movie B c) t)
        (deriv (fun u => D.movie u s) c - deriv (fun u => S.movie B u t) c)) =
      K * (-(S.branchSign B : ℝ) * crossingDet D.movie (S.movie B) (c, s, t)) := by
    rw [hK, crossingDet]
    ring
  rw [e]
  have hbs : S.branchSign B = 1 ∨ S.branchSign B = -1 := by
    unfold ChainSystem.branchSign; split_ifs <;> simp
  rcases hbs with h1 | h1 <;> rcases lt_or_gt_of_ne hdet with h3 | h3 <;>
    simp [h1, crossingSign, h3, not_lt.2 h3.le, hKpos, mul_neg_iff]

end DiscMovie

end Knot.AlexanderOne.Chain
