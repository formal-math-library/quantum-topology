import Canon.Lemmas.FurtherTheory.PositiveCharts
import Canon.Lemmas.Teichmuller.Penner.CuspLift

/-!
# Coverings of one point of the Teichmüller space

Two coverings of hyperbolic metrics of finite area that give the same point of the Teichmüller space
and preserve orientation differ by a matrix of `SL(2, ℝ)` and a homeomorphism of the surface that is
isotopic to the identity.

## Main results

* `FurtherNotions.WeilPetersson.exists_lift_isOrientationPreservingAt`: homeomorphisms isotopic to the
  identity preserve orientation.
* `FurtherNotions.WeilPetersson.exists_smul_of_mk_eq_mk`: the comparison of two coverings.
-/

open UpperHalfPlane Topology Filter Set
open scoped MatrixGroups

namespace FurtherNotions.WeilPetersson

open Teichmuller FurtherTheory

variable {S : Type*} [TopologicalSpace S] {Δ : Subgroup SL(2, ℝ)} {p q : ℍ → S}

/-- A homeomorphism isotopic to the identity has a lift to the hyperbolic plane that preserves
orientation. -/
theorem exists_lift_isOrientationPreservingAt (hu : IsUniformization Δ p) {h : S ≃ₜ S}
    (hh : h.IsotopicB (Homeomorph.refl S)) :
    ∃ F : C(ℍ, ℍ), (∀ z, p (F z) = h (p z)) ∧
      ∀ z : ℍ, IsOrientationPreservingAt (fun w => (F (ofComplex w) : ℂ)) z := by
  obtain ⟨f, hfc, hf0, hf1⟩ := exists_family_of_isotopicB hh
  have cov : IsCoveringMap p := isCoveringMap_of_orbits Δ p hu.2.1 hu.2.2.1 hu.2.2.2
  let ρ : C(unitInterval × ℍ, S) := ⟨fun x => f x.1 (p x.2),
    hfc.comp (continuous_fst.prodMk (hu.2.1.continuous.comp continuous_snd))⟩
  have hρ0 : ∀ u, ρ (0, u) = p (ContinuousMap.id ℍ u) := fun u => hf0 (p u)
  set H := cov.liftHomotopy ρ (ContinuousMap.id ℍ) hρ0
  have hlift : ∀ t u, p (H (t, u)) = f t (p u) :=
    fun t u => congrFun (cov.liftHomotopy_lifts _ _ hρ0) (t, u)
  have hH0 : ∀ u, H (0, u) = u := fun u => cov.liftHomotopy_zero _ _ hρ0 u
  have hcomm {γ : SL(2, ℝ)} (hγ : γ ∈ Δ) : (fun x => H (x.1, γ • x.2)) = fun x => γ • H x := by
    refine cov.eq_of_comp_eq
      (H.continuous.comp (continuous_fst.prodMk ((continuous_const_smul γ).comp continuous_snd)))
      ((continuous_const_smul γ).comp H.continuous) (funext fun x => ?_) (0, I) ?_
    · simp only [Function.comp_apply]
      rw [hlift, hu.apply_smul hγ, hu.apply_smul hγ, ← hlift]
    · rw [hH0, hH0]
  have hinj (t : unitInterval) {u v : ℍ} (huv : H (t, u) = H (t, v)) : u = v := by
    obtain ⟨γ, hγ, rfl⟩ := (hu.2.2.2 u v).1 ((f t).injective (by rw [← hlift, ← hlift, huv]))
    exact (hu.smul_eq_of_fix hγ ((congrFun (hcomm hγ) (t, u)).symm.trans huv.symm) u).symm
  refine ⟨H.comp ((ContinuousMap.const ℍ 1).prodMk (ContinuousMap.id ℍ)),
    fun u => (hlift 1 u).trans (hf1 _), fun z => ?_⟩
  -- the lifted family joins the lift to the identity through injective maps
  let τ : ℝ → unitInterval := fun t => unitInterval.symm (projIcc 0 1 zero_le_one t)
  have hτ : Continuous τ := unitInterval.continuous_symm.comp continuous_projIcc
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_upperHalfPlaneSet (z : ℂ) z.im_pos
  have hc {w : ℂ} (hw : w ∈ Metric.ball (z : ℂ) r) (t : ℝ) :
      ContinuousAt (fun x : ℝ × ℂ => (H (τ x.1, ofComplex x.2) : ℂ)) (t, w) :=
    (continuous_coe.comp H.continuous).continuousAt.comp
      ((hτ.comp continuous_fst).continuousAt.prodMk
        (.comp (f := Prod.snd) (continuousAt_ofComplex ⟨w, hball hw⟩) continuousAt_snd))
  have hz : (z : ℂ) ∈ Metric.ball (z : ℂ) r := Metric.mem_ball_self hr
  refine isOrientationPreservingAt_of_homotopy ?_ hr
    (fun t w => (H (τ t, ofComplex w) : ℂ) - H (τ t, z)) (fun x hx => ?_) (fun w hw => ?_)
    (fun w hw => ?_) fun t _ w hw h0 => hw.2 ?_
  · have := (hc hz 0).comp (f := fun w : ℂ => ((0 : ℝ), w))
      (continuousAt_const.prodMk continuousAt_id)
    simpa [Function.comp_def, τ] using this
  · refine ((hc hx.2.1 x.1).sub ?_).continuousWithinAt
    have := (hc hz x.1).comp (f := fun x : ℝ × ℂ => (x.1, (z : ℂ))) (x := x)
      (continuousAt_fst.prodMk continuousAt_const)
    simpa [Function.comp_def] using this
  · simp [τ]
  · simp [τ, hH0, ofComplex_apply_of_im_pos (hball hw.1)]
  · have := hinj _ (UpperHalfPlane.ext (sub_eq_zero.1 h0))
    rw [← this, ofComplex_apply_of_im_pos (hball hw.1)]
    rfl

/-- The action of a matrix of `SL(2, ℝ)` preserves orientation. -/
theorem isOrientationPreservingAt_smul (g : SL(2, ℝ)) (z : ℍ) :
    IsOrientationPreservingAt (fun w => ((g • ofComplex w : ℍ) : ℂ)) z := by
  have hdet : (g 0 0 : ℂ) * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.det_coe
    rw [Matrix.det_fin_two] at this
    exact_mod_cast this
  refine (isOrientationPreservingAt_mobius (a := g 0 0) (b := g 0 1) (c := g 1 0) (d := g 1 1)
    (w := z) (by rw [hdet]; exact one_ne_zero) (denom_ne_zero g z)).congr ?_
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
  rw [coe_specialLinearGroup_apply, ofComplex_apply_of_im_pos hw]
  rfl

/-- An isometry of the hyperbolic plane that preserves orientation at a point is given by a matrix
of `SL(2, ℝ)`. -/
theorem exists_eq_smul_of_isOrientationPreservingAt {f : ℍ → ℍ} (hf : Isometry f) {z : ℍ}
    (hz : IsOrientationPreservingAt (fun w => (f (ofComplex w) : ℂ)) z) :
    ∃ g : SL(2, ℝ), ∀ z, f z = g • z := by
  obtain ⟨g, hg | hg⟩ := exists_eq_smul_or_smul_mirror hf
  · exact ⟨g, hg⟩
  have hneg : IsOrientationPreservingAt (fun w : ℂ => -w) z :=
    Complex.isOrientationPreservingAt_of_hasDerivAt (hasDerivAt_neg _) (by simp)
      (Eventually.of_forall fun w => continuous_neg.continuousAt)
  refine absurd ?_ (Complex.not_isOrientationPreservingAt_conj hneg)
  have h1 := isOrientationPreservingAt_smul g⁻¹ (f (ofComplex z))
  refine (h1.comp hz).congr ?_
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
  simp only [Function.comp_apply, ofComplex_apply, hg, inv_smul_smul]
  rw [ofComplex_apply_of_im_pos hw]
  exact Complex.ext (by simp [mirror]) (by simp [mirror])

/-- **Two coverings of one point of the Teichmüller space** that preserve orientation differ by a
matrix of `SL(2, ℝ)` and a homeomorphism of the surface isotopic to the identity. -/
theorem exists_smul_of_mk_eq_mk {o : Set (OpenPartialHomeomorph S ℂ)}
    (ho : ∀ x, ∃ e ∈ o, x ∈ e.source) {hp : IsFiniteAreaUniformization p}
    {hq : IsFiniteAreaUniformization q} (h : FiniteAreaSpace.mk p hp = FiniteAreaSpace.mk q hq)
    (hop : ∀ e ∈ o, ∀ z : ℍ, p z ∈ e.source → IsOrientationPreservingAt (e ∘ p ∘ ofComplex) z)
    (hoq : ∀ e ∈ o, ∀ z : ℍ, q z ∈ e.source → IsOrientationPreservingAt (e ∘ q ∘ ofComplex) z) :
    ∃ (k : S ≃ₜ S) (g : SL(2, ℝ)), k.IsotopicB (Homeomorph.refl S) ∧ ∀ z, k (p z) = q (g • z) := by
  obtain ⟨k, φ, hk, hφ⟩ := FiniteAreaSpace.mk_eq_mk_iff.1 h
  obtain ⟨⟨Δ, hu⟩, -⟩ := id hp
  obtain ⟨F, hF, hFo⟩ := exists_lift_isOrientationPreservingAt hu hk
  have hφ' (z : ℍ) : k (p z) = q (φ z) := congrFun hφ z
  obtain ⟨e, he, hx⟩ := ho (q (φ I))
  obtain ⟨r, hr, -, hc, hi⟩ := exists_ball_continuousOn_injOn
    (isCoveringMap_of_isFiniteAreaUniformization hq).isLocalHomeomorph hx
  have hcomp : IsOrientationPreservingAt
      ((e ∘ q ∘ ofComplex) ∘ fun w => (φ (ofComplex w) : ℂ)) (I : ℍ) := by
    have h1 := hop e he (F I) (by rwa [hF, hφ'])
    have h2 : IsOrientationPreservingAt (e ∘ p ∘ ofComplex) (F (ofComplex (I : ℍ)) : ℂ) := by
      rwa [ofComplex_apply]
    refine (h2.comp (hFo I)).congr (Eventually.of_forall fun w => ?_)
    simp [hF, hφ']
  obtain ⟨g, hg⟩ := exists_eq_smul_of_isOrientationPreservingAt φ.isometry (z := I)
    (hcomp.of_comp_left (by rw [ofComplex_apply]; exact hoq e he _ hx) Metric.isOpen_ball hc hi
      (by rw [ofComplex_apply]; exact Metric.mem_ball_self hr)
      ((continuous_coe.comp φ.continuous).continuousAt.comp (continuousAt_ofComplex I)))
  exact ⟨k, g, hk, fun z => by rw [hφ', hg]⟩

end FurtherNotions.WeilPetersson
