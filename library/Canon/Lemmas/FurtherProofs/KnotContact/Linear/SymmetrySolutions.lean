/-
The velocities of the symmetries of a disc solve its linearised equation.
-/
import Canon.Lemmas.KnotContact.StripShift
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.Retraction
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.CobordismGauge
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Images
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Invariant
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Solutions

/-!
# Symmetries and the linearised equation

The domain of a disc can be translated and scaled, and its covectors can be scaled if the almost
complex structure does not see that.  The velocities of these symmetries solve the linearised
equation.  Near a puncture they are combinations of the variations added there, and at infinity they
tend to a multiple of the radial vector.

## Main definitions

* `KnotContact.IsInvariantFrame`: frames that do not see the scaling of covectors.
* `KnotContact.FramedTarget.HasInvariantEnds`: maps along which the frames are such near the ends.

## Main results

* `KnotContact.IsDisc.isSolution_field`: solutions for frames that are invariant near the ends.
* `KnotContact.LinkDisc.isSolution_symmetryFields`
* `KnotContact.Cobordism.Disc.isSolution_fderivWithin`
-/

open Set Filter Topology
open scoped ContDiff Manifold
open KnotContact.Compactness (fibreScaling)

noncomputable section

namespace KnotContact

/-- A smooth frame off the zero section that is invariant under the scaling of covectors. -/
structure IsInvariantFrame (F : Phase → Vec →L[ℝ] Phase) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ F {x | x.2 ≠ 0}
  bijective : ∀ x : Phase, x.2 ≠ 0 → Function.Bijective (F x)
  apply_scaleFibre : ∀ (c : ℝ) (x : Phase), 0 < c → x.2 ≠ 0 → ∀ ζ,
    F (scaleFibre c x) ζ = scaleFibre c (F x ζ)

theorem FramedTarget.IsComplex.isInvariantFrame {T : FramedTarget} (hT : T.IsComplex)
    (hi : T.IsInvariant) : IsInvariantFrame T.frame :=
  ⟨hT.contDiffOn_frame, hT.bijective, fun c x hc hx => (hi c x hc hx).2⟩

/-- The cotangent lift carries the velocity of the scaling of covectors to itself. -/
theorem fderiv_cotangentLift_radial (φ : Space ≃ₘ⟮𝓘(ℝ, Space), 𝓘(ℝ, Space)⟯ Space) (y : Phase) :
    fderiv ℝ (cotangentLift φ) y (0, y.2) = (0, (cotangentLift φ y).2) := by
  have hs : ∀ w : Phase, HasDerivAt (fun c : ℝ => scaleFibre c w) (0, w.2) 1 := fun w =>
    (hasDerivAt_const _ _).prodMk (by simpa using (hasDerivAt_id (1 : ℝ)).smul_const w.2)
  have h1 : HasFDerivAt (cotangentLift φ) (fderiv ℝ (cotangentLift φ) y) (scaleFibre 1 y) := by
    simpa [scaleFibre] using (Compactness.differentiableAt_cotangentLift φ y).hasFDerivAt
  have h2 : HasDerivAt (fun c : ℝ => cotangentLift φ (scaleFibre c y))
      (fderiv ℝ (cotangentLift φ) y (0, y.2)) 1 :=
    HasFDerivAt.comp_hasDerivAt (l := cotangentLift φ) 1 h1 (hs y)
  simp only [cotangentLift_scaleFibre] at h2
  exact h2.unique (hs _)

/-- Frames can be pulled back by cotangent lifts. -/
theorem IsInvariantFrame.pullBack {F : Phase → Vec →L[ℝ] Phase} (hF : IsInvariantFrame F)
    (φ : Space ≃ₘ⟮𝓘(ℝ, Space), 𝓘(ℝ, Space)⟯ Space) : IsInvariantFrame fun y =>
      (fderiv ℝ (cotangentLift φ) y).inverse.comp (F (cotangentLift φ y)) where
  contDiffOn := (contDiffOn_inverse ((contDiff_cotangentLift φ).fderiv_right (by simp)).contDiffOn
    fun y _ => isInvertible_fderiv_cotangentLift φ y).clm_comp
      (hF.contDiffOn.comp (contDiff_cotangentLift φ).contDiffOn fun _ =>
        cotangentLift_snd_ne_zero φ)
  bijective y hy := (isInvertible_fderiv_cotangentLift φ y).inverse.bijective.comp
    (hF.bijective _ (cotangentLift_snd_ne_zero φ hy))
  apply_scaleFibre c y hc hy ζ := by
    refine (isInvertible_fderiv_cotangentLift φ _).inverse_apply_eq.2 ?_
    rw [cotangentLift_scaleFibre, Compactness.fderiv_cotangentLift_scaleFibre]
    refine (hF.apply_scaleFibre _ _ hc (cotangentLift_snd_ne_zero φ hy) ζ).trans (congrArg _ ?_)
    exact ((isInvertible_fderiv_cotangentLift φ y).self_apply_inverse _).symm

section Ends

variable {κ x σ R : ℝ} {u U : ℂ → Phase}

/-- The derivative of a cylinder along itself scales covectors. -/
theorem IsCylinderMap.fderiv_one (hU : IsCylinderMap U κ) (θ : ℝ) :
    fderiv ℝ U (θ * Complex.I) 1 = κ • ((0 : Space), (U (θ * Complex.I)).2) := by
  rw [← nearDeriv_zero hU 1 θ]
  change fderiv ℝ (nearPoint U 1) (θ, 0) (0, 0) +
    (κ * 1) • ((0 : Space), (nearPoint U 1 (θ, 0)).2) = _
  rw [nearPoint_zero, mul_one]
  exact (congrArg (· + _) (map_zero _)).trans (zero_add _)

/-- **Velocities at the ends.**  Where a map tends to a cylinder, its velocity along the cylinder
tends to a multiple of that of the scaling of covectors. -/
theorem IsInvariantFrame.isExpDecaying_velocity {F : Phase → Vec →L[ℝ] Phase}
    (hF : IsInvariantFrame F) (hU : IsCylinderMap U κ) (hσ : σ = 1 ∨ σ = -1)
    (hu : ContDiffOn ℝ ∞ (fun w => u (x + Complex.exp w)) {w ∈ endStrip | R ≤ σ * w.re})
    (h : IsAsymptoticToCylinder u x σ U) (b c : ℝ) {e : ℂ → ℂ} (he : IsExpDecaying σ e)
    (hes : ContDiffOn ℝ ∞ e {w ∈ endStrip | R ≤ σ * w.re}) :
    IsExpDecaying σ fun w => (F (u (x + Complex.exp w))).inverse
      (fderivWithin ℝ u upperHalf (x + Complex.exp w) (Complex.exp w * (b + e w)) +
        c • ((0 : Space), (u (x + Complex.exp w)).2)) -
      (b * κ + c) • (F (U (w.im * Complex.I))).inverse (0, (U (w.im * Complex.I)).2) := by
  have hFi : ∀ y : Phase, y.2 ≠ 0 → (F y).IsInvertible := fun y hy =>
    isInvertible_of_bijective (hF.bijective y hy)
  let G : Phase × (ℂ →L[ℝ] Phase) × ℂ → Vec := fun q =>
    (F q.1).inverse (q.2.1 (b + q.2.2) + c • ((0 : Space), q.1.2))
  have hG : ContDiffOn ℝ ∞ G {q | q.1.2 ≠ 0} := by
    have h1 : ContDiff ℝ ∞ fun q : Phase × (ℂ →L[ℝ] Phase) × ℂ => q.2.1 (b + q.2.2) :=
      contDiff_snd.fst.clm_apply (contDiff_const.add contDiff_snd.snd)
    have h2 : ContDiff ℝ ∞ fun q : Phase × (ℂ →L[ℝ] Phase) × ℂ => c • ((0 : Space), q.1.2) :=
      (contDiff_const.prodMk contDiff_fst.snd).const_smul c
    have h3 : ContDiffOn ℝ ∞ (fun q : Phase × (ℂ →L[ℝ] Phase) × ℂ => (F q.1).inverse)
        {q | q.1.2 ≠ 0} := fun q hq =>
      ContDiffAt.comp_contDiffWithinAt (g := ContinuousLinearMap.inverse) q
        (hFi q.1 hq).contDiffAt_map_inverse (hF.contDiffOn.comp contDiffOn_fst (fun _ h => h) q hq)
    exact h3.clm_apply (h1.add h2).contDiffOn
  refine (isExpDecaying_comp_fderivWithin hG (fun d y A e hd hy => ?_) hU hσ hu h he hes).congr
    (R := R) fun w hw hR => ?_
  · have hy' : (scaleFibre d y).2 ≠ 0 := smul_ne_zero hd.ne' hy
    refine (hFi _ hy').inverse_apply_eq.2 ?_
    rw [hF.apply_scaleFibre d y hd hy, (hFi _ hy).self_apply_inverse]
    change fibreScaling d (A (b + e)) + c • ((0 : Space), d • y.2) =
      fibreScaling d (A (b + e) + c • ((0 : Space), y.2))
    rw [map_add (fibreScaling d), map_smul (fibreScaling d)]
    rfl
  · have h0 : G (U (w.im * Complex.I), fderiv ℝ U (w.im * Complex.I), 0) = (b * κ + c) •
        (F (U (w.im * Complex.I))).inverse (0, (U (w.im * Complex.I)).2) := by
      have h1 : fderiv ℝ U (w.im * Complex.I) (b : ℂ) =
          (b * κ) • ((0 : Space), (U (w.im * Complex.I)).2) := by
        rw [mul_smul, ← hU.fderiv_one, ← map_smul]
        simp
      simp only [G]
      rw [add_zero, h1, ← add_smul, map_smul]
    rw [h0]
    simp only [G]
    rw [fderivWithin_comp_exp hw ((contDiffWithinAt_of_end hu hw hR).differentiableWithinAt
      (by simp))]

/-- The inverse coordinate decays at infinity. -/
theorem isExpDecaying_exp_neg : IsExpDecaying 1 fun w => Complex.exp (-w) := fun n =>
  ⟨1, one_pos, 1, 0, fun w hw _ => by
    have h : ContDiff ℂ n fun v : ℂ => Complex.exp (-v) := Complex.contDiff_exp.comp contDiff_neg
    rw [iteratedFDerivWithin_eq_iteratedFDeriv uniqueDiffOn_endStrip
      (h.restrict_scalars ℝ).contDiffAt hw]
    simpa using norm_iteratedFDeriv_exp_neg n w⟩

end Ends

section Tangent

variable {K : SpaceKnot} {p : Space}

/-- **Velocities of curves on the cone** lie in its frame. -/
theorem mem_range_linkFrame (hp : ∀ s, K 0 s ≠ p) {c : ℝ → Phase} {v : Phase}
    (hc : HasDerivAt c v 0) (hL : ∀ᶠ t in 𝓝 0, c t ∈ conormalCone K ∪ fibreCone p) :
    v ∈ range (linkFrame K p (c 0)) := by
  obtain ⟨N, hN⟩ := exists_isRetraction K hp
  have hx := hL.self_of_nhds
  have h := hN.fderiv_eq_zero ((Compactness.isLagrangianCone_union hp).subset hx) hc rfl hL
  have h' : v ∈ (fderiv ℝ N (c 0)).ker := h
  rwa [hN.ker_fderiv_eq hp hx] at h'

namespace IsDisc

variable {J : Phase → Phase →L[ℝ] Phase} {k : ℕ} {x : Fin k → ℝ} {u top : ℂ → Phase}
  {ends : Fin k → ℂ → Phase} {s : ℝ}

/-- The velocity of a disc along its boundary is tangent to the cone. -/
theorem fderivWithin_mem_range (hu : IsDisc (conormalCone K ∪ fibreCone p) J x u top ends)
    (hp : ∀ s, K 0 s ≠ p) (hs : ∀ i, s ≠ x i) :
    fderivWithin ℝ u upperHalf s 1 ∈ range (linkFrame K p (u s)) := by
  have hs' : (s : ℂ) ∈ puncturedHalf x := ⟨by simp, fun i h => hs i (Complex.ofReal_injective h)⟩
  have h1 : HasDerivAt (fun t : ℝ => ((s + t : ℝ) : ℂ)) 1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add s).ofReal_comp
  have h2 : HasFDerivWithinAt u (fderivWithin ℝ u upperHalf s) upperHalf
      ((s + (0 : ℝ) : ℝ) : ℂ) := by
    rw [add_zero]
    exact (((hu.contDiffOn _ hs').mono_of_mem_nhdsWithin
      (puncturedHalf_mem_nhdsWithin hs')).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have h3 : HasDerivAt (fun t : ℝ => u ((s + t : ℝ) : ℂ)) (fderivWithin ℝ u upperHalf s 1) 0 :=
    hasDerivWithinAt_univ.1 (HasFDerivWithinAt.comp_hasDerivWithinAt (0 : ℝ)
      (f := fun t : ℝ => ((s + t : ℝ) : ℂ)) h2 h1.hasDerivWithinAt fun t _ => by simp [upperHalf])
  have h4 := mem_range_linkFrame hp h3 ?_
  · simpa using h4
  · have h5 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, s + t ≠ x i := eventually_all.2 fun i =>
      (continuous_const.add continuous_id).continuousAt.eventually_ne (by simpa using hs i)
    exact h5.mono fun t ht => hu.boundary _ ht

/-- The velocity of the scaling of covectors is tangent to the cone. -/
theorem radial_mem_range (hu : IsDisc (conormalCone K ∪ fibreCone p) J x u top ends)
    (hp : ∀ s, K 0 s ≠ p) (hs : ∀ i, s ≠ x i) :
    ((0 : Space), (u s).2) ∈ range (linkFrame K p (u s)) := by
  have h1 : HasDerivAt (fun t : ℝ => scaleFibre (1 + t) (u s)) (0, (u s).2) 0 :=
    (hasDerivAt_const _ _).prodMk (by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).smul_const (u s).2)
  have h2 := mem_range_linkFrame hp h1 ?_
  · simpa [scaleFibre] using h2
  · filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with t ht
    exact (Compactness.isLagrangianCone_union hp).scale_mem _ (hu.boundary s hs) _
      (by linarith [mem_Ioi.1 ht])

end IsDisc

end Tangent

namespace FramedTarget

variable {T : FramedTarget} {k : ℕ} {x : Fin k → ℝ} {u : ℂ → Phase}

/-- Away from the punctures the variations there vanish. -/
theorem endVariation_eq_zero (hx : Function.Injective x) {j : Fin (k * 2)} {z : ℂ}
    (hz : 2 * cutoffRadius x ≤ ‖z - x j.divNat‖) : T.endVariation x u j z = 0 := by
  rw [endVariation, Real.smoothTransition.zero_of_nonpos, zero_smul]
  rwa [sub_nonpos, le_div_iff₀ (cutoffRadius_pos hx)]

/-- Near a puncture only the two variations there do not vanish. -/
theorem sum_endVariation (hx : Function.Injective x) (a b : Fin k → ℝ) {i : Fin k} {z : ℂ}
    (hz : ‖z - x i‖ ≤ cutoffRadius x) :
    ∑ j : Fin (k * 2), (if (j.modNat : ℕ) = 0 then a j.divNat else b j.divNat) •
      T.endVariation x u j z = a i • T.radialField x u z + b i • T.translationField x u z := by
  have hr := cutoffRadius_pos hx
  have h0 : ∀ q : Fin k × Fin 2, (finProdFinEquiv q).divNat = q.1 ∧
      (finProdFinEquiv q).modNat = q.2 := fun q => by
    have h := finProdFinEquiv.symm_apply_apply q
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single i]
  · have h1 : Real.smoothTransition (2 - ‖z - x i‖ / cutoffRadius x) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith [(div_le_one hr).2 hz])
    simp [Fin.sum_univ_two, h0, endVariation, h1]
  · intro l _ hl
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [endVariation_eq_zero hx, smul_zero]
    have h1 := cutoffRadius_le (x := x) hl
    have h2 : |x l - x i| ≤ ‖z - x l‖ + ‖z - x i‖ := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real]
      push_cast
      rw [norm_sub_rev z]
      exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    rw [(h0 (l, e)).1]
    linarith
  · simp

end FramedTarget

/-- Near its ends the map `u` tends to the cylinders `top` and `ends i`, along which covectors grow
with the exponents `κ`, and the frames of the target do not see the scaling of covectors there.  At
infinity the velocity of this scaling tends to `r`.  The boundary condition admits the velocities of
the symmetries. -/
structure FramedTarget.HasInvariantEnds (T : FramedTarget) {k : ℕ} (x : Fin k → ℝ)
    (u top : ℂ → Phase) (ends : Fin k → ℂ → Phase) (r : Vec) (κ : Option (Fin k) → ℝ) : Prop where
  ne_zero : ∀ e, κ e ≠ 0
  isCylinderMap : ∀ i, IsCylinderMap (ends i) (κ (some i))
  isCylinderMap_top : IsCylinderMap top (κ none)
  exists_frame : ∀ i, ∃ (F : Phase → Vec →L[ℝ] Phase) (R : ℝ), IsInvariantFrame F ∧
    ∀ w ∈ endStrip, R ≤ -1 * w.re →
      T.frame (u (x i + Complex.exp w)) = F (u (x i + Complex.exp w))
  exists_frame_top : ∃ (F : Phase → Vec →L[ℝ] Phase) (R : ℝ), IsInvariantFrame F ∧
    (∀ w ∈ endStrip, R ≤ w.re → T.frame (u (Complex.exp w)) = F (u (Complex.exp w))) ∧
      ∀ θ ∈ Icc 0 Real.pi, (F (top (θ * Complex.I))).inverse (0, (top (θ * Complex.I)).2) = r
  deriv_mem : ∀ s : ℝ, (∀ i, s ≠ x i) → fderivWithin ℝ u upperHalf s 1 ∈ range (T.boundary (u s))
  radial_mem : ∀ s : ℝ, (∀ i, s ≠ x i) → ((0 : Space), (u s).2) ∈ range (T.boundary (u s))

section Solution

variable {T : FramedTarget} {L : Set Phase} {k : ℕ} {x : Fin k → ℝ} {u top : ℂ → Phase}
  {ends : Fin k → ℂ → Phase} {r : Vec}

/-- **Velocities of symmetries are solutions**, if they solve the equation and the frames are
invariant near the ends. -/
theorem IsDisc.isSolution_field (hu : IsDisc L T.acs x u top ends) (hT : T.IsComplex)
    {κ : Option (Fin k) → ℝ} (h : T.HasInvariantEnds x u top ends r κ)
    (a b c : ℝ)
    (h0 : ∀ z ∈ puncturedHalf x, dbarOperator x (T.potential u) (T.field x u fun z =>
      fderivWithin ℝ u upperHalf z (a + b * z) + c • ((0 : Space), (u z).2)) z = 0) :
    T.IsSolution x u r (T.field x u fun z =>
      fderivWithin ℝ u upperHalf z (a + b * z) + c • ((0 : Space), (u z).2)) := by
  have hx := hu.strictMono.injective
  have hr := FramedTarget.cutoffRadius_pos hx
  choose F Q hF hFQ using h.exists_frame
  obtain ⟨F₀, Q₀, hF₀, hFQ₀, hr₀⟩ := h.exists_frame_top
  set V : ℂ → Phase := fun z =>
    fderivWithin ℝ u upperHalf z (a + b * z) + c • ((0 : Space), (u z).2) with hV
  have hVs : ContDiffOn ℝ ∞ V (puncturedHalf x) :=
    ((contDiffOn_fderivWithin hu.contDiffOn).clm_apply
      (contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id))).add
        ((contDiffOn_const.prodMk hu.contDiffOn.snd).const_smul c)
  let d : Fin (k * 2) → ℝ := fun j =>
    if (j.modNat : ℕ) = 0 then b * κ (some j.divNat) + c else a + b * x j.divNat
  refine ⟨funext fun z => (Classical.em (z ∈ puncturedHalf x)).elim (h0 z) fun hz => if_neg hz, d,
    fun z hz => ?_, ?_, fun s hs => ?_, fun (i : Fin k) => ?_, b * κ none + c, ?_⟩
  · have h1 : ∀ W : ℂ → Phase, T.field x u W z = 0 := fun W => if_neg hz
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, h1, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only [FramedTarget.endVariation, FramedTarget.radialField, FramedTarget.translationField,
      h1, ite_self, smul_zero]
  · refine (hT.contDiffOn_field hu.contDiffOn hu.fibre_ne_zero hVs).sub ?_
    rw [Finset.sum_fn]
    exact ContDiffOn.sum fun j _ => (hu.contDiffOn_endVariation hT j).const_smul (d j)
  · have hs' : (s : ℂ) ∈ puncturedHalf x := ⟨by simp, fun i h => hs i (Complex.ofReal_injective h)⟩
    have h1 : ∀ W : ℂ → Phase, W s ∈ (T.boundary (u s)).range →
        T.field x u W s ∈ (T.boundaryFrame u s).range := fun W ⟨e, he⟩ =>
      ⟨e, (congrArg (T.frame (u s)).inverse he).trans (if_pos hs').symm⟩
    change _ ∈ (T.boundaryFrame u s).range
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply]
    refine Submodule.sub_mem _ (h1 V ?_) (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
      (Submodule.smul_mem _ _ ?_))
    · have h2 : fderivWithin ℝ u upperHalf s (a + b * s) =
          (a + b * s) • fderivWithin ℝ u upperHalf s 1 := by
        rw [← map_smul]
        simp
      exact Submodule.add_mem _ (h2 ▸ Submodule.smul_mem _ _ (h.deriv_mem s hs))
        (Submodule.smul_mem _ _ (h.radial_mem s hs))
    · split_ifs
      · exact h1 _ (h.radial_mem s hs)
      · exact h1 _ (h.deriv_mem s hs)
  · change IsExpDecaying (-1) fun w =>
      (T.field x u V - ∑ j, d j • T.endVariation x u j) (x i + Complex.exp w)
    obtain ⟨R, hR, hus⟩ := hu.exists_contDiffOn_exp (x i) (σ := -1) (by simp)
    have h0 : IsExpDecaying (-1) fun _ : ℂ => (0 : ℂ) := isExpDecaying_zero (-1)
    refine ((hF i).isExpDecaying_velocity (h.isCylinderMap i) (.inr rfl) hus (hu.asymptotic i) b
      (-(b * κ (some i))) h0 contDiffOn_const).congr
        (R := max (max R (Q i)) (-Real.log (FramedTarget.cutoffRadius x))) fun w hw hw' => ?_
    have hzp := hR w hw ((le_max_left _ _).trans ((le_max_left _ _).trans hw'.le))
    have hFz := hFQ i w hw ((le_max_right _ _).trans ((le_max_left _ _).trans hw'.le))
    have hzr : ‖(x i + Complex.exp w : ℂ) - x i‖ ≤ FramedTarget.cutoffRadius x := by
      rw [add_sub_cancel_left, Complex.norm_exp, ← Real.le_log_iff_exp_le hr]
      linarith [(le_max_right (max R (Q i)) (-Real.log (FramedTarget.cutoffRadius x))).trans hw'.le]
    set z : ℂ := x i + Complex.exp w with hz
    have h1 : ∀ W : ℂ → Phase, T.field x u W z = (F i (u z)).inverse (W z) := fun W => by
      rw [← hFz]
      exact if_pos hzp
    have h2 := FramedTarget.sum_endVariation (T := T) (u := u) hx (fun i => b * κ (some i) + c)
      (fun i => a + b * x i) hzr
    have h3 : fderivWithin ℝ u upperHalf z (a + b * z) =
        (a + b * x i) • fderivWithin ℝ u upperHalf z 1 +
          fderivWithin ℝ u upperHalf z (Complex.exp w * (b + 0)) := by
      rw [← map_smul, ← map_add]
      congr 1
      rw [hz]
      simp
      ring
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply]
    refine (congrArg (_ - ·) h2).trans ?_
    rw [FramedTarget.radialField, FramedTarget.translationField, h1, h1, h1, add_neg_cancel,
      zero_smul, sub_zero, ← map_smul, ← map_smul, ← map_add, ← map_sub]
    congr 1
    simp only [hV]
    rw [h3]
    module
  · change IsExpDecaying 1 fun w =>
      (T.field x u V - ∑ j, d j • T.endVariation x u j) (Complex.exp w) - (b * κ none + c) • r
    obtain ⟨R, hR, hus⟩ := hu.exists_contDiffOn_exp 0 (σ := 1) (by simp)
    obtain ⟨N, hN⟩ := exists_forall_exp_top (eventually_all.2 fun j : Fin k =>
      tendsto_norm_cobounded_atTop.eventually_ge_atTop (|x j| + 2 * FramedTarget.cutoffRadius x))
    have he : ContDiff ℝ ∞ fun w : ℂ => Complex.exp (-w) := contDiff_neg.cexp
    refine (hF₀.isExpDecaying_velocity h.isCylinderMap_top (.inl rfl) hus hu.asymptotic_top b c
      (isExpDecaying_exp_neg.const_smul (R := R) he.contDiffOn a)
        (he.const_smul a).contDiffOn).congr (R := max (max R Q₀) N) fun w hw hw' => ?_
    rw [one_mul] at hw'
    have hzp := hR w hw (by
      rw [one_mul]
      exact (le_max_left _ _).trans ((le_max_left _ _).trans hw'.le))
    have hFz := hFQ₀ w hw ((le_max_right _ _).trans ((le_max_left _ _).trans hw'.le))
    have hzx := hN w (by simpa using (le_max_right _ _).trans_lt hw')
    rw [hr₀ w.im hw]
    rw [Complex.ofReal_zero, zero_add] at hzp ⊢
    set z : ℂ := Complex.exp w with hz
    have h1 : ∀ j, T.endVariation x u j z = 0 := fun j => by
      refine FramedTarget.endVariation_eq_zero hx ?_
      have h2 := norm_sub_norm_le z (x j.divNat : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs] at h2
      linarith [hzx j.divNat]
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, h1, smul_zero, Finset.sum_const_zero,
      sub_zero]
    congr 1
    refine (if_pos hzp).trans ?_
    rw [hFz]
    congr 2
    simp only [hV]
    congr 2
    rw [Complex.real_smul, mul_add, ← mul_assoc, mul_comm z a, mul_assoc, ← Complex.exp_add]
    simp
    ring

end Solution

section Link

variable {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase}

/-- The radial vector of a chord is that of its cylinder at every point. -/
theorem LinkChord.inverse_complexFrame_cylinder (hJ : IsCylindrical J) (c : LinkChord K p)
    (b : Bool) (θ : ℝ) : (complexFrame J (c.cylinder b (θ * Complex.I))).inverse
      (0, (c.cylinder b (θ * Complex.I)).2) = c.radial J := by
  have hT := isComplex_linkTarget (K := K) (p := p) hJ
  have h0 : c.start.2 ≠ 0 := norm_ne_zero_iff.1 (by simp [c.norm_start])
  have h1 : (c.cylinder b (θ * Complex.I)).2 = c.start.2 := by
    cases b <;> simp [cylinder, flowCylinder]
  rw [hJ.inverse_complexFrame_radial (h1 ▸ h0) (hT.isInvertible (h1 ▸ h0)), h1, radial,
    hJ.inverse_complexFrame_radial h0 (hT.isInvertible h0)]

/-- The exponent with which covectors grow along the cylinder over a chord. -/
def LinkChord.growth (c : LinkChord K p) (b : Bool) : ℝ :=
  (bif b then -1 else 1) * (c.length / Real.pi)

theorem LinkChord.growth_ne_zero (c : LinkChord K p) (b : Bool) : c.growth b ≠ 0 := by
  have := c.length_pos.ne'
  cases b <;> simp [growth, this, Real.pi_ne_zero]

/-- The frames at the ends of discs on the cone over a link. -/
theorem IsDisc.hasInvariantEnds {T : FramedTarget} {L : Set Phase} {k : ℕ} {x : Fin k → ℝ}
    {u : ℂ → Phase} {top : LinkChord K p} {c : Fin k → LinkChord K p} {b₀ : Bool} {b : Fin k → Bool}
    (hu : IsDisc L T.acs x u (top.cylinder b₀) fun i => (c i).cylinder (b i))
    (hT : T.frame = complexFrame T.acs) (hJ : IsCylindrical T.acs)
    (hL : L ⊆ conormalCone K ∪ fibreCone p) (hb : ∀ y ∈ L, T.boundary y = linkFrame K p y)
    (hp : ∀ s, K 0 s ≠ p) :
    T.HasInvariantEnds x u (top.cylinder b₀) (fun i => (c i).cylinder (b i)) (top.radial T.acs)
      fun e => e.elim (top.growth b₀) fun i => (c i).growth (b i) := by
  have hF : IsInvariantFrame (complexFrame T.acs) :=
    (isComplex_linkTarget (K := K) (p := p) hJ).isInvariantFrame (isInvariant_linkTarget hJ)
  have hu' : IsDisc (conormalCone K ∪ fibreCone p) T.acs x u (top.cylinder b₀)
    fun i => (c i).cylinder (b i) := { hu with boundary := fun s hs => hL (hu.boundary s hs) }
  refine ⟨Option.rec (top.growth_ne_zero _) fun i => (c i).growth_ne_zero _,
    fun i => (c i).isCylinderMap _, top.isCylinderMap _,
    fun i => ⟨_, 0, hF, fun _ _ _ => congrFun hT _⟩, ⟨_, 0, hF, fun _ _ _ => congrFun hT _,
      fun θ _ => top.inverse_complexFrame_cylinder hJ b₀ θ⟩, fun s hs => ?_, fun s hs => ?_⟩ <;>
    rw [hb _ (hu.boundary s hs)]
  exacts [hu'.fderivWithin_mem_range hp hs, hu'.radial_mem_range hp hs]

namespace LinkDisc

variable (D : LinkDisc K p J)

/-- The frames at the ends of a disc of a link. -/
theorem hasInvariantEnds (hp : ∀ s, K 0 s ≠ p) : (linkTarget K p J).HasInvariantEnds
    D.puncture D.toFun (D.top.cylinder false) (fun i => (D.chord i).cylinder (D.isPositive i))
      (D.top.radial J) fun e =>
        e.elim (D.top.growth false) fun i => (D.chord i).growth (D.isPositive i) :=
  IsDisc.hasInvariantEnds (T := linkTarget K p J) D.isDisc rfl D.cylindrical subset_rfl
    (fun _ _ => rfl) hp

/-- **The velocities of the symmetries are solutions.** -/
theorem isSolution_symmetryFields (hp : ∀ s, K 0 s ≠ p) (i : Fin 3) :
    (linkTarget K p J).IsSolution D.puncture D.toFun (D.top.radial J)
      ((linkTarget K p J).symmetryFields D.puncture D.toFun i) := by
  have hJ := D.cylindrical
  have hT := isComplex_linkTarget (K := K) (p := p) hJ
  have hD := D.isDisc
  have key := IsDisc.isSolution_field (T := linkTarget K p J) hD hT (D.hasInvariantEnds hp)
  fin_cases i
  · have h := key 1 0 0
    simp only [Complex.ofReal_one, Complex.ofReal_zero, zero_mul, add_zero, zero_smul] at h
    exact h fun z hz => hD.dbarOperator_velocity hT hz (hasDerivAt_const z (1 : ℂ))
  · have h := key 0 1 0
    simp only [Complex.ofReal_one, Complex.ofReal_zero, one_mul, zero_add, zero_smul, add_zero] at h
    exact h fun z hz => hD.dbarOperator_velocity hT hz (hasDerivAt_id z)
  · have h := key 0 0 1
    simp only [Complex.ofReal_zero, zero_mul, add_zero, map_zero, one_smul, zero_add] at h
    exact h fun z hz => hD.dbarOperator_radialField hT hz (by
      filter_upwards [Ioi_mem_nhds (zero_lt_one (α := ℝ))] with c hc v
      exact hJ.apply_scale _ c (D.fibre_ne_zero z hz) hc v)

end LinkDisc

end Link

namespace Cobordism

variable {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space} {J₀ J₁ : Phase → Phase →L[ℝ] Phase}
  {C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁}

namespace Disc

variable (D : C.Disc)

/-- Towards the upper ends the covectors of the upper data grow. -/
theorem exists_lt_norm {c : LinkChord K₁ p₁} {b : Bool} {a σ : ℝ} (hσ : σ = bif b then -1 else 1)
    (h : IsAsymptoticToCylinder D.toFun a σ (C.upperCylinder c b)) (M : ℝ) :
    ∃ R : ℝ, ∀ w ∈ endStrip, R ≤ σ * w.re →
      M < ‖(cotangentLift C.map (D.toFun (a + Complex.exp w))).2‖ :=
  (D.isAsymptotic_lift (by cases b <;> simp [hσ]) h).exists_lt_norm hσ M

/-- Near the upper ends the frame of the target is that of the upper data. -/
theorem exists_frame_eq {c : LinkChord K₁ p₁} {b : Bool} {a σ : ℝ} (hσ : σ = bif b then -1 else 1)
    (h : IsAsymptoticToCylinder D.toFun a σ (C.upperCylinder c b)) :
    ∃ R : ℝ, ∀ w ∈ endStrip, R ≤ σ * w.re →
      C.target.frame (D.toFun (a + Complex.exp w)) =
        (fderiv ℝ (cotangentLift C.map) (D.toFun (a + Complex.exp w))).inverse.comp
          (complexFrame J₁ (cotangentLift C.map (D.toFun (a + Complex.exp w)))) := by
  obtain ⟨R, hR⟩ := D.exists_lt_norm hσ h C.ratio
  refine ⟨R, fun w hw hr => ContinuousLinearMap.ext fun ζ => ?_⟩
  rw [C.complexFrame_of_ratio_le (hR w hw hr).le]
  exact ((isInvertible_fderiv_cotangentLift C.map _).inverse_apply_self _).symm

/-- Near a puncture a disc of a cobordism is close to a cylinder, and the frames are invariant. -/
theorem exists_isInvariantFrame (hJ₀ : IsCylindrical J₀) (hJ₁ : IsCylindrical J₁)
    (i : Fin D.arity) :
    (D.chord i).elim (LinkChord.growth · false) (LinkChord.growth · true) ≠ 0 ∧
      IsCylinderMap (C.endCylinder (D.chord i))
        ((D.chord i).elim (LinkChord.growth · false) (LinkChord.growth · true)) ∧
      ∃ (F : Phase → Vec →L[ℝ] Phase) (R : ℝ), IsInvariantFrame F ∧
        ∀ w ∈ endStrip, R ≤ -1 * w.re → C.target.frame (D.toFun (D.puncture i + Complex.exp w)) =
          F (D.toFun (D.puncture i + Complex.exp w)) := by
  have hu := D.isDisc
  have h := hu.asymptotic i
  generalize D.chord i = e at h ⊢
  rcases e with c | c
  · obtain ⟨R, hR⟩ := h.exists_norm_lt one_pos
    obtain ⟨R', hR', -⟩ := hu.exists_contDiffOn_exp (D.puncture i) (σ := -1) (by simp)
    exact ⟨c.growth_ne_zero false, c.isCylinderMap false, _, max R R', (isComplex_linkTarget
      (K := K₀) (p := p₀) hJ₀).isInvariantFrame (isInvariant_linkTarget hJ₀), fun w hw hr =>
        (C.complexFrame_of_norm_le (hu.fibre_ne_zero _ (hR' w hw ((le_max_right _ _).trans hr)))
          (hR w hw ((le_max_left _ _).trans hr)).le).symm⟩
  · obtain ⟨R, hR⟩ := D.exists_frame_eq (b := true) rfl h
    exact ⟨c.growth_ne_zero true, (c.isCylinderMap true).lift C.map.symm, _, R,
      ((isComplex_linkTarget (K := K₁) (p := p₁) hJ₁).isInvariantFrame
        (isInvariant_linkTarget hJ₁)).pullBack C.map, hR⟩

/-- The frames at the ends of a disc of a cobordism. -/
theorem hasInvariantEnds (hC : C.IsShort) (hJ₀ : IsCylindrical J₀) (hJ₁ : IsCylindrical J₁)
    (hp : ∀ s, K₀ 0 s ≠ p₀) : C.target.HasInvariantEnds D.puncture D.toFun
      (C.upperCylinder D.top false) (fun i => C.endCylinder (D.chord i)) (D.top.radial J₁) fun e =>
        e.elim (D.top.growth false) fun i =>
          (D.chord i).elim (LinkChord.growth · false) (LinkChord.growth · true) := by
  have hu := D.isDisc
  have hF₁ : IsInvariantFrame (complexFrame J₁) :=
    (isComplex_linkTarget (K := K₁) (p := p₁) hJ₁).isInvariantFrame (isInvariant_linkTarget hJ₁)
  obtain ⟨V₀⟩ := nonempty_linkField hp
  have hb : ∀ s : ℝ, (∀ i, s ≠ D.puncture i) →
      range (linkFrame K₀ p₀ (D.toFun s)) = range (C.target.boundary (D.toFun s)) := fun s hs =>
    (V₀.range_linkFrame (hu.boundary s hs)).trans (C.range_boundary V₀ hC (hu.boundary s hs)).symm
  have hends := D.exists_isInvariantFrame hJ₀ hJ₁
  obtain ⟨R, hR⟩ := D.exists_frame_eq (b := false) rfl hu.asymptotic_top
  refine ⟨Option.rec (D.top.growth_ne_zero false) fun i => (hends i).1, fun i => (hends i).2.1,
    (D.top.isCylinderMap false).lift C.map.symm, fun i => (hends i).2.2,
    ⟨_, R, hF₁.pullBack C.map, ?_, ?_⟩,
    fun s hs => hb s hs ▸ hu.fderivWithin_mem_range hp hs,
    fun s hs => hb s hs ▸ hu.radial_mem_range hp hs⟩
  · simpa using hR
  · intro θ _
    set y : Phase := C.upperCylinder D.top false (θ * Complex.I) with hy
    have h1 : cotangentLift C.map y = D.top.cylinder false (θ * Complex.I) :=
      Compactness.cotangentLift_apply_symm C.map _
    have h2 : y.2 ≠ 0 := ((D.top.isCylinderMap false).lift C.map.symm).2.1 _
    refine (isInvertible_of_bijective ((hF₁.pullBack C.map).bijective y h2)).inverse_apply_eq.2 ?_
    refine ((isInvertible_fderiv_cotangentLift C.map y).inverse_apply_eq.2 ?_).symm
    have h3 := D.top.inverse_complexFrame_cylinder hJ₁ false θ
    rw [fderiv_cotangentLift_radial, h1, ← h3]
    exact (isInvertible_of_bijective (hF₁.bijective _
      ((D.top.isCylinderMap false).2.1 _))).self_apply_inverse _

/-- The velocities of the symmetries of the domain are solutions. -/
theorem isSolution_fderivWithin (hC : C.IsShort) (hJ₀ : IsCylindrical J₀) (hJ₁ : IsCylindrical J₁)
    (hp : ∀ s, K₀ 0 s ≠ p₀) (a b : ℝ) :
    C.target.IsSolution D.puncture D.toFun (D.top.radial J₁)
      (C.target.field D.puncture D.toFun fun z =>
        fderivWithin ℝ D.toFun upperHalf z (a + b * z)) := by
  have hT := C.isComplex_target hC
  have key := D.isDisc.isSolution_field (T := C.target) hT
    (D.hasInvariantEnds hC hJ₀ hJ₁ hp) a b 0
  simp only [zero_smul, add_zero] at key
  exact key fun z hz =>
    D.isDisc.dbarOperator_velocity hT hz (((hasDerivAt_id z).const_mul (b : ℂ)).const_add (a : ℂ))

end Disc

end Cobordism

end KnotContact

end
