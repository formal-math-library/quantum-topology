/-
A disc with one puncture and the same chord at both ends has no classes.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.TurnedDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Point.FlatDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.MixedStructures
import Mathlib.Topology.Instances.ZMultiples

/-!
# Trivial discs have no classes

A disc with one puncture and the same chord at both ends has no energy, so it lies in the plane over
the line of the chord, and its boundary stays at one unit covector on either side of the puncture.
Hence the coordinates of the boundary do not turn.

## Main result

* `KnotContact.LinkCoordinates.IsLinkClass.eq_zero`
-/

open Set Filter Topology Metric Quaternion
open scoped ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace KnotContact

variable {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase}

/-- The boundary of a disc with the same chord at both ends, negative at the puncture, stays at one
unit covector on either side of the puncture. -/
private theorem IsDisc.unitCovector_eq_of_false (hp : ∀ s, K 0 s ≠ p) (hJ : IsCylindrical J)
    {x : Fin 1 → ℝ} {u : ℂ → Phase} {c : LinkChord K p}
    (hu : IsDisc (conormalCone K ∪ fibreCone p) J x u (c.cylinder false) fun _ => c.cylinder false)
    {s t : ℝ} (h : 0 < (s - x 0) * (t - x 0)) : unitCovector (u s) = unitCovector (u t) := by
  let D := LinkDisc.ofIsDisc (c := fun _ => c) (s := fun _ => false) hJ hu
  set e := c.start.2
  have hs : s - x 0 ≠ 0 := left_ne_zero_of_mul h.ne'
  have hx (r : ℝ) (i : Fin 1) : x 0 + (s - x 0) * Real.exp r ≠ x i := by
    rw [Subsingleton.elim i 0, ne_eq, add_eq_left]
    exact mul_ne_zero hs (Real.exp_pos r).ne'
  have hm (r : ℝ) : ((x 0 + (s - x 0) * Real.exp r : ℝ) : ℂ) ∈ puncturedHalf x :=
    ⟨(Complex.ofReal_im _).ge, fun i hi => hx r i (Complex.ofReal_injective hi)⟩
  set γ : ℝ → Phase := fun r => u (x 0 + (s - x 0) * Real.exp r : ℝ) with hγdef
  have hγ : ContDiff ℝ ∞ γ := hu.contDiffOn.comp_contDiff (Complex.ofRealCLM.contDiff.comp
    (f := fun r => x 0 + (s - x 0) * Real.exp r) (by fun_prop)) hm
  have h1 (r : ℝ) : (γ r).2 = ‖(γ r).2‖ • e ∧
      (γ r).1 - ⟪(γ r).1, e⟫ • e = c.start.1 - ⟪c.start.1, e⟫ • e :=
    LinkDisc.line_of_mem_reebPlane (D := D)
      (fun z hz => D.fderivWithin_mem_reebPlane hp (Fin.sum_univ_one _) hz) (hm r)
  -- the boundary does not move along the line
  have h2 (r : ℝ) : deriv (fun r => ⟪(γ r).1, e⟫) r = 0 := by
    have h3 := (Compactness.isLagrangianCone_union hp).inner_eq_zero γ hγ
      (fun r => hu.boundary _ (hx r)) r
    have h4 : HasDerivAt (fun r => (γ r).1) (deriv γ r).1 r := by
      simpa using ((hγ.differentiable (by simp)) r).hasDerivAt.hasFDerivAt.fst.hasDerivAt
    rw [(h1 r).1, real_inner_smul_left] at h3
    rw [(h4.inner ℝ (hasDerivAt_const r e)).deriv, inner_zero_right, zero_add, real_inner_comm]
    exact (mul_eq_zero.1 h3).resolve_left (norm_ne_zero_iff.2 (hu.fibre_ne_zero _ (hm r)))
  have h3 (r : ℝ) : unitCovector (γ r) = ((γ 0).1, e) := by
    have h4 := is_const_of_deriv_eq_zero ((hγ.fst.inner ℝ contDiff_const).differentiable
      (by simp)) h2 r 0
    have h5 := (h1 r).2.trans (h1 0).2.symm
    refine Prod.ext ?_ ?_
    · rw [h4] at h5
      exact sub_left_injective h5
    · change ‖(γ r).2‖⁻¹ • (γ r).2 = e
      conv_lhs => rw [(h1 r).1, norm_smul, norm_norm, c.norm_start, mul_one]
      exact inv_smul_smul₀ (norm_ne_zero_iff.2 (hu.fibre_ne_zero _ (hm r))) e
  have h4 := (h3 0).trans (h3 (Real.log ((t - x 0) / (s - x 0)))).symm
  have h5 : 0 < (t - x 0) / (s - x 0) := by
    rw [← mul_div_mul_left _ _ hs]
    exact div_pos h (mul_self_pos.2 hs)
  simpa only [hγdef, Real.exp_log h5, Real.exp_zero, mul_div_cancel₀ _ hs, mul_one,
    add_sub_cancel] using h4

/-- The boundary of a disc with the same cylinder at both ends stays at one unit covector on either
side of the puncture. -/
private theorem IsDisc.unitCovector_eq (hp : ∀ s, K 0 s ≠ p) (hJ : IsCylindrical J)
    {x : Fin 1 → ℝ} {u : ℂ → Phase} {c : LinkChord K p} {b : Bool}
    (hu : IsDisc (conormalCone K ∪ fibreCone p) J x u (c.cylinder b) fun _ => c.cylinder b)
    {s t : ℝ} (h : 0 < (s - x 0) * (t - x 0)) : unitCovector (u s) = unitCovector (u t) := by
  cases b
  · exact hu.unitCovector_eq_of_false hp hJ h
  · have hv := hu.turn_cylinder (c := fun _ => c) (b := fun _ => true) hJ.apply_apply
    have h1 : (fun i : Fin 1 => (Fin.snoc (α := fun _ => LinkChord K p) (fun _ => c) c i).cylinder
        (Fin.snoc (α := fun _ => Bool) (fun _ => true) false i)) = fun _ => c.cylinder false :=
      funext fun i => by rw [Subsingleton.elim i (Fin.last 0), Fin.snoc_last, Fin.snoc_last]
    have h2 := IsDisc.unitCovector_eq_of_false hp hJ (h1 ▸ hv) (s := (x 0 - s)⁻¹)
      (t := (x 0 - t)⁻¹) (by
        rw [show LinkCoordinates.turnedPoint x 0 = 0 from Fin.snoc_last _ _, sub_zero, sub_zero,
          ← mul_inv]
        exact inv_pos.2 (by linarith))
    simpa using h2

/-- Along an arc that stays at one unit covector the coordinates do not turn. -/
private theorem LinkCoordinates.eq_zero_of_unitCovector {S : LinkCoordinates K p} {I : Set ℝ}
    (hI : IsPreconnected I) {u : ℝ → Phase} {G : ℝ → sphere (0 : ℍ[ℝ]) 1} {L : ℝ → Fin 3 → ℝ}
    (hL : ∀ t ∈ I, ContinuousAt L t ∧ S.HasCoordinates (u t) (G t) (L t))
    (hu : ∀ s ∈ I, ∀ t ∈ I, unitCovector (u s) = unitCovector (u t)) {l l' : Filter ℝ} [l.NeBot]
    [l'.NeBot] (hl : I ∈ l) (hl' : I ∈ l') {v : Fin 3 → ℝ} {n : Fin 3 → ℤ}
    (hv : Tendsto L l (𝓝 v)) (hv' : Tendsto L l' (𝓝 (v + turns n))) : n 0 = 0 ∧ n 1 = 0 := by
  obtain ⟨a, ha⟩ := Filter.nonempty_of_mem hl
  have h1 (t : ℝ) (ht : t ∈ I) : ∃ m₀ m₁ : ℤ, L t 0 - L a 0 = m₀ * (2 * Real.pi) ∧
      L t 1 - L a 1 = m₁ * (2 * Real.pi) := by
    by_cases hp : (u a).1 = p
    · refine ⟨0, 0, ?_⟩
      simp [(hL t ht).2.eq_zero ((congrArg Prod.fst (hu t ht a ha)).trans hp),
        (hL a ha).2.eq_zero hp]
    · have h2 := ((hL t ht).2.resolve_left fun h =>
        hp ((congrArg Prod.fst (hu a ha t ht)).trans h.1)).1
      exact S.isSeifertNormal.torusPoint_eq_iff.1
        ((((hL a ha).2.resolve_left fun h => hp h.1).1.trans (hu a ha t ht)).trans h2.symm)
  have key (j : Fin 3) (h : ∀ t ∈ I, ∃ m : ℤ, L t j - L a j = m * (2 * Real.pi)) : n j = 0 := by
    have h2 (t : ℝ) (ht : t ∈ I) : L t j = L a j := by
      refine sub_left_injective (b := L a j) (hI.constant_of_mapsTo
        (T := AddSubgroup.zmultiples (2 * Real.pi)) (SetLike.isDiscrete_iff_discreteTopology.2
          inferInstance) (f := fun t => L t j - L a j) (fun t ht =>
            (((continuousAt_apply j _).comp (hL t ht).1).sub continuousAt_const).continuousWithinAt)
              (fun t ht => ?_) ht ha)
      obtain ⟨m, hm⟩ := h t ht
      exact ⟨m, by simpa using hm.symm⟩
    have h3 {l : Filter ℝ} [l.NeBot] (hl : I ∈ l) {v : Fin 3 → ℝ} (hv : Tendsto L l (𝓝 v)) :
        v j = L a j :=
      tendsto_nhds_unique (((continuous_apply j).tendsto _).comp hv)
        (tendsto_const_nhds.congr' (by filter_upwards [hl] with t ht using (h2 t ht).symm))
    have h4 := (h3 hl' hv').trans (h3 hl hv).symm
    simpa [turns, Real.pi_ne_zero] using h4
  exact ⟨key 0 fun t ht => (h1 t ht).imp fun _ h => h.choose_spec.1,
    key 1 fun t ht => (h1 t ht).choose_spec.imp fun _ h => h.2⟩

/-- **Trivial discs have no classes**: a disc with one puncture and the same chord at both ends does
not turn the coordinates. -/
theorem LinkCoordinates.IsLinkClass.eq_zero {S : LinkCoordinates K p} (hJ : IsCylindrical J)
    {F : LinkChord K p → S.FramedChord} {c : LinkChord K p × Bool} {A : Fin 2 → Fin 3 → ℤ}
    (h : S.IsLinkClass J F c 1 (fun _ => c) A) (j : Fin 2) : A j 0 = 0 ∧ A j 1 = 0 := by
  obtain ⟨x, u, hu, G, L, -, -, -, -, hL, hbot, htop, hx⟩ := h
  have h0 {s t : ℝ} (h : 0 < (s - x 0) * (t - x 0)) := hu.unitCovector_eq S.ne hJ h
  have h1 {t : ℝ} (ht : t ≠ x 0) := hL t fun i => by rwa [Subsingleton.elim i 0]
  fin_cases j
  · exact eq_zero_of_unitCovector (u := fun t => u t) (G := fun t => G t) isPreconnected_Iio
      (fun t ht => h1 (ne_of_lt ht)) (fun s hs t ht => h0 (mul_pos_of_neg_of_neg (sub_neg.2 hs)
        (sub_neg.2 ht))) (Iio_mem_atBot _) self_mem_nhdsWithin hbot (hx 0).1
  · exact eq_zero_of_unitCovector (u := fun t => u t) (G := fun t => G t) isPreconnected_Ioi
      (fun t ht => h1 (ne_of_gt ht)) (fun s hs t ht => h0 (mul_pos (sub_pos.2 hs)
        (sub_pos.2 ht))) self_mem_nhdsWithin (Ioi_mem_atTop _) (hx 0).2 htop

end KnotContact
