/-
The cylinder over an orbifold without round tubes in place of slits.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.RoundPlane
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Proofs.Cross

/-!
# Round tubes over orbifolds

The slits in the cylinder over an orbifold are widened to discs.  So the complement of the slits is
the complement of two round tubes.

## Main result

* `FurtherProofs.Orbifold.Join.IsPair.exists_widened`
-/

open scoped ContDiff Topology
open Set Function

noncomputable section

namespace FurtherProofs.Orbifold.Join

open InstantonKnot.Join (fold slit far exists_roundPlane fold_mem_slit_iff)

/-- A diffeomorphism of the outside of the unit disc which is the identity far out keeps the
orientation. -/
private theorem det_fderiv_pos {g : OpenPartialHomeomorph ℂ ℂ} (ht : g.target = {z | 1 < ‖z‖})
    (hg : ContDiffOn ℝ ∞ g g.source) (hg' : ContDiffOn ℝ ∞ g.symm g.target) {a : ℝ}
    (h : ∀ z, a ≤ ‖z‖ → g.symm z = z) {z : ℂ} (hz : 1 < ‖z‖) :
    0 < (fderiv ℝ g.symm z).det := by
  have hmem {c : ℝ} (hc : 1 ≤ c) : (c : ℂ) * z ∈ g.target := by
    rw [ht]
    show 1 < ‖(c : ℂ) * z‖
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hc)]
    exact one_lt_mul_of_le_of_lt hc hz
  have hne {w : ℂ} (hw : w ∈ g.target) : (fderiv ℝ g.symm w).det ≠ 0 := by
    have h1 := ((hg'.contDiffAt (g.open_target.mem_nhds hw)).differentiableAt
      (by simp)).hasFDerivAt
    have h2 := ((hg.contDiffAt (g.open_source.mem_nhds (g.map_target hw))).differentiableAt
      (by simp)).hasFDerivAt
    have h3 : g ∘ g.symm =ᶠ[𝓝 w] id := by
      filter_upwards [g.open_target.mem_nhds hw] with v hv using g.right_inv hv
    have h4 := ((h2.comp w h1).congr_of_eventuallyEq h3.symm).unique (hasFDerivAt_id w)
    intro h5
    have h6 := congrArg ContinuousLinearMap.det h4
    rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp] at h6
    change _ * (fderiv ℝ g.symm w).det = LinearMap.det LinearMap.id at h6
    rw [h5, mul_zero, LinearMap.det_id] at h6
    exact zero_ne_one h6
  have hc : ContinuousOn (fun c : ℝ => (fderiv ℝ g.symm (c * z)).det) (Ici 1) :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      ((hg'.continuousOn_fderiv_of_isOpen g.open_target (by simp)).comp (by fun_prop)
        fun c hc => hmem hc)
  by_contra h0
  set b := max (a + 1) 1
  have hb : 1 ≤ b := le_max_right _ _
  have hb' : a < ‖(b : ℂ) * z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hb)]
    have h1 : b ≤ b * ‖z‖ := le_mul_of_one_le_right (zero_le_one.trans hb) hz.le
    linarith [le_max_left (a + 1) 1]
  have h1 : (fderiv ℝ g.symm ((b : ℂ) * z)).det = 1 := by
    have h2 : g.symm =ᶠ[𝓝 ((b : ℂ) * z)] id := by
      filter_upwards [continuous_norm.continuousAt.eventually_const_lt hb'] with w hw
        using h w hw.le
    rw [h2.fderiv_eq, fderiv_id]
    exact LinearMap.det_id
  obtain ⟨c, hc1, hc2⟩ := isPreconnected_Ici.intermediate_value (self_mem_Ici (a := (1 : ℝ))) hb hc
    (show (0 : ℝ) ∈ Icc _ _ from ⟨by simpa using h0, h1 ▸ zero_le_one⟩)
  exact hne (hmem hc1) hc2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {Y : Type*} [TopologicalSpace Y]
  [T2Space Y] [OrbifoldSpace I Y]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {S : Type*}
  [TopologicalSpace S] [CompactSpace S] [OrbifoldSpace I' S] {n : ℕ} {T : MetricFrame I Y (n + 1)}
  {T' : MetricFrame I' S n} {F : QuaternionBundle T} {G : QuaternionBundle T'}
  {u : Bool → OpenPartialHomeomorph (ℝ × S) Y}

/-- **The slits are widened to discs.** -/
theorem IsPair.exists_widened [Nonempty Y] (h : IsPair u)
    (hu : ∀ b, G.cylinder.AgreesAlong F.toMetricBundle (u b)) :
    ∃ e : OpenPartialHomeomorph (ℝ × Y) (ℝ × Y),
      e.source = {q | ∀ b p, tube (u b) p = q → 1 < ‖toPlane p‖} ∧ e.target = (slits u)ᶜ ∧
      F.cylinder.AgreesAlong F.cylinder.toMetricBundle e ∧
      (∀ b p, 1 < ‖toPlane p‖ → ‖toPlane p‖ < Real.exp (2 * Real.pi) →
        e (tube (u b) p) = tube (u b) (planeMap fold p)) ∧
      (∀ q, (∀ b p, tube (u b) p = q → far ≤ ‖toPlane p‖) → e q = q) ∧
      ∀ q ∈ e.source, e q = q ∨ ∃ b p p', ‖toPlane p‖ < far ∧ ‖toPlane p'‖ < far ∧
        p'.2.2 = p.2.2 ∧ tube (u b) p = q ∧ tube (u b) p' = e q := by
  obtain ⟨g, hg, hg', hgs, hgs', hg1, hg2⟩ := exists_roundPlane
  have hfar : 1 < far := Real.one_lt_exp_iff.2 (by positivity)
  have hs {w : ℂ} (hw : 1 < ‖w‖) : w ∈ g.target := hg' ▸ hw
  have hsymm (w : ℂ) (hw : far ≤ ‖w‖) : g.symm w = w := by
    refine (congrArg g.symm (hg2 w hw)).symm.trans (g.left_inv (hg ▸ fun h => ?_))
    rw [← Complex.abs_im_eq_norm.2 h.1] at hw
    exact (hfar.trans_le hw).not_ge h.2
  let Φ (a : Bool × ℝ × ℝ × S) : ℝ × Y := tube (u a.1) a.2
  have hΦ : Injective Φ := fun a a' h1 => Prod.ext_iff.2 (h.tube_eq_iff.1 h1)
  let f : ℝ × Y → ℝ × Y := extend Φ (fun a => Φ (a.1, planeMap g.symm a.2)) id
  have hf (b : Bool) (p : ℝ × ℝ × S) : f (tube (u b) p) = tube (u b) (planeMap g.symm p) :=
    hΦ.extend_apply _ _ (b, p)
  have hf0 {q : ℝ × Y} (hq : q ∉ range Φ) : f q = q := extend_apply' _ _ _ hq
  have hplane (p : ℝ × ℝ × S) (hp : far ≤ ‖toPlane p‖) : planeMap g.symm p = p :=
    Prod.ext (congrArg Complex.im (hsymm _ hp)) (Prod.ext (congrArg Complex.re (hsymm _ hp)) rfl)
  have hK (a : ℝ) : IsClosed (Φ '' {p | ‖toPlane p.2‖ ≤ a}) := by
    have h1 : Φ '' {p | ‖toPlane p.2‖ ≤ a} =
        ⋃ b, tube (u b) '' (toPlane ⁻¹' Metric.closedBall 0 a) := by
      ext q
      simp [Φ]
    rw [h1]
    exact isClosed_iUnion_of_finite fun b => ((isCompact_preimage_toPlane
      (isCompact_closedBall 0 a)).image ((tube (u b)).continuousOn.comp_continuous continuous_id
        fun p => ⟨mem_univ _, h.mem_source b _⟩)).isClosed
  have hf' {q : ℝ × Y} (hq : q ∉ Φ '' {p | ‖toPlane p.2‖ < far}) : f q = q := by
    by_cases h1 : q ∈ range Φ
    · obtain ⟨⟨b, p⟩, rfl⟩ := h1
      have h2 : far ≤ ‖toPlane p‖ := not_lt.1 fun h => hq ⟨_, h, rfl⟩
      exact (hf b p).trans (congrArg _ (hplane p h2))
    · exact hf0 h1
  set U : Set (ℝ × Y) := {q | ∀ b p, tube (u b) p = q → 1 < ‖toPlane p‖}
  have hU : U = (Φ '' {p | ‖toPlane p.2‖ ≤ 1})ᶜ := by
    ext q
    exact ⟨fun hq ⟨p, hp, h1⟩ => (hq p.1 p.2 h1).not_ge hp,
      fun hq b p h1 => not_le.1 fun hp => hq ⟨(b, p), hp, h1⟩⟩
  have hcases {q : ℝ × Y} (hq : q ∈ U) : (∃ b p, 1 < ‖toPlane p‖ ∧ tube (u b) p = q) ∨
      q ∉ range Φ := by
    refine or_iff_not_imp_right.2 fun h1 => ?_
    obtain ⟨⟨b, p⟩, rfl⟩ := not_not.1 h1
    exact ⟨b, p, hq b p rfl, rfl⟩
  have hinj : InjOn f U := fun q hq q' hq' h1 => by
    rcases hcases hq with ⟨b, p, hp, rfl⟩ | hq <;> rcases hcases hq' with ⟨b', p', hp', rfl⟩ | hq'
    · rw [hf, hf, h.tube_eq_iff] at h1
      obtain ⟨rfl, h2⟩ := h1
      have h3 := g.symm.injOn (hs hp) (hs hp') (congrArg toPlane h2)
      exact congrArg _ (Prod.ext (congrArg Complex.im h3) (Prod.ext (congrArg Complex.re h3)
        (congrArg (fun p => p.2.2) h2)))
    · rw [hf, hf0 hq'] at h1
      exact absurd ⟨(b, _), h1⟩ hq'
    · rw [hf, hf0 hq] at h1
      exact absurd ⟨(b', _), h1.symm⟩ hq
    · rwa [hf0 hq, hf0 hq'] at h1
  have hloc : ∀ q ∈ U, F.cylinder.AgreesAt F.cylinder.toMetricBundle f q := fun q hq => by
    by_cases hq' : q ∈ Φ '' {p | ‖toPlane p.2‖ ≤ far}
    · obtain ⟨⟨b, p⟩, -, rfl⟩ := hq'
      have hp : 1 < ‖toPlane p‖ := hq b p rfl
      have h1 (p) := (agreesAlong_tube (hu b)).agreesAt (x := p) ⟨mem_univ _, h.mem_source b p.2⟩
      refine (h1 p).of_comp_eq ((h1 _).comp (G.toMetricBundle.agreesAt_planeMap (f := g.symm)
        (Manifold.isLocalDiffeomorphAt_of_symm_contMDiffOn g.symm hgs'.contMDiffOn hgs.contMDiffOn
          (hs hp)) (det_fderiv_pos hg' hgs hgs' hsymm hp))) (.of_forall fun p => hf b p)
    · refine (((MetricBundle.AgreesAlong.refl F.cylinder.toMetricBundle).agreesAt
        (x := q) trivial)).congr ?_
      filter_upwards [(hK far).isOpen_compl.mem_nhds hq'] with q' h1
      exact hf' fun ⟨p, hp, h2⟩ => h1 ⟨p, le_of_lt (show _ < far from hp), h2⟩
  obtain ⟨e, he, hef, hea⟩ := MetricBundle.exists_agreesAlong_of_agreesAt
    (hU ▸ (hK 1).isOpen_compl) hinj hloc
  have hslit {q : ℝ × Y} (hq : q ∈ slits u) : q ∈ range Φ := by
    obtain ⟨-, b, s, h1⟩ := hq
    exact ⟨(b, q.1, 0, s), Prod.ext rfl h1⟩
  refine ⟨e, he, ?_, hea, fun b p hp hp' => ?_, fun q hq => ?_, fun q hq => ?_⟩
  · rw [← e.image_source_eq_target, he]
    refine Subset.antisymm ?_ fun q hq => ?_
    · rintro _ ⟨q, hq, rfl⟩
      rw [hef]
      rcases hcases hq with ⟨b, p, hp, rfl⟩ | hq
      · rw [hf, mem_compl_iff, h.tube_mem_slits_iff]
        exact (hg ▸ g.map_target (hs hp) : g.symm (toPlane p) ∈ slitᶜ)
      · rw [hf0 hq]
        exact fun h1 => hq (hslit h1)
    · by_cases h1 : q ∈ range Φ
      · obtain ⟨⟨b, p⟩, rfl⟩ := h1
        have h1 : toPlane p ∈ g.source := hg ▸ fun h1 => hq (h.tube_mem_slits_iff.2 h1)
        refine ⟨tube (u b) (planeMap g p), fun b' p' h2 => ?_, ?_⟩
        · obtain ⟨rfl, rfl⟩ := h.tube_eq_iff.1 h2
          exact (hg' ▸ g.map_source h1 :)
        · rw [hef, hf]
          refine congrArg (tube (u b)) (Prod.ext ?_ (Prod.ext ?_ rfl))
          · exact congrArg Complex.im (g.left_inv h1)
          · exact congrArg Complex.re (g.left_inv h1)
      · exact ⟨q, fun b p h2 => absurd ⟨(b, p), h2⟩ h1, (hef q).trans (hf0 h1)⟩
  · have h1 : fold (toPlane p) ∈ g.source := hg ▸ fun h1 =>
      hp.ne' ((fold_mem_slit_iff (norm_pos_iff.1 (one_pos.trans hp))).1 h1)
    have h2 : g.symm (toPlane p) = fold (toPlane p) := by
      rw [← g.left_inv h1, hg1 _ hp hp']
    rw [hef, hf, planeMap, h2]
    rfl
  · refine (hef q).trans (hf' ?_)
    rintro ⟨⟨b, p⟩, hp, rfl⟩
    exact (hq b p rfl).not_gt hp
  · rw [hef]
    by_cases h1 : q ∈ Φ '' {p | ‖toPlane p.2‖ < far}
    · obtain ⟨⟨b, p⟩, hp, rfl⟩ := h1
      refine .inr ⟨b, p, planeMap g.symm p, hp, not_le.1 fun h2 => ?_, rfl, rfl, (hf b p).symm⟩
      rw [toPlane_planeMap] at h2
      have h3 := (hg2 _ h2).symm.trans (g.right_inv (hs (he.le hq b p rfl)))
      exact (h3 ▸ h2).not_gt hp
    · exact .inl (hf' h1)

end FurtherProofs.Orbifold.Join
