/-
Level functions of a body about the binding of an open book and of a page with a column.
-/
import Canon.Lemmas.HeegaardFloer.StandardZero
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Manifold.NormalisedField
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Comparison.Proofs.PageColumns

/-!
# Level functions for a body with a column

Let a body in an open book consist of a tube of the binding and of parts of the columns over the
page of angle `π`, so that a disc of that page is off the body.  The complement of the body and the
part of the manifold over half of the pages, with a column over a small disc, are the negative
sides of two functions.  Where the signs of the two differ there are directions in which both
functions grow, so that an isotopy carries the one side to the other.

## Main definitions

* `FurtherProofs.ContactClass.IsColumnBody`: the body.
* `FurtherProofs.ContactClass.IsPageColumn`: the column.
* `FurtherProofs.ContactClass.columnLevel`: its level function.

## Main results

* `FurtherProofs.ContactClass.IsSmoothTurn.exists_isPageColumn`: there is a column.
* `FurtherProofs.ContactClass.IsPageColumn.exists_vector`: the common directions.
-/

open Set Function Filter Metric ContactClass FarFloer.Contact
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.ContactClass

/-- A round function on the plane with support in the disc of radius `ε`, which decreases in all
directions from the origin and is at least one in the disc of half the area. -/
def dome (ε : ℝ) (z : ℂ) : ℝ := 2 * (1 - radialWeight (‖z‖ ^ 2 / ε ^ 2))

/-- The function is smooth. -/
theorem contDiff_dome (ε : ℝ) : ContDiff ℝ ∞ (dome ε) :=
  contDiff_const.mul (contDiff_const.sub (contDiff_radialWeight.comp
    ((contDiff_norm_sq ℝ).div_const _)))

/-- The function is not negative. -/
theorem dome_nonneg (ε : ℝ) (z : ℂ) : 0 ≤ dome ε z := by
  have h := radialWeight_mono (le_max_left (‖z‖ ^ 2 / ε ^ 2) 1)
  rw [radialWeight_of_one_le (le_max_right _ _)] at h
  rw [dome]
  linarith

/-- Off the disc the function vanishes. -/
theorem dome_eq_zero {ε : ℝ} (hε : 0 < ε) {z : ℂ} (hz : ε ≤ ‖z‖) : dome ε z = 0 := by
  rw [dome, radialWeight_of_one_le, sub_self, mul_zero]
  exact (one_le_div (by positivity)).2 (by gcongr)

/-- The function is at least one in the disc of half the area. -/
theorem one_le_dome_iff {ε : ℝ} (hε : 0 < ε) {z : ℂ} : 1 ≤ dome ε z ↔ ‖z‖ ≤ ε / Real.sqrt 2 := by
  have h0 : ‖z‖ ≤ ε / Real.sqrt 2 ↔ ‖z‖ ^ 2 / ε ^ 2 ≤ 1 / 2 := by
    rw [← sq_le_sq₀ (norm_nonneg z) (by positivity), div_pow, Real.sq_sqrt zero_le_two,
      div_le_iff₀ (by positivity)]
    constructor <;> intro h <;> linarith
  rw [h0, dome]
  set t := ‖z‖ ^ 2 / ε ^ 2
  refine ⟨fun h => ?_, fun h => by rw [radialWeight_of_le h]; linarith⟩
  by_contra! h1
  have h2 : 1 / 2 < radialWeight t := by
    rcases le_or_gt 1 t with h3 | h3
    · rw [radialWeight_of_one_le h3]
      norm_num
    · rw [radialWeight]
      nlinarith [Real.smoothTransition.nonneg (2 * t - 1)]
  linarith

/-- Along the rays the function decreases, with positive speed inside the disc. -/
theorem exists_hasDerivAt_dome {ε : ℝ} (hε : 0 < ε) (z : ℂ) : ∃ a ≤ 0,
    HasDerivAt (fun s : ℝ => dome ε ((1 + s : ℝ) * z)) a 0 ∧ (z ≠ 0 → ‖z‖ < ε → a < 0) := by
  have h1 : HasDerivAt (fun s : ℝ => (1 + s) ^ 2 * ‖z‖ ^ 2 / ε ^ 2) (2 * ‖z‖ ^ 2 / ε ^ 2) 0 := by
    have := ((((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2).mul_const (‖z‖ ^ 2)).div_const (ε ^ 2)
    simpa using this
  have h2 := (contDiff_radialWeight.differentiable (by simp)
    ((1 + (0 : ℝ)) ^ 2 * ‖z‖ ^ 2 / ε ^ 2)).hasDerivAt.comp (0 : ℝ) h1
  have h3 : (fun s : ℝ => dome ε ((1 + s : ℝ) * z)) =
      fun s => 2 * (1 - (radialWeight ∘ fun s : ℝ => (1 + s) ^ 2 * ‖z‖ ^ 2 / ε ^ 2) s) := by
    funext s
    rw [dome, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
    rfl
  refine ⟨_, ?_, h3 ▸ (h2.const_sub 1).const_mul 2, fun hz hzε => ?_⟩
  · have := (show Monotone radialWeight from fun _ _ => radialWeight_mono).deriv_nonneg
      (x := (1 + (0 : ℝ)) ^ 2 * ‖z‖ ^ 2 / ε ^ 2)
    have h4 : 0 ≤ 2 * ‖z‖ ^ 2 / ε ^ 2 := by positivity
    nlinarith [mul_nonneg this h4]
  · have h5 : 0 < ‖z‖ := norm_pos_iff.2 hz
    have h4 : 0 < 2 * ‖z‖ ^ 2 / ε ^ 2 := by positivity
    have h6 := deriv_radialWeight_pos (r := (1 + (0 : ℝ)) ^ 2 * ‖z‖ ^ 2 / ε ^ 2) (by
      rw [add_zero, one_pow, one_mul, div_lt_one (by positivity)]
      gcongr)
    nlinarith [mul_pos h6 h4]

/-- A linear form that is nowhere positive on an open set and does not vanish is negative there. -/
theorem neg_of_forall_nonpos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {l : E →L[ℝ] ℝ}
    (h0 : l ≠ 0) {U : Set E} (hU : IsOpen U) (h : ∀ v ∈ U, l v ≤ 0) {v : E} (hv : v ∈ U) :
    l v < 0 := by
  refine (h v hv).lt_of_ne fun h1 => ?_
  obtain ⟨w, hw⟩ : ∃ w, 0 < l w := by
    obtain ⟨w, hw⟩ := DFunLike.ne_iff.1 h0
    rcases lt_or_gt_of_ne hw with hw | hw
    · exact ⟨-w, by rw [map_neg]; exact neg_pos.2 hw⟩
    · exact ⟨w, hw⟩
  have h2 : Tendsto (fun t : ℝ => v + t • w) (𝓝[>] 0) (𝓝 v) :=
    ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 v
      (by simp)).mono_left nhdsWithin_le_nhds
  obtain ⟨t, ht, ht0⟩ := ((h2.eventually (hU.mem_nhds hv)).and self_mem_nhdsWithin).exists
  have h3 := h _ ht
  rw [map_add, map_smul, h1, zero_add, smul_eq_mul] at h3
  exact absurd (mul_pos ht0 hw) (not_lt.2 h3)

/-- The derivative at a zero is not negative if the function is not negative to the right. -/
theorem nonneg_of_hasDerivAt {f : ℝ → ℝ} {a : ℝ} (hf : HasDerivAt f a 0) (h0 : f 0 = 0)
    (h : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 ≤ f s) : 0 ≤ a := by
  refine ge_of_tendsto ((hasDerivAt_iff_tendsto_slope_zero.1 hf).mono_left
    (nhdsWithin_mono (0 : ℝ) fun t (ht : t ∈ Ioi (0 : ℝ)) => ne_of_gt ht)) ?_
  filter_upwards [h, self_mem_nhdsWithin] with t ht ht0
  rw [zero_add, h0, sub_zero, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.2 (le_of_lt ht0)) ht

/-- At the boundary of a solid cylinder on which it is not positive a function with a zero there
grows outward, if its differential does not vanish. -/
theorem fderiv_pos_of_nonpos {K : ℝ × ℂ → ℝ} {p : ℝ × ℂ} (hK : DifferentiableAt ℝ K p)
    (hd : fderiv ℝ K p ≠ 0) (hp : K p = 0) (hp0 : p.2 ≠ 0)
    (h : ∀ᶠ q in 𝓝 p, ‖q.2‖ ≤ ‖p.2‖ → K q ≤ 0) : 0 < fderiv ℝ K p (0, p.2) := by
  have hU : IsOpen {v : ℝ × ℂ | (inner ℝ p.2 v.2 : ℝ) < 0} :=
    isOpen_lt (continuous_const.inner continuous_snd) continuous_const
  have h1 := neg_of_forall_nonpos hd hU (v := (0, -p.2)) (fun v hv => ?_) (by
    rw [mem_ofPred_eq, inner_neg_right, real_inner_self_eq_norm_sq, neg_lt_zero]
    exact pow_pos (norm_pos_iff.2 hp0) 2)
  · rw [show ((0 : ℝ), -p.2) = -(0, p.2) by simp, map_neg] at h1
    linarith
  · have h2 : HasDerivAt (fun t : ℝ => K (p + t • v)) (fderiv ℝ K p v) 0 := by
      have h3 : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
      refine HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => p + t • v) (0 : ℝ) ?_ h3
      simpa using hK.hasFDerivAt
    have h4 : ∀ᶠ t in 𝓝[>] (0 : ℝ), K (p + t • v) ≤ 0 := by
      have h5 : Tendsto (fun t : ℝ => p + t • v) (𝓝[>] 0) (𝓝 p) :=
        ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 p
          (by simp)).mono_left nhdsWithin_le_nhds
      have h6 : Tendsto (fun t : ℝ => 2 * inner ℝ p.2 v.2 + t * ‖v.2‖ ^ 2) (𝓝[>] 0)
          (𝓝 (2 * inner ℝ p.2 v.2)) :=
        ((continuous_const.add (continuous_id.mul continuous_const)).tendsto' 0 _
          (by simp)).mono_left nhdsWithin_le_nhds
      filter_upwards [h5.eventually h, self_mem_nhdsWithin,
        h6.eventually_lt_const (show 2 * inner ℝ p.2 v.2 < 0 by
          have : (inner ℝ p.2 v.2 : ℝ) < 0 := hv
          linarith)] with t ht ht0 ht1
      refine ht ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_)
      rw [Prod.snd_add, Prod.smul_snd, norm_add_sq_real, inner_smul_right, norm_smul, mul_pow,
        Real.norm_eq_abs, sq_abs]
      have ht0' : 0 < t := ht0
      nlinarith [mul_neg_of_pos_of_neg ht0' ht1]
    exact neg_nonneg.1 (nonneg_of_hasDerivAt h2.neg (by simpa using hp)
      (h4.mono fun t ht => neg_nonneg.2 ht))

section Body

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- A curve through a point has a velocity there, which gives the derivatives of functions. -/
theorem exists_velocity {γ : ℝ → M} {x : M} (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) γ 0)
    (h0 : γ 0 = x) : ∃ v : TangentSpace (𝓡 3) x, ∀ f : M → ℝ,
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x →
        HasDerivAt (fun s => f (γ s)) (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x v) 0 := by
  subst h0
  refine ⟨mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ 0 (1 : ℝ), fun f hf =>
    Manifold.hasDerivAt_comp_of_hasMFDerivAt hf (hγ.hasMFDerivAt.congr_mfderiv ?_)⟩
  exact ContinuousLinearMap.ext_ring (one_smul ℝ _).symm

variable {L : Knot.Link (𝓡 3) M 1} {π : M → ℂ} {T : Knot.Tube L} {H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}

/-- The function `k` is not negative on a body that consists of the tube of radius `r` about the
binding and of parts of the columns over the page of angle `π`, symmetric about the page.  The
part of the page off the body is the unit disc of the chart `g`. -/
structure IsColumnBody (π : M → ℂ) (T : Knot.Tube L) (H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (g : ℂ → M)
    (r : ℝ) (k : M → ℝ) : Prop where
  /-- The function is smooth. -/
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k
  /-- Its zero level is regular. -/
  mfderiv_ne_zero : ∀ x, k x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k x ≠ 0
  /-- The radius is positive. -/
  radius_pos : 0 < r
  /-- The radius is less than one. -/
  radius_lt_one : r < 1
  /-- The closed tube lies in the body. -/
  tube_nonneg : ∀ s w, ‖w‖ ≤ r → 0 ≤ k (T 0 (s, w))
  /-- The open tube lies in its interior. -/
  tube_pos : ∀ s w, ‖w‖ < r → 0 < k (T 0 (s, w))
  /-- From a quarter turn on nothing else does. -/
  mem_tube : ∀ x ∉ ⋃ i, range (L i), 0 ≤ (π x).re → 0 ≤ k x → ∃ s w, ‖w‖ ≤ r ∧ T 0 (s, w) = x
  /-- Off the tube the boundary moves into the body when the pages turn towards the page. -/
  turn_pos : ∀ x ∉ ⋃ i, range (L i), k x = 0 → (π x).im ≠ 0 → (∀ s w, ‖w‖ ≤ r → T 0 (s, w) ≠ x) →
    ∃ a > 0, HasDerivAt (fun s : ℝ => k (H (SignType.sign (π x).im * s) x)) a 0
  /-- The columns over the disc miss the interior of the body. -/
  disc_nonpos : ∀ z, ‖z‖ ≤ 1 → ∀ s ∈ Ioo (-Real.pi) Real.pi, k (H s (g z)) ≤ 0
  /-- The disc is the rest of the page. -/
  exists_disc : ∀ x ∈ openPage L π, k x ≤ 0 → ∃ z, ‖z‖ ≤ 1 ∧ g z = x
  /-- The centre of the disc is off the closed unit tube. -/
  center_notMem : g 0 ∉ T.closedTube

namespace IsColumnBody

variable {g : ℂ → M} {r : ℝ} {k : M → ℝ} (hk : IsColumnBody π T H g r k)
include hk

/-- Along a local diffeomorphism the differential of the function does not vanish at the zeros. -/
theorem fderiv_comp_ne_zero {e : ℝ × ℂ → M} {p : ℝ × ℂ}
    (he : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ e p) (hp : k (e p) = 0) :
    DifferentiableAt ℝ (k ∘ e) p ∧ fderiv ℝ (k ∘ e) p ≠ 0 := by
  have hd := he.contMDiffAt.mdifferentiableAt (by simp)
  have hkd := hk.contMDiff.mdifferentiableAt (x := e p) (by simp)
  have h1 := hkd.comp p hd
  refine ⟨mdifferentiableAt_iff_differentiableAt.1 h1, fun h0 => hk.mfderiv_ne_zero _ hp ?_⟩
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨w, rfl⟩ := (he.mfderivToContinuousLinearEquiv (by simp)).surjective v
  rw [← mfderiv_eq_fderiv] at h0
  exact (mfderiv_comp_apply p hkd hd w).symm.trans (DFunLike.congr_fun h0 w)

variable (h : IsSmoothTurn π T H)
include h

/-- At the boundary the function does not decrease when the pages turn towards the page of angle
`π`. -/
theorem exists_turn_nonneg {x : M} (hx : x ∉ ⋃ i, range (L i)) (h0 : k x = 0)
    (him : (π x).im ≠ 0) :
    ∃ a ≥ 0, HasDerivAt (fun s : ℝ => k (H (SignType.sign (π x).im * s) x)) a 0 := by
  by_cases hT : ∃ s w, ‖w‖ ≤ r ∧ T 0 (s, w) = x
  · obtain ⟨s, w, hw, hsw⟩ := hT
    set σ : ℝ := ↑(SignType.sign (π x).im)
    have hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun s : ℝ => k (H (σ * s) x) :=
      hk.contMDiff.comp (h.contMDiff.comp
        ((contDiff_const.mul contDiff_id).contMDiff.prodMk contMDiff_const))
    have hd := (hγ.contDiff.differentiable (by simp) 0).hasDerivAt
    refine ⟨_, nonneg_of_hasDerivAt hd (by rw [mul_zero, h.turn_zero, h0])
      (Eventually.of_forall fun t => ?_), hd⟩
    rw [← hsw, h.rotation 0 (s, w) (hw.trans hk.radius_lt_one.le)]
    exact hk.tube_nonneg _ _ (by rwa [norm_mul, Circle.norm_coe, one_mul])
  · push Not at hT
    obtain ⟨a, ha, hd⟩ := hk.turn_pos x hx h0 him hT
    exact ⟨a, ha.le, hd⟩

variable (hg : IsPageChart L π g)
include hg

/-- The columns over the open disc are off the body. -/
theorem disc_neg [IsManifold (𝓡 3) ∞ M] {z : ℂ} (hz : ‖z‖ < 1) {s : ℝ}
    (hs : s ∈ Ioo (-Real.pi) Real.pi) : k (H s (g z)) < 0 := by
  refine (hk.disc_nonpos z hz.le s hs).lt_of_ne fun h0 => hk.mfderiv_ne_zero _ h0 ?_
  have h1 : H s (g z) = turnBox H g (Real.tan (s / 2), z) := by
    rw [turnBox, Real.arctan_tan (by linarith [hs.1]) (by linarith [hs.2]),
      mul_div_cancel₀ _ two_ne_zero]
  have h2 : IsLocalMin (fun x => -k x) (H s (g z)) := by
    have h3 : turnBox H g '' {p | ‖p.2‖ < 1} ∈ 𝓝 (H s (g z)) := by
      rw [h1]
      exact ((h.isLocalDiffeomorph_turnBox hg).isOpenMap _ (isOpen_lt (by fun_prop)
        continuous_const)).mem_nhds (mem_image_of_mem _ hz)
    filter_upwards [h3]
    rintro _ ⟨p, hp, rfl⟩
    rw [h0, neg_zero]
    exact neg_nonneg.2 (hk.disc_nonpos p.2 (le_of_lt hp) _ (two_mul_arctan_mem p.1))
  have h4 := Manifold.mfderiv_eq_zero_of_isLocalMin hk.contMDiff.neg h2
  rw [show (fun x => -k x) = -k from rfl, mfderiv_neg] at h4
  exact neg_eq_zero.1 h4

/-- At the edge of the disc the function grows outward. -/
theorem disc_growth [IsManifold (𝓡 3) ∞ M] {z : ℂ} (hz : ‖z‖ = 1) (h0 : k (g z) = 0) :
    ∃ a > 0, HasDerivAt (fun s : ℝ => k (g ((1 + s : ℝ) * z))) a 0 := by
  have he : ∀ z, turnBox H g (0, z) = g z := fun z => by
    rw [turnBox, Real.arctan_zero, mul_zero, h.turn_zero]
  obtain ⟨h1, h2⟩ := hk.fderiv_comp_ne_zero (h.isLocalDiffeomorph_turnBox hg (0, z))
    (by rw [he, h0])
  have h3 := fderiv_pos_of_nonpos h1 h2 (by rw [comp_apply, he, h0])
    (norm_pos_iff.1 (hz.symm ▸ one_pos)) (Eventually.of_forall fun q hq =>
      hk.disc_nonpos q.2 (hq.trans hz.le) _ (two_mul_arctan_mem q.1))
  have h4 : HasDerivAt (fun s : ℝ => ((0 : ℝ), ((1 + s : ℝ) : ℂ) * z)) (0, z) 0 := by
    have := ((((hasDerivAt_id (0 : ℝ)).const_add 1).ofReal_comp).mul_const z)
    exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (by simpa using this)
  refine ⟨_, h3, ?_⟩
  have h5 := HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => ((0 : ℝ), ((1 + s : ℝ) : ℂ) * z))
    (0 : ℝ) (l := k ∘ turnBox H g) (l' := fderiv ℝ (k ∘ turnBox H g) (0, z))
    (by simpa using h1.hasFDerivAt) h4
  exact h5.congr_of_eventuallyEq (Eventually.of_forall fun s => by simp only [comp_apply, he])

omit h hg in
/-- At the boundary of the tube the function grows inward. -/
theorem tube_growth [IsManifold (𝓡 3) ∞ M] {s : ℝ} {w : ℂ} (hw : ‖w‖ ≤ r) (hw0 : w ≠ 0)
    (h0 : k (T 0 (s, w)) = 0) :
    ∃ a > 0, HasDerivAt (fun t : ℝ => k (T 0 (s, (1 - t : ℝ) * w))) a 0 := by
  have he : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (T 0) (s, w) :=
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun q => T.contMDiff_self 0 q)
      (T.mfderiv_self_bijective 0 (s, w))
  obtain ⟨h1, h2⟩ := hk.fderiv_comp_ne_zero he h0
  have h3 := fderiv_pos_of_nonpos (K := -(k ∘ T 0)) h1.neg (by rwa [fderiv_neg, neg_ne_zero])
    (by rw [Pi.neg_apply, comp_apply, h0, neg_zero]) hw0 (Eventually.of_forall fun q hq =>
      neg_nonpos.2 (hk.tube_nonneg q.1 q.2 (hq.trans hw)))
  have h4 : HasDerivAt (fun t : ℝ => (s, ((1 - t : ℝ) : ℂ) * w)) (0, -w) 0 := by
    have := ((((hasDerivAt_id (0 : ℝ)).const_sub 1).ofReal_comp).mul_const w)
    exact (hasDerivAt_const (0 : ℝ) s).prodMk (by simpa using this)
  have h5 := HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (s, ((1 - t : ℝ) : ℂ) * w))
    (0 : ℝ) (l := k ∘ T 0) (l' := fderiv ℝ (k ∘ T 0) (s, w)) (by simpa using h1.hasFDerivAt) h4
  refine ⟨_, ?_, h5⟩
  rw [fderiv_neg, neg_apply] at h3
  rwa [show ((0 : ℝ), -w) = -(0, w) by simp, map_neg]

end IsColumnBody

/-- The negative real part of the book function grows when the pages turn towards the page of
angle `π`. -/
theorem IsSmoothTurn.hasDerivAt_re_bookFunction (h : IsSmoothTurn π T H) {x : M}
    (hx : x ∉ ⋃ i, range (L i)) (him : (π x).im ≠ 0) : ∃ a > 0,
      HasDerivAt (fun s : ℝ => -(bookFunction π T (H (SignType.sign (π x).im * s) x)).re) a 0 := by
  set σ : ℝ := ↑(SignType.sign (π x).im)
  set F := bookFunction π T x
  have h1 : HasDerivAt (fun s : ℝ => -((Circle.exp (σ * s) : ℂ) * F).re) (σ * F.im) 0 := by
    have h2 : HasDerivAt (fun s : ℝ => (Circle.exp (σ * s) : ℂ) * F) ((σ * Complex.I) * F) 0 := by
      have := (((((hasDerivAt_id (0 : ℝ)).const_mul σ).ofReal_comp).mul_const
        Complex.I).cexp).mul_const F
      simpa [Circle.coe_exp] using this
    have h3 := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2).neg
    refine h3.congr_deriv ?_
    simp [Complex.mul_re]
  obtain ⟨h2, h3⟩ := h.bookFunction_eq hx
  refine ⟨σ * F.im, ?_, ?_⟩
  · have h4 := congrArg Complex.im h2
    rw [Complex.im_ofReal_mul] at h4
    rw [h4, mul_left_comm, sign_mul_self]
    exact mul_pos (norm_pos_iff.2 h3) (abs_pos.2 him)
  · refine h1.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    simp only [h.bookFunction_turn]
    rfl

/-- The page with a column, as a level of a function: the book function and the function `c` of the
column, stretched near the page of angle `π`. -/
def columnLevel (π : M → ℂ) (T : Knot.Tube L) (c m : M → ℝ) (l ν : ℝ) (x : M) : ℝ :=
  Real.exp (l * Real.smoothTransition (-(bookFunction π T x).re / ν) * m x) *
    (-(bookFunction π T x).re - c x)

/-- The derivative of the level function along a curve. -/
theorem hasDerivAt_columnLevel {γ : ℝ → M} {c m : M → ℝ} {l ν a b e : ℝ}
    (hf : HasDerivAt (fun s => -(bookFunction π T (γ s)).re) a 0)
    (hc : HasDerivAt (fun s => c (γ s)) b 0)
    (hq : HasDerivAt (fun s => l * Real.smoothTransition (-(bookFunction π T (γ s)).re / ν) *
      m (γ s)) e 0) :
    HasDerivAt (fun s => columnLevel π T c m l ν (γ s))
      (Real.exp (l * Real.smoothTransition (-(bookFunction π T (γ 0)).re / ν) * m (γ 0)) *
        (e * (-(bookFunction π T (γ 0)).re - c (γ 0)) + (a - b))) 0 :=
  (hq.exp.mul (hf.sub hc)).congr_deriv (by rw [Pi.sub_apply]; ring)

/-- A curve along which two functions grow gives a vector along which they do. -/
theorem exists_vector_of_curve {k k' : M → ℝ} {γ : ℝ → M} {x : M}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) γ 0) (h0 : γ 0 = x)
    (hk : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) k x) (hk' : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) k' x)
    (h1 : ∃ a > 0, HasDerivAt (fun s => k' (γ s)) a 0)
    (h2 : k x = 0 → ∃ a > 0, HasDerivAt (fun s => k (γ s)) a 0) :
    ∃ v : TangentSpace (𝓡 3) x, (0 : ℝ) < mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k' x v ∧
      (k x = 0 → (0 : ℝ) < mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k x v) := by
  obtain ⟨v, hv⟩ := exists_velocity hγ h0
  obtain ⟨a, ha, h1⟩ := h1
  refine ⟨v, (hv k' hk').unique h1 ▸ ha, fun hx => ?_⟩
  obtain ⟨b, hb, h2⟩ := h2 hx
  exact (hv k hk).unique h2 ▸ hb

/-- The function `c` is the height of a column over a small disc of the chart `g` of the page of
angle `π`, off the closed tubes; `m` is the square of the radius of the chart near the unit disc.
Both are constant along the turn of the pages up to more than a quarter turn.  The numbers `ν`, `l`
belong to the level function `columnLevel`. -/
structure IsPageColumn (π : M → ℂ) (T : Knot.Tube L) (H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (g : ℂ → M)
    (ε ν l : ℝ) (c m : M → ℝ) : Prop where
  /-- The disc has a positive radius. -/
  pos : 0 < ε
  /-- The disc lies in the unit disc. -/
  lt_one : ε < 1
  /-- It is off the closed tubes. -/
  notMem : ∀ z, ‖z‖ ≤ ε → g z ∉ T.closedTube
  /-- The height is smooth. -/
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ c
  /-- It is not negative. -/
  nonneg : ∀ x, 0 ≤ c x
  /-- In the chart it is round. -/
  apply_chart : ∀ z, c (g z) = dome ε z
  /-- It is constant along the turn. -/
  apply_turn : ∀ x ∈ openPage L π, ∀ s, |s| ≤ 2 * Real.arctan 2 → c (H s x) = c x
  /-- It has its support in the columns over the disc. -/
  exists_of_mem : ∀ x ∈ tsupport c, ∃ s ∈ Ioo (-Real.pi) Real.pi, ∃ z, ‖z‖ ≤ ε ∧ H s (g z) = x
  /-- The square of the radius is smooth. -/
  contMDiff_sq : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ m
  /-- It is not negative. -/
  sq_nonneg : ∀ x, 0 ≤ m x
  /-- In the chart it is the square of the radius. -/
  sq_chart : ∀ z, ‖z‖ ≤ 2 → m (g z) = ‖z‖ ^ 2
  /-- It is constant along the turn. -/
  sq_turn : ∀ x ∈ openPage L π, ∀ s, |s| ≤ 2 * Real.arctan 2 → m (H s x) = m x
  /-- The first number is positive. -/
  bound_pos : 0 < ν
  /-- It bounds the book function on the unit disc. -/
  bound_lt : ∀ z, ‖z‖ ≤ 1 → ν < -(bookFunction π T (g z)).re
  /-- The second number is positive. -/
  factor_pos : 0 < l
  /-- It is large for the radial derivative of the book function. -/
  deriv_lt : ∀ z, ‖z‖ ≤ 1 → ∀ a, HasDerivAt
    (fun s : ℝ => -(bookFunction π T (g ((1 + s : ℝ) * z))).re) a 0 → |a| < 2 * l * ε ^ 2 * ν

/-- There is a column over a small disc about the centre of a chart. -/
theorem IsSmoothTurn.exists_isPageColumn [IsManifold (𝓡 3) ∞ M] [T2Space M]
    (h : IsSmoothTurn π T H) {g : ℂ → M} (hg : IsPageChart L π g) (h0 : g 0 ∉ T.closedTube) :
    ∃ ε ν l c m, IsPageColumn π T H g ε ν l c m := by
  have hgc : Continuous g := hg.contMDiff.continuous
  obtain ⟨δ, hδ, hδT⟩ := Metric.isOpen_iff.1
    (T.isCompact_closedTube.isClosed.isOpen_compl.preimage hgc) 0 h0
  set ε := min (δ / 2) (1 / 2) with hε
  have hε0 : 0 < ε := lt_min (half_pos hδ) one_half_pos
  have hsupp : tsupport (dome ε) ⊆ closedBall 0 ε := closure_minimal (fun z hz => by
    by_contra h1
    exact hz (dome_eq_zero hε0 (not_le.1 fun h2 => h1 (mem_closedBall_zero_iff.2 h2)).le))
      isClosed_closedBall
  obtain ⟨c, hc, hc0, hcg, hct, hcs⟩ := h.exists_columnFunction hg (contDiff_dome ε)
    ((isCompact_closedBall (0 : ℂ) ε).of_isClosed_subset (isClosed_tsupport _) hsupp)
    (dome_nonneg ε)
  let β : ContDiffBump (0 : ℂ) := ⟨2, 3, by norm_num, by norm_num⟩
  obtain ⟨m, hm, hm0, hmg, hmt, -⟩ := h.exists_columnFunction hg (ζ := fun z => ‖z‖ ^ 2 * β z)
    ((contDiff_norm_sq ℝ).mul β.contDiff) β.hasCompactSupport.mul_left
    fun z => mul_nonneg (sq_nonneg _) β.nonneg
  let f : ℂ → ℝ := fun z => -(bookFunction π T (g z)).re
  have hf : ContDiff ℝ ∞ f := (Complex.reCLM.contDiff.contMDiff.comp
    (h.contMDiff_bookFunction.comp hg.contMDiff)).contDiff.neg
  have hf0 : ∀ z, 0 < f z := fun z => by
    obtain ⟨h1, h2⟩ := h.bookFunction_eq (hg.mem_page z).2
    show 0 < -(bookFunction π T (g z)).re
    rw [h1, (hg.mem_page z).1, mul_neg_one, Complex.neg_re, neg_neg, Complex.ofReal_re]
    exact norm_pos_iff.2 h2
  obtain ⟨z₀, -, hz₀⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMinOn
    ⟨0, mem_closedBall_self zero_le_one⟩ hf.continuous.continuousOn
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (f := fun z => fderiv ℝ f z z)
    ((hf.continuous_fderiv (by simp)).clm_apply continuous_id).continuousOn
  set ν := f z₀ / 2 with hν
  have hν0 : 0 < ν := half_pos (hf0 z₀)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (mem_closedBall_self zero_le_one))
  refine ⟨ε, ν, (C + 1) / (2 * ε ^ 2 * ν), c, m, hε0, (min_le_right _ _).trans_lt (by norm_num),
    fun z hz => hδT (mem_ball_zero_iff.2 ((hz.trans (min_le_left _ _)).trans_lt (half_lt_self hδ))),
    hc, hc0, hcg, hct, fun x hx => ?_, hm, hm0, fun z hz => ?_, hmt, hν0, fun z hz => ?_,
    by positivity, fun z hz a ha => ?_⟩
  · obtain ⟨s, hs, z, hz, rfl⟩ := hcs x hx
    exact ⟨s, hs, z, mem_closedBall_zero_iff.1 (hsupp hz), rfl⟩
  · rw [hmg, β.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hz), mul_one]
  · exact (half_lt_self (hf0 z₀)).trans_le (hz₀ (mem_closedBall_zero_iff.2 hz))
  · have h1 : HasDerivAt (fun s : ℝ => ((1 + s : ℝ) : ℂ) * z) z 0 := by
      have := ((((hasDerivAt_id (0 : ℝ)).const_add 1).ofReal_comp).mul_const z)
      simpa using this
    have h2 := HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => ((1 + s : ℝ) : ℂ) * z) (0 : ℝ)
      (l := f) (l' := fderiv ℝ f z) (by
        simpa using (hf.differentiable (by simp) z).hasFDerivAt) h1
    rw [ha.unique h2, show 2 * ((C + 1) / (2 * ε ^ 2 * ν)) * ε ^ 2 * ν = C + 1 by field_simp]
    exact (hC z (mem_closedBall_zero_iff.2 hz)).trans_lt (lt_add_one C)

/-- The sign of the level function. -/
theorem exists_columnLevel_eq (π : M → ℂ) (T : Knot.Tube L) (c m : M → ℝ) (l ν : ℝ) (x : M) :
    ∃ a > 0, columnLevel π T c m l ν x = a * (-(bookFunction π T x).re - c x) :=
  ⟨_, Real.exp_pos _, rfl⟩

/-- The turn of the pages keeps the closed tubes. -/
theorem IsSmoothTurn.turn_mem_closedTube (h : IsSmoothTurn π T H) {x : M} (hx : x ∈ T.closedTube)
    (t : ℝ) : H t x ∈ T.closedTube := by
  obtain ⟨i, p, ⟨-, hp⟩, rfl⟩ := mem_iUnion.1 hx
  rw [h.rotation i p (mem_closedBall_zero_iff.1 hp)]
  exact mem_iUnion.2 ⟨i, _, ⟨mem_univ _, by simpa using hp⟩, rfl⟩

namespace IsPageColumn

variable {g : ℂ → M} {r ε ν l : ℝ} {k c m : M → ℝ} (hp : IsPageColumn π T H g ε ν l c m)
  (h : IsSmoothTurn π T H)
include hp h

/-- The column misses the closed tubes. -/
theorem eq_zero_of_mem {x : M} (hx : x ∈ T.closedTube) : c x = 0 := by
  by_contra h0
  obtain ⟨s, -, z, hz, rfl⟩ := hp.exists_of_mem x (subset_tsupport _ h0)
  have h1 := h.turn_mem_closedTube hx (-s)
  rw [← h.add, neg_add_cancel, h.turn_zero] at h1
  exact hp.notMem z hz h1

/-- The exponent of the level function is smooth. -/
theorem contMDiff_exponent [T2Space M] : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x =>
    l * Real.smoothTransition (-(bookFunction π T x).re / ν) * m x :=
  (contMDiff_const.mul (Real.smoothTransition.contDiff.contMDiff.comp
    ((Complex.reCLM.contDiff.contMDiff.comp h.contMDiff_bookFunction).neg.div_const ν))).mul
      hp.contMDiff_sq

/-- The level function of the column is smooth. -/
theorem contMDiff_columnLevel [T2Space M] :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (columnLevel π T c m l ν) :=
  (Real.contDiff_exp.contMDiff.comp (hp.contMDiff_exponent h)).mul
    ((Complex.reCLM.contDiff.contMDiff.comp h.contMDiff_bookFunction).neg.sub hp.contMDiff)

variable [IsManifold (𝓡 3) ∞ M] (hg : IsPageChart L π g) (hk : IsColumnBody π T H g r k)
include hg hk

/-- Between the levels the level function of the column grows when the pages turn towards the page
of angle `π`. -/
theorem exists_hasDerivAt_turn {x : M} (hx : x ∉ ⋃ i, range (L i)) (him : (π x).im ≠ 0)
    (hkk : k x * columnLevel π T c m l ν x ≤ 0) : ∃ a > 0, HasDerivAt
      (fun s : ℝ => columnLevel π T c m l ν (H (SignType.sign (π x).im * s) x)) a 0 := by
  obtain ⟨a, ha, hf⟩ := h.hasDerivAt_re_bookFunction hx him
  set σ : ℝ := ↑(SignType.sign (π x).im)
  obtain ⟨b, hb, hlev⟩ := exists_columnLevel_eq π T c m l ν x
  have h0 : H (σ * 0) x = x := by rw [mul_zero, h.turn_zero]
  have hre : (bookFunction π T x).re = ‖bookFunction π T x‖ * (π x).re := by
    have h1 := congrArg Complex.re (h.bookFunction_eq hx).1
    rwa [Complex.re_ofReal_mul] at h1
  have hn : 0 < ‖bookFunction π T x‖ := norm_pos_iff.2 (h.bookFunction_eq hx).2
  have hcont : Continuous fun s : ℝ => H (σ * s) x :=
    h.contMDiff.continuous.comp ((continuous_const.mul continuous_id).prodMk continuous_const)
  rcases le_or_gt (π x).re 0 with hre0 | hre0
  · -- up to a quarter turn the functions are constant along the turn
    set t := (-π x).arg
    have hq : H (-t) x ∈ openPage L π := h.turn_back hx
    set q := H (-t) x
    have ht : |t| ≤ Real.pi / 2 := Complex.abs_arg_le_pi_div_two_iff.2 (by simpa using hre0)
    have hqs : ∀ s, H (σ * s) x = H (σ * s + t) q := fun s => by
      rw [h.add, ← h.add t, add_neg_cancel, h.turn_zero]
    have hsmall : ∀ᶠ s in 𝓝 (0 : ℝ), |σ * s + t| ≤ 2 * Real.arctan 2 := by
      have h1 : Real.pi / 4 < Real.arctan 2 := by
        rw [← Real.arctan_one]
        exact Real.arctan_strictMono one_lt_two
      have h2 : ContinuousAt (fun s : ℝ => |σ * s + t|) 0 := by fun_prop
      exact (h2.eventually_lt_const (by beta_reduce; rw [mul_zero, zero_add]; linarith)).mono
        fun s hs => hs.le
    have hc0 : HasDerivAt (fun s => c (H (σ * s) x)) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (c q)).congr_of_eventuallyEq <| hsmall.mono fun s hs => by
        beta_reduce
        rw [hqs, hp.apply_turn q hq _ hs]
    have hst : HasDerivAt (fun s => Real.smoothTransition
        (-(bookFunction π T (H (σ * s) x)).re / ν)) (deriv Real.smoothTransition
          (-(bookFunction π T (H (σ * 0) x)).re / ν) * (a / ν)) 0 :=
      (Real.smoothTransition.contDiff.differentiable (n := 1) one_ne_zero _).hasDerivAt.comp
        (0 : ℝ) (hf.div_const ν)
    have hq0 : HasDerivAt (fun s => l * Real.smoothTransition
        (-(bookFunction π T (H (σ * s) x)).re / ν) * m (H (σ * s) x)) _ 0 :=
      ((hst.const_mul l).mul_const (m q)).congr_of_eventuallyEq <| hsmall.mono fun s hs => by
        beta_reduce
        rw [hqs, hp.sq_turn q hq _ hs]
    refine ⟨_, ?_, hasDerivAt_columnLevel hf hc0 hq0⟩
    refine mul_pos (Real.exp_pos _)
      (add_pos_of_nonneg_of_pos (mul_nonneg ?_ ?_) (by rwa [sub_zero]))
    · exact mul_nonneg (mul_nonneg hp.factor_pos.le (mul_nonneg
        Real.smoothTransition.monotone.deriv_nonneg (div_pos ha hp.bound_pos).le)) (hp.sq_nonneg _)
    · rw [h0]
      rcases eq_or_ne (c x) 0 with hcx | hcx
      · rw [hcx, hre]
        nlinarith
      · obtain ⟨s, hs, z, hz, rfl⟩ := hp.exists_of_mem x (subset_tsupport _ hcx)
        have h1 := hk.disc_neg h hg (hz.trans_lt hp.lt_one) hs
        have h2 := nonneg_of_mul_nonpos_right hkk h1
        rw [hlev] at h2
        exact nonneg_of_mul_nonneg_right h2 hb
  · -- later the point lies in the tube
    have hfx : -(bookFunction π T x).re < 0 := by
      rw [hre]
      exact neg_neg_of_pos (mul_pos hn hre0)
    have hlx : columnLevel π T c m l ν x < 0 := by
      rw [hlev]
      exact mul_neg_of_pos_of_neg hb (by linarith [hp.nonneg x])
    obtain ⟨s, w, hw, rfl⟩ := hk.mem_tube x hx hre0.le (nonneg_of_mul_nonpos_left hkk hlx)
    have hopen : T 0 (s, w) ∈ T.openTube := mem_iUnion.2 ⟨0, (s, w), ⟨mem_univ _,
      mem_ball_zero_iff.2 (hw.trans_lt hk.radius_lt_one)⟩, rfl⟩
    have hev := hcont.continuousAt.eventually_mem (x := (0 : ℝ))
      (by rw [h0]; exact T.isOpen_openTube.mem_nhds hopen)
    have hc0 : HasDerivAt (fun s' => c (H (σ * s') (T 0 (s, w)))) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq <| hev.mono fun s hs =>
        hp.eq_zero_of_mem h (T.closedTube_eq ▸ Or.inl hs)
    have hq0 : HasDerivAt (fun s' => l * Real.smoothTransition
        (-(bookFunction π T (H (σ * s') (T 0 (s, w)))).re / ν) * m (H (σ * s') (T 0 (s, w)))) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq <|
        (hf.continuousAt.eventually_lt_const (u := 0) (by beta_reduce; rwa [h0])).mono
          fun s hs => by
          beta_reduce
          rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hs.le
            hp.bound_pos.le), mul_zero, zero_mul]
    exact ⟨_, mul_pos (Real.exp_pos _) (by rwa [zero_mul, zero_add, sub_zero]),
      hasDerivAt_columnLevel hf hc0 hq0⟩

/-- **Between the levels there are directions in which both functions grow.** -/
theorem exists_vector [T2Space M] {x : M} (hkk : k x * columnLevel π T c m l ν x ≤ 0) :
    ∃ v : TangentSpace (𝓡 3) x,
      (0 : ℝ) < mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (columnLevel π T c m l ν) x v ∧
        (k x = 0 → (0 : ℝ) < mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k x v) := by
  have hkd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) k x := hk.contMDiff.mdifferentiableAt (by simp)
  have hld : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (columnLevel π T c m l ν) x :=
    (hp.contMDiff_columnLevel h).mdifferentiableAt (by simp)
  obtain ⟨b, hb, hlev⟩ := exists_columnLevel_eq π T c m l ν x
  -- curves in the tube
  have htube : ∀ (s : ℝ) (w u : ℂ), ‖w‖ < 1 → T 0 (s, w) = x → ∀ a,
      HasDerivAt (fun t : ℝ => -(radialMap (w + t * u)).re) a 0 → 0 < a →
      (-(bookFunction π T x).re ≠ 0 → -(bookFunction π T x).re < 0) →
      (k x = 0 → ∃ a > 0, HasDerivAt (fun t : ℝ => k (T 0 (s, w + t * u))) a 0) →
      ∃ v : TangentSpace (𝓡 3) x,
        (0 : ℝ) < mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (columnLevel π T c m l ν) x v ∧
          (k x = 0 → (0 : ℝ) < mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k x v) := by
    rintro s w u hw rfl a ha ha0 hfx hkx
    have h0 : T 0 (s, w + ((0 : ℝ) : ℂ) * u) = T 0 (s, w) := by simp
    have hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun t : ℝ => T 0 (s, w + t * u) :=
      (T.contMDiff_self 0).comp (contDiff_const.prodMk (contDiff_const.add
        (Complex.ofRealCLM.contDiff.mul contDiff_const))).contMDiff
    have hopen : T 0 (s, w) ∈ T.openTube := mem_iUnion.2 ⟨0, (s, w), ⟨mem_univ _,
      mem_ball_zero_iff.2 hw⟩, rfl⟩
    have hc0 : HasDerivAt (fun t : ℝ => c (T 0 (s, w + t * u))) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq <|
        (hγ.continuous.continuousAt.eventually_mem (by
          rw [h0]; exact T.isOpen_openTube.mem_nhds hopen)).mono fun t ht =>
          hp.eq_zero_of_mem h (T.closedTube_eq ▸ Or.inl ht)
    have hf : HasDerivAt (fun t : ℝ => -(bookFunction π T (T 0 (s, w + t * u))).re) a 0 :=
      ha.congr_of_eventuallyEq (Eventually.of_forall fun t => by
        beta_reduce
        rw [bookFunction_apply])
    have hq : DifferentiableAt ℝ (fun t : ℝ => l * Real.smoothTransition
        (-(bookFunction π T (T 0 (s, w + t * u))).re / ν) * m (T 0 (s, w + t * u))) 0 :=
      (((hp.contMDiff_exponent h).comp hγ).contDiff.differentiable (by simp)) 0
    refine exists_vector_of_curve (hγ.mdifferentiableAt (by simp)) h0 hkd hld
      ⟨_, ?_, hasDerivAt_columnLevel hf hc0 hq.hasDerivAt⟩ hkx
    refine mul_pos (Real.exp_pos _) (add_pos_of_nonneg_of_pos (le_of_eq ?_) (by rwa [sub_zero]))
    rw [h0, hp.eq_zero_of_mem h (T.closedTube_eq ▸ Or.inl hopen), sub_zero]
    rcases eq_or_ne (-(bookFunction π T (T 0 (s, w))).re) 0 with hfx0 | hfx0
    · rw [hfx0, mul_zero]
    · have he : (fun t : ℝ => l * Real.smoothTransition
          (-(bookFunction π T (T 0 (s, w + t * u))).re / ν) * m (T 0 (s, w + t * u))) =ᶠ[𝓝 0]
            fun _ => 0 :=
        (hf.continuousAt.eventually_lt_const (u := 0) (by beta_reduce; rw [h0]; exact hfx hfx0)
          ).mono fun t ht => by
            beta_reduce
            rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ht.le
              hp.bound_pos.le), mul_zero, zero_mul]
      rw [he.deriv_eq, deriv_const, zero_mul]
  by_cases hx : x ∈ ⋃ i, range (L i)
  · -- on the binding the book function grows
    obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hx
    obtain rfl := Subsingleton.elim i 0
    have h0 : T 0 (s, 0) = L 0 s := T.core 0 s
    refine htube s 0 (-1) (by simp) h0 1 ?_ one_pos (fun h1 => absurd ?_ h1) fun h1 => absurd h1 ?_
    · refine (hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_half_pos] with t ht
      rw [zero_add, radialMap_of_le (by simpa using ht)]
      simp
    · rw [← h0, bookFunction_apply, radialMap_of_le (by simp)]
      simp
    · rw [← h0]
      exact (hk.tube_pos s 0 (by simpa using hk.radius_pos)).ne'
  by_cases him : (π x).im = 0
  · have hsq : (π x).re * (π x).re = 1 := by
      have h1 := (h.angle x hx).2.1
      rw [← sq, ← Complex.sq_norm_sub_sq_im, h1, him]
      norm_num
    have hre : (bookFunction π T x).re = ‖bookFunction π T x‖ * (π x).re := by
      have h1 := congrArg Complex.re (h.bookFunction_eq hx).1
      rwa [Complex.re_ofReal_mul] at h1
    have hn : 0 < ‖bookFunction π T x‖ := norm_pos_iff.2 (h.bookFunction_eq hx).2
    rcases mul_self_eq_one_iff.1 hsq with h1 | h1
    · -- on the page of angle zero the disc coordinate of the tube does it
      rw [h1, mul_one] at hre
      have hlx : columnLevel π T c m l ν x < 0 := by
        rw [hlev]
        exact mul_neg_of_pos_of_neg hb (by linarith [hp.nonneg x])
      obtain ⟨s, w, hw, hsw⟩ := hk.mem_tube x hx (h1.symm ▸ zero_le_one)
        (nonneg_of_mul_nonpos_left hkk hlx)
      have hw0 : w ≠ 0 := by
        rintro rfl
        exact hx (mem_iUnion.2 ⟨0, s, (T.core 0 s).symm.trans hsw⟩)
      have hwr : 0 < w.re := by
        have h2 := h.angle_tube 0 s w hw0
        rw [hsw] at h2
        have h3 := congrArg Complex.re h2
        rw [h1, Complex.div_ofReal_re] at h3
        have h4 : 0 < ‖w‖ := norm_pos_iff.2 hw0
        have h5 : w.re = ‖w‖ := by field_simp at h3; linarith
        exact h5 ▸ h4
      obtain ⟨a, -, ha, hfd⟩ := exists_fderiv_radialMap_self hw0
      refine htube s w (-w) (hw.trans_lt hk.radius_lt_one) hsw (a * w.re) ?_
        (mul_pos (ha (hw.trans_lt hk.radius_lt_one)) hwr) (fun _ => by linarith) fun h2 => ?_
      · have h2 : HasDerivAt (fun t : ℝ => w + t * -w) (-w) 0 := by
          have := (((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const (-w)).const_add w
          simpa using this
        have h3 := HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => w + t * -w) (0 : ℝ)
          (l := radialMap) (l' := fderiv ℝ radialMap w) (by
            simpa using (contDiff_radialMap.differentiable (by simp) w).hasFDerivAt) h2
        refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h3).neg.congr_deriv ?_
        rw [map_neg, hfd]
        simp
      · obtain ⟨a, ha, h3⟩ := hk.tube_growth hw hw0 (by rw [hsw, h2])
        refine ⟨a, ha, h3.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)⟩
        beta_reduce
        congr 3
        push_cast
        ring
    · -- on the page of angle `π` the radius of the chart does it
      have hpage : x ∈ openPage L π := ⟨Complex.ext (by simpa using h1) (by simpa using him), hx⟩
      rw [h1, mul_neg_one] at hre
      obtain ⟨z, hz, hzx, hcx⟩ : ∃ z, ‖z‖ ≤ 1 ∧ g z = x ∧ c x ≤ -(bookFunction π T x).re := by
        have hcol : ∀ x, c x ≠ 0 → k x < 0 := fun x hcx => by
          obtain ⟨s, hs, z, hz, rfl⟩ := hp.exists_of_mem x (subset_tsupport _ hcx)
          exact hk.disc_neg h hg (hz.trans_lt hp.lt_one) hs
        have hle : k x ≤ 0 := by
          by_contra! h2
          have h3 := nonpos_of_mul_nonpos_right hkk h2
          rw [hlev] at h3
          have h4 := nonpos_of_mul_nonpos_right h3 hb
          exact (hcol x (by linarith)).not_gt h2
        obtain ⟨z, hz, hzx⟩ := hk.exists_disc x hpage hle
        refine ⟨z, hz, hzx, ?_⟩
        rcases eq_or_ne (c x) 0 with h2 | h2
        · rw [h2, hre, neg_neg]
          exact hn.le
        · have h3 := nonneg_of_mul_nonpos_right hkk (hcol x h2)
          rw [hlev] at h3
          linarith [nonneg_of_mul_nonneg_right h3 hb]
      subst hzx
      have hpole : ∀ z, g z ∉ T.closedTube → -(bookFunction π T (g z)).re = 1 := fun z hz => by
        rw [bookFunction_of_notMem h.angle_tube hz, (hg.mem_page z).1]
        simp
      have hz0 : z ≠ 0 := by
        rintro rfl
        rw [hpole 0 (hp.notMem 0 (by simpa using hp.pos.le)), hp.apply_chart, dome, norm_zero,
          zero_pow two_ne_zero, zero_div, radialWeight_of_le one_half_pos.le] at hcx
        norm_num at hcx
      have h0 : g ((1 + (0 : ℝ) : ℝ) * z) = g z := by simp
      have hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun s : ℝ => g ((1 + s : ℝ) * z) :=
        hg.contMDiff.comp ((Complex.ofRealCLM.contDiff.comp (contDiff_const.add contDiff_id)).mul
          contDiff_const).contMDiff
      have hnorm : Tendsto (fun s : ℝ => ‖((1 + s : ℝ) : ℂ) * z‖) (𝓝 0) (𝓝 ‖z‖) := by
        have : Continuous fun s : ℝ => ‖((1 + s : ℝ) : ℂ) * z‖ := by fun_prop
        exact this.tendsto' 0 _ (by simp)
      have hf : DifferentiableAt ℝ
          (fun s : ℝ => -(bookFunction π T (g ((1 + s : ℝ) * z))).re) 0 :=
        ((Complex.reCLM.contDiff.contMDiff.comp h.contMDiff_bookFunction).neg.comp
          hγ).contDiff.differentiable (by simp) 0
      replace hf := hf.hasDerivAt
      obtain ⟨b', hb', hdome, hdome'⟩ := exists_hasDerivAt_dome hp.pos z
      have hc : HasDerivAt (fun s : ℝ => c (g ((1 + s : ℝ) * z))) b' 0 :=
        hdome.congr_of_eventuallyEq (Eventually.of_forall fun s => hp.apply_chart _)
      have hq : HasDerivAt (fun s : ℝ => l * Real.smoothTransition
          (-(bookFunction π T (g ((1 + s : ℝ) * z))).re / ν) * m (g ((1 + s : ℝ) * z)))
          (l * (2 * ‖z‖ ^ 2)) 0 := by
        have h2 : HasDerivAt (fun s : ℝ => l * ((1 + s) ^ 2 * ‖z‖ ^ 2)) (l * (2 * ‖z‖ ^ 2)) 0 := by
          have := ((((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2).mul_const (‖z‖ ^ 2)).const_mul l
          simpa using this
        refine h2.congr_of_eventuallyEq ?_
        filter_upwards [hnorm.eventually_le_const (hz.trans_lt one_lt_two),
          hf.continuousAt.eventually_const_lt (u := ν) (by
            beta_reduce; rw [h0]; exact hp.bound_lt z hz)] with s hs hs'
        rw [Real.smoothTransition.one_of_one_le ((one_le_div hp.bound_pos).2 hs'.le), mul_one,
          hp.sq_chart _ hs, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
      refine exists_vector_of_curve (hγ.mdifferentiableAt (by simp)) h0 hkd hld
        ⟨_, mul_pos (Real.exp_pos _) ?_, hasDerivAt_columnLevel hf hc hq⟩ fun h2 => ?_
      · rw [h0]
        have h3 : 0 ≤ l * (2 * ‖z‖ ^ 2) := mul_nonneg hp.factor_pos.le (by positivity)
        rcases lt_or_ge ‖z‖ ε with hzε | hzε
        · have h4 : (fun s : ℝ => -(bookFunction π T (g ((1 + s : ℝ) * z))).re) =ᶠ[𝓝 0]
              fun _ => 1 := (hnorm.eventually_le_const hzε).mono fun s hs =>
            hpole _ (hp.notMem _ hs)
          rw [h4.deriv_eq, deriv_const]
          nlinarith [mul_nonneg h3 (sub_nonneg.2 hcx), hdome' hz0 hzε]
        · rw [hp.apply_chart, dome_eq_zero hp.pos hzε]
          have h4 := (abs_lt.1 (hp.deriv_lt z hz _ hf)).1
          have h5 := hp.bound_lt z hz
          have h6 : l * (2 * ε ^ 2) ≤ l * (2 * ‖z‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (by nlinarith [hp.pos]) hp.factor_pos.le
          nlinarith [mul_le_mul h6 h5.le hp.bound_pos.le h3]
      · refine hk.disc_growth h hg (le_antisymm hz (not_lt.1 fun h3 => ?_)) h2
        have h4 := hk.disc_neg h hg h3 (s := 0) ⟨by linarith [Real.pi_pos], Real.pi_pos⟩
        rw [h.turn_zero, h2] at h4
        exact lt_irrefl _ h4
  · -- off the two pages the turn does it
    obtain ⟨a, ha, hla⟩ := hp.exists_hasDerivAt_turn h hg hk hx him hkk
    set σ : ℝ := ↑(SignType.sign (π x).im)
    have hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun s : ℝ => H (σ * s) x :=
      h.contMDiff.comp ((contDiff_const.mul contDiff_id).contMDiff.prodMk contMDiff_const)
    have h0 : H (σ * 0) x = x := by rw [mul_zero, h.turn_zero]
    obtain ⟨v, hv⟩ := exists_velocity (hγ.mdifferentiableAt (x := 0) (by simp)) h0
    have hv' := (hv _ hld).unique hla
    by_cases hkx : k x = 0
    · obtain ⟨a', ha', hka⟩ := hk.exists_turn_nonneg h hx hkx him
      have h1 : (0 : ℝ) ≤ mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k x v := (hv _ hkd).unique hka ▸ ha'
      obtain ⟨w, hw⟩ : ∃ w : TangentSpace (𝓡 3) x, (0 : ℝ) < mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k x w := by
        obtain ⟨w, hw⟩ := DFunLike.ne_iff.1 (hk.mfderiv_ne_zero x hkx)
        rcases lt_or_gt_of_ne (α := ℝ) hw with hw | hw
        · exact ⟨-w, by rw [map_neg]; exact neg_pos.2 hw⟩
        · exact ⟨w, hw⟩
      set A : ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (columnLevel π T c m l ν) x w
      have hd : 0 < a / (|A| + 1) / 2 := by positivity
      refine ⟨v + (a / (|A| + 1) / 2) • w, ?_, fun _ => ?_⟩
      · rw [map_add, map_smul, hv']
        have h3 : a / (|A| + 1) / 2 * |A| < a := by
          rw [div_div, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith [abs_nonneg A]
        have h4 : -(a / (|A| + 1) / 2 * |A|) ≤ a / (|A| + 1) / 2 * A := by
          nlinarith [neg_abs_le A]
        exact lt_of_lt_of_le (by linarith) (add_le_add_right h4 a)
      · rw [map_add, map_smul]
        exact add_pos_of_nonneg_of_pos h1 (mul_pos hd hw)
    · exact ⟨v, hv'.symm ▸ ha, fun h1 => absurd h1 hkx⟩

end IsPageColumn

end Body

end FurtherProofs.ContactClass

end
