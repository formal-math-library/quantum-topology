/-
The handlebody with rounded corners is a smooth domain.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Handlebody.Corners
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Handlebody.Domain

/-!
# Charts of the rounded body

A homeomorphism of a thickening that is the rounding map in the coordinates at the corners, and a
local diffeomorphism off them, carries the body to a set with a flattening chart at each point.
Its faces are exactly the points off the interior.

## Main definitions

* `Handlebody.Thickening.cornerSet`: the corners.
* `Handlebody.Thickening.IsRounding`: the properties of the homeomorphism.

## Main results

* `Handlebody.Thickening.exists_isRounding`: it exists.
* `Handlebody.Thickening.exists_rounded_chart`: the charts.
-/

noncomputable section

open Set Metric Filter Function Module
open scoped Manifold ContDiff Topology

open Kirby

namespace HandleCalculus.Handlebody

/-- A property that holds near a point in a parametrisation holds near the image. -/
theorem eventually_of_isLocalDiffeomorphAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {H H' : Type*} [TopologicalSpace H]
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'} {M N : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N] {e : M → N}
    {q : M} (he : IsLocalDiffeomorphAt I J ∞ e q) {P : N → Prop} (h : ∀ᶠ y in 𝓝 q, P (e y)) :
    ∀ᶠ z in 𝓝 (e q), P z := by
  have h2 : he.localInverse (e q) = q :=
    he.localInverse_left_inv he.localInverse_mem_target
  have ht : Tendsto he.localInverse (𝓝 (e q)) (𝓝 q) := by
    simpa only [h2] using he.localInverse_contMDiffAt.continuousAt.tendsto
  filter_upwards [ht.eventually h, he.localInverse.open_source.mem_nhds
    he.localInverse_mem_source] with z hz hzs
  rwa [he.localInverse_right_inv hzs] at hz

/-- The image of an open set under a map that is a local diffeomorphism on it is open. -/
theorem isOpen_image_of_isLocalDiffeomorphAt {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {H H' : Type*} [TopologicalSpace H]
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'} {M N : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N] {e : M → N}
    {U : Set M} (hU : IsOpen U) (he : ∀ x ∈ U, IsLocalDiffeomorphAt I J ∞ e x) :
    IsOpen (e '' U) :=
  isOpen_iff_mem_nhds.2 (by
    rintro _ ⟨x, hx, rfl⟩
    exact eventually_of_isLocalDiffeomorphAt (he x hx)
      (eventually_of_mem (hU.mem_nhds hx) fun y hy => mem_image_of_mem e hy))

variable {n m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {T : Knot.Tube L} {f : Fin m ↪ Fin n} {S : Set ℂ} {ε δ : ℝ}

/-- The function that cuts out the rounded body at a corner. -/
def roundedFun {ι κ : Type*} (i : ι ⊕ κ) (q : ℂ × ℂ) : ℝ :=
  cornerSign i * (HandleRounding.wCoord q + CornerRounding.profile (HandleRounding.uCoord q))

/-- The rounded function is smooth with nonzero differential on a box about the torus. -/
theorem roundedFun_spec {ι κ : Type*} (i : ι ⊕ κ) {q : ℂ × ℂ}
    (hq : q ∈ torusBox) :
    ContDiffAt ℝ ∞ (roundedFun i) q ∧ fderiv ℝ (roundedFun i) q ≠ 0 := by
  obtain ⟨⟨h1, -⟩, h3, -⟩ := mem_torusBox_iff.1 hq
  have n1 : q.1 ≠ 0 := HandleRounding.ne_zero_of_lt_norm h1
  have n2 : q.2 ≠ 0 := HandleRounding.ne_zero_of_lt_norm h3
  have hsm : ContDiffAt ℝ ∞ (roundedFun i) q :=
    contDiffAt_const.mul (((HandleRounding.contDiffAt_norm_fst n1).sub
      (HandleRounding.contDiffAt_norm_snd n2)).add (CornerRounding.contDiff_profile.contDiffAt.comp
        q (((HandleRounding.contDiffAt_norm_fst n1).add
          (HandleRounding.contDiffAt_norm_snd n2)).sub contDiffAt_const)))
  refine ⟨hsm, fun h0 => ?_⟩
  -- along this line the sum of the radii is constant and the difference grows at rate two
  have hγ : HasDerivAt (fun t : ℝ => ((1 + t * ‖q.1‖⁻¹) • q.1, (1 - t * ‖q.2‖⁻¹) • q.2))
      (‖q.1‖⁻¹ • q.1, (-‖q.2‖⁻¹) • q.2) 0 := by
    refine HasDerivAt.prodMk ?_ ?_
    · simpa using (((hasDerivAt_id (0 : ℝ)).mul_const ‖q.1‖⁻¹).const_add 1).smul_const q.1
    · simpa using (((hasDerivAt_id (0 : ℝ)).mul_const ‖q.2‖⁻¹).const_sub 1).smul_const q.2
  have hd := ((hsm.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hγ
    (by simp))
  have hl : (fun t : ℝ => roundedFun i ((1 + t * ‖q.1‖⁻¹) • q.1, (1 - t * ‖q.2‖⁻¹) • q.2))
      =ᶠ[𝓝 0] fun t => roundedFun i q + cornerSign i * (2 * t) := by
    filter_upwards [eventually_gt_nhds (show (-(1 / 2) : ℝ) < 0 by norm_num),
      eventually_lt_nhds (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht ht'
    have e1 : ‖(1 + t * ‖q.1‖⁻¹) • q.1‖ = ‖q.1‖ + t := by
      rw [norm_smul, Real.norm_of_nonneg, add_mul, one_mul, mul_assoc,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 n1), mul_one]
      rw [← div_eq_mul_inv]
      have : -1 ≤ t / ‖q.1‖ := by rw [le_div_iff₀ (by linarith)]; linarith
      linarith
    have e2 : ‖(1 - t * ‖q.2‖⁻¹) • q.2‖ = ‖q.2‖ - t := by
      rw [norm_smul, Real.norm_of_nonneg, sub_mul, one_mul, mul_assoc,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 n2), mul_one]
      rw [← div_eq_mul_inv]
      have : t / ‖q.2‖ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    simp only [roundedFun, HandleRounding.wCoord, HandleRounding.uCoord, e1, e2]
    rw [show ‖q.1‖ + t + (‖q.2‖ - t) - 2 = ‖q.1‖ + ‖q.2‖ - 2 by ring]
    ring
  have hl' : HasDerivAt (fun t : ℝ => roundedFun i q + cornerSign i * (2 * t))
      (cornerSign i * 2) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).const_mul (cornerSign i)).const_add
      (roundedFun i q)
  have e := (hd.congr_of_eventuallyEq hl.symm).unique hl'
  rw [h0] at e
  rcases i with i | i <;> simp [cornerSign] at e

/-- A point of the ball on the sphere and on the neighbourhood of a dot lies on the torus of
the dot. -/
theorem exists_dotCoords_eq (hS : IsDotConfiguration S ε) {a : ℂ} (ha : a ∈ S)
    {p : EuclideanSpace ℝ (Fin 4)} (hp : ‖p‖ = 1) (hpa : ‖secondCoord p - a‖ = ε) :
    ∃ q : ℂ × ℂ, ‖q.1‖ = 1 ∧ ‖q.2‖ = 1 ∧ dotCoords a ε q = p := by
  obtain ⟨-, hε, hin, -⟩ := hS
  have hw : ‖secondCoord p‖ < 1 := by
    linarith [norm_sub_norm_le (secondCoord p) a, hin a ha]
  obtain ⟨ζ, -, hζ⟩ := exists_overDisc_eq hp.le
  refine ⟨(ζ, ((ε⁻¹ : ℝ) : ℂ) * (secondCoord p - a)),
    (norm_overDisc_eq_one_iff (q := (ζ, secondCoord p)) hw).1 (hζ.symm ▸ hp), ?_, ?_⟩
  · rw [norm_mul, Complex.norm_real, hpa, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ hε.ne']
  · simp only [dotCoords]
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hε.ne', Complex.ofReal_one, one_mul,
      add_sub_cancel]
    exact hζ

namespace Thickening

variable (Θ : Thickening T f)

/-- The corners of the body. -/
def cornerSet (S : Set ℂ) (ε δ : ℝ) : Set Θ.space.carrier :=
  ⋃ i, Θ.cornerCoords S ε δ i '' {q | ‖q.1‖ = 1 ∧ ‖q.2‖ = 1}

/-- A homeomorphism that is the rounding map in the coordinates at the corners, and a local
diffeomorphism off the corners. -/
structure IsRounding (S : Set ℂ) (ε δ : ℝ) (ρ : Θ.space.carrier ≃ₜ Θ.space.carrier) : Prop where
  apply_eq : ∀ i, ∀ q ∈ torusBox,
    ρ (Θ.cornerCoords S ε δ i q) = Θ.cornerCoords S ε δ i (HandleRounding.roundCorner q)
  eq_self : ∀ x ∉ ⋃ i, Θ.cornerCoords S ε δ i '' torusCore, ρ x = x
  isLocalDiffeomorphAt : ∀ x ∉ Θ.cornerSet S ε δ, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ ρ x

variable {Θ} (h : IsHollowData T f S ε) (hr : IsHollowRadius T f S ε δ)

include h hr

/-- The rounding exists. -/
theorem exists_isRounding : ∃ ρ, Θ.IsRounding S ε δ ρ := by
  have := h.isDotConfiguration.1.to_subtype
  obtain ⟨h1, h2, -⟩ := Θ.cornerCoords_spec h hr
  obtain ⟨ρ, hρ, hid, hld⟩ := exists_cornerMove h1 h2
  exact ⟨ρ, hρ, hid, fun x hx => hld x fun i q _ hq1 hq2 e =>
    hx (mem_iUnion.2 ⟨i, q, ⟨hq1, hq2⟩, e⟩)⟩

variable {ρ : Θ.space.carrier ≃ₜ Θ.space.carrier} (hρ : Θ.IsRounding S ε δ ρ)

include hρ

/-- At a corner the rounded body is cut out by the rounded function. -/
theorem exists_chart_of_corner {y : Θ.space.carrier} (hy : y ∈ Θ.cornerSet S ε δ) :
    ∃ c : Manifold.SubdomainChart 4 (ρ '' Θ.body S ε),
      ρ y ∈ c.toFlat.source ∧ c.toFlat (ρ y) 0 = 0 := by
  obtain ⟨i, q, ⟨hq1, hq2⟩, rfl⟩ := mem_iUnion.1 hy
  have hq : q ∈ torusBox := mem_torusBox_iff.2
    ⟨⟨by rw [hq1]; norm_num, by rw [hq1]; norm_num⟩, by rw [hq2]; norm_num, by rw [hq2]; norm_num⟩
  obtain ⟨he, -, hbody⟩ := Θ.cornerCoords_spec h hr
  rw [hρ.apply_eq i q hq]
  have hq' := roundCorner_mem_torusBox_iff.2 hq
  have h0 : roundedFun i (HandleRounding.roundCorner q) = 0 := by
    rw [roundedFun, HandleRounding.wCoord_roundCorner, HandleRounding.uCoord_roundCorner,
      show HandleRounding.uCoord q = 0 by rw [HandleRounding.uCoord, hq1, hq2]; norm_num,
      show HandleRounding.wCoord q = 0 by rw [HandleRounding.wCoord, hq1, hq2, sub_self]]
    have h2 := CornerRounding.lift_neg_abs 0
    rw [abs_zero, neg_zero] at h2
    rw [h2, neg_add_cancel, mul_zero]
  refine HandleCalculus.SubdomainChart.exists_of_regular
    (by rw [finrank_prod, Complex.finrank_real_complex]) (he i _ hq')
    (eventually_of_mem (isOpen_torusBox.mem_nhds hq')
      fun z hz => (roundedFun_spec i hz).1) h0 (roundedFun_spec i hq').2 ?_
  filter_upwards [isOpen_torusBox.mem_nhds hq'] with z hz
  obtain ⟨z', rfl⟩ := HandleRounding.surjective_roundCorner z
  have hz' := roundCorner_mem_torusBox_iff.1 hz
  rw [← hρ.apply_eq i z' hz', ρ.injective.mem_set_image, hbody i z' hz']
  exact (roundCorner_sign_iff i z').symm

omit h hr in
/-- Off the corners a regular face of the body stays one. -/
theorem exists_chart_of_face {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (hV : finrank ℝ V = 4) {e : V → Θ.space.carrier} {q : V}
    (he : IsLocalDiffeomorphAt 𝓘(ℝ, V) (𝓡 4) ∞ e q) (hc : e q ∉ Θ.cornerSet S ε δ) {F : V → ℝ}
    (hF : ∀ᶠ y in 𝓝 q, ContDiffAt ℝ ∞ F y) (h0 : F q = 0) (hdF : fderiv ℝ F q ≠ 0)
    (hK : ∀ᶠ y in 𝓝 q, e y ∈ Θ.body S ε ↔ 0 ≤ F y) :
    ∃ c : Manifold.SubdomainChart 4 (ρ '' Θ.body S ε),
      ρ (e q) ∈ c.toFlat.source ∧ c.toFlat (ρ (e q)) 0 = 0 :=
  HandleCalculus.SubdomainChart.exists_of_regular (e := ρ ∘ e) hV
    (he.comp (𝓡 4) _ (hρ.isLocalDiffeomorphAt _ hc)) hF h0 hdF
    (hK.mono fun _ hy => (ρ.injective.mem_set_image).trans hy)

/-- A point of a bidisc is inside the body, or on a face where the rounded body has a flattening
chart. -/
theorem rounded_handle_cases {j : Fin m} {q : ℂ × ℂ}
    (hq : q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) :
    (Θ.handle j q ∈ interior (Θ.body S ε) ∧ ‖q.2‖ < 1) ∨ (‖q.2‖ = 1 ∧
      ∃ c : Manifold.SubdomainChart 4 (ρ '' Θ.body S ε),
        ρ (Θ.handle j q) ∈ c.toFlat.source ∧ c.toFlat (ρ (Θ.handle j q)) 0 = 0) := by
  have hb := mem_handleBox_of_mem_bidisc hq
  have hbn : ∀ᶠ z : ℂ × ℂ in 𝓝 q, z ∈ handleBox :=
    (isOpen_ball.prod isOpen_ball).mem_nhds hb
  have hq1 : ‖q.1‖ ≤ 1 := mem_closedBall_zero_iff.1 hq.1
  have hq2 : ‖q.2‖ ≤ 1 := mem_closedBall_zero_iff.1 hq.2
  have hzone : ∀ᶠ z : ℂ × ℂ in 𝓝 q, ‖z.1‖ < 1 ∨ |‖z.1‖ - 1| < δ ∧ ‖z.2‖ ≤ 9 / 8 := by
    rcases hq1.lt_or_eq with h1 | h1
    · exact (continuous_fst.norm.continuousAt.eventually_lt_const h1).mono fun z hz => Or.inl hz
    · filter_upwards [((continuous_fst.norm.sub continuous_const).abs.continuousAt
        (x := q)).eventually_lt_const
          (show |‖q.1‖ - 1| < δ by simpa [h1] using hr.pos),
        continuous_snd.norm.continuousAt.eventually_lt_const
          (show ‖q.2‖ < 9 / 8 by linarith)] with z h1 h2
      exact Or.inr ⟨h1, h2.le⟩
  have hiff : ∀ᶠ z in 𝓝 q, Θ.handle j z ∈ Θ.body S ε ↔ 1 ≤ ‖z.1‖ ∨ ‖z.2‖ ≤ 1 := by
    filter_upwards [hbn, hzone] with z hz hz' using Θ.handle_mem_body_iff hr hz hz'
  rcases hq2.lt_or_eq with h2 | h2
  · refine Or.inl ⟨mem_interior_iff_mem_nhds.2 (eventually_of_isLocalDiffeomorphAt
      (Θ.isLocalDiffeomorphAt_handle j q hb) ?_), h2⟩
    filter_upwards [hiff, continuous_snd.norm.continuousAt.eventually_lt_const h2] with z hz hz'
    exact hz.2 (Or.inr hz'.le)
  refine Or.inr ⟨h2, ?_⟩
  rcases hq1.lt_or_eq with h1 | h1
  · have hc : Θ.handle j q ∉ Θ.cornerSet S ε δ := by
      intro hc
      obtain ⟨i | a, z, ⟨hz1, hz2⟩, e⟩ := mem_iUnion.1 hc
      · have hs : cornerStretch δ z = z := by
          simp [cornerStretch, radialStretch, hz1, hz2]
        simp only [cornerCoords, Sum.elim_inl, hs] at e
        obtain ⟨-, rfl⟩ := Θ.handle_eq i j z (mem_handleBox_of_mem_bidisc
          ⟨mem_closedBall_zero_iff.2 hz1.le, mem_closedBall_zero_iff.2 hz2.le⟩) q hb e
        linarith
      · have hs : cornerStretch δ z = z := by
          simp [cornerStretch, radialStretch, hz1, hz2]
        simp only [cornerCoords, Sum.elim_inr, hs] at e
        obtain ⟨ha', -⟩ := Θ.eq_of_ball_eq_handle (norm_overDisc_le_one
          (q := (z.1, (a : ℂ) + ε * z.2)) hz1.le (by
            refine (norm_add_le _ _).trans ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h.isDotConfiguration.2.1.le,
              hz2, mul_one]
            linarith [h.isDotConfiguration.2.2.1 a a.2])) hq e
        linarith
    have hne : q.2 ≠ 0 := norm_pos_iff.1 (h2 ▸ one_pos)
    refine exists_chart_of_face hρ (by rw [finrank_prod, Complex.finrank_real_complex])
      (Θ.isLocalDiffeomorphAt_handle j q hb) hc (F := fun z => 1 - ‖z.2‖ ^ 2)
      (Eventually.of_forall fun z => contDiffAt_const.sub (contDiffAt_snd.norm_sq ℝ))
      (by rw [h2]; norm_num) (fun hd => ?_) ?_
    · have hF : HasFDerivAt (fun z : ℂ × ℂ => 1 - ‖z.2‖ ^ 2) _ q :=
        ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℂ) (F := ℂ) (p := q)).norm_sq).const_sub 1
      rw [hF.fderiv] at hd
      have := congrArg (fun L : (ℂ × ℂ) →L[ℝ] ℝ => L (0, q.2)) hd
      simp [h2] at this
    · filter_upwards [hiff, continuous_fst.norm.continuousAt.eventually_lt_const h1] with z hz hz'
      rw [hz, sub_nonneg, sq_le_one_iff₀ (norm_nonneg _)]
      exact or_iff_right (not_le.2 hz')
  · refine exists_chart_of_corner h hr hρ (mem_iUnion.2 ⟨Sum.inl j, q, ⟨h1, h2⟩, ?_⟩)
    simp [cornerCoords, cornerStretch, radialStretch, h1, h2]

/-- A point of the hollow ball in no bidisc is inside the body, or on a face where the rounded
body has a flattening chart. -/
theorem rounded_ball_cases {p : EuclideanSpace ℝ (Fin 4)} (hp : p ∈ hollowBall S ε)
    (hno : ∀ j, ∀ q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1, Θ.handle j q ≠ Θ.ball p) :
    (Θ.ball p ∈ interior (Θ.body S ε) ∧ p ∉ hollowSphere S ε) ∨ (p ∈ hollowSphere S ε ∧
      ∃ c : Manifold.SubdomainChart 4 (ρ '' Θ.body S ε),
        ρ (Θ.ball p) ∈ c.toFlat.source ∧ c.toFlat (ρ (Θ.ball p)) 0 = 0) := by
  obtain ⟨hS, hε, hin, hsep⟩ := h.isDotConfiguration
  have hpb := mem_ball_of_norm_le_one hp.1
  have hiff := Θ.eventually_ball_mem_body_iff (S := S) (ε := ε) hpb hno
  by_cases hd : ∃ a ∈ S, ‖secondCoord p - a‖ = ε
  · obtain ⟨a, ha, hpa⟩ := hd
    refine Or.inr ⟨⟨hp, Or.inr ⟨a, ha, hpa⟩⟩, ?_⟩
    rcases hp.1.lt_or_eq with h1 | h1
    · have hc : Θ.ball p ∉ Θ.cornerSet S ε δ := by
        intro hc
        obtain ⟨i | b, z, ⟨hz1, hz2⟩, e⟩ := mem_iUnion.1 hc <;>
          have hs : cornerStretch δ z = z := by simp [cornerStretch, radialStretch, hz1, hz2]
        · simp only [cornerCoords, Sum.elim_inl, hs] at e
          exact hno i z ⟨mem_closedBall_zero_iff.2 hz1.le, mem_closedBall_zero_iff.2 hz2.le⟩ e
        · simp only [cornerCoords, Sum.elim_inr, hs] at e
          have hw : ‖(b : ℂ) + ε * z.2‖ < 1 := by
            refine lt_of_le_of_lt (norm_add_le _ _) ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le, hz2, mul_one]
            exact hin b b.2
          have hn : ‖dotCoords b ε z‖ = 1 :=
            (norm_overDisc_eq_one_iff (q := (z.1, (b : ℂ) + ε * z.2)) hw).2 hz1
          rw [Θ.injOn_ball (mem_ball_of_norm_le_one hn.le) hpb e] at hn
          linarith
      have hothers : ∀ᶠ x in 𝓝 p, ∀ b ∈ S, b ≠ a → ε ≤ ‖secondCoord x - b‖ := by
        refine hS.eventually_all.2 fun b hb => ?_
        by_cases hba : b = a
        · exact Eventually.of_forall fun _ h => absurd hba h
        have hlt : ε < ‖secondCoord p - b‖ := by
          have htri := norm_sub_le_norm_sub_add_norm_sub a (secondCoord p) b
          rw [norm_sub_rev a (secondCoord p), hpa] at htri
          linarith [hsep a ha b hb (Ne.symm hba)]
        exact ((continuous_secondCoord.sub continuous_const).norm.continuousAt.eventually_const_lt
          hlt).mono fun x hx _ => hx.le
      refine exists_chart_of_face hρ finrank_euclideanSpace_fin
        (Θ.isLocalDiffeomorphAt_ball p hpb) hc (F := fun x => ‖secondCoord x - a‖ ^ 2 - ε ^ 2)
        (Eventually.of_forall fun x => ((Straightening.contDiff_secondCoord.contDiffAt.sub
          contDiffAt_const).norm_sq ℝ).sub contDiffAt_const) (by rw [hpa, sub_self])
        (fun hd => ?_) ?_
      · let w := secondCoord p - a
        have hline : HasDerivAt (fun t : ℝ => p + t • Straightening.join 0 w)
            (Straightening.join 0 w) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Straightening.join 0 w)).const_add p
        have hF := (((Straightening.contDiff_secondCoord.sub
          (contDiff_const (c := a))).norm_sq ℝ).sub
            (contDiff_const (c := ε ^ 2))).differentiable (by simp) p
        have h1 := hF.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
        rw [hd] at h1
        have h2 : HasDerivAt (fun t : ℝ => (1 + t) ^ 2 * ε ^ 2 - ε ^ 2) (2 * ε ^ 2) 0 := by
          simpa using ((((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2).mul_const
            (ε ^ 2)).sub_const (ε ^ 2)
        have h3 := h1.unique (h2.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_))
        · simp at h3
          exact hε.ne' h3
        · have e : secondCoord (p + t • Straightening.join 0 w) - a = (1 + t) • w := by
            apply Complex.ext <;> simp [secondCoord, Straightening.join, w] <;> ring
          simp only [comp_apply, e, w, norm_smul, hpa, mul_pow, Real.norm_eq_abs, sq_abs]
      · filter_upwards [hiff, hothers,
          continuous_norm.continuousAt.eventually_lt_const h1] with x hx hx' hx1
        rw [hx, sub_nonneg, sq_le_sq₀ hε.le (norm_nonneg _)]
        refine ⟨fun h' => h'.2 a ha, fun h' => ⟨hx1.le, fun b hb => ?_⟩⟩
        by_cases hba : b = a
        · rwa [hba]
        · exact hx' b hb hba
    · obtain ⟨q, hq1, hq2, hq⟩ := exists_dotCoords_eq h.isDotConfiguration ha h1 hpa
      refine exists_chart_of_corner h hr hρ (mem_iUnion.2 ⟨Sum.inr ⟨a, ha⟩, q, ⟨hq1, hq2⟩, ?_⟩)
      simp [cornerCoords, cornerStretch, radialStretch, hq1, hq2, hq]
  push Not at hd
  have hstrict : ∀ᶠ x in 𝓝 p, ∀ b ∈ S, ε < ‖secondCoord x - b‖ :=
    hS.eventually_all.2 fun b hb => (continuous_secondCoord.sub
      continuous_const).norm.continuousAt.eventually_const_lt
        ((hp.2 b hb).lt_of_ne (hd b hb).symm)
  rcases hp.1.lt_or_eq with h1 | h1
  · refine Or.inl ⟨mem_interior_iff_mem_nhds.2 (eventually_of_isLocalDiffeomorphAt
      (Θ.isLocalDiffeomorphAt_ball p hpb) ?_), ?_⟩
    · filter_upwards [hiff, hstrict,
        continuous_norm.continuousAt.eventually_lt_const h1] with x hx hx' hx1
      exact hx.2 ⟨hx1.le, fun b hb => (hx' b hb).le⟩
    · rintro ⟨-, e | ⟨a, ha, e⟩⟩
      · exact h1.ne e
      · exact hd a ha e
  refine Or.inr ⟨⟨hp, Or.inl h1⟩, ?_⟩
  have hc : Θ.ball p ∉ Θ.cornerSet S ε δ := by
    intro hc
    obtain ⟨i | b, z, ⟨hz1, hz2⟩, e⟩ := mem_iUnion.1 hc <;>
      have hs : cornerStretch δ z = z := by simp [cornerStretch, radialStretch, hz1, hz2]
    · simp only [cornerCoords, Sum.elim_inl, hs] at e
      exact hno i z ⟨mem_closedBall_zero_iff.2 hz1.le, mem_closedBall_zero_iff.2 hz2.le⟩ e
    · simp only [cornerCoords, Sum.elim_inr, hs] at e
      have hn : ‖dotCoords b ε z‖ ≤ 1 := norm_overDisc_le_one (q := (z.1, (b : ℂ) + ε * z.2))
        hz1.le (by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le, hz2, mul_one]
          linarith [hin b b.2])
      have e' := Θ.injOn_ball (mem_ball_of_norm_le_one hn) hpb e
      refine hd b b.2 ?_
      rw [← e', secondCoord_dotCoords, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hε.le, hz2, mul_one]
  refine exists_chart_of_face hρ finrank_euclideanSpace_fin
    (Θ.isLocalDiffeomorphAt_ball p hpb) hc (F := fun x => 1 - ‖x‖ ^ 2)
    (Eventually.of_forall fun x => contDiffAt_const.sub (contDiffAt_id.norm_sq ℝ))
    (by rw [h1]; norm_num) (fun hd => ?_) ?_
  · have hF : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 4) => 1 - ‖x‖ ^ 2) _ p :=
      ((hasFDerivAt_id p).norm_sq).const_sub 1
    rw [hF.fderiv] at hd
    have := congrArg (fun L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ => L p) hd
    simp [h1] at this
  · filter_upwards [hiff, hstrict] with x hx hx'
    rw [hx, sub_nonneg, sq_le_one_iff₀ (norm_nonneg _)]
    exact ⟨fun h' => h'.1, fun h' => ⟨h', fun b hb => (hx' b hb).le⟩⟩

/-- The rounded body has a flattening chart at each point, and the points off the interior are
those of the faces. -/
theorem exists_rounded_chart {y : Θ.space.carrier} (hy : y ∈ Θ.body S ε) :
    (∃ c : Manifold.SubdomainChart 4 (ρ '' Θ.body S ε), ρ y ∈ c.toFlat.source) ∧
      (ρ y ∈ interior (ρ '' Θ.body S ε) ↔
        y ∉ Θ.traceMap '' Trace.hollowBoundary (fun j => attachingMap T (f j)) S ε) := by
  have hint : y ∈ interior (Θ.body S ε) → ρ y ∈ interior (ρ '' Θ.body S ε) := fun hi => by
    rw [← ρ.image_interior]
    exact mem_image_of_mem ρ hi
  rw [Θ.mem_image_hollowBoundary_iff h]
  by_cases hh : ∃ j, ∃ q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1, Θ.handle j q = y
  · obtain ⟨j, q, hq, rfl⟩ := hh
    rcases rounded_handle_cases h hr hρ (j := j) hq with ⟨hi, h2⟩ | ⟨h2, c, hc, h0⟩
    · refine ⟨Manifold.SubdomainChart.exists_of_mem_interior (hint hi),
        iff_of_true (hint hi) ?_⟩
      rintro (⟨i, z, hz, hz2, e⟩ | ⟨p, -, -, hno⟩)
      · obtain ⟨-, rfl⟩ := Θ.handle_eq i j z (mem_handleBox_of_mem_bidisc hz) q
          (mem_handleBox_of_mem_bidisc hq) e
        linarith
      · exact hno j q hq h2 rfl
    · exact ⟨⟨c, hc⟩, iff_of_false (SubdomainChart.notMem_interior c hc h0)
        (fun hn => hn (Or.inl ⟨j, q, hq, h2, rfl⟩))⟩
  · push Not at hh
    rcases hy with ⟨p, hp, rfl⟩ | hy
    swap
    · obtain ⟨j, q, hq, e⟩ := mem_iUnion.1 hy
      exact absurd e (hh j q hq)
    rcases rounded_ball_cases h hr hρ hp hh with ⟨hi, h2⟩ | ⟨h2, c, hc, h0⟩
    · refine ⟨Manifold.SubdomainChart.exists_of_mem_interior (hint hi),
        iff_of_true (hint hi) ?_⟩
      rintro (⟨i, z, hz, -, e⟩ | ⟨p', hp', e, -⟩)
      · exact hh i z hz e
      · exact h2 (Θ.injOn_ball (mem_ball_of_norm_le_one hp'.1.1)
          (mem_ball_of_norm_le_one hp.1) e ▸ hp')
    · exact ⟨⟨c, hc⟩, iff_of_false (SubdomainChart.notMem_interior c hc h0)
        (fun hn => hn (Or.inr ⟨p, h2, rfl, fun j q hq _ => hh j q hq⟩))⟩

end Thickening

end HandleCalculus.Handlebody

end
