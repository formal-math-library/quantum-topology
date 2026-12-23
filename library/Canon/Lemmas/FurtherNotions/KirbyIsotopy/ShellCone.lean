/-
The cores of straight bands between two pages are moved into a cone.
-/
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Manifold.SupportedFamilyFibre
import Canon.Lemmas.FurtherNotions.KirbyFullness.GenericRay
import Canon.Lemmas.FurtherNotions.KirbyIsotopy.FrontStraight
import Canon.Lemmas.FurtherNotions.KirbyValue.Outer

/-!
# Cores between two pages lie in cones

The cores of a family of bands that is straight at two pages of the front boundary are moved, by an
isotopy between these pages, into a cone round the axis of each foot.  At a foot in the slab the
cores first miss a half line that points nearly down; the stereographic projection from its end
carries the rest of each sphere to a plane, and there they are shrunk.

## Main definitions

* `FurtherNotions.RelativeHandlebody.OneHandlebody.legSide`: the half of the balls of a foot in which
  the legs of straight bands run.

## Main results

* `FurtherNotions.KirbyFullness.IsBox.exists_shrinking`: a compact set in a box is made thin.
* `FurtherNotions.RelativeHandlebody.OneHandlebody.exists_conical`.
-/

open Set Function Filter Metric Topology TopologicalSpace Skein
open FurtherNotions.KirbyFullness FurtherNotions.KirbyIsotopy Manifold
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.KirbyFullness

/-- There is an isotopy of the plane with compact support that shrinks a given disc to a given
size, and no smaller disc grows meanwhile. -/
theorem exists_shrinking {C δ : ℝ} (hδ : 0 < δ) :
    ∃ Φ : ℝ → E2 → E2, IsSupportedFamily univ Φ ∧ (∀ x, ‖x‖ ≤ C → ‖Φ 1 x‖ < δ) ∧
      ∀ t x, ‖x‖ ≤ C → ‖Φ t x‖ ≤ ‖x‖ := by
  obtain ⟨η, hη, hη1, hηC⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ η * C < δ := by
    refine ⟨min 1 (δ / (|C| + 1)), by positivity, min_le_left _ _, ?_⟩
    have h1 : min 1 (δ / (|C| + 1)) * (|C| + 1) ≤ δ :=
      (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    have h2 : 0 < min 1 (δ / (|C| + 1)) := by positivity
    nlinarith [le_abs_self C]
  have hpos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < 1 - s * (1 - η) := fun s hs => by nlinarith [hs.1, hs.2]
  obtain ⟨Φ, τ, hΦ, -, -, -, hτ1, hτ, hev⟩ := exists_supportedFamily_extending
    (f := fun s (x : E2) => (1 - s * (1 - η)) • x) (isCompact_closedBall (0 : E2) C) isOpen_univ
    (subset_univ _) (by fun_prop) (by simp) isOpen_univ (V := ∅) isOpen_empty (by simp)
    (fun s hs x _ y _ e => smul_right_injective _ (hpos s hs).ne' e)
    (fun s hs x _ => by
      rw [show fderiv ℝ (fun x : E2 => (1 - s * (1 - η)) • x) x = _ from
        ((hasFDerivAt_id x).const_smul (1 - s * (1 - η))).fderiv]
      have hi : Injective ((1 - s * (1 - η)) • ContinuousLinearMap.id ℝ E2) :=
        fun y z e => smul_right_injective _ (hpos s hs).ne' e
      exact ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩) fun _ _ _ _ => Or.inl (mem_univ _)
  have h1 : ∀ t x, ‖x‖ ≤ C → Φ t x = (1 - τ t * (1 - η)) • x := fun t x hx =>
    hev.self_of_nhdsSet x (mem_closedBall_zero_iff.2 hx) t
  refine ⟨Φ, hΦ, fun x hx => ?_, fun t x hx => ?_⟩
  · rw [h1 1 x hx, hτ1, one_mul, sub_sub_cancel, norm_smul, Real.norm_of_nonneg hη.le]
    exact (mul_le_mul_of_nonneg_left hx hη.le).trans_lt hηC
  · rw [h1 t x hx, norm_smul, Real.norm_of_nonneg (hpos _ (hτ t)).le]
    refine mul_le_of_le_one_left (norm_nonneg x) ?_
    nlinarith [mul_nonneg (hτ t).1 (sub_nonneg.2 hη1)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  {J : Set ℝ} {χ : ℝ × E2 → M}

/-- **Shrinking in a box.**  A compact set in a part of a box, which is thin at the ends of this
part, is made thin everywhere by an isotopy that keeps the pages. -/
theorem IsBox.exists_shrinking (h : IsBox I J univ χ) {a b : ℝ} (hJ : Ioo a b ⊆ J)
    {K : Set (ℝ × E2)} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ)
    (hKδ : ∀ z ∈ K, z.1 ∉ Ioo a b → ‖z.2‖ < δ) :
    ∃ F, IsIsotopyEnd I (χ '' (Ioo a b ×ˢ univ)) F ∧
      ∀ z ∈ K, z.1 ∈ Ioo a b → ∃ x, ‖x‖ < δ ∧ F (χ z) = χ (z.1, x) := by
  obtain ⟨C, hC⟩ := (hK.image continuous_snd).isBounded.exists_norm_le
  obtain ⟨Φ, hΦ, hΦ1, hΦn⟩ := FurtherNotions.KirbyFullness.exists_shrinking (C := C) hδ
  obtain ⟨m, hm, hKm⟩ := (hK.inter_right (isClosed_le continuous_const
    continuous_snd.norm) : IsCompact (K ∩ {z | δ ≤ ‖z.2‖})).exists_forall_le'
      (f := fun z => min (z.1 - a) (b - z.1)) (a := 0) (by fun_prop) fun z hz => by
        by_contra hn
        refine (hKδ z hz.1 fun h => hn ?_).not_ge hz.2
        exact lt_min (sub_pos.2 h.1) (sub_pos.2 h.2)
  let κ : ℝ → ℝ := fun r => Real.smoothTransition (2 / m * (r - a) - 1) *
    Real.smoothTransition (2 / m * (b - r) - 1)
  have hκ : ContDiff ℝ ∞ κ := (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))
  have hm2 : ∀ r : ℝ, 2 / m * r - 1 = (r - m / 2) * (2 / m) := fun r => by field_simp
  have hκ0 : ∀ r ∉ Icc (a + m / 2) (b - m / 2), κ r = 0 := fun r hr => by
    by_cases h1 : a + m / 2 ≤ r
    · refine mul_eq_zero_of_right _ (Real.smoothTransition.zero_of_nonpos ?_)
      rw [hm2]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [not_le.1 fun h2 => hr ⟨h1, h2⟩])
        (by positivity)
    · refine mul_eq_zero_of_left (Real.smoothTransition.zero_of_nonpos ?_) _
      rw [hm2]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  obtain ⟨F, hF, hFχ, -⟩ := (h.mono isOpen_Ioo hJ).exists_isIsotopyEnd
    (hΦ.fibre_snd hκ isCompact_Icc (Icc_subset_Ioo (by linarith) (by linarith)) hκ0)
  refine ⟨F, hF, fun z hz hz1 => ⟨_, ?_, hFχ z ⟨hz1, mem_univ _⟩⟩⟩
  have hzC : ‖z.2‖ ≤ C := hC _ (mem_image_of_mem _ hz)
  rcases lt_or_ge ‖z.2‖ δ with h1 | h1
  · exact (hΦn _ _ hzC).trans_lt h1
  have h2 := le_min_iff.1 (hKm z ⟨hz, h1⟩)
  have h3 : ∀ r, m ≤ r → 1 ≤ 2 / m * r - 1 := fun r hr => by
    have : 2 / m * m ≤ 2 / m * r := mul_le_mul_of_nonneg_left hr (by positivity)
    rw [div_mul_cancel₀ _ hm.ne'] at this
    linarith
  have h4 : κ z.1 = 1 := by
    simp only [κ]
    rw [Real.smoothTransition.one_of_one_le (h3 _ h2.1),
      Real.smoothTransition.one_of_one_le (h3 _ h2.2), one_mul]
  show ‖Φ (1 * κ z.1) z.2‖ < δ
  rw [h4, one_mul]
  exact hΦ1 _ hzC

end FurtherNotions.KirbyFullness

namespace FurtherNotions.RelativeHandlebody.OneHandlebody

variable {s t : ℕ} {V : OneHandlebody s t} {x₀ : V.region.Front} {n : ℕ}
  {g : Fin n → ℝ × ℝ → V.region.Front} {φ : AttachingMap} {a b σ : ℝ}

/-- The cores between two spheres of a tube are a compact set. -/
theorem isCompact_cores (hφ : φ ∈ V.region.feet) (hg : IsBandGerm (𝓡 3) g) (ha : 1 / 2 < a)
    (hb : b < 2) : IsCompact {x | (∃ i s, g i (s, 0) = x) ∧
      ∃ v ∈ V.region.collar φ, ‖v‖ ∈ Icc a b ∧ V.region.tube x₀ φ v = x} := by
  have hL : IsCompact (⋃ i, (fun s => g i (s, 0)) '' Icc (0 : ℝ) 1) := isCompact_iUnion fun i =>
    isCompact_Icc.image ((hg.1 i).continuous.comp (continuous_id.prodMk continuous_const))
  have hO : IsOpen (⋃ ψ ∈ V.region.feet \ {φ}, V.region.tube x₀ ψ '' V.region.collar ψ) :=
    isOpen_biUnion fun ψ hψ => Manifold.isOpen_image_of_isLocalDiffeomorphAt (E' := Space)
      (Region.isOpen_collar hψ.1) fun v hv => Region.isLocalDiffeomorphAt_tube hψ.1 hv
  convert (hL.inter_right (Region.isClosed_pages (R := V.region) ha hb)).diff hO using 1
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨i, s, h⟩, v, hv, hvab, rfl⟩
    refine ⟨⟨mem_iUnion.2 ⟨i, Int.fract s, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, ?_⟩, ?_⟩,
      fun hx => ?_⟩
    · rw [← h]
      show g i (Int.fract s, 0) = _
      rw [← apply_add_int_of_periodic (hg.2.1 i) ⌊s⌋ (Int.fract s) 0, Int.fract_add_floor]
    · obtain ⟨ψ, hψ, w, hw, h'⟩ := Region.tube_mem_pages (x₀ := x₀) hφ hv
      exact ⟨ψ, hψ, w, by rwa [mem_singleton_iff.1 hw], h'⟩
    · obtain ⟨ψ, hψ, w, hw, e⟩ := mem_iUnion₂.1 hx
      exact hψ.2 (Region.eq_of_tube_eq hψ.1 hφ hw hv e)
  · rintro x ⟨⟨hxL, ψ, hψ, w, hw, h⟩, hxO⟩
    obtain ⟨i, s, -, hs⟩ := mem_iUnion.1 hxL
    obtain ⟨χ, hχ, v, hv, hvw, rfl⟩ := exists_tube_eq (x₀ := x₀) (V := V) (c := ‖w‖)
      (Icc_subset_Ioo ha hb hw) ⟨ψ, hψ, w, rfl, h⟩
    obtain rfl : χ = φ := by
      by_contra hne
      exact hxO (mem_biUnion ⟨hχ, hne⟩ ⟨v, hv, rfl⟩)
    exact ⟨⟨i, s, hs⟩, v, hv, hvw ▸ hw, rfl⟩

/-- **The cores between two spheres of one tube are moved into a cone.**  Suppose that they lie over
a chart of directions, and over the unit disc at the two spheres themselves.  Then they are moved
over the unit disc by an isotopy between the two spheres. -/
theorem exists_core_cone {N : E2 → Space} {P : Space → E2} (h : IsDirectionChart N P)
    (hφ : φ ∈ V.region.feet) (hg : IsBandGerm (𝓡 3) g) (ha : 1 / 2 < a) (hb : b < 2)
    (hN : ∀ r ∈ Ioo a b, ∀ x, r • N x ∈ V.region.collar φ)
    (hgN : ∀ v ∈ V.region.collar φ, ‖v‖ ∈ Icc a b → (∃ i s, g i (s, 0) = V.region.tube x₀ φ v) →
      N (P (‖v‖⁻¹ • v)) = ‖v‖⁻¹ • v ∧ (‖v‖ ∉ Ioo a b → ‖P (‖v‖⁻¹ • v)‖ < 1)) :
    ∃ F, IsIsotopyEnd (𝓡 3) (V.region.tube x₀ φ '' {v | v ∈ V.region.collar φ ∧ ‖v‖ ∈ Ioo a b}) F ∧
      ∀ i s, ∀ v ∈ V.region.collar φ, ‖v‖ ∈ Ioo a b → F (g i (s, 0)) = V.region.tube x₀ φ v →
        ∃ x, ‖x‖ < 1 ∧ ‖v‖⁻¹ • v = N x := by
  have h0 : ∀ r ∈ Ioo a b, 0 < r := fun r hr => by linarith [hr.1]
  let χ : ℝ × E2 → V.region.Front := fun z => V.region.tube x₀ φ (z.1 • N z.2)
  have hbox : IsBox (𝓡 3) (Ioo a b) univ χ := h.isBox hφ isOpen_Ioo hN h0
  have hinv : ∀ {v}, v ∈ V.region.collar φ →
      invFunOn (V.region.tube x₀ φ) (V.region.collar φ) (V.region.tube x₀ φ v) = v := fun hv =>
    (Region.injOn_tube hφ).leftInvOn_invFunOn hv
  let q : V.region.Front → ℝ × E2 := fun x =>
    (fun v : Space => (‖v‖, P (‖v‖⁻¹ • v))) (invFunOn (V.region.tube x₀ φ) (V.region.collar φ) x)
  have hq : ∀ {v}, v ∈ V.region.collar φ → q (V.region.tube x₀ φ v) = (‖v‖, P (‖v‖⁻¹ • v)) :=
    fun hv => by simp only [q, hinv hv]
  have hK := (isCompact_cores (x₀ := x₀) hφ hg ha hb).image_of_continuousOn (f := q) <| by
    rintro _ ⟨hgv, v, hv, hvab, rfl⟩
    have hv0 : ‖v‖ ≠ 0 := by linarith [hvab.1]
    refine ContinuousAt.continuousWithinAt (ContinuousAt.comp (g := fun v : Space =>
      (‖v‖, P (‖v‖⁻¹ • v))) ?_ (Manifold.isLocalDiffeomorphAt_invFunOn (Region.isOpen_collar hφ)
        (Region.injOn_tube hφ) hv
          (Region.isLocalDiffeomorphAt_tube hφ hv)).contMDiffAt.continuousAt)
    rw [hinv hv]
    refine continuous_norm.continuousAt.prodMk (ContinuousAt.comp (g := P) ?_
      ((continuous_norm.continuousAt.inv₀ hv0).smul continuousAt_id))
    rw [← (hgN v hv hvab hgv).1]
    exact (h.contDiffAt _).continuousAt
  obtain ⟨F, hF, hFK⟩ := hbox.exists_shrinking subset_rfl hK one_pos <| by
    rintro _ ⟨_, ⟨hgv, v, hv, hvab, rfl⟩, rfl⟩ hz
    rw [hq hv] at hz ⊢
    exact (hgN v hv hvab hgv).2 hz
  refine ⟨F, hF.mono ?_, fun i s v hv hvab hFv => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, ⟨hN _ hz.1 _, by rw [h.norm_smul_eq (h0 _ hz.1)]; exact hz.1⟩, rfl⟩
  have hv0 : ‖v‖ ≠ 0 := by linarith [hvab.1]
  by_cases hU : g i (s, 0) ∈ χ '' (Ioo a b ×ˢ univ)
  · obtain ⟨z, hz, e⟩ := hU
    have hzr := h.norm_smul_eq (h0 _ hz.1) z.2
    obtain ⟨x, hx, e'⟩ := hFK z ⟨χ z, ⟨⟨i, s, e.symm⟩, _, hN _ hz.1 z.2, by
      rw [hzr]; exact Ioo_subset_Icc_self hz.1, rfl⟩, by
        rw [hq (hN _ hz.1 z.2), hzr, smul_smul, inv_mul_cancel₀ (h0 _ hz.1).ne', one_smul,
          h.leftInverse]⟩ hz.1
    rw [e, hFv] at e'
    refine ⟨x, hx, ?_⟩
    rw [Region.injOn_tube hφ hv (hN _ hz.1 x) e', h.norm_smul_eq (h0 _ hz.1), smul_smul,
      inv_mul_cancel₀ (h0 _ hz.1).ne', one_smul]
  · rw [hF.eq_of_notMem hU] at hFv
    refine absurd ⟨(‖v‖, P (‖v‖⁻¹ • v)), ⟨hvab, mem_univ _⟩, ?_⟩ hU
    show V.region.tube x₀ φ (‖v‖ • N (P (‖v‖⁻¹ • v))) = _
    rw [(hgN v hv (Ioo_subset_Icc_self hvab) ⟨i, s, hFv⟩).1, smul_smul, mul_inv_cancel₀ hv0,
      one_smul, hFv]

/-- The direction of a vector. -/
theorem norm_inv_smul {v : Space} (hv : v ≠ 0) : ‖‖v‖⁻¹ • v‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]

/-- The coordinates of a unit vector. -/
theorem sum_sq_eq_one {u : Space} (hu : ‖u‖ = 1) : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
  rw [← Fin.sum_univ_three (fun i => u i ^ 2), ← EuclideanSpace.real_norm_sq_eq, hu, one_pow]

/-- A point in the position of a leg. -/
theorem lt_sq_of_leg {v : Space} (hv : v ≠ 0) (h1 : v 1 = 0) (h2 : |v 0| < |v 2|) :
    1 / 2 < (‖v‖⁻¹ • v) 2 ^ 2 := by
  have h3 := sum_sq_eq_one (norm_inv_smul hv)
  have h4 : (‖v‖⁻¹ • v) 0 ^ 2 < (‖v‖⁻¹ • v) 2 ^ 2 := by
    show (‖v‖⁻¹ * v 0) ^ 2 < (‖v‖⁻¹ * v 2) ^ 2
    rw [mul_pow, mul_pow]
    exact mul_lt_mul_of_pos_left (sq_lt_sq.2 h2) (pow_pos (inv_pos.2 (norm_pos_iff.2 hv)) 2)
  have h5 : (‖v‖⁻¹ • v) 1 = 0 := by
    show ‖v‖⁻¹ * v 1 = 0
    rw [h1, mul_zero]
  rw [h5] at h3
  linarith

/-- The height of a unit vector that is nearly opposite to a vector `p` which points nearly down. -/
theorem inner_lt_iff {p u : Space} (hp : ‖p‖ = 1) (hu : ‖u‖ = 1) (hp2 : p 2 < 0)
    (hp2' : 624 / 625 < p 2 ^ 2) : (0 < u 2 → 1 / 2 < u 2 ^ 2 → inner ℝ p u < -(3 / 5)) ∧
      (inner ℝ p u < -(3 / 5) → 1 / 2 < u 2) := by
  have h1 := sum_sq_eq_one hp
  have h2 := sum_sq_eq_one hu
  have e : inner ℝ p u = p 0 * u 0 + p 1 * u 1 + p 2 * u 2 := by
    simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]
  rw [e]
  have h3 : (p 0 * u 0 + p 1 * u 1) ^ 2 ≤ (1 / 25) ^ 2 := by
    have h4 : (p 0 * u 0 + p 1 * u 1) ^ 2 ≤ (p 0 ^ 2 + p 1 ^ 2) * (u 0 ^ 2 + u 1 ^ 2) := by
      nlinarith [sq_nonneg (p 0 * u 1 - p 1 * u 0)]
    have h5 : (p 0 ^ 2 + p 1 ^ 2) * (u 0 ^ 2 + u 1 ^ 2) ≤ (p 0 ^ 2 + p 1 ^ 2) * 1 :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (u 2)]) (by positivity)
    nlinarith
  obtain ⟨h4, h5⟩ := abs_le.1 (abs_le_of_sq_le_sq h3 (by norm_num))
  constructor
  · intro h6 h7
    have h8 : p 2 * u 2 < 0 := mul_neg_of_neg_of_pos hp2 h6
    have h9 : 49 / 100 < (p 2 * u 2) ^ 2 := by
      rw [mul_pow]
      nlinarith
    nlinarith
  · intro h6
    by_contra h7
    have h8 : -1 ≤ p 2 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
    rcases le_or_gt (u 2) 0 with h9 | h9 <;> nlinarith

variable (hg : IsBandGerm (𝓡 3) g) (ha : 1 / 2 < a) (hb : b < 2)
  (hl : ∀ v ∈ V.region.collar φ, ‖v‖ ∈ Icc a b → ‖v‖ ∉ Ioo a b →
    (∃ i s, g i (s, 0) = V.region.tube x₀ φ v) → v 1 = 0 ∧ |v 0| < |v 2| ∧ 0 < σ * v 2)
include hg ha hb hl

/-- The cone at a foot of which only one half lies in the slab. -/
theorem exists_cone_half (hφ : φ ∈ V.region.feet) (hσ : |σ| = 1)
    (h : ∀ v ∈ shell, φ false v ∈ slab V.height ↔ 0 < σ * v 2) :
    ∃ F, IsIsotopyEnd (𝓡 3) (V.region.tube x₀ φ '' {v | v ∈ V.region.collar φ ∧ ‖v‖ ∈ Ioo a b}) F ∧
      ∀ i s, ∀ v ∈ V.region.collar φ, ‖v‖ ∈ Ioo a b → F (g i (s, 0)) = V.region.tube x₀ φ v →
        ‖v‖ < 2 * (σ * v 2) := by
  obtain ⟨N, P, hN, hN2, hP, hNx⟩ := exists_isDirectionChart_half hσ
  have hpos : ∀ {v : Space}, v ∈ V.region.collar φ → 0 < σ * (‖v‖⁻¹ • v) 2 := fun {v} hv => by
    have h1 := (h v hv.1).1 hv.2.1
    show 0 < σ * (‖v‖⁻¹ * v 2)
    rw [mul_left_comm]
    exact mul_pos (inv_pos.2 (norm_pos_iff.2 (ne_zero_of_mem_shell hv.1))) h1
  have hNφ : ∀ r ∈ Ioo a b, ∀ x, r • N x ∈ V.region.collar φ := fun r hr x => by
    have hr0 : 0 < r := by linarith [hr.1]
    have h1 : r • N x ∈ shell := by
      rw [shell, mem_ofPred_eq, hN.norm_smul_eq hr0]
      exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
    refine ⟨h1, apply_mem_outside hφ h1 ((h _ h1).2 ?_)⟩
    show 0 < σ * (r * N x 2)
    rw [mul_left_comm]
    exact mul_pos hr0 (hN2 x)
  obtain ⟨F, hF, hFx⟩ := exists_core_cone (x₀ := x₀) hN hφ hg ha hb hNφ fun v hv hvab hvg => by
    have h0 := ne_zero_of_mem_shell hv.1
    have e := hP _ (norm_inv_smul h0) (hpos hv)
    refine ⟨e, fun hn => ?_⟩
    obtain ⟨h1, h2, -⟩ := hl v hv hvab hn hvg
    have h3 := lt_sq_of_leg h0 h1 h2
    have h4 := hNx (P (‖v‖⁻¹ • v))
    rw [e] at h4
    nlinarith [norm_nonneg (P (‖v‖⁻¹ • v)), sq_nonneg (‖P (‖v‖⁻¹ • v)‖)]
  refine ⟨F, hF, fun i s v hv hvab hvF => ?_⟩
  obtain ⟨x, hx, e⟩ := hFx i s v hv hvab hvF
  have h1 := hpos hv
  have h2 := hNx x
  rw [← e] at h2
  have h3 : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
  have h4 : (1 / 2) ^ 2 < (σ * (‖v‖⁻¹ • v) 2) ^ 2 := by
    rw [mul_pow, ← sq_abs σ, hσ, one_pow, one_mul]
    nlinarith [sq_nonneg ((‖v‖⁻¹ • v) 2)]
  have h5 := lt_of_pow_lt_pow_left₀ 2 h1.le h4
  have h6 : σ * (‖v‖⁻¹ • v) 2 = ‖v‖⁻¹ * (σ * v 2) := mul_left_comm _ _ _
  rw [h6, lt_inv_mul_iff₀ (by linarith [hvab.1])] at h5
  linarith

/-- The cone at a foot in the slab. -/
theorem exists_cone_inner (hφ : φ ∈ V.handles) (hσ : σ = 1) :
    ∃ F, IsIsotopyEnd (𝓡 3) (V.region.tube x₀ φ '' {v | v ∈ V.region.collar φ ∧ ‖v‖ ∈ Ioo a b}) F ∧
      ∀ i s, ∀ v ∈ V.region.collar φ, ‖v‖ ∈ Ioo a b → F (g i (s, 0)) = V.region.tube x₀ φ v →
        ‖v‖ < 2 * (σ * v 2) := by
  subst hσ
  have hφ' : φ ∈ V.region.feet := Or.inl (Or.inr hφ)
  have hcol : ∀ {v : Space}, v ∈ shell → v ∈ V.region.collar φ := fun hv =>
    ⟨hv, apply_mem_outside hφ' hv (V.mem_slab φ hφ false _ (mem_closedBall_of_mem_shell hv))⟩
  have hsh : ∀ {N P} (_ : IsDirectionChart N P) {r : ℝ}, r ∈ Ioo (1 / 2 : ℝ) 2 → ∀ x,
      r • N x ∈ V.region.collar φ := fun hN r hr x => hcol <| by
    rw [shell, mem_ofPred_eq, hN.norm_smul_eq (by linarith [hr.1])]
    exact hr
  -- a direction that the cores miss
  obtain ⟨M, Q, hM, hM2, -, hMx⟩ := exists_isDirectionChart_half (σ := -1) (by simp)
  obtain ⟨z, hz, hgz⟩ := (hM.isBox (x₀ := x₀) hφ' isOpen_Ioo (fun r hr => hsh hM hr) fun r hr => by
    linarith [hr.1]).exists_forall_ne hg.1 isOpen_ball (nonempty_ball.2 (by norm_num : (0 : ℝ) <
      1 / 25) : (ball (0 : E2) _).Nonempty)
  have hz2 : 624 / 625 < M z 2 ^ 2 := by
    have h1 := hMx z
    have h2 : ‖z‖ ^ 2 < (1 / 25) ^ 2 := pow_lt_pow_left₀ (by simpa using hz) (norm_nonneg z)
      two_ne_zero
    nlinarith [sq_nonneg (M z 2)]
  have key := fun u hu => inner_lt_iff (hM.norm_eq z) (u := u) hu (by linarith [hM2 z]) hz2
  obtain ⟨N, P, hN, hP, hNx⟩ := exists_isDirectionChart (hM.norm_eq z)
  obtain ⟨F, hF, hFx⟩ := exists_core_cone (x₀ := x₀) hN hφ' hg ha hb (fun r hr => hsh hN
    ⟨by linarith [hr.1], by linarith [hr.2]⟩) fun v hv hvab hvg => by
    have h0 := ne_zero_of_mem_shell hv.1
    have e := hP _ (norm_inv_smul h0) fun e => by
      obtain ⟨i, s, h⟩ := hvg
      refine hgz i s ‖v‖ hv.1 (h.trans ?_)
      show _ = V.region.tube x₀ φ (‖v‖ • M z)
      rw [← e, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h0), one_smul]
    refine ⟨e, fun hn => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hl v hv hvab hn hvg
    rw [one_mul] at h3
    have h4 := (key _ (norm_inv_smul h0)).1 (mul_pos (inv_pos.2 (norm_pos_iff.2 h0)) h3)
      (lt_sq_of_leg h0 h1 h2)
    have h5 := hNx (P (‖v‖⁻¹ • v))
    rw [e] at h5
    nlinarith [norm_nonneg (P (‖v‖⁻¹ • v)), sq_nonneg (‖P (‖v‖⁻¹ • v)‖)]
  refine ⟨F, hF, fun i s v hv hvab hvF => ?_⟩
  obtain ⟨x, hx, e⟩ := hFx i s v hv hvab hvF
  have h1 := hNx x
  have h2 : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
  rw [← e] at h1
  have h3 : 1 / 2 < ‖v‖⁻¹ * v 2 :=
    (key _ (norm_inv_smul (ne_zero_of_mem_shell hv.1))).2 (by nlinarith [sq_nonneg ‖x‖])
  rw [lt_inv_mul_iff₀ (by linarith [hvab.1])] at h3
  linarith

omit hg ha hb hl

/-- A point of a core in a ball of a foot has a velocity and a framing vector. -/
theorem exists_isFrame (hg : IsBandGerm (𝓡 3) g) (hφ : φ ∈ V.region.feet) {e : Bool} {v : Space}
    (hv : v ∈ closedBall 0 2) {i : Fin n} {s : ℝ} (h : φ e v ∈ V.region.trace {g i (s, 0)}) :
    ∃ τ ν, V.region.IsFrame (φ e) g v τ ν := by
  obtain ⟨k, hk, hkg⟩ := Region.exists_lift (hg.1 i) h
  obtain ⟨κ, h1, h2, h3⟩ := Region.exists_ball_lift hφ e hv hkg.self_of_nhds.1 hk
  refine ⟨_, _, i, s, κ, h1, ?_, h2, rfl, rfl⟩
  filter_upwards [h3, hkg] with z h4 h5
  rw [h4]
  exact h5.2

open Classical in
variable (V φ) in
/-- The half of the balls of a foot in which the legs of straight bands run: the upper one (`true`),
but for the feet on the ceiling. -/
def legSide : Bool :=
  decide (φ ∈ standardFeet s 0 ∪ V.handles)

/-- A core that meets the page at which the bands are straight has the position of a leg. -/
theorem IsStraightUp.leg {c : ℝ} (h : V.IsStraightUp g c) (hφ : φ ∈ V.region.feet) {v : Space}
    (hv : v ∈ V.region.collar φ) (hvc : ‖v‖ = c) (hvg : ∃ i s, g i (s, 0) = V.region.tube x₀ φ v) :
    v 1 = 0 ∧ |v 0| < |v 2| ∧ 0 < RibbonGraphB.outward (V.legSide φ) * v 2 := by
  obtain ⟨i, x, hvg⟩ := hvg
  obtain ⟨τ, ν, hf⟩ := exists_isFrame h.1.isBandGerm hφ (mem_closedBall_of_mem_shell hv.1)
    (e := false) (Region.mem_trace_singleton_iff.2 ⟨hv.2, hvg.symm⟩)
  obtain ⟨δ, hδ, hr⟩ := h.1.exists_radial
  obtain ⟨h1, h2, -⟩ := hr φ hφ false v τ ν (by simpa [cutRadius, hvc] using hδ) hf
  refine ⟨h1, h2, ?_⟩
  have h3 : v 2 ≠ 0 := abs_pos.1 ((abs_nonneg _).trans_lt h2)
  by_cases hs : φ ∈ standardFeet s 0 ∪ V.handles
  · by_contra hn
    have h4 : v ∈ V.legs (cutRadius fun _ => c) g φ false false := by
      refine ⟨hvc, ?_, τ, ν, hf⟩
      have h5 : ¬0 < v 2 := by simpa [legSide, hs, RibbonGraphB.outward] using hn
      simpa [RibbonGraphB.outward] using lt_of_le_of_ne (not_lt.1 h5) h3
    rw [h.2 φ hs false] at h4
    exact h4
  · obtain ⟨i, -, rfl⟩ := hφ.resolve_left hs
    have h4 : standardFoot i V.height false v 2 < V.height := hv.2.1.2
    rw [standardFoot_apply_two] at h4
    have h5 : 0 < -1 * v 2 := by linarith
    simpa [legSide, hs, RibbonGraphB.outward] using h5

/-- **The cores between two pages are moved into cones.**  Let a family of band germs be straight at
two pages.  By an isotopy between these pages its cores are moved into a cone round the axis of each
foot. -/
theorem exists_conical (hg : V.IsStraightUp g a) (hg' : V.IsStraightUp g b) :
    ∃ f, IsIsotopyEnd (𝓡 3) (⋃ r ∈ Ioo a b, V.region.pages {r}) f ∧
      ∀ φ ∈ V.region.feet, ∀ v τ ν, ‖v‖ ∈ Icc a b →
        V.region.IsFrame (φ false) (fun i => f ∘ g i) v τ ν →
          ‖v‖ < 2 * (RibbonGraphB.outward (V.legSide φ) * v 2) := by
  let x₀ : V.region.Front := Classical.arbitrary _
  let U : AttachingMap → Set V.region.Front := fun φ =>
    V.region.tube x₀ φ '' {v | v ∈ V.region.collar φ ∧ ‖v‖ ∈ Ioo a b}
  have hleg : ∀ φ ∈ V.region.feet, ∀ v ∈ V.region.collar φ, ‖v‖ ∈ Icc a b → ‖v‖ ∉ Ioo a b →
      (∃ i x, g i (x, 0) = V.region.tube x₀ φ v) →
        v 1 = 0 ∧ |v 0| < |v 2| ∧ 0 < RibbonGraphB.outward (V.legSide φ) * v 2 := by
    intro φ hφ v hv hvab hn hvg
    rcases hvab.1.eq_or_lt with h | h
    · exact hg.leg hφ hv h.symm hvg
    · exact hg'.leg hφ hv (hvab.2.eq_or_lt.resolve_right fun h' => hn ⟨h, h'⟩) hvg
  have key : ∀ φ ∈ V.region.feet, ∃ F, IsIsotopyEnd (𝓡 3) (U φ) F ∧
      ∀ i x, ∀ v ∈ V.region.collar φ, ‖v‖ ∈ Ioo a b → F (g i (x, 0)) = V.region.tube x₀ φ v →
        ‖v‖ < 2 * (RibbonGraphB.outward (V.legSide φ) * v 2) := fun φ hφ => by
    have ha : 1 / 2 < a := (hg.1.isCut.mem φ hφ false).1
    have hb : b < 2 := (hg'.1.isCut.mem φ hφ false).2
    have hv2 : ∀ v ∈ shell, |v 2| ≤ 2 := fun v hv =>
      abs_apply_two_le (mem_closedBall_of_mem_shell hv)
    have h1 := V.one_le_height
    by_cases h : φ ∈ standardFeet s 0 ∪ V.handles
    · have e : RibbonGraphB.outward (V.legSide φ) = 1 := by simp [legSide, h, RibbonGraphB.outward]
      obtain h | h := h
      · refine exists_cone_half hg.1.isBandGerm ha hb (hleg φ hφ) hφ (by rw [e, abs_one]) ?_
        obtain ⟨i, -, rfl⟩ := id h
        intro v hv
        show 0 < standardFoot i 0 false v 2 ∧ standardFoot i 0 false v 2 < V.height ↔ _
        rw [standardFoot_apply_two, e]
        have h2 := abs_le.1 (hv2 v hv)
        exact ⟨fun h => by linarith [h.1], fun h => ⟨by linarith, by linarith [h2.2]⟩⟩
      · exact exists_cone_inner hg.1.isBandGerm ha hb (hleg φ hφ) h e
    · have e : RibbonGraphB.outward (V.legSide φ) = -1 := by
        simp [legSide, h, RibbonGraphB.outward]
      refine exists_cone_half hg.1.isBandGerm ha hb (hleg φ hφ) hφ (by simp [e]) ?_
      obtain ⟨i, -, rfl⟩ := hφ.resolve_left h
      intro v hv
      show 0 < standardFoot i V.height false v 2 ∧ standardFoot i V.height false v 2 < V.height ↔ _
      rw [standardFoot_apply_two, e]
      have h2 := abs_le.1 (hv2 v hv)
      exact ⟨fun h => by linarith [h.2], fun h => ⟨by linarith [h2.1], by linarith⟩⟩
  choose! F hF hFc using key
  have hd : V.region.feet.PairwiseDisjoint U := fun φ hφ ψ hψ hne => disjoint_left.2 (by
    rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, e⟩
    exact hne (Region.eq_of_tube_eq hψ hφ hw.1 hv.1 e).symm)
  obtain ⟨f, hf, hfF⟩ := exists_isIsotopyEnd_biUnion V.region.isFeet.finite hd hF
  refine ⟨f, hf.mono ?_, ?_⟩
  · refine iUnion₂_subset fun φ hφ => ?_
    rintro _ ⟨v, hv, rfl⟩
    exact mem_biUnion hv.2 (Region.tube_mem_pages hφ hv.1)
  rintro φ hφ _ τ ν hvab ⟨i, x, k, -, hk, rfl, -⟩
  set v := k (x, 0)
  obtain ⟨h1, h2⟩ := (Region.mem_trace_singleton_iff (x₀ := x₀)).1 hk.self_of_nhds
  have hvc : v ∈ V.region.collar φ := ⟨⟨(hg.1.isCut.mem φ hφ false).1.trans_le hvab.1,
    hvab.2.trans_lt (hg'.1.isCut.mem φ hφ false).2⟩, h1⟩
  by_cases h : ‖v‖ ∈ Ioo a b
  · have hU : V.region.tube x₀ φ v ∈ U φ := ⟨v, ⟨hvc, h⟩, rfl⟩
    rw [h2] at hU
    have hgU := ((hF φ hφ).mem_iff_of_eqOn hf.injective (hfF φ hφ)).1 hU
    exact hFc φ hφ i x v hvc h ((hfF φ hφ hgU).symm.trans h2.symm)
  · have hU : f (g i (x, 0)) ∉ ⋃ φ ∈ V.region.feet, U φ := by
      intro hU
      obtain ⟨ψ, hψ, w, hw, e⟩ := mem_iUnion₂.1 hU
      have e' : V.region.tube x₀ ψ w = V.region.tube x₀ φ v := e.trans h2.symm
      obtain rfl := Region.eq_of_tube_eq hψ hφ hw.1 hvc e'
      exact h (Region.injOn_tube hφ hw.1 hvc e' ▸ hw.2)
    have h3 := hf.eq_of_notMem (x := g i (x, 0)) fun h => hU (hf.mem_iff.2 h)
    obtain ⟨h4, h5, h6⟩ := hleg φ hφ v hvc hvab h ⟨i, x, h3.symm.trans h2.symm⟩
    have h7 := EuclideanSpace.real_norm_sq_eq v
    rw [Fin.sum_univ_three, h4] at h7
    have h8 : (RibbonGraphB.outward (V.legSide φ) * v 2) ^ 2 = v 2 ^ 2 := by
      cases V.legSide φ <;> simp [RibbonGraphB.outward]
    refine lt_of_pow_lt_pow_left₀ 2 (by linarith) ?_
    rw [h7, mul_pow, h8]
    linarith [sq_lt_sq.2 h5, sq_nonneg (v 0)]

end FurtherNotions.RelativeHandlebody.OneHandlebody

end
