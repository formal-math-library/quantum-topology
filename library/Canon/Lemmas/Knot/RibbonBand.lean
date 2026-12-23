/-
The band swept out by the short segments through the points of a framed link along its field.
-/
import Canon.Lemmas.Knot.UnitPushoff
import Canon.Lemmas.Knot.Stereographic
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# The band of a framed link

For a framed link `L` in a real inner product space, `L.band i ε` is the set of the points
`L.shift i a t` with `|a| ≤ ε`: the union of the segments of length `2 ε` with midpoints on the
`i`-th component along the vectors of the field.

## Main results

* `Knot.FramedLink.isCompact_band`, `Knot.FramedLink.isConnected_band`.
* `Knot.FramedLink.nonempty_homeomorph_band`: a band without self-intersections is homeomorphic
  to the annulus `S¹ × [-1, 1]`.
* `Knot.FramedLink.band_ne_of_lt`: a band without self-intersections determines its half-width.
* `Knot.band_radialCircle`, `Knot.band_verticalCircle`: the bands of the plane circle with its
  radial and its vertical field are the flat annuli and the cylinders.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot

namespace FramedLink

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

/-- The band of half-width `ε` along the `i`-th component of a framed link: the set of the points
at the distances at most `ε` from the points of the component, on the lines along the vectors of
the field. -/
def band (L : FramedLink E n) (i : Fin n) (ε : ℝ) : Set E :=
  {x | ∃ a ∈ Set.Icc (-ε) ε, ∃ t : ℝ, x = L.shift i a t}

/-- The component is the middle line of its bands. -/
theorem range_subset_band (L : FramedLink E n) (i : Fin n) {ε : ℝ} (hε : 0 ≤ ε) :
    Set.range (L.toFun i) ⊆ L.band i ε := by
  rintro _ ⟨t, rfl⟩
  exact ⟨0, ⟨by linarith, hε⟩, t, by rw [shift_zero]⟩

/-- A wider band contains a narrower one. -/
theorem band_mono (L : FramedLink E n) (i : Fin n) {ε ε' : ℝ} (h : ε ≤ ε') :
    L.band i ε ⊆ L.band i ε' := by
  rintro _ ⟨a, ha, t, rfl⟩
  exact ⟨a, ⟨by linarith [ha.1], ha.2.trans h⟩, t, rfl⟩

/-- A band is the image of a rectangle of the plane of the distance and the parameter. -/
theorem band_eq_image (L : FramedLink E n) (i : Fin n) (ε : ℝ) :
    L.band i ε = (fun p : ℝ × ℝ => L.shift i p.1 p.2) ''
      (Set.Icc (-ε) ε ×ˢ Set.Icc 0 (2 * Real.pi)) := by
  ext x
  constructor
  · rintro ⟨a, ha, t, rfl⟩
    obtain ⟨s, hs, hst⟩ := (L.periodic_shift i a).exists_mem_Ico₀ Real.two_pi_pos t
    exact ⟨(a, s), ⟨ha, ⟨hs.1, hs.2.le⟩⟩, hst.symm⟩
  · rintro ⟨⟨a, s⟩, ⟨ha, -⟩, rfl⟩
    exact ⟨a, ha, s, rfl⟩

/-- A band is compact. -/
theorem isCompact_band (L : FramedLink E n) (i : Fin n) (ε : ℝ) : IsCompact (L.band i ε) := by
  rw [band_eq_image]
  exact (isCompact_Icc.prod isCompact_Icc).image (L.contDiff_shift_prod i).continuous

/-- A band is connected. -/
theorem isConnected_band (L : FramedLink E n) (i : Fin n) {ε : ℝ} (hε : 0 ≤ ε) :
    IsConnected (L.band i ε) := by
  rw [band_eq_image]
  refine ((isConnected_Icc (by linarith)).prod (isConnected_Icc Real.two_pi_pos.le)).image _
    (L.contDiff_shift_prod i).continuous.continuousOn

/-- **A band without self-intersections is an annulus**: it is homeomorphic to the product of
the circle `ℝ / 2π ℤ` and the interval `[-1, 1]`. -/
theorem nonempty_homeomorph_band (L : FramedLink E n) (i : Fin n) {ε : ℝ} (hε : 0 < ε)
    (hinj : ∀ a ∈ Set.Icc (-ε) ε, ∀ b ∈ Set.Icc (-ε) ε, ∀ s t : ℝ,
      L.shift i a s = L.shift i b t → a = b ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) :
    Nonempty (AddCircle (2 * Real.pi) × Set.Icc (-1 : ℝ) 1 ≃ₜ L.band i ε) := by
  have : Fact ((0 : ℝ) < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hlev : ∀ u : Set.Icc (-1 : ℝ) 1, ε * (u : ℝ) ∈ Set.Icc (-ε) ε := fun u =>
    ⟨by nlinarith [u.2.1], by nlinarith [u.2.2]⟩
  let f : AddCircle (2 * Real.pi) × Set.Icc (-1 : ℝ) 1 → E := fun p =>
    (L.periodic_shift i (ε * (p.2 : ℝ))).lift p.1
  have hf : Continuous f := by
    have hq : IsOpenQuotientMap (Prod.map (QuotientAddGroup.mk :
        ℝ → AddCircle (2 * Real.pi)) (id : Set.Icc (-1 : ℝ) 1 → Set.Icc (-1 : ℝ) 1)) :=
      QuotientAddGroup.isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id
    rw [← hq.continuous_comp_iff]
    have hg : Continuous fun p : ℝ × Set.Icc (-1 : ℝ) 1 => L.shift i (ε * (p.2 : ℝ)) p.1 :=
      (L.contDiff_shift_prod i).continuous.comp
        ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).prodMk
          continuous_fst)
    exact hg
  have hfinj : Function.Injective f := by
    rintro ⟨θ₁, u₁⟩ ⟨θ₂, u₂⟩ h
    induction θ₁ using QuotientAddGroup.induction_on with | _ t₁ => ?_
    induction θ₂ using QuotientAddGroup.induction_on with | _ t₂ => ?_
    have h' : L.shift i (ε * (u₁ : ℝ)) t₁ = L.shift i (ε * (u₂ : ℝ)) t₂ := h
    obtain ⟨hu, k, hk⟩ := hinj _ (hlev u₁) _ (hlev u₂) t₁ t₂ h'
    have hu' : u₁ = u₂ := Subtype.ext (mul_left_cancel₀ hε.ne' hu)
    have ht : (t₁ : AddCircle (2 * Real.pi)) = t₂ := by
      rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, AddCircle.coe_eq_zero_iff]
      exact ⟨k, by rw [hk, zsmul_eq_mul]⟩
    rw [hu', ht]
  have hrange : Set.range f = L.band i ε := by
    ext x
    constructor
    · rintro ⟨⟨θ, u⟩, rfl⟩
      induction θ using QuotientAddGroup.induction_on with | _ t => ?_
      exact ⟨_, hlev u, t, rfl⟩
    · rintro ⟨a, ha, t, rfl⟩
      have hu : a / ε ∈ Set.Icc (-1 : ℝ) 1 :=
        ⟨by rw [le_div_iff₀ hε]; linarith [ha.1], by rw [div_le_iff₀ hε]; linarith [ha.2]⟩
      refine ⟨((t : AddCircle (2 * Real.pi)), ⟨a / ε, hu⟩), ?_⟩
      show L.shift i (ε * (a / ε)) t = L.shift i a t
      rw [mul_div_cancel₀ _ hε.ne']
  exact ⟨(hf.isClosedEmbedding hfinj).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hrange)⟩

/-- **A band without self-intersections determines its half-width**: it is different from every
narrower band. -/
theorem band_ne_of_lt (L : FramedLink E n) (i : Fin n) {ε ε' : ℝ} (h0 : 0 ≤ ε) (h : ε < ε')
    (hinj : ∀ a ∈ Set.Icc (-ε') ε', ∀ b ∈ Set.Icc (-ε') ε', ∀ s t : ℝ,
      L.shift i a s = L.shift i b t → a = b ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) :
    L.band i ε ≠ L.band i ε' := by
  intro heq
  have hmem : L.shift i ε' 0 ∈ L.band i ε := by
    rw [heq]
    exact ⟨ε', ⟨by linarith, le_rfl⟩, 0, rfl⟩
  obtain ⟨a, ha, t, hat⟩ := hmem
  have := (hinj ε' ⟨by linarith, le_rfl⟩ a ⟨by linarith [ha.1], by linarith [ha.2]⟩ 0 t hat).1
  linarith [ha.2]

/-- For small half-widths the bands of a framed link have no self-intersections. -/
theorem exists_pos_forall_band_injective (L : FramedLink E n) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (i : Fin n) (ε : ℝ), ε ≤ ε₀ →
      ∀ a ∈ Set.Icc (-ε) ε, ∀ b ∈ Set.Icc (-ε) ε, ∀ s t : ℝ,
        L.shift i a s = L.shift i b t → a = b ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  obtain ⟨ε₀, hε₀, hinj, -⟩ := L.exists_pos_shift_band
  refine ⟨ε₀, hε₀, fun i ε hle a ha b hb s t h => ?_⟩
  exact (hinj i i s t a b (abs_le.2 ⟨by linarith [ha.1], by linarith [ha.2]⟩)
    (abs_le.2 ⟨by linarith [hb.1], by linarith [hb.2]⟩) h).2

/-- The framed link with the opposite field. -/
def negFramed (L : FramedLink E n) : FramedLink E n :=
  withFraming L.toLink (fun i t => -L.framing i t) (fun i => (L.contDiff_framing i).neg)
    (fun i t => by simp only [L.periodic_framing i t])
    (fun i t c h => L.not_tangent i t (-c) (by
      have h' : -L.framing i t = c • deriv (L.toFun i) t := h
      rw [neg_smul, ← h', neg_neg]))

/-- The framed link with the opposite field has the same underlying link. -/
@[simp] theorem negFramed_toLink (L : FramedLink E n) : L.negFramed.toLink = L.toLink := rfl

/-- The field of `L.negFramed` is the opposite of the field of `L`. -/
theorem negFramed_framing (L : FramedLink E n) (i : Fin n) (t : ℝ) :
    L.negFramed.framing i t = -L.framing i t := rfl

/-- Shifting along the opposite field is shifting by the opposite distance. -/
theorem shift_negFramed (L : FramedLink E n) (i : Fin n) (a t : ℝ) :
    L.negFramed.shift i a t = L.shift i (-a) t := by
  show L.toFun i t + (a / ‖-L.framing i t‖) • -L.framing i t =
    L.toFun i t + (-a / ‖L.framing i t‖) • L.framing i t
  rw [norm_neg, smul_neg, neg_div, neg_smul]

/-- The opposite field has the same bands. -/
theorem band_negFramed (L : FramedLink E n) (i : Fin n) (ε : ℝ) :
    L.negFramed.band i ε = L.band i ε := by
  ext x
  constructor
  · rintro ⟨a, ha, t, rfl⟩
    exact ⟨-a, ⟨by linarith [ha.2], by linarith [ha.1]⟩, t, shift_negFramed L i a t⟩
  · rintro ⟨a, ha, t, rfl⟩
    exact ⟨-a, ⟨by linarith [ha.2], by linarith [ha.1]⟩, t, by rw [shift_negFramed, neg_neg]⟩

end FramedLink

/-! ### Circles -/

/-- A nonzero vector of the plane `z = 0` is its length times a point of the plane circle. -/
theorem exists_eq_smul_unknotCurve {x : EuclideanSpace ℝ (Fin 3)} (hx : x 2 = 0) (h0 : x ≠ 0) :
    ∃ t : ℝ, x = ‖x‖ • unknotCurve t := by
  have hn : 0 < ‖x‖ := norm_pos_iff.2 h0
  have hsq := norm_sq_eq_sum_three x
  rw [hx] at hsq
  have h1 : (x 0 / ‖x‖) ^ 2 + (x 1 / ‖x‖) ^ 2 = 1 := by
    field_simp
    linarith
  obtain ⟨t, hc, hs⟩ := exists_cos_eq_sin_eq h1
  refine ⟨t, ?_⟩
  ext k
  fin_cases k
  · show x 0 = ‖x‖ * Real.cos t
    rw [hc]
    field_simp
  · show x 1 = ‖x‖ * Real.sin t
    rw [hs]
    field_simp
  · show x 2 = ‖x‖ * 0
    rw [hx, mul_zero]

/-- **The bands of the plane circle with its radial field** are the flat annuli between the
circles of the radii `1 - ε` and `1 + ε`, for `ε < 1`. -/
theorem band_radialCircle {ε : ℝ} (h1 : ε < 1) :
    radialCircle.band 0 ε = {x | x 2 = 0 ∧ 1 - ε ≤ ‖x‖ ∧ ‖x‖ ≤ 1 + ε} := by
  ext x
  constructor
  · rintro ⟨a, ha, t, rfl⟩
    rw [shift_radialCircle]
    have hpos : 0 ≤ 1 + a := by linarith [ha.1]
    refine ⟨by simp [unknotCurve], ?_, ?_⟩
    · rw [norm_smul, norm_unknotCurve, mul_one, Real.norm_of_nonneg hpos]
      linarith [ha.1]
    · rw [norm_smul, norm_unknotCurve, mul_one, Real.norm_of_nonneg hpos]
      linarith [ha.2]
  · rintro ⟨hx2, hlo, hhi⟩
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [norm_zero] at hlo
      linarith
    obtain ⟨t, ht⟩ := exists_eq_smul_unknotCurve hx2 hx0
    refine ⟨‖x‖ - 1, ⟨by linarith, by linarith⟩, t, ?_⟩
    rw [shift_radialCircle, add_sub_cancel]
    exact ht

/-- **The bands of the plane circle with its vertical field** are the cylinders of height
`2 ε` over the circle. -/
theorem band_verticalCircle (ε : ℝ) :
    verticalCircle.band 0 ε = {x | x 0 ^ 2 + x 1 ^ 2 = 1 ∧ |x 2| ≤ ε} := by
  ext x
  constructor
  · rintro ⟨a, ha, t, rfl⟩
    rw [shift_verticalCircle]
    refine ⟨?_, ?_⟩
    · simp [unknotCurve]
    · simp only [unknotCurve]
      simp
      exact abs_le.2 ha
  · rintro ⟨hx, hx2⟩
    obtain ⟨t, hc, hs⟩ := exists_cos_eq_sin_eq hx
    refine ⟨x 2, abs_le.1 hx2, t, ?_⟩
    rw [shift_verticalCircle]
    ext k
    fin_cases k
    · simp [unknotCurve, hc]
    · simp [unknotCurve, hs]
    · simp [unknotCurve]

end Knot

end
