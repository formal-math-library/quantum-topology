/-
The tori over the triangle of quadratic forms, continued to the cusps.
-/
import Canon.Lemmas.GromovWitten.EllipticPsi.CuspTwoPoints
import Canon.Lemmas.GromovWitten.EllipticPsi.Triangle

/-!
# The tori over the closed triangle

The family of tori with two marks over the triangle of quadratic forms extends continuously to the
vertices, where the modulus tends to infinity up to a rotation.  With signs as coefficients the
values at the vertices are off the section when the point is not shrunk.

## Main results

* `GromovWitten.dense_forall_pos`, `GromovWitten.dense_offCusps`: density.
* `GromovWitten.exists_extension_formFamily`: the extension.
-/

open Set Function Filter Topology StableMappingClass.Moduli

noncomputable section

namespace GromovWitten

/-- The triangle without its vertices, times the unit interval. -/
def offCusps : Set (stdSimplex ℝ (Fin 3) × unitInterval) :=
  {p | 0 < formDet p.1}

theorem formDet_pos_of_pos {t : Fin 3 → ℝ} (h : ∀ i, 0 < t i) : 0 < formDet t := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  unfold formDet
  positivity

/-- The open simplex is dense. -/
theorem dense_forall_pos {n : ℕ} : Dense {t : stdSimplex ℝ (Fin (n + 1)) | ∀ i, 0 < t i} :=
  fun t => by
  let b : stdSimplex ℝ (Fin (n + 1)) := stdSimplex.barycenter
  refine closure_subtype.2 (closure_mono (fun y hy => ?_)
    (segment_subset_closure_openSegment (left_mem_segment ℝ t.1 b.1)))
  refine ⟨⟨y, (convex_stdSimplex ℝ (Fin (n + 1))).openSegment_subset t.2 b.2 hy⟩, ?_, rfl⟩
  obtain ⟨α, β, hα, hβ, -, rfl⟩ := hy
  refine fun i => add_pos_of_nonneg_of_pos (mul_nonneg hα.le (t.2.1 i)) (mul_pos hβ ?_)
  rw [stdSimplex.barycenter_apply]
  positivity

/-- The vertices have empty interior. -/
theorem dense_offCusps : Dense offCusps :=
  (dense_forall_pos.prod dense_univ).mono fun _ hp => formDet_pos_of_pos hp.1

/-- The map of the triangle at a given multiple. -/
def slice {Y : Type*} [TopologicalSpace Y] (Θ : C(stdSimplex ℝ (Fin 3) × unitInterval, Y))
    (s : unitInterval) : C(stdSimplex ℝ (Fin 3), Y) :=
  Θ.comp ⟨fun t => (t, s), by fun_prop⟩

variable {B : StableNodalCurve 0 3} {η : Fin 3 → ℝ}

/-- The limit at the last vertex. -/
theorem exists_tendsto_formFamily_of_apply_two (hη : ∀ i, |η i| = 1) (s : unitInterval)
    {t₀ : stdSimplex ℝ (Fin 3)} (h₂ : t₀ 2 = 1) :
    ∃ y, (s = 1 → y ∉ range (sectionFst B)) ∧
      Tendsto (fun p : stdSimplex ℝ (Fin 3) × unitInterval => formFamily B η p.2 p.1)
        (𝓝[offCusps] (t₀, s)) (𝓝 y) := by
  have hsum := stdSimplex.sum_eq_one t₀
  rw [Fin.sum_univ_three] at hsum
  have h₀ : t₀ 0 = 0 :=
    le_antisymm (by linarith [stdSimplex.zero_le t₀ 1]) (stdSimplex.zero_le t₀ 0)
  have h₁ : t₀ 1 = 0 := le_antisymm (by linarith) (stdSimplex.zero_le t₀ 1)
  have hc : ∀ i, Continuous fun p : stdSimplex ℝ (Fin 3) × unitInterval => p.1 i := fun i =>
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)
  have hx : |(s : ℝ) * η 2 / 2| < 1 := by
    rw [abs_div, abs_mul, hη, mul_one, abs_of_nonneg s.2.1, abs_two]
    linarith [s.2.2]
  have hmod : Tendsto (fun p : stdSimplex ℝ (Fin 3) × unitInterval => formModulus p.1)
      (𝓝[offCusps] (t₀, s)) (comap Complex.im atTop) := by
    refine tendsto_comap_iff.2 (tendsto_atTop.2 fun M => ?_)
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (((hc 2).tendsto (t₀, s)).eventually_const_lt
        (show (1 / 2 : ℝ) < t₀ 2 by rw [h₂]; norm_num)),
      nhdsWithin_le_nhds ((((hc 0).add (hc 1)).const_mul (M ^ 2)).tendsto (t₀, s)
        |>.eventually_lt_const (show M ^ 2 * (t₀ 0 + t₀ 1) < 1 / 2 by rw [h₀, h₁]; norm_num))]
      with p (hp : 0 < formDet p.1) h2 (hM : M ^ 2 * (p.1 0 + p.1 1) < 1 / 2)
    have hpos := add_pos_of_formDet_pos (t := p.1) (stdSimplex.zero_le p.1) hp
    rw [comp_apply, formModulus_im, le_div_iff₀ hpos]
    refine Real.le_sqrt_of_sq_le ?_
    unfold formDet
    nlinarith [mul_nonneg (stdSimplex.zero_le p.1 0) (stdSimplex.zero_le p.1 1),
      mul_lt_mul_of_pos_right hM hpos, mul_lt_mul_of_pos_right h2 hpos]
  have hpt : Tendsto (fun p : stdSimplex ℝ (Fin 3) × unitInterval => (p.2 : ℂ) * formPoint η p.1)
      (𝓝[offCusps] (t₀, s)) (𝓝 (((s : ℝ) * η 2 / 2 : ℝ) : ℂ)) := by
    have hr : Tendsto (fun p : stdSimplex ℝ (Fin 3) × unitInterval =>
        ((η 1 * p.1 1 - η 0 * p.1 0 : ℝ) : ℂ) * formModulus p.1) (𝓝[offCusps] (t₀, s)) (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun p => ‖(p.1 1 : ℂ) + √(formDet p.1) * Complex.I‖) ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with p (hp : 0 < formDet p.1)
        have h0 := stdSimplex.zero_le p.1 0
        have h1 := stdSimplex.zero_le p.1 1
        have hpos := add_pos_of_formDet_pos (t := p.1) (stdSimplex.zero_le p.1) hp
        rw [norm_mul, formModulus, norm_div, ← Complex.ofReal_add, Complex.norm_real,
          Complex.norm_real, Real.norm_of_nonneg hpos.le, mul_div_assoc', div_le_iff₀ hpos,
          mul_comm]
        refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
        have hη' : ∀ i, ‖η i‖ = 1 := hη
        rw [norm_mul, norm_mul, hη', hη', one_mul, one_mul, Real.norm_of_nonneg h0,
          Real.norm_of_nonneg h1, add_comm]
      · have hcont : Continuous fun p : stdSimplex ℝ (Fin 3) × unitInterval =>
            ‖(p.1 1 : ℂ) + √(formDet p.1) * Complex.I‖ := by
          have := hc 0
          have := hc 1
          have := hc 2
          unfold formDet
          fun_prop
        exact (hcont.tendsto' _ _ (by simp [formDet, h₀, h₁])).mono_left nhdsWithin_le_nhds
    have hs : Continuous fun p : stdSimplex ℝ (Fin 3) × unitInterval => ((p.2 : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_snd)
    have hl : Continuous fun p : stdSimplex ℝ (Fin 3) × unitInterval =>
        ((η 2 * p.1 2 - η 1 * p.1 1 : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (((hc 2).const_mul _).sub ((hc 1).const_mul _))
    have h := ((hs.tendsto (t₀, s)).mono_left nhdsWithin_le_nhds).mul
      ((((hl.tendsto (t₀, s)).mono_left (nhdsWithin_le_nhds (s := offCusps))).add hr).div_const 2)
    convert h using 2
    · simp [formPoint]
    · simp [h₁, h₂, mul_div_assoc]
  obtain ⟨L, hL, hlim⟩ := exists_tendsto_collision₂ (B := B) hx
  refine ⟨L, fun hs => hL ?_, hlim.comp (hmod.prodMk hpt)⟩
  rw [hs]
  refine div_ne_zero (mul_ne_zero one_ne_zero fun h => ?_) two_ne_zero
  simpa [h] using hη 2

/-- The rotation of the triangle as a map of the simplex. -/
theorem coe_map_finRotate (t : stdSimplex ℝ (Fin 3)) :
    ⇑(stdSimplex.map (finRotate 3) t) = rotate t := by
  funext i
  rw [AlgebraicTopology.stdSimplex_map_apply, Finset.sum_filter, Fin.sum_univ_three]
  fin_cases i <;> simp [rotate]

/-- A limit at the rotated point gives one at the point. -/
theorem exists_tendsto_formFamily_of_rotate {t₀ : stdSimplex ℝ (Fin 3)} {s : unitInterval}
    (hη : ∀ i, |η i| = 1) (h : ∃ y, (s = 1 → y ∉ range (sectionFst B)) ∧
      Tendsto (fun p : stdSimplex ℝ (Fin 3) × unitInterval => formFamily B (rotate η) p.2 p.1)
        (𝓝[offCusps] (stdSimplex.map (finRotate 3) t₀, s)) (𝓝 y)) :
    ∃ y, (s = 1 → y ∉ range (sectionFst B)) ∧
      Tendsto (fun p : stdSimplex ℝ (Fin 3) × unitInterval => formFamily B η p.2 p.1)
        (𝓝[offCusps] (t₀, s)) (𝓝 y) := by
  obtain ⟨y, hy, hlim⟩ := h
  have hc : Continuous fun p : stdSimplex ℝ (Fin 3) × unitInterval =>
      (stdSimplex.map (finRotate 3) p.1, p.2) :=
    ((stdSimplex.continuous_map (S := ℝ) (finRotate 3)).comp continuous_fst).prodMk continuous_snd
  have hr : Tendsto (fun p : stdSimplex ℝ (Fin 3) × unitInterval =>
      (stdSimplex.map (finRotate 3) p.1, p.2)) (𝓝[offCusps] (t₀, s))
      (𝓝[offCusps] (stdSimplex.map (finRotate 3) t₀, s)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(hc.tendsto (t₀, s)).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with p (hp : 0 < formDet p.1)
    change 0 < formDet (stdSimplex.map (finRotate 3) p.1)
    rwa [coe_map_finRotate, formDet_rotate]
  refine ⟨y, hy, (hlim.comp hr).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with p (hp : 0 < formDet p.1)
  rw [comp_apply, coe_map_finRotate]
  exact formFamily_rotate p.1.2 hp (fun i => (hη i).le) ((abs_of_nonneg p.2.2.1).trans_le p.2.2.2)

/-- **The extension to the vertices.** -/
theorem exists_extension_formFamily (hη : ∀ i, |η i| = 1) :
    ∃ Θ : C(stdSimplex ℝ (Fin 3) × unitInterval, StableNodalCurve.Moduli 1 2),
      (∀ p ∈ offCusps, Θ p = formFamily B η p.2 p.1) ∧
        ∀ p ∉ offCusps, p.2 = 1 → Θ p ∉ range (sectionFst B) := by
  have := t2Space 1 2
  have := compactSpace_moduli 1 2
  have hcont : ∀ p ∈ offCusps, ContinuousAt
      (fun p : stdSimplex ℝ (Fin 3) × unitInterval => formFamily B η p.2 p.1) p := fun p hp =>
    (continuousAt_formFamily p.1.2 hp (fun i => (hη i).le)
      ((abs_of_nonneg p.2.2.1).trans_le p.2.2.2)).comp_of_eq
      (f := fun p : stdSimplex ℝ (Fin 3) × unitInterval => ((p.1 : Fin 3 → ℝ), (p.2 : ℝ)))
      (Continuous.continuousAt (by fun_prop)) rfl
  have hlim : ∀ p ∉ offCusps, ∃ y, (p.2 = 1 → y ∉ range (sectionFst B)) ∧
      Tendsto (fun p : stdSimplex ℝ (Fin 3) × unitInterval => formFamily B η p.2 p.1)
        (𝓝[offCusps] p) (𝓝 y) := by
    rintro ⟨t, s⟩ (hp : ¬0 < formDet t)
    have h0 := stdSimplex.zero_le t 0
    have h1 := stdSimplex.zero_le t 1
    have h2 := stdSimplex.zero_le t 2
    have hsum := stdSimplex.sum_eq_one t
    rw [Fin.sum_univ_three] at hsum
    have hrot : ∀ {η : Fin 3 → ℝ}, (∀ i, |η i| = 1) → ∀ i, |rotate η i| = 1 := fun hη i => by
      fin_cases i <;> simp [rotate, hη]
    have h01 : t 0 * t 1 = 0 := by
      unfold formDet at hp
      nlinarith [mul_nonneg h0 h1, mul_nonneg h1 h2, mul_nonneg h2 h0]
    have h12 : t 1 * t 2 = 0 := by
      unfold formDet at hp
      nlinarith [mul_nonneg h0 h1, mul_nonneg h1 h2, mul_nonneg h2 h0]
    have h20 : t 2 * t 0 = 0 := by
      unfold formDet at hp
      nlinarith [mul_nonneg h0 h1, mul_nonneg h1 h2, mul_nonneg h2 h0]
    by_cases k2 : t 2 = 1
    · exact exists_tendsto_formFamily_of_apply_two hη s k2
    refine exists_tendsto_formFamily_of_rotate hη ?_
    by_cases k1 : t 1 = 1
    · exact exists_tendsto_formFamily_of_apply_two (hrot hη) s (by rw [coe_map_finRotate]; exact k1)
    refine exists_tendsto_formFamily_of_rotate (hrot hη) ?_
    refine exists_tendsto_formFamily_of_apply_two (hrot (hrot hη)) s ?_
    rw [coe_map_finRotate, coe_map_finRotate]
    change t 0 = 1
    rcases mul_eq_zero.1 h12 with k | k
    · rcases mul_eq_zero.1 h20 with k' | k'
      · linarith
      · exact absurd (by linarith) k2
    · rcases mul_eq_zero.1 h01 with k' | k'
      · exact absurd (by linarith) k1
      · linarith
  refine ⟨⟨extendFrom offCusps fun p => formFamily B η p.2 p.1,
    continuous_extendFrom dense_offCusps fun p => ?_⟩, fun p hp => ?_, fun p hp h1 => ?_⟩
  · by_cases hp : p ∈ offCusps
    · exact ⟨_, (hcont p hp).mono_left nhdsWithin_le_nhds⟩
    · exact (hlim p hp).imp fun _ h => h.2
  · exact extendFrom_eq (dense_offCusps p) ((hcont p hp).mono_left nhdsWithin_le_nhds)
  · obtain ⟨y, hy, h⟩ := hlim p hp
    exact fun hm => hy h1 (extendFrom_eq (dense_offCusps p) h ▸ hm)

end GromovWitten
