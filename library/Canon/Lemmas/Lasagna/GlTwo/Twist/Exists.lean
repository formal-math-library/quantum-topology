/-
Twists that fit moving links.
-/
import Canon.Lemmas.Lasagna.DiffeoIsotopy.PolePath
import Canon.Lemmas.Lasagna.GlTwo.Twist.Basic

/-!
# Existence of twists

Every link of the sphere has a twist that fits it, a twist that fits a member of a moving link
fits the members near it, and two twists that fit the two ends of a rested path of links are
joined by a twist along the path that fits every member: a bump moves the aimed point off the
surface that the moving link sweeps, and the scale is lowered while the path rests.

## Main results

* `Lasagna.GlTwo.Twist.exists_fits`, `Twist.eventually_fits`, `Twist.exists_along`.
-/

open Set Filter Metric Real Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace Lasagna.GlTwo.Twist

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The twist with a constant aim and scale. -/
def const (c : R3) (s : ℝ) (hs : 0 < s) : Twist P where
  aim _ := c
  aim_contDiff' := contDiff_const
  scale _ := s
  scale_contDiff' := contDiff_const
  scale_pos' _ := hs

/-- Where a point goes below the equator. -/
theorem gamma_neg_iff (T : Twist P) (p : P) (x : S3) :
    (T.gamma p x : E4) 3 < 0 ↔ x ≠ turnedPole (T.aim p) ∧
      T.scale p * ‖Knot.stereoProj (Pole.sphereTurn (turnedPole (T.aim p)) x : E4)‖ < 1 := by
  by_cases hx : x = turnedPole (T.aim p)
  · rw [hx, T.gamma_apply, Pole.sphereTurn_self, similarity_pole]
    simp [Pole.pole]
  set z := Pole.sphereTurn (turnedPole (T.aim p)) x
  have hz : z ≠ Knot.spherePole := by
    rw [spherePole_eq_pole]
    exact fun h => hx ((Pole.sphereTurn_eq_pole_iff _ _).1 h)
  have e : T.gamma p x = Knot.stereoInv (T.scale p • Knot.stereoProj (z : E4)) := by
    rw [T.gamma_apply]
    show similarity 0 (T.scale p) _ z = _
    conv_lhs => rw [← Knot.stereoInv_stereoProj_of_ne_spherePole hz]
    rw [similarity_stereoInv, sub_zero]
  have hn : ‖T.scale p • Knot.stereoProj (z : E4)‖ = T.scale p * ‖Knot.stereoProj (z : E4)‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (T.scale_pos' p)]
  refine ⟨fun h => ⟨hx, ?_⟩, fun h => ?_⟩
  · obtain ⟨y, hy, e'⟩ := exists_stereoInv_eq_of_neg h
    rw [← hn, ← Knot.stereoInv_injective (e'.trans e)]
    exact hy
  · rw [e]
    exact stereoInv_apply_three_neg (hn.trans_lt h.2)

/-- A twist with the same aim and a smaller scale still fits. -/
theorem Fits.of_scale_le {T T' : Twist P} {p p' : P} {C : Set S3} (h : T.Fits p C)
    (ha : T'.aim p' = T.aim p) (hs : T'.scale p' ≤ T.scale p) : T'.Fits p' C := fun x hx => by
  obtain ⟨h1, h2⟩ := (T.gamma_neg_iff p x).1 (h x hx)
  refine (T'.gamma_neg_iff p' x).2 ⟨ha ▸ h1, ?_⟩
  rw [ha]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hs (norm_nonneg _)) h2

/-- Over a compact set that avoids the aimed points every small scale fits. -/
theorem exists_scale_le_fits {K : Set (P × S3)} (hK : IsCompact K) {c : P → R3}
    (hc : Continuous c) (hne : ∀ q ∈ K, q.2 ≠ turnedPole (c q.1)) :
    ∃ e > 0, ∀ (T : Twist P), ∀ q ∈ K, T.aim q.1 = c q.1 → T.scale q.1 ≤ e →
      (T.gamma q.1 q.2 : E4) 3 < 0 := by
  set g : P × S3 → S3 := fun q => Pole.sphereTurn (turnedPole (c q.1)) q.2
  have hs : Continuous fun q : S3 × S3 => Pole.sphereTurn q.1 q.2 :=
    Pole.contMDiff_sphereTurn.continuous
  have ht : Continuous turnedPole := contMDiff_turnedPole.continuous
  have hp : Continuous fun q : P × S3 => ((turnedPole (c q.1), q.2) : S3 × S3) :=
    (ht.comp (hc.comp continuous_fst)).prodMk continuous_snd
  have hg : Continuous g := (hs.comp hp :)
  have hgK : ∀ z ∈ g '' K, z ≠ Knot.spherePole := by
    rintro _ ⟨q, hq, rfl⟩
    rw [spherePole_eq_pole]
    exact fun h => hne q hq ((Pole.sphereTurn_eq_pole_iff _ _).1 h)
  have hproj : ContinuousOn (fun z : S3 => ‖Knot.stereoProj (z : E4)‖) (g '' K) :=
    (Knot.contMDiffOn_stereoProj_coe.continuousOn.mono hgK).norm
  obtain ⟨R, hR⟩ := ((hK.image hg).image_of_continuousOn hproj).bddAbove
  refine ⟨(|R| + 1)⁻¹, by positivity, fun T q hq ha hs => (T.gamma_neg_iff _ _).2
    ⟨ha ▸ hne q hq, ?_⟩⟩
  rw [ha]
  have h1 : ‖Knot.stereoProj (g q : E4)‖ ≤ R := hR ⟨_, ⟨q, hq, rfl⟩, rfl⟩
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hs (norm_nonneg _)) ?_
  rw [inv_mul_lt_iff₀ (by positivity), mul_one]
  exact h1.trans_lt ((le_abs_self R).trans_lt (lt_add_one _))

variable {n : ℕ}

/-- The points of a moving link over a compact set of parameters form a compact set. -/
private theorem isCompact_swept {L : P → Knot.Link (𝓡 3) S3 n} (hL : Knot.Link.IsLinkFamily L)
    {K : Set P} (hK : IsCompact K) :
    IsCompact {q : P × S3 | q.1 ∈ K ∧ q.2 ∈ (L q.1).carrier} := by
  have e : {q : P × S3 | q.1 ∈ K ∧ q.2 ∈ (L q.1).carrier} =
      ⋃ i, (fun a : P × ℝ => (a.1, L a.1 i a.2)) '' (K ×ˢ Icc 0 (2 * π)) := by
    ext ⟨p, x⟩
    simp only [mem_iUnion, Knot.Link.mem_carrier]
    constructor
    · rintro ⟨hp, i, t, ht⟩
      obtain ⟨t', ht', e⟩ := ((L p).periodic i).exists_mem_Ico₀ two_pi_pos t
      exact ⟨i, ⟨p, t'⟩, ⟨hp, Ico_subset_Icc_self ht'⟩, Prod.ext rfl (e.symm.trans ht)⟩
    · rintro ⟨i, ⟨p', t⟩, ⟨hp, -⟩, h⟩
      rw [Prod.ext_iff] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hp, i, t, rfl⟩
  rw [e]
  exact isCompact_iUnion fun i => (hK.prod isCompact_Icc).image
    (continuous_fst.prodMk (hL i).continuous)

/-- **Every link has a twist that fits it.** -/
theorem exists_fits (p : P) (K : Knot.Link (𝓡 3) S3 n) :
    ∃ (c : R3) (s : ℝ) (hs : 0 < s), (const c s hs : Twist P).Fits p K.carrier := by
  obtain ⟨c, hc, -⟩ := exists_poleOff K (S := ∅) finite_empty
  have hL : Knot.Link.IsLinkFamily fun _ : P => K := fun i => (K.contMDiff i).comp contMDiff_snd
  obtain ⟨e, he, h⟩ := exists_scale_le_fits (isCompact_swept hL (isCompact_singleton (x := p)))
    (c := fun _ => c) continuous_const fun q hq => by
      obtain ⟨i, t, ht⟩ := Knot.Link.mem_carrier.1 hq.2
      exact ht ▸ hc i t
  exact ⟨c, e, he, fun x hx => h _ (p, x) ⟨rfl, hx⟩ rfl le_rfl⟩

/-- **A twist that fits a member of a moving link fits the members near it.** -/
theorem eventually_fits (T : Twist P) {L : P → Knot.Link (𝓡 3) S3 n}
    (hL : Knot.Link.IsLinkFamily L) {p₀ : P} (h : T.Fits p₀ (L p₀).carrier) :
    ∀ᶠ p in 𝓝 p₀, T.Fits p (L p).carrier := by
  have hev : ∀ i, ∀ᶠ p in 𝓝 p₀, ∀ t ∈ Icc (0 : ℝ) (2 * π), (T.gamma p (L p i t) : E4) 3 < 0 := by
    intro i
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
    have hcoord : Continuous fun x : S3 => (x : E4) 3 :=
      (PiLp.continuous_apply 2 _ 3).comp continuous_subtype_val
    have hg : Continuous fun q : P × S3 => T.gamma q.1 q.2 := T.contMDiff_gamma.continuous
    have hp : Continuous fun a : P × ℝ => (a.1, L a.1 i a.2) :=
      continuous_fst.prodMk (hL i).continuous
    have hc : Continuous fun a : P × ℝ => (T.gamma a.1 (L a.1 i a.2) : E4) 3 :=
      (hcoord.comp (hg.comp hp) :)
    have h0 : (fun a : P × ℝ => (T.gamma a.1 (L a.1 i a.2) : E4) 3) (p₀, t) < 0 :=
      h _ (Knot.Link.apply_mem_carrier (L p₀) i t)
    exact (isOpen_lt hc continuous_const).mem_nhds h0
  filter_upwards [eventually_all.2 hev] with p hp x hx
  obtain ⟨i, t, rfl⟩ := Knot.Link.mem_carrier.1 hx
  obtain ⟨t', ht', e⟩ := ((L p).periodic i).exists_mem_Ico₀ two_pi_pos t
  rw [e]
  exact hp i t' (Ico_subset_Icc_self ht')

/-- A moving link over the line is missed by a bump of any path of aimed points. -/
private theorem exists_bump_off {L : ℝ → Knot.Link (𝓡 3) S3 n} (hL : Knot.Link.IsLinkFamily L)
    {base : ℝ → R3} (hbase : ContDiff ℝ ∞ base) {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) :
    ∃ v : R3, ∀ u, β u ≠ 0 → ∀ i t, L u i t ≠ turnedPole (base u + β u • v) := by
  let f : Fin n → ℝ × ℝ → R3 := fun i q =>
    (β q.1)⁻¹ • (poleCoord (L q.1 i q.2 : E4) - base q.1)
  let s : Fin n → Set (ℝ × ℝ) := fun i => {q | β q.1 ≠ 0 ∧ (L q.1 i q.2 : E4) 3 ≠ -1}
  have hd : Dense (⋃ i, f i '' s i)ᶜ := by
    refine dense_compl_of_dimH_lt_finrank ?_
    refine lt_of_le_of_lt ?_ (Nat.cast_lt.2 (show 2 < finrank ℝ R3 by simp))
    rw [dimH_iUnion]
    refine iSup_le fun i => ?_
    refine (dimH_image_le_of_locally_lipschitzOn fun q hq => ?_).trans
      ((dimH_mono (subset_univ _)).trans_eq
        ((Real.dimH_univ_eq_finrank (ℝ × ℝ)).trans (by simp [Module.finrank_prod])))
    have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => (L q.1 i q.2 : E4) :=
      contMDiff_iff_contDiff.1 <| ((contMDiff_coe_sphere (n := 3)).comp (hL i)).comp
        ((contDiff_fst.contMDiff).prodMk contDiff_snd.contMDiff)
    have h2 : ContDiffAt ℝ 1 (f i) q :=
      (((hβ.comp contDiff_fst).contDiffAt.inv hq.1).smul
        (((contDiffAt_poleCoord hq.2).comp q h1.contDiffAt).sub
          (hbase.comp contDiff_fst).contDiffAt)).of_le (by simp)
    obtain ⟨K, t, ht, hK⟩ := h2.exists_lipschitzOnWith
    exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, hK⟩
  obtain ⟨v, hv⟩ := hd.nonempty
  refine ⟨v, fun u hu i t e => hv (mem_iUnion.2 ⟨i, (u, t), ⟨hu, ?_⟩, ?_⟩)⟩
  · show (L u i t : E4) 3 ≠ -1
    rw [e]
    exact turnedPole_apply_three_ne _
  · show (β u)⁻¹ • (poleCoord (L u i t : E4) - base u) = v
    rw [e, poleCoord_turnedPole, add_sub_cancel_left, inv_smul_smul₀ hu]

/-- **Two twists that fit the ends of a rested path of links are the ends of a twist along the
path** that fits every member. -/
theorem exists_along {L : ℝ → Knot.Link (𝓡 3) S3 n} (hL : Knot.Link.IsLinkFamily L) {δ : ℝ}
    (hδ : 0 < δ) (h₀ : ∀ u < δ, L u = L 0) (h₁ : ∀ u > 1 - δ, L u = L 1) {c₀ c₁ : R3} {s₀ s₁ : ℝ}
    (hs₀ : 0 < s₀) (hs₁ : 0 < s₁) (hf₀ : (const c₀ s₀ hs₀ : Twist ℝ).Fits 0 (L 0).carrier)
    (hf₁ : (const c₁ s₁ hs₁ : Twist ℝ).Fits 1 (L 1).carrier) :
    ∃ T : Twist ℝ, (∀ u, T.Fits u (L u).carrier) ∧ ∃ η > 0,
      (∀ u < η, T.aim u = c₀ ∧ T.scale u = s₀) ∧
      ∀ u > 1 - η, T.aim u = c₁ ∧ T.scale u = s₁ := by
  set a := min (δ / 2) (1 / 4)
  have ha : 0 < a := lt_min (by linarith) (by norm_num)
  have haδ : a < δ := (min_le_left _ _).trans_lt (by linarith)
  have ha4 : a ≤ 1 / 4 := min_le_right _ _
  set σ : ℝ → ℝ := smoothTransition
  have hσ : ContDiff ℝ ∞ σ := smoothTransition.contDiff
  set base : ℝ → R3 := fun u => c₀ + σ ((u - a) / (1 - 2 * a)) • (c₁ - c₀)
  set β : ℝ → ℝ := fun u => σ ((u - a) / a) * σ ((1 - a - u) / a)
  have hbase : ContDiff ℝ ∞ base := contDiff_const.add
    ((hσ.comp ((contDiff_id.sub contDiff_const).div_const _)).smul contDiff_const)
  have hβ : ContDiff ℝ ∞ β := (hσ.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
    (hσ.comp ((contDiff_const.sub contDiff_id).div_const _))
  obtain ⟨v, hv⟩ := exists_bump_off hL hbase hβ
  set c : ℝ → R3 := fun u => base u + β u • v
  have hc0 : ∀ u ≤ a, c u = c₀ := fun u hu => by
    simp [c, base, β, σ, smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hu) ha.le),
      smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hu)
        (by linarith : 0 ≤ 1 - 2 * a))]
  have hc1 : ∀ u, 1 - a ≤ u → c u = c₁ := fun u hu => by
    simp [c, base, β, σ, smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith : 1 - a - u ≤ 0) ha.le),
      smoothTransition.one_of_one_le ((one_le_div (by linarith)).2
        (by linarith : 1 - 2 * a ≤ u - a))]
  have hne : ∀ u, ∀ x ∈ (L u).carrier, x ≠ turnedPole (c u) := fun u x hx => by
    rcases le_or_gt u a with hu | hu
    · rw [hc0 u hu]
      exact hf₀.ne_turnedPole (h₀ u (hu.trans_lt haδ) ▸ hx)
    rcases le_or_gt (1 - a) u with hu' | hu'
    · rw [hc1 u hu']
      exact hf₁.ne_turnedPole (h₁ u (by linarith) ▸ hx)
    obtain ⟨i, t, rfl⟩ := Knot.Link.mem_carrier.1 hx
    refine hv u (mul_ne_zero ?_ ?_) i t
    · exact (smoothTransition.pos_of_pos (div_pos (sub_pos.2 hu) ha)).ne'
    · exact (smoothTransition.pos_of_pos (div_pos (by linarith) ha)).ne'
  have hcc : ContDiff ℝ ∞ c := hbase.add (hβ.smul contDiff_const)
  obtain ⟨e', he', hfit⟩ := exists_scale_le_fits (isCompact_swept hL (isCompact_Icc (a := a)
    (b := 1 - a))) hcc.continuous fun q hq => hne q.1 q.2 hq.2
  set e := min e' (min s₀ s₁)
  have he : 0 < e := lt_min he' (lt_min hs₀ hs₁)
  have he0 : e ≤ s₀ := (min_le_right _ _).trans (min_le_left _ _)
  have he1 : e ≤ s₁ := (min_le_right _ _).trans (min_le_right _ _)
  set s : ℝ → ℝ := fun u =>
    e + σ ((a - u) / (a / 2)) * (s₀ - e) + σ ((u - (1 - a)) / (a / 2)) * (s₁ - e)
  have hspos : ∀ u, 0 < s u := fun u => add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg he (mul_nonneg (smoothTransition.nonneg _) (sub_nonneg.2 he0)))
    (mul_nonneg (smoothTransition.nonneg _) (sub_nonneg.2 he1))
  have hleft : ∀ u ≤ a, s u ≤ s₀ := fun u hu => by
    have h := mul_le_of_le_one_left (sub_nonneg.2 he0) (smoothTransition.le_one ((a - u) / (a / 2)))
    simp [s, σ, smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (by linarith : u - (1 - a) ≤ 0) (by linarith : 0 ≤ a / 2))]
    linarith
  have hright : ∀ u, 1 - a ≤ u → s u ≤ s₁ := fun u hu => by
    have h := mul_le_of_le_one_left (sub_nonneg.2 he1)
      (smoothTransition.le_one ((u - (1 - a)) / (a / 2)))
    simp [s, σ, smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (by linarith : a - u ≤ 0) (by linarith : 0 ≤ a / 2))]
    linarith
  refine ⟨⟨c, hcc, s, ?_, hspos⟩, fun u => ?_, a / 2, half_pos ha, fun u hu => ?_, fun u hu => ?_⟩
  · exact (contDiff_const.add ((hσ.comp ((contDiff_const.sub contDiff_id).div_const _)).mul
      contDiff_const)).add ((hσ.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
        contDiff_const)
  · rcases le_or_gt u a with hu | hu
    · rw [h₀ u (hu.trans_lt haδ)]
      exact hf₀.of_scale_le (hc0 u hu) (hleft u hu)
    rcases le_or_gt (1 - a) u with hu' | hu'
    · rw [h₁ u (by linarith)]
      exact hf₁.of_scale_le (hc1 u hu') (hright u hu')
    refine fun x hx => hfit _ (u, x) ⟨⟨hu.le, hu'.le⟩, hx⟩ rfl ?_
    simp [s, σ, smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (by linarith : a - u ≤ 0) (by linarith : 0 ≤ a / 2)), smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith : u - (1 - a) ≤ 0)
        (by linarith : 0 ≤ a / 2)), e]
  · refine ⟨hc0 u (by linarith), ?_⟩
    simp [s, σ, smoothTransition.one_of_one_le ((one_le_div (half_pos ha)).2
      (by linarith : a / 2 ≤ a - u)), smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith : u - (1 - a) ≤ 0)
        (by linarith : 0 ≤ a / 2))]
  · refine ⟨hc1 u (by linarith), ?_⟩
    simp [s, σ, smoothTransition.one_of_one_le ((one_le_div (half_pos ha)).2
      (by linarith : a / 2 ≤ u - (1 - a))), smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith : a - u ≤ 0) (by linarith : 0 ≤ a / 2))]

end Lasagna.GlTwo.Twist

end
