/-
The cusps of the flat structures of the proofs lie over the punctures of the surface.
-/
import Canon.Lemmas.Links2.HalfTranslation.Ends
import Canon.Lemmas.Links2.Proofs.FlatCover.Structure
import Canon.Lemmas.StandardForms.CurveGraph.ProngBound.Families

/-!
# Cusps and punctures

The universal covering of a punctured surface with a flat structure has cusps over the punctures.
Around a cusp the angle is infinite, and an element of the group turns it by the full angle of the
puncture below.

## Main results

* `Published2.Links.FlatCover.eventually_map_polar_notMem`: cusps lie over the ends of the surface.
* `Published2.Links.FlatCover.exists_map_polar_eq_iff`: the full angle of the puncture below.
* `Published2.Links.FlatCover.exists_map_polar_eq_nhdsNE`: every puncture has a cusp over it.
-/

open Complex Filter Set Topology
open Published2.HalfTranslation Published2.Links.HalfTranslation
open scoped Real

namespace Published2.Links.FlatCover

variable {G X S : Type*} [Group G] [TopologicalSpace X] [MulAction G X] [TopologicalSpace S]
  {D : Surface.FlatCover G X} {p : X → S} {q q' : D.Special}

/-- The group carries polar coordinates to polar coordinates, with the angle shifted by a multiple
of `π`. -/
theorem exists_smul_polar (γ : G) (q : D.Special) : ∃ (q' : D.Special) (m : ℤ),
    D.point q' = (D.point q).map (γ • ·) ∧ ∀ ζ : ℂ, ζ.re < Real.log D.radius →
      γ • polar D q ζ = polar D q' (ζ + m * (π * I)) := by
  obtain ⟨q', s, ⟨m, rfl⟩, hq', h⟩ := D.smul_quarter γ q
  refine ⟨q', m, hq', fun ζ hζ => ?_⟩
  have hf : ⌊(ζ + m * (π * I)).im / (π / 2)⌋ = ⌊ζ.im / (π / 2)⌋ + (m + m) := by
    rw [← Int.floor_add_intCast]
    congr 1
    have : (ζ + m * (π * I)).im = ζ.im + m * π := by simp
    rw [this]
    push_cast
    field_simp
    ring
  rw [polar, h _ _ (exp_mem_quarterDisc D.radius_pos (by simpa using hζ) (im_sub_mem_Ico ζ)).1,
    polar, hf]
  congr 2
  push_cast
  ring

/-- The group carries polar coordinates for the natural charts to such coordinates. -/
theorem isPolar_smul (γ : G) (q : D.Special) :
    IsPolar D.charts (Real.log D.radius) fun ζ => γ • polar D q ζ := fun ζ hζ => by
  obtain ⟨q', m, -, hγ⟩ := exists_smul_polar γ q
  obtain ⟨e, he, σ, b, hev⟩ := isPolar D q' (ζ + m * (π * I)) (by simpa using hζ)
  obtain ⟨ε, hε⟩ := Surface.FlatCover.exists_sign_zpow_two_mul m
  have hexp : exp (m * (π * I)) = ((ε : ℤ) : ℂ) := by
    rw [← hε, exp_int_mul, exp_pi_mul_I, zpow_mul, zpow_two, I_mul_I]
  have hc : Continuous fun ζ' : ℂ => ζ' + m * (π * I) := by fun_prop
  refine ⟨e, he, σ * ε, b, ?_⟩
  filter_upwards [(hc.tendsto ζ).eventually hev, (isOpen_Iio.preimage continuous_re).mem_nhds hζ]
    with ζ' h1 h2
  rw [hγ ζ' h2, h1.2, exp_add, hexp]
  refine ⟨h1.1, ?_⟩
  push_cast
  ring

/-- **The stars of the cusps leave every compact set of the surface.** -/
theorem eventually_map_polar_notMem [T2Space X] (hp : IsQuotientCoveringMap p G)
    (hq : D.point q = none) {K : Set S} (hK : IsCompact K) :
    ∀ᶠ ζ in comap re atBot, p (polar D q ζ) ∉ K := by
  suffices ∃ r, ∀ q, D.point q = none → ∀ ζ : ℂ, ζ.re < r → p (polar D q ζ) ∉ K by
    obtain ⟨r, hr⟩ := this
    filter_upwards [preimage_mem_comap (Iio_mem_atBot r)] with ζ hζ using hr q hq ζ hζ
  refine hK.induction_on
    (p := fun K => ∃ r, ∀ q, D.point q = none → ∀ ζ : ℂ, ζ.re < r → p (polar D q ζ) ∉ K)
    ⟨0, fun _ _ _ _ => id⟩ (fun s t hst ⟨r, hr⟩ => ⟨r, fun q hq ζ hζ h => hr q hq ζ hζ (hst h)⟩)
    (fun s t ⟨r, hr⟩ ⟨r', hr'⟩ => ⟨min r r', fun q hq ζ hζ h => h.elim
      (hr q hq ζ (hζ.trans_le (min_le_left _ _))) (hr' q hq ζ (hζ.trans_le (min_le_right _ _)))⟩)
    fun y _ => ?_
  obtain ⟨x, rfl⟩ := hp.surjective y
  obtain ⟨U, hU, s, hs, h⟩ := StandardForms.CurveGraph.exists_nhds_notMem_cusp D x
  refine ⟨p '' U, nhdsWithin_le_nhds (hp.isCoveringMap.isOpenMap.image_mem_nhds hU),
    min (Real.log s) (Real.log D.radius), fun q hq ζ hζ => ?_⟩
  rintro ⟨u, hu, hup⟩
  obtain ⟨γ, rfl⟩ := hp.apply_eq_iff_mem_orbit.1 hup
  obtain ⟨q', m, hq', hγ⟩ := exists_smul_polar γ q
  refine h _ hu q' (by rw [hq', hq, Option.map_none]) _ _ (exp_mem_quarterDisc hs ?_
    (im_sub_mem_Ico (ζ + m * (π * I)))).1 (hγ ζ (hζ.trans_le (min_le_right _ _))).symm
  simpa using hζ.trans_le (min_le_left _ _)

/-- **The full angle at a puncture.** Points of the star of a cusp lie over the same point of the
surface exactly when their angles differ by a multiple of `n π`. -/
theorem exists_map_polar_eq_iff [T2Space X] (hp : IsQuotientCoveringMap p G)
    (hq : D.point q = none) : ∃ n : ℕ, 0 < n ∧ ∀ ζ ζ' : ℂ, ζ.re < Real.log D.radius →
      ζ'.re < Real.log D.radius →
        (p (polar D q ζ) = p (polar D q ζ') ↔ ∃ m : ℤ, ζ' = ζ + m * (n * π * I)) := by
  -- the shifts of the angle by the elements of the group that fix the cusp
  let H : AddSubgroup ℤ := {
    carrier := {m | ∃ γ : G, ∀ ζ : ℂ, ζ.re < Real.log D.radius →
      γ • polar D q ζ = polar D q (ζ + m * (π * I))}
    zero_mem' := ⟨1, fun ζ _ => by simp⟩
    add_mem' := by
      rintro a b ⟨γ, hγ⟩ ⟨δ, hδ⟩
      refine ⟨γ * δ, fun ζ hζ => ?_⟩
      rw [mul_smul, hδ ζ hζ, hγ _ (by simpa using hζ)]
      congr 1
      push_cast
      ring
    neg_mem' := by
      rintro a ⟨γ, hγ⟩
      refine ⟨γ⁻¹, fun ζ hζ => ?_⟩
      rw [inv_smul_eq_iff, hγ _ (by simpa using hζ)]
      congr 1
      push_cast
      ring }
  have hper : (D.period q : ℂ) = 0 := by exact_mod_cast (D.period_eq_zero_iff q).2 hq
  have hH : ∀ (γ : G) (ζ ζ' : ℂ), ζ.re < Real.log D.radius → ζ'.re < Real.log D.radius →
      γ • polar D q ζ = polar D q ζ' → ∃ m ∈ H, ζ' = ζ + m * (π * I) := fun γ ζ ζ' hζ hζ' h => by
    obtain ⟨q', m, -, hγ⟩ := exists_smul_polar γ q
    rw [hγ ζ hζ, polar_eq_iff (by simpa using hζ) hζ'] at h
    obtain ⟨rfl, k, hk⟩ := h
    exact ⟨m, ⟨γ, hγ⟩, by simpa [hper] using hk⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, H = AddSubgroup.zmultiples (n : ℤ) := by
    obtain ⟨a, ha⟩ := Int.subgroup_cyclic H
    exact ⟨a.natAbs, by rw [Int.zmultiples_natAbs, AddSubgroup.zmultiples_eq_closure, ha]⟩
  refine ⟨n, Nat.pos_of_ne_zero fun h0 => ?_, fun ζ ζ' hζ hζ' => ?_⟩
  · obtain ⟨F, hF, h⟩ := D.exists_finite_quarters
    choose γ f hf hγ using h q
    have := hF.to_subtype
    obtain ⟨k, k', hne, hkk'⟩ := Finite.exists_ne_map_eq_of_infinite fun k => (⟨f k, hf k⟩ : F)
    have hr := D.radius_pos
    have hz : ((D.radius / 2 : ℝ) : ℂ) ∈ Surface.quarterDisc D.radius :=
      Surface.ofReal_mem_quarterDisc ⟨half_pos hr, half_lt_self hr⟩
    have hlog : ∀ k : ℤ, (log (D.radius / 2 : ℝ) + k * (π / 2) * I).re < Real.log D.radius :=
      fun k => by
        simpa [log_re, abs_of_pos hr] using Real.log_lt_log (half_pos hr) (half_lt_self hr)
    obtain ⟨m, hm, h⟩ := hH ((γ k')⁻¹ * γ k) _ _ (hlog k) (hlog k') (by
      rw [← quarter_eq_polar q k hz, ← quarter_eq_polar q k' hz, mul_smul, hγ k _ hz,
        show f k = f k' from congrArg Subtype.val hkk', ← hγ k' _ hz, inv_smul_smul])
    rw [hn, h0, Int.mem_zmultiples_iff] at hm
    obtain rfl : m = 0 := by simpa using hm
    refine hne (Int.cast_injective (α := ℂ) ?_)
    have hπ : (π : ℂ) / 2 * I ≠ 0 := by simp [Real.pi_ne_zero]
    refine mul_right_cancel₀ hπ ?_
    linear_combination -h
  · constructor
    · intro h
      obtain ⟨γ, hγ⟩ := hp.apply_eq_iff_mem_orbit.1 h.symm
      obtain ⟨m, hm, rfl⟩ := hH γ ζ ζ' hζ hζ' hγ
      rw [hn, Int.mem_zmultiples_iff] at hm
      obtain ⟨j, rfl⟩ := hm
      refine ⟨j, ?_⟩
      push_cast
      ring
    · rintro ⟨m, rfl⟩
      obtain ⟨γ, hγ⟩ : (n : ℤ) * m ∈ H := hn ▸ Int.mem_zmultiples_iff.2 (dvd_mul_right _ _)
      rw [← hp.map_smul γ, hγ ζ hζ]
      congr 2
      push_cast
      ring

variable {Sbar : Type*} [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ}

/-- **Every puncture lies under a cusp**, whose star covers a punctured neighbourhood. -/
theorem exists_map_polar_eq_nhdsNE [T2Space X] (D : Surface.FlatCover G X)
    (hp : IsQuotientCoveringMap p G) (hS : Surface.IsPuncturedSurface ι g n) {y : Sbar}
    (hy : y ∉ range ι) :
    ∃ q, D.point q = none ∧ map (ι ∘ p ∘ polar D q) (comap re atBot) = 𝓝[≠] y := by
  have hr := D.radius_pos
  have hlog : Real.log (D.radius / 2) < Real.log D.radius :=
    Real.log_lt_log (half_pos hr) (half_lt_self hr)
  suffices ∃ q : {q // D.point q = none}, map (ι ∘ p ∘ polar D q) (comap re atBot) = 𝓝[≠] y from
    let ⟨q, hq⟩ := this; ⟨q, q.2, hq⟩
  refine exists_map_eq_nhdsNE hS (P := fun q : {q // D.point q = none} => p ∘ polar D q)
    (R := Real.log D.radius) (fun q ζ hζ => ?_)
    (fun q K hK => eventually_map_polar_notMem hp q.2 hK) (fun q => ?_) hlog ?_ ?_ hy
  · rw [← map_map, (isPolar D q.1).map_nhds hζ, hp.isCoveringMap.isOpenMap.map_nhds_eq
      hp.continuous.continuousAt, Function.comp_apply]
  · obtain ⟨n, hn, h⟩ := exists_map_polar_eq_iff hp q.2
    refine ⟨n * π, by positivity, fun ζ hζ => ((h ζ _ hζ (by simpa using hζ)).2 ⟨1, ?_⟩).symm⟩
    push_cast
    ring
  · rintro q q' ζ ζ' hζ hζ' h
    obtain ⟨γ, hγ⟩ := hp.apply_eq_iff_mem_orbit.1 (Eq.symm h)
    obtain ⟨q'', m, -, hm⟩ := exists_smul_polar γ q.1
    have h' : γ • polar D q ζ = polar D q' ζ' := hγ
    rw [hm ζ (hζ.trans hlog), polar_eq_iff (by simpa using hζ.trans hlog) (hζ'.trans hlog)] at h'
    obtain rfl := h'.1
    refine Subset.antisymm ?_ ?_ <;> rintro _ ⟨ζ, hζ, rfl⟩
    · refine ⟨ζ + m * (π * I), by simpa using hζ, ?_⟩
      rw [Function.comp_apply, ← hm ζ (lt_trans hζ hlog), hp.map_smul, Function.comp_apply]
    · have hζ' : (ζ - m * (π * I)).re < Real.log (D.radius / 2) := by simpa using hζ
      refine ⟨ζ - m * (π * I), hζ', ?_⟩
      rw [Function.comp_apply, ← hp.map_smul γ, hm _ (hζ'.trans hlog), sub_add_cancel,
        Function.comp_apply]
  · obtain ⟨K, hK, h⟩ := D.exists_compact (D.radius / 2) (half_pos hr)
    refine ⟨p '' K, hK.image hp.continuous, fun y hy => ?_⟩
    obtain ⟨x, rfl⟩ := hp.surjective y
    rcases h x with ⟨γ, hγ⟩ | ⟨q, k, z, hq, hz, rfl⟩
    · exact absurd ⟨_, hγ, hp.map_smul γ⟩ hy
    · refine ⟨⟨q, hq⟩, log z + k * (π / 2) * I, ?_, ?_⟩
      · simpa [log_re] using Real.log_lt_log (norm_pos_iff.2 hz.2.2.1) hz.2.2.2
      · rw [Function.comp_apply, quarter_eq_polar q k
          (Surface.quarterDisc_mono (half_le_self hr.le) hz)]

end Published2.Links.FlatCover
