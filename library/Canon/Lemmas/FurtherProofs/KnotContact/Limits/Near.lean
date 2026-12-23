/-
Discs that converge to a building of two levels are near it.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.CylinderWindow
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Discs
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.MapTopology

/-!
# Near a building of two levels

Discs that converge to a building of two levels are, as maps of the open half plane, near its upper
disc and, zoomed in at the punctures where lower discs hang, near these.

## Main results

* `KnotContact.Compactness.StarLimit.eventually_isNearMap`.
-/

open Filter Topology UpperHalfPlane
open scoped MatrixGroups OnePoint

noncomputable section

namespace KnotContact.Compactness

/-- Maps that are close to `D` relative to its covectors are near `D`. -/
theorem exists_isNearMap_of_relDist {D : HalfMap} (hD : ∀ z, (D z).2 ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ v : HalfMap, (∀ z : ℍ, ‖(z : ℂ)‖ ≤ ε⁻¹ → ε ≤ z.im → relDist (v z) (D z) ≤ δ) →
      IsNearMap ε v D := by
  obtain ⟨C, hC⟩ := ((isCompact_setOf_norm_le_inv hε).image (f := fun z => ‖(D z).2‖)
    (by fun_prop)).bddAbove
  have hC0 : 0 < 1 + |C| := by positivity
  refine ⟨ε / 2 / (1 + |C|), by positivity, fun v hv z hz hz' => ?_⟩
  have h1 := hv z hz hz'
  have h2 : ‖(D z).2‖ ≤ |C| := (hC ⟨z, ⟨hz, hz'⟩, rfl⟩).trans (le_abs_self C)
  have h3 := norm_snd_sub_le (hD z) (v z)
  have h4 : ‖(v z).1 - (D z).1‖ ≤ relDist (v z) (D z) := le_add_of_nonneg_right (by positivity)
  have h5 : ε / 2 / (1 + |C|) * (1 + |C|) = ε / 2 := div_mul_cancel₀ _ hC0.ne'
  refine (max_lt ?_ ?_ : max ‖(v z).1 - (D z).1‖ ‖(v z).2 - (D z).2‖ < ε)
  · nlinarith [abs_nonneg C, relDist_nonneg (v z) (D z)]
  · nlinarith [abs_nonneg C, relDist_nonneg (v z) (D z), norm_nonneg (D z).2]

variable {ι : Type*} {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι} {k : ℕ}
  {T : ℕ → Target} {a : ℕ → Fin k → ℝ} {u : ℕ → ℂ → Phase} {c : ι} {e : Fin k → ι}

/-- Real affine maps of the half plane are symmetries that fix infinity. -/
theorem exists_smul_eq_add_mul (x : ℝ) {t : ℝ} (ht : 0 < t) :
    ∃ g : SL(2, ℝ), g 1 0 = 0 ∧ ∀ z : ℍ, ((g • z : ℍ) : ℂ) = x + t * z :=
  ⟨toSL2R ⟨⟨x, t⟩, ht⟩, by simp, fun z => (coe_toSL2R_smul _ z).trans (add_comm _ _)⟩

/-- A disc with cylinder ends does not meet the zero section over the open half plane. -/
theorem IsEndDisc.snd_ne_zero {κ : Type*} {T : Target} {b : κ → ℝ} {e : κ → ι} {w : ℂ → Phase}
    (h : IsEndDisc T L R V b c e w) (z : ℍ) : (w z).2 ≠ 0 := by
  obtain ⟨-, Z, e', -, -, h1⟩ := h
  exact h1.mapsTo ⟨fun a _ h2 => z.im_pos.ne' (by simpa using congrArg Complex.im h2), z.im_pos.le⟩

/-- **Discs that converge to a building of two levels are near it**, as maps of the open half
plane. -/
theorem StarLimit.eventually_isNearMap (s : StarLimit 𝒯 L R V T a u c e) {U : ℕ → HalfMap}
    (hU : ∀ n (z : ℍ), U n z = u n z) {D : HalfMap} (hD : ∀ z : ℍ, D z = s.map z)
    {E : Fin s.arity → HalfMap} (hE : ∀ i ∈ s.broken, ∀ z : ℍ, E i z = s.lower i z) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ g : SL(2, ℝ), g 1 0 = 0 ∧
      IsNearMap ε (HalfMap.move g (s.factor n) (U (s.index n))) D ∧
        ∀ i ∈ s.broken, ∃ h : SL(2, ℝ), h 1 0 = 0 ∧ IsNearBoundary ε (h • I) (s.point i : ℝ) ∧
          IsNearBoundary ε (h⁻¹ • I) ∞ ∧
            IsNearMap ε (HalfMap.move (g * h) (s.factor n * s.lowerFactor n i) (U (s.index n)))
              (E i) := by
  have him : ∀ (z : ℍ) (x : ℝ), z.im ≤ ‖(z : ℂ) - x‖ := fun z x => by
    simpa [abs_of_pos z.im_pos] using Complex.abs_im_le_norm ((z : ℂ) - x)
  -- the upper disc
  obtain ⟨δ, hδ, hδD⟩ := exists_isNearMap_of_relDist
    (fun z => by rw [hD]; exact s.isEndDisc.snd_ne_zero z) hε
  have hrad : ∀ᶠ n in atTop, ∀ i, s.radius n i ≤ ε := by
    refine eventually_all.2 fun i => ?_
    by_cases hi : i ∈ s.broken
    · exact (s.tendstoStar.tendsto_radius i hi).1.eventually_le_const hε
    · obtain ⟨j, rfl, -⟩ := s.tendstoStar.existsUnique i hi
      exact .of_forall fun n => ((s.tendstoStar.free j hi n).2.trans_le hε.le)
  -- the lower ones
  have hsize : ∀ i ∈ s.broken, Tendsto (fun n => s.size n i) atTop (𝓝 0) := by
    intro i hi
    have h1 := (s.tendstoStar.tendsto_radius i hi).1.div_atTop
      (s.tendstoStar.tendsto_radius i hi).2
    refine h1.congr fun n => div_div_cancel₀ (s.tendstoStar.pos n i hi).2.2.ne'
  have hlow : ∀ᶠ n in atTop, ∀ i, i ∈ s.broken → s.size n i < ε ∧
      ‖(s.size n i * Complex.I + s.place n i - s.point i : ℂ)‖ < ε ∧
        ∀ v : HalfMap, (∀ z : ℍ, v z = scaleFibre (s.lowerFactor n i) (scaleFibre (s.factor n)
          (u (s.index n) (s.shift n + s.unit n * (s.place n i + s.size n i * z))))) →
            IsNearMap ε v (E i) := by
    refine eventually_all.2 fun i => ?_
    by_cases hi : i ∈ s.broken
    swap
    · exact .of_forall fun n h => absurd h hi
    obtain ⟨δ, hδ, hδE⟩ := exists_isNearMap_of_relDist
      (fun z => by rw [hE i hi]; exact (s.isEndDisc_lower i hi).2.snd_ne_zero z) hε
    have h1 : Tendsto (fun n => (s.size n i * Complex.I + s.place n i - s.point i : ℂ)) atTop
        (𝓝 0) := by
      have h2 := ((hsize i hi).ofReal.mul_const Complex.I).add
        (s.tendstoStar.top.tendsto_point i).ofReal
      simpa using h2.sub_const (s.point i : ℂ)
    filter_upwards [(hsize i hi).eventually_lt_const hε,
      h1.norm.eventually_lt_const (u := ε) (by simpa),
      (s.tendstoStar.tendsto_radius i hi).2.eventually_ge_atTop ε⁻¹,
      (s.tendstoStar.lower i hi).near ε hε δ hδ] with n hn hn1 hn2 hn3
    refine fun _ => ⟨hn, hn1, fun v hv => hδE v fun z hz hz' => ?_⟩
    rw [hv, hE i hi]
    obtain ⟨hn4, -, -⟩ := s.tendstoStar.pos n i hi
    refine hn3 z ⟨z.im_pos.le, ?_, fun j _ h2 => ?_⟩ fun j => hz'.trans (him z _)
    · rw [le_div_iff₀ hn4] at hn2
      nlinarith
    · simpa [hn4.ne', z.im_pos.ne'] using congrArg Complex.im h2
  filter_upwards [hrad, s.tendstoStar.top.near ε hε δ hδ, hlow] with n hn hn1 hn2
  obtain ⟨g, hg0, hg⟩ := exists_smul_eq_add_mul (s.shift n) (s.pos n).1
  refine ⟨g, hg0, hδD _ fun z hz hz' => ?_, fun i hi => ?_⟩
  · have h1 := hn1 z ⟨z.im_pos.le, fun i => ⟨fun h2 => z.im_pos.ne' (by
      simpa using congrArg Complex.im h2), (hn i).trans (hz'.trans (him z _))⟩⟩
        fun i => hz'.trans (him z _)
    rw [hD]
    rwa [← hg, ← hU] at h1
  · obtain ⟨h1, h2, h3⟩ := hn2 i hi
    have ht := (s.tendstoStar.pos n i hi).1
    obtain ⟨h, hh0, hh⟩ := exists_smul_eq_add_mul (s.place n i) ht
    refine ⟨h, hh0, ?_, ?_, h3 _ fun z => ?_⟩
    · change ‖((h • I : ℍ) : ℂ) - s.point i‖ < ε
      rwa [hh, coe_I, add_comm (s.place n i : ℂ)]
    · have h4 : s.size n i * (h⁻¹ • I : ℍ).im = 1 := by
        have h5 := congrArg Complex.im (hh (h⁻¹ • I))
        rw [smul_inv_smul] at h5
        simpa using h5.symm
      refine lt_of_lt_of_le ?_ ((le_abs_self _).trans (Complex.abs_im_le_norm _))
      change ε⁻¹ < (h⁻¹ • I : ℍ).im
      rw [eq_inv_of_mul_eq_one_right h4]
      exact inv_strictAnti₀ ht h1
    · change ((U (s.index n) ((g * h) • z)).1, _ • (U (s.index n) ((g * h) • z)).2) = _
      rw [mul_smul, hU, hg, hh, mul_comm (s.factor n), ← smul_smul]
      rfl

end KnotContact.Compactness
