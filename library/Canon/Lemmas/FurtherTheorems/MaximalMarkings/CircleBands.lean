/-
Homeomorphisms of a disc with a row of holes with given values on its circles.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.CircleCompare
import Canon.Lemmas.Jordan.CutHomeomorph
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.ChartCriterion
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.DrawnCut

/-!
# Turning the circles of a disc with holes

For increasing lifts of homeomorphisms of the circles of a disc with a row of holes which fix the
lowest points, a homeomorphism of the plane acts through them on the circles and moves only points
near the circles.

## Main definition

* `FurtherTheorems.MaximalMarkings.rims`: the centres and radii of the circles.

## Main result

* `FurtherTheorems.MaximalMarkings.IsRowDisc.exists_bandHomeo`.
-/

open Metric Set Filter Surface.Planar BordismPresentation.GenusZero
open scoped Topology

noncomputable section

namespace FurtherTheorems.MaximalMarkings

/-- **Turning one circle.**  The homeomorphism keeps all concentric circles and is the identity on
those far from the given one. -/
theorem exists_bandHomeo (c : ℂ) (G : CircleLift) (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ κ : ℂ ≃ₜ ℂ, ∀ s : ℝ, 0 ≤ s → ∃ t ∈ Icc (0 : ℝ) 1, (s = r → t = 1) ∧
      (ε ≤ |s - r| → t = 0) ∧
      ∀ x, κ (circlePoint c s x) = circlePoint c s (x + t * (G.toFun x - x)) := by
  have hB : Continuous fun _ : ℝ => (1 : ℝ) := continuous_const
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨κ, hκ⟩ := Jordan.exists_homeomorph_of_bijective
    ((continuous_reparamMap c G hB r ε).comp (Continuous.prodMk_right (1 : ℝ)))
    (bijective_reparamMap c G hB r hε h1)
  refine ⟨κ, fun s hs => ⟨bandWeight r ε s, bandWeight_mem hε, fun e => by simp [bandWeight, e],
    fun h => max_eq_left (by linarith [(one_le_div hε).2 h]), fun x => ?_⟩⟩
  rcases hs.eq_or_lt with rfl | hs
  · rw [hκ]
    simp [reparamMap, circlePoint]
  set z : ℂ := Complex.exp ((2 * Real.pi * x - Real.pi / 2 : ℝ) * Complex.I) * (s : ℂ) with hz
  have hzn : ‖z‖ = s := by
    rw [hz, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hs.le]
  have h := exp_turnAngle z
  rw [hzn] at h
  conv_rhs at h => rw [hz]
  rw [mul_left_inj' (by exact_mod_cast hs.ne'), Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨k, hk⟩ := h
  have hk' := congrArg Complex.im hk
  simp at hk'
  have e : turnAngle z = x + k := by
    refine mul_left_cancel₀ (by positivity : 2 * Real.pi ≠ 0) ?_
    linarith
  have hα : sectorWidth (fun _ => (1 : ℝ)) s = 0 := by simp [sectorWidth]
  have hd : displacement G (fun _ => 1) r ε s (x + k) = bandWeight r ε s * (G.toFun x - x) := by
    rw [displacement_add_int, displacement, squeeze, hα, mul_zero, sub_zero, sub_zero,
      add_zero, one_mul, div_one, max_eq_right (Int.fract_nonneg x)]
    have := G.map_add_int (Int.fract x) ⌊x⌋
    rw [Int.fract_add_floor] at this
    rw [this]
    congr 1
    linarith [Int.fract_add_floor x]
  have hκ' : κ (circlePoint c s x) = reparamMap c G (fun _ => 1) r ε 1 (c + z) := hκ _
  rw [hκ', reparamMap, add_sub_cancel_left, hzn, e, hd, circlePoint, hz, mul_right_comm,
    ← Complex.exp_add]
  congr 3
  push_cast
  ring

/-- The centres and radii of the boundary circles of a disc with holes. -/
def rims (R : ℝ) (a : Finset ℂ) : Finset (ℂ × ℝ) :=
  insert (0, R) (a.image fun z => (z, 1 / 2))

variable {R : ℝ} {a : Finset ℂ}

/-- A statement about the circles. -/
theorem forall_rims {p : ℂ × ℝ → Prop} :
    (∀ i ∈ rims R a, p i) ↔ p (0, R) ∧ ∀ z ∈ a, p (z, 1 / 2) := by
  simp only [rims, Finset.forall_mem_insert, Finset.forall_mem_image]

/-- The second circle lies around the first one, beside it or inside it, at a distance of more than
`δ`. -/
def IsApart (i j : ℂ × ℝ) (δ : ℝ) : Prop :=
  ‖i.1 - j.1‖ + i.2 + δ < j.2 ∨ i.2 + j.2 + δ < ‖i.1 - j.1‖ ∨ j.2 + ‖i.1 - j.1‖ + δ < i.2

/-- The circles of a disc with a row of holes are apart. -/
theorem IsRowDisc.eventually_isApart (h : IsRowDisc R a) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i ∈ rims R a, ∀ j ∈ rims R a, i ≠ j → IsApart i j (2 * ε) := by
  have key : ∀ i j, IsApart i j 0 → ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsApart i j (2 * ε) := by
    intro i j hij
    have hc : ∀ c : ℝ, Tendsto (fun ε : ℝ => c + 2 * ε) (𝓝[>] 0) (𝓝 (c + 2 * 0)) := fun c =>
      ((by fun_prop : Continuous fun ε : ℝ => c + 2 * ε).tendsto 0).mono_left nhdsWithin_le_nhds
    rcases hij with hij | hij | hij
    · filter_upwards [(hc _).eventually_lt_const (by simpa using hij)] with ε hε using Or.inl hε
    · filter_upwards [(hc _).eventually_lt_const (by simpa using hij)] with ε hε using
        Or.inr (Or.inl hε)
    · filter_upwards [(hc _).eventually_lt_const (by simpa using hij)] with ε hε using
        Or.inr (Or.inr hε)
  refine (Filter.eventually_all_finset _).2 fun i hi => (Filter.eventually_all_finset _).2
    fun j hj => ?_
  by_cases hij : i = j
  · exact Eventually.of_forall fun ε hne => (hne hij).elim
  refine (key i j ?_).mono fun ε hε _ => hε
  revert hij
  revert j
  revert i
  refine forall_rims.2 ⟨forall_rims.2 ⟨fun h => (h rfl).elim, fun w hw _ => Or.inr (Or.inr ?_)⟩,
    fun z hz => forall_rims.2 ⟨fun _ => Or.inl ?_, fun w hw hne => Or.inr (Or.inl ?_)⟩⟩
  · have := (h.mem w hw).2
    simp only [zero_sub, norm_neg]
    linarith
  · have := (h.mem z hz).2
    simp only [sub_zero]
    linarith
  · have : 1 < dist z w := h.pairwise hz hw fun e => hne (by rw [e])
    rw [dist_eq_norm] at this
    simp only
    linarith

/-- A point in the bands about two circles which are apart. -/
theorem IsApart.le_abs_sub {i j : ℂ × ℝ} {ε : ℝ} (h : IsApart i j (2 * ε)) {z : ℂ}
    (hz : |‖z - i.1‖ - i.2| < ε) : ε ≤ |‖z - j.1‖ - j.2| := by
  have h1 := norm_sub_le_norm_sub_add_norm_sub z i.1 j.1
  have h2 := norm_sub_le_norm_sub_add_norm_sub i.1 z j.1
  have h3 := norm_sub_le_norm_sub_add_norm_sub z j.1 i.1
  rw [norm_sub_rev i.1 z] at h2
  rw [norm_sub_rev j.1 i.1] at h3
  rw [abs_lt] at hz
  rw [le_abs]
  rcases h with h | h | h
  · right; linarith
  · left; linarith
  · left; linarith

/-- **Turning all circles of a disc with a row of holes.** -/
theorem IsRowDisc.exists_bandHomeo (h : IsRowDisc R a) (G : ℂ × ℝ → CircleLift) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ κ : ℂ ≃ₜ ℂ,
      (∀ z, (κ z ∈ holedDisc R a ↔ z ∈ holedDisc R a) ∧
        (κ z ∈ openHoledDisc R a ↔ z ∈ openHoledDisc R a)) ∧
      (∀ i ∈ rims R a, ∀ s, 0 ≤ s → |s - i.2| < ε → ∃ t ∈ Icc (0 : ℝ) 1, (s = i.2 → t = 1) ∧
        ∀ x, κ (circlePoint i.1 s x) = circlePoint i.1 s (x + t * ((G i).toFun x - x))) ∧
      ∀ z, (∀ i ∈ rims R a, ε ≤ |‖z - i.1‖ - i.2|) → κ z = z := by
  classical
  filter_upwards [h.eventually_isApart, self_mem_nhdsWithin] with ε hap hε
  suffices ∀ s ⊆ rims R a, ∃ κ : ℂ ≃ₜ ℂ,
      (∀ z, ∀ j ∈ rims R a, (‖κ z - j.1‖ < j.2 ↔ ‖z - j.1‖ < j.2) ∧
        (‖κ z - j.1‖ ≤ j.2 ↔ ‖z - j.1‖ ≤ j.2)) ∧
      (∀ i ∈ s, ∀ s, 0 ≤ s → |s - i.2| < ε → ∃ t ∈ Icc (0 : ℝ) 1, (s = i.2 → t = 1) ∧
        ∀ x, κ (circlePoint i.1 s x) = circlePoint i.1 s (x + t * ((G i).toFun x - x))) ∧
      ∀ z, (∀ i ∈ s, ε ≤ |‖z - i.1‖ - i.2|) → κ z = z by
    obtain ⟨κ, h1, h2, h3⟩ := this _ Finset.Subset.rfl
    refine ⟨κ, fun z => ?_, h2, h3⟩
    have h1z := forall_rims.1 (h1 z)
    simp only [sub_zero] at h1z
    rw [mem_holedDisc_iff, mem_holedDisc_iff, mem_openHoledDisc_iff, mem_openHoledDisc_iff]
    exact ⟨and_congr h1z.1.2 (forall₂_congr fun w hw => by
      rw [← not_lt, (h1z.2 w hw).1, not_lt]), and_congr h1z.1.1 (forall₂_congr fun w hw => by
      rw [← not_le, (h1z.2 w hw).2, not_le])⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun _ => ⟨Homeomorph.refl ℂ, fun _ _ _ => ⟨Iff.rfl, Iff.rfl⟩, by simp,
      fun _ _ => rfl⟩
  | insert i s his ih =>
    intro hs
    rw [Finset.insert_subset_iff] at hs
    obtain ⟨κ, h1, h2, h3⟩ := ih hs.2
    obtain ⟨τ, hτ⟩ := MaximalMarkings.exists_bandHomeo i.1 (G i) i.2 hε
    have hpt : ∀ (c w : ℂ), ∃ x, circlePoint c ‖w - c‖ x = w := fun c w =>
      (range_circlePoint c (norm_nonneg _)).symm.subset (mem_sphere_iff_norm.2 rfl)
    have hn : ∀ w, ‖τ w - i.1‖ = ‖w - i.1‖ := fun w => by
      obtain ⟨x, hx⟩ := hpt i.1 w
      obtain ⟨t, -, -, -, ht⟩ := hτ ‖w - i.1‖ (norm_nonneg _)
      rw [← hx, ht, norm_circlePoint_sub _ (norm_nonneg _), norm_circlePoint_sub _ (norm_nonneg _)]
    have hfix : ∀ w, ε ≤ |‖w - i.1‖ - i.2| → τ w = w := fun w hw => by
      obtain ⟨x, hx⟩ := hpt i.1 w
      obtain ⟨t, -, -, h0, ht⟩ := hτ ‖w - i.1‖ (norm_nonneg _)
      rw [← hx, ht, h0 hw, zero_mul, add_zero]
    refine ⟨κ.trans τ, fun z j hj => ?_, fun j hj r hr hrj => ?_, fun z hz => ?_⟩
    · have hside : (‖τ (κ z) - j.1‖ < j.2 ↔ ‖κ z - j.1‖ < j.2) ∧
          (‖τ (κ z) - j.1‖ ≤ j.2 ↔ ‖κ z - j.1‖ ≤ j.2) := by
        by_cases hij : i = j
        · rw [← hij, hn]
          exact ⟨Iff.rfl, Iff.rfl⟩
        · refine side_eq hn hfix (Or.inr ?_) (κ z)
          have hε' : 0 < ε := hε
          rcases hap i hs.1 j hj hij with h' | h' | h'
          exacts [Or.inl (by linarith), Or.inr (Or.inl (by linarith)),
            Or.inr (Or.inr (by linarith))]
      exact ⟨hside.1.trans (h1 z j hj).1, hside.2.trans (h1 z j hj).2⟩
    · have hc : ∀ x, |‖circlePoint j.1 r x - j.1‖ - j.2| < ε := fun x => by
        rwa [norm_circlePoint_sub _ hr]
      rcases Finset.mem_insert.1 hj with rfl | hj'
      · obtain ⟨t, ht, ht1, -, htx⟩ := hτ r hr
        refine ⟨t, ht, ht1, fun x => ?_⟩
        rw [Homeomorph.trans_apply,
          h3 _ fun k hk => (hap j hs.1 k (hs.2 hk) ?_).le_abs_sub (hc x), htx]
        rintro rfl
        exact his hk
      · obtain ⟨t, ht, ht1, htx⟩ := h2 j hj' r hr hrj
        refine ⟨t, ht, ht1, fun x => ?_⟩
        rw [Homeomorph.trans_apply, htx, hfix _ ((hap j (hs.2 hj') i hs.1 ?_).le_abs_sub (hc _))]
        rintro rfl
        exact his hj'
    · rw [Homeomorph.trans_apply, h3 z fun j hj => hz j (Finset.mem_insert_of_mem hj),
        hfix z (hz i (Finset.mem_insert_self _ _))]

end FurtherTheorems.MaximalMarkings
