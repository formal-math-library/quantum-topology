/-
A map of the pair of pants which preserves orientation and the outer circle turns its holes once.
-/
import Canon.Lemmas.ContinuousLog.Holes
import Canon.Lemmas.Surface.HalfTwistModel

/-!
# How a map of the pair of pants carries its holes

Let a continuous map `g` of the standard pair of pants into itself preserve the outer circle and
the orientation at `0`, and carry the circles of the two holes to such circles.  Far out the
points turn about the image of `0` as often as their images do, and the holes do not count, so `g`
turns each hole once, in the positive sense.

## Main results

* `FurtherNotions.LegoGraph.hasLogOn_hole`: the turn of the right hole.
* `FurtherNotions.LegoGraph.exists_exponents`: the functions without zeros on the pair of pants.
-/

open Metric Set Complex Surface Surface.Planar Surface.PantsModel ContinuousLog

namespace FurtherNotions.LegoGraph

/-- The centres of the holes are no points of the pair of pants. -/
theorem ne_centre (x : Pants) : (x : ℂ) + 1 ≠ 0 ∧ (x : ℂ) - 1 ≠ 0 := by
  have h := (carrier_eq ▸ x.2 : (x : ℂ) ∈ holedDisc 2 pantsHoles).2
  constructor <;> intro e <;> refine h ?_
  · rw [eq_neg_of_add_eq_zero_left e]
    simp [pantsHoles]
  · rw [sub_eq_zero.1 e]
    simp [pantsHoles]

/-- On a disc without `w` the function `z - w` has a continuous logarithm. -/
theorem hasLogOn_sub {c w : ℂ} {r : ℝ} (h : w ∉ closedBall c r) :
    HasLogOn (fun z => z - w) (closedBall c r) :=
  hasLogOn_of_isCompact_convex (isCompact_closedBall _ _) (convex_closedBall _ _)
    (continuous_id.sub continuous_const).continuousOn fun _ hz e => h (sub_eq_zero.1 e ▸ hz)

/-- A point on a circle turns equally about two points inside it. -/
theorem hasLogOn_div_sphere {a b : ℂ} {r : ℝ} (ha : a ∈ ball (0 : ℂ) r) (hb : b ∈ ball (0 : ℂ) r) :
    HasLogOn (fun w => (w - a) / (w - b)) (sphere (0 : ℂ) r) := by
  have hne : ∀ w ∈ sphere (0 : ℂ) r, w - b ≠ 0 := fun w hw e => by
    rw [sub_eq_zero.1 e, mem_sphere] at hw
    exact (mem_ball.1 hb).ne hw
  have hs : ∀ w ∈ sphere (0 : ℂ) r, (w - a) / (w - b) ∈ slitPlane := fun w hw => by
    by_contra h
    rw [mem_slitPlane_iff_not_le_zero, not_not, Complex.le_def] at h
    obtain ⟨t, ht, e⟩ : ∃ t : ℝ, 0 ≤ t ∧ (w - a) / (w - b) = -(t : ℂ) :=
      ⟨-((w - a) / (w - b)).re, by simpa using h.1, by apply Complex.ext <;> simp [h.2]⟩
    rw [div_eq_iff (hne w hw)] at e
    have h1 : (1 + t : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (1 + t : ℝ) ≠ 0)
    refine absurd (mem_sphere.1 hw) (mem_ball.1 ((convex_ball (0 : ℂ) r).segment_subset ha hb
      ⟨1 / (1 + t), t / (1 + t), by positivity, by positivity, by field_simp, ?_⟩)).ne
    simp only [real_smul]
    push_cast
    field_simp
    linear_combination -e
  exact ⟨fun w => log ((w - a) / (w - b)), ContinuousOn.clog ((continuousOn_id.sub
    continuousOn_const).div (continuousOn_id.sub continuousOn_const) hne) hs,
    fun w hw => (exp_log (slitPlane_ne_zero (hs w hw))).symm⟩

/-- A map which preserves orientation at `0` turns once about its value there on small circles. -/
theorem exists_hasLogOn_div {g : ℂ → ℂ} (ho : IsOrientationPreservingAt g 0) :
    ∃ ε > (0 : ℝ), ∀ r ∈ Ioo 0 ε, HasLogOn (fun z => (g z - g 0) / z) (sphere 0 r) := by
  obtain ⟨-, ε, hε, f, f', hf, hf', ⟨H⟩⟩ := ho
  refine ⟨ε, hε, fun r hr => ?_⟩
  have hmem : ∀ z ∈ sphere (0 : ℂ) r, z ∈ ball (0 : ℂ) ε \ {0} := fun z hz =>
    ⟨mem_ball.2 ((mem_sphere.1 hz).trans_lt hr.2), fun e => hr.1.ne' (by
      rw [mem_singleton_iff.1 e, mem_sphere, dist_self] at hz
      exact hz.symm)⟩
  have hK : CompactSpace (sphere (0 : ℂ) r) := isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  let G : sphere (0 : ℂ) r × ℝ → ℂ := fun p =>
    H (projIcc 0 1 zero_le_one p.2, ⟨p.1, hmem _ p.1.2⟩)
  obtain ⟨ψ, hψ, he⟩ := exists_log_of_homotopy isCompact_univ G (by
    have : Continuous G := continuous_subtype_val.comp (H.continuous.comp
      ((continuous_projIcc.comp continuous_snd).prodMk
        ((continuous_subtype_val.comp continuous_fst).subtype_mk _)))
    exact this.continuousOn) fun p _ => (H _).2
  refine ⟨fun z => open Classical in if h : z ∈ sphere (0 : ℂ) r then -ψ ⟨z, h⟩ else 0, ?_,
    fun z hz => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (continuousOn_univ.1 hψ).neg.congr fun z => ?_
    simp [Set.domRestrict]
  · have h : z = (g z - g 0) * exp (ψ ⟨z, hz⟩) := by
      simpa [G, hf, hf', Set.Icc.mk_zero, Set.Icc.mk_one] using he ⟨z, hz⟩ (mem_univ _)
    have hz0 : z ≠ 0 := (hmem z hz).2
    beta_reduce
    rw [dif_pos hz, exp_neg, div_eq_iff hz0, eq_inv_mul_iff_mul_eq₀ (exp_ne_zero _), mul_comm]
    exact h.symm

/-- A function without zeros on the pair of pants is `(z + 1) ^ a * (z - 1) ^ b` for some integers
`a` and `b`, up to an exponential. -/
theorem exists_exponents {f : ℂ → ℂ} (hf : ContinuousOn f pants.carrier)
    (h0 : ∀ z ∈ pants.carrier, f z ≠ 0) : ∃ (a b : ℤ) (F : ℂ → ℂ), ContinuousOn F pants.carrier ∧
      ∀ z ∈ pants.carrier, f z = (z + 1) ^ a * (z - 1) ^ b * exp (F z) := by
  have hcar : pants.carrier = closedBall 0 2 \
      ⋃ i : Fin 2, ball ((![-1, 1] i : ℝ) : ℂ) (![1 / 2, 1 / 2] i) := by
    rw [carrier_eq]
    ext z
    simp [holedDisc, pantsHoles]
  obtain ⟨d, F, hF, he⟩ := exists_zpow_hasLogOn_holes 2 (closedBall 0 2) ![-1, 1] ![1 / 2, 1 / 2]
    (isCompact_closedBall _ _) (convex_closedBall _ _) (fun i => by fin_cases i <;> simp)
    (fun i => by
      refine closedBall_subset_closedBall' ?_
      fin_cases i <;> simp <;> norm_num) (fun i j h => by
      fin_cases i <;> fin_cases j <;> simp at h ⊢; norm_num) f (hcar ▸ hf) (hcar ▸ h0)
  rw [← hcar] at hF he
  refine ⟨d 0, d 1, F, hF, fun z hz => ?_⟩
  obtain ⟨h1, h2⟩ := ne_centre ⟨z, hz⟩
  rw [← he z hz]
  simp [Fin.prod_univ_two, zpow_neg]
  field_simp

/-- If `(z + 1) ^ a * (z - 1) ^ b` does not turn about the right hole, then `b = 0`. -/
theorem exponent_right {a b : ℤ}
    (h : HasLogOn (fun z : ℂ => (z + 1) ^ a * (z - 1) ^ b) (sphere 1 (1 / 2))) : b = 0 :=
  eq_zero_of_hasLogOn_prod_zpow_sphere (c := ![-1, 1]) (r := ![1 / 2, 1 / 2])
    (fun i => by fin_cases i <;> simp) (fun i j h => by
      fin_cases i <;> fin_cases j <;> simp at h ⊢; norm_num) ![a, b] 1 (by
        simpa [Fin.prod_univ_two] using h)

/-- If `(z + 1) ^ a * (z - 1) ^ b` does not turn about the left hole, then `a = 0`. -/
theorem exponent_left {a b : ℤ}
    (h : HasLogOn (fun z : ℂ => (z + 1) ^ a * (z - 1) ^ b) (sphere (-1) (1 / 2))) : a = 0 :=
  eq_zero_of_hasLogOn_prod_zpow_sphere (c := ![-1, 1]) (r := ![1 / 2, 1 / 2])
    (fun i => by fin_cases i <;> simp) (fun i j h => by
      fin_cases i <;> fin_cases j <;> simp at h ⊢; norm_num) ![a, b] 0 (by
        simpa [Fin.prod_univ_two] using h)

/-- A map of the pair of pants which preserves the orientation and the outer circle carries the
circle of the right hole once, in the positive sense, about the centre `c` of its image. -/
theorem hasLogOn_hole {g : ℂ → ℂ} (hc : ContinuousOn g pants.carrier) (h0 : g 0 ∈ pants.inner)
    (hne : ∀ z ∈ pants.carrier, z ≠ 0 → g z ≠ g 0) (ho : IsOrientationPreservingAt g 0)
    (hout : MapsTo g (sphere 0 2) (sphere 0 2)) {c : ℂ} (hcc : c = 1 ∨ c = -1)
    (hgc : ∀ z ∈ pants.carrier, g z ≠ c)
    (hl : MapsTo g (sphere (-1) (1 / 2)) (sphere (-c) (1 / 2)))
    (hr : MapsTo g (sphere 1 (1 / 2)) (sphere c (1 / 2))) :
    HasLogOn (fun z => (g z - c) / (z - 1)) (sphere 1 (1 / 2)) := by
  have hC : ∀ {z : ℂ}, z ∈ pants.carrier ↔ ‖z‖ ≤ 2 ∧ 1 / 2 ≤ ‖z + 1‖ ∧ 1 / 2 ≤ ‖z - 1‖ := by
    intro z
    rw [carrier_eq]
    simp [holedDisc, pantsHoles, dist_eq_norm]
  obtain ⟨hg2, hgl, hgr⟩ := mem_openHoledDisc_pants.1 (inner_eq ▸ h0)
  -- the circles lie in the pair of pants
  have hO : sphere (0 : ℂ) 2 ⊆ pants.carrier := by simpa [pants] using pants.sphere_subset_carrier 0
  have hL : sphere (-1 : ℂ) (1 / 2) ⊆ pants.carrier := by
    simpa [pants] using pants.sphere_subset_carrier 1
  have hR : sphere (1 : ℂ) (1 / 2) ⊆ pants.carrier := by
    simpa [pants] using pants.sphere_subset_carrier 2
  -- on the outer circle the map turns about `g 0` as the identity turns about `0`
  have hkey : HasLogOn (fun z => (g z - g 0) / z) (sphere 0 2) := by
    obtain ⟨ε, hε, hlog⟩ := exists_hasLogOn_div ho
    set r : ℝ := min (1 / 4) (ε / 2) with hr'
    have hr0 : 0 < r := lt_min (by norm_num) (by positivity)
    have hr4 : r ≤ 1 / 4 := min_le_left _ _
    have hrε : r < ε := (min_le_right _ _).trans_lt (by linarith)
    have hpos : ∀ i : Fin 3, 0 < ![1 / 2, r, 1 / 2] i := fun i => by fin_cases i <;> simp [hr0]
    have hsep : ∀ i j : Fin 3, i < j →
        ![-1, 0, (1 : ℝ)] i + ![1 / 2, r, 1 / 2] i < ![-1, 0, 1] j - ![1 / 2, r, 1 / 2] j :=
      fun i j h => by
        fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> linarith
    set K : Set ℂ := closedBall 0 2 \
      ⋃ i : Fin 3, ball ((![-1, 0, (1 : ℝ)] i : ℝ) : ℂ) (![1 / 2, r, 1 / 2] i) with hK
    have hmem : ∀ {z : ℂ}, z ∈ K ↔ z ∈ pants.carrier ∧ r ≤ ‖z‖ := by
      intro z
      rw [hC, hK]
      simp [Fin.forall_fin_succ, dist_eq_norm]
      tauto
    obtain ⟨d, hd⟩ := exists_zpow_hasLogOn_holes 3 (closedBall 0 2) ![-1, 0, 1] ![1 / 2, r, 1 / 2]
      (isCompact_closedBall _ _) (convex_closedBall _ _) hpos (fun i => by
        refine closedBall_subset_closedBall' ?_
        fin_cases i <;> simp <;> linarith) hsep (fun z => g z - g 0)
      ((hc.sub continuousOn_const).mono fun z hz => (hmem.1 hz).1) fun z hz =>
        sub_ne_zero.2 (hne z (hmem.1 hz).1 fun e => by
          have := (hmem.1 hz).2
          rw [e, norm_zero] at this
          linarith)
    have hfar : ∀ {a z : ℂ}, ‖a‖ = 1 → z ∈ sphere a (1 / 2) → r ≤ ‖z‖ := by
      intro a z ha hz
      have h := norm_sub_norm_le a (a - z)
      rw [sub_sub_cancel, ha, norm_sub_rev a z, mem_sphere_iff_norm.1 hz] at h
      linarith
    have hgood : ∀ {a w : ℂ}, ‖a‖ = 1 → sphere a (1 / 2) ⊆ pants.carrier → (w = 1 ∨ w = -1) →
        MapsTo g (sphere a (1 / 2)) (sphere w (1 / 2)) →
        HasLogOn (fun z => ∏ i : Fin 3, (z - (![-1, 0, (1 : ℝ)] i : ℝ)) ^ (-d i))
          (sphere a (1 / 2)) := by
      intro a w ha hsub hw hm
      have h1 : HasLogOn (fun z => g z - g 0) (sphere a (1 / 2)) := by
        refine (hasLogOn_sub (c := w) (r := 1 / 2) (w := g 0) fun h => ?_).comp (hc.mono hsub)
          fun z hz => sphere_subset_closedBall (hm hz)
        rw [mem_closedBall, dist_eq_norm] at h
        rcases hw with rfl | rfl
        · linarith
        · rw [sub_neg_eq_add] at h
          linarith
      refine ((hd.mono fun z hz => hmem.2 ⟨hsub hz, hfar ha hz⟩).div h1).congr fun z hz => ?_
      rw [mul_div_cancel_left₀ _ (h1.ne_zero hz)]
    have e0 : -d 0 = 0 := eq_zero_of_hasLogOn_prod_zpow_sphere hpos hsep (fun i => -d i) 0 (by
      simpa using hgood (a := -1) (by simp) hL (by rcases hcc with rfl | rfl <;> simp) hl)
    have e2 : -d 2 = 0 := eq_zero_of_hasLogOn_prod_zpow_sphere hpos hsep (fun i => -d i) 2 (by
      simpa using hgood (a := 1) (by simp) hR hcc hr)
    have e1 : 1 - d 1 = 0 := eq_zero_of_hasLogOn_prod_zpow_sphere hpos hsep
      ![-d 0, 1 - d 1, -d 2] 1 (by
        have hsub : sphere (0 : ℂ) r ⊆ K := fun z hz => by
          rw [mem_sphere_zero_iff_norm] at hz
          have h1 := norm_sub_norm_le (1 : ℂ) (-z)
          have h2 := norm_sub_norm_le (1 : ℂ) z
          rw [norm_neg, sub_neg_eq_add, add_comm, norm_one] at h1
          rw [norm_sub_rev, norm_one] at h2
          exact hmem.2 ⟨hC.2 ⟨by linarith, by linarith, by linarith⟩, hz.ge⟩
        have h1 := hlog r ⟨hr0, hrε⟩
        have h := (hd.mono hsub).div h1
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Complex.ofReal_zero]
        refine h.congr fun z hz => ?_
        obtain ⟨ha, hz0⟩ := div_ne_zero_iff.1 (h1.ne_zero hz)
        simp [Fin.prod_univ_succ]
        field_simp
        rw [← zpow_add₀ hz0, sub_add_cancel, zpow_one])
    refine (hd.mono fun z hz => hmem.2 ⟨hO hz, ?_⟩).congr fun z hz => ?_
    · rw [mem_sphere_zero_iff_norm.1 hz]
      linarith
    · simp [Fin.prod_univ_succ, show d 0 = 0 by omega, show d 1 = 1 by omega,
        show d 2 = 0 by omega, div_eq_mul_inv]
  -- so the exponents of the map about the centre `c` are those of `z - 1`
  obtain ⟨a, b, F, hF, he⟩ := exists_exponents (f := fun z => g z - c)
    (hc.sub continuousOn_const) fun z hz => sub_ne_zero.2 (hgc z hz)
  have ea : a = 0 := exponent_left (b := b) (by
    have h1 : HasLogOn (fun z => g z - c) (sphere (-1) (1 / 2)) :=
      (hasLogOn_sub (c := -c) (r := 1 / 2) (w := c) fun h => by
        rw [mem_closedBall, dist_eq_norm, sub_neg_eq_add, ← two_mul, norm_mul] at h
        rcases hcc with rfl | rfl <;> norm_num at h).comp (hc.mono hL)
          fun z hz => sphere_subset_closedBall (hl hz)
    refine (h1.div (hasLogOn_exp (hF.mono hL))).congr fun z hz => ?_
    rw [he z (hL hz), mul_div_cancel_right₀ _ (exp_ne_zero _)])
  have eb : 1 - b = 0 := eq_zero_of_hasLogOn_zpow_sphere (c := 0) (r := 2) two_pos (by
    have hb : ∀ w : ℂ, w = 1 ∨ w = -1 → w ∈ ball (0 : ℂ) 2 := by rintro _ (rfl | rfl) <;> simp
    have hA : HasLogOn (fun z => (g z - c) / (g z - g 0)) (sphere 0 2) :=
      (hasLogOn_div_sphere (hb c hcc) (mem_ball_zero_iff.2 hg2)).comp (hc.mono hO) hout
    have hB : HasLogOn (fun z : ℂ => (z - 1) / z) (sphere 0 2) := by
      simpa using hasLogOn_div_sphere (hb 1 (.inl rfl)) (mem_ball_self two_pos)
    refine ((hasLogOn_exp (hF.mono hO)).div
      ((hA.mul hkey).mul (hB.zpow (-b)))).congr fun z hz => ?_
    obtain ⟨h1, h2⟩ := div_ne_zero_iff.1 (hA.ne_zero hz)
    obtain ⟨h3, h4⟩ := div_ne_zero_iff.1 (hB.ne_zero hz)
    have e := he z (hO hz)
    rw [ea, zpow_zero, one_mul, mul_comm, ← div_eq_iff (zpow_ne_zero _ h3)] at e
    rw [← e, sub_zero, zpow_sub₀ h4, zpow_one, zpow_neg, div_zpow]
    field_simp)
  refine (hasLogOn_exp (hF.mono hR)).congr fun z hz => ?_
  rw [he z (hR hz), ea, show b = 1 by omega, zpow_zero, one_mul, zpow_one,
    mul_div_cancel_left₀ _ (ne_centre ⟨z, hR hz⟩).2]

end FurtherNotions.LegoGraph
