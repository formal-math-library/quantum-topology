/-
Two strands of a strip cross exactly when the order of their ends is reversed.
-/
import Canon.Lemmas.MarkedSurface.Moves.FlatArc
import Canon.Lemmas.MarkedSurface.Moves.TransverseFamily
import Canon.Lemmas.MarkedSurface.PlanarParity

/-!
# Strands of a strip

A strand is an arc that runs through the strip `|im z| ≤ π` of the plane from its lower to its upper
edge and is vertical outside the part `|im z| ≤ θ`.

* `FurtherNotions.IsStrand θ a b E`: the set `E` is a strand from `a - π i` to `b + π i`.
* `FurtherNotions.IsStrand.inter_nonempty_iff`: two strands with at most one common point, a transverse
  crossing, meet if and only if the order of their upper ends is the reverse of the order of their
  lower ends.

The complement of a strand in the open strip has a colouring with two colours, that of the points on
the left and that of the points on the right; the second strand changes its colour exactly at the
crossing.
-/

open Set Topology MarkedSurface
open scoped Real

namespace FurtherNotions

/-- The subset `E` of the plane is a *strand* from `a - π i` to `b + π i`: an arc in the strip
`|im z| ≤ π` which is vertical outside the part `|im z| ≤ θ` of the strip, where `0 ≤ θ < π`. -/
structure IsStrand (θ a b : ℝ) (E : Set ℂ) : Prop where
  /-- The middle part of the strip is not empty. -/
  nonneg : 0 ≤ θ
  /-- The middle part of the strip is not the whole strip. -/
  lt_pi : θ < π
  /-- The strand is an arc. -/
  isArc : Jordan.IsArc E ⟨a, -π⟩ ⟨b, π⟩
  /-- The strand runs in the strip. -/
  abs_im_le : ∀ z ∈ E, |z.im| ≤ π
  /-- The lower part is vertical. -/
  low : ∀ z ∈ E, z.im < -θ → z.re = a
  /-- The upper part is vertical. -/
  high : ∀ z ∈ E, θ < z.im → z.re = b

namespace IsStrand

variable {θ a b a' b' : ℝ} {E E' : Set ℂ}

/-- A strand passes through every height of the strip. -/
theorem exists_im_eq (h : IsStrand θ a b E) {y : ℝ} (hy : |y| ≤ π) : ∃ z ∈ E, z.im = y := by
  obtain ⟨z, hz, e⟩ := h.isArc.isPreconnected.intermediate_value h.isArc.left_mem h.isArc.right_mem
    Complex.continuous_im.continuousOn ⟨(abs_le.1 hy).1, (abs_le.1 hy).2⟩
  exact ⟨z, hz, e⟩

/-- The lower part of a strand is a vertical segment. -/
theorem mem_iff_of_im_lt (h : IsStrand θ a b E) {z : ℂ} (h1 : -π ≤ z.im) (h2 : z.im < -θ) :
    z ∈ E ↔ z.re = a := by
  refine ⟨fun hz => h.low z hz h2, fun hz => ?_⟩
  obtain ⟨w, hw, hwz⟩ := h.exists_im_eq (y := z.im)
    (abs_le.2 ⟨h1, by linarith [h.nonneg, Real.pi_pos]⟩)
  rwa [← Complex.ext ((h.low w hw (hwz ▸ h2)).trans hz.symm) hwz]

/-- The upper part of a strand is a vertical segment. -/
theorem mem_iff_of_lt_im (h : IsStrand θ a b E) {z : ℂ} (h1 : θ < z.im) (h2 : z.im ≤ π) :
    z ∈ E ↔ z.re = b := by
  refine ⟨fun hz => h.high z hz h1, fun hz => ?_⟩
  obtain ⟨w, hw, hwz⟩ := h.exists_im_eq (y := z.im)
    (abs_le.2 ⟨by linarith [h.nonneg, Real.pi_pos], h2⟩)
  rwa [← Complex.ext ((h.high w hw (hwz ▸ h1)).trans hz.symm) hwz]

/-- A point of a strand other than its ends is in the open strip. -/
theorem abs_im_lt (h : IsStrand θ a b E) {z : ℂ} (hz : z ∈ E) (ha : z ≠ ⟨a, -π⟩)
    (hb : z ≠ ⟨b, π⟩) : |z.im| < π := by
  refine (h.abs_im_le z hz).lt_of_ne fun e => ?_
  rcases (abs_eq Real.pi_pos.le).1 e with e | e
  · exact hb (Complex.ext (h.high z hz (e ▸ h.lt_pi)) e)
  · exact ha (Complex.ext (h.low z hz (e ▸ by linarith [h.lt_pi])) e)

/-- The complement of a strand in the open strip has a colouring which is `0` on the left and `1` on
the right of the two vertical parts of the strand. -/
theorem exists_colouring (h : IsStrand θ a b E) :
    ∃ (Ω : Set ℂ) (χ : ℂ → ZMod 2), IsOpen Ω ∧ {z | |z.im| < π} ⊆ Ω ∧ IsColouring E Ω χ ∧
      (∀ z : ℂ, -π < z.im → z.im < -θ → z.re ≠ a → (χ z = 0 ↔ z.re < a)) ∧
      ∀ z : ℂ, θ < z.im → z.im < π → z.re ≠ b → (χ z = 0 ↔ z.re < b) := by
  obtain ⟨N, hN⟩ : ∃ N : ℝ, ∀ z ∈ E, -N < z.re := by
    obtain ⟨R, hR⟩ := h.isArc.isCompact.isBounded.subset_closedBall (0 : ℂ)
    refine ⟨R + 1, fun z hz => ?_⟩
    have h1 : ‖z‖ ≤ R := mem_closedBall_zero_iff.1 (hR hz)
    linarith [neg_abs_le z.re, Complex.abs_re_le_norm z]
  have hΩ : IsOpen ({z : ℂ | |z.im| < π} ∪ {z : ℂ | z.re < -N}) :=
    (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const).union
      (isOpen_lt Complex.continuous_re continuous_const)
  have hne : ∀ z ∈ {z : ℂ | |z.im| < π} ∪ {z : ℂ | z.re < -N}, z ∈ E → |z.im| < π := by
    rintro z (hz | hz) hzE
    · exact hz
    · exact absurd (hN z hzE) (not_lt.2 (le_of_lt hz))
  obtain ⟨χ, hχ, hχ0⟩ := exists_isColouring_of_left (A := E) h.isArc.isCompact.isClosed hΩ (N := N)
    (fun z hz hzE => Or.inl (planarAt_of_isArc_of_mem_source (OpenPartialHomeomorph.refl ℂ) h.isArc
      hzE (fun e => by
        have := hne z hz hzE
        rw [e, abs_neg, abs_of_pos Real.pi_pos] at this
        exact lt_irrefl _ this) (fun e => by
        have := hne z hz hzE
        rw [e, abs_of_pos Real.pi_pos] at this
        exact lt_irrefl _ this) (mem_univ _)))
    (by
      rintro z (hz | hz) x hx
      · exact Or.inl hz
      · exact Or.inr (lt_of_le_of_lt hx hz))
    (fun z hz => Or.inr hz) hN
  refine ⟨_, χ, hΩ, subset_union_left, hχ, ?_⟩
  -- the colours on both sides of a vertical part between two heights
  have key : ∀ (c y₁ y₂ : ℝ), -π ≤ y₁ → y₂ ≤ π →
      (∀ z : ℂ, y₁ < z.im → z.im < y₂ → (z ∈ E ↔ z.re = c)) →
      ∀ z : ℂ, y₁ < z.im → z.im < y₂ → z.re ≠ c → (χ z = 0 ↔ z.re < c) := by
    intro c y₁ y₂ h1 h2 hE
    have hstrip : ∀ z : ℂ, y₁ < z.im → z.im < y₂ → |z.im| < π := fun z hz1 hz2 =>
      abs_lt.2 ⟨by linarith, by linarith⟩
    have hconv : ∀ s : Set ℂ, Convex ℝ s →
        IsPreconnected (s ∩ ({z | y₁ < z.im} ∩ {z | z.im < y₂})) := fun s hs =>
      (hs.inter ((convex_halfSpace_im_gt y₁).inter (convex_halfSpace_im_lt y₂))).isPreconnected
    have hleft : ∀ z : ℂ, y₁ < z.im → z.im < y₂ → z.re < c → χ z = 0 := fun z hz1 hz2 hz => by
      have hw : (⟨min z.re (-N) - 1, z.im⟩ : ℂ) ∈
          {z : ℂ | z.re < c} ∩ ({z | y₁ < z.im} ∩ {z | z.im < y₂}) := ⟨by
        change min z.re (-N) - 1 < c
        linarith [min_le_left z.re (-N)], hz1, hz2⟩
      rw [hχ.eq_of_isPreconnected (hconv _ (convex_halfSpace_re_lt c))
        (fun w hw => Or.inl (hstrip w hw.2.1 hw.2.2))
        (fun w hw hwE => absurd ((hE w hw.2.1 hw.2.2).1 hwE) (ne_of_lt hw.1)) ⟨hz, hz1, hz2⟩ hw]
      refine hχ0 _ ?_
      change min z.re (-N) - 1 < -N
      linarith [min_le_right z.re (-N)]
    intro z hz1 hz2 hz
    refine ⟨fun h0 => lt_of_not_ge fun hge => ?_, hleft z hz1 hz2⟩
    have hzc : c < z.re := lt_of_le_of_ne hge hz.symm
    have hright : ∀ w : ℂ, y₁ < w.im → w.im < y₂ → c < w.re → χ w = 0 := fun w hw1 hw2 hw => by
      rw [hχ.eq_of_isPreconnected (hconv _ (convex_halfSpace_re_gt c))
        (fun w hw => Or.inl (hstrip w hw.2.1 hw.2.2))
        (fun w hw hwE => absurd ((hE w hw.2.1 hw.2.2).1 hwE) (ne_of_gt hw.1)) ⟨hw, hw1, hw2⟩
        ⟨hzc, hz1, hz2⟩, h0]
    have hp : (⟨c, z.im⟩ : ℂ) ∈ E := (hE ⟨c, z.im⟩ hz1 hz2).2 rfl
    have hV : {w : ℂ | y₁ < w.im} ∩ {w | w.im < y₂} ∈ 𝓝 (⟨c, z.im⟩ : ℂ) :=
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im continuous_const)).mem_nhds ⟨hz1, hz2⟩
    obtain ⟨w, hw, w', hw', hwE, hwE', hne⟩ := hχ.2 ⟨c, z.im⟩
      (Or.inl (hstrip ⟨c, z.im⟩ hz1 hz2)) hp _ hV
    have hzero : ∀ w : ℂ, y₁ < w.im → w.im < y₂ → w ∉ E → χ w = 0 := fun w hw1 hw2 hwE => by
      rcases lt_or_gt_of_ne fun e => hwE ((hE w hw1 hw2).2 e) with hlt | hgt
      exacts [hleft w hw1 hw2 hlt, hright w hw1 hw2 hgt]
    exact hne ((hzero w hw.1 hw.2 hwE).trans (hzero w' hw'.1 hw'.2 hwE').symm)
  exact ⟨key a (-π) (-θ) le_rfl (by linarith [h.nonneg, Real.pi_pos]) fun z h1 h2 =>
    h.mem_iff_of_im_lt h1.le h2, key b θ π (by linarith [h.nonneg, Real.pi_pos]) le_rfl
    fun z h1 h2 => h.mem_iff_of_lt_im h1 h2.le⟩

/-- **Strands cross when the order of their ends is reversed.**  Let two strands with different
lower ends and different upper ends have at most one common point, where they cross.  They have a
common point if and only if the order of the upper ends is the reverse of the order of the lower
ends. -/
theorem inter_nonempty_iff (h : IsStrand θ a b E) (h' : IsStrand θ a' b' E') (ha : a' ≠ a)
    (hb : b' ≠ b) (hsub : (E ∩ E').Subsingleton) (hcross : ∀ p ∈ E ∩ E', CrossesAt E E' p) :
    (E ∩ E').Nonempty ↔ (a < a' ↔ b' < b) := by
  obtain ⟨Ω, χ, hΩo, hΩ, hχ, hlow, hhigh⟩ := h.exists_colouring
  obtain ⟨γ, hγ, hinj, himg, hγ0, hγ1⟩ := h'.isArc
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ E' := fun s hs => himg ▸ mem_image_of_mem γ hs
  have hin : ∀ s ∈ Ioo (0 : ℝ) 1, |(γ s).im| < π := fun s hs =>
    h'.abs_im_lt (hmem s (Ioo_subset_Icc_self hs))
      (fun e => hs.1.ne' (hinj (Ioo_subset_Icc_self hs) (left_mem_Icc.2 zero_le_one)
        (e.trans hγ0.symm)))
      fun e => hs.2.ne (hinj (Ioo_subset_Icc_self hs) (right_mem_Icc.2 zero_le_one)
        (e.trans hγ1.symm))
  -- the colour is constant along the second strand as long as it does not meet the first
  have hconst : ∀ {u v : ℝ}, 0 ≤ u → v ≤ 1 → (∀ s ∈ Ioo u v, γ s ∉ E) →
      ∀ s ∈ Ioo u v, ∀ t ∈ Ioo u v, χ (γ s) = χ (γ t) := fun {u v} hu hv huv s hs t ht => by
    have hs1 : Ioo u v ⊆ Ioo 0 1 := Ioo_subset_Ioo hu hv
    refine hχ.eq_of_isPreconnected (isPreconnected_Ioo.image γ
      (hγ.mono (hs1.trans Ioo_subset_Icc_self))) ?_ ?_ (mem_image_of_mem γ hs)
      (mem_image_of_mem γ ht)
    · rintro _ ⟨r, hr, rfl⟩
      exact hΩ (hin r (hs1 hr))
    · rintro _ ⟨r, hr, rfl⟩
      exact huv r hr
  -- its colours near the two ends
  have hstart : ∀ r ∈ Ioo (0 : ℝ) 1, ∃ s ∈ Ioo 0 r, (χ (γ s) = 0 ↔ a' < a) := fun r hr => by
    have h1 : ∀ᶠ s in 𝓝[Icc 0 1] (0 : ℝ), (γ s).im < -θ :=
      (Complex.continuous_im.continuousAt.comp_continuousWithinAt
        (hγ 0 (left_mem_Icc.2 zero_le_one))).eventually_lt_const
        (by rw [Function.comp_apply, hγ0]; exact neg_lt_neg h.lt_pi)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 h1
    obtain ⟨s, hs0, hs⟩ := exists_between (lt_min hε hr.1)
    have hs1 : s ∈ Ioo (0 : ℝ) 1 := ⟨hs0, (hs.trans_le (min_le_right _ _)).trans hr.2⟩
    have hlt : (γ s).im < -θ := hball ⟨by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs0]
      exact hs.trans_le (min_le_left _ _), Ioo_subset_Icc_self hs1⟩
    have hre := h'.low _ (hmem s (Ioo_subset_Icc_self hs1)) hlt
    have := hlow (γ s) (abs_lt.1 (hin s hs1)).1 hlt (hre ▸ ha)
    rw [hre] at this
    exact ⟨s, ⟨hs0, hs.trans_le (min_le_right _ _)⟩, this⟩
  have hend : ∀ r ∈ Ioo (0 : ℝ) 1, ∃ s ∈ Ioo r 1, (χ (γ s) = 0 ↔ b' < b) := fun r hr => by
    have h1 : ∀ᶠ s in 𝓝[Icc 0 1] (1 : ℝ), θ < (γ s).im :=
      (Complex.continuous_im.continuousAt.comp_continuousWithinAt
        (hγ 1 (right_mem_Icc.2 zero_le_one))).eventually_const_lt
        (by rw [Function.comp_apply, hγ1]; exact h.lt_pi)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 h1
    obtain ⟨s, hs, hs0⟩ := exists_between (max_lt (sub_lt_self 1 hε) hr.2)
    have hs1 : s ∈ Ioo (0 : ℝ) 1 := ⟨hr.1.trans ((le_max_right _ _).trans_lt hs), hs0⟩
    have hlt : θ < (γ s).im := hball ⟨by
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.2 hs0)]
      linarith [(le_max_left (1 - ε) r).trans_lt hs], Ioo_subset_Icc_self hs1⟩
    have hre := h'.high _ (hmem s (Ioo_subset_Icc_self hs1)) hlt
    have := hhigh (γ s) hlt (abs_lt.1 (hin s hs1)).2 (hre ▸ hb)
    rw [hre] at this
    exact ⟨s, ⟨(le_max_right _ _).trans_lt hs, hs0⟩, this⟩
  have hflip : (a < a' ↔ b' < b) ↔ ¬ (a' < a ↔ b' < b) := by
    rcases lt_or_gt_of_ne ha with h1 | h1 <;> rcases lt_or_gt_of_ne hb with h2 | h2 <;>
      simp [h1, h2, h1.not_gt, h2.not_gt]
  rw [hflip]
  constructor
  · rintro ⟨p, hpE, hpE'⟩ hiff
    -- the crossing is in the open strip
    have hp : |p.im| < π := h.abs_im_lt hpE (fun e => ha (by
        have := h'.low p hpE' (by rw [e]; exact neg_lt_neg h.lt_pi)
        rw [← this, e])) fun e => hb (by
        have := h'.high p hpE' (by rw [e]; exact h.lt_pi)
        rw [← this, e])
    obtain ⟨r, hr, rfl⟩ : p ∈ γ '' Icc 0 1 := himg ▸ hpE'
    have hr0 : 0 < r := hr.1.lt_of_ne fun e => by
      rw [← e, hγ0] at hp
      simp [abs_of_pos Real.pi_pos] at hp
    have hr1 : r < 1 := hr.2.lt_of_ne fun e => by
      rw [e, hγ1] at hp
      simp [abs_of_pos Real.pi_pos] at hp
    have hoff : ∀ s ∈ Icc (0 : ℝ) 1, s ≠ r → γ s ∉ E := fun s hs hsr hsE =>
      hsr (hinj hs hr (hsub ⟨hsE, hmem s hs⟩ ⟨hpE, hpE'⟩))
    obtain ⟨s, hs, hs0⟩ := hstart r ⟨hr0, hr1⟩
    obtain ⟨t, ht, ht0⟩ := hend r ⟨hr0, hr1⟩
    have hz2 : ∀ x y : ZMod 2, (x = 0 ↔ y = 0) → x = y := by decide
    have hst : χ (γ s) = χ (γ t) := hz2 _ _ (by rw [hs0, ht0, hiff])
    -- all of the second strand has the same colour
    have hall : ∀ z ∈ E', |z.im| < π → z ≠ γ r → χ z = χ (γ t) := by
      intro z hz hzim hzr
      obtain ⟨u, hu, rfl⟩ : z ∈ γ '' Icc 0 1 := himg ▸ hz
      rcases lt_or_gt_of_ne fun e => hzr (congrArg γ e) with hur | hur
      · rw [← hst]
        refine hconst le_rfl hr.2 (fun v hv => hoff v ⟨hv.1.le, hv.2.le.trans hr.2⟩ hv.2.ne) u
          ⟨hu.1.lt_of_ne fun e => ?_, hur⟩ s hs
        rw [← e, hγ0] at hzim
        simp [abs_of_pos Real.pi_pos] at hzim
      · refine hconst hr.1 le_rfl (fun v hv => hoff v ⟨hr.1.trans hv.1.le, hv.2.le⟩ hv.1.ne') u
          ⟨hur, hu.2.lt_of_ne fun e => ?_⟩ t ht
        rw [e, hγ1] at hzim
        simp [abs_of_pos Real.pi_pos] at hzim
    -- so both sides of the first strand have the same colour near the crossing
    obtain ⟨e, hpe, hp0, hEe, hEe'⟩ := hcross _ ⟨hpE, hpE'⟩
    rw [image_inter_source_eq_iff] at hEe hEe'
    have hU : IsOpen {z : ℂ | |z.im| < π} :=
      isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
    obtain ⟨ρ, hρ, hρt, hρU⟩ := exists_ball_subset_chart e hpe hp0 hU hp
    have hside : ∀ z ∈ e.source ∩ e ⁻¹' Metric.ball 0 ρ, z ∉ E → χ z = χ (γ t) := by
      rintro z ⟨hz, hzρ⟩ hzE
      have hρ2 : |ρ / 2| < ρ := by rw [abs_of_pos (half_pos hρ)]; exact half_lt_self hρ
      -- a point of the second strand on the same side
      have haxis : ∀ (Q : Set ℂ) (v : ℝ), Convex ℝ Q → e z ∈ Q → (⟨0, v⟩ : ℂ) ∈ Q → |v| < ρ →
          (∀ w ∈ Q, w.im ≠ 0) → χ z = χ (γ t) := fun Q v hQ hzQ hvQ hv hQ0 => by
        have hv0 : (⟨0, v⟩ : ℂ) ∈ Metric.ball (0 : ℂ) ρ := mk_mem_ball_zero (by simpa using hv)
        have hsrc := e.map_target (hρt hv0)
        have hri := e.right_inv (hρt hv0)
        have hmemE' : e.symm ⟨0, v⟩ ∈ E' := (hEe' _ hsrc).2 (by rw [hri]; rfl)
        rw [← hall (e.symm ⟨0, v⟩) hmemE' (hρU ⟨hsrc, by rwa [mem_preimage, hri]⟩) fun h0 => by
          have := hQ0 _ hvQ
          rw [← hri, h0, hp0] at this
          exact this rfl]
        exact hχ.eq_of_chart e hEe ((convex_ball 0 ρ).inter hQ).isPreconnected
          (inter_subset_left.trans hρt)
          (fun w hw => hΩ (hρU ⟨hw.1, hw.2.1⟩)) (fun w hw => hQ0 w hw.2) hz ⟨hzρ, hzQ⟩ hsrc
          (by rw [hri]; exact ⟨hv0, hvQ⟩)
      rcases lt_or_gt_of_ne fun h0 => hzE ((hEe z hz).2 h0) with hlt | hgt
      · exact haxis {w | w.im < 0} (-(ρ / 2)) (convex_halfSpace_im_lt 0) hlt
          (neg_lt_zero.2 (half_pos hρ)) (by rwa [abs_neg]) fun w hw => ne_of_lt hw
      · exact haxis {w | 0 < w.im} (ρ / 2) (convex_halfSpace_im_gt 0) hgt (half_pos hρ) hρ2
          fun w hw => ne_of_gt hw
    have hV : e.source ∩ e ⁻¹' Metric.ball 0 ρ ∈ 𝓝 (γ r) :=
      (e.isOpen_inter_preimage Metric.isOpen_ball).mem_nhds
        ⟨hpe, by rw [mem_preimage, hp0]; exact Metric.mem_ball_self hρ⟩
    obtain ⟨w, hw, w', hw', hwE, hwE', hne⟩ := hχ.2 _ (hΩ hp) hpE _ hV
    exact hne ((hside w hw hwE).trans (hside w' hw' hwE').symm)
  · intro hiff
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    have hoff : ∀ s ∈ Ioo (0 : ℝ) 1, γ s ∉ E := fun s hs hsE =>
      (hne.le ⟨hsE, hmem s (Ioo_subset_Icc_self hs)⟩ : γ s ∈ (∅ : Set ℂ))
    obtain ⟨s, hs, hs0⟩ := hstart (1 / 2) (by norm_num)
    obtain ⟨t, ht, ht0⟩ := hend (1 / 2) (by norm_num)
    refine hiff ?_
    rw [← hs0, ← ht0, hconst le_rfl le_rfl hoff s ⟨hs.1, hs.2.trans (by norm_num)⟩ t
      ⟨lt_trans (by norm_num) ht.1, ht.2⟩]

end IsStrand

end FurtherNotions
