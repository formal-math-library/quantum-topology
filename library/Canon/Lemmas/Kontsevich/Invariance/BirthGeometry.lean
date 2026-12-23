/-
The geometry of a birth of a pair of critical points: the knot after the birth is joined by
families of Morse knots to a straight knot with an inserted zigzag.
-/
import Canon.Lemmas.Kontsevich.Invariance.WindowMatch
import Canon.Lemmas.Kontsevich.Invariance.FoldHeight
import Canon.Lemmas.Kontsevich.Invariance.FoldGraph
import Canon.Lemmas.Kontsevich.Invariance.FoldSep
import Canon.Lemmas.Kontsevich.Invariance.FoldLevel
import Canon.Lemmas.Kontsevich.Invariance.Hybrid
import Canon.Lemmas.Kontsevich.Invariance.Straighten
import Canon.Lemmas.Kontsevich.Invariance.Insert
import Canon.Lemmas.Kontsevich.Invariance.BirthCount
import Canon.Lemmas.Kontsevich.Invariance.EdgeArcs

/-!
# The geometry of a birth

Let a smooth family `F` of knots have a simple birth of a pair of critical points of the height
at the time `e`, the other knots near `e` being Morse knots.  For a time `u` on the side of the
pair and a time `v` on the other side, `Kontsevich.Invariance.exists_birth_geometry` joins `F v`
by steps (families of Morse knots with pairwise different critical values off finitely many
times) to a Morse knot `K` that is straight near a parameter `s₁`, and joins `F u` by steps to
the knots obtained from `K` by inserting a zigzag of any small size at `s₁`.  The integral of
the knots with a zigzag is then computed in the model.

The chain: the window of the birth (`exists_isFoldWindow`); the hybrid knot, `F u` inside the
window and `F v` outside (`exists_hybrid`); the straightening of `F v` in the window
(`exists_straight`); the zigzags in the straight piece (`exists_insert`); the size and the place
of the zigzag whose critical points are those of `F u` (`exists_size_place`); and the step
between the hybrid knot and the knot with that zigzag (`morseStep_of_same_pattern`).

## Main results

* `exists_isFoldWindow`: the window of a birth.
* `morseJoined_of_same_side`: the knots of one side of a birth are joined by steps.
* `exists_birth_geometry`: the geometry of a birth.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Kontsevich

namespace Invariance

/-! ### The window of a birth -/

/-- At a birth or death of a smooth family of knots there is a window. -/
theorem exists_isFoldWindow {F : ℝ → Knot3} (hF : IsSmoothFamily F) {e s₀ : ℝ}
    (h : IsBirthDeathAt F e s₀) :
    ∃ r ρ ν₀ ν₁ d c η : ℝ, IsFoldWindow F e s₀ r ρ ν₀ ν₁ d c η := by
  obtain ⟨rH, hrH, hH⟩ := exists_fold_height hF h
  obtain ⟨ν₀, ν₁, rG, ρG, cG, hrG, hρG, hcG, hG⟩ := exists_fold_graph hF h
  obtain ⟨rL, η, hrL, hη, hL⟩ := exists_fold_level hF h
  have hr0 : 0 < min (min rH rG) (min rL (1 / 2)) :=
    lt_min (lt_min hrH hrG) (lt_min hrL (by norm_num))
  have hr1 : min (min rH rG) (min rL (1 / 2)) < 1 :=
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
  obtain ⟨ρH, cH, hρH, hcH, hcollar, hpair, hnopair, hshrink⟩ :=
    hH _ hr0 ((min_le_left _ _).trans (min_le_left _ _))
  obtain ⟨d, hd, hsep⟩ := exists_fold_sep hF e s₀ hr0 hr1
  obtain ⟨ρL, hρL, hlev⟩ := hL _ hr0 ((min_le_right _ _).trans (min_le_left _ _))
  have hρle1 : min (min ρH ρG) (min ρL 1) ≤ ρH := (min_le_left _ _).trans (min_le_left _ _)
  have hρle2 : min (min ρH ρG) (min ρL 1) ≤ ρG := (min_le_left _ _).trans (min_le_right _ _)
  have hρle3 : min (min ρH ρG) (min ρL 1) ≤ ρL := (min_le_right _ _).trans (min_le_left _ _)
  have hρle4 : min (min ρH ρG) (min ρL 1) ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨min (min rH rG) (min rL (1 / 2)), min (min ρH ρG) (min ρL 1), ν₀, ν₁, d, min cH cG, η,
    ?_⟩
  exact
    { r_pos := hr0
      r_lt := hr1
      ρ_pos := lt_min (lt_min hρH hρG) (lt_min hρL one_pos)
      d_pos := hd
      c_pos := lt_min hcH hcG
      η_pos := hη
      collar := fun w hw s hs1 hs2 =>
        (min_le_left _ _).trans (hcollar w (hw.trans hρle1) s hs1 hs2)
      pair := fun w hw hwb => hpair w (hw.trans hρle1) hwb
      nopair := fun w hw hwb => hnopair w (hw.trans hρle1) hwb
      shrink := hshrink
      graph := fun w hw s hs =>
        (min_le_right _ _).trans (hG w (hw.trans hρle2) s
          (hs.trans ((min_le_left _ _).trans (min_le_right _ _))))
      sep := fun w hw => hsep w (hw.trans hρle4)
      level_in := fun w hw => (hlev w (hw.trans hρle3)).1
      level_out := fun w hw => (hlev w (hw.trans hρle3)).2 }

/-! ### Knots of one side of a birth -/

/-- Two knots of the family on the same side of the time of a birth or death, in an interval of
times in which the other knots are Morse knots, are joined by steps. -/
theorem morseJoined_of_same_side {F : ℝ → Knot3} (hF : IsSmoothFamily F) {e ρ : ℝ}
    (hM : ∀ w ∈ Icc (e - ρ) (e + ρ), w ≠ e → (F w).IsMorse) (S : Finset ℝ)
    (hS : ∀ w ∈ Icc (e - ρ) (e + ρ), w ≠ e → w ∉ S → HasDistinctCriticalValues (F w))
    {w₁ w₂ : ℝ} (h₁ : w₁ ∈ Icc (e - ρ) (e + ρ)) (h₂ : w₂ ∈ Icc (e - ρ) (e + ρ))
    (h : 0 < (w₁ - e) * (w₂ - e)) : MorseJoined (F w₁) (F w₂) := by
  have step : ∀ a b : ℝ, a ∈ Icc (e - ρ) (e + ρ) → b ∈ Icc (e - ρ) (e + ρ) →
      0 < (a - e) * (b - e) → a ≤ b → MorseStep (F a) (F b) := by
    intro a b ha hb hab hle
    have hne : ∀ u ∈ Icc a b, u ≠ e := by
      intro u hu hue
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos hab with ⟨h1, -⟩ | ⟨-, h2⟩
      · linarith [hu.1]
      · linarith [hu.2]
    have hmem : ∀ u ∈ Icc a b, u ∈ Icc (e - ρ) (e + ρ) :=
      fun u hu => ⟨ha.1.trans hu.1, hu.2.trans hb.2⟩
    exact ⟨F, a, b, S, hF, hle, rfl, rfl, fun u hu => hM u (hmem u hu) (hne u hu),
      fun u hu huS => hS u (hmem u hu) (hne u hu) huS⟩
  rcases le_total w₁ w₂ with hle | hle
  · exact (step w₁ w₂ h₁ h₂ h hle).joined
  · exact (step w₂ w₁ h₂ h₁ (by rwa [mul_comm]) hle).joined.symm

/-! ### The geometry of a birth -/

/-- Near a time `e`, on the side of a time `w ≠ e` and in the same interval of times around `e`,
there is a time as near to `e` as one likes and outside a given finite set. -/
theorem exists_near_same_side {e ρ w : ℝ} (hw : w ∈ Icc (e - ρ) (e + ρ)) (hwe : w ≠ e) {δ : ℝ}
    (hδ : 0 < δ) (S : Finset ℝ) :
    ∃ w', w' ∈ Icc (e - ρ) (e + ρ) ∧ 0 < (w' - e) * (w - e) ∧ |w' - e| < δ ∧ w' ∉ S := by
  have hne : w - e ≠ 0 := sub_ne_zero.2 hwe
  have habs : 0 < |w - e| := abs_pos.2 hne
  have hθ₀ : 0 < min 1 (δ / (2 * |w - e|)) := lt_min one_pos (by positivity)
  have hinj : Set.InjOn (fun θ : ℝ => e + θ * (w - e)) (Ioo 0 (min 1 (δ / (2 * |w - e|)))) := by
    intro θ _ θ' _ h
    have h1 : θ * (w - e) = θ' * (w - e) := add_left_cancel h
    exact mul_right_cancel₀ hne h1
  obtain ⟨w', ⟨θ, hθ, rfl⟩, hS⟩ :=
    ((Set.Ioo_infinite hθ₀).image hinj).exists_notMem_finset S
  have hθ1 : θ < 1 := lt_of_lt_of_le hθ.2 (min_le_left _ _)
  have hθ2 : θ * |w - e| < δ := by
    have h1 : θ < δ / (2 * |w - e|) := lt_of_lt_of_le hθ.2 (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h1
    nlinarith
  have hwρ : |w - e| ≤ ρ := abs_le.2 ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have hval : e + θ * (w - e) - e = θ * (w - e) := by ring
  have habs' : |θ * (w - e)| = θ * |w - e| := by rw [abs_mul, abs_of_pos hθ.1]
  refine ⟨_, ?_, ?_, ?_, hS⟩
  · have h2 : |θ * (w - e)| ≤ ρ := by
      rw [habs']
      nlinarith
    rw [abs_le] at h2
    exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
  · rw [hval]
    have h3 : 0 < (w - e) ^ 2 := by positivity
    nlinarith [hθ.1]
  · rw [hval, habs']
    exact hθ2

/-- Where a knot is straight, the derivative of a coordinate is the coordinate of the
direction. -/
theorem deriv_coord_of_straight {K : Knot3} {s₁ ρ' : ℝ} {V : EuclideanSpace ℝ (Fin 3)}
    (hρ' : 0 < ρ') (hV : ∀ s, |s - s₁| ≤ ρ' → K 0 s = K 0 s₁ + (s - s₁) • V) (i : Fin 3) :
    deriv (fun x => K 0 x i) s₁ = V i := by
  have hev : (fun x => K 0 x i) =ᶠ[nhds s₁] fun x => K 0 s₁ i + (x - s₁) * V i := by
    filter_upwards [Metric.ball_mem_nhds s₁ hρ'] with x hx
    rw [Metric.mem_ball, Real.dist_eq] at hx
    rw [hV x hx.le]
    simp
  rw [hev.deriv_eq]
  have h1 : HasDerivAt (fun x : ℝ => K 0 s₁ i + (x - s₁) * V i) (1 * V i) s₁ :=
    (((hasDerivAt_id s₁).sub_const s₁).mul_const (V i)).const_add _
  rw [h1.deriv, one_mul]

/-- If `a b` and `b c` are positive then so is `a c`. -/
theorem mul_pos_of_mul_pos_of_mul_pos {a b c : ℝ} (h1 : 0 < a * b) (h2 : 0 < b * c) :
    0 < a * c := by
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos h2 with ⟨hb', hc⟩ | ⟨hb', hc⟩
  · exact mul_pos ha hc
  · exact absurd hb (not_lt.2 hb'.le)
  · exact absurd hb' (not_lt.2 hb.le)
  · exact mul_pos_of_neg_of_neg ha hc

/-- The size and the place of the model zigzag whose critical points are two given parameters
near `s₀`. -/
theorem exists_size_place (Z : ZigzagProfile) {s₀ ε₀ x₁ x₂ : ℝ} (hx : x₁ < x₂)
    (hx₁ : |x₁ - s₀| < ε₀ * (Z.xQ - Z.xP) / 4) (hx₂ : |x₂ - s₀| < ε₀ * (Z.xQ - Z.xP) / 4) :
    ∃ εs s₁ : ℝ, 0 < εs ∧ εs ≤ ε₀ / 2 ∧ |s₁ - s₀| ≤ ε₀ ∧ s₁ + εs * Z.xP = x₁ ∧
      s₁ + εs * Z.xQ = x₂ := by
  have hxPQ := Z.xP_lt_xQ
  have hxP := Z.neg_one_lt_xP
  have hxQ := Z.xQ_lt_one
  have hQP : 0 < Z.xQ - Z.xP := by linarith
  have hmul : (x₂ - x₁) / (Z.xQ - Z.xP) * (Z.xQ - Z.xP) = x₂ - x₁ := by field_simp
  have hεs : 0 < (x₂ - x₁) / (Z.xQ - Z.xP) := div_pos (sub_pos.2 hx) hQP
  rw [abs_lt] at hx₁ hx₂
  have hεs₀ : (x₂ - x₁) / (Z.xQ - Z.xP) ≤ ε₀ / 2 := by
    rw [div_le_iff₀ hQP]
    linarith
  refine ⟨(x₂ - x₁) / (Z.xQ - Z.xP), x₁ - (x₂ - x₁) / (Z.xQ - Z.xP) * Z.xP, hεs, hεs₀, ?_,
    by ring, by linarith⟩
  have h1 : |(x₂ - x₁) / (Z.xQ - Z.xP) * Z.xP| ≤ (x₂ - x₁) / (Z.xQ - Z.xP) := by
    rw [abs_mul, abs_of_pos hεs]
    have : |Z.xP| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    nlinarith
  rw [abs_le] at h1 ⊢
  have hε₀ : 0 < ε₀ := by linarith
  have h2 : ε₀ * (Z.xQ - Z.xP) / 4 ≤ ε₀ / 2 := by nlinarith
  constructor <;> linarith [h1.1, h1.2]

/-- **The geometry of a birth.**  Let `u` be a time on the side of the pair and `v` a time on
the other side of a birth in a smooth family of knots that are Morse knots off the time of the
birth.  Then `F v` is joined by steps to a Morse knot `K` that is straight near a parameter
`s₁`, in a direction that is not horizontal, ascends or descends with the third derivative of
the height at the birth and is not vertical; the height of `s₁` is not a critical value of `K`;
for every small size there is a Morse knot, `K` with a zigzag of that size inserted at `s₁`,
that is joined by steps to `F u`; and `F u` has two critical points more than `F v`. -/
theorem exists_birth_geometry {F : ℝ → Knot3} (hF : IsSmoothFamily F) {e s₀ ρ : ℝ}
    (hbd : IsBirthDeathAt F e s₀) (hρ : 0 < ρ)
    (hM : ∀ w ∈ Icc (e - ρ) (e + ρ), w ≠ e → (F w).IsMorse) (S : Finset ℝ)
    (hS : ∀ w ∈ Icc (e - ρ) (e + ρ), w ≠ e → w ∉ S → HasDistinctCriticalValues (F w))
    (Z : ZigzagProfile) {u v : ℝ} (hu : u ∈ Icc (e - ρ) (e + ρ))
    (hv : v ∈ Icc (e - ρ) (e + ρ)) (hub : (u - e) * birthSign F e s₀ < 0)
    (hvb : 0 < (v - e) * birthSign F e s₀) :
    ∃ (K : Knot3) (s₁ ρ' εs : ℝ) (V : EuclideanSpace ℝ (Fin 3)), K.IsMorse ∧
      MorseJoined (F v) K ∧ 0 < εs ∧ 0 < ρ' ∧
      (∀ s, |s - s₁| ≤ ρ' → K 0 s = K 0 s₁ + (s - s₁) • V) ∧
      0 < iteratedDeriv 3 ((F e).height 0) s₀ * V 2 ∧ (V 0 ≠ 0 ∨ V 1 ≠ 0) ∧
      (∀ x, deriv (K.height 0) x = 0 → K.height 0 x ≠ K.height 0 s₁) ∧
      (∀ ε, 0 < ε → ε ≤ εs →
        ∃ K' : Knot3, IsInsert Z.toFun K s₁ ε K' ∧ K'.IsMorse ∧ MorseJoined (F u) K') ∧
      numCritical (F u) 0 = numCritical (F v) 0 + 2 := by
  obtain ⟨r, ρ₁, ν₀, ν₁, d, c, η, hW⟩ := exists_isFoldWindow hF hbd
  obtain ⟨ρ₂, hρ₂, hρ₂₁, -, hHyb⟩ := exists_hybrid hF hbd hW hρ hM S hS
  have hr := hW.r_pos
  have hd := hW.d_pos
  have hve : v ≠ e := by
    rintro rfl
    simp at hvb
  have hue : u ≠ e := by
    rintro rfl
    simp at hub
  -- a time `v'` on the side of `v`, near `e` and off `S`
  obtain ⟨v', hv'mem, hv'side, hv'near, hv'S⟩ := exists_near_same_side hv hve hρ₂ S
  have hv'bs : 0 < (v' - e) * birthSign F e s₀ := mul_pos_of_mul_pos_of_mul_pos hv'side hvb
  have hv'ne : v' ≠ e := by
    rintro rfl
    simp at hv'bs
  have hv'ρ₁ : |v' - e| ≤ ρ₁ := hv'near.le.trans hρ₂₁
  have hvv' : MorseJoined (F v) (F v') :=
    morseJoined_of_same_side hF hM S hS hv hv'mem (by rwa [mul_comm])
  have hv'M := hM v' hv'mem hv'ne
  have hv'S' := hS v' hv'mem hv'ne hv'S
  -- the straightened knot
  have hBase : IsWindowBase (F v') s₀ r d ((F e).height 0 s₀) η :=
    ⟨hW.r_pos, hW.r_lt, hW.d_pos, hW.sep v' hv'ρ₁, hW.level_out v' hv'ρ₁⟩
  obtain ⟨K, ρK, V, hρK, hρKr, hstepK, hKM, hKS, hKstr, hKmod, hKh⟩ :=
    exists_straight hBase hv'M hv'S' (ν₀ := ν₀) (ν₁ := ν₁)
      (σ := iteratedDeriv 3 ((F e).height 0) s₀)
      (fun s hs => lt_of_lt_of_le hW.c_pos (hW.graph v' hv'ρ₁ s hs))
      (hW.nopair v' hv'ρ₁ hv'bs)
      (fun s hs => lt_trans (hW.level_in v' hv'ρ₁ s hs) (half_lt_self hW.η_pos))
      (κ := d / 8) (by positivity)
  -- the zigzags in the straight piece
  have hBaseK : IsWindowBase K s₀ r (d - d / 8) ((F e).height 0 s₀) η :=
    hBase.of_modif hKmod (by linarith only [hd])
  obtain ⟨ε₀, hε₀, hε₀ρ, hIns⟩ :=
    exists_insert Z hBaseK hKM hKS hρK hρKr hKstr hKmod.graph hKh hKmod.level (κ := d / 8)
      (by positivity)
  -- a time `u'` on the side of `u`, so near `e` that its zigzag fits
  have hQP : 0 < Z.xQ - Z.xP := sub_pos.2 Z.xP_lt_xQ
  have hQP2 : Z.xQ - Z.xP < 2 := by linarith only [Z.neg_one_lt_xP, Z.xQ_lt_one]
  have hδ : 0 < ε₀ * (Z.xQ - Z.xP) / 4 := by positivity
  have hδε : ε₀ * (Z.xQ - Z.xP) / 4 < ε₀ / 2 := by nlinarith only [hε₀, hQP2]
  obtain ⟨ρs, hρs, hshr⟩ := hW.shrink _ hδ
  obtain ⟨u', hu'mem, hu'side, hu'near, -⟩ :=
    exists_near_same_side hu hue (lt_min hρ₂ hρs) ∅
  have hu'bs : (u' - e) * birthSign F e s₀ < 0 := by
    have h1 : 0 < (u' - e) * -birthSign F e s₀ :=
      mul_pos_of_mul_pos_of_mul_pos hu'side (by linarith only [hub])
    linarith only [h1]
  have hu'ρ₂ : |u' - e| < ρ₂ := lt_of_lt_of_le hu'near (min_le_left _ _)
  have hu'ρ₁ : |u' - e| ≤ ρ₁ := hu'ρ₂.le.trans hρ₂₁
  have huu' : MorseJoined (F u) (F u') :=
    morseJoined_of_same_side hF hM S hS hu hu'mem (by rwa [mul_comm])
  obtain ⟨x₁, x₂, hpat⟩ := hW.pair u' hu'ρ₁ hu'bs
  have hx₁w : |x₁ - s₀| ≤ r :=
    abs_le.2 ⟨by linarith only [hpat.1], by linarith only [hpat.2.1, hpat.2.2.1]⟩
  have hx₂w : |x₂ - s₀| ≤ r :=
    abs_le.2 ⟨by linarith only [hpat.1, hpat.2.1], by linarith only [hpat.2.2.1]⟩
  have hx₁δ : |x₁ - s₀| < ε₀ * (Z.xQ - Z.xP) / 4 :=
    hshr u' (hu'near.le.trans (min_le_right _ _)) x₁ hx₁w hpat.2.2.2.1
  have hx₂δ : |x₂ - s₀| < ε₀ * (Z.xQ - Z.xP) / 4 :=
    hshr u' (hu'near.le.trans (min_le_right _ _)) x₂ hx₂w hpat.2.2.2.2.1
  -- the hybrid knot
  obtain ⟨K₁, hstep₁, hK₁M, hK₁S, hK₁mod, hK₁in, hK₁col⟩ :=
    hHyb u' v' hu'ρ₂ hv'near hu'bs hv'bs
  have hpat₁ : HasZigzagPattern K₁ s₀ r (iteratedDeriv 3 ((F e).height 0) s₀) x₁ x₂ :=
    hpat.of_eq_inner hK₁in hK₁col (by linarith only [hx₁δ, hδε, hε₀ρ, hρKr, hr, hε₀])
      (by linarith only [hx₂δ, hδε, hε₀ρ, hρKr, hr, hε₀])
  -- the size and the place of the zigzag
  obtain ⟨εs, s₁, hεs, hεs₀, hs₁, e1, e2⟩ := exists_size_place Z hpat.2.1 hx₁δ hx₂δ
  obtain ⟨⟨K₂, hK₂⟩, hprop₂, hfam₂⟩ := hIns s₁ εs hεs (by linarith only [hεs₀, hε₀]) hs₁
  obtain ⟨hK₂M, -, hK₂mod, hK₂pat⟩ := hprop₂ K₂ hK₂
  rw [e1, e2] at hK₂pat
  -- the segment between the hybrid knot and the knot with the zigzag
  have hseg : MorseStep K₁ K₂ :=
    morseStep_of_same_pattern hBase hK₁mod (hKmod.trans hK₂mod) (by linarith only [hd]) hK₁M
      hK₂M (hK₁S hv'S') hpat₁ hK₂pat
  -- the assembly
  have hs₁ρ : |s₁ - s₀| ≤ ρK := by linarith only [hs₁, hε₀ρ, hε₀]
  have hs₁r : |s₁ - s₀| ≤ r := by linarith only [hs₁ρ, hρKr, hr]
  refine ⟨K, s₁, ρK - |s₁ - s₀|, εs, V, hKM, hvv'.trans hstepK.joined, hεs,
    by linarith only [hs₁, hε₀ρ, hε₀], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    have h1 : |s - s₀| ≤ ρK := by
      have h2 : |s - s₀| ≤ |s - s₁| + |s₁ - s₀| := by
        have : s - s₀ = (s - s₁) + (s₁ - s₀) := by ring
        rw [this]
        exact abs_add_le _ _
      linarith only [h2, hs]
    rw [hKstr s h1, hKstr s₁ hs₁ρ, add_assoc, ← add_smul]
    congr 2
    ring
  · have h1 := hKh s₀ (by simpa using hr.le)
    have h2 : deriv (K.height 0) s₀ = V 2 := deriv_coord_of_straight hρK hKstr 2
    rwa [h2] at h1
  · have h1 := hKmod.graph s₀ (by simpa using hr.le)
    rw [deriv_coord_of_straight hρK hKstr 0, deriv_coord_of_straight hρK hKstr 1] at h1
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    rw [hcon.1, hcon.2] at h1
    simp at h1
  · intro x h0 heq
    have hk : ∀ k : ℤ, r < |x + k * (2 * Real.pi) - s₀| := by
      intro k
      by_contra hle
      have h1 := hKh (x + k * (2 * Real.pi)) (not_lt.1 hle)
      rw [(periodic_deriv_height K).int_mul k x, h0, mul_zero] at h1
      exact lt_irrefl _ h1
    have h2 := hBaseK.level x hk h0
    have h3 := hKmod.level s₁ hs₁r
    rw [heq] at h2
    linarith only [h2, h3]
  · intro ε hε hεle
    obtain ⟨⟨K', hK'⟩, hprop, -⟩ := hIns s₁ ε hε (by linarith only [hεle, hεs₀, hε₀]) hs₁
    exact ⟨K', hK', (hprop K' hK').1, ((huu'.trans hstep₁.joined).trans hseg.joined).trans
      (hfam₂ ε K' K₂ hε hεle hK' hK₂).joined.symm⟩
  · rw [huu'.numCritical_eq, hvv'.numCritical_eq]
    exact numCritical_eq_add_two_of_hybrid hW hu'ρ₁ hv'ρ₁ hu'bs hv'bs hv'M hstep₁.joined hK₁mod
      hK₁in hK₁col

end Invariance

end Kontsevich

end
