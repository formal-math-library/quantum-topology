/-
Squares between whole levels from the side to every strand.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Levels.Proofs.CrossingArcsBand
import Canon.Lemmas.FloerLinks.GrigsbyNi.Levels.Proofs.Lines
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Squares between whole levels from the side to every strand

For small windows the band of a crossing of the torus of a strand runs between two consecutive
whole levels.  Continued radially along the lines parallel to the strand and to the axis, between
their times at these levels, it is a square from the side of the unit cylinder to the strand, and
there is one for every strand between any two consecutive levels.

## Main definitions

* `FloerLinks.GrigsbyNi.IsRung`
* `FloerLinks.GrigsbyNi.LiftedExterior.IsCrossingSquare`

## Main results

* `FloerLinks.GrigsbyNi.LiftedExterior.IsStraightPair.exists_isCrossingSquare`
-/

noncomputable section

open Set Metric Function Topology Filter Real
open scoped Manifold ContDiff

namespace FloerLinks

namespace GrigsbyNi

open Canon Canon.Sutured Manifold3.DoubleSum

/-- An embedded arc from the value `m` of `G` to `m + 1`, rising at both ends and between them in
between. -/
structure IsRung (G : ℂ × ℝ → ℝ) (m : ℤ) (f : ℝ → ℂ × ℝ) : Prop where
  deriv_ne_zero : ∀ t ∈ Icc (0 : ℝ) 1, deriv f t ≠ 0
  injOn : InjOn f (Icc 0 1)
  start : G (f 0) = m ∧ 0 < deriv (fun t => G (f t)) 0
  finish : G (f 1) = m + 1 ∧ 0 < deriv (fun t => G (f t)) 1
  between : ∀ t ∈ Ioo (0 : ℝ) 1, G (f t) ∈ Ioo (m : ℝ) (m + 1)

/-- The stretch of a line between its times at two consecutive values is a rung. -/
theorem isRung_of_line {G : ℂ × ℝ → ℝ} (hG : Differentiable ℝ G) {ℓ d : ℝ → ℂ × ℝ}
    (hℓ : ∀ x, HasDerivAt ℓ (d x) x) (hd : ∀ x, d x ≠ 0) (hinj : Injective ℓ) {m : ℤ} {a b : ℝ}
    (ha : G (ℓ a) = m) (hb : G (ℓ b) = m + 1)
    (hlta : (∀ x < a, G (ℓ x) < m) ∧ ∀ x, a < x → (m : ℝ) < G (ℓ x))
    (hltb : (∀ x < b, G (ℓ x) < m + 1) ∧ ∀ x, b < x → (m : ℝ) + 1 < G (ℓ x))
    (hpa : 0 < deriv (fun x => G (ℓ x)) a) (hpb : 0 < deriv (fun x => G (ℓ x)) b) {σ : ℝ → ℝ}
    (hσ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt σ (b - a) t ∧ σ t = (1 - t) * a + t * b) :
    a < b ∧ IsRung G m fun t => ℓ (σ t) := by
  have hab : a < b := by
    rcases lt_trichotomy a b with h | h | h
    · exact h
    · rw [h, hb] at ha; linarith
    · have := hlta.1 b h
      rw [hb] at this
      linarith
  have h0 : σ 0 = a := by rw [(hσ 0 (left_mem_Icc.2 zero_le_one)).2]; ring
  have h1 : σ 1 = b := by rw [(hσ 1 (right_mem_Icc.2 zero_le_one)).2]; ring
  have hGd : ∀ t ∈ Icc (0 : ℝ) 1, deriv (fun x => G (ℓ (σ x))) t =
      deriv (fun x => G (ℓ x)) (σ t) * (b - a) := fun t ht =>
    (((hG (ℓ (σ t))).hasFDerivAt.comp_hasDerivAt (σ t) (hℓ (σ t))).differentiableAt
      |>.hasDerivAt.comp t
      (hσ t ht).1).deriv
  refine ⟨hab, fun t ht => ?_, fun t ht t' ht' he => ?_, ?_, ?_, fun t ht => ?_⟩
  · rw [show (fun x => ℓ (σ x)) = ℓ ∘ σ from rfl, ((hℓ (σ t)).scomp t (hσ t ht).1).deriv]
    exact smul_ne_zero (sub_ne_zero.2 hab.ne') (hd _)
  · have h := hinj he
    rw [(hσ t ht).2, (hσ t' ht').2] at h
    exact mul_right_cancel₀ (sub_ne_zero.2 hab.ne') (by linarith : t * (b - a) = t' * (b - a))
  · rw [hGd 0 (left_mem_Icc.2 zero_le_one), h0]
    exact ⟨ha, mul_pos hpa (sub_pos.2 hab)⟩
  · rw [hGd 1 (right_mem_Icc.2 zero_le_one), h1]
    exact ⟨hb, mul_pos hpb (sub_pos.2 hab)⟩
  · obtain ⟨e1, e2⟩ := hσ t (Ioo_subset_Icc_self ht)
    refine ⟨hlta.2 _ ?_, hltb.1 _ ?_⟩ <;> rw [e2] <;> nlinarith [ht.1, ht.2]

namespace LiftedExterior

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {n : ℕ}
  (X : LiftedExterior N n) {φ ψ : N → ℂ} {k : ℕ} {ε : ℤ}

/-- A square from the side of the unit cylinder to the strand `i` between the levels `m` and
`m + 1` of `G`. -/
structure IsCrossingSquare (G : ℂ × ℝ → ℝ) (i : Fin n) (m : ℤ) (E : ℝ → ℝ → ℂ × ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ fun p : ℝ × ℝ => E p.1 p.2
  rung : ∀ s ∈ Icc (0 : ℝ) 1, IsRung G m (E s)
  norm_lt : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖(E s t).1‖ < 1
  avoid : ∀ s ∈ Ico (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ j u, E s t ≠ X.tube j (u, 0)
  line : ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ t ∈ Icc (0 : ℝ) 1, 0 < deriv f t) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, E 1 t = X.tube i (f t, 0)
  side : ∀ t ∈ Icc (0 : ℝ) 1, ‖(E 0 t).1‖ = 1 ∧ 0 < (deriv (E 0) t).2

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- The resolution at a point with given turns. -/
theorem resolved_eq_exp {w a b : ℝ} {x : N} (ha : φ x = (Circle.exp (2 * π * a) : ℂ))
    (hb : ψ x = (Circle.exp (2 * π * b) : ℂ)) :
    resolved w φ ψ x = (Circle.exp (2 * π * (stair w a + stair w b + 1 / 2)) : ℂ) := by
  rw [resolved_apply, collapsed_eq_exp_stair ha, collapsed_eq_exp_stair hb, mul_add (2 * π),
    mul_add (2 * π), Circle.exp_add, Circle.exp_add, Circle.coe_mul, Circle.coe_mul,
    show 2 * π * (1 / 2) = π by ring, show (Circle.exp π : ℂ) = -1 by
      rw [Circle.coe_exp]; exact Complex.exp_pi_mul_I]
  ring

/-- The staircase at a whole number. -/
theorem stair_intCast {w : ℝ} (hw : IsWindow w) (A : ℤ) : stair w A = A + 1 / 2 := by
  rw [stair_eq_window hw (by rw [sub_self, abs_zero]; norm_num), sub_self, windowStep, zero_add,
    show w / (2 * w) = 1 / 2 by field_simp [hw.1.ne'], smoothTransition_half]

variable {X}

/-- The bands of all crossings of the tubes have a common width. -/
theorem IsStraightPair.exists_uniform_band (h : X.IsStraightPair φ ψ k ε) :
    ∃ η > (0 : ℝ), ∀ (i : Fin n) (s : ℝ) (v : ℂ), ‖v‖ = 1 →
      φ (X.proj (X.tube i (s, v))) = 1 → ψ (X.proj (X.tube i (s, v))) = 1 →
      ∃ z₁ t₁ B, X.IsCrossingBand φ ψ k i (s, v) η z₁ t₁ B := by
  classical
  obtain ⟨δ₁, hδ₁, hl⟩ := h.left.exists_tube
  obtain ⟨δ₂, hδ₂, hr⟩ := h.right.exists_tube
  choose α hα using hl
  choose β hβ using hr
  have hk : (0 : ℝ) < k := by exact_mod_cast h.pos
  set F : Set (Fin n × (ℝ × ℂ)) := {x | x.2.1 ∈ Icc (0 : ℝ) 1 ∧ ‖x.2.2‖ = 1 ∧
    φ (X.proj (X.tube x.1 x.2)) = 1 ∧ ψ (X.proj (X.tube x.1 x.2)) = 1}
  set pt : Fin n → ℤ → ℝ × ℂ := fun i j =>
    (((j : ℝ) - α i - β i) / (2 * k),
      ((Circle.exp (2 * π * (-(k * (((j : ℝ) - α i - β i) / (2 * k)) + α i))) : ℂ)) ^ ε)
  have hFfin : F.Finite := by
    refine (finite_iUnion fun i => ((finite_Icc ⌊α i + β i⌋ ⌈2 * k + α i + β i⌉).image
      fun j => (i, pt i j))).subset ?_
    rintro ⟨i, s, v⟩ ⟨hs, hv, hP, hQ⟩
    have hv1 : |‖v‖ - 1| = 0 := by rw [hv, sub_self, abs_zero]
    have h1 := (hα i s v (by rw [hv1]; exact hδ₁)).symm.trans hP
    have h2 := (hβ i s v (by rw [hv1]; exact hδ₂)).symm.trans hQ
    simp only [hv, Complex.ofReal_one, div_one] at h1 h2
    have hv0 : v ≠ 0 := fun e => by simp [e] at hv
    have h3 : (Circle.exp (2 * π * (2 * k * s + α i + β i)) : ℂ) = 1 := by
      have h4 := congrArg₂ (· * ·) h1 h2
      simp only [mul_mul_mul_comm _ (v ^ ε), ← zpow_add₀ hv0, add_neg_cancel, zpow_zero, mul_one,
        ← Circle.coe_mul, ← Circle.exp_add] at h4
      rw [← h4]
      ring_nf
    obtain ⟨j, hj⟩ := (exp_two_pi_eq_iff (s := 2 * k * s + α i + β i) (t := 0)).1 (by
      rw [mul_zero, Circle.exp_zero]; exact Circle.coe_eq_one.1 h3)
    rw [zero_add] at hj
    have hs' : ((j : ℝ) - α i - β i) / (2 * k) = s := by rw [← hj]; field_simp; ring
    refine mem_iUnion.2 ⟨i, j, ⟨Int.floor_le_iff.2 (by nlinarith [hs.1]),
      Int.le_ceil_iff.2 (by nlinarith [hs.2])⟩, Prod.ext rfl (Prod.ext hs' ?_)⟩
    show ((Circle.exp (2 * π * (-(k * (((j : ℝ) - α i - β i) / (2 * k)) + α i))) : ℂ)) ^ ε = v
    rw [hs', mul_neg, Circle.exp_neg, Circle.coe_inv, ← eq_inv_of_mul_eq_one_right h1, ← zpow_mul]
    rcases h.sign with rfl | rfl <;> simp
  choose! η hη z t B hB using fun x (hx : x ∈ F) =>
    h.exists_band x.1 x.2.1 hx.2.1 hx.2.2.1 hx.2.2.2
  obtain ⟨η₀, hη₀, hle⟩ : ∃ η₀ > (0 : ℝ), ∀ x ∈ F, η₀ ≤ η x := by
    rcases F.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun x hx => (he.subset hx).elim⟩
    · obtain ⟨y, hy, hmin⟩ := F.exists_min_image η hFfin hne
      exact ⟨η y, hη y hy, hmin⟩
  refine ⟨η₀, hη₀, fun i s v hv hP hQ => ?_⟩
  have he : X.tube i (s, v) = ((X.tube ((X.next ^ ⌊s⌋) i) (Int.fract s, v)).1,
      (X.tube ((X.next ^ ⌊s⌋) i) (Int.fract s, v)).2 + ⌊s⌋) := by
    rw [← X.tube_add_int, Int.fract_add_floor]
  rw [he, X.proj_add_int] at hP hQ
  set x : Fin n × (ℝ × ℂ) := ((X.next ^ ⌊s⌋) i, (Int.fract s, v))
  have hx : x ∈ F := ⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, hv, hP, hQ⟩
  have h' : X.IsCrossingBand φ ψ k ((X.next ^ ⌊s⌋) i) (Int.fract s, v) η₀ (z x) (t x) (B x) :=
    { contDiff := (hB x hx).contDiff
      norm_eq := (hB x hx).norm_eq
      start := fun u hu => (hB x hx).start u (hu.trans_le (hle x hx))
      finish := fun u hu => (hB x hx).finish u (hu.trans_le (hle x hx))
      mem := fun a ha u hu => (hB x hx).mem a ha u (hu.trans_le (hle x hx)) }
  have h'' := h'.shift
  rw [Int.fract_add_floor] at h''
  exact ⟨_, _, _, h''⟩

/-- Every tube torus has a crossing half way between any two consecutive whole levels. -/
theorem IsStraightPair.exists_crossing_half (h : X.IsStraightPair φ ψ k ε) {w : ℝ}
    (hw : IsWindow w) {G : ℂ × ℝ → ℝ} (hG : X.IsLevelMap φ ψ k w G) (i : Fin n) (m : ℤ) :
    ∃ s v, ‖v‖ = 1 ∧ φ (X.proj (X.tube i (s, v))) = 1 ∧ ψ (X.proj (X.tube i (s, v))) = 1 ∧
      G (X.tube i (s, v)) = m + 1 / 2 := by
  obtain ⟨δ₁, hδ₁, hl⟩ := h.left.exists_tube
  obtain ⟨δ₂, hδ₂, hr⟩ := h.right.exists_tube
  obtain ⟨α, hα⟩ := hl i
  obtain ⟨β, hβ⟩ := hr i
  set e : ℝ → ℂ := fun θ => (Circle.exp (2 * π * θ) : ℂ)
  have he : ∀ θ, ‖e θ‖ = 1 := fun θ => Circle.norm_coe _
  have hpow : ∀ (θ : ℝ) (μ : ℤ), (e θ / (‖e θ‖ : ℂ)) ^ μ = e (μ * θ) := fun θ μ => by
    rw [he, Complex.ofReal_one, div_one]
    simp only [e, ← Circle.coe_zpow, ← Circle.exp_zsmul, zsmul_eq_mul]
    ring_nf
  have hside : ∀ s θ, X.tube i (s, e θ) ∈ X.liftedSide := fun s θ =>
    X.mem_liftedSide_iff.2 ⟨(X.norm_tube_lt i _ (by show ‖e θ‖ < (2 : ℝ); rw [he]; norm_num)).le,
      by rw [X.tubeRadius_tube i (by show ‖e θ‖ < (2 : ℝ); rw [he]; norm_num)]; exact (he θ).ge⟩
  have hturn : ∀ s θ, φ (X.proj (X.tube i (s, e θ))) = e (k * s + α + ε * θ) ∧
      ψ (X.proj (X.tube i (s, e θ))) = e (k * s + β + ((-ε : ℤ) : ℝ) * θ) := fun s θ => by
    have h0 : |‖e θ‖ - 1| = 0 := by rw [he, sub_self, abs_zero]
    rw [hα s _ (by rw [h0]; exact hδ₁), hβ s _ (by rw [h0]; exact hδ₂), hpow, hpow]
    simp only [e, ← Circle.coe_mul, ← Circle.exp_add, ← mul_add, and_self]
  obtain ⟨J, hJ⟩ := exists_int_eq_add (S := ℝ × ℝ) (a := fun x => G (X.tube i (x.1, e x.2)))
    (b := fun x => stair w (k * x.1 + α + ε * x.2) +
      stair w (k * x.1 + β + ((-ε : ℤ) : ℝ) * x.2) + 1 / 2)
    (hG.contDiff.continuous.comp ((X.contDiff_tube i).continuous.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp
        (Circle.exp.continuous.comp (continuous_const.mul continuous_snd))))))
    ((((contDiff_stair w).continuous.comp (by fun_prop)).add
      ((contDiff_stair w).continuous.comp (by fun_prop))).add continuous_const)
    fun x => by
      rw [hG.exp_eq _ (hside _ _), resolved_eq_exp (hturn _ _).1 (hturn _ _).2]
  have hk : (k : ℝ) ≠ 0 := by exact_mod_cast h.pos.ne'
  have hε : (ε : ℝ) * ε = 1 := by rcases h.sign with rfl | rfl <;> norm_num
  set A : ℤ := m - 1 - J
  set s : ℝ := ((A : ℝ) - α - β) / (2 * k)
  set θ : ℝ := ε * (((A : ℝ) - α + β) / 2)
  have ea : k * s + α + ε * θ = A := by
    have h1 : (k : ℝ) * s = ((A : ℝ) - α - β) / 2 := by simp only [s]; field_simp
    have h2 : (ε : ℝ) * θ = ((A : ℝ) - α + β) / 2 := by simp only [θ]; rw [← mul_assoc, hε, one_mul]
    linarith
  have eb : k * s + β + ((-ε : ℤ) : ℝ) * θ = ((0 : ℤ) : ℝ) := by
    have h1 : (k : ℝ) * s = ((A : ℝ) - α - β) / 2 := by simp only [s]; field_simp
    have h2 : (ε : ℝ) * θ = ((A : ℝ) - α + β) / 2 := by simp only [θ]; rw [← mul_assoc, hε, one_mul]
    push_cast
    linarith
  have hint : ∀ a : ℤ, e a = 1 := fun a => by
    show (Circle.exp (2 * π * a) : ℂ) = 1
    rw [exp_two_pi_eq_iff.2 ⟨a, (zero_add _).symm⟩, mul_zero, Circle.exp_zero, Circle.coe_one]
  refine ⟨s, e θ, he θ, by rw [(hturn s θ).1, ea]; exact hint A,
    by rw [(hturn s θ).2, eb]; exact hint 0, ?_⟩
  have h1 : G (X.tube i (s, e θ)) = _ := hJ (s, θ)
  rw [h1]
  simp only [ea, eb, stair_intCast hw, A]
  push_cast
  ring

/-- **Squares between whole levels.** For all small windows, between any two consecutive whole
levels every strand has a square to the side of the cylinder. -/
theorem IsStraightPair.exists_isCrossingSquare (h : X.IsStraightPair φ ψ k ε) :
    ∃ w₀ > (0 : ℝ), ∀ w G, IsWindow w → w < w₀ → X.IsLevelMap φ ψ k w G →
      ∀ i m, ∃ E, X.IsCrossingSquare G i m E := by
  obtain ⟨η, hη, hband⟩ := h.exists_uniform_band
  refine ⟨η / 3, by positivity, fun w G hw hwη hG i m => ?_⟩
  obtain ⟨s₀, v, hv, hP, hQ, hG₀⟩ := h.exists_crossing_half hw hG i m
  obtain ⟨z₁, t₁, B, hB⟩ := hband i s₀ v hv hP hQ
  have hk := h.pos
  have hR := X.radius_pos
  obtain ⟨c, ⟨hc0, hcw⟩, hcp, hcm, hciff⟩ := exists_quarterWidth hw.1
  -- the level map on the band
  have hS : IsPreconnected (Icc (0 : ℝ) 1 ×ˢ Ioo (-η) η) :=
    isPreconnected_Icc.prod isPreconnected_Ioo
  have : PreconnectedSpace ↥(Icc (0 : ℝ) 1 ×ˢ Ioo (-η) η) :=
    isPreconnected_iff_preconnectedSpace.1 hS
  obtain ⟨J, hJ⟩ := exists_int_eq_add (S := ↥(Icc (0 : ℝ) 1 ×ˢ Ioo (-η) η))
    (a := fun x => G (B x.1.1 x.1.2)) (b := fun x => stair w x.1.2 + stair w x.1.2 + 1 / 2)
    (hG.contDiff.continuous.comp (hB.contDiff.continuous.comp continuous_subtype_val))
    ((((contDiff_stair w).continuous.comp (continuous_snd.comp continuous_subtype_val)).add
      ((contDiff_stair w).continuous.comp (continuous_snd.comp continuous_subtype_val))).add
      continuous_const)
    fun x => by
      obtain ⟨h1, h2, h3⟩ := hB.mem _ x.2.1 _ (abs_lt.2 x.2.2)
      rw [hG.exp_eq _ h1, resolved_eq_exp h2 h3]
  have hlevel : ∀ x ∈ Icc (0 : ℝ) 1, ∀ u, |u| < η → |u| ≤ 1 / 6 →
      G (B x u) = m - 1 / 2 + 2 * windowStep w u := fun x hx u hu hu' => by
    have h1 : G (B 0 0) = _ := hJ ⟨(0, 0), left_mem_Icc.2 zero_le_one, neg_lt_zero.2 hη, hη⟩
    have h2 : G (B x u) = _ := hJ ⟨(x, u), hx, abs_lt.1 hu⟩
    rw [hB.start 0 (by simpa using hη), zero_div, add_zero, hG₀] at h1
    have h3 := stair_intCast hw 0
    rw [Int.cast_zero] at h3
    simp only [h3] at h1
    simp only [stair_eq_window hw (m := 0) (x := u) (by simpa using hu'), Int.cast_zero,
      sub_zero] at h2
    linarith
  have hcη : |c| < η ∧ |c| ≤ 1 / 6 := by
    rw [abs_of_pos hc0]; exact ⟨by linarith, by linarith [hw.2]⟩
  have hcη' : |(-c)| < η ∧ |(-c)| ≤ 1 / 6 := by rwa [abs_neg]
  have hends : ∀ x ∈ Icc (0 : ℝ) 1, G (B x (-c)) = m ∧ G (B x c) = ((m + 1 : ℤ) : ℝ) :=
    fun x hx => by
      rw [hlevel x hx _ hcη'.1 hcη'.2, hlevel x hx _ hcη.1 hcη.2, hcm, hcp]
      push_cast
      constructor <;> ring
  -- the times of the lines
  choose aT haTc haT using hG.exists_crossing_tube hk i
  choose aW haWc haW using hG.exists_crossing_wall hk
  have hTs : ∀ a : ℤ, ContDiffOn ℝ ∞ (aT a) (closedBall 0 1) := fun a =>
    contDiffOn_crossing (g := fun q : ℂ × ℝ => G (X.tube i (q.2, q.1)))
      (hG.contDiff.comp ((X.contDiff_tube i).comp (contDiff_snd.prodMk contDiff_fst))) isOpen_univ
      (fun _ _ => mem_univ _) (fun u hu x _ => haT a u hu x) fun u hu =>
        hG.tube_pos i _ u a (mem_closedBall_zero_iff.1 hu) ((haT a u hu _).2 rfl)
  have hWs : ∀ a : ℤ, ContDiffOn ℝ ∞ (aW a) {z | X.radius ≤ ‖z‖} := fun a =>
    contDiffOn_crossing (g := fun q : ℂ × ℝ => G (q.1, q.2)) hG.contDiff isOpen_univ
      (fun _ _ => mem_univ _) (fun u hu x _ => haW a u hu x) fun u hu =>
        hG.wall_pos u _ a hu ((haW a u hu _).2 rfl)
  obtain ⟨κ, hκ, hκr, hκid⟩ := exists_clamp
  have hκ1 : ∀ t ∈ Icc (0 : ℝ) 1, κ t = t ∧ HasDerivAt κ 1 t := fun t ht => by
    have hI : t ∈ Ioo (-(1 / 8) : ℝ) (9 / 8) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact ⟨hκid t hI, (hasDerivAt_id t).congr_of_eventuallyEq
      ((Ioo_mem_nhds hI.1 hI.2 |> fun h' => mem_of_superset h' fun x hx => hκid x hx))⟩
  set mid : ℝ → ℝ → ℝ → ℝ := fun a b t => (1 - κ t) * a + κ t * b
  have hmid : ∀ a b, ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (mid a b) (b - a) t ∧ mid a b t = (1 - t) * a + t * b := fun a b t ht => by
    obtain ⟨e1, e2⟩ := hκ1 t ht
    refine ⟨?_, by simp only [mid, e1]⟩
    exact (((e2.const_sub 1).mul_const a).add (e2.mul_const b)).congr_deriv (by ring)
  -- the three pieces
  set zA : ℝ → ℂ := fun x => ((((1 - x) + x * X.radius) / X.radius : ℝ) : ℂ) * z₁
  set vC : ℝ → ℂ := fun x => ((1 - x : ℝ) : ℂ) * v
  set PA : ℝ → ℝ → ℂ × ℝ := fun x t => (zA x, mid (aW m (zA x)) (aW (m + 1) (zA x)) t)
  set PB : ℝ → ℝ → ℂ × ℝ := fun x t => B (1 - x) (mid (-c) c t)
  set PC : ℝ → ℝ → ℂ × ℝ := fun x t =>
    X.tube i (mid (aT m (vC x)) (aT (m + 1) (vC x)) t, vC x)
  have hzA : ∀ x ∈ Icc (0 : ℝ) 1, ‖zA x‖ = (1 - x) + x * X.radius ∧ X.radius ≤ ‖zA x‖ :=
    fun x hx => by
      have hpos : 0 ≤ (1 - x) + x * X.radius := by nlinarith [hx.1, hx.2]
      have : ‖zA x‖ = (1 - x) + x * X.radius := by
        simp only [zA]
        rw [norm_mul, Complex.norm_real, norm_of_nonneg (div_nonneg hpos hR.le), hB.norm_eq,
          div_mul_cancel₀ _ hR.ne']
      exact ⟨this, by rw [this]; nlinarith [hx.1, hx.2, X.radius_lt_one]⟩
  have hvC : ∀ x ∈ Icc (0 : ℝ) 1, ‖vC x‖ = 1 - x ∧ vC x ∈ closedBall (0 : ℂ) 1 := fun x hx => by
    have : ‖vC x‖ = 1 - x := by
      simp only [vC]
      rw [norm_mul, hv, mul_one, Complex.norm_real, norm_of_nonneg (by linarith [hx.2])]
    exact ⟨this, mem_closedBall_zero_iff.2 (by rw [this]; linarith [hx.1])⟩
  have hmidη : ∀ t, |mid (-c) c t| < η := fun t => by
    have h1 := hκr t
    simp only [mid]
    rw [abs_lt]
    constructor <;> nlinarith [h1.1, h1.2]
  have hAB : ∀ t, PA 1 t = PB 0 t := fun t => by
    have hz1 : zA 1 = z₁ := by simp [zA, hR.ne']
    have hmem : X.radius ≤ ‖z₁‖ := hB.norm_eq.ge
    obtain ⟨e1, e2⟩ := hends 1 (right_mem_Icc.2 zero_le_one)
    rw [hB.finish _ hcη'.1] at e1
    rw [hB.finish _ hcη.1] at e2
    simp only [PA, PB, sub_zero]
    rw [hB.finish _ (hmidη t), hz1, ← (haW m _ hmem _).1 e1, ← (haW (m + 1) _ hmem _).1 e2]
    exact Prod.ext rfl (by simp only [mid]; ring)
  have hBC : ∀ t, PB 1 t = PC 0 t := fun t => by
    have hv1 : vC 0 = v := by simp [vC]
    have hmem : v ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hv.le
    obtain ⟨e1, e2⟩ := hends 0 (left_mem_Icc.2 zero_le_one)
    rw [hB.start _ hcη'.1] at e1
    rw [hB.start _ hcη.1] at e2
    simp only [PB, PC, sub_self]
    rw [hB.start _ (hmidη t), hv1, ← (haT m _ hmem _).1 e1, ← (haT (m + 1) _ hmem _).1 e2]
    exact congrArg (X.tube i) (Prod.ext (by simp only [mid]; ring) rfl)
  -- each of their sections is a rung
  have hGd : Differentiable ℝ G := hG.contDiff.differentiable (by simp)
  have hRA : ∀ x ∈ Icc (0 : ℝ) 1,
      aW m (zA x) < aW (m + 1) (zA x) ∧ IsRung G m (PA x) := fun x hx => by
    have hz := (hzA x hx).2
    have e1 := (haW m _ hz _).2 rfl
    have e2 := (haW (m + 1) _ hz _).2 rfl
    have hb := hG.wall_lt hz e2
    have hpb := hG.wall_pos _ _ _ hz e2
    push_cast at e2 hb
    exact isRung_of_line hGd (ℓ := fun y => (zA x, y)) (d := fun _ => (0, 1))
      (fun y => (hasDerivAt_const y _).prodMk (hasDerivAt_id y)) (fun _ e => by simp at e)
      (fun y y' e => congrArg Prod.snd e) e1 e2 (hG.wall_lt hz e1) hb (hG.wall_pos _ _ _ hz e1) hpb
      (hmid _ _)
  have hRB : ∀ x ∈ Icc (0 : ℝ) 1, IsRung G m (PB x) := fun x hx => by
    have hx' : 1 - x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hu : ∀ t ∈ Icc (0 : ℝ) 1, |mid (-c) c t| ≤ c := fun t ht => by
      rw [(hmid _ _ t ht).2, abs_le]
      constructor <;> nlinarith [ht.1, ht.2]
    have hd : ∀ t ∈ Icc (0 : ℝ) 1, ∃ d > (0 : ℝ), HasDerivAt (fun a => G (PB x a)) d t := by
      intro t ht
      obtain ⟨e1, e2⟩ := hmid (-c) c t ht
      have hpos := deriv_windowStep_pos (w := w) (t := mid (-c) c t) ((hu t ht).trans_lt hcw)
      refine ⟨2 * (deriv smoothTransition ((mid (-c) c t + w) / (2 * w)) / (2 * w) * (c - -c)),
        by have : 0 < c - -c := by linarith
           positivity, ?_⟩
      have hev : (fun a => G (PB x a)) =ᶠ[𝓝 t]
          fun a => (m : ℝ) - 1 / 2 + 2 * windowStep w (mid (-c) c a) := by
        filter_upwards [(e1.continuousAt.abs.eventually_lt_const
          (show |mid (-c) c t| < 1 / 6 by linarith [hu t ht, hw.2]))] with a ha
        exact hlevel _ hx' _ (hmidη a) ha.le
      exact ((((hasDerivAt_windowStep w _).comp t e1).const_mul 2).const_add
        ((m : ℝ) - 1 / 2)).congr_of_eventuallyEq hev
    have hmono : StrictMonoOn (fun a => G (PB x a)) (Icc 0 1) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (fun t ht => (hd t ht).choose_spec.2.continuousAt.continuousWithinAt) fun t ht => by
          rw [interior_Icc] at ht
          obtain ⟨d, hd0, hd1⟩ := hd t (Ioo_subset_Icc_self ht)
          rwa [hd1.deriv]
    obtain ⟨e0, e1⟩ := hends _ hx'
    have hm0 : mid (-c) c 0 = -c := by rw [(hmid _ _ 0 (left_mem_Icc.2 zero_le_one)).2]; ring
    have hm1 : mid (-c) c 1 = c := by rw [(hmid _ _ 1 (right_mem_Icc.2 zero_le_one)).2]; ring
    have hG0 : G (PB x 0) = m := by simp only [PB, hm0, e0]
    have hG1 : G (PB x 1) = m + 1 := by simp only [PB, hm1, e1]; push_cast; rfl
    refine ⟨fun t ht h0 => ?_, fun t ht t' ht' e => hmono.injOn ht ht' (congrArg G e), ⟨hG0, ?_⟩,
      ⟨hG1, ?_⟩, fun t ht => ⟨hG0 ▸ hmono (left_mem_Icc.2 zero_le_one) (Ioo_subset_Icc_self ht)
        ht.1, hG1 ▸ hmono (Ioo_subset_Icc_self ht) (right_mem_Icc.2 zero_le_one) ht.2⟩⟩
    · obtain ⟨d, hd0, hd1⟩ := hd t ht
      have hdiff : DifferentiableAt ℝ (PB x) t :=
        ((hB.contDiff.comp (contDiff_const.prodMk contDiff_id)).differentiable
          (by simp) _).comp t (hmid _ _ t ht).1.differentiableAt
      have h' := ((hGd (PB x t)).hasFDerivAt.comp_hasDerivAt t hdiff.hasDerivAt).unique hd1
      rw [h0, map_zero] at h'
      exact hd0.ne h'
    · obtain ⟨d, hd0, hd1⟩ := hd 0 (left_mem_Icc.2 zero_le_one)
      rwa [hd1.deriv]
    · obtain ⟨d, hd0, hd1⟩ := hd 1 (right_mem_Icc.2 zero_le_one)
      rwa [hd1.deriv]
  have hRC : ∀ x ∈ Icc (0 : ℝ) 1,
      aT m (vC x) < aT (m + 1) (vC x) ∧ IsRung G m (PC x) := fun x hx => by
    have hv' := (hvC x hx).2
    have hv'' : ‖vC x‖ ≤ 1 := mem_closedBall_zero_iff.1 hv'
    have hv2 : ∀ y : ℝ, ‖((y, vC x) : ℝ × ℂ).2‖ < 2 := fun y => by
      show ‖vC x‖ < 2; linarith
    have e1 := (haT m _ hv' _).2 rfl
    have e2 := (haT (m + 1) _ hv' _).2 rfl
    have hb := hG.tube_lt i hv'' e2
    have hpb := hG.tube_pos i _ _ _ hv'' e2
    push_cast at e2 hb
    refine isRung_of_line hGd (ℓ := fun y => X.tube i (y, vC x))
      (d := fun y => fderiv ℝ (X.tube i) (y, vC x) (1, 0))
      (fun y => ((X.contDiff_tube i).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt y
        ((hasDerivAt_id y).prodMk (hasDerivAt_const y (vC x))))
      (fun y e => ?_) (fun y y' e =>
        congrArg Prod.fst (X.tube_injective i i _ _ (hv2 y) (hv2 y') e).2)
      e1 e2 (hG.tube_lt i hv'' e1) hb (hG.tube_pos i _ _ _ hv'' e1) hpb (hmid _ _)
    obtain ⟨L, hL⟩ := X.exists_hasStrictFDerivAt_tube i (hv2 y)
    rw [hL.hasFDerivAt.fderiv] at e
    simpa using congrArg Prod.fst (L.map_eq_zero_iff.1 e)
  -- the square
  set ξ : ℝ → ℝ := smoothTransition
  have hξ : ∀ y, ξ y ∈ Icc (0 : ℝ) 1 := fun y =>
    ⟨smoothTransition.nonneg y, smoothTransition.le_one y⟩
  set E : ℝ → ℝ → ℂ × ℝ := fun s t => PA (ξ (3 * s)) t + (PB (ξ (3 * s - 1)) t - PB 0 t) +
    (PC (ξ (3 * s - 2)) t - PC 0 t)
  have hE₁ : ∀ s, 3 * s ≤ 1 → E s = PA (ξ (3 * s)) := fun s hs => funext fun t => by
    simp only [E, ξ, smoothTransition.zero_of_nonpos (show 3 * s - 1 ≤ 0 by linarith),
      smoothTransition.zero_of_nonpos (show 3 * s - 2 ≤ 0 by linarith), sub_self, add_zero]
  have hE₂ : ∀ s, 1 ≤ 3 * s → 3 * s ≤ 2 → E s = PB (ξ (3 * s - 1)) := fun s hs hs' =>
    funext fun t => by
      simp only [E, ξ, smoothTransition.one_of_one_le hs,
        smoothTransition.zero_of_nonpos (show 3 * s - 2 ≤ 0 by linarith), hAB, sub_self, add_zero,
        add_sub_cancel]
  have hE₃ : ∀ s, 2 ≤ 3 * s → E s = PC (ξ (3 * s - 2)) := fun s hs => funext fun t => by
    simp only [E, ξ, smoothTransition.one_of_one_le (show 1 ≤ 3 * s by linarith),
      smoothTransition.one_of_one_le (show 1 ≤ 3 * s - 1 by linarith), hAB, hBC, add_sub_cancel]
  have hzAs : ContDiff ℝ ∞ zA := (Complex.ofRealCLM.contDiff.comp
    (((contDiff_const.sub contDiff_id).add (contDiff_id.mul contDiff_const)).div_const _)).mul
    contDiff_const
  have hvCs : ContDiff ℝ ∞ vC :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.sub contDiff_id)).mul contDiff_const
  have hκp : ContDiff ℝ ∞ fun p : ℝ × ℝ => κ p.2 := hκ.comp contDiff_snd
  have hAs : ∀ g : ℝ × ℝ → ℝ, ContDiff ℝ ∞ g → (∀ p, g p ∈ Icc (0 : ℝ) 1) →
      ContDiff ℝ ∞ fun p : ℝ × ℝ => PA (g p) p.2 := fun g hg hgI => by
    have hl : ∀ a, ContDiff ℝ ∞ fun p : ℝ × ℝ => aW a (zA (g p)) := fun a =>
      (hWs a).comp_contDiff (hzAs.comp hg) fun p => (hzA _ (hgI p)).2
    exact (hzAs.comp hg).prodMk (((contDiff_const.sub hκp).mul (hl m)).add (hκp.mul (hl _)))
  have hBs : ∀ g : ℝ × ℝ → ℝ, ContDiff ℝ ∞ g → ContDiff ℝ ∞ fun p : ℝ × ℝ => PB (g p) p.2 :=
    fun g hg => hB.contDiff.comp ((contDiff_const.sub hg).prodMk
      (((contDiff_const.sub hκp).mul contDiff_const).add (hκp.mul contDiff_const)))
  have hCs : ∀ g : ℝ × ℝ → ℝ, ContDiff ℝ ∞ g → (∀ p, g p ∈ Icc (0 : ℝ) 1) →
      ContDiff ℝ ∞ fun p : ℝ × ℝ => PC (g p) p.2 := fun g hg hgI => by
    have hl : ∀ a, ContDiff ℝ ∞ fun p : ℝ × ℝ => aT a (vC (g p)) := fun a =>
      (hTs a).comp_contDiff (hvCs.comp hg) fun p => (hvC _ (hgI p)).2
    exact (X.contDiff_tube i).comp
      ((((contDiff_const.sub hκp).mul (hl m)).add (hκp.mul (hl _))).prodMk (hvCs.comp hg))
  have hξs : ∀ a : ℝ, ContDiff ℝ ∞ fun p : ℝ × ℝ => ξ (3 * p.1 - a) := fun a =>
    smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_fst).sub contDiff_const)
  have hEs : ContDiff ℝ ∞ fun p : ℝ × ℝ => E p.1 p.2 := by
    refine ((hAs (fun p => ξ (3 * p.1)) ?_ fun p => hξ _).add
      ((hBs _ (hξs 1)).sub (hBs (fun _ => 0) contDiff_const))).add
      ((hCs _ (hξs 2) fun p => hξ _).sub
        (hCs (fun _ => 0) contDiff_const fun _ => left_mem_Icc.2 zero_le_one))
    exact smoothTransition.contDiff.comp (contDiff_const.mul contDiff_fst)
  refine ⟨E, hEs, fun s _ => ?_, fun s hs t ht => ?_, fun s hs t ht j u => ?_,
    ⟨mid (aT m (vC 1)) (aT (m + 1) (vC 1)), ((contDiff_const.sub hκ).mul contDiff_const).add
      (hκ.mul contDiff_const), fun t ht => ?_, fun t _ => ?_⟩, fun t ht => ?_⟩
  · rcases le_total (3 * s) 1 with h1 | h1
    · rw [hE₁ s h1]; exact (hRA _ (hξ _)).2
    rcases le_total (3 * s) 2 with h2 | h2
    · rw [hE₂ s h1 h2]; exact hRB _ (hξ _)
    · rw [hE₃ s h2]; exact (hRC _ (hξ _)).2
  · rcases le_total (3 * s) 1 with h1 | h1
    · rw [hE₁ s h1]
      show ‖zA _‖ < 1
      rw [(hzA _ (hξ _)).1]
      nlinarith [smoothTransition.pos_of_pos (show 0 < 3 * s by linarith [hs.1]),
        X.radius_lt_one]
    rcases le_total (3 * s) 2 with h2 | h2
    · rw [hE₂ s h1 h2]
      exact (hB.mem _ ⟨by linarith [(hξ (3 * s - 1)).2], by linarith [(hξ (3 * s - 1)).1]⟩ _
        (hmidη t)).1.1.trans_lt X.radius_lt_one
    · rw [hE₃ s h2]
      exact (X.norm_tube_lt i _ (lt_of_le_of_lt
        (mem_closedBall_zero_iff.1 (hvC _ (hξ _)).2) one_lt_two)).trans X.radius_lt_one
  · intro he
    rcases le_total (3 * s) 1 with h1 | h1
    · rw [hE₁ s h1] at he
      have h2 := X.norm_tube_lt j (u, 0) (by simp)
      rw [← he] at h2
      exact h2.not_ge (hzA _ (hξ _)).2
    rcases le_total (3 * s) 2 with h2 | h2
    · rw [hE₂ s h1 h2] at he
      exact (X.liftedSide_subset_domain (hB.mem _ ⟨by linarith [(hξ (3 * s - 1)).2],
        by linarith [(hξ (3 * s - 1)).1]⟩ _ (hmidη t)).1).2 j u he.symm
    · rw [hE₃ s h2] at he
      obtain ⟨hn1, -⟩ := hvC _ (hξ (3 * s - 2))
      have hlt : ξ (3 * s - 2) < 1 :=
        smoothTransition.lt_one_of_lt_one (by linarith [hs.2])
      obtain ⟨-, e⟩ := X.tube_injective i j (_, vC (ξ (3 * s - 2))) (u, 0)
        (by show ‖vC _‖ < (2 : ℝ); rw [hn1]; linarith [(hξ (3 * s - 2)).1]) (by simp) he
      rw [show vC (ξ (3 * s - 2)) = 0 from congrArg Prod.snd e, norm_zero] at hn1
      linarith
  · rw [(hmid _ _ t ht).1.deriv]
    exact sub_pos.2 (hRC 1 (right_mem_Icc.2 zero_le_one)).1
  · rw [hE₃ 1 (by norm_num), show ξ (3 * 1 - 2) = 1 from
      smoothTransition.one_of_one_le (by norm_num)]
    simp [PC, vC]
  · rw [hE₁ 0 (by norm_num), show ξ (3 * 0) = 0 from
      smoothTransition.zero_of_nonpos (by norm_num)]
    refine ⟨by show ‖zA 0‖ = 1; rw [(hzA 0 (left_mem_Icc.2 zero_le_one)).1]; ring, ?_⟩
    rw [((hasDerivAt_const t (zA 0)).prodMk
      (hmid (aW m (zA 0)) (aW (m + 1) (zA 0)) t ht).1).deriv]
    exact sub_pos.2 (hRA 0 (left_mem_Icc.2 zero_le_one)).1

end LiftedExterior

end GrigsbyNi

end FloerLinks

end
