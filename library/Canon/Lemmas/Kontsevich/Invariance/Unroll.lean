/-
The critical parameters of a knot presented by a picture, continued over all periods.
-/
import Canon.Lemmas.Kontsevich.Link.PresentsMorseLike
import Canon.Lemmas.Analysis.NondegenerateCritical

/-!
# Critical parameters over all periods

A picture presents a knot through critical parameters `s 0 < s 1 < ⋯ < s c = s 0 + 2π` in one
period.  This file continues them to a strictly increasing sequence `unroll s` indexed by the
integers, `unroll s (e + c * k) = s e + 2πk`, so that the arcs of the knot between consecutive
critical parameters are numbered by the integers: the arc number `j` is the arc of the edge
`j mod c` of the picture, moved by `j / c` periods.  The facts about the arcs of the edges are
restated for these arcs.

## Main definitions

* `Kontsevich.Invariance.unroll`: the critical parameters over all periods.

## Main statements

* `Kontsevich.Invariance.strictMono_unroll`, `Kontsevich.Invariance.exists_unroll_le_lt`: the
  sequence increases and every parameter lies in exactly one of its half-open arcs.
* `Kontsevich.Invariance.Picture.PresentsBy.exists_presentsBy_unroll`: the arc number `j` is the
  arc of an edge for a presentation of the same knot by the same picture.
* `Kontsevich.Invariance.Picture.PresentsBy.bijOn_height_unroll`: the height maps the closed arc
  number `j` one to one onto the closed interval of heights of its edge.
-/

open Set

noncomputable section

namespace Kontsevich

namespace Invariance

variable {c : ℕ}

/-- The critical parameters `s 0 < s 1 < ⋯ < s c = s 0 + 2π` of a knot continued over all
periods: the parameter number `e + c * k`, for `e < c`, is `s e + 2πk`. -/
def unroll (s : Fin (c + 1) → ℝ) (j : ℤ) : ℝ :=
  s (Fin.ofNat (c + 1) (j % c).toNat) + ((j / c : ℤ) : ℝ) * (2 * Real.pi)

/-- Every integer has an edge as its remainder modulo the number of edges. -/
theorem exists_edge_eq_emod (hc : c ≠ 0) (j : ℤ) : ∃ e : Fin c, ((e : ℕ) : ℤ) = j % c := by
  have hc' : (0 : ℤ) < c := by exact_mod_cast Nat.pos_of_ne_zero hc
  have h0 := Int.emod_nonneg j hc'.ne'
  have h1 := Int.emod_lt_of_pos j hc'
  exact ⟨⟨(j % c).toNat, by omega⟩, by simp [Int.toNat_of_nonneg h0]⟩

/-- The critical parameter number `j` is the parameter of the edge `j mod c`, moved by `j / c`
periods. -/
theorem unroll_eq (s : Fin (c + 1) → ℝ) {j : ℤ} {e : Fin c} (he : ((e : ℕ) : ℤ) = j % c) :
    unroll s j = s e.castSucc + ((j / c : ℤ) : ℝ) * (2 * Real.pi) := by
  unfold unroll
  rw [← he, Int.toNat_natCast]
  congr 2
  ext
  rw [Fin.val_ofNat, Fin.val_castSucc, Nat.mod_eq_of_lt (by omega)]

/-- The critical parameter number `j + 1` is the end of the arc of the edge `j mod c`, moved by
`j / c` periods. -/
theorem unroll_succ {s : Fin (c + 1) → ℝ} (hlast : s (Fin.last c) = s 0 + 2 * Real.pi) {j : ℤ}
    {e : Fin c} (he : ((e : ℕ) : ℤ) = j % c) :
    unroll s (j + 1) = s e.succ + ((j / c : ℤ) : ℝ) * (2 * Real.pi) := by
  have hc' : (0 : ℤ) < c := by
    have := e.pos
    exact_mod_cast this
  have hj : j % c + c * (j / c) = j := Int.emod_add_mul_ediv j c
  by_cases h : (e : ℕ) + 1 < c
  · have h2 : (j + 1) / c = j / c ∧ (j + 1) % c = ((e : ℕ) : ℤ) + 1 :=
      (Int.ediv_emod_unique hc').2 ⟨by rw [he]; linarith, by positivity, by exact_mod_cast h⟩
    rw [unroll_eq s (e := ⟨e + 1, h⟩) (by rw [h2.2]; push_cast; rfl), h2.1]
    rfl
  · have hec : (e : ℕ) + 1 = c := by
      have := e.isLt
      omega
    have h2 : (j + 1) / c = j / c + 1 ∧ (j + 1) % c = 0 :=
      (Int.ediv_emod_unique hc').2 ⟨by
        have : ((e : ℕ) : ℤ) + 1 = c := by exact_mod_cast hec
        rw [he] at this
        linarith, le_refl 0, hc'⟩
    have hl : e.succ = Fin.last c := Fin.ext (by simp [hec])
    rw [unroll_eq s (e := ⟨0, e.pos⟩) (by rw [h2.2]; rfl), h2.1, hl, hlast]
    push_cast
    simp only [Fin.castSucc_mk, Fin.mk_zero]
    ring

/-- Consecutive critical parameters increase. -/
theorem unroll_lt_succ {s : Fin (c + 1) → ℝ} (hs : StrictMono s)
    (hlast : s (Fin.last c) = s 0 + 2 * Real.pi) (hc : c ≠ 0) (j : ℤ) :
    unroll s j < unroll s (j + 1) := by
  obtain ⟨e, he⟩ := exists_edge_eq_emod hc j
  rw [unroll_eq s he, unroll_succ hlast he]
  exact add_lt_add_left (hs Fin.castSucc_lt_succ) _

/-- The critical parameters over all periods increase. -/
theorem strictMono_unroll {s : Fin (c + 1) → ℝ} (hs : StrictMono s)
    (hlast : s (Fin.last c) = s 0 + 2 * Real.pi) (hc : c ≠ 0) : StrictMono (unroll s) :=
  strictMono_int_of_lt_succ (unroll_lt_succ hs hlast hc)

/-- The critical parameter number `j + c` is the parameter number `j` a period later. -/
theorem unroll_add_natCast (s : Fin (c + 1) → ℝ) (hc : c ≠ 0) (j : ℤ) :
    unroll s (j + c) = unroll s j + 2 * Real.pi := by
  have hc' : (c : ℤ) ≠ 0 := by exact_mod_cast hc
  unfold unroll
  rw [Int.add_emod_right, Int.add_ediv_of_dvd_right (dvd_refl _), Int.ediv_self hc']
  push_cast
  ring

/-- Every parameter lies in a half-open arc between consecutive critical parameters. -/
theorem exists_unroll_le_lt {s : Fin (c + 1) → ℝ} (hs : StrictMono s)
    (hlast : s (Fin.last c) = s 0 + 2 * Real.pi) (hc : c ≠ 0) (t : ℝ) :
    ∃ j : ℤ, unroll s j ≤ t ∧ t < unroll s (j + 1) := by
  have hmono := strictMono_unroll hs hlast hc
  have hc' : (c : ℤ) ≠ 0 := by exact_mod_cast hc
  have hmul : ∀ k : ℤ, unroll s (c * k) = s 0 + (k : ℝ) * (2 * Real.pi) := fun k => by
    rw [unroll_eq s (j := c * k) (e := ⟨0, Nat.pos_of_ne_zero hc⟩) (by simp),
      Int.mul_ediv_cancel_left _ hc']
    rfl
  have hpi := Real.two_pi_pos
  obtain ⟨k₁, hk₁⟩ := exists_int_lt ((t - s 0) / (2 * Real.pi))
  obtain ⟨k₂, hk₂⟩ := exists_int_gt ((t - s 0) / (2 * Real.pi))
  have h1 : unroll s (c * k₁) ≤ t := by
    rw [hmul]
    have := (lt_div_iff₀ hpi).1 hk₁
    linarith
  have h2 : t < unroll s (c * k₂) := by
    rw [hmul]
    have := (div_lt_iff₀ hpi).1 hk₂
    linarith
  classical
  obtain ⟨j, hj, hmax⟩ := Int.exists_greatest_of_bdd (P := fun z => unroll s z ≤ t)
    ⟨c * k₂, fun z hz => by
      by_contra hcon
      exact absurd (lt_of_lt_of_le h2 (hmono.monotone (not_le.1 hcon).le)) (not_lt.2 hz)⟩
    ⟨c * k₁, h1⟩
  refine ⟨j, hj, ?_⟩
  by_contra hcon
  have := hmax (j + 1) (not_lt.1 hcon)
  omega

namespace Picture.PresentsBy

variable {K : Knot3} {M : Picture} {s : Fin (M.c + 1) → ℝ}

/-- A picture that presents a knot has an edge. -/
theorem c_ne_zero (hP : M.PresentsBy K s) : M.c ≠ 0 := by
  intro h0
  have h := hP.last
  have hl : Fin.last M.c = 0 := Fin.ext (by simp [h0])
  rw [hl] at h
  linarith [Real.two_pi_pos]

/-- A picture that presents a knot with the critical parameters `s` presents it with these
parameters moved by a number of periods. -/
theorem add_int_mul (hP : M.PresentsBy K s) (k : ℤ) :
    M.PresentsBy K fun i => s i + (k : ℝ) * (2 * Real.pi) where
  strictMono := fun _ _ hab => add_lt_add_left (hP.strictMono hab) _
  last := by
    rw [hP.last]
    ring
  crit := fun x => by
    rw [hP.crit]
    constructor
    · rintro ⟨e, n, rfl⟩
      exact ⟨e, n - k, by push_cast; ring⟩
    · rintro ⟨e, n, rfl⟩
      exact ⟨e, n + k, by push_cast; ring⟩
  up := fun e => by
    rw [(K.periodic_height 0).int_mul k, (K.periodic_height 0).int_mul k]
    exact hP.up e
  lo := fun e => by
    rw [(K.periodic_height 0).int_mul k, (K.periodic_height 0).int_mul k]
    exact hP.lo e
  hi := fun e => by
    rw [(K.periodic_height 0).int_mul k, (K.periodic_height 0).int_mul k]
    exact hP.hi e
  pos := fun e x hx => by
    have hx' : x - (k : ℝ) * (2 * Real.pi) ∈ Ioo (s e.castSucc) (s e.succ) :=
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h := hP.pos e _ hx'
    have hp : integral.planar K 0 (x - (k : ℝ) * (2 * Real.pi)) = integral.planar K 0 x := by
      unfold integral.planar
      rw [(K.periodic 0).sub_int_mul_eq k]
    rwa [(K.periodic_height 0).sub_int_mul_eq k, hp] at h

/-- The arc between the critical parameters number `j` and `j + 1` is the arc of the edge
`j mod c` for a presentation of the same knot by the same picture. -/
theorem exists_presentsBy_unroll (hP : M.PresentsBy K s) {j : ℤ} {e : Fin M.c}
    (he : ((e : ℕ) : ℤ) = j % M.c) :
    ∃ s₁ : Fin (M.c + 1) → ℝ, M.PresentsBy K s₁ ∧ s₁ e.castSucc = unroll s j ∧
      s₁ e.succ = unroll s (j + 1) :=
  ⟨_, hP.add_int_mul (j / M.c), (unroll_eq s he).symm, (unroll_succ hP.last he).symm⟩

/-- On the arc number `j` of an ascending edge the derivative of the height is positive. -/
theorem deriv_height_pos_unroll (hP : M.PresentsBy K s) {j : ℤ} {e : Fin M.c}
    (he : ((e : ℕ) : ℤ) = j % M.c) (hup : M.up e = true) {x : ℝ}
    (hx : x ∈ Ioo (unroll s j) (unroll s (j + 1))) : 0 < deriv (K.height 0) x := by
  obtain ⟨s₁, h₁, ha, hb⟩ := hP.exists_presentsBy_unroll he
  rw [← ha, ← hb] at hx
  exact h₁.deriv_height_pos hup hx

/-- On the arc number `j` of a descending edge the derivative of the height is negative. -/
theorem deriv_height_neg_unroll (hP : M.PresentsBy K s) {j : ℤ} {e : Fin M.c}
    (he : ((e : ℕ) : ℤ) = j % M.c) (hup : M.up e = false) {x : ℝ}
    (hx : x ∈ Ioo (unroll s j) (unroll s (j + 1))) : deriv (K.height 0) x < 0 := by
  obtain ⟨s₁, h₁, ha, hb⟩ := hP.exists_presentsBy_unroll he
  rw [← ha, ← hb] at hx
  exact h₁.deriv_height_neg hup hx

/-- On the closed arc number `j` of an ascending edge the height is strictly increasing. -/
theorem strictMonoOn_height_unroll (hP : M.PresentsBy K s) {j : ℤ} {e : Fin M.c}
    (he : ((e : ℕ) : ℤ) = j % M.c) (hup : M.up e = true) :
    StrictMonoOn (K.height 0) (Icc (unroll s j) (unroll s (j + 1))) := by
  obtain ⟨s₁, h₁, ha, hb⟩ := hP.exists_presentsBy_unroll he
  rw [← ha, ← hb]
  exact h₁.strictMonoOn_height hup

/-- On the closed arc number `j` of a descending edge the height is strictly decreasing. -/
theorem strictAntiOn_height_unroll (hP : M.PresentsBy K s) {j : ℤ} {e : Fin M.c}
    (he : ((e : ℕ) : ℤ) = j % M.c) (hup : M.up e = false) :
    StrictAntiOn (K.height 0) (Icc (unroll s j) (unroll s (j + 1))) := by
  obtain ⟨s₁, h₁, ha, hb⟩ := hP.exists_presentsBy_unroll he
  rw [← ha, ← hb]
  exact h₁.strictAntiOn_height hup

/-- The height maps the closed arc number `j` one to one onto the closed interval of heights of
its edge. -/
theorem bijOn_height_unroll (hP : M.PresentsBy K s) {j : ℤ} {e : Fin M.c}
    (he : ((e : ℕ) : ℤ) = j % M.c) :
    BijOn (K.height 0) (Icc (unroll s j) (unroll s (j + 1))) (Icc (M.lo e) (M.hi e)) := by
  obtain ⟨s₁, h₁, ha, hb⟩ := hP.exists_presentsBy_unroll he
  rw [← ha, ← hb]
  have hab : s₁ e.castSucc ≤ s₁ e.succ := (h₁.strictMono Fin.castSucc_lt_succ).le
  have hA : s₁ e.castSucc ∈ Icc (s₁ e.castSucc) (s₁ e.succ) := left_mem_Icc.2 hab
  have hB : s₁ e.succ ∈ Icc (s₁ e.castSucc) (s₁ e.succ) := right_mem_Icc.2 hab
  refine ⟨fun x hx => ?_, ?_, fun y hy => ?_⟩
  · rw [h₁.lo e, h₁.hi e]
    cases hup : M.up e
    · have hanti := (h₁.strictAntiOn_height hup).antitoneOn
      exact ⟨(min_le_right _ _).trans (hanti hx hB hx.2),
        (hanti hA hx hx.1).trans (le_max_left _ _)⟩
    · have hmono := (h₁.strictMonoOn_height hup).monotoneOn
      exact ⟨(min_le_left _ _).trans (hmono hA hx hx.1),
        (hmono hx hB hx.2).trans (le_max_right _ _)⟩
  · cases hup : M.up e
    · exact (h₁.strictAntiOn_height hup).injOn
    · exact (h₁.strictMonoOn_height hup).injOn
  · rw [h₁.lo e, h₁.hi e] at hy
    have hc : ContinuousOn (K.height 0) (uIcc (s₁ e.castSucc) (s₁ e.succ)) :=
      (K.contDiff_height 0).continuous.continuousOn
    have h := intermediate_value_uIcc hc (show y ∈ uIcc _ _ from hy)
    rwa [uIcc_of_le hab] at h

/-- The height at the critical parameter number `j + 1` is the level of the critical point at
the end of the edge `j mod c`. -/
theorem height_unroll_succ (hP : M.PresentsBy K s) {j : ℤ} {e : Fin M.c}
    (he : ((e : ℕ) : ℤ) = j % M.c) : K.height 0 (unroll s (j + 1)) = M.tipLevel e := by
  obtain ⟨s₁, h₁, -, hb⟩ := hP.exists_presentsBy_unroll he
  rw [← hb, h₁.tipLevel_eq e]

/-- Two knots presented by one picture have the same height at their critical parameters of the
same number. -/
theorem height_unroll_eq {K' : Knot3} {s' : Fin (M.c + 1) → ℝ} (hP : M.PresentsBy K s)
    (hP' : M.PresentsBy K' s') (j : ℤ) :
    K.height 0 (unroll s j) = K'.height 0 (unroll s' j) := by
  obtain ⟨e, he⟩ := exists_edge_eq_emod hP.c_ne_zero (j - 1)
  have h1 := hP.height_unroll_succ he
  have h2 := hP'.height_unroll_succ he
  rw [sub_add_cancel] at h1 h2
  rw [h1, h2]

/-- The height has a critical point at each of the critical parameters over all periods. -/
theorem deriv_height_unroll (hP : M.PresentsBy K s) (j : ℤ) :
    deriv (K.height 0) (unroll s j) = 0 := by
  obtain ⟨e, he⟩ := exists_edge_eq_emod hP.c_ne_zero j
  obtain ⟨s₁, h₁, ha, -⟩ := hP.exists_presentsBy_unroll he
  rw [← ha]
  exact h₁.deriv_height_castSucc e

/-- The position of the edge `j mod c` at the height of a point of the arc number `j` is the
complex coordinate of the point. -/
theorem pos_unroll (hP : M.PresentsBy K s) {j : ℤ} {e : Fin M.c}
    (he : ((e : ℕ) : ℤ) = j % M.c) {x : ℝ} (hx : x ∈ Ioo (unroll s j) (unroll s (j + 1))) :
    M.pos e (K.height 0 x) = integral.planar K 0 x := by
  obtain ⟨s₁, h₁, ha, hb⟩ := hP.exists_presentsBy_unroll he
  rw [← ha, ← hb] at hx
  exact h₁.pos e x hx

/-- Points of the closed arcs number `j` of two knots presented by one picture lie in the order
of the points of the same heights. -/
theorem lt_of_height_eq_unroll {K' : Knot3} {s' : Fin (M.c + 1) → ℝ} (hP : M.PresentsBy K s)
    (hP' : M.PresentsBy K' s') {j : ℤ} {t₁ t₂ x₁ x₂ : ℝ}
    (ht₁ : t₁ ∈ Icc (unroll s' j) (unroll s' (j + 1)))
    (ht₂ : t₂ ∈ Icc (unroll s' j) (unroll s' (j + 1)))
    (hx₁ : x₁ ∈ Icc (unroll s j) (unroll s (j + 1)))
    (hx₂ : x₂ ∈ Icc (unroll s j) (unroll s (j + 1)))
    (h₁ : K.height 0 x₁ = K'.height 0 t₁) (h₂ : K.height 0 x₂ = K'.height 0 t₂)
    (ht : t₁ < t₂) : x₁ < x₂ := by
  obtain ⟨e, he⟩ := exists_edge_eq_emod hP.c_ne_zero j
  cases hup : M.up e
  · have h := hP'.strictAntiOn_height_unroll he hup ht₁ ht₂ ht
    rw [← h₁, ← h₂] at h
    exact ((hP.strictAntiOn_height_unroll he hup).lt_iff_gt hx₂ hx₁).1 h
  · have h := hP'.strictMonoOn_height_unroll he hup ht₁ ht₂ ht
    rw [← h₁, ← h₂] at h
    exact ((hP.strictMonoOn_height_unroll he hup).lt_iff_lt hx₁ hx₂).1 h

/-- At the critical parameter number `j` of a Morse knot presented by a picture, either the edge
before it is ascending, the edge after it is descending and the second derivative of the height
is negative, or the edge before it is descending, the edge after it is ascending and the second
derivative is positive. -/
theorem fold_unroll (hP : M.PresentsBy K s) (hK : K.IsMorse) {j : ℤ} {e₁ e₂ : Fin M.c}
    (he₁ : ((e₁ : ℕ) : ℤ) = (j - 1) % M.c) (he₂ : ((e₂ : ℕ) : ℤ) = j % M.c) :
    (M.up e₁ = true ∧ M.up e₂ = false ∧ deriv (deriv (K.height 0)) (unroll s j) < 0) ∨
      (M.up e₁ = false ∧ M.up e₂ = true ∧ 0 < deriv (deriv (K.height 0)) (unroll s j)) := by
  have hmono := strictMono_unroll hP.strictMono hP.last hP.c_ne_zero
  have hlt1 : unroll s (j - 1) < unroll s j := hmono (by omega)
  have hlt2 : unroll s j < unroll s (j + 1) := hmono (by omega)
  have hj : j - 1 + 1 = j := sub_add_cancel j 1
  have hcrit := hP.deriv_height_unroll j
  have h2 := hK 0 _ hcrit
  have hh : ContDiff ℝ 2 (K.height 0) := (K.contDiff_height 0).of_le (by norm_cast)
  have hnhds : Ioo (unroll s (j - 1)) (unroll s (j + 1)) ∈ nhds (unroll s j) :=
    Ioo_mem_nhds hlt1 hlt2
  have hmem : unroll s j ∈ Icc (unroll s j) (unroll s (j + 1)) := left_mem_Icc.2 hlt2.le
  have hmem' : unroll s j ∈ Icc (unroll s (j - 1)) (unroll s (j - 1 + 1)) := by
    rw [hj]
    exact right_mem_Icc.2 hlt1.le
  cases h₁ : M.up e₁ <;> cases h₂ : M.up e₂
  · exfalso
    have hmax : IsLocalMax (deriv (K.height 0)) (unroll s j) := by
      filter_upwards [hnhds] with x hx
      rw [hcrit]
      rcases lt_trichotomy x (unroll s j) with h | h | h
      · exact (hP.deriv_height_neg_unroll he₁ h₁ (by rw [hj]; exact ⟨hx.1, h⟩)).le
      · rw [h, hcrit]
      · exact (hP.deriv_height_neg_unroll he₂ h₂ ⟨h, hx.2⟩).le
    exact h2 hmax.deriv_eq_zero
  · refine Or.inr ⟨rfl, rfl, ?_⟩
    have hmin : IsLocalMin (K.height 0) (unroll s j) := by
      filter_upwards [hnhds] with x hx
      rcases le_total x (unroll s j) with h | h
      · exact (hP.strictAntiOn_height_unroll he₁ h₁).antitoneOn
          (by rw [hj]; exact ⟨hx.1.le, h⟩) hmem' h
      · exact (hP.strictMonoOn_height_unroll he₂ h₂).monotoneOn hmem ⟨h, hx.2.le⟩ h
    exact ((NondegenerateCritical.isLocalMin_iff hh (hK 0) _).1 hmin).2
  · refine Or.inl ⟨rfl, rfl, ?_⟩
    have hmax : IsLocalMax (K.height 0) (unroll s j) := by
      filter_upwards [hnhds] with x hx
      rcases le_total x (unroll s j) with h | h
      · exact (hP.strictMonoOn_height_unroll he₁ h₁).monotoneOn
          (by rw [hj]; exact ⟨hx.1.le, h⟩) hmem' h
      · exact (hP.strictAntiOn_height_unroll he₂ h₂).antitoneOn hmem ⟨h, hx.2.le⟩ h
    exact ((NondegenerateCritical.isLocalMax_iff hh (hK 0) _).1 hmax).2
  · exfalso
    have hmin : IsLocalMin (deriv (K.height 0)) (unroll s j) := by
      filter_upwards [hnhds] with x hx
      rw [hcrit]
      rcases lt_trichotomy x (unroll s j) with h | h | h
      · exact (hP.deriv_height_pos_unroll he₁ h₁ (by rw [hj]; exact ⟨hx.1, h⟩)).le
      · rw [h, hcrit]
      · exact (hP.deriv_height_pos_unroll he₂ h₂ ⟨h, hx.2⟩).le
    exact h2 hmin.deriv_eq_zero

end Picture.PresentsBy

end Invariance

end Kontsevich

end
