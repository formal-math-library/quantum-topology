/-
The height of a knot on the arcs of the edges of a picture that presents it.
-/
import Canon.Lemmas.Kontsevich.Invariance.EdgePoint
import Canon.Lemmas.Knot.Morse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# The height on the arcs of the edges

A picture presents a Morse knot through parameters `s 0 < ⋯ < s c = s 0 + 2π` of the critical
points of the height. The open arc of the knot between two successive parameters contains no
critical point, so the height is strictly monotone on it, in the direction recorded by the
picture. Hence every height of an edge is the height of exactly one point of its arc, and the
regular levels of the knot are the heights of the edges that are not critical values.

## Main statements

* `Picture.PresentsBy.deriv_height_pos`, `Picture.PresentsBy.deriv_height_neg`: the sign of the
  derivative of the height on the open arc of an edge.
* `Picture.PresentsBy.alive_height`: the heights of the points of the open arc of an edge are
  heights of the edge.
* `Picture.PresentsBy.edgeParam_mem`, `Picture.PresentsBy.height_edgeParam`,
  `Picture.PresentsBy.edgeParam_height`: the point of an edge at a height is the point of its
  open arc with that height.
* `Picture.PresentsBy.exists_mem_Ioo_of_deriv_ne_zero`: a parameter that is not critical lies in
  the open arc of an edge, up to the period.
* `Picture.PresentsBy.isRegularLevel_iff`: the regular levels of the knot.
-/

open Set

noncomputable section

namespace Kontsevich

namespace Invariance

/-- The derivative of the height along a knot has period `2π`. -/
theorem periodic_deriv_height (K : Knot3) :
    Function.Periodic (deriv (K.height 0)) (2 * Real.pi) := by
  intro x
  have h : (fun y => K.height 0 (y + 2 * Real.pi)) = K.height 0 := funext (K.periodic_height 0)
  rw [← deriv_comp_add_const, h]

namespace Picture.PresentsBy

variable {K : Knot3} {M : Picture} {s : Fin (M.c + 1) → ℝ}

/-- The height has a critical point at each of the critical parameters. -/
theorem deriv_height_castSucc (hP : M.PresentsBy K s) (e : Fin M.c) :
    deriv (K.height 0) (s e.castSucc) = 0 :=
  (hP.crit _).2 ⟨e, 0, by simp⟩

/-- The open arc of an edge contains no critical parameter of the height. -/
theorem deriv_height_ne_zero (hP : M.PresentsBy K s) {e : Fin M.c} {x : ℝ}
    (hx : x ∈ Ioo (s e.castSucc) (s e.succ)) : deriv (K.height 0) x ≠ 0 := by
  intro h0
  obtain ⟨e', k, hk⟩ := (hP.crit x).1 h0
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := Real.two_pi_pos.le
  have h1 : s 0 ≤ s e.castSucc := hP.strictMono.monotone (Fin.zero_le _)
  have h2 : s e.succ ≤ s 0 + 2 * Real.pi := hP.last ▸ hP.strictMono.monotone (Fin.le_last _)
  have h3 : s 0 ≤ s e'.castSucc := hP.strictMono.monotone (Fin.zero_le _)
  have h4 : s e'.castSucc < s 0 + 2 * Real.pi :=
    hP.last ▸ hP.strictMono (Fin.castSucc_lt_last e')
  -- the two parameters lie in one period
  have hk0 : k = 0 := by
    have hlo : (-1 : ℝ) < k := by
      by_contra hcon
      have := mul_le_mul_of_nonneg_right (not_lt.1 hcon) hpi
      linarith [hx.1]
    have hhi : (k : ℝ) < 1 := by
      by_contra hcon
      have := mul_le_mul_of_nonneg_right (not_lt.1 hcon) hpi
      linarith [hx.2]
    have hlo' : (-1 : ℤ) < k := by exact_mod_cast hlo
    have hhi' : k < 1 := by exact_mod_cast hhi
    omega
  rw [hk0, Int.cast_zero, zero_mul, add_zero] at hk
  rw [hk] at hx
  have h5 : e.castSucc < e'.castSucc := hP.strictMono.lt_iff_lt.1 hx.1
  have h6 : e'.castSucc < e.succ := hP.strictMono.lt_iff_lt.1 hx.2
  rw [Fin.lt_def] at h5 h6
  simp only [Fin.val_castSucc, Fin.val_succ] at h5 h6
  omega

/-- The derivative of the height has one sign on the open arc of an edge. -/
theorem deriv_height_pos_or_neg (hP : M.PresentsBy K s) (e : Fin M.c) :
    (∀ x ∈ Ioo (s e.castSucc) (s e.succ), 0 < deriv (K.height 0) x) ∨
      ∀ x ∈ Ioo (s e.castSucc) (s e.succ), deriv (K.height 0) x < 0 := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨h1, h2⟩ := hcon
  simp only [not_forall, not_lt] at h1 h2
  obtain ⟨x₁, hx₁, hd₁⟩ := h1
  obtain ⟨x₂, hx₂, hd₂⟩ := h2
  have hc : Continuous (deriv (K.height 0)) := (K.contDiff_height 0).continuous_deriv (by simp)
  have hmem : (0 : ℝ) ∈ uIcc (deriv (K.height 0) x₁) (deriv (K.height 0) x₂) :=
    mem_uIcc.2 (Or.inl ⟨hd₁, hd₂⟩)
  obtain ⟨y, hy, hy0⟩ := intermediate_value_uIcc hc.continuousOn hmem
  exact hP.deriv_height_ne_zero (ordConnected_Ioo.uIcc_subset hx₁ hx₂ hy) hy0

/-- On the open arc of an ascending edge the height increases. -/
theorem deriv_height_pos (hP : M.PresentsBy K s) {e : Fin M.c} (he : M.up e = true) {x : ℝ}
    (hx : x ∈ Ioo (s e.castSucc) (s e.succ)) : 0 < deriv (K.height 0) x := by
  rcases hP.deriv_height_pos_or_neg e with h | h
  · exact h x hx
  · exfalso
    have hab : s e.castSucc < s e.succ := hP.strictMono Fin.castSucc_lt_succ
    have hanti : StrictAntiOn (K.height 0) (Icc (s e.castSucc) (s e.succ)) :=
      strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (K.contDiff_height 0).continuous.continuousOn
        fun y hy => h y (by rwa [interior_Icc] at hy)
    exact lt_asymm ((hP.up e).1 he)
      (hanti (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab)

/-- On the open arc of a descending edge the height decreases. -/
theorem deriv_height_neg (hP : M.PresentsBy K s) {e : Fin M.c} (he : M.up e = false) {x : ℝ}
    (hx : x ∈ Ioo (s e.castSucc) (s e.succ)) : deriv (K.height 0) x < 0 := by
  rcases hP.deriv_height_pos_or_neg e with h | h
  · exfalso
    have hab : s e.castSucc < s e.succ := hP.strictMono Fin.castSucc_lt_succ
    have hmono : StrictMonoOn (K.height 0) (Icc (s e.castSucc) (s e.succ)) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (K.contDiff_height 0).continuous.continuousOn
        fun y hy => h y (by rwa [interior_Icc] at hy)
    have hup := (hP.up e).2 (hmono (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab)
    rw [he] at hup
    exact Bool.false_ne_true hup
  · exact h x hx

/-- On the closed arc of an ascending edge the height is strictly increasing. -/
theorem strictMonoOn_height (hP : M.PresentsBy K s) {e : Fin M.c} (he : M.up e = true) :
    StrictMonoOn (K.height 0) (Icc (s e.castSucc) (s e.succ)) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _) (K.contDiff_height 0).continuous.continuousOn
    fun _ hy => hP.deriv_height_pos he (by rwa [interior_Icc] at hy)

/-- On the closed arc of a descending edge the height is strictly decreasing. -/
theorem strictAntiOn_height (hP : M.PresentsBy K s) {e : Fin M.c} (he : M.up e = false) :
    StrictAntiOn (K.height 0) (Icc (s e.castSucc) (s e.succ)) :=
  strictAntiOn_of_deriv_neg (convex_Icc _ _) (K.contDiff_height 0).continuous.continuousOn
    fun _ hy => hP.deriv_height_neg he (by rwa [interior_Icc] at hy)

/-- Different points of the open arc of an edge have different heights. -/
theorem injOn_height (hP : M.PresentsBy K s) (e : Fin M.c) :
    InjOn (K.height 0) (Ioo (s e.castSucc) (s e.succ)) := by
  cases he : M.up e
  · exact ((hP.strictAntiOn_height he).mono Ioo_subset_Icc_self).injOn
  · exact ((hP.strictMonoOn_height he).mono Ioo_subset_Icc_self).injOn

/-- The height of a point of the open arc of an edge is a height of the edge. -/
theorem alive_height (hP : M.PresentsBy K s) {e : Fin M.c} {x : ℝ}
    (hx : x ∈ Ioo (s e.castSucc) (s e.succ)) : M.Alive e (K.height 0 x) := by
  have hab : s e.castSucc < s e.succ := hP.strictMono Fin.castSucc_lt_succ
  have ha : s e.castSucc ∈ Icc (s e.castSucc) (s e.succ) := left_mem_Icc.2 hab.le
  have hb : s e.succ ∈ Icc (s e.castSucc) (s e.succ) := right_mem_Icc.2 hab.le
  have hxI : x ∈ Icc (s e.castSucc) (s e.succ) := Ioo_subset_Icc_self hx
  unfold Picture.Alive
  rw [hP.lo e, hP.hi e]
  cases he : M.up e
  · have hanti := hP.strictAntiOn_height he
    exact ⟨min_lt_of_right_lt (hanti hxI hb hx.2), lt_max_of_lt_left (hanti ha hxI hx.1)⟩
  · have hmono := hP.strictMonoOn_height he
    exact ⟨min_lt_of_left_lt (hmono ha hxI hx.1), lt_max_of_lt_right (hmono hxI hb hx.2)⟩

/-- At a height of an edge there is a point of the open arc of the edge. -/
theorem exists_mem_Ioo_height_eq (hP : M.PresentsBy K s) {e : Fin M.c} {t : ℝ}
    (ht : M.Alive e t) : ∃ x ∈ Ioo (s e.castSucc) (s e.succ), K.height 0 x = t := by
  have hab : s e.castSucc ≤ s e.succ := (hP.strictMono Fin.castSucc_lt_succ).le
  have hc : ContinuousOn (K.height 0) (Icc (s e.castSucc) (s e.succ)) :=
    (K.contDiff_height 0).continuous.continuousOn
  obtain ⟨h1, h2⟩ := ht
  rw [hP.lo e] at h1
  rw [hP.hi e] at h2
  rcases le_total (K.height 0 (s e.castSucc)) (K.height 0 (s e.succ)) with hle | hle
  · rw [min_eq_left hle] at h1
    rw [max_eq_right hle] at h2
    exact intermediate_value_Ioo hab hc ⟨h1, h2⟩
  · rw [min_eq_right hle] at h1
    rw [max_eq_left hle] at h2
    exact intermediate_value_Ioo' hab hc ⟨h1, h2⟩

/-- At a height of an edge, the parameter of the point of the edge lies in the open arc. -/
theorem edgeParam_mem (hP : M.PresentsBy K s) {e : Fin M.c} {t : ℝ} (ht : M.Alive e t) :
    edgeParam K s e t ∈ Ioo (s e.castSucc) (s e.succ) :=
  Function.invFunOn_mem (hP.exists_mem_Ioo_height_eq ht)

/-- At a height of an edge, the point of the edge has that height. -/
theorem height_edgeParam (hP : M.PresentsBy K s) {e : Fin M.c} {t : ℝ} (ht : M.Alive e t) :
    K.height 0 (edgeParam K s e t) = t :=
  Function.invFunOn_eq (hP.exists_mem_Ioo_height_eq ht)

/-- A point of the open arc of an edge is the point of the edge at its height. -/
theorem edgeParam_height (hP : M.PresentsBy K s) {e : Fin M.c} {x : ℝ}
    (hx : x ∈ Ioo (s e.castSucc) (s e.succ)) : edgeParam K s e (K.height 0 x) = x :=
  (hP.injOn_height e).leftInvOn_invFunOn hx

/-- Every parameter that is not critical lies, up to the period, in the open arc of an edge. -/
theorem exists_mem_Ioo_of_deriv_ne_zero (hP : M.PresentsBy K s) {x : ℝ}
    (hx : deriv (K.height 0) x ≠ 0) :
    ∃ (e : Fin M.c) (k : ℤ), x + k * (2 * Real.pi) ∈ Ioo (s e.castSucc) (s e.succ) := by
  -- the parameter in the period that begins at the first critical parameter
  have hyk : toIcoMod Real.two_pi_pos (s 0) x =
      x + ((-toIcoDiv Real.two_pi_pos (s 0) x : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [toIcoMod, zsmul_eq_mul, Int.cast_neg]
    ring
  have hyI := toIcoMod_mem_Ico Real.two_pi_pos (s 0) x
  have hdy : deriv (K.height 0) (toIcoMod Real.two_pi_pos (s 0) x) ≠ 0 := by
    rw [hyk, (periodic_deriv_height K).int_mul]
    exact hx
  -- the last critical parameter that is not after it
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun j => s j ≤ toIcoMod Real.two_pi_pos (s 0) x) id
    ⟨0, Finset.mem_filter.2 ⟨Finset.mem_univ _, hyI.1⟩⟩
  have hjy := (Finset.mem_filter.1 hj).2
  have hjlast : j ≠ Fin.last M.c := by
    rintro rfl
    rw [hP.last] at hjy
    exact absurd hyI.2 (not_lt.2 hjy)
  obtain ⟨e, rfl⟩ : ∃ e : Fin M.c, e.castSucc = j :=
    ⟨j.castPred hjlast, Fin.castSucc_castPred j hjlast⟩
  refine ⟨e, -toIcoDiv Real.two_pi_pos (s 0) x, ?_⟩
  rw [← hyk]
  constructor
  · refine lt_of_le_of_ne hjy fun heq => hdy ?_
    rw [← heq]
    exact hP.deriv_height_castSucc e
  · by_contra hcon
    have hle : e.succ ≤ e.castSucc :=
      hmax e.succ (Finset.mem_filter.2 ⟨Finset.mem_univ _, not_lt.1 hcon⟩)
    exact absurd Fin.castSucc_lt_succ (not_lt.2 hle)

/-- The regular levels of the knot are the heights of the edges that are not critical values. -/
theorem isRegularLevel_iff (hP : M.PresentsBy K s) (t : ℝ) :
    integral.IsRegularLevel K t ↔
      (∃ e, M.Alive e t) ∧ ∀ e : Fin M.c, K.height 0 (s e.castSucc) ≠ t := by
  constructor
  · rintro ⟨⟨p, q, hp, hq⟩, hreg⟩
    have hp0 : p.1 = 0 := Subsingleton.elim _ _
    have hq0 : q.1 = 0 := Subsingleton.elim _ _
    rw [hp0] at hp
    rw [hq0] at hq
    refine ⟨?_, fun e he => hreg 0 _ he (hP.deriv_height_castSucc e)⟩
    -- a point of the knot at the height `t`
    have hmem : t ∈ uIcc (K.height 0 p.2) (K.height 0 q.2) :=
      mem_uIcc.2 (Or.inl ⟨hp.le, hq.le⟩)
    obtain ⟨x, -, hxt⟩ :=
      intermediate_value_uIcc (K.contDiff_height 0).continuous.continuousOn hmem
    obtain ⟨e, k, hk⟩ := hP.exists_mem_Ioo_of_deriv_ne_zero (hreg 0 x hxt)
    have halive := hP.alive_height hk
    rw [(K.periodic_height 0).int_mul k x, hxt] at halive
    exact ⟨e, halive⟩
  · rintro ⟨⟨e, he1, he2⟩, hne⟩
    rw [hP.lo e] at he1
    rw [hP.hi e] at he2
    constructor
    · rcases min_lt_iff.1 he1 with h1 | h1 <;> rcases lt_max_iff.1 he2 with h2 | h2
      · exact ⟨(0, s e.castSucc), (0, s e.castSucc), h1, h2⟩
      · exact ⟨(0, s e.castSucc), (0, s e.succ), h1, h2⟩
      · exact ⟨(0, s e.succ), (0, s e.castSucc), h1, h2⟩
      · exact ⟨(0, s e.succ), (0, s e.succ), h1, h2⟩
    · intro i x hx h0
      obtain rfl : i = 0 := Subsingleton.elim _ _
      obtain ⟨e', k, hk⟩ := (hP.crit x).1 h0
      apply hne e'
      rw [← hx, hk, (K.periodic_height 0).int_mul k]

end Picture.PresentsBy

end Invariance

end Kontsevich

end
