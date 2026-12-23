/-
The slopes of the fillings with a property form an interval.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.FloerProperty
import Canon.Lemmas.FurtherProofs.GraphManifold.GluingSlopes

/-!
# Intervals of slopes

The fillings of a tree of pieces along which a property fails are given by directions that form a
convex cone.  Then the slopes of the other fillings form an interval on the circle of slopes, and
this is a single slope if one of its slopes is isolated.

## Main results

* `GraphManifold.fillingSlopes_subset_or_disjoint`: two slopes without the property.
* `GraphManifold.eq_singleton_of_notMem_closure`: an isolated slope.
-/

open Filter Set Topology
open scoped OnePoint

namespace FurtherProofs.GraphManifold

variable {P : ClosedCode → Prop} {c : Code} {Q : (Fin 2 → ℤ) → Prop}

/-- The slopes of the fillings with `P` lie between two given other slopes, or none does. -/
theorem fillingSlopes_subset_or_disjoint
    (hP : ∀ B : Gluing, P ⟨c, B, .solid⟩ ↔ ¬ Q (B.1.col 0) ∧ ¬ Q (-B.1.col 0))
    (hQ : ∀ (u v w : Fin 2 → ℤ) (k a b : ℤ), Q u → Q v → 0 < k → 0 ≤ a → 0 ≤ b →
      k • w = a • u + b • v → w ≠ 0 → Q w) {q r : ℚ}
    (hq : ((q : ℝ) : OnePoint ℝ) ∉ fillingSlopes P c)
    (hr : ((r : ℝ) : OnePoint ℝ) ∉ fillingSlopes P c) :
    fillingSlopes P c ⊆ (fun x : ℝ => (x : OnePoint ℝ)) '' Ioo (q : ℝ) r ∨
      Disjoint (fillingSlopes P c) ((fun x : ℝ => (x : OnePoint ℝ)) '' Ioo (q : ℝ) r) := by
  rcases le_or_gt (r : ℝ) q with hqr | hqr
  · exact .inr (by simp [Ioo_eq_empty_of_le hqr])
  have key : ∀ {q : ℚ}, ((q : ℝ) : OnePoint ℝ) ∉ fillingSlopes P c →
      ∃ u : Fin 2 → ℤ, 0 < u 0 ∧ (u 0 * q + u 1 : ℝ) = 0 ∧ (Q u ∨ Q (-u)) := by
    intro q hq
    obtain ⟨B, hB⟩ := Gluing.exists_smul_eq_zero q
    have h : Q (B.1.col 0) ∨ Q (-B.1.col 0) := by
      by_contra! h
      exact hq ⟨B, hB, (hP B).2 h⟩
    have hB' := Gluing.smul_coe_eq_zero_iff.1 hB
    rcases (Gluing.apply_ne_zero hB).lt_or_gt with h0 | h0
    · refine ⟨-B.1.col 0, by simpa using h0, ?_, by rw [neg_neg]; exact h.symm⟩
      simp only [Pi.neg_apply, Matrix.col_apply, Int.cast_neg]
      linarith
    · exact ⟨B.1.col 0, h0, hB', h⟩
  have unit : ∀ {u : Fin 2 → ℤ}, Q u ∨ Q (-u) → ∃ e : ℤˣ, Q ((e : ℤ) • u) := fun h =>
    h.elim (fun h => ⟨1, by simpa using h⟩) fun h => ⟨-1, by simpa using h⟩
  obtain ⟨u, hu, hu', hQu⟩ := key hq
  obtain ⟨v, hv, hv', hQv⟩ := key hr
  obtain ⟨d, hd⟩ := unit hQu
  obtain ⟨e, he⟩ := unit hQv
  have hu0 : (0 : ℝ) < u 0 := Int.cast_pos.2 hu
  have hv0 : (0 : ℝ) < v 0 := Int.cast_pos.2 hv
  have hD : 0 < u 1 * v 0 - u 0 * v 1 := by
    have h : (0 : ℝ) < u 0 * v 0 * (r - q) := mul_pos (mul_pos hu0 hv0) (sub_pos.2 hqr)
    have h' : (u 1 * v 0 - u 0 * v 1 : ℝ) = u 0 * v 0 * (r - q) := by
      linear_combination v 0 * hu' - u 0 * hv'
    exact_mod_cast h'.symm ▸ h
  -- the signs of the coordinates of the meridian in the basis `u`, `v`
  have hsign : ∀ B : Gluing, P ⟨c, B, .solid⟩ →
      (d * e : ℤ) * ((v 0 * B.1 1 0 - v 1 * B.1 0 0) * (u 1 * B.1 0 0 - u 0 * B.1 1 0)) < 0 := by
    intro B hB
    have hB' := (hP B).1 hB
    have h0 : B.1.col 0 ≠ 0 := fun h => by
      have h0 : B.1 0 0 = 0 := congrFun h 0
      have h1 : B.1 1 0 = 0 := congrFun h 1
      simpa [h0, h1] using B.det_eq
    have hdd := Int.units_coe_mul_self d
    have hee := Int.units_coe_mul_self e
    by_contra! h
    have h' : 0 ≤ (d * (v 0 * B.1 1 0 - v 1 * B.1 0 0)) * (e * (u 1 * B.1 0 0 - u 0 * B.1 1 0)) :=
      h.trans_eq (by ring)
    rcases mul_nonneg_iff.1 h' with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · refine hB'.1 (hQ _ _ _ _ _ _ hd he hD ha hb ?_ h0)
      ext i
      fin_cases i <;> simp
      · linear_combination -(v 0 * B.1 1 0 - v 1 * B.1 0 0) * u 0 * hdd -
          (u 1 * B.1 0 0 - u 0 * B.1 1 0) * v 0 * hee
      · linear_combination -(v 0 * B.1 1 0 - v 1 * B.1 0 0) * u 1 * hdd -
          (u 1 * B.1 0 0 - u 0 * B.1 1 0) * v 1 * hee
    · refine hB'.2 (hQ _ _ _ _ _ _ hd he hD (neg_nonneg.2 ha) (neg_nonneg.2 hb) ?_
        (neg_ne_zero.2 h0))
      ext i
      fin_cases i <;> simp
      · linear_combination (v 0 * B.1 1 0 - v 1 * B.1 0 0) * u 0 * hdd +
          (u 1 * B.1 0 0 - u 0 * B.1 1 0) * v 0 * hee
      · linear_combination (v 0 * B.1 1 0 - v 1 * B.1 0 0) * u 1 * hdd +
          (u 1 * B.1 0 0 - u 0 * B.1 1 0) * v 1 * hee
  have hprod : ∀ {x : ℝ} {B : Gluing}, B.toGL • (x : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ) →
      ((v 0 * B.1 1 0 - v 1 * B.1 0 0) * (u 1 * B.1 0 0 - u 0 * B.1 1 0) : ℝ) =
        u 0 * v 0 * B.1 0 0 ^ 2 * ((r - x) * (x - q)) := fun {x} {B} hB => by
    have h := Gluing.smul_coe_eq_zero_iff.1 hB
    have h1 : (v 0 * B.1 1 0 - v 1 * B.1 0 0 : ℝ) = v 0 * (B.1 0 0 * (r - x)) := by
      linear_combination v 0 * h - B.1 0 0 * hv'
    have h2 : (u 1 * B.1 0 0 - u 0 * B.1 1 0 : ℝ) = u 0 * (B.1 0 0 * (x - q)) := by
      linear_combination B.1 0 0 * hu' - u 0 * h
    rw [h1, h2]
    ring
  have hmul : ∀ x : ℝ, x ∈ Ioo (q : ℝ) r ↔ 0 < (r - x) * (x - q) := fun x => by
    constructor
    · exact fun h => mul_pos (sub_pos.2 h.2) (sub_pos.2 h.1)
    · intro h
      constructor <;> nlinarith
  have hcoef : ∀ B : Gluing, (0 : ℝ) ≤ u 0 * v 0 * B.1 0 0 ^ 2 := fun B =>
    mul_nonneg (mul_pos hu0 hv0).le (sq_nonneg _)
  rcases Int.units_eq_one_or (d * e) with hde | hde
  · refine .inr (disjoint_left.2 ?_)
    rintro _ ⟨B, hB, hPB⟩ ⟨x, hx, rfl⟩
    have h := hsign B hPB
    rw [← Units.val_mul, hde, Units.val_one, one_mul] at h
    have h' : ((v 0 * B.1 1 0 - v 1 * B.1 0 0) * (u 1 * B.1 0 0 - u 0 * B.1 1 0) : ℝ) < 0 :=
      mod_cast h
    rw [hprod hB] at h'
    exact h'.not_ge (mul_nonneg (hcoef B) ((hmul x).1 hx).le)
  · refine .inl ?_
    rintro y ⟨B, hB, hPB⟩
    have h := hsign B hPB
    rw [← Units.val_mul, hde, Units.val_neg, Units.val_one, neg_one_mul, neg_lt_zero] at h
    induction y using OnePoint.rec with
    | infty =>
      rw [Gluing.smul_infty_eq_zero_iff.1 hB] at h
      nlinarith [mul_pos hu hv, sq_nonneg (B.1 1 0)]
    | coe x =>
      have h' : (0 : ℝ) < (v 0 * B.1 1 0 - v 1 * B.1 0 0) * (u 1 * B.1 0 0 - u 0 * B.1 1 0) :=
        mod_cast h
      rw [hprod hB] at h'
      exact ⟨x, (hmul x).2 (pos_of_mul_pos_right h' (hcoef B)), rfl⟩

/-- A set of slopes that lies between any two other rational slopes, if it has a slope there, is a
point if it has an isolated point. -/
theorem eq_singleton_of_notMem_closure {F : Set (OnePoint ℝ)}
    (h : ∀ q r : ℚ, ((q : ℝ) : OnePoint ℝ) ∉ F → ((r : ℝ) : OnePoint ℝ) ∉ F →
      F ⊆ (fun x : ℝ => (x : OnePoint ℝ)) '' Ioo (q : ℝ) r ∨
        Disjoint F ((fun x : ℝ => (x : OnePoint ℝ)) '' Ioo (q : ℝ) r))
    {x : OnePoint ℝ} (hx : x ∈ F) (hx' : x ∉ closure (F \ {x})) : F = {x} := by
  rw [mem_closure_iff_frequently, not_frequently] at hx'
  replace hx' : ∀ᶠ y in 𝓝 x, y ∈ F → y = x :=
    hx'.mono fun y hy hyF => not_not.1 fun h => hy ⟨hyF, h⟩
  refine subset_antisymm (fun y hy => ?_) (singleton_subset_iff.2 hx)
  induction x using OnePoint.rec with
  | infty =>
    rw [OnePoint.nhds_infty_eq, eventually_sup, eventually_map, coclosedCompact_eq_cocompact,
      cocompact_eq_atBot_atTop, eventually_sup] at hx'
    obtain ⟨⟨a, ha⟩, b, hb⟩ := hx'.1.imp eventually_atBot.1 eventually_atTop.1
    obtain ⟨q, hq⟩ := exists_rat_lt a
    obtain ⟨r, hr⟩ := exists_rat_gt b
    rcases h q r (fun h => OnePoint.coe_ne_infty _ (ha q hq.le h))
      (fun h => OnePoint.coe_ne_infty _ (hb r hr.le h)) with h | h
    · obtain ⟨z, -, hz⟩ := h hx
      exact (OnePoint.coe_ne_infty z hz).elim
    · induction y using OnePoint.rec with
      | infty => rfl
      | coe y =>
        by_contra hy'
        refine disjoint_left.1 h hy ⟨y, ⟨?_, ?_⟩, rfl⟩
        · by_contra! h'
          exact hy' (ha y (h'.trans hq.le) hy)
        · by_contra! h'
          exact hy' (hb y (hr.le.trans h') hy)
  | coe x =>
    rw [OnePoint.nhds_coe_eq, eventually_map, Metric.eventually_nhds_iff_ball] at hx'
    obtain ⟨ε, hε, hx'⟩ := hx'
    rw [Real.ball_eq_Ioo] at hx'
    obtain ⟨q, hq, hqx⟩ := exists_rat_btwn (sub_lt_self x hε)
    obtain ⟨r, hxr, hr⟩ := exists_rat_btwn (lt_add_of_pos_right x hε)
    rcases h q r (fun h => hqx.ne (OnePoint.coe_eq_coe.1 (hx' q ⟨hq, by linarith⟩ h)))
      (fun h => hxr.ne' (OnePoint.coe_eq_coe.1 (hx' r ⟨by linarith, hr⟩ h))) with h | h
    · obtain ⟨z, hz, rfl⟩ := h hy
      exact hx' z ⟨hq.trans hz.1, hz.2.trans hr⟩ hy
    · exact (disjoint_left.1 h hx ⟨x, ⟨hqx, hxr⟩, rfl⟩).elim

end FurtherProofs.GraphManifold
