/-
The chords between a thin knot and a point of its axis.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Lines
import Canon.Lemmas.FurtherProofs.KnotContact.Point.Feet
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Naming

/-!
# A point on the axis of a thin knot

The distance of a thin knot from a point of its axis is critical at the slices, if it grows and
shrinks between them along each strand.  So each point of a strand at a slice is the end of one
chord from the point of the axis, and the beginning of one chord to it.

## Main definitions

* `KnotContact.Thin.AxisChord`: names for these chords.
* `KnotContact.Thin.IsAxisNaming`: the chords of a thin knot with these names.

## Main result

* `KnotContact.Thin.IsSliced.exists_isAxisNaming`: the chords have names, and they are
  nondegenerate.
-/

open Filter Set Braid Braid.ClosedBraid
open scoped Topology ContDiff RealInnerProductSpace

noncomputable section

namespace KnotContact.Thin

variable {n m : ℕ} {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}

/-- The derivative of half the squared distance from the origin. -/
theorem inner_point_deriv (h : IsConfLoop ρ r z) (ε : ℝ) (i : Fin n) (t : ℝ) :
    ⟪point r z ε i t, deriv (point r z ε i) t⟫ = ε * (deriv (r i) t +
      ε * (r i t * deriv (r i) t + z i t * deriv (z i) t)) := by
  rw [(hasDerivAt_point h ε i t).deriv, point, cyl, inner_vec]
  linear_combination ((1 + ε * r i t) * (ε * deriv (r i) t)) * Real.sin_sq_add_cos_sq t

/-- The critical points of the distance from the origin lie at the slices. -/
theorem IsSliced.eventually_slice_axis (hm : 0 < m) (h : IsSliced m ρ r z) {i : Fin n}
    (hi : IsWave m (r i)) : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ t,
      ⟪point r z ε i t, deriv (point r z ε i) t⟫ = 0 → Real.sin (2 * m * t) = 0 := by
  obtain ⟨C, hC, hC'⟩ := h.exists_isTame hm
  obtain ⟨D, hD, hD'⟩ := ((eventually_gt_atTop 0).and (eventually_abs_sin_le (m := m) (T := {0})
    isCompact_singleton (orderOf_pos ρ) (f := fun x => r i x.2) ((h.contDiff_r i).comp contDiff_snd)
      (fun _ _ t => show r i (t + orderOf ρ * (2 * Real.pi)) = r i t by
        rw [shift_nat_mul h.shift_r, pow_orderOf_eq_one, Equiv.Perm.one_apply])
        (fun _ _ => h.deriv_r i) fun _ _ => hi)).exists
  filter_upwards [Ioo_mem_nhdsGT (show 0 < 1 / (2 * C ^ 2 * D) by positivity)] with ε hε t ht
  by_contra h0
  rw [inner_point_deriv h.toIsConfLoop, mul_eq_zero, or_iff_right hε.1.ne', add_eq_zero_iff_eq_neg]
    at ht
  have h1 := hi.deriv_mul_neg t h0
  have h2 : 0 < |deriv (r i) t| := abs_pos.2 fun h2 => by simp [h2] at h1
  have h3 : |r i t * deriv (r i) t + z i t * deriv (z i) t| ≤
      2 * C ^ 2 * |Real.sin (2 * m * t)| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    linarith [mul_le_mul (hC'.abs_le i t).1 (hC'.abs_deriv_le i t).1 (abs_nonneg _) hC.le,
      mul_le_mul (hC'.abs_le i t).2 (hC'.abs_deriv_le i t).2 (abs_nonneg _) hC.le]
  have h4 := congrArg abs ht
  rw [abs_neg, abs_mul, abs_of_pos hε.1] at h4
  have h5 : |Real.sin (2 * m * t)| ≤ D * |deriv (r i) t| := hD' 0 rfl t
  linarith [mul_lt_mul_of_pos_right ((lt_div_iff₀ (by positivity)).1 hε.2) h2,
    mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left h5 (by positivity))) hε.1.le]

/-- The distance from the origin is a maximum or a minimum at a slice. -/
theorem IsSliced.eventually_footHessian (h : IsSliced m ρ r z) {i : Fin n} (hi : IsWave m (r i))
    {t : ℝ} (ht : Real.sin (2 * m * t) = 0) : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (K : SpaceKnot) (s : ℝ),
      IsAt r z ε K s i t → footHessian K 0 (K 0 s) * Real.cos (2 * m * t) < 0 := by
  have h1 := hi.deriv_deriv_mul_neg t ht
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 i.pos
  have h2 : Tendsto (fun ε : ℝ => ((1 + ε * r i t) * deriv (deriv (r i)) t +
      ε * (z i t * deriv (deriv (z i)) t)) * Real.cos (2 * m * t)) (𝓝 0)
      (𝓝 (deriv (deriv (r i)) t * Real.cos (2 * m * t))) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (h2.eventually_lt_const h1)]
    with ε (hε : 0 < ε) h3 K s hs
  have h4 : footHessian K 0 (K 0 s) = (n : ℝ) ^ 2 * ε * ((1 + ε * r i t) * deriv (deriv (r i)) t +
      ε * (z i t * deriv (deriv (z i)) t)) := by
    rw [footHessian, (deriv_parameter K s).1, (deriv_parameter K s).2, hs.deriv, hs.deriv_deriv,
      hs.apply, sub_zero, (hasDerivAt_point h.toIsConfLoop ε i t).deriv,
      deriv_deriv_point h.toIsConfLoop ε i (h.deriv_r i t ht), h.deriv_r i t ht, h.deriv_z i t ht,
      inner_smul_left, inner_smul_right, inner_smul_right, point, cyl, inner_vec, inner_vec]
    simp
    linear_combination (n : ℝ) ^ 2 * ((1 + ε * r i t) * (ε * deriv (deriv (r i)) t)) *
      Real.sin_sq_add_cos_sq t
  rw [h4, mul_assoc]
  exact mul_neg_of_pos_of_neg (by positivity) h3

/-- A slice, in the turn after the first wide one. -/
theorem exists_sliceAngle (hm : 0 < m) {t : ℝ}
    (ht : t ∈ Ico (Real.pi / (2 * m)) (Real.pi / (2 * m) + 2 * Real.pi))
    (h0 : Real.sin (2 * m * t) = 0) :
    ∃ s : ZMod (2 * m), t = narrowAngle s ∨ t = wideAngle s := by
  have : NeZero (2 * m) := ⟨by omega⟩
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 h0
  have ht' : t = k * (Real.pi / (2 * m)) := by
    field_simp
    linarith
  have h1 : (1 : ℝ) ≤ k := by
    rw [ht'] at ht
    exact le_of_mul_le_mul_right (by simpa using ht.1) (by positivity : 0 < Real.pi / (2 * m))
  have h2 : (k : ℝ) < 4 * m + 1 := by
    rw [ht'] at ht
    refine lt_of_mul_lt_mul_right (ht.2.trans_eq ?_) (by positivity : 0 ≤ Real.pi / (2 * m))
    field_simp
    ring
  obtain ⟨u, hu⟩ : ∃ u : ℕ, k = u + 1 := ⟨(k - 1).toNat, by
    have : (1 : ℤ) ≤ k := by exact_mod_cast h1
    omega⟩
  have h3 : u < 4 * m := by
    rw [hu] at h2
    push_cast at h2
    exact_mod_cast lt_of_add_lt_add_right h2
  have h4 (v : ℕ) (hv : v < 2 * m) : ZMod.val (v : ZMod (2 * m)) = v := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hv]
  rcases u.even_or_odd' with ⟨v, hv | hv⟩
  · refine ⟨v, .inl ?_⟩
    rw [narrowAngle, h4 v (by omega), ht', hu, hv]
    push_cast
    ring
  · refine ⟨v, .inr ?_⟩
    rw [wideAngle, h4 v (by omega), ht', hu, hv]
    push_cast
    ring

/-- Names for the chords between a thin knot and a point of its axis. -/
inductive AxisChord (n m : ℕ) where
  /-- The chord from the point to the strand `i` at the narrow slice `s`. -/
  | toNarrow (s : ZMod (2 * m)) (i : Fin n)
  /-- The same at the wide slice after it. -/
  | toWide (s : ZMod (2 * m)) (i : Fin n)
  /-- The chord to the point from the strand `i` at the narrow slice `s`. -/
  | fromNarrow (s : ZMod (2 * m)) (i : Fin n)
  /-- The same at the wide slice after it. -/
  | fromWide (s : ZMod (2 * m)) (i : Fin n)

namespace AxisChord

/-- The degree of a chord. -/
def degree : AxisChord n m → ℕ
  | toNarrow _ _ => 0
  | toWide _ _ | fromNarrow _ _ => 1
  | fromWide _ _ => 2

/-- The chord goes to the knot. -/
def IsTo : AxisChord n m → Prop
  | toNarrow _ _ | toWide _ _ => True
  | fromNarrow _ _ | fromWide _ _ => False

/-- The strand and the angle where the chord meets the knot, if `σ s i` is the strand with the
number `i` at the slices `s`. -/
def foot (σ : ZMod (2 * m) → Equiv.Perm (Fin n)) : AxisChord n m → Fin n × ℝ
  | toNarrow s i | fromNarrow s i => (σ s i, narrowAngle s)
  | toWide s i | fromWide s i => (σ s i, wideAngle s)

end AxisChord

/-- The chords between the thin knot `K` and the origin have the names `N`. -/
structure IsAxisNaming (r z : Fin n → ℝ → ℝ) (ε : ℝ) (σ : ZMod (2 * m) → Equiv.Perm (Fin n))
    {K : SpaceKnot} (N : AxisChord n m → LinkChord K 0) : Prop where
  injective : Function.Injective N
  surjective : ∀ c : LinkChord K 0, ¬ c.IsPure → ∃ x, N x = c
  degree : ∀ x, (N x).degree = x.degree
  isToKnot : ∀ x : AxisChord n m, x.IsTo → (N x).IsToKnot ∧
    (N x).finish.1 = point r z ε (x.foot σ).1 (x.foot σ).2
  isFromKnot : ∀ x : AxisChord n m, ¬ x.IsTo → (N x).IsFromKnot ∧
    (N x).start.1 = point r z ε (x.foot σ).1 (x.foot σ).2

variable {ε : ℝ} {K : SpaceKnot}

/-- A thin knot is off its axis. -/
theorem IsKnot.ne_zero (h : IsConfLoop ρ r z) (hε : 0 < ε) (hK : IsKnot r z ε K) (s : ℝ) :
    K 0 s ≠ 0 := fun h0 => by
  obtain ⟨i, hi⟩ := hK
  rw [hi, point, cyl] at h0
  have h1 : 0 < 1 + ε * r i (n * s) := add_pos one_pos (mul_pos hε (h.pos i _))
  have h2 := congrArg (fun v : Space => v 0) h0
  have h3 := congrArg (fun v : Space => v 1) h0
  simp [h1.ne'] at h2 h3
  simpa [h2, h3] using Real.sin_sq_add_cos_sq (n * s)

/-- The slices have different names. -/
private theorem slice_eq {s s' : ZMod (2 * m)} (hm : 0 < m) {a b : ℝ} (ha : a = 1 ∨ a = 2)
    (hb : b = 1 ∨ b = 2) {k : ℤ} (h : (2 * s.val + a) * (Real.pi / (2 * m)) -
      (2 * s'.val + b) * (Real.pi / (2 * m)) = k * (2 * Real.pi)) : s = s' ∧ a = b := by
  have : NeZero (2 * m) := ⟨by omega⟩
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  obtain ⟨a', ha', rfl⟩ : ∃ a' : ℕ, (a' = 1 ∨ a' = 2) ∧ a' = a := by
    obtain rfl | rfl := ha
    exacts [⟨1, by simp⟩, ⟨2, by simp⟩]
  obtain ⟨b', hb', rfl⟩ : ∃ b' : ℕ, (b' = 1 ∨ b' = 2) ∧ b' = b := by
    obtain rfl | rfl := hb
    exacts [⟨1, by simp⟩, ⟨2, by simp⟩]
  have h1 : (2 * s.val + a' - (2 * s'.val + b') : ℤ) = 4 * m * k := by
    have h2 : (2 * s.val + a' - (2 * s'.val + b') : ℝ) = 4 * m * k := by
      field_simp at h
      linarith
    exact_mod_cast h2
  have h3 := ZMod.val_lt s
  have h4 := ZMod.val_lt s'
  have h5 : (2 * s.val + a' - (2 * s'.val + b') : ℤ) = 0 :=
    Int.eq_zero_of_abs_lt_dvd ⟨k, h1⟩ (by
      rw [abs_lt]
      omega)
  have h6 : s.val = s'.val ∧ a' = b' := by omega
  exact ⟨ZMod.val_injective _ h6.1, congrArg _ h6.2⟩

/-- The names of the chords are determined by the points on the knot. -/
theorem AxisChord.eq_of_point_eq (hm : 0 < m) (h : IsConfLoop ρ r z) (hε : 0 < ε)
    {σ : ZMod (2 * m) → Equiv.Perm (Fin n)} {x y : AxisChord n m} (ht : x.IsTo ↔ y.IsTo)
    (e : point r z ε (x.foot σ).1 (x.foot σ).2 = point r z ε (y.foot σ).1 (y.foot σ).2) :
    x = y := by
  obtain ⟨⟨h1, h2⟩, k, hk⟩ := Thin.eq_of_point_eq h hε e
  have key {s s' : ZMod (2 * m)} {i j : Fin n} {a b : ℝ}
      (hx : x.foot σ = (σ s i, (2 * s.val + a) * (Real.pi / (2 * m))))
      (hy : y.foot σ = (σ s' j, (2 * s'.val + b) * (Real.pi / (2 * m))))
      (ha : a = 1 ∨ a = 2) (hb : b = 1 ∨ b = 2) : s = s' ∧ a = b ∧ i = j := by
    rw [hx, hy] at h1 h2 hk
    obtain ⟨rfl, rfl⟩ := slice_eq hm ha hb hk
    exact ⟨rfl, rfl, (σ s).injective (h.inj _ _ _ h1 h2)⟩
  rcases x with ⟨s, i⟩ | ⟨s, i⟩ | ⟨s, i⟩ | ⟨s, i⟩ <;>
    rcases y with ⟨s', j⟩ | ⟨s', j⟩ | ⟨s', j⟩ | ⟨s', j⟩ <;>
    simp only [IsTo, iff_false, iff_true, not_true_eq_false] at ht <;>
    obtain ⟨rfl, h3, rfl⟩ := key rfl rfl (by simp) (by simp) <;>
    first
    | rfl
    | norm_num at h3

/-- The chords of a thin knot do not point to the centre. -/
theorem IsSliced.eventually_ne_zero (hm : 0 < m) (h : IsSliced m ρ r z)
    (hρ : ∀ i j, ρ.SameCycle i j)
    (hz : ∀ i j t, Real.sin (2 * m * t) = 0 → z i t + z j (t + Real.pi) ≠ 0) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ K : SpaceKnot, IsKnot r z ε K → ∀ (c : ReebChord K) (l : ℝ),
      c.start.1 + l • c.start.2 ≠ 0 := by
  have hk (k : Fin (4 * m)) : Real.sin (2 * m * (k * (Real.pi / (2 * m)))) = 0 := by
    rw [angle_mul hm, Real.sin_nat_mul_pi]
  have h0 (f : ℝ → ℝ) (hf : Continuous f) (h0 : f 0 ≠ 0) : ∀ᶠ ε in 𝓝[>] 0, f ε ≠ 0 :=
    nhdsWithin_le_nhds (hf.continuousAt.eventually_ne h0)
  filter_upwards [self_mem_nhdsWithin, h.exists_chords hm hρ,
    eventually_all.2 fun k : Fin (4 * m) => eventually_all.2 fun i => eventually_all.2 fun j =>
      eventually_imp_distrib_left.2 fun hij : i ≠ j => h0 (fun ε =>
        (1 + ε * r i (k * (Real.pi / (2 * m)))) * z j (k * (Real.pi / (2 * m))) -
          (1 + ε * r j (k * (Real.pi / (2 * m)))) * z i (k * (Real.pi / (2 * m)))) (by fun_prop)
            (by simpa [sub_eq_zero] using fun e => hij ((h.general _ (hk k)).injective e.symm)),
    eventually_all.2 fun k : Fin (4 * m) => eventually_all.2 fun i => eventually_all.2 fun j =>
      h0 (fun ε => (1 + ε * r i (k * (Real.pi / (2 * m)))) *
        z j (k * (Real.pi / (2 * m)) + Real.pi) +
          (1 + ε * r j (k * (Real.pi / (2 * m)) + Real.pi)) * z i (k * (Real.pi / (2 * m))))
            (by fun_prop) (by simpa [add_comm] using hz i j _ (hk k))]
    with ε (hε : 0 < ε) h1 h2 h3 K hK c l hl
  obtain ⟨-, -, e, he⟩ := h1 K hK
  obtain ⟨x, rfl⟩ := e.surjective c
  obtain ⟨h4, h5, -⟩ := he x
  have h6 : (e x).start.1 = (-l) • (e x).start.2 := by
    rw [neg_smul, eq_neg_iff_add_eq_zero, hl]
  have h7 : (e x).finish.1 = ((e x).length - l) • (e x).start.2 := by
    change (e x).start.1 + (e x).length • (e x).start.2 = _
    rw [h6, ← add_smul, neg_add_eq_sub]
  rw [h4] at h6
  rw [h5] at h7
  rcases x with ⟨k, ⟨⟨i, j⟩, hp⟩⟩ | ⟨k, i, j⟩
  · have h8 := mul_eq_of_cyl_eq_smul h6 h7
    exact h2 k i j hp (mul_left_cancel₀ hε.ne' (by linear_combination h8))
  · have h8 := mul_eq_of_cyl_eq_smul (b := (-(1 + ε * r j (k * (Real.pi / (2 * m)) + Real.pi)),
      ε * z j (k * (Real.pi / (2 * m)) + Real.pi))) h6 (Eq.trans (by
        ext a
        fin_cases a <;> simp [ChordName.finish, point, cyl] <;> ring) h7)
    exact h3 k i j (mul_left_cancel₀ hε.ne' (by linear_combination h8))

/-- The slices are the zeros of the sine, with alternating signs of the cosine. -/
theorem sin_narrowAngle (hm : 0 < m) (s : ZMod (2 * m)) :
    Real.sin (2 * m * narrowAngle s) = 0 ∧ Real.cos (2 * m * narrowAngle s) = -1 ∧
      Real.sin (2 * m * wideAngle s) = 0 ∧ Real.cos (2 * m * wideAngle s) = 1 := by
  have h1 := angle_mul hm (2 * s.val + 1)
  have h2 := angle_mul hm (2 * s.val + 2)
  push_cast at h1 h2
  rw [narrowAngle, wideAngle, h1, h2]
  have h3 := Real.sin_nat_mul_pi (2 * s.val + 1)
  have h4 := Real.cos_nat_mul_pi (2 * s.val + 1)
  have h5 := Real.sin_nat_mul_pi (2 * s.val + 2)
  have h6 := Real.cos_nat_mul_pi (2 * s.val + 2)
  push_cast at h3 h4 h5 h6
  simp [h3, h4, h5, h6, pow_succ]

/-- **The chords between a thin knot and a point of its axis.** -/
theorem IsSliced.exists_isAxisNaming (hm : 0 < m) (h : IsSliced m ρ r z)
    (hρ : ∀ i j, ρ.SameCycle i j) (hr : ∀ i, IsWave m (r i))
    (hz : ∀ i j t, Real.sin (2 * m * t) = 0 → z i t + z j (t + Real.pi) ≠ 0)
    (σ : ZMod (2 * m) → Equiv.Perm (Fin n)) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ K : SpaceKnot, IsKnot r z ε K →
      HasMorseLinkChords K 0 ∧ HasSimpleLines (unitConormal K ∪ unitFibre 0) ∧
        ∃ N : AxisChord n m → LinkChord K 0, IsAxisNaming r z ε σ N := by
  have : NeZero (2 * m) := ⟨by omega⟩
  have hs := sin_narrowAngle hm
  filter_upwards [self_mem_nhdsWithin, h.exists_chords hm hρ, h.eventually_ne_zero hm hρ hz,
    eventually_all.2 fun i => h.eventually_slice_axis hm (hr i),
    eventually_all.2 fun s => eventually_all.2 fun i => h.eventually_footHessian (hr i) (hs s).1,
    eventually_all.2 fun s => eventually_all.2 fun i =>
      h.eventually_footHessian (hr i) (hs s).2.2.1] with ε (hε : 0 < ε) h1 h2 h3 h4 h5 K hK
  obtain ⟨h6, h7, -⟩ := h1 K hK
  have hp := hK.ne_zero h.toIsConfLoop hε
  simp only [(hs _).2.1, (hs _).2.2.2, mul_one, mul_neg, neg_neg_iff_pos] at h4 h5
  have hfoot (u : ℝ) (hu : ⟪K 0 u - 0, deriv (K 0) u⟫ = 0) : ∃ s i,
      IsAt r z ε K u (σ s i) (narrowAngle s) ∨ IsAt r z ε K u (σ s i) (wideAngle s) := by
    obtain ⟨i, t, ht, hi⟩ := hK.exists_isAt h.toIsConfLoop u (Real.pi / (2 * m))
    rw [sub_zero, hi.apply, hi.deriv, inner_smul_right, mul_eq_zero,
      or_iff_right (Nat.cast_ne_zero.2 i.pos.ne')] at hu
    obtain ⟨s, hs⟩ := exists_sliceAngle hm ht (h3 i t hu)
    refine ⟨s, (σ s).symm i, ?_⟩
    rw [Equiv.apply_symm_apply]
    obtain rfl | rfl := hs
    exacts [.inl hi, .inr hi]
  refine ⟨⟨hp, h6, fun u hu => ?_⟩, h7.union_unitFibre (h2 K hK), ?_⟩
  · obtain ⟨s, i, hi | hi⟩ := hfoot u hu
    exacts [(h4 s _ K u hi).ne', (h5 s _ K u hi).ne]
  have hcrit {u t : ℝ} {i : Fin n} (hu : IsAt r z ε K u i t) (ht : Real.sin (2 * m * t) = 0) :
      ⟪K 0 u - 0, deriv (K 0) u⟫ = 0 := by
    rw [sub_zero, hu.apply, hu.deriv, inner_smul_right, inner_point_deriv h.toIsConfLoop,
      h.deriv_r i t ht, h.deriv_z i t ht]
    simp
  have hboth {c : LinkChord K 0} (hc : c.IsToKnot) : ¬ c.IsFromKnot := fun hc' => by
    obtain ⟨u, hu, -⟩ := hc'.1
    exact hp u (hu.trans hc.1.1)
  have hN (x : AxisChord n m) : ∃ c : LinkChord K 0, c.degree = x.degree ∧
      (x.IsTo → c.IsToKnot ∧ c.finish.1 = point r z ε (x.foot σ).1 (x.foot σ).2) ∧
      (¬ x.IsTo → c.IsFromKnot ∧ c.start.1 = point r z ε (x.foot σ).1 (x.foot σ).2) := by
    obtain ⟨u, hu⟩ := hK.exists_parameter h.toIsConfLoop hρ (x.foot σ).1 (x.foot σ).2
    have hx : Real.sin (2 * m * (x.foot σ).2) = 0 := by
      rcases x with ⟨s, i⟩ | ⟨s, i⟩ | ⟨s, i⟩ | ⟨s, i⟩
      exacts [(hs s).1, (hs s).2.2.1, (hs s).1, (hs s).2.2.1]
    obtain ⟨⟨c, hc, hcu⟩, c', hc', hcu'⟩ := exists_linkChord (hp u) (hcrit hu hx)
    obtain ⟨v, hv, -, hd⟩ := hc.exists_parameter hp
    obtain ⟨v', hv', -, hd'⟩ := hc'.exists_parameter hp
    rw [hv, hcu] at hd
    rw [hv', hcu'] at hd'
    rcases x with ⟨s, i⟩ | ⟨s, i⟩ | ⟨s, i⟩ | ⟨s, i⟩
    · exact ⟨c, hd.trans (if_neg (h4 s _ K u hu).not_gt), fun _ => ⟨hc, hcu.trans hu.apply⟩,
        fun h => (h trivial).elim⟩
    · exact ⟨c, hd.trans (if_pos (h5 s _ K u hu)), fun _ => ⟨hc, hcu.trans hu.apply⟩,
        fun h => (h trivial).elim⟩
    · exact ⟨c', hd'.trans (if_neg (h4 s _ K u hu).not_gt), False.elim,
        fun _ => ⟨hc', hcu'.trans hu.apply⟩⟩
    · exact ⟨c', hd'.trans (if_pos (h5 s _ K u hu)), False.elim,
        fun _ => ⟨hc', hcu'.trans hu.apply⟩⟩
  choose N hN1 hN2 hN3 using hN
  refine ⟨N, fun x y hxy => ?_, fun c hc => ?_, hN1, hN2, hN3⟩
  · by_cases hx : x.IsTo <;> by_cases hy : y.IsTo
    · exact AxisChord.eq_of_point_eq hm h.toIsConfLoop hε (iff_of_true hx hy)
        ((hN2 x hx).2.symm.trans (hxy ▸ (hN2 y hy).2))
    · exact (hboth (hN2 x hx).1 (hxy ▸ (hN3 y hy).1)).elim
    · exact (hboth (hN2 y hy).1 (hxy ▸ (hN3 x hx).1)).elim
    · exact AxisChord.eq_of_point_eq hm h.toIsConfLoop hε (iff_of_false hx hy)
        ((hN3 x hx).2.symm.trans (hxy ▸ (hN3 y hy).2))
  · have hn (c : LinkChord K 0) : ‖c.start.2‖ = 1 :=
      c.start_mem.elim (fun ⟨_, _, h, _⟩ => h) And.right
    have heq {c c' : LinkChord K 0} (hs : c.start.1 = c'.start.1) (hf : c.finish.1 = c'.finish.1) :
        c = c' := by
      obtain ⟨h1, h2⟩ := eq_of_ends_eq c.length_pos c'.length_pos (hn c) (hn c') hs hf
      exact LinkChord.ext h1 h2
    obtain hc | hc := c.isPure_or.resolve_left hc
    · obtain ⟨u, hu, hu', -⟩ := hc.exists_parameter hp
      obtain ⟨s, i, hi | hi⟩ := hfoot u hu'
      · have hx := hN2 (.toNarrow s i) trivial
        exact ⟨_, heq (hx.1.1.1.trans hc.1.1.symm) (hx.2.trans (hi.apply.symm.trans hu))⟩
      · have hx := hN2 (.toWide s i) trivial
        exact ⟨_, heq (hx.1.1.1.trans hc.1.1.symm) (hx.2.trans (hi.apply.symm.trans hu))⟩
    · obtain ⟨u, hu, hu', -⟩ := hc.exists_parameter hp
      obtain ⟨s, i, hi | hi⟩ := hfoot u hu'
      · have hx := hN3 (.fromNarrow s i) id
        exact ⟨_, heq (hx.2.trans (hi.apply.symm.trans hu)) (hx.1.2.1.trans hc.2.1.symm)⟩
      · have hx := hN3 (.fromWide s i) id
        exact ⟨_, heq (hx.2.trans (hi.apply.symm.trans hu)) (hx.1.2.1.trans hc.2.1.symm)⟩

end KnotContact.Thin
