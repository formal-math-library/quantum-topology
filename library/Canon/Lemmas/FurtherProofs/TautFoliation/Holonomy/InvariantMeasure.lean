/-
Invariant measures of actions without attracting points.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.Holonomy.Translates
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Invariant measures on leaf orders

A group acts on a leaf order with the minimal set `K`, which has no isolated points.  If no element
of the group has an attracting fixed point in `K`, then the intervals have an invariant length which
is positive for those that meet `K`: one counts the disjoint translates of a small interval and
divides by their number in a fixed interval.

## Main definitions

* `translates ρ a b x y`: the largest number of disjoint translates of the interval from `a` to `b`
  between `x` and `y`.

## Main results

* `IsMinimalAction.exists_length`
-/

open Filter Set Topology FurtherProofs.GraphManifold

noncomputable section

namespace FurtherProofs.TautFoliation

variable {L G : Type*} [PartialOrder L] [IsLeafOrder L] [Group G] {ρ : G →* (L ≃o L)} {K : Set L}
  {a b c d k x x' y y' z : L} {n : ℕ}

/-- The largest number of disjoint translates of the interval from `a` to `b` between `x` and
`y`. -/
def translates (ρ : G →* (L ≃o L)) (a b x y : L) : ℕ :=
  sSup {n | HasTranslates ρ a b n x y}

namespace IsMinimalAction

variable (hK : IsMinimalAction ρ K) (hA : ¬ HasAttractingPoint ρ K)
include hK hA

theorem le_translates_iff (hk : k ∈ K) (hak : a < k) (hkb : k < b) (hxy : x ≤ y) :
    n ≤ translates ρ a b x y ↔ HasTranslates ρ a b n x y := by
  have hab := (hak.trans hkb)
  obtain ⟨N, hN⟩ : ∃ N, ¬ HasTranslates ρ a b N x y := by
    obtain rfl | hxy := hxy.eq_or_lt
    · exact ⟨1, fun ⟨g, h1, h2⟩ => (h1.trans_lt ((ρ g).strictMono hab)).not_ge h2⟩
    · by_contra! h
      exact hA (hK.hasAttractingPoint_of_forall hk hak hkb hxy h)
  have hbdd : BddAbove {n | HasTranslates ρ a b n x y} :=
    ⟨N, fun n hn => not_lt.1 fun h => hN (hn.of_le hab.le h.le)⟩
  exact ⟨fun h => (Nat.sSup_mem ⟨0, hxy⟩ hbdd).of_le hab.le h, fun h => le_csSup hbdd h⟩

theorem translates_mono (hk : k ∈ K) (hak : a < k) (hkb : k < b) (hx : x ≤ x') (hxy : x' ≤ y')
    (hy : y' ≤ y) : translates ρ a b x' y' ≤ translates ρ a b x y :=
  (hK.le_translates_iff hA hk hak hkb (hx.trans (hxy.trans hy))).2
    (((hK.le_translates_iff hA hk hak hkb hxy).1 le_rfl).mono hx hy)

theorem translates_map (hk : k ∈ K) (hak : a < k) (hkb : k < b) (hxy : x ≤ y) (g : G) :
    translates ρ a b (ρ g x) (ρ g y) = translates ρ a b x y := by
  refine eq_of_forall_le_iff fun n => ?_
  rw [hK.le_translates_iff hA hk hak hkb hxy,
    hK.le_translates_iff hA hk hak hkb ((ρ g).monotone hxy)]
  refine ⟨fun h => ?_, fun h => h.map g⟩
  simpa using h.map g⁻¹

theorem add_translates_le (hk : k ∈ K) (hak : a < k) (hkb : k < b) (hxy : x ≤ y) (hyz : y ≤ z) :
    translates ρ a b x y + translates ρ a b y z ≤ translates ρ a b x z :=
  (hK.le_translates_iff hA hk hak hkb (hxy.trans hyz)).2
    (((hK.le_translates_iff hA hk hak hkb hxy).1 le_rfl).append
      ((hK.le_translates_iff hA hk hak hkb hyz).1 le_rfl))

theorem translates_le_add (hk : k ∈ K) (hak : a < k) (hkb : k < b) (hxy : x ≤ y) (hyz : y ≤ z) :
    translates ρ a b x z ≤ translates ρ a b x y + translates ρ a b y z + 1 := by
  obtain ⟨i, j, h, hi, hj⟩ := ((hK.le_translates_iff hA hk hak hkb (hxy.trans hyz)).1 le_rfl).split
    (hak.trans hkb).le hxy hyz
  exact h.trans (Nat.succ_le_succ (Nat.add_le_add
    ((hK.le_translates_iff hA hk hak hkb hxy).2 hi)
    ((hK.le_translates_iff hA hk hak hkb hyz).2 hj)))

/-- An interval that does not meet `K` contains no translates of one that does. -/
theorem translates_eq_zero (hk : k ∈ K) (hak : a < k) (hkb : k < b) (hxy : x ≤ y)
    (h : ∀ m ∈ K, x < m → ¬ m < y) : translates ρ a b x y = 0 := by
  by_contra h0
  obtain ⟨g, h1, h2⟩ := (hK.le_translates_iff hA hk hak hkb hxy).1 (Nat.one_le_iff_ne_zero.2 h0)
  exact h _ (hK.map_mem g k hk) (h1.trans_lt ((ρ g).strictMono hak))
    (((ρ g).strictMono hkb).trans_le h2)

/-- The numbers of translates in an interval are bounded by those in an interval that meets `K`. -/
theorem exists_translates_le {m : L} (hm : m ∈ K) (hcm : c < m) (hmd : m < d) (hxy : x < y) :
    ∃ C : ℕ, ∀ a k b, k ∈ K → a < k → k < b →
      translates ρ a b x y ≤ C * (translates ρ a b c d + 1) := by
  have hcd := (hcm.trans hmd).le
  refine forall_lt_of_local (P := fun x y => ∃ C : ℕ, ∀ a k b, k ∈ K → a < k → k < b →
    translates ρ a b x y ≤ C * (translates ρ a b c d + 1))
    (fun hx hxy hy ⟨C, hC⟩ => ⟨C, fun a k b hk hak hkb =>
      (hK.translates_mono hA hk hak hkb hx hxy.le hy).trans (hC a k b hk hak hkb)⟩)
    (fun hxy hyz ⟨C, hC⟩ ⟨D, hD⟩ => ⟨C + D + 1, fun a k b hk hak hkb => ?_⟩)
    (fun {p y} hpy => ?_) (fun {x p} hxp => ?_) hxy
  · have h1 := hK.translates_le_add hA hk hak hkb hxy.le hyz.le
    have h2 := hC a k b hk hak hkb
    have h3 := hD a k b hk hak hkb
    nlinarith
  · by_cases hp : p ∈ K
    · obtain ⟨g, h1, h2⟩ := hK.exists_lt_lt hp hm hcm hmd
      obtain ⟨v, hpv, hvy, hvd⟩ := IsLeafOrder.exists_le_le hpy ((ρ g).lt_symm_apply.2 h2)
      refine ⟨v, hpv, hvy, 1, fun a k b hk hak hkb => ?_⟩
      rw [← hK.translates_map hA hk hak hkb hpv.le g, one_mul]
      exact (hK.translates_mono hA hk hak hkb h1.le ((ρ g).monotone hpv.le)
        ((ρ g).le_symm_apply.1 hvd)).trans (Nat.le_succ _)
    · have := mt (hK.mem_of_gt hpy) hp
      push Not at this
      obtain ⟨v, hpv, hvy, hv⟩ := this
      exact ⟨v, hpv, hvy, 0, fun a k b hk hak hkb =>
        (hK.translates_eq_zero hA hk hak hkb hpv.le hv).trans_le
          (Nat.zero_le _)⟩
  · by_cases hp : p ∈ K
    · obtain ⟨g, h1, h2⟩ := hK.exists_lt_lt hp hm hcm hmd
      obtain ⟨u, hup, hxu, hcu⟩ := IsLeafOrder.exists_ge_ge hxp ((ρ g).symm_apply_lt.2 h1)
      refine ⟨u, hxu, hup, 1, fun a k b hk hak hkb => ?_⟩
      rw [← hK.translates_map hA hk hak hkb hup.le g, one_mul]
      exact (hK.translates_mono hA hk hak hkb ((ρ g).symm_apply_le.1 hcu)
        ((ρ g).monotone hup.le) h2.le).trans (Nat.le_succ _)
    · have := mt (hK.mem_of_lt hxp) hp
      push Not at this
      obtain ⟨u, hxu, hup, hu⟩ := this
      exact ⟨u, hxu, hup, 0, fun a k b hk hak hkb =>
        (hK.translates_eq_zero hA hk hak hkb hup.le hu).trans_le
          (Nat.zero_le _)⟩

omit hA in
/-- If `K` has no isolated points, then small intervals that meet `K` have many translates in a
given one. -/
theorem exists_hasTranslates
    (hi : ∀ {x k y : L}, k ∈ K → x < k → k < y → ∃ m ∈ K, m ≠ k ∧ x < m ∧ m < y) (n : ℕ)
    (hk : k ∈ K) (hck : c < k) (hkd : k < d) :
    ∃ a k b, k ∈ K ∧ a < k ∧ k < b ∧ HasTranslates ρ a b n c d := by
  induction n generalizing c d k with
  | zero => exact ⟨c, k, d, hk, hck, hkd, (hck.trans hkd).le⟩
  | succ n ih =>
    obtain ⟨k', hk', m, hm, hck, hkm, hmd⟩ : ∃ k ∈ K, ∃ m ∈ K, c < k ∧ k < m ∧ m < d := by
      obtain ⟨m, hm, hmk, hcm, hmd⟩ := hi hk hck hkd
      rcases LeafOrder.cmp_of_mem_Icc (x := c) (y := d) ⟨hck.le, hkd.le⟩ ⟨hcm.le, hmd.le⟩ with h | h
      exacts [⟨k, hk, m, hm, hck, h.lt_of_ne' hmk, hmd⟩, ⟨m, hm, k, hk, hcm, h.lt_of_ne hmk, hkd⟩]
    obtain ⟨z, hkz, hzm⟩ := exists_between hkm
    obtain ⟨a, k, b, hk, hak, hkb, h⟩ := ih hk' hck hkz
    obtain ⟨g, h1, h2⟩ := hK.exists_lt_lt hk hm hzm hmd
    obtain ⟨a', hak', haa, hza⟩ := IsLeafOrder.exists_ge_ge hak ((ρ g).symm_apply_lt.2 h1)
    obtain ⟨b', hkb', hbb, hbd⟩ := IsLeafOrder.exists_le_le hkb ((ρ g).lt_symm_apply.2 h2)
    exact ⟨a', k, b', hk, hak', hkb', (h.shrink haa hbb).append (n := 1)
      ⟨g, (ρ g).symm_apply_le.1 hza, (ρ g).le_symm_apply.1 hbd⟩⟩

/-- **Invariant lengths.**  If no element of the group has an attracting fixed point in the minimal
set `K`, and `K` has no isolated points, then there is an invariant length of intervals, which is
positive for those that meet `K`. -/
theorem exists_length
    (hi : ∀ {x k y : L}, k ∈ K → x < k → k < y → ∃ m ∈ K, m ≠ k ∧ x < m ∧ m < y)
    (hk : k ∈ K) (hck : c < k) (hkd : k < d) :
    ∃ μ : L → L → ℝ, (∀ x y z, x ≤ y → y ≤ z → μ x z = μ x y + μ y z) ∧
      (∀ g x y, x ≤ y → μ (ρ g x) (ρ g y) = μ x y) ∧ (∀ x y, x ≤ y → 0 ≤ μ x y) ∧
        ∀ x m y, m ∈ K → x < m → m < y → 0 < μ x y := by
  have hcd := (hck.trans hkd).le
  choose a l b hl hal hlb hab using fun n => hK.exists_hasTranslates hi n hk hck hkd
  let N (n : ℕ) (x y : L) : ℝ := translates ρ (a n) (b n) x y
  have hN (n : ℕ) : (n : ℝ) ≤ N n c d :=
    Nat.cast_le.2 ((hK.le_translates_iff hA (hl n) (hal n) (hlb n) hcd).2 (hab n))
  have hN0 : Tendsto (fun n => (N n c d)⁻¹) (hyperfilter ℕ) (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp (tendsto_atTop_mono hN tendsto_natCast_atTop_atTop)).mono_left
      Nat.hyperfilter_le_atTop
  have h1 : ∀ᶠ n in hyperfilter ℕ, 1 ≤ N n c d :=
    ((eventually_ge_atTop 1).mono fun n hn => (Nat.one_le_cast.2 hn).trans (hN n)).filter_mono
      Nat.hyperfilter_le_atTop
  have hbd {c d k x y : L} (hk : k ∈ K) (hck : c < k) (hkd : k < d) (hxy : x ≤ y) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n, N n x y ≤ C * (N n c d + 1) := by
    obtain rfl | hxy := hxy.eq_or_lt
    · refine ⟨0, le_rfl, fun n => ?_⟩
      rw [zero_mul, ← Nat.cast_zero, Nat.cast_le]
      exact (hK.translates_eq_zero hA (hl n) (hal n) (hlb n) le_rfl fun _ _ h => h.not_gt).le
    · obtain ⟨C, hC⟩ := hK.exists_translates_le hA hk hck hkd hxy
      refine ⟨C, C.cast_nonneg, fun n => ?_⟩
      simp only [N]
      exact_mod_cast hC _ _ _ (hl n) (hal n) (hlb n)
  have hlim : ∀ x y, ∃ l, x ≤ y → Tendsto (fun n => N n x y / N n c d) (hyperfilter ℕ) (𝓝 l) := by
    intro x y
    by_cases hxy : x ≤ y
    · obtain ⟨C, hC, h⟩ := hbd hk hck hkd hxy
      obtain ⟨l, -, hl⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := C * 2)).ultrafilter_le_nhds'
        ((hyperfilter ℕ).map fun n => N n x y / N n c d) (by
          refine h1.mono fun n hn => ⟨by positivity, ?_⟩
          rw [div_le_iff₀ (by positivity)]
          nlinarith [h n])
      exact ⟨l, fun _ => hl⟩
    · exact ⟨0, fun h => absurd h hxy⟩
  choose μ hμ using hlim
  refine ⟨μ, fun x y z hxy hyz => ?_, fun g x y hxy => ?_, fun x y hxy => ?_,
    fun x m y hm hxm hmy => ?_⟩
  · have h2 := ((hμ x z (hxy.trans hyz)).sub ((hμ x y hxy).add (hμ y z hyz)))
    refine sub_eq_zero.1 (tendsto_nhds_unique h2 (squeeze_zero' (.of_forall fun n => ?_)
      (.of_forall fun n => ?_) hN0))
    · rw [← add_div, ← sub_div]
      refine div_nonneg (sub_nonneg.2 ?_) (Nat.cast_nonneg _)
      simp only [N]
      exact_mod_cast hK.add_translates_le hA (hl n) (hal n) (hlb n) hxy hyz
    · rw [← add_div, ← sub_div, ← one_div]
      refine div_le_div_of_nonneg_right (sub_le_iff_le_add'.2 ?_) (Nat.cast_nonneg _)
      simp only [N]
      exact_mod_cast hK.translates_le_add hA (hl n) (hal n) (hlb n) hxy hyz
  · refine tendsto_nhds_unique (hμ _ _ ((ρ g).monotone hxy)) ((hμ x y hxy).congr fun n => ?_)
    rw [show N n (ρ g x) (ρ g y) = N n x y from
      congrArg Nat.cast (hK.translates_map hA (hl n) (hal n) (hlb n) hxy g)]
  · exact ge_of_tendsto' (hμ x y hxy) fun n => by positivity
  · have hxy := (hxm.trans hmy).le
    obtain ⟨C, hC, h⟩ := hbd hm hxm hmy hcd
    have h2 : 1 ≤ C * (μ x y + 0) := ge_of_tendsto (((hμ x y hxy).add hN0).const_mul C) (by
      filter_upwards [h1] with n hn
      rw [← one_div, ← add_div, ← mul_div_assoc, one_le_div (by positivity)]
      exact h n)
    by_contra! h3
    nlinarith

end IsMinimalAction

end FurtherProofs.TautFoliation
