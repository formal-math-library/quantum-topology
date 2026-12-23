/-
The crossings of an arc with the rays, in order.
-/
import Canon.Lemmas.GoldmanTuraev.Geometry.RayCrossings

/-!
# The word of an arc

An arc on the unit interval that starts and stops off the rays and is nowhere vertical on them
crosses the rays at finitely many parameters, which in their order give its word.

## Main definitions and results

* `FurtherTheory.GoldmanTuraev.ArcCrossings`: the crossings in order, with their letters.
* `FurtherTheory.GoldmanTuraev.exists_arcCrossings`: they exist.
* `FurtherTheory.GoldmanTuraev.ArcCrossings.hol_eq`: the element of a part of the arc.
-/

open Set Filter Topology

noncomputable section

namespace FurtherTheory.GoldmanTuraev

open _root_.GoldmanTuraev _root_.GoldmanTuraev.Gap

variable {n : ℕ} {R : Rays n}

/-- The crossings of an arc with the rays, in order: the letter `i` of the word is crossed at the
parameter `time (i + 1)`, between the ends `0` and `1`. -/
structure ArcCrossings (R : Rays n) (X : ℝ → EuclideanSpace ℝ (Fin 2)) (w : List (Letter n)) where
  /-- The parameters. -/
  time : ℕ → ℝ
  strictMono : StrictMono time
  time_zero : time 0 = 0
  time_last : time (w.length + 1) = 1
  crossesAt : ∀ i (hi : i < w.length), R.CrossesAt X (time (i + 1)) w[i]
  mem_slit : ∀ t ∈ Icc (0 : ℝ) 1, (∀ i < w.length, t ≠ time (i + 1)) → X t ∈ R.slit

/-- A curve with a velocity that is not vertical crosses the ray at a parameter, and only there
nearby. -/
theorem exists_crossesAt_of_hasDerivAt {X : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    {v : EuclideanSpace ℝ (Fin 2)} (hX : HasDerivAt X v t) (hsp : X t ∈ R.space)
    (ht : X t ∉ R.slit) (hv : v 0 ≠ 0) :
    ∃ l : Letter n, R.CrossesAt X t l ∧ ∀ᶠ τ in 𝓝[≠] t, X τ ∈ R.slit := by
  obtain ⟨k, hk0, hk1⟩ : ∃ k, X t 0 = R.foot k 0 ∧ R.foot k 1 ≤ X t 1 := by
    simpa [Rays.slit] using ht
  have hk1' : R.foot k 1 < X t 1 := hk1.lt_of_ne fun h => hsp ⟨k, by
    ext i
    fin_cases i
    exacts [hk0.symm, h]⟩
  have hd : HasDerivAt (fun τ => X τ 0) (v 0) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt t hX
  refine ⟨(k, decide (0 < v 0)), ⟨hk0, hk1', ?_⟩, ?_⟩
  · have hs := hasDerivAt_iff_tendsto_slope.1 hd
    rcases hv.lt_or_gt with h | h
    · filter_upwards [hs.eventually_lt_const h, self_mem_nhdsWithin] with τ hτ hne'
      rw [slope_def_field, hk0] at hτ
      simp only [decide_eq_true_eq, if_neg h.not_gt]
      rcases lt_or_gt_of_ne (show τ ≠ t from hne') with h' | h'
      · rw [div_lt_iff_of_neg (sub_neg.2 h'), zero_mul] at hτ
        nlinarith
      · rw [div_lt_iff₀ (sub_pos.2 h'), zero_mul] at hτ
        nlinarith
    · filter_upwards [hs.eventually_const_lt h, self_mem_nhdsWithin] with τ hτ hne'
      rw [slope_def_field, hk0] at hτ
      simp only [decide_eq_true_eq, if_pos h]
      rcases lt_or_gt_of_ne (show τ ≠ t from hne') with h' | h'
      · rw [lt_div_iff_of_neg (sub_neg.2 h'), zero_mul] at hτ
        nlinarith
      · rw [lt_div_iff₀ (sub_pos.2 h'), zero_mul] at hτ
        nlinarith
  · have h1 : ∀ᶠ τ in 𝓝[≠] t, X τ 0 ≠ R.foot k 0 := hd.eventually_ne hv
    have h2 : ∀ᶠ τ in 𝓝 t, |X τ 0 - R.foot k 0| < R.gap :=
      (hd.continuousAt.sub continuousAt_const).abs.eventually_lt continuousAt_const
        (by simpa [hk0] using R.gap_pos)
    filter_upwards [h1, h2.filter_mono nhdsWithin_le_nhds] with τ hτ hτ' i hi
    exact absurd (R.eq_of_abs_sub_lt_gap (hi ▸ hτ') ▸ hi) hτ

variable {X X' : ℝ → EuclideanSpace ℝ (Fin 2)} (hc : Continuous X)
  (hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt X (X' t) t) (hsp : ∀ t, X t ∈ R.space)
  (h0 : X 0 ∈ R.slit) (h1 : X 1 ∈ R.slit)
  (hreg : ∀ t ∈ Ioo (0 : ℝ) 1, X t ∉ R.slit → X' t 0 ≠ 0)

include hc hd hsp h0 h1 hreg

theorem finite_notMem_slit : {t ∈ Icc (0 : ℝ) 1 | X t ∉ R.slit}.Finite := by
  have hcl : IsClosed {t | X t ∉ R.slit} := by
    have h : {t | X t ∉ R.slit} =
        ⋃ i, {t | X t 0 = R.foot i 0} ∩ {t | R.foot i 1 ≤ X t 1} := by
      ext t
      simp [Rays.slit]
    rw [h]
    exact isClosed_iUnion_of_finite fun i => (isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_le continuous_const (by fun_prop))
  refine (isCompact_Icc.inter_right hcl).finite (isDiscrete_iff_nhdsNE.2 fun t ht => ?_)
  have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1.1.lt_of_ne fun e => ht.2 (e ▸ h0),
    ht.1.2.lt_of_ne fun e => ht.2 (e ▸ h1)⟩
  obtain ⟨-, -, h⟩ := exists_crossesAt_of_hasDerivAt (hd t ht') (hsp t) ht.2 (hreg t ht' ht.2)
  rw [inf_principal_eq_bot]
  filter_upwards [h] with τ hτ hmem using hmem.2 hτ

/-- **The crossings of an arc in order.** -/
theorem exists_arcCrossings : ∃ w, Nonempty (ArcCrossings R X w) := by
  have hfin := finite_notMem_slit hc hd hsp h0 h1 hreg
  set T := hfin.toFinset
  have hT : ∀ τ ∈ T, τ ∈ Ioo (0 : ℝ) 1 ∧ X τ ∉ R.slit := fun τ hτ => by
    obtain ⟨h, h'⟩ := hfin.mem_toFinset.1 hτ
    exact ⟨⟨h.1.lt_of_ne fun e => h' (e ▸ h0), h.2.lt_of_ne fun e => h' (e ▸ h1)⟩, h'⟩
  set k := T.card with hk
  let e := T.orderEmbOfFin hk.symm
  have hmem : ∀ j, e j ∈ T := fun j => T.orderEmbOfFin_mem _ j
  choose l hl using fun j => exists_crossesAt_of_hasDerivAt (hd _ (hT _ (hmem j)).1) (hsp _)
    (hT _ (hmem j)).2 (hreg _ (hT _ (hmem j)).1 (hT _ (hmem j)).2)
  let time : ℕ → ℝ
    | 0 => 0
    | i + 1 => if h : i < k then e ⟨i, h⟩ else i + 1 - k
  have htime : ∀ i (h : i < k), time (i + 1) = e ⟨i, h⟩ := fun i h => dif_pos h
  have htime' : ∀ i, ¬i < k → time (i + 1) = i + 1 - k := fun i h => dif_neg h
  have hlen : (List.ofFn l).length = k := List.length_ofFn
  refine ⟨List.ofFn l, ⟨{
    time := time
    strictMono := strictMono_nat_of_lt_succ fun i => ?_
    time_zero := rfl
    time_last := by rw [hlen, htime' k (lt_irrefl k)]; ring
    crossesAt := fun i hi => ?_
    mem_slit := fun t ht hne => ?_ }⟩⟩
  · cases i with
    | zero =>
      by_cases h : 0 < k
      · rw [htime 0 h]
        exact (hT _ (hmem _)).1.1
      · rw [htime' 0 h, show k = 0 by omega]
        norm_num [time]
    | succ i =>
      by_cases h : i + 1 < k
      · rw [htime i (by omega), htime (i + 1) h]
        exact e.strictMono (Fin.lt_def.2 (Nat.lt_succ_self i))
      · rw [htime' (i + 1) h]
        by_cases h' : i < k
        · have hki : (k : ℝ) = i + 1 := by exact_mod_cast (show k = i + 1 by omega)
          rw [htime i h']
          push_cast
          linarith [(hT _ (hmem ⟨i, h'⟩)).1.2]
        · rw [htime' i h']
          push_cast
          linarith
  · rw [htime i (hlen ▸ hi), List.getElem_ofFn]
    exact (hl _).1
  · by_contra hns
    obtain ⟨j, hj⟩ : t ∈ range e := by
      rw [Finset.range_orderEmbOfFin]
      exact hfin.mem_toFinset.2 ⟨ht, hns⟩
    exact hne j (hlen.symm ▸ j.isLt) (by rw [htime j j.isLt]; exact hj.symm)

omit hc hd hsp h0 h1 hreg

namespace ArcCrossings

variable {w : List (Letter n)} (c : ArcCrossings R X w)

theorem mem_slit_of_mem_gap {i : ℕ} (hi : i ≤ w.length) {t : ℝ}
    (ht : t ∈ Ioo (c.time i) (c.time (i + 1))) : X t ∈ R.slit := by
  refine c.mem_slit t ⟨?_, ?_⟩ fun j _ e => ?_
  · exact c.time_zero ▸ (c.strictMono.monotone i.zero_le).trans ht.1.le
  · exact c.time_last ▸ ht.2.le.trans (c.strictMono.monotone (by omega))
  · have h1 := c.strictMono.lt_iff_lt.1 (ht.1.trans_eq e)
    have h2 := c.strictMono.lt_iff_lt.1 (e.symm.trans_lt ht.2)
    omega

theorem notMem_slit {i : ℕ} (hi : i < w.length) : X (c.time (i + 1)) ∉ R.slit := fun h =>
  (h _ (c.crossesAt i hi).1).not_gt (c.crossesAt i hi).2.1

/-- Every parameter off the rays lies in a gap. -/
theorem exists_gap {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hs : X t ∈ R.slit) :
    ∃ i ≤ w.length, t ∈ Ioo (c.time i) (c.time (i + 1)) := by
  classical
  have hex : ∃ i, t < c.time (i + 1) := ⟨w.length, c.time_last ▸ ht.2⟩
  have hle : Nat.find hex ≤ w.length := Nat.find_le (c.time_last ▸ ht.2)
  refine ⟨Nat.find hex, hle, ?_, Nat.find_spec hex⟩
  rcases h : Nat.find hex with - | j
  · exact c.time_zero ▸ ht.1
  · refine (not_lt.1 (Nat.find_min hex (m := j) (by omega))).lt_of_ne fun e =>
      c.notMem_slit (i := j) (by omega) (e ▸ hs)

theorem gap_unique {i j : ℕ} {t : ℝ} (h : t ∈ Icc (c.time i) (c.time (i + 1)))
    (h' : t ∈ Ioo (c.time j) (c.time (j + 1))) : i = j := by
  have h1 := c.strictMono.lt_iff_lt.1 (h.1.trans_lt h'.2)
  have h2 := c.strictMono.lt_iff_lt.1 (h'.1.trans_le h.2)
  omega

theorem gap_subset {i : ℕ} (hi : i ≤ w.length) :
    Icc (c.time i) (c.time (i + 1)) ⊆ Icc 0 1 ∧ Ioo (c.time i) (c.time (i + 1)) ⊆ Ioo 0 1 := by
  have h0 : 0 ≤ c.time i := c.time_zero ▸ c.strictMono.monotone i.zero_le
  have h1 : c.time (i + 1) ≤ 1 := c.time_last ▸ c.strictMono.monotone (by omega)
  exact ⟨Icc_subset_Icc h0 h1, Ioo_subset_Ioo h0 h1⟩

/-- The element of the arc from its start to a parameter is the word of the letters before it. -/
theorem hol_zero (f : C(ℝ, R.space)) (hf : ∀ t, (f t).1 = X t) {i : ℕ} (hi : i ≤ w.length) {t : ℝ}
    (ht : t ∈ Ioc (c.time i) (c.time (i + 1))) (hs : X t ∈ R.slit) :
    R.hol f 0 t = R.toPi (FreeGroup.mk (w.take i)) := by
  have hlt : ∀ {i : ℕ}, i ≤ w.length → ∀ {t}, t ∈ Ioc (c.time i) (c.time (i + 1)) → X t ∈ R.slit →
      ∀ τ ∈ Ioc (c.time i) t, X τ ∈ R.slit := fun {i} hi {t} ht hs τ hτ => by
    rcases hτ.2.eq_or_lt with rfl | h
    · exact hs
    · exact c.mem_slit_of_mem_gap hi ⟨hτ.1, h.trans_le ht.2⟩
  induction i generalizing t with
  | zero =>
    rw [List.take_zero, ← FreeGroup.one_eq_mk, map_one]
    have h0 := c.time_zero ▸ ht.1
    refine R.hol_eq_one f fun τ hτ => ?_
    rw [uIcc_of_le h0.le] at hτ
    rw [hf]
    rcases hτ.1.eq_or_lt with rfl | h
    · refine c.mem_slit 0 ⟨le_rfl, zero_le_one⟩ fun i hi e => ?_
      have := c.strictMono i.succ_pos
      rw [c.time_zero, ← e] at this
      exact lt_irrefl _ this
    · exact hlt hi ht hs τ ⟨c.time_zero.symm ▸ h, hτ.2⟩
  | succ i ih =>
    have hi' : i < w.length := hi
    obtain ⟨m, hm, hm'⟩ := exists_between (c.strictMono (Nat.lt_succ_self i))
    rw [← R.hol_trans f 0 m t, ih hi'.le ⟨hm, hm'.le⟩ (c.mem_slit_of_mem_gap hi'.le ⟨hm, hm'⟩),
      R.hol_eq_of_crossesAt f hm' ht.1 (l := w[i]) (by simpa only [hf] using c.crossesAt i hi')
        fun τ hτ hne => ?_, ← map_mul, FreeGroup.mul_mk, List.take_succ_eq_append_getElem hi']
    rw [hf]
    rcases lt_or_gt_of_ne hne with h | h
    · exact c.mem_slit_of_mem_gap hi'.le ⟨hm.trans_le hτ.1, h⟩
    · exact hlt hi ht hs τ ⟨h, hτ.2⟩

include c in
/-- The element of the whole arc. -/
theorem hol_all (f : C(ℝ, R.space)) (hf : ∀ t, (f t).1 = X t) :
    R.hol f 0 1 = R.toPi (FreeGroup.mk w) := by
  have h1 : c.time w.length < 1 := c.time_last ▸ c.strictMono (Nat.lt_succ_self _)
  rw [c.hol_zero f hf le_rfl ⟨h1, c.time_last.ge⟩, List.take_length]
  refine c.mem_slit 1 ⟨zero_le_one, le_rfl⟩ fun i hi e => ?_
  have := c.strictMono (show i + 1 < w.length + 1 by omega)
  rw [c.time_last, ← e] at this
  exact lt_irrefl _ this

/-- The element of the arc from a parameter to its end is the word of the letters after it. -/
theorem hol_one (f : C(ℝ, R.space)) (hf : ∀ t, (f t).1 = X t) {i : ℕ} (hi : i ≤ w.length) {t : ℝ}
    (ht : t ∈ Ioo (c.time i) (c.time (i + 1))) :
    R.hol f t 1 = R.toPi (FreeGroup.mk (w.drop i)) := by
  refine mul_left_cancel (a := R.hol f 0 t) ?_
  rw [R.hol_trans, c.hol_all f hf,
    c.hol_zero f hf hi ⟨ht.1, ht.2.le⟩ (c.mem_slit_of_mem_gap hi ht), ← map_mul,
    FreeGroup.mul_mk, List.take_append_drop]

end ArcCrossings

end FurtherTheory.GoldmanTuraev

end
