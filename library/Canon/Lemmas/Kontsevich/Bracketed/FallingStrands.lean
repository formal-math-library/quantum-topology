import Canon.Lemmas.Tangle.FramedExamples
import Canon.Lemmas.Tangle.FramingClass
import Canon.Lemmas.Tangle.LevelWords
import Canon.Lemmas.Tangle.MarkMove

/-!
# Tangles of strands that fall at constant speed

The points of a level are the points of the strands at one time, so the picture of the tangle is
read off from the order of the strands at every time.

## Main definitions

* `FurtherNotions.BracketedIntegral.Falls`: the strands of a tangle fall at constant speed.
* `FurtherNotions.BracketedIntegral.InOrder`: their order at one time.

## Main results

* `FurtherNotions.BracketedIntegral.Falls.exists_framed`: framings.
* `FurtherNotions.BracketedIntegral.Falls.isLevelWord`, `Falls.ncard_left`: a level.
* `FurtherNotions.BracketedIntegral.Falls.isWordIn_nil`: a window without double points.
* `FurtherNotions.BracketedIntegral.Falls.isWordIn_crossing`: a window with one crossing.
-/

open Set Autonomous.WordCat TangleB

namespace FurtherNotions.BracketedIntegral

/-- The strands of a tangle without circles fall at constant speed. -/
def Falls {m : ℕ} (T : TangleB m 0) : Prop :=
  ∀ i t, (T.arc i t).2.2 = T.height * (1 - t)

/-- The strands are in the order `l` at the time `t`, from left to right. -/
def InOrder {m : ℕ} (T : TangleB m 0) (l : List (Fin m)) (t : ℝ) : Prop :=
  (∀ i, i ∈ l) ∧ l.Pairwise fun i j => (T.arc i t).1 < (T.arc j t).1

namespace Falls

variable {m : ℕ} {T : TangleB m 0} (hT : Falls T)
include hT

/-- The parameter of a point is read off from its height. -/
theorem param_eq {i : Fin m} {s t : ℝ} (h : (T.arc i s).2.2 = T.height * (1 - t)) : s = t := by
  rw [hT] at h
  have := mul_left_cancel₀ T.height_pos.ne' h
  linarith

/-- A strand falls with the speed `T.height`. -/
theorem deriv_eq (i : Fin m) (t : ℝ) : (deriv (T.arc i) t).2.2 = -T.height := by
  rw [Curve.deriv_snd_snd ((T.arc_contDiff i).differentiable (by simp) t), funext (hT i)]
  exact (((hasDerivAt_id t).const_sub 1).const_mul T.height).deriv.trans (mul_neg_one _)

/-- **Falling strands carry framings** with any framing numbers. -/
theorem exists_framed (n : Fin m → ℤ) :
    ∃ L : FramedTangleB m 0, L.toTangleB = T ∧ ∀ i, L.framingNumber i = n i := by
  obtain ⟨L, hL, -, h⟩ := (FramedTangleB.blackboard T
    (fun i t _ => .inr (by rw [hT.deriv_eq]; exact neg_ne_zero.2 T.height_pos.ne'))
    fun j => j.elim0).exists_framingNumber_eq n
  exact ⟨L, hL, h⟩

/-- The points of a level, with their velocities. -/
theorem mem_levelJets_iff {t x₀ x₁ : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} : j ∈ T.levelJets x₀ x₁ (T.height * (1 - t)) ↔
      ∃ i, j = (T.arc i t, deriv (T.arc i) t) ∧ x₀ < (T.arc i t).1 ∧ (T.arc i t).1 < x₁ := by
  constructor
  · rintro ⟨⟨i, s, -, rfl⟩ | ⟨k, -⟩, hz, h0, h1⟩
    · obtain rfl := hT.param_eq hz
      exact ⟨i, rfl, h0, h1⟩
    · exact k.elim0
  · rintro ⟨i, rfl, h0, h1⟩
    exact ⟨Or.inl ⟨i, t, ht, rfl⟩, hT i t, h0, h1⟩

/-- **A level without double points** reads as falling strands. -/
theorem isLevelWord {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {l : List (Fin m)} (hl : InOrder T l t) :
    T.IsLevelWord 0 T.width (T.height * (1 - t)) (List.replicate l.length true) := by
  refine ⟨T.isClearLevel_zero_width _, l.map fun i => (T.arc i t, deriv (T.arc i) t),
    fun j => ?_, List.pairwise_map.2 hl.2, fun j hj => ?_, ?_⟩
  · rw [hT.mem_levelJets_iff ht, List.mem_map]
    constructor
    · rintro ⟨i, -, rfl⟩
      have h := T.fst_mem_Ioo_of_mem_jets (j := (T.arc i t, deriv (T.arc i) t))
        (Or.inl ⟨i, t, ht, rfl⟩)
      exact ⟨i, rfl, h⟩
    · rintro ⟨i, rfl, -⟩
      exact ⟨i, hl.1 i, rfl⟩
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hj
    exact (hT.deriv_eq i t).trans_ne (neg_ne_zero.2 T.height_pos.ne')
  · rw [jetSigns, List.map_map, eq_comm, List.eq_replicate_iff]
    refine ⟨List.length_map _, fun b hb => ?_⟩
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hb
    exact decide_eq_true ((hT.deriv_eq i t).trans_lt (neg_lt_zero.2 T.height_pos))

/-- The number of points of a level on the left of a strand is its place. -/
theorem ncard_left {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {l : List (Fin m)} (hl : InOrder T l t) {k : ℕ}
    (hk : k < l.length) :
    {q ∈ T.carrier | q.2.2 = T.height * (1 - t) ∧ q.1 < (T.arc l[k] t).1}.ncard = k := by
  obtain ⟨hl, hs⟩ := hl
  have hinj : Function.Injective fun i => T.arc i t := fun i i' h =>
    (T.arc_injective i i' t ht t ht h).1
  have hnd : l.Nodup := hs.imp fun h e => (e ▸ h).false
  have e : {q ∈ T.carrier | q.2.2 = T.height * (1 - t) ∧ q.1 < (T.arc l[k] t).1} =
      (((l.take k).map fun i => T.arc i t).toFinset : Set (ℝ × ℝ × ℝ)) := by
    ext q
    rw [Finset.mem_coe, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨hq | hq, hz, hlt⟩
      · obtain ⟨i, s, -, rfl⟩ := mem_iUnion.1 hq
        obtain rfl := hT.param_eq hz
        refine ⟨i, ?_, rfl⟩
        obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem (hl i)
        refine List.mem_take_iff_getElem.2 ⟨n, lt_min ?_ hn, rfl⟩
        by_contra h
        rcases (not_lt.1 h).eq_or_lt with rfl | h'
        · exact lt_irrefl _ hlt
        · exact lt_asymm hlt (List.pairwise_iff_getElem.1 hs k n hk hn h')
      · exact (mem_iUnion.1 hq).elim fun k _ => k.elim0
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨n, hn, rfl⟩ := List.mem_take_iff_getElem.1 hi
      exact ⟨Or.inl (mem_iUnion.2 ⟨_, t, ht, rfl⟩), hT _ t,
        List.pairwise_iff_getElem.1 hs n k _ hk (lt_min_iff.1 hn).1⟩
  rw [e, Set.ncard_coe_finset, List.toFinset_card_of_nodup
    ((hnd.sublist (List.take_sublist k l)).map hinj), List.length_map,
    List.length_take, min_eq_left hk.le]

/-- A window without double points has no crossing, maximum or minimum. -/
theorem isWordIn_nil {s s' : ℝ} (hs : 0 ≤ s) (hs' : s' ≤ 1)
    (h : ∀ t ∈ Icc s s', ∃ l, InOrder T l t) :
    T.IsWordIn 0 T.width (T.height * (1 - s')) (T.height * (1 - s)) [] [] := by
  refine TangleB.isWordIn_nil fun z hz => ⟨?_, by simp⟩
  obtain ⟨t, rfl⟩ : ∃ t, z = T.height * (1 - t) :=
    ⟨1 - z / T.height, by field_simp [T.height_pos.ne']; ring⟩
  have ht : t ∈ Icc s s' := ⟨by nlinarith [hz.2, T.height_pos], by nlinarith [hz.1, T.height_pos]⟩
  obtain ⟨l, hl⟩ := h t ht
  exact ⟨_, hT.isLevelWord ⟨hs.trans ht.1, ht.2.trans hs'⟩ hl⟩

end Falls

/-- **A crossing of two falling strands.**  Let two strands `u` and `v` lie over one point, the
strand `u` moving to the left of `v` as they fall; it passes from the bottom left to the top right,
over `v` where `p` holds. -/
theorem Falls.isWordIn_crossing {T : TangleB 2 0} (hT : Falls T) {s t₀ s' : ℝ} (hs : 0 ≤ s)
    (hs' : s' ≤ 1) (ht : t₀ ∈ Ioo s s') {u v : Fin 2} (huv : u ≠ v) {p : Bool}
    (hx : (T.arc u t₀).1 = (T.arc v t₀).1)
    (hv : (deriv (T.arc u) t₀).1 < (deriv (T.arc v) t₀).1)
    (hp : p = true ↔ (T.arc u t₀).2.1 < (T.arc v t₀).2.1)
    (h : ∀ t ∈ Icc s s', t ≠ t₀ → (T.arc u t).1 ≠ (T.arc v t).1) :
    T.IsWordIn 0 T.width (T.height * (1 - s')) (T.height * (1 - s)) []
      [⟨[], .box (p, true, true), []⟩] := by
  have h01 : t₀ ∈ Icc (0 : ℝ) 1 := ⟨hs.trans ht.1.le, ht.2.le.trans hs'⟩
  have hh := T.height_pos
  have huv' : ∀ i, i = u ∨ i = v := by omega
  have hj : ∀ i, (T.arc i t₀, deriv (T.arc i) t₀) ∈ T.jets := fun i => Or.inl ⟨i, t₀, h01, rfl⟩
  have hx' : ∀ i, (T.arc i t₀).1 = (T.arc u t₀).1 := fun i => by
    obtain rfl | rfl := huv' i
    exacts [rfl, hx.symm]
  have hneg : ∀ i, (deriv (T.arc i) t₀).2.2 < 0 := fun i =>
    (hT.deriv_eq i t₀).trans_lt (neg_lt_zero.2 hh)
  have hnone : ∀ x₀ x₁, (∀ i, ¬ (x₀ < (T.arc i t₀).1 ∧ (T.arc i t₀).1 < x₁)) →
      T.IsStrandWord x₀ x₁ (T.height * (1 - t₀)) [] := fun x₀ x₁ h =>
    ⟨[], fun j => ⟨fun h => absurd h List.not_mem_nil, fun hj => by
      obtain ⟨i, -, hi⟩ := (hT.mem_levelJets_iff h01).1 hj
      exact absurd hi (h i)⟩, List.Pairwise.nil, by simp, rfl⟩
  have hc : T.IsCross ((T.arc u t₀).1, T.height * (1 - t₀)) p true true := by
    refine ⟨_, hj u, _, hj v, Prod.ext rfl (hT u t₀), Prod.ext hx.symm (hT v t₀), fun e => huv ?_,
      fun j hj' hq => ?_, (hneg u).ne, (hneg v).ne, ?_, hp, by simpa using hneg u,
      by simpa using hneg v⟩
    · exact (T.arc_injective u v t₀ h01 t₀ h01 (Prod.ext hx (Prod.ext e
        ((hT u t₀).trans (hT v t₀).symm)))).1
    · obtain ⟨i, s, -, rfl⟩ | ⟨k, -⟩ := hj'
      · obtain rfl := hT.param_eq (congrArg Prod.snd hq)
        obtain rfl | rfl := huv' i
        exacts [Or.inl rfl, Or.inr rfl]
      · exact k.elim0
    · rw [hT.deriv_eq, hT.deriv_eq]
      exact div_lt_div_of_neg_of_lt (neg_lt_zero.2 hh) hv
  refine isWordIn_of_isItemAt (z₀ := T.height * (1 - t₀))
    ⟨by nlinarith [ht.2], by nlinarith [ht.1]⟩
    (Or.inl ⟨by simp, ⟨[], .box (p, true, true), []⟩, ⟨T.isClearLevel_zero_width _, (T.arc u t₀).1,
      (T.fst_mem_Ioo_of_mem_jets (hj u)).1, (T.fst_mem_Ioo_of_mem_jets (hj u)).2, hc,
      hnone _ _ fun i hi => hi.2.ne (hx' i), hnone _ _ fun i hi => hi.1.ne' (hx' i)⟩, rfl⟩)
    fun z hz hne => ⟨?_, by simp⟩
  obtain ⟨t, rfl⟩ : ∃ t, z = T.height * (1 - t) :=
    ⟨1 - z / T.height, by field_simp [hh.ne']; ring⟩
  have ht' : t ∈ Icc s s' := ⟨by nlinarith [hz.2], by nlinarith [hz.1]⟩
  have h01' : t ∈ Icc (0 : ℝ) 1 := ⟨hs.trans ht'.1, ht'.2.trans hs'⟩
  rcases lt_or_gt_of_ne (h t ht' fun e => hne (e ▸ rfl)) with hlt | hlt
  · exact ⟨_, hT.isLevelWord h01' (l := [u, v]) ⟨by simpa using huv', by simpa using hlt⟩⟩
  · exact ⟨_, hT.isLevelWord h01' (l := [v, u]) ⟨fun i => by simpa [or_comm] using huv' i,
      by simpa using hlt⟩⟩

end FurtherNotions.BracketedIntegral
