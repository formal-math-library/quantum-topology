/-
Rows of corners over the angles at which a region reaches an end.
-/
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Nice.CornerBeads

/-!
# The short curves over one end

An open periodic set of angles bounded by finitely many lines, each of which has the set on one
side only, consists of gaps between neighbouring lines, which are uniformly apart.  In each gap
equally spaced ovals of alternate kinds run from one line to the other, the first and the last of
the kind opposite to their line, and their dips add up to one dip.

## Main results

* `FarFloer.Sutured.exists_cornerLayout`: the layout over one end.
-/

noncomputable section

open Set Filter Function Topology Real

namespace FarFloer.Sutured

namespace Gaps

variable (line : Bool → Finset ℝ) (inside : Set ℝ)

/-- The angles of the lines, with their turns. -/
def lineSet : Set ℝ := {x | ∃ c, ∃ a ∈ line c, Circle.exp x = Circle.exp a}

/-- An interval of angles inside between two lines. -/
def IsGap (u v : ℝ) : Prop := u ∈ lineSet line ∧ v ∈ lineSet line ∧ u < v ∧ Ioo u v ⊆ inside

variable {line inside}

theorem lineSet_add {x : ℝ} (hx : x ∈ lineSet line) (k : ℤ) : x + k * (2 * π) ∈ lineSet line := by
  obtain ⟨c, a, ha, he⟩ := hx
  exact ⟨c, a, ha, by rw [Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one, he]⟩

theorem finite_lineSet_inter (p q : ℝ) : (lineSet line ∩ Icc p q).Finite := by
  refine ((Finset.finite_toSet (line false ∪ line true)).biUnion fun a _ =>
    (Set.finite_Icc ⌈(p - a) / (2 * π)⌉ ⌊(q - a) / (2 * π)⌋).image
      fun k : ℤ => a + k * (2 * π)).subset ?_
  rintro x ⟨⟨c, a, ha, he⟩, hp, hq⟩
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 he
  refine mem_iUnion₂.2 ⟨a, by cases c <;> simp [ha], k, ⟨?_, ?_⟩, hk.symm⟩
  · rw [Int.ceil_le, div_le_iff₀ two_pi_pos]; linarith
  · rw [Int.le_floor, le_div_iff₀ two_pi_pos]; linarith

/-- Different lines are uniformly apart. -/
theorem exists_sep : ∃ d > (0 : ℝ),
    ∀ x ∈ lineSet line, ∀ y ∈ lineSet line, x < y → d ≤ y - x := by
  have hfin := finite_lineSet_inter (line := line) 0 (3 * π)
  obtain ⟨d, ⟨hd0, hdπ⟩, hd⟩ : ∃ d ∈ Ioc (0 : ℝ) π, ∀ z ∈ (lineSet line ∩ Icc 0 (3 * π)) ×ˢ
      (lineSet line ∩ Icc 0 (3 * π)), z.1 < z.2 → d ≤ z.2 - z.1 := by
    have hA := ((hfin.prod hfin).subset (sep_subset _ fun z => z.1 < z.2)).image
      fun z : ℝ × ℝ => z.2 - z.1
    obtain ⟨d, hd, hmin⟩ := Set.exists_min_image _ id (hA.insert π) (insert_nonempty _ _)
    refine ⟨d, ⟨?_, hmin π (mem_insert _ _)⟩, fun z hz hlt => hmin _ (Or.inr ⟨z, ⟨hz, hlt⟩, rfl⟩)⟩
    rcases hd with rfl | ⟨z, ⟨-, hz⟩, rfl⟩
    · exact pi_pos
    · exact sub_pos.2 hz
  refine ⟨d, hd0, fun x hx y hy hxy => ?_⟩
  by_contra! hlt
  set k := toIcoDiv two_pi_pos 0 x
  have hm := toIcoMod_mem_Ico two_pi_pos 0 x
  rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul] at hm
  have := hd (x + ((-k : ℤ) : ℝ) * (2 * π), y + ((-k : ℤ) : ℝ) * (2 * π))
    ⟨⟨lineSet_add hx _, ?_⟩, ⟨lineSet_add hy _, ?_⟩⟩ (by simpa using hxy)
  · simp only at this; linarith
  · push_cast; exact ⟨by linarith [hm.1], by linarith [hm.2, pi_pos]⟩
  · push_cast; exact ⟨by linarith [hm.1], by linarith [hm.2, pi_pos]⟩

section

variable (ho : IsOpen inside) (hper : ∀ θ, θ + 2 * π ∈ inside ↔ θ ∈ inside)
  (hfr : ∀ θ, θ ∈ frontier inside ↔ θ ∈ lineSet line) (hreg : interior (closure inside) = inside)

include ho hfr in
theorem notMem_inside {x : ℝ} (hx : x ∈ lineSet line) : x ∉ inside := by
  have h := (hfr x).2 hx
  rw [ho.frontier_eq] at h
  exact h.2

include hper in
theorem IsGap.shift {u v : ℝ} (h : IsGap line inside u v) (k : ℤ) :
    IsGap line inside (u + k * (2 * π)) (v + k * (2 * π)) := by
  obtain ⟨hu, hv, huv, hsub⟩ := h
  have hp : Periodic (fun θ => θ ∈ inside) (2 * π) := fun θ => propext (hper θ)
  refine ⟨lineSet_add hu k, lineSet_add hv k, by linarith, fun x hx => ?_⟩
  have := hsub (show x + ((-k : ℤ) : ℝ) * (2 * π) ∈ Ioo u v by
    push_cast; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  exact (iff_of_eq ((hp.int_mul (-k)) x)).1 this

include ho hfr hreg in
theorem IsGap.sep {d : ℝ} (hd : ∀ x ∈ lineSet line, ∀ y ∈ lineSet line, x < y → d ≤ y - x)
    {u v u' v' : ℝ} (h : IsGap line inside u v) (h' : IsGap line inside u' v') :
    (u = u' ∧ v = v') ∨ v + d ≤ u' ∨ v' + d ≤ u := by
  wlog hle : u ≤ u' generalizing u v u' v'
  · rcases this h' h (le_of_not_ge hle) with ⟨h1, h2⟩ | h1 | h1
    exacts [Or.inl ⟨h1.symm, h2.symm⟩, Or.inr (Or.inr h1), Or.inr (Or.inl h1)]
  rcases hle.lt_or_eq with hlt | rfl
  · have hvu : v ≤ u' := not_lt.1 fun hh => notMem_inside ho hfr h'.1 (h.2.2.2 ⟨hlt, hh⟩)
    rcases hvu.lt_or_eq with hh | rfl
    · exact Or.inr (Or.inl (by linarith [hd v h.2.1 u' h'.1 hh]))
    · refine absurd ?_ (notMem_inside ho hfr h.2.1)
      rw [← hreg]
      refine mem_interior.2 ⟨Ioo u v', fun x hx => ?_, isOpen_Ioo, h.2.2.1, h'.2.2.1⟩
      rcases lt_trichotomy x v with hh | rfl | hh
      · exact subset_closure (h.2.2.2 ⟨hx.1, hh⟩)
      · exact frontier_subset_closure ((hfr _).2 h.2.1)
      · exact subset_closure (h'.2.2.2 ⟨hh, hx.2⟩)
  · refine Or.inl ⟨rfl, ?_⟩
    rcases lt_trichotomy v v' with hh | hh | hh
    · exact absurd (h'.2.2.2 ⟨h.2.2.1, hh⟩) (notMem_inside ho hfr h.2.1)
    · exact hh
    · exact absurd (h.2.2.2 ⟨h'.2.2.1, hh⟩) (notMem_inside ho hfr h'.2.1)

include ho hfr in
theorem exists_isGap_of_mem (hne : inside ≠ univ) {θ : ℝ} (hθ : θ ∈ inside) :
    ∃ u v, IsGap line inside u v ∧ θ ∈ Ioo u v := by
  obtain ⟨x, hx⟩ : (lineSet line).Nonempty := by
    by_contra hem
    rcases frontier_eq_empty_iff.1 (eq_empty_of_forall_notMem (s := frontier inside)
      fun y hy => hem ⟨y, (hfr y).1 hy⟩) with h | h
    · exact (h ▸ hθ : θ ∈ (∅ : Set ℝ))
    · exact hne h
  have hshift : ∀ a, toIcoMod two_pi_pos a x ∈ lineSet line ∩ Icc a (a + 2 * π) := fun a => by
    refine ⟨?_, Ico_subset_Icc_self (toIcoMod_mem_Ico _ _ _)⟩
    rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul,
      show x - (toIcoDiv two_pi_pos a x : ℝ) * (2 * π) =
        x + ((-toIcoDiv two_pi_pos a x : ℤ) : ℝ) * (2 * π) by push_cast; ring]
    exact lineSet_add hx _
  obtain ⟨v, hv, hvmin⟩ := Set.exists_min_image _ id
    (finite_lineSet_inter (line := line) θ (θ + 2 * π)) ⟨_, hshift θ⟩
  obtain ⟨u, hu, humax⟩ := Set.exists_max_image _ id
    (finite_lineSet_inter (line := line) (θ - 2 * π) θ)
    ⟨_, by simpa only [sub_add_cancel] using hshift (θ - 2 * π)⟩
  have hn := fun y (hy : y ∈ lineSet line) => notMem_inside ho hfr hy
  have huθ : u < θ := hu.2.2.lt_of_ne fun h => hn u hu.1 (h ▸ hθ)
  have hθv : θ < v := hv.2.1.lt_of_ne fun h => hn v hv.1 (h.symm ▸ hθ)
  refine ⟨u, v, ⟨hu.1, hv.1, huθ.trans hθv, fun y hy => ?_⟩, huθ, hθv⟩
  have hnot : ∀ z ∈ Ioo u v, z ∉ lineSet line := fun z hz hzl => by
    rcases le_total θ z with h | h
    · have hle : v ≤ z := hvmin z ⟨hzl, h, hz.2.le.trans hv.2.2⟩
      linarith [hz.2]
    · have hle : z ≤ u := humax z ⟨hzl, hu.2.1.trans hz.1.le, h⟩
      linarith [hz.1]
  refine IsPreconnected.subset_left_of_subset_union (s := Ioo u v) ho
    isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure) (fun z hz => ?_)
    ⟨θ, ⟨huθ, hθv⟩, hθ⟩ isPreconnected_Ioo hy
  by_cases hz' : z ∈ closure inside
  · refine Or.inl (not_not.1 fun hzn => hnot z hz ((hfr z).1 ?_))
    rw [ho.frontier_eq]
    exact ⟨hz', hzn⟩
  · exact Or.inr hz'

include ho hfr in
/-- The closure of the inside consists of the closed gaps. -/
theorem exists_isGap_of_mem_closure {d : ℝ} (hd0 : 0 < d)
    (hd : ∀ x ∈ lineSet line, ∀ y ∈ lineSet line, x < y → d ≤ y - x) (hne : inside ≠ univ)
    {θ : ℝ} (hθ : θ ∈ closure inside) : ∃ u v, IsGap line inside u v ∧ θ ∈ Icc u v := by
  by_cases hin : θ ∈ inside
  · obtain ⟨u, v, h, hm⟩ := exists_isGap_of_mem ho hfr hne hin
    exact ⟨u, v, h, Ioo_subset_Icc_self hm⟩
  · have hl : θ ∈ lineSet line := (hfr θ).1 (by rw [ho.frontier_eq]; exact ⟨hθ, hin⟩)
    obtain ⟨y, hy, hyθ⟩ := Metric.mem_closure_iff.1 hθ d hd0
    rw [Real.dist_eq, abs_lt] at hyθ
    obtain ⟨u, v, h, hm⟩ := exists_isGap_of_mem ho hfr hne hy
    refine ⟨u, v, h, not_lt.1 fun hh => ?_, not_lt.1 fun hh => ?_⟩
    · linarith [hd θ hl u h.1 hh, hm.1, hyθ.2]
    · linarith [hd v h.2.1 θ hl hh, hm.2, hyθ.1]

include ho hper hfr hreg in
/-- Steps short enough, and of the right parity, make each gap a chain. -/
theorem exists_chain {d : ℝ} (hd0 : 0 < d)
    (hd : ∀ x ∈ lineSet line, ∀ y ∈ lineSet line, x < y → d ≤ y - x)
    {u v : ℝ} (h : IsGap line inside u v) (P : Prop) :
    ∃ c : Chain, c.start = u ∧ c.stop = v ∧ c.width ≤ d / 4 ∧ (c.steps % 2 = 0 ↔ P) := by
  classical
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 4 * (v - u) / d ≤ n := exists_nat_ge _
  set N : ℕ := 2 * (n + 1) + (if P then 0 else 1) with hN
  have hNn : (n : ℝ) ≤ N ∧ (0 : ℝ) < N := by
    constructor <;> norm_cast <;> omega
  have hw : (v - u) / N ≤ d / 4 := by
    rw [div_le_iff₀ hd0] at hn
    rw [div_le_iff₀ hNn.2]
    nlinarith [hNn.1]
  have hlen : v + d ≤ u + 2 * π := by
    rcases h.sep ho hfr hreg hd (h.shift hper 1) with ⟨h1, -⟩ | h1 | h1 <;>
      push_cast at h1 <;> linarith [pi_pos, h.2.2.1]
  refine ⟨⟨u, v, N, by exact_mod_cast hNn.2, h.2.2.1, by linarith⟩, rfl, rfl, hw, ?_⟩
  show N % 2 = 0 ↔ P
  by_cases hP : P <;> simp only [hN, if_pos, if_neg, hP, not_false_iff, iff_true, iff_false] <;>
    omega

end

theorem localDip_ge (c : Chain) (θ : ℝ) :
    cornerTop (π * (θ - c.start) / c.width) ≤ c.localDip 0 θ ∧
      cornerProfile 0 (π * (θ - c.start) / c.width) ≤ c.localDip 0 θ := by
  have h := c.weight_mem θ
  have h0 := cornerProfile_nonpos (s := 0) le_rfl zero_le_one (π * (θ - c.start) / c.width)
  have h1 : cornerProfile 0 (π * (θ - c.start) / c.width) ≤ c.localDip 0 θ := by
    rw [Chain.localDip]; nlinarith [h.2]
  exact ⟨(cornerTop_le_cornerProfile 0 _).trans h1, h1⟩

theorem dip_eq_localDip (c : Chain) (s : ℝ) {x : ℝ}
    (hx : x ∈ Icc (c.start - c.width) (c.stop + c.width)) : c.dip s x = c.localDip s x := by
  have hs : c.stop - c.start + 2 * c.width < 2 * π := c.short
  refine c.dip_of_mem s ?_
  unfold Chain.base
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

end Gaps

open Gaps in
/-- Over every open periodic set of angles which finitely many lines bound, each of them with
the set on one side only, there is a layout of short curves. -/
theorem exists_cornerLayout (line : Bool → Finset ℝ)
    (hinj : InjOn Circle.exp (↑(line false) ∪ ↑(line true) : Set ℝ))
    (hdis : Disjoint (line false) (line true)) {inside : Set ℝ} (ho : IsOpen inside)
    (hper : ∀ θ, θ + 2 * π ∈ inside ↔ θ ∈ inside)
    (hfr : ∀ θ, θ ∈ frontier inside ↔ ∃ c, ∃ a ∈ line c, Circle.exp θ = Circle.exp a)
    (hreg : interior (closure inside) = inside) : Nonempty (CornerLayout line inside) := by
  classical
  replace hfr : ∀ θ, θ ∈ frontier inside ↔ θ ∈ lineSet line := hfr
  rcases eq_or_ne inside univ with rfl | hne
  · refine Bead.nonempty_cornerLayout_univ fun c => Finset.eq_empty_of_forall_notMem fun a ha => ?_
    simpa using (hfr a).2 ⟨c, a, ha, rfl⟩
  obtain ⟨d, hd0, hd⟩ := exists_sep (line := line)
  set kindOf : ℝ → Bool := fun x => decide (∃ a ∈ line true, Circle.exp x = Circle.exp a)
  have hkindOf : ∀ {x : ℝ} {c : Bool} {a : ℝ}, a ∈ line c → Circle.exp x = Circle.exp a →
      kindOf x = c := fun {x c a} ha he => by
    cases c
    · refine decide_eq_false fun ⟨b, hb, he'⟩ => ?_
      exact Finset.disjoint_left.1 hdis ha
        (hinj (Or.inl ha) (Or.inr hb) (he.symm.trans he') ▸ hb)
    · exact decide_eq_true ⟨a, ha, he⟩
  set P : Set (ℝ × ℝ) := {p | IsGap line inside p.1 p.2 ∧ p.1 ∈ Ico 0 (2 * π)}
  have hsep := fun {u v u' v' : ℝ} (h : IsGap line inside u v) (h' : IsGap line inside u' v') =>
    h.sep ho hfr hreg hd h'
  have hP : P.Finite := by
    refine ((finite_lineSet_inter (line := line) 0 (4 * π)).prod
      (finite_lineSet_inter (line := line) 0 (4 * π))).subset fun p hp => ?_
    obtain ⟨c, hcu, hcv, -⟩ := exists_chain ho hper hfr hreg hd0 hd hp.1 True
    have := c.short
    rw [hcu, hcv] at this
    have hpos : 0 ≤ (p.2 - p.1) / (c.steps : ℝ) :=
      div_nonneg (sub_nonneg.2 hp.1.2.2.1.le) (Nat.cast_nonneg _)
    exact ⟨⟨hp.1.1, hp.2.1, by linarith [hp.2.2, pi_pos]⟩, hp.1.2.1,
      by linarith [hp.2.1, hp.1.2.2.1], by linarith [hp.2.2]⟩
  have : Fintype P := hP.fintype
  choose C hCu hCv hCw hCpar using fun p : P =>
    exists_chain ho hper hfr hreg hd0 hd p.2.1 (kindOf p.1.1 = kindOf p.1.2)
  have hgap : ∀ (p : P) (k : ℤ),
      IsGap line inside ((C p).start + k * (2 * π)) ((C p).stop + k * (2 * π)) := fun p k => by
    rw [hCu, hCv]; exact p.2.1.shift hper k
  have hgap0 : ∀ p : P, IsGap line inside (C p).start (C p).stop := fun p => by
    rw [hCu, hCv]; exact p.2.1
  -- two different gaps are apart
  have happart : ∀ (p q : P) (k : ℤ), (p = q ∧ k = 0) ∨
      (C p).stop + k * (2 * π) + d ≤ (C q).start ∨ (C q).stop + d ≤ (C p).start + k * (2 * π) := by
    intro p q k
    rcases hsep (hgap p k) (hgap0 q) with ⟨h1, h2⟩ | h | h
    · refine Or.inl ?_
      rw [hCu, hCu] at h1
      rw [hCv, hCv] at h2
      have hk : k = 0 := by
        have hl : ((-1 : ℤ) : ℝ) < k := lt_of_mul_lt_mul_right
          (by push_cast; linarith [p.2.2.2, q.2.2.1]) two_pi_pos.le
        have hu : (k : ℝ) < ((1 : ℤ) : ℝ) := lt_of_mul_lt_mul_right
          (by push_cast; linarith [p.2.2.1, q.2.2.2]) two_pi_pos.le
        rw [Int.cast_lt] at hl hu
        omega
      subst hk
      exact ⟨Subtype.ext (Prod.ext (by simpa using h1) (by simpa using h2)), rfl⟩
    exacts [Or.inr (Or.inl h), Or.inr (Or.inr h)]
  set G : ℝ → ℝ → ℝ := fun s θ => ∑ p, (C p).dip s θ with hGdef
  have hwpos := fun p => (C p).width_pos
  have hNw : ∀ p, ((C p).steps : ℝ) * (C p).width = (C p).stop - (C p).start := fun p =>
    mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (C p).steps_pos.ne')
  have hlocal : ∀ (p : P) (s θ : ℝ) (k : ℤ),
      θ + k * (2 * π) ∈ Icc ((C p).start - (C p).width) ((C p).stop + (C p).width) →
      G s θ = (C p).dip s θ := fun p s θ k hk => by
    refine Finset.sum_eq_single p (fun q _ hq => (C q).dip_eq_zero s fun k' hk' => ?_)
      (fun h => absurd (Finset.mem_univ p) h)
    rcases happart p q (k' - k) with ⟨h, -⟩ | h | h
    · exact hq h.symm
    · push_cast at h
      linarith [hk.2, hk'.1, hCw p, hCw q, hwpos p, hwpos q]
    · push_cast at h
      linarith [hk.1, hk'.2, hCw p, hCw q, hwpos p, hwpos q]
  have hG : IsDip G := by
    refine ⟨continuous_finsetSum _ fun p _ => (C p).continuous_dip, fun w hw =>
      ContDiffAt.sum fun p _ => (C p).contDiffAt_dip hw.ne', fun s θ =>
      Finset.sum_congr rfl fun p _ => (C p).dip_periodic s θ, fun s s' θ h0 h1 =>
      Finset.sum_le_sum fun p _ => (C p).dip_mono θ h0 h1, fun θ =>
      Finset.sum_eq_zero fun p _ => (C p).dip_one θ, fun θ => ?_⟩
    by_cases h : ∃ p, (C p).dip 0 θ ≠ 0
    · obtain ⟨p, hp⟩ := h
      obtain ⟨k, hk⟩ : ∃ k : ℤ, θ + k * (2 * π) ∈
          Ioo ((C p).start - (C p).width / 2) ((C p).stop + (C p).width / 2) := by
        by_contra hh
        exact hp ((C p).dip_eq_zero 0 (not_exists.1 hh))
      rw [hlocal p 0 θ k ⟨by linarith [hk.1, hwpos p], by linarith [hk.2, hwpos p]⟩]
      exact (C p).neg_one_lt_dip_zero θ
    · rw [hGdef]
      simp only [Finset.sum_eq_zero fun p _ => not_not.1 (not_exists.1 h p)]
      norm_num
  refine Bead.nonempty_cornerLayout (ι := Σ p : P, Fin ((C p).steps + 1))
    (m := fun i => (C i.1).start + (i.2 : ℕ) * (C i.1).width) (w := fun i => (C i.1).width)
    (kind := fun i => xor (decide ((i.2 : ℕ) % 2 = 0)) (kindOf i.1.1.1))
    (fun i => hwpos i.1) ?_ ?_ hG ?_ ?_ ?_
  · rintro ⟨p, j⟩ ⟨q, j'⟩ k
    have hj : ((j : ℕ) : ℝ) * (C p).width ≤ (C p).stop - (C p).start := (hNw p).subst
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_lt_succ j.isLt) (hwpos p).le)
    have hj' : ((j' : ℕ) : ℝ) * (C q).width ≤ (C q).stop - (C q).start := (hNw q).subst
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_lt_succ j'.isLt) (hwpos q).le)
    have hj0 : 0 ≤ ((j : ℕ) : ℝ) * (C p).width := mul_nonneg (Nat.cast_nonneg _) (hwpos p).le
    have hj0' : 0 ≤ ((j' : ℕ) : ℝ) * (C q).width := mul_nonneg (Nat.cast_nonneg _) (hwpos q).le
    dsimp only
    rcases happart p q k with ⟨rfl, rfl⟩ | h | h
    · have he : (C p).start + (j : ℕ) * (C p).width - ((C p).start + (j' : ℕ) * (C p).width) +
          ((0 : ℤ) : ℝ) * (2 * π) = ((((j : ℕ) : ℤ) - (j' : ℕ) : ℤ) : ℝ) * (C p).width := by
        push_cast; ring
      simp only [he, abs_mul, abs_of_pos (hwpos p), ← Int.cast_abs]
      rcases lt_trichotomy |((j : ℕ) : ℤ) - (j' : ℕ)| 1 with hlt | heq | hgt
      · rw [Int.abs_lt_one_iff] at hlt
        refine Or.inl ⟨?_, trivial⟩
        rw [Fin.ext (show (j : ℕ) = j' by omega)]
      · refine Or.inr (Or.inr ⟨?_, trivial, by rw [heq]; simp⟩)
        have := (abs_eq (zero_le_one' ℤ)).1 heq
        intro hk
        have hh : decide ((j : ℕ) % 2 = 0) = decide ((j' : ℕ) % 2 = 0) := by
          revert hk
          cases kindOf p.1.1 <;> simp
        rw [decide_eq_decide] at hh
        omega
      · refine Or.inr (Or.inl ?_)
        have : (2 : ℝ) ≤ (|((j : ℕ) : ℤ) - (j' : ℕ)| : ℤ) := by exact_mod_cast hgt
        nlinarith [hwpos p]
    · refine Or.inr (Or.inl (le_abs.2 (Or.inr ?_)))
      linarith [hCw p, hCw q]
    · refine Or.inr (Or.inl (le_abs.2 (Or.inl ?_)))
      linarith [hCw p, hCw q]
  · rintro ⟨p, j⟩ c a ha k
    have hx : a + k * (2 * π) ∈ lineSet line := lineSet_add ⟨c, a, ha, rfl⟩ k
    have hex : Circle.exp (a + k * (2 * π)) = Circle.exp a := by
      rw [Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
    have hjN : (j : ℕ) ≤ (C p).steps := Nat.le_of_lt_succ j.isLt
    have hj : ((j : ℕ) : ℝ) * (C p).width ≤ (C p).stop - (C p).start := (hNw p).subst
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hjN) (hwpos p).le)
    have hj0 : 0 ≤ ((j : ℕ) : ℝ) * (C p).width := mul_nonneg (Nat.cast_nonneg _) (hwpos p).le
    dsimp only
    have hout : a + k * (2 * π) ≤ (C p).start ∨ (C p).stop ≤ a + k * (2 * π) := by
      by_contra! h
      exact notMem_inside ho hfr hx ((hgap0 p).2.2.2 h)
    rcases hout with hle | hle
    · rcases hle.lt_or_eq with hlt | heq
      · refine Or.inr (le_abs.2 (Or.inr ?_))
        linarith [hd _ hx _ (hgap0 p).1 hlt, hCw p]
      · rcases Nat.eq_zero_or_pos (j : ℕ) with hz | hpos
        · refine Or.inl ⟨by simp [hz, heq], ?_⟩
          rw [hz, ← hkindOf ha hex, heq, hCu]
          simp
        · refine Or.inr (le_abs.2 (Or.inr ?_))
          have : (1 : ℝ) ≤ (j : ℕ) := by exact_mod_cast hpos
          nlinarith [hwpos p]
    · rcases hle.lt_or_eq with hlt | heq
      · refine Or.inr (le_abs.2 (Or.inl ?_))
        linarith [hd _ (hgap0 p).2.1 _ hx hlt, hCw p]
      · rcases hjN.lt_or_eq with hlt | hN
        · refine Or.inr (le_abs.2 (Or.inl ?_))
          have : ((j : ℕ) : ℝ) + 1 ≤ (C p).steps := by exact_mod_cast hlt
          nlinarith [hwpos p, hNw p]
        · refine Or.inl ⟨by rw [hN, ← heq]; linarith [hNw p], ?_⟩
          rw [hN, ← hkindOf ha hex, ← heq, hCv]
          have hp := hCpar p
          cases h1 : kindOf p.1.1 <;> cases h2 : kindOf p.1.2 <;> simp_all
  · intro c a ha
    refine Finset.sum_eq_zero fun p _ => ?_
    by_contra hne0
    obtain ⟨k, hk⟩ : ∃ k : ℤ, a + k * (2 * π) ∈
        Ioo ((C p).start - (C p).width / 2) ((C p).stop + (C p).width / 2) := by
      by_contra hh
      exact hne0 ((C p).dip_eq_zero 0 (not_exists.1 hh))
    have hx : a + k * (2 * π) ∈ lineSet line := lineSet_add ⟨c, a, ha, rfl⟩ k
    refine hne0 ?_
    rw [← ((C p).dip_periodic 0).int_mul k a,
      dip_eq_localDip _ 0 ⟨by linarith [hk.1, hwpos p], by linarith [hk.2, hwpos p]⟩,
      Chain.localDip]
    refine mul_eq_zero_of_right _ ?_
    rcases lt_trichotomy (a + k * (2 * π)) (C p).start with h | h | h
    · linarith [hd _ hx _ (hgap0 p).1 h, hk.1, hCw p, hwpos p]
    · rw [h, sub_self, mul_zero, zero_div]
      simpa using cornerProfile_int_mul_pi 0 0
    rcases lt_trichotomy (a + k * (2 * π)) (C p).stop with h' | h' | h'
    · exact absurd ((hgap0 p).2.2.2 ⟨h, h'⟩) (notMem_inside ho hfr hx)
    · rw [h', ← hNw p, ← mul_assoc, mul_div_cancel_right₀ _ (hwpos p).ne', mul_comm]
      exact_mod_cast cornerProfile_int_mul_pi 0 (C p).steps
    · linarith [hd _ (hgap0 p).2.1 _ hx h', hk.2, hCw p, hwpos p]
  · rintro ⟨p, j⟩ x hx
    dsimp only
    have hπ := pi_pos
    have hj : ((j : ℕ) : ℝ) * (C p).width ≤ (C p).stop - (C p).start := (hNw p).subst
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_lt_succ j.isLt) (hwpos p).le)
    have hj0 : 0 ≤ ((j : ℕ) : ℝ) * (C p).width := mul_nonneg (Nat.cast_nonneg _) (hwpos p).le
    have hb : |(C p).width / π * x| ≤ (C p).width := by
      rw [abs_mul, abs_div, abs_of_pos (hwpos p), abs_of_pos hπ, div_mul_eq_mul_div,
        div_le_iff₀ hπ]
      nlinarith [hwpos p]
    rw [abs_le] at hb
    rw [hlocal p 0 _ 0 (by simp only [Int.cast_zero, zero_mul, add_zero, mem_Icc]
                           constructor <;> linarith [hb.1, hb.2]),
      dip_eq_localDip _ 0 ⟨by linarith [hb.1], by linarith [hb.2]⟩]
    refine le_trans ?_ (localDip_ge _ _).2
    rw [show π * ((C p).start + (j : ℕ) * (C p).width + (C p).width / π * x - (C p).start) /
      (C p).width = x + ((j : ℕ) : ℤ) * π by
        have := (hwpos p).ne'; push_cast; field_simp; ring, cornerProfile_periodic]
    exact cornerTop_le_cornerProfile 0 x
  · intro θ hθ
    obtain ⟨u, v, h, hm⟩ := exists_isGap_of_mem_closure ho hfr hd0 hd hne hθ
    have hπ := pi_pos
    set l := toIcoDiv two_pi_pos 0 u
    have hu0 := toIcoMod_mem_Ico two_pi_pos 0 u
    rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul] at hu0
    let p : P := ⟨(u + ((-l : ℤ) : ℝ) * (2 * π), v + ((-l : ℤ) : ℝ) * (2 * π)),
      h.shift hper _, by push_cast; linarith [hu0.1], by push_cast; linarith [hu0.2]⟩
    set y := θ + ((-l : ℤ) : ℝ) * (2 * π) with hy
    have hyu : (C p).start ≤ y := by rw [hCu]; linarith [hm.1]
    have hyv : y ≤ (C p).stop := by rw [hCv]; linarith [hm.2]
    have hw := hwpos p
    set r := (y - (C p).start) / (C p).width with hr
    have hr0 : 0 ≤ r := div_nonneg (sub_nonneg.2 hyu) hw.le
    have hrw : r * (C p).width = y - (C p).start := div_mul_cancel₀ _ hw.ne'
    have hrN : r ≤ (C p).steps := by rw [div_le_iff₀ hw, hNw]; linarith
    set n := ⌊r + 1 / 2⌋₊ with hn
    have hn1 : (n : ℝ) ≤ r + 1 / 2 := Nat.floor_le (by linarith)
    have hn2 : r + 1 / 2 < n + 1 := Nat.lt_floor_add_one _
    have hnN : n < (C p).steps + 1 := by
      have : (n : ℝ) < ((C p).steps + 1 : ℕ) := by push_cast; linarith
      exact_mod_cast this
    have hx : |π * (r - n)| ≤ π / 2 := by
      rw [abs_mul, abs_of_pos hπ]
      nlinarith [abs_le.2 ⟨show -(1 / 2 : ℝ) ≤ r - n by linarith, show r - n ≤ 1 / 2 by linarith⟩]
    refine ⟨⟨p, ⟨n, hnN⟩⟩, π * (r - n), -l, hx, ?_, ?_⟩
    · dsimp only
      rw [← hy, div_mul_eq_mul_div, ← mul_assoc, mul_comm (C p).width π, mul_assoc,
        mul_div_cancel_left₀ _ hπ.ne']
      linarith
    · rw [← (hG.periodic 0).int_mul (-l) θ, ← hy,
        hlocal p 0 y 0 (by simp only [Int.cast_zero, zero_mul, add_zero, mem_Icc]
                           constructor <;> linarith),
        dip_eq_localDip _ 0 ⟨by linarith, by linarith⟩, Chain.localDip,
        Chain.weight_eq_one _ ⟨hyu, hyv⟩, one_mul, ← cornerProfile_zero hx,
        ← cornerProfile_periodic 0 (π * (r - n)) (n : ℤ)]
      congr 1
      rw [mul_div_assoc, ← hr]
      push_cast
      ring

end FarFloer.Sutured

end
