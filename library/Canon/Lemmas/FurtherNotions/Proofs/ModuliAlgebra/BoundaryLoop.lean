import Canon.Lemmas.FurtherNotions.Proofs.ModuliAlgebra.OnePointValue

/-!
# A framed point that goes once round the end of a surface

The surface of a gluing pattern retracts onto a graph.  A framed point that goes round the end of
the surface, off this graph, meets the legs of the handles in the order of the boundary, so it acts
on its value by the jumps in this order and by the twist, as often as its framing turns.

## Main results

* `FurtherNotions.ModuliAlgebra.GoesRound`: the point goes once round the end.
* `FurtherNotions.ModuliAlgebra.patternValue_map_of_goesRound`: its value.
-/

open CategoryTheory MonoidalCategory Set Topology Complex
open Canon Canon.GluingPattern Canon.ListedMove
open scoped unitInterval Real

noncomputable section

namespace FurtherNotions.ModuliAlgebra

/-- The graph in the surface of a gluing pattern onto which it retracts, in the positions of its
points: the middles of the `2 n` legs below height `1`, and the segment that joins their tops. -/
def spine (n : ℕ) : Set ℂ :=
  {z | (∃ k : Fin (2 * n), z.re = 2 * (k : ℕ) + 1 / 2 ∧ z.im ≤ 1) ∨
    z.im = 1 ∧ 1 / 2 ≤ z.re ∧ z.re ≤ 4 * n - 3 / 2}

/-- The middle of the leg `k` is to the left of `z`, for a way to `z` that does not cross the graph
or the ray above the first leg. -/
def IsRightOf {n : ℕ} (k : Fin (2 * n)) (z : ℂ) : Prop :=
  2 * (k : ℕ) + 1 / 2 < z.re ∨ 1 < z.im ∧ 1 / 2 < z.re

/-- The number of legs to the left of `z`. -/
def gap (n : ℕ) (z : ℂ) : ℕ := {k : Fin (2 * n) | IsRightOf k z}.ncard

/-- The points to the right of a leg form an open set. -/
theorem isOpen_isRightOf {n : ℕ} (k : Fin (2 * n)) : IsOpen {z : ℂ | IsRightOf k z} :=
  (isOpen_lt continuous_const continuous_re).union
    ((isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_const continuous_re))

/-- Off the graph and the ray no leg changes its side. -/
theorem eventually_isRightOf_iff {n : ℕ} (k : Fin (2 * n)) {z : ℂ} (hz : z ∉ spine n)
    (hr : z.re ≠ 1 / 2) : ∀ᶠ w in 𝓝 z, IsRightOf k w ↔ IsRightOf k z := by
  by_cases h : IsRightOf k z
  · exact ((isOpen_isRightOf k).eventually_mem h).mono fun w hw => iff_of_true hw h
  have ho : ∀ᶠ w in 𝓝 z, ¬IsRightOf k w := by
    have hk : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
    have hk' : ((k : ℕ) : ℝ) + 1 ≤ 2 * n := by exact_mod_cast k.2
    simp only [IsRightOf, not_or, not_and, not_lt] at h ⊢
    rcases lt_or_gt_of_ne hr with hr | hr
    · filter_upwards [continuous_re.continuousAt.eventually_lt continuousAt_const hr] with w hw
      exact ⟨by linarith, fun _ => hw.le⟩
    · have hi : z.im ≤ 1 := not_lt.1 fun hi => (h.2 hi).not_gt hr
      have hk₁ : z.re < 2 * (k : ℕ) + 1 / 2 :=
        lt_of_le_of_ne h.1 fun e => hz (.inl ⟨k, e, hi⟩)
      have hi₁ : z.im < 1 := lt_of_le_of_ne hi fun e => hz (.inr ⟨e, hr.le, by linarith⟩)
      filter_upwards [continuous_re.continuousAt.eventually_lt continuousAt_const hk₁,
        continuous_im.continuousAt.eventually_lt continuousAt_const hi₁] with w hw hw'
      exact ⟨hw.le, fun h => absurd h hw'.not_gt⟩
  exact ho.mono fun w hw => iff_of_false hw h

/-- Off the graph and the ray the number of legs to the left is locally constant. -/
theorem eventually_gap_eq {n : ℕ} {z : ℂ} (hz : z ∉ spine n) (hr : z.re ≠ 1 / 2) :
    ∀ᶠ w in 𝓝 z, gap n w = gap n z :=
  (Filter.eventually_all.2 fun k => eventually_isRightOf_iff k hz hr).mono fun w hw => by
    simp only [gap, hw]

/-- A point to the left of the middle of the first leg has no legs to its left. -/
theorem gap_of_re_lt {n : ℕ} {z : ℂ} (h : z.re < 1 / 2) : gap n z = 0 := by
  refine (congrArg Set.ncard (eq_empty_iff_forall_notMem.2 fun k hk => ?_)).trans
    (Set.ncard_empty _)
  have hk' : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
  rcases hk with hk | ⟨-, hk⟩ <;> linarith

/-- A point above the graph and to the right of the ray has all `2 n` legs to its left. -/
theorem gap_of_lt_re {n : ℕ} {z : ℂ} (h : 1 / 2 < z.re) (h' : 1 < z.im) : gap n z = 2 * n := by
  rw [gap, eq_univ_of_forall (s := {k : Fin (2 * n) | IsRightOf k z}) fun k => Or.inr ⟨h', h⟩,
    Set.ncard_univ, Nat.card_fin]

/-- The number of legs to the left of a point of a leg. -/
theorem gap_of_leg {n : ℕ} (k : Fin (2 * n)) {z : ℂ} (h : 2 * (k : ℕ) < z.re)
    (h' : z.re < 2 * (k : ℕ) + 1) (hi : z.im ≤ 1) :
    gap n z = if 2 * (k : ℕ) + 1 / 2 < z.re then (k : ℕ) + 1 else k := by
  have e : ∀ j : Fin (2 * n), IsRightOf j z ↔ 2 * ((j : ℕ) : ℝ) + 1 / 2 < z.re := fun j =>
    or_iff_left fun h => h.1.not_ge hi
  simp only [gap, e]
  split_ifs with hc
  · rw [← Fin.card_Iic k, ← Set.ncard_coe_finset, Finset.coe_Iic]
    congr 1
    ext j
    simp only [mem_ofPred_eq, mem_Iic]
    refine ⟨fun hj => ?_, fun hj => ?_⟩
    · have : ((j : ℕ) : ℝ) < (k : ℕ) + 1 := by linarith
      exact Fin.le_def.2 (Nat.lt_succ_iff.1 (by exact_mod_cast this))
    · have : ((j : ℕ) : ℝ) ≤ (k : ℕ) := by exact_mod_cast Fin.le_def.1 hj
      linarith
  · rw [← Fin.card_Iio k, ← Set.ncard_coe_finset, Finset.coe_Iio]
    congr 1
    ext j
    simp only [mem_ofPred_eq, mem_Iio]
    refine ⟨fun hj => ?_, fun hj => ?_⟩
    · have : ((j : ℕ) : ℝ) < (k : ℕ) := by linarith
      exact Fin.lt_def.2 (by exact_mod_cast this)
    · have : ((j : ℕ) : ℝ) + 1 ≤ (k : ℕ) := by exact_mod_cast Fin.lt_def.1 hj
      linarith

universe v u

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]
  [BalancedBraided A] {a : Mon A} {n : ℕ} {P : Canon.GluingPattern n}
  {J : Fin n → (freeModule a ≅ freeModule a)}

/-- The loop `p` of one framed point goes once round the end of the surface, off the graph
`spine n`: it leaves the place above the first leg to the left and comes back from the right.  Its
framing turns `m` times. -/
structure GoesRound {c : P.PointFamily 1} (p : Path c c) (m : ℤ) : Prop where
  /-- It does not meet the graph. -/
  off_spine : ∀ t, P.position ((p t).point 0) ∉ spine n
  /-- It is above the first leg at both ends. -/
  re_zero : (P.position (c.point 0)).re = 1 / 2
  /-- It is not there between. -/
  re_ne : ∀ t : I, t ≠ 0 → t ≠ 1 → (P.position ((p t).point 0)).re ≠ 1 / 2
  /-- It leaves to the left. -/
  leaves : ∀ᶠ t in 𝓝[≠] (0 : I), (P.position ((p t).point 0)).re < 1 / 2
  /-- It comes back from the right. -/
  returns : ∀ᶠ t in 𝓝[≠] (1 : I), 1 / 2 < (P.position ((p t).point 0)).re
  /-- The argument of the framing grows by `m` full turns. -/
  turns : ∃ θ : I → ℝ, Continuous θ ∧ θ 1 = θ 0 + 2 * π * m ∧
    ∀ t, ∃ u : ℝ, 0 < u ∧ (p t).framing 0 = u * exp ((θ t : ℂ) * Complex.I)

omit [Category.{v} A] [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A] in
/-- After a small move a point is near the place where it lands. -/
theorem eventually_position_mem {r : ℕ} (c : P.PointFamily r) (i : Fin r) (o : Option (Fin n))
    {U : Set ℂ} (hU : P.CanLand c i o → U ∈ 𝓝 (P.landing c i o)) :
    ∀ᶠ y in 𝓝 c, y ∈ P.moveNhd c → P.jumps c y i = o → P.position (y.point i) ∈ U := by
  by_cases ho : P.CanLand c i o
  · obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hU ho)
    filter_upwards [P.eventually_dist_landing c i (lt_min hε (by norm_num : (0 : ℝ) < 1 / 2))]
      with y ⟨o', ho', hd⟩ hy hj
    obtain rfl : o = o' := hj.symm.trans (jumps_eq hy ho' (hd.trans_le ((min_le_right _ _).trans
      (by linarith [(P.isRadius_radius c).le_quarter]))))
    exact hball (hd.trans_le (min_le_left _ _))
  · exact .of_forall fun y hy hj => absurd (hj ▸ (canLand_jumps hy i).1) ho

omit [Category.{v} A] [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A] in
/-- Where a point off the graph lands across a band. -/
theorem landing_notMem_spine {c : P.PointFamily 1} {b : Fin n} (h : P.CanLand c 0 (some b))
    (hz : P.position (c.point 0) ∉ spine n) :
    P.landing c 0 (some b) ∉ spine n ∧ (P.landing c 0 (some b)).re ≠ 1 / 2 := by
  obtain ⟨hi, h1, h2⟩ := P.position_of_mem_cocore h
  obtain ⟨hi', h1', h2'⟩ := P.landing_some_bounds h
  have hs : 1 ≤ ((P.snd b : ℕ) : ℝ) := by
    exact_mod_cast (Nat.zero_le _).trans_lt (Fin.lt_def.1 (P.lt b))
  have hr : (P.landing c 0 (some b)).re = _ := P.across_re b _
  refine ⟨?_, by linarith⟩
  rintro (⟨k, hk, -⟩ | ⟨h, -⟩)
  · have e1 : ((P.snd b : ℕ) : ℝ) < (k : ℕ) + 1 := by linarith
    have e2 : ((k : ℕ) : ℝ) < (P.snd b : ℕ) + 1 := by linarith
    have e3 : (P.snd b : ℕ) < (k : ℕ) + 1 := by exact_mod_cast e1
    have e4 : (k : ℕ) < (P.snd b : ℕ) + 1 := by exact_mod_cast e2
    have e : ((k : ℕ) : ℝ) = (P.snd b : ℕ) := by exact_mod_cast (by omega : (k : ℕ) = P.snd b)
    exact hz (.inl ⟨P.fst b, by linarith, by linarith⟩)
  · linarith

/-- **The value of a loop round the end.**  If `W k` are automorphisms of the free modules, one for
each gap between the middles of the legs, that change by the jumps at the bands, then a point that
goes once round the end is multiplied by the quotient of the last and the first of them. -/
theorem patternValue_map_of_goesRound (hJ : P.JumpsExchange J)
    {W : ℕ → (freeModule a ≅ freeModule a)}
    (hW : ∀ b, W (P.snd b) = W (P.fst b + 1) ≪≫ J b ∧ W (P.snd b + 1) = W (P.fst b) ≪≫ J b)
    {c : P.PointFamily 1} {p : Path c c} {m : ℤ} (hp : GoesRound p m) :
    (patternValue J hJ 1).map (pathHom p) ≫ (onePointIso c).hom =
      (onePointIso c).hom ≫ (onLabel (freeTwist a m ≪≫ (W 0).symm ≪≫ W (2 * n))).hom := by
  obtain ⟨θ, hθ, hm, hf⟩ := hp.turns
  let z : I → ℂ := fun t => P.position ((p t).point 0)
  let Φ : I → (freeModule a ≅ freeModule a) := fun t =>
    if t = 0 then W 0 else if t = 1 then W (2 * n) else W (gap n (z t))
  have h0 : Φ 0 = W 0 := if_pos rfl
  have h1 : Φ 1 = W (2 * n) := (if_neg one_ne_zero).trans (if_pos rfl)
  have ht : toIocDiv Real.two_pi_pos (-π) (θ 1) - toIocDiv Real.two_pi_pos (-π) (θ 0) = m := by
    rw [hm, show 2 * π * m = m • (2 * π) by rw [zsmul_eq_mul, mul_comm], toIocDiv_add_zsmul]
    ring
  have hnone : ∀ s, (z s).re = 1 / 2 → ∀ t, p t ∈ P.moveNhd (p s) →
      P.jumps (p s) (p t) 0 = none := fun s hs t ht => by
    rcases h : P.jumps (p s) (p t) 0 with - | b
    · rfl
    · obtain ⟨hi, h1, h2⟩ := P.position_of_mem_cocore
        (show (p s).point 0 ∈ P.cocore b by simpa [h, CanLand] using (canLand_jumps ht 0).1)
      refine absurd (.inl ⟨P.fst b, ?_, by linarith⟩) (hp.off_spine s)
      have : ((P.fst b : ℕ) : ℝ) < 1 := by simp only [z] at hs; linarith
      have : ((P.fst b : ℕ) : ℕ) = 0 := by
        have : (P.fst b : ℕ) < 1 := by exact_mod_cast this
        omega
      rw [this]
      simpa using hs
  have key := patternValue_map_onePoint hJ p hθ hf Φ fun s => ?_
  · rwa [ht, h0, h1] at key
  by_cases hs0 : s = 0
  · subst hs0
    have hz0 : (z 0).re = 1 / 2 := by simp only [z, p.source, hp.re_zero]
    have hl := eventually_nhdsWithin_iff.1 hp.leaves
    filter_upwards [hl, isOpen_ne.eventually_mem (zero_ne_one (α := I))] with t ht ht1 hmv
    rw [hnone 0 hz0 t hmv, jumpOf, Iso.trans_refl, h0]
    by_cases h : t = 0
    · rw [h, h0]
    · exact (if_neg h).trans ((if_neg ht1).trans (congrArg W (gap_of_re_lt (ht h))))
  by_cases hs1 : s = 1
  · subst hs1
    have hz1 : (z 1).re = 1 / 2 := by simp only [z, p.target, hp.re_zero]
    have hl := eventually_nhdsWithin_iff.1 hp.returns
    have hi : ∀ᶠ t in 𝓝 (1 : I), p t ∈ P.moveNhd (p 1) → P.jumps (p 1) (p t) 0 = none →
        gap n (z t) = 2 * n ∨ t = 1 := by
      rcases n.eq_zero_or_pos with hn | hn
      · exact .of_forall fun t _ _ => .inl ((congrArg Set.ncard
          (eq_empty_of_forall_notMem fun k _ => absurd k.2 (by omega))).trans (by simp [hn]))
      · have h1 : 1 < (z 1).im := not_le.1 fun h =>
          hp.off_spine 1 (.inl ⟨⟨0, by omega⟩, hz1.trans (by simp), h⟩)
        filter_upwards [hl, p.continuous.continuousAt.eventually (eventually_position_mem (p 1) 0
          none (U := {w | 1 < w.im}) fun _ =>
            (isOpen_lt continuous_const continuous_im).mem_nhds h1)] with t ht hp hmv hj
        exact or_iff_not_imp_right.2 fun h => gap_of_lt_re (ht h) (hp hmv hj)
    filter_upwards [hi, isOpen_ne.eventually_mem (one_ne_zero (α := I))] with t ht ht0 hmv
    have hj := hnone 1 hz1 t hmv
    rw [hj, jumpOf, Iso.trans_refl, h1]
    rcases ht hmv hj with h | rfl
    · by_cases h' : t = 1
      · rw [h', h1]
      · exact (if_neg ht0).trans ((if_neg h').trans (congrArg W h))
    · exact h1
  have hz := hp.off_spine s
  have hΦ : ∀ t : I, t ≠ 0 → t ≠ 1 → Φ t = W (gap n (z t)) := fun t h h' =>
    (if_neg h).trans (if_neg h')
  have hmem : ∀ᶠ t in 𝓝 s, ∀ o, p t ∈ P.moveNhd (p s) → P.jumps (p s) (p t) 0 = o →
      gap n (z t) = gap n (P.landing (p s) 0 o) :=
    Filter.eventually_all.2 fun o => p.continuous.continuousAt.eventually
      (eventually_position_mem (p s) 0 o (U := {w | gap n w = gap n (P.landing (p s) 0 o)})
        fun ho => by
          rcases o with - | b
          · exact eventually_gap_eq hz (hp.re_ne s hs0 hs1)
          · exact eventually_gap_eq (landing_notMem_spine ho hz).1 (landing_notMem_spine ho hz).2)
  filter_upwards [hmem, isOpen_ne.eventually_mem hs0, isOpen_ne.eventually_mem hs1]
    with t ht h0 h1 hmv
  rw [hΦ t h0 h1, hΦ s hs0 hs1, ht _ hmv rfl]
  have hland := (canLand_jumps hmv 0).1
  generalize P.jumps (p s) (p t) 0 = o at hland ⊢
  rcases o with - | b
  · exact (Iso.trans_refl _).symm
  · obtain ⟨hi, a1, a2⟩ := P.position_of_mem_cocore hland
    obtain ⟨hi', b1, b2⟩ := P.landing_some_bounds hland
    have hr : (P.landing (p s) 0 (some b)).re = _ := P.across_re b _
    have hne : (z s).re ≠ 2 * (P.fst b : ℕ) + 1 / 2 := fun e =>
      hz (.inl ⟨P.fst b, e, by linarith⟩)
    rw [gap_of_leg (P.snd b) b1 b2 (by linarith), gap_of_leg (P.fst b) a1 a2 (by linarith)]
    rcases lt_or_gt_of_ne hne with h | h
    · rw [if_pos (by simp only [z] at h; linarith), if_neg h.not_gt]
      exact (hW b).2
    · rw [if_neg (by simp only [z] at h; linarith), if_pos h]
      exact (hW b).1

end FurtherNotions.ModuliAlgebra

end
