/-
The counts with one label that pass the finger.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Twist.Rays
import Canon.Lemmas.BorderedFloer.CodeGluing.NiceShape.Shape
import Canon.Lemmas.BorderedFloer.GeometricTwist.Generators

/-!
# Bands at the finger

With the label `3` a band leads from a generator on the near side of the finger to its copy, and
from no kept one.  With the label `2` the bands from kept generators to the far side are those of
the old code that end on the loop of the vertical axis.

## Main results

* `FloerTheory.BorderedUniqueness.labelCount_three_kept`, `labelCount_three_near`: the label `3`.
* `FloerTheory.BorderedUniqueness.labelCount_two_copy`, `labelCount_two_far`: the label `2`.
-/

open Function BorderedFloer BorderedFloer.GeometricTwist BorderedFloer.CodeGluing HeegaardFloer

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {m g n : ℕ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin g ⊕ Fin 2} {P : Finset (Fin m × ZMod 4)} {up : Fin m → Fin (g + 1)}
  (s : TwistSite p₀ edge low P n) (R : ℕ)

/-- Moving one point of a set through two maps that agree elsewhere. -/
theorem image_eq_insert_erase {α β : Type*} [DecidableEq α] [DecidableEq β] {x : Finset α}
    {f f' : α → β} (hf : Injective f) {q : α} (hq : q ∈ x)
    (heq : ∀ p ∈ x, p ≠ q → f' p = f p) :
    x.image f' = insert (f' q) ((x.image f).erase (f q)) := by
  conv_lhs => rw [← Finset.insert_erase hq]
  rw [Finset.image_insert, ← Finset.image_erase hf]
  exact congrArg _ (Finset.image_congr fun p hp =>
    heq p (Finset.mem_of_mem_erase hp) (Finset.ne_of_mem_erase hp))

/-- A generator has no other point of the loop besides a reached one. -/
theorem pos_eq_zero_of_mem {z : Finset (Fin m)} (hz : IsBorderedGenerator p₀ low up z) {k : ℕ}
    (h : 1 ≤ k) (h' : k ≤ n) (hk : s.pt k ∈ z) {p : Fin m} (hp : p ∈ z) (hne : p ≠ s.pt k) :
    s.pos p = 0 := by
  rcases s.pos_eq_zero_or p with h0 | ⟨h1, h2, e⟩
  · exact h0.1
  · exact absurd (e.symm.trans (by rw [s.eq_of_pt_mem hz h1 h2 h h' (e.symm ▸ hp) hk])) hne

/-- An old crossing of the loop is not in a generator on a side of the finger. -/
theorem old_notMem_side {side : ℕ → Fin (m + n + (R + R))} (hs : IsSide s R side) (hR : R ≤ n)
    {y : Finset (Fin m)} (hy : IsBorderedGenerator p₀ low up y) (hyr : Reached s R y) {k : ℕ}
    (h : 1 ≤ k) (h' : k ≤ n) :
    kept R (old n (s.pt k)) ∉ y.image (sideCrossing s R side) := by
  obtain ⟨i, hi, hi', hiy⟩ := exists_pt_of_reached s R hyr
  intro hm
  obtain ⟨p, hp, e⟩ := Finset.mem_image.1 hm
  rw [sideCrossing] at e
  split_ifs at e with hpos
  · exact (hs _ hpos.1 hpos.2).2.2 _ e.symm
  · obtain rfl := old_inj.1 (kept_inj.1 e)
    rw [s.eq_of_pt_mem hy h h' hi (hi'.trans hR) hp hiy, s.pos_pt hi (hi'.trans hR)] at hpos
    exact hpos ⟨hi, hi'⟩

variable (hR : R ≤ n) (hRP : (s.pt R, s.dir R) ∈ P)
  (h' : IsLoopCode (kept R (old n p₀)) (fingerEdge s R) (fingerLow s R) (fingerMarked s R))

include hR hRP h'

/-- No band with the label `3` starts at a kept generator. -/
theorem labelCount_three_kept {w : Finset (Fin (m + n))}
    (hw : IsBorderedGenerator (old n p₀) s.twistLow (s.twistUp up) w)
    {y : Finset (Fin (m + n + (R + R)))}
    (hy : IsBorderedGenerator (kept R (old n p₀)) (fingerLow s R) (fingerUp s R up) y) :
    labelCount (kept R (old n p₀)) (fingerEdge s R) (fingerMarked s R) {3} (w.image (kept R)) y =
      0 := by
  rw [labelCount_eq_band h' (Or.inr (Or.inr (Or.inl rfl))) (isBorderedGenerator_kept s R hw) hy,
    if_neg]
  rintro ⟨H, hb, he⟩
  have hm := ((bandEnds_iff h' hb (isBorderedGenerator_kept s R hw) hy (a := 3) (b := 0)
    (by decide) (by decide)).1 he).1
  have hH := lt_of_isBand_three s R hR hRP hb
  rw [ray_zero_near s R hR hH] at hm
  exact near_notMem_kept s R (by omega) hH hm

omit hRP in
/-- **From the near side the band with the label `3` leads to the copy.** -/
theorem labelCount_three_near {z : Finset (Fin m)} (hz : IsBorderedGenerator p₀ low up z)
    (hzr : Reached s R z) {w : Finset (Fin (m + n))}
    (hw : IsBorderedGenerator (old n p₀) s.twistLow (s.twistUp up) w) :
    labelCount (kept R (old n p₀)) (fingerEdge s R) (fingerMarked s R) {3}
        (z.image (sideCrossing s R (near s R))) (w.image (kept R)) =
      if w = z.image (s.mainCrossing true) then 1 else 0 := by
  classical
  obtain ⟨k, hk, hk', hkz⟩ := exists_pt_of_reached s R hzr
  have hside := isSide_near s R
  have hr0 : (ray (kept R (old n p₀)) (fingerEdge s R) 0 (k - 1)).1 = near s R k := by
    rw [ray_zero_near s R hR (by omega), Nat.sub_add_cancel hk]
  have hr3 : (ray (kept R (old n p₀)) (fingerEdge s R) 3 (k - 1)).1 = kept R (s.copy k) := by
    rw [ray_three_copy s R hR (by omega), Nat.sub_add_cancel hk]
  have hb := isBand_three s R hR (H := k - 1) (by omega)
  have hmain : s.mainCrossing true (s.pt k) = s.copy k := by
    simp [s.mainCrossing_eq, s.pos_pt hk (hk'.trans hR), hk]
  have hmove : (z.image (s.mainCrossing true)).image (kept R) = insert (kept R (s.copy k))
      ((z.image (sideCrossing s R (near s R))).erase (near s R k)) := by
    rw [Finset.image_image, image_eq_insert_erase (f' := kept R ∘ s.mainCrossing true)
      (sideCrossing_injective s R hside) hkz fun p hp hne => ?_]
    · rw [comp_apply, hmain, sideCrossing_pt s R hk hk' hR]
    · have h0 := pos_eq_zero_of_mem s hz hk (hk'.trans hR) hkz hp hne
      simp [sideCrossing, s.mainCrossing_eq, h0]
  rw [labelCount_eq_move h' (Or.inr (Or.inr (Or.inl rfl))) (isBorderedGenerator_side s R hside hz)
    (isBorderedGenerator_kept s R hw) (a := 3) (b := 0) (by decide) (by decide)
    (hb.clear (by decide)) (hr0 ▸ (side_mem_side_iff s R hside hk hk' hR).2 hkz), hr0, hr3, ← hmove]
  exact if_congr ⟨fun e => Finset.image_injective (Fin.castAdd_injective _ _) e.2,
    fun e => ⟨hb, e ▸ rfl⟩⟩ rfl rfl

omit h' in
/-- A band with the label `2` that ends on the far side passes the copies and stops before the
tip. -/
theorem exists_of_isBand_two {y : Finset (Fin m)} (hy : IsBorderedGenerator p₀ low up y)
    (hyr : Reached s R y) {H : ℕ}
    (hb : IsBand (kept R (old n p₀)) (fingerEdge s R) (fingerMarked s R) {2} H)
    (hm : (ray (kept R (old n p₀)) (fingerEdge s R) 2 H).1 ∈
      y.image (sideCrossing s R (far s R))) : ∃ H' < R, H = n + H' := by
  obtain ⟨i, hi, hi', -⟩ := exists_pt_of_reached s R hyr
  by_cases hn : H < n
  · rw [ray_two_old s R hR hn] at hm
    exact absurd hm (old_notMem_side s R (isSide_far s R) hR hy hyr (by omega) hn)
  obtain ⟨H', rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hn)
  refine ⟨H', ?_, rfl⟩
  by_contra hH
  refine hb.square_notMem 2 (Finset.mem_singleton_self _) (n + (R - 1)) (by omega) ?_
  rw [ray_two_far s R hR (by omega), oppEnd_mk_two, Nat.sub_add_cancel (hi.trans hi')]
  have := beyondFinger_last_mem s R hRP
  rwa [beyondFinger, farEnd_of_pos s (hi.trans hi')] at this

variable (h : IsLoopCode p₀ edge low P)

include h

/-- No band with the label `2` leads from a copy to the far side. -/
theorem labelCount_two_copy {z y : Finset (Fin m)} (hz : IsBorderedGenerator p₀ low up z)
    (hz0 : generatorIdem low z = 0) (hy : IsBorderedGenerator p₀ low up y) (hyr : Reached s R y) :
    labelCount (kept R (old n p₀)) (fingerEdge s R) (fingerMarked s R) {2}
      ((z.image (s.mainCrossing true)).image (kept R)) (y.image (sideCrossing s R (far s R))) =
      0 := by
  have hx := isBorderedGenerator_kept s R (s.isBorderedGenerator_image hz true)
  have hy' := isBorderedGenerator_side s R (isSide_far s R) hy
  rw [labelCount_eq_band h' (Or.inr (Or.inl rfl)) hx hy', if_neg]
  rintro ⟨H, hb, he⟩
  obtain ⟨hm, -⟩ := (bandEnds_iff h' hb hx hy' (a := 2) (b := 3) (by decide) (by decide)).1 he
  obtain ⟨H', -, rfl⟩ := exists_of_isBand_two s R hR hRP hy hyr hb
    (he.near 2 (by decide) (by decide)).1
  have hclear : ∀ l ≤ H', (ray p₀ edge 3 l).1 ≠ p₀ := by
    intro l
    induction l using Nat.strong_induction_on with
    | _ l ih =>
      intro hl e
      refine (hb.track 2 (Finset.mem_singleton_self _)).clear_right (n + l) (by omega) ?_
      rw [show (2 : ZMod 4) + 1 = 3 from rfl,
        ray_three_old s R hR h (fun i hi => ih i hi (by omega)), e]
  obtain ⟨hp, -, hlow⟩ := (ray_old_three h (i := H') fun l hl => hclear l hl.le).resolve_right
    fun e => hclear H' le_rfl (congrArg Prod.fst e)
  rw [ray_three_old s R hR h fun l hl => hclear l hl.le, kept_mem_image] at hm
  obtain ⟨p, hpz, e⟩ := Finset.mem_image.1 hm
  rw [s.mainCrossing_eq] at e
  split_ifs at e with hc
  · rcases s.pos_eq_zero_or p with h0 | ⟨h1, h2, -⟩
    · omega
    · exact s.copy_ne_old h1 h2 _ e
  · obtain rfl := old_inj.1 e
    obtain ⟨k, hk, hk', hkz⟩ := (s.generatorIdem_eq_zero_iff hz).1 hz0
    have := loop_point_unique hz hpz hkz hlow
      ((s.low_eq_zero_iff _ (s.pt_ne hk hk')).2 ⟨k, hk, hk', rfl⟩)
    rw [this, (s.low_eq_zero_iff _ (s.pt_ne hk hk')).2 ⟨k, hk, hk', rfl⟩] at hlow
    exact absurd (Sum.inr_injective hlow) (by decide)

omit hR h' h in
/-- An old band with the label `2` stops on a reached crossing. -/
theorem lt_of_isBand_two_old (hR : R ≤ n) {H : ℕ} (hb : IsBand p₀ edge P {2} H) : H < R := by
  by_contra hH
  rcases Nat.eq_zero_or_pos R with rfl | hR1
  · rw [s.pt_zero, s.dir_zero] at hRP
    exact hb.label_notMem 2 (Finset.mem_singleton_self _) hRP
  · refine hb.square_notMem 2 (Finset.mem_singleton_self _) (R - 1) (by omega) ?_
    rwa [ray_old_two s (by omega), oppEnd_mk_two, Nat.sub_add_cancel hR1]

omit h' in
/-- The old count with the label `2` is zero outside the reached generators. -/
theorem reached_of_labelCount_two {x y : Finset (Fin m)} (hx : IsBorderedGenerator p₀ low up x)
    (hy : IsBorderedGenerator p₀ low up y) (hne : labelCount p₀ edge P {2} x y ≠ 0) :
    Reached s R y := by
  rw [labelCount_eq_band h (Or.inr (Or.inl rfl)) hx hy] at hne
  split_ifs at hne with hex
  · obtain ⟨H, hb, he⟩ := hex
    have hH := lt_of_isBand_two_old s R hRP hR hb
    have hm := (he.near 2 (by decide) (by decide)).1
    rw [ray_old_two s (by omega)] at hm
    exact ⟨H + 1, Finset.mem_Icc.2 ⟨by omega, hH⟩, hm⟩
  · exact absurd rfl hne

/-- **The bands with the label `2` to the far side are the old ones.** -/
theorem labelCount_two_far (hlt : ∀ k < R, (s.pt k, s.dir k) ∉ P) {x y : Finset (Fin m)}
    (hx : IsBorderedGenerator p₀ low up x) (hy : IsBorderedGenerator p₀ low up y)
    (hyr : Reached s R y) :
    labelCount (kept R (old n p₀)) (fingerEdge s R) (fingerMarked s R) {2}
        ((x.image (s.mainCrossing false)).image (kept R))
        (y.image (sideCrossing s R (far s R))) =
      labelCount p₀ edge P {2} x y := by
  have hold : ∀ p, s.mainCrossing false p = old n p := fun p => by simp [s.mainCrossing_eq]
  have hx' := isBorderedGenerator_kept s R (s.isBorderedGenerator_image hx false)
  have hy' := isBorderedGenerator_side s R (isSide_far s R) hy
  have hinj : Injective fun p : Fin m => kept R (old n p) := fun a b e => old_inj.1 (kept_inj.1 e)
  have hximg : (x.image (s.mainCrossing false)).image (kept R) =
      x.image fun p => kept R (old n p) := by
    rw [Finset.image_image]
    exact Finset.image_congr fun p _ => congrArg (kept R) (hold p)
  have hmove : ∀ {H : ℕ}, IsBand p₀ edge P {2} H → (ray p₀ edge 3 H).1 ∈ x →
      insert (far s R (H + 1)) (((x.image (s.mainCrossing false)).image (kept R)).erase
          (kept R (old n (ray p₀ edge 3 H).1))) =
        (insert (ray p₀ edge 2 H).1 (x.erase (ray p₀ edge 3 H).1)).image
          (sideCrossing s R (far s R)) := by
    intro H hb hm
    have hH := lt_of_isBand_two_old s R hRP hR hb
    rw [Finset.image_insert, ray_old_two s (by omega),
      sideCrossing_pt s R (side := far s R) (by omega) (by omega) hR, hximg,
      ← Finset.image_erase hinj]
    refine congrArg _ (Finset.image_congr fun p hp => ?_)
    have hpne := Finset.ne_of_mem_erase hp
    have hpx := Finset.mem_of_mem_erase hp
    rw [sideCrossing, if_neg]
    intro hpos
    exact hpne (loop_point_unique hx hpx hm ((s.low_eq_zero_iff_pos fun e => hx.1 (e ▸ hpx)).2
      hpos.1) (ray_loop h (hb.clear (by decide)) le_rfl).2)
  have hray : ∀ {H : ℕ}, IsBand p₀ edge P {2} H →
      (ray (kept R (old n p₀)) (fingerEdge s R) 2 (n + H)).1 = far s R (H + 1) ∧
        (ray (kept R (old n p₀)) (fingerEdge s R) 3 (n + H)).1 =
          kept R (old n (ray p₀ edge 3 H).1) := fun {H} hb => by
    have hH := lt_of_isBand_two_old s R hRP hR hb
    rw [ray_two_far s R hR hH,
      ray_three_old s R hR h fun l hl => hb.clear (k := 3) (by decide) l hl.le]
    exact ⟨rfl, rfl⟩
  classical
  rw [labelCount_eq_band h' (Or.inr (Or.inl rfl)) hx' hy',
    labelCount_eq_band h (Or.inr (Or.inl rfl)) hx hy]
  refine if_congr ⟨fun ⟨H, hb, he⟩ => ?_, fun ⟨H, hb, he⟩ => ?_⟩ rfl rfl
  · obtain ⟨H', hH, rfl⟩ := exists_of_isBand_two s R hR hRP hy hyr hb
      (he.near 2 (by decide) (by decide)).1
    have hb' := (isBand_two_iff s R hR h hlt hH).1 hb
    obtain ⟨hm, e⟩ := (bandEnds_iff h' hb hx' hy' (a := 2) (b := 3) (by decide) (by decide)).1 he
    rw [(hray hb').2, hximg, hinj.mem_finset_image] at hm
    rw [(hray hb').1, (hray hb').2, hmove hb' hm] at e
    exact ⟨H', hb', (bandEnds_iff h hb' hx hy (a := 2) (b := 3) (by decide) (by decide)).2
      ⟨hm, Finset.image_injective (sideCrossing_injective s R (isSide_far s R)) e⟩⟩
  · have hb' := (isBand_two_iff s R hR h hlt (lt_of_isBand_two_old s R hRP hR hb)).2 hb
    obtain ⟨hm, e⟩ := (bandEnds_iff h hb hx hy (a := 2) (b := 3) (by decide) (by decide)).1 he
    refine ⟨n + H, hb', (bandEnds_iff h' hb' hx' hy' (a := 2) (b := 3) (by decide) (by decide)).2
      ⟨?_, ?_⟩⟩
    · rw [(hray hb).2, hximg, hinj.mem_finset_image]
      exact hm
    · rw [(hray hb).1, (hray hb).2, hmove hb hm, ← e]

end FloerTheory.BorderedUniqueness
