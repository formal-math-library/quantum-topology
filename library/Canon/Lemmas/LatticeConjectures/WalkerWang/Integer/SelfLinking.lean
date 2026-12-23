import Canon.Lemmas.LatticeConjectures.WalkerWang.Integer.SelfCrossing
import Canon.Lemmas.LatticeConjectures.WalkerWang.Integer.StartKernel
import Canon.Lemmas.LatticeConjectures.WalkerWang.Integer.PathPairs
import Canon.Lemmas.LatticeConjectures.WalkerWang.Integer.PlaquetteFlux

/-!
# The linking of a curve with itself

The crossings of the moving end with its own string, with a sign for the sheet, and the passages
of the end past the waiting junction add up to minus the crossing of the curve in the top sheet
with its own chain. The pairs of points of two chords are cancelled by noncrossing, the pairs of
two passages by the kernel at one side, and the pairs with the start are what the passages past
the waiting junction make up for.

## Main results

* `LatticeConjectures.PlaquetteCurves.sum_selfCrossing`: the identity.
-/

namespace LatticeConjectures.PlaquetteCurves

open CombinatorialMapB Function

universe u

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E] {Γ : CombinatorialMapB D V E F} {P : Type*}
  (L : PlaquetteCurves Γ P) (b : {dir : E → D // Γ.IsBranching dir}) (r : V → D)

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- The curve returns to its start after a positive number of chords. -/
theorem minimalPeriod_start_pos (p : P) : 0 < minimalPeriod L.next (L.start p) :=
  minimalPeriod_pos_of_mem_periodicPts
    (L.isCurveFamily.next_injective.mem_periodicPts (L.start p))

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- The entries of a curve in one round are different. -/
theorem iterate_next_ne {p : P} {i k : ℕ} (hi : i < minimalPeriod L.next (L.start p))
    (hk : k < minimalPeriod L.next (L.start p)) (h : i ≠ k) :
    L.next^[i] (L.start p) ≠ L.next^[k] (L.start p) :=
  fun e => h ((iterate_eq_iterate_iff_of_lt_minimalPeriod hi hk).1 e)

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- No entry of a curve is one of its exits. -/
theorem iterate_next_ne_chord (p : P) (i k : ℕ) :
    L.next^[i] (L.start p) ≠ L.chord (L.next^[k] (L.start p)) := fun e => by
  have h₁ : EntersAt L.chord joinPoint L.start p (L.next^[i] (L.start p)) := ⟨i, rfl⟩
  exact L.isCurveFamily.not_entersAt_chord h₁ (q := p)
    (by rw [e, L.chord_chord]; exact ⟨k, rfl⟩)

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- An entry is the other side of the exit before it. -/
theorem iterate_next_succ (p : P) (k : ℕ) :
    L.next^[k + 1] (L.start p) = joinPoint (L.chord (L.next^[k] (L.start p))) := by
  rw [iterate_succ_apply', next]

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- A passage in the top sheet has one shift, at a corner one of its two sides is on top. -/
theorem topShift_join {dir : E → D} (hdir : ∀ e, Γ.edge (dir e) = e)
    (a : Γ.SidePoint L.mid L.corner) :
    (if a.2.2.1 = true then (pointShift Γ dir a : ℤ) else 0) +
      (if (joinPoint a).2.2.1 = true then (pointShift Γ dir (joinPoint a) : ℤ) else 0) -
      (if a.2.2.1 = true then 1 else 0) - sideKernel dir a (joinPoint a) = 0 := by
  rw [sideKernel_join_dart]
  obtain ⟨d, c, t, i⟩ := a
  cases c <;> cases t <;>
    simp [pointShift, joinPoint, Γ.edge_flip_apply, dir_eq_flip_iff hdir]
  all_goals by_cases ho : dir (Γ.edge d) = d <;> simp [ho]

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- The crossings of two chords of a curve reduce to the kernel at one side. -/
theorem pairCross_overlapKernel (hr : ∀ v, Γ.vert (r v) = v) (dir : E → D) {p : P} {i k : ℕ}
    (hi : i < minimalPeriod L.next (L.start p)) (hk : k < minimalPeriod L.next (L.start p))
    (h : i ≠ k) :
    pairCross (overlapKernel Γ r dir) (L.next^[k] (L.start p), L.chord (L.next^[k] (L.start p)))
        (L.next^[i] (L.start p), L.chord (L.next^[i] (L.start p))) =
      pairCross (sideKernel dir) (L.next^[k] (L.start p), L.chord (L.next^[k] (L.start p)))
        (L.next^[i] (L.start p), L.chord (L.next^[i] (L.start p))) := by
  have h₁ := L.iterate_next_ne hi hk h
  have h₂ := L.iterate_next_ne_chord p i k
  have h₃ := L.iterate_next_ne_chord p k i
  generalize L.next^[k] (L.start p) = a at h₁ h₂ h₃
  generalize L.next^[i] (L.start p) = c at h₁ h₂ h₃
  simp only [pairCross]
  by_cases hv : Γ.vert c.1 = Γ.vert a.1
  · have hv₁ : Γ.vert (L.chord c).1 = Γ.vert a.1 := (L.chord_vert c).trans hv
    have hv₂ : Γ.vert c.1 = Γ.vert (L.chord a).1 := hv.trans (L.chord_vert a).symm
    have hv₃ : Γ.vert (L.chord c).1 = Γ.vert (L.chord a).1 :=
      hv₁.trans (L.chord_vert a).symm
    have key := chordKernel_chord L hr (a := L.chord a) (b := L.chord c) hv₃
      (fun e => h₁ (L.chord.injective e)) (by rw [L.chord_chord]; exact h₃.symm)
    rw [L.chord_chord, L.chord_chord] at key
    rw [overlapKernel_eq_add dir L.trivalent hr hv, overlapKernel_eq_add dir L.trivalent hr hv₁,
      overlapKernel_eq_add dir L.trivalent hr hv₂, overlapKernel_eq_add dir L.trivalent hr hv₃]
    linarith
  · have hv₁ : ¬Γ.vert (L.chord c).1 = Γ.vert a.1 := fun e => hv ((L.chord_vert c).symm.trans e)
    have hv₂ : ¬Γ.vert c.1 = Γ.vert (L.chord a).1 := fun e => hv (e.trans (L.chord_vert a))
    have hv₃ : ¬Γ.vert (L.chord c).1 = Γ.vert (L.chord a).1 :=
      fun e => hv₁ (e.trans (L.chord_vert a))
    have d₀ : ∀ u w : Γ.SidePoint L.mid L.corner, ¬Γ.vert w.1 = Γ.vert u.1 →
        overlapKernel Γ r dir u w = 0 ∧ sideKernel dir u w = 0 := fun u w hne =>
      ⟨overlapKernel_eq_zero dir hne, if_neg fun e => hne (by rw [e])⟩
    simp [d₀ _ _ hv, d₀ _ _ hv₁, d₀ _ _ hv₂, d₀ _ _ hv₃]

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- The crossings of a chord with itself, and the loss at the cut. -/
theorem overlapKernel_chord_self (hr : ∀ v, Γ.vert (r v) = v) (dir : E → D)
    (a : Γ.SidePoint L.mid L.corner) :
    (if a.2.2.1 = true then
        (pointShift Γ dir a : ℤ) + pointShift Γ dir (L.chord a) +
          before (hexagonKey Γ r (L.chord a)) (hexagonKey Γ r a) - 1
      else 1 - before (hexagonKey Γ r (L.chord a)) (hexagonKey Γ r a)) -
      overlapKernel Γ r dir (L.chord a) a =
    (if a.2.2.1 = true then (pointShift Γ dir a : ℤ) + pointShift Γ dir (L.chord a) - 1 else 0) -
      sideKernel dir (L.chord a) a := by
  rw [overlapKernel_eq_add dir L.trivalent hr (L.chord_vert a).symm]
  have hk : hexagonKey Γ r a ≠ hexagonKey Γ r (L.chord a) := fun e =>
    L.chord_ne a
      (hexagonKey_injective L.trivalent hr (L.chord_vert a) (L.chord_sheet a) e).symm
  simp only [chordKernel, L.chord_sheet, before]
  rcases lt_or_gt_of_ne hk with hlt | hlt <;> rcases Bool.eq_false_or_eq_true a.2.2.1 with t | t <;>
    simp [t, hlt, hlt.not_gt]
  all_goals ring

/-- The sign of the passage past the waiting junction at an entry on the middle of an edge. -/
def passSign (p : P) (x : Γ.SidePoint L.mid L.corner) : ℤ :=
  if x ≠ L.start p ∧ x.2.1 = false ∧ Γ.edge x.1 = Γ.edge (L.start p).1 then
    if decide (b.1 (Γ.edge x.1) = x.1) = L.isHigher b (L.start p) x then -1 else 1
  else 0

omit [Fintype V] [DecidableEq V] [Fintype E] in
/-- The pairs with the first entry and the last exit are cancelled by the passage. -/
theorem sideKernel_start_add_passSign {p : P} {y : Γ.SidePoint L.mid L.corner}
    (hy : y ≠ L.start p) (hy' : joinPoint y ≠ L.start p) :
    sideKernel b.1 (joinPoint (L.start p)) y -
        sideKernel b.1 (joinPoint (L.start p)) (joinPoint y) -
        sideKernel b.1 y (L.start p) + sideKernel b.1 (joinPoint y) (L.start p) +
      L.passSign b p (joinPoint y) = 0 := by
  have h0 := L.start_mid p
  have hb := b.2.1
  set s := L.start p with hs
  have hjs : y ≠ joinPoint s := fun e => hy' (by rw [e, joinPoint_joinPoint])
  have f₁ := sideKernel_join hb (a := y) (b := s) (Ne.symm hy) (Ne.symm hy')
  have f₂ := sideKernel_join hb (a := s) (b := y) hy hjs
  have hz : ∀ u w : Γ.SidePoint L.mid L.corner, u.1 ≠ w.1 → sideKernel b.1 u w = 0 :=
    fun u w h => if_neg h
  have hd₀ := joinPoint_dart_of_mid h0
  cases hc : y.2.1
  · have hc' : (joinPoint y).2.1 = false := (joinPoint_side y).trans hc
    have hd := joinPoint_dart_of_mid hc
    have hyy : y.1 ≠ (joinPoint y).1 := by rw [hd]; exact (Γ.flip_ne _).symm
    have hss : s.1 ≠ (joinPoint s).1 := by rw [hd₀]; exact (Γ.flip_ne _).symm
    by_cases h₁ : (joinPoint y).1 = (joinPoint s).1
    · have hne : y.1 ≠ (joinPoint s).1 := fun e => hyy (e.trans h₁.symm)
      have hne₂ : (joinPoint y).1 ≠ s.1 := fun e => hss (e.symm.trans h₁)
      have hsw := L.sideKernel_sub_swap b hc' ((joinPoint_side s).trans h0) h₁
        (fun e => hy (by rw [← joinPoint_joinPoint y, e, joinPoint_joinPoint]))
      rw [L.isHigher_joinPoint_left b h0] at hsw
      have he : Γ.edge (joinPoint y).1 = Γ.edge s.1 := by rw [h₁, hd₀, Γ.edge_flip_apply]
      rw [hz y (joinPoint s) hne] at f₁
      rw [hz (joinPoint s) y hne.symm] at f₂ ⊢
      rw [hz (joinPoint y) s hne₂] at f₁ ⊢
      rw [hz s (joinPoint y) hne₂.symm] at f₂
      simp only [passSign, ← hs, ne_eq, hy', not_false_eq_true, hc', he, and_self, ↓reduceIte]
      rw [he] at hsw
      split_ifs at hsw ⊢ <;> linarith
    · by_cases h₂ : (joinPoint y).1 = s.1
      · have hne : y.1 ≠ s.1 := fun e => hyy (e.trans h₂.symm)
        have hsw := L.sideKernel_sub_swap b hc' h0 h₂ hy'
        have he : Γ.edge (joinPoint y).1 = Γ.edge s.1 := by rw [h₂]
        rw [hz y s hne] at f₁ ⊢
        rw [hz s y hne.symm] at f₂
        rw [hz (joinPoint y) (joinPoint s) h₁] at f₁
        rw [hz (joinPoint s) (joinPoint y) (Ne.symm h₁)] at f₂ ⊢
        simp only [passSign, ← hs, ne_eq, hy', not_false_eq_true, hc', he, and_self, ↓reduceIte]
        rw [he] at hsw
        split_ifs at hsw ⊢ <;> linarith
      · have he : ¬Γ.edge (joinPoint y).1 = Γ.edge s.1 := fun e => by
          rcases (Γ.edge_eq_iff s.1 (joinPoint y).1).1 e.symm with e' | e'
          · exact h₂ e'
          · exact h₁ (e'.trans hd₀.symm)
        have e₁ : y.1 ≠ s.1 := fun e => he (by rw [hd, Γ.edge_flip_apply, e])
        have e₂ : y.1 ≠ (joinPoint s).1 := fun e => he (by
          rw [hd, Γ.edge_flip_apply, e, hd₀, Γ.edge_flip_apply])
        simp [passSign, ← hs, he, hz _ _ e₁, hz _ _ e₂.symm, hz _ _ h₂, hz _ _ (Ne.symm h₁)]
  · have hd := joinPoint_dart_of_corner hc
    have hpass : L.passSign b p (joinPoint y) = 0 := by simp [passSign, joinPoint_side, hc]
    rw [hpass]
    by_cases h₁ : y.1 = s.1
    · have hne : y.1 ≠ (joinPoint s).1 := by rw [h₁, hd₀]; exact (Γ.flip_ne _).symm
      rw [hz y (joinPoint s) hne, hz (joinPoint y) (joinPoint s) (by rw [hd]; exact hne)] at f₁
      rw [hz (joinPoint s) y hne.symm,
        hz (joinPoint s) (joinPoint y) (by rw [hd]; exact hne.symm)]
      linarith
    · rw [hz s y (Ne.symm h₁), hz s (joinPoint y) (by rw [hd]; exact Ne.symm h₁)] at f₂
      rw [hz y s h₁, hz (joinPoint y) s (by rw [hd]; exact h₁)]
      linarith

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- The top crossing of a curve with its chain, chord by chord. -/
theorem topFluxPotential_self (hr : ∀ v, Γ.vert (r v) = v) (dir : E → D) (p : P) :
    topFluxPotential Γ r dir (L.flux p) (chainOf Γ (L.flux p)) =
      ∑ k ∈ Finset.range (minimalPeriod L.next (L.start p)),
        if (L.next^[k] (L.start p)).2.2.1 = true then
          ∑ i ∈ Finset.range (minimalPeriod L.next (L.start p)),
            (passedKernel Γ r dir (L.chord (L.next^[i] (L.start p)))
                (L.chord (L.next^[k] (L.start p))) -
              passedKernel Γ r dir (L.next^[i] (L.start p)) (L.chord (L.next^[k] (L.start p))) -
              passedKernel Γ r dir (L.chord (L.next^[i] (L.start p))) (L.next^[k] (L.start p)) +
              passedKernel Γ r dir (L.next^[i] (L.start p)) (L.next^[k] (L.start p)))
        else 0 := by
  have hsum : ∀ f : Γ.SidePoint L.mid L.corner → ℤ, ∑ x, L.flux p x * f x =
      ∑ k ∈ Finset.range (minimalPeriod L.next (L.start p)),
        (f (L.chord (L.next^[k] (L.start p))) - f (L.next^[k] (L.start p))) := fun f => by
    have h := L.sum_flux_smul p f
    simp only [smul_eq_mul] at h
    rw [h, loop, ← List.range_map_iterate, List.map_map, Finset.sum_eq_multiset_sum,
      Finset.range_val]
    rfl
  have hpot : ∀ q, pointPotential Γ r dir (chainOf Γ (L.flux p)) q =
      ∑ i ∈ Finset.range (minimalPeriod L.next (L.start p)),
        (passedKernel Γ r dir (L.chord (L.next^[i] (L.start p))) q -
          passedKernel Γ r dir (L.next^[i] (L.start p)) q) := fun q => by
    rw [pointPotential_chainOf dir L.trivalent hr (L.flux_join p)]
    exact (Finset.sum_congr rfl fun a _ => mul_comm _ _).trans
      (hsum fun a => passedKernel Γ r dir a q)
  have h₀ := hsum fun x => if x.2.2.1 = true then
    pointPotential Γ r dir (chainOf Γ (L.flux p)) x else 0
  simp only [mul_ite, mul_zero] at h₀
  simp only [topFluxPotential, smul_eq_mul]
  rw [h₀]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [L.chord_sheet]
  split_ifs with ht
  · rw [hpot, hpot, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  · ring

omit [Fintype V] [DecidableEq V] [Fintype E] in
/-- Round a curve the kernels at one side, the shifts of the top sheet and the passages past the
waiting junction cancel. -/
theorem pathPairs_sideKernel_loop (p : P) :
    pathPairs (sideKernel b.1) (fun i => L.next^[i] (L.start p))
        (fun i => L.chord (L.next^[i] (L.start p))) (minimalPeriod L.next (L.start p)) +
      (∑ k ∈ Finset.range (minimalPeriod L.next (L.start p)),
        if (L.next^[k] (L.start p)).2.2.1 = true then
          (pointShift Γ b.1 (L.next^[k] (L.start p)) : ℤ) +
            pointShift Γ b.1 (L.chord (L.next^[k] (L.start p))) - 1
        else 0) +
      ∑ k ∈ Finset.range (minimalPeriod L.next (L.start p)),
        L.passSign b p (L.next^[k] (L.start p)) = 0 := by
  set n := minimalPeriod L.next (L.start p) with hn
  set x := fun i => L.next^[i] (L.start p) with hx
  set y := fun i => L.chord (x i) with hy
  have hsheet : ∀ k, (y k).2.2.1 = (x k).2.2.1 := fun k => L.chord_sheet _
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 :=
    ⟨n - 1, by have := L.minimalPeriod_start_pos p; omega⟩
  have hx0 : x 0 = L.start p := rfl
  have hxs : ∀ k, x (k + 1) = joinPoint (y k) := L.iterate_next_succ p
  have hlast : y m = joinPoint (x 0) := by
    have : x (m + 1) = x 0 := by
      simp only [hx, ← hm, hn, iterate_minimalPeriod, iterate_zero_apply]
    rw [← this, hxs, joinPoint_joinPoint]
  have hmid : ∀ k ∈ Finset.range m, ∀ i ∈ Finset.range k,
      pairCross (sideKernel b.1) (x (k + 1), y k) (x (i + 1), y i) = 0 := by
    intro k hk i hi
    rw [Finset.mem_range] at hk hi
    simp only [pairCross, hxs]
    have := sideKernel_join b.2.1 (a := y k) (b := y i)
      (fun e => L.iterate_next_ne (p := p) (by omega) (by omega) (Nat.ne_of_lt hi)
        (L.chord.injective e))
      (fun e => L.iterate_next_ne_chord p (k + 1) i ((hxs k).trans e.symm))
    linarith
  have hstart : ∀ k ∈ Finset.range m, sideKernel b.1 (y m) (y k) -
      sideKernel b.1 (y m) (x (k + 1)) - sideKernel b.1 (y k) (x 0) +
      sideKernel b.1 (x (k + 1)) (x 0) + L.passSign b p (x (k + 1)) = 0 := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [hlast, hxs, hx0]
    refine L.sideKernel_start_add_passSign b
      (fun e => L.iterate_next_ne_chord p 0 k e.symm) ?_
    rw [← hxs]
    exact L.iterate_next_ne (p := p) (k := 0) (by omega) (by omega) (by omega)
  have hend : sideKernel b.1 (y m) (x 0) = 0 := by
    rw [hlast, hx0]
    refine if_neg fun e => ?_
    rw [joinPoint_dart_of_mid (L.start_mid p)] at e
    exact Γ.flip_ne _ e
  have hg₀ := L.topShift_join b.2.1 (x 0)
  rw [sideKernel_join_dart, ← hlast] at hg₀
  have hm0 : (x 0).2.1 = false := L.start_mid p
  simp only [hm0, Bool.false_eq_true, false_and, ↓reduceIte, sub_zero] at hg₀
  have hg : ∀ k, (if (x (k + 1)).2.2.1 = true then (pointShift Γ b.1 (x (k + 1)) : ℤ) else 0) +
      (if (y k).2.2.1 = true then (pointShift Γ b.1 (y k) : ℤ) else 0) -
      (if (x (k + 1)).2.2.1 = true then 1 else 0) -
      sideKernel b.1 (x (k + 1)) (y k) = 0 := fun k => by
    have := L.topShift_join b.2.1 (x (k + 1))
    rwa [hxs k, joinPoint_joinPoint, ← hxs k] at this
  have hpass0 : L.passSign b p (x 0) = 0 := by simp [passSign, hx0]
  have hf : ∀ k, (if (x k).2.2.1 = true then
      (pointShift Γ b.1 (x k) : ℤ) + pointShift Γ b.1 (y k) - 1 else 0) =
      (if (x k).2.2.1 = true then (pointShift Γ b.1 (x k) : ℤ) else 0) +
        (if (y k).2.2.1 = true then (pointShift Γ b.1 (y k) : ℤ) else 0) -
        if (x k).2.2.1 = true then 1 else 0 := fun k => by
    simp only [hsheet]
    split_ifs <;> ring
  rw [hm, pathPairs_succ, hend, Finset.sum_congr rfl fun k _ => hf k,
    Finset.sum_congr rfl fun k hk => by rw [Finset.sum_eq_zero (hmid k hk)]]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have r₁ := Finset.sum_eq_zero hstart
  have r₂ := Finset.sum_eq_zero fun k (_ : k ∈ Finset.range m) => hg k
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at r₁ r₂
  rw [Finset.sum_range_succ' (fun k => L.passSign b p (x k)) m, hpass0,
    Finset.sum_range_succ' (fun k => if (x k).2.2.1 = true then (pointShift Γ b.1 (x k) : ℤ)
      else 0) m,
    Finset.sum_range_succ (fun k => if (y k).2.2.1 = true then (pointShift Γ b.1 (y k) : ℤ)
      else 0) m,
    Finset.sum_range_succ' (fun k => if (x k).2.2.1 = true then (1 : ℤ) else 0) m]
  simp only [Finset.sum_const_zero]
  linarith

omit [Fintype V] [Fintype E] in
/-- **The linking of a curve with itself**: the crossings of the end with its own string and the
passages past the waiting junction make minus the crossing of the curve in the top sheet with its
chain. -/
theorem sum_selfCrossing (hr : ∀ v, Γ.vert (r v) = v) (p : P) :
    (∑ k ∈ Finset.range (minimalPeriod L.next (L.start p)),
        ((if (L.next^[k] (L.start p)).2.2.1 = true then -L.selfCrossing r b.1 p k
          else L.selfCrossing r b.1 p k) + L.passSign b p (L.next^[k] (L.start p)))) +
      topFluxPotential Γ r b.1 (L.flux p) (chainOf Γ (L.flux p)) = 0 := by
  rw [L.topFluxPotential_self r hr b.1 p]
  set n := minimalPeriod L.next (L.start p) with hn
  set x := fun i => L.next^[i] (L.start p) with hx
  set y := fun i => L.chord (x i) with hy
  set P' := passedKernel Γ r b.1 (mid := L.mid) (corner := L.corner) with hP
  let C : ℕ → ℕ → ℤ := fun k i => P' (y i) (y k) - P' (x i) (y k) - P' (y i) (x k) + P' (x i) (x k)
  let T : ℕ → Prop := fun k => (x k).2.2.1 = true
  have hsheet : ∀ k, (y k).2.2.1 = (x k).2.2.1 := fun k => L.chord_sheet _
  have hown : ∀ k, P' (y k) (y k) = pointShift Γ b.1 (y k) ∧
      P' (x k) (x k) = pointShift Γ b.1 (x k) := fun k => by
    constructor <;>
      simp only [hP, passedKernel, ↓reduceIte, pointShift] <;>
      split_ifs <;> omega
  have hpair : ∀ k i, pairCross (overlapKernel Γ r b.1) (x k, y k) (x i, y i) =
      (if T k then 0 else C k i) + if T i then C i k else 0 := by
    intro k i
    simp only [pairCross, overlapKernel, hsheet, T, C, ← hP]
    split_ifs <;> simp_all <;> ring
  have hY : ∀ k, (if T k then -L.selfCrossing r b.1 p k else L.selfCrossing r b.1 p k) +
      (if T k then ∑ i ∈ Finset.range n, C k i else 0) =
      (∑ i ∈ Finset.range k, if T k then 0 else C k i) +
        ((if T k then (∑ i ∈ Finset.range n, C k i) -
          ((∑ i ∈ Finset.range k, C k i) + C k k) else 0) +
        ((if T k then (pointShift Γ b.1 (x k) : ℤ) + pointShift Γ b.1 (y k) +
            before (hexagonKey Γ r (y k)) (hexagonKey Γ r (x k)) - 1
          else 1 - before (hexagonKey Γ r (y k)) (hexagonKey Γ r (x k))) -
          overlapKernel Γ r b.1 (y k) (x k))) := by
    intro k
    have hs : L.selfCrossing r b.1 p k = (∑ i ∈ Finset.range k, C k i) - P' (x k) (y k) + 1 -
        before (hexagonKey Γ r (y k)) (hexagonKey Γ r (x k)) := rfl
    simp only [hs, overlapKernel, hsheet, ← hP]
    have := hown k
    rcases Bool.eq_false_or_eq_true (x k).2.2.1 with ht | ht <;> simp [T, ht, C] <;>
      linarith [this.1, this.2]
  have hlater : (∑ k ∈ Finset.range n, if T k then (∑ i ∈ Finset.range n, C k i) -
      ((∑ i ∈ Finset.range k, C k i) + C k k) else 0) =
      ∑ k ∈ Finset.range n, ∑ i ∈ Finset.range k, if T i then C i k else 0 := by
    have h₁ : ∀ k < n, (∑ i ∈ Finset.range n, C k i) -
        ((∑ i ∈ Finset.range k, C k i) + C k k) = ∑ i ∈ Finset.Ico (k + 1) n, C k i := by
      intro k hk
      rw [← Finset.sum_range_succ, Finset.sum_Ico_eq_sub _ hk]
    calc _ = ∑ k ∈ Finset.range n, ∑ i ∈ Finset.Ico (k + 1) n, if T k then C k i else 0 :=
          Finset.sum_congr rfl fun k hk => by
            rw [h₁ k (Finset.mem_range.1 hk)]
            split_ifs <;> simp
      _ = _ := Finset.sum_comm' fun k i => by
            simp only [Finset.mem_range, Finset.mem_Ico]
            omega
  have hover : pathPairs (overlapKernel Γ r b.1) x y n =
      (∑ k ∈ Finset.range n, ∑ i ∈ Finset.range k, if T k then 0 else C k i) +
        (∑ k ∈ Finset.range n, ∑ i ∈ Finset.range k, if T i then C i k else 0) -
        ∑ k ∈ Finset.range n, overlapKernel Γ r b.1 (y k) (x k) := by
    simp only [pathPairs, hpair, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hside : pathPairs (overlapKernel Γ r b.1) x y n + ∑ k ∈ Finset.range n,
      (if T k then (pointShift Γ b.1 (x k) : ℤ) + pointShift Γ b.1 (y k) +
          before (hexagonKey Γ r (y k)) (hexagonKey Γ r (x k)) - 1
        else 1 - before (hexagonKey Γ r (y k)) (hexagonKey Γ r (x k))) =
      pathPairs (sideKernel b.1) x y n + ∑ k ∈ Finset.range n,
        if T k then (pointShift Γ b.1 (x k) : ℤ) + pointShift Γ b.1 (y k) - 1 else 0 := by
    simp only [pathPairs, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have h₁ := L.overlapKernel_chord_self r hr b.1 (x k)
    have h₂ : ∑ i ∈ Finset.range k, pairCross (overlapKernel Γ r b.1) (x k, y k) (x i, y i) =
        ∑ i ∈ Finset.range k, pairCross (sideKernel b.1) (x k, y k) (x i, y i) :=
      Finset.sum_congr rfl fun i hi => L.pairCross_overlapKernel r hr b.1
        ((Finset.mem_range.1 hi).trans (Finset.mem_range.1 hk)) (Finset.mem_range.1 hk)
        (Nat.ne_of_lt (Finset.mem_range.1 hi))
    simp only [T, hy] at h₁ h₂ ⊢
    linarith
  have hmain : pathPairs (sideKernel b.1) x y n + (∑ k ∈ Finset.range n,
      if T k then (pointShift Γ b.1 (x k) : ℤ) + pointShift Γ b.1 (y k) - 1 else 0) +
      ∑ k ∈ Finset.range n, L.passSign b p (x k) = 0 :=
    L.pathPairs_sideKernel_loop b p
  rw [Finset.sum_add_distrib, add_right_comm, ← Finset.sum_add_distrib,
    Finset.sum_congr rfl fun k _ => hY k]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hlater hover hside ⊢
  linarith

end LatticeConjectures.PlaquetteCurves
