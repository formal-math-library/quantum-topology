/-
The signs of the domains of two steps: no jumps along the two curves.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.StepFar

/-!
# No jumps along the curves of two steps

Let a multi-periodic domain of two steps have no negative values.

* At the far point, with a bridge pair in the slots, it is zero at the far points, so above the
  slots and on the radius of the longitude: the jumps are opposite, and the two orders of the pair
  make both zero.
* At `w`, with a pair at the ends of the plateau and no level of a lower circle in the half turn
  above the longitude, the top of the middle slots, a generic segment through the descent and the
  sign between the strands of the pair make both jumps zero.  So its values above the slots and
  then at all far points are zero, if the basepoint of the picture is in that quadrant.

## Main results

* `KnotFloer.SurgeryFormula.IsStepSystem.bridge_signs`, `seam_signs`.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery HeegaardFloer

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

/-- Below or above the slots of a row there is no strand less than a turn above its radius. -/
theorem IsStepRow.ne_strands {q : ℕ} {ε η s₀ A B θ : ℝ} {L' L : ℤ → ℝ → ℝ} {c' c : ℤ}
    (R : IsStepRow q ε η s₀ L' L c' c A B θ) (hq : 0 < q) {s : ℝ} (h1 : A ≤ s)
    (h2 : s < A + 2 * π) (hs : s < B ∨ B + ε * q ≤ s) (j : ℤ) : s ≠ L' j θ ∧ s ≠ L j θ := by
  have key : ∀ {y : ℝ} {i : ℤ}, y - slotLevel q ε i ∈ Ico B (B + ε) → s ≠ y := fun {y i} hy e => by
    subst e
    obtain ⟨i0, i1⟩ := R.index_mem hq hy ⟨h1, h2⟩
    obtain ⟨c1, c2⟩ := (slot_cases hq R.width hy).2.2.2 i0 i1
    have : (i : ℝ) + 1 ≤ q := by exact_mod_cast i1
    have := mul_nonneg R.width.le (show (0 : ℝ) ≤ i by exact_mod_cast i0)
    rcases hs with hs | hs <;> nlinarith [R.width]
  exact ⟨key (i := j - c') (by simpa using R.cell' (j - c')),
    key (i := j - c) (by simpa using R.cell (j - c))⟩

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {Ln : Knot.Link (𝓡 3) Y 1} {t : ℕ}
  {T : Knot.Tube Ln} {φT : Fin t → E3 → Y} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [RiemannSurface S] {ι : S → Y} {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ}
  {η : ℝ} {e : ℕ} {cs : Fin e → Circle → S} {Q K C : Set S} {circ : S → Fin (t + 1)}
  {lo hi : S → ℝ} {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {qf : S → ZMod 4 → S}
  {z : Finset S} {p : S} {R : Set ℝ} {q : ℕ} {N : ℤ} {ε b' b : ℝ} {L' L : ℤ → ℝ → ℝ}
  {v' v : ℝ × ℝ} {γ' γ : Circle → S} {d r₀ : ℤ} {l₁ h₁ l₂ h₂ : ℝ}

namespace IsStepSystem

variable (D : IsStepSystem T φT ι F a₀ δ₀ σ q N ε b' b η L' L v' v γ' γ d r₀ l₁ h₁ l₂ h₂)
  [Nonempty S] {x : S} {hx : ∀ i, x ∉ circleSet (stepFamilies F v' v γ' γ i)} {f : S → ℤ}
  (hf : (D.quadruple x hx).IsMultiPeriodicDomain f)
  (hpos : ∀ u ∉ ⋃ i, circleSet (stepFamilies F v' v γ' γ i), 0 ≤ f u)
  {k' k : ℤ}
  (hk' : ∀ y, γ' (Circle.exp y) ∉
    ⋃ j ∈ {j : Fin 4 | j ≠ 1}, circleSet (stepFamilies F v' v γ' γ j) → HasJump f γ' y k')
  (hk : ∀ y, γ (Circle.exp y) ∉
    ⋃ j ∈ {j : Fin 4 | j ≠ 2}, circleSet (stepFamilies F v' v γ' γ j) → HasJump f γ y k)
  (P : IsFarPicture F cs Q K C circ lo hi ch qf z p R) (G : IsFarGap T φT ι F σ (K ∪ C) R η)
  {B : ℝ} (hrows : ∀ θ ∈ Icc (-(3 / 4) : ℝ) (-(1 / 2)), IsStepRow q ε η F.s₀ L' L 0 0 F.s₀ B θ)

include D hf hpos hk' hk P G hrows

/-- **A bridge pair at the far point**: zero at the far points and no jumps on the curves. -/
theorem bridge_signs (hd : d = 0) (hl : -(3 / 4) < l₁) (hlh : l₁ < h₁) (hh : h₁ ≤ -(1 / 2))
    (hfp : f p = 0) : (∀ u ∈ Q, f u = 0) ∧ k' = 0 ∧ k = 0 := by
  subst hd
  have hfar : ∀ u ∈ Q, f u = 0 := fun u => D.eq_zero_on_far P G hf P.base_mem
    (mem_connectedComponentIn (P.far.off P.base_mem)) hfp hpos
  refine ⟨hfar, ?_⟩
  have hl' : l₁ ∈ Icc (-(3 / 4) : ℝ) (-(1 / 2)) := ⟨hl.le, by linarith⟩
  have hh' : h₁ ∈ Icc (-(3 / 4) : ℝ) (-(1 / 2)) := ⟨by linarith, hh⟩
  have hl34 : |l₁| < 3 / 4 := abs_lt.2 ⟨hl, by linarith⟩
  have hpair : l₁ ∉ Ioo l₁ h₁ ∪ Ioo l₂ h₂ := by
    rintro (h | h)
    exacts [lt_irrefl _ h.1, (hlh.trans_le (D.zone_le.trans h.1.le)).false]
  obtain ⟨r, hr, l, h1, h2, hlev⟩ := P.exists_reach_above G D.upper.frame
  have R₁ := hrows l₁ hl'
  have htop : f (F.band F.μ (B + ε * q, l₁)) = 0 := by
    rw [D.top_eq_far G hf hrows hl' hr l h1 h2 fun y hy => (hlev y hy).1,
      (F.isBand F.μ).periodic_int]
    exact hfar _ (P.radii_far r hr).1
  have hsum := D.row_top_sub hf hk' hk R₁ hl34 (by linarith) hpair le_rfl R₁.lt_gap R₁.lt_turn
  rw [htop, D.radius_eq_zero P G hf hrows hfar hl', sub_zero] at hsum
  have hq : (q : ℤ) ≠ 0 := by exact_mod_cast D.upper.strands.pos.ne'
  exact D.jumps_eq_zero_of_orders hf hk' hk (c₁ := 0) (c₂ := 0) (by simpa using R₁)
    (by simpa using hrows h₁ hh') hlh ⟨hl34, by linarith⟩
    ⟨abs_lt.2 ⟨by linarith, by linarith⟩, by linarith⟩ hpos
    (D.radius_eq_zero P G hf hrows hfar hl') (D.radius_eq_zero P G hf hrows hfar hh')
    ((mul_eq_zero.1 hsum.symm).resolve_left hq)

/-- **A seam pair at `w`**: zero at the far points and no jumps on the curves. -/
theorem seam_signs (hd : d = 0 ∨ d = 1) (hl : l₁ = -(1 / 2)) (hh : h₁ = -(1 / 4)) {c : ℕ}
    (hc : q ≤ c) {B' : ℝ} (hB : B ≤ F.s₀ + π) (hB' : B' + ε * q ≤ F.s₀ + 2 * π)
    (R' : IsStepRow q ε η F.s₀ L' L (c + d) c (F.s₀ + π) B' (-(1 / 4)))
    (hd' : ∀ j, ∀ θ ∈ Ioo (-(1 / 2) : ℝ) (-(1 / 4)), deriv (L' j) θ < 0)
    (hdL : ∀ j, ∀ θ ∈ Ioo (-(1 / 2) : ℝ) (-(1 / 4)), deriv (L j) θ < 0)
    (hfree : ∀ i, ∀ y ∈ Icc F.s₀ (F.s₀ + π), y ∉ F.level F.μ i)
    (hquad : ∀ᶠ s in 𝓝[>] F.s₀, F.band F.μ (s, -(15 / 16)) ∈
      connectedComponentIn (univ \ (circleSet F.lower ∪ circleSet cs)) p)
    (hw : f (F.band F.μ (F.s₀, -(1 / 4))) = 0) :
    (∀ u ∈ Q, f u = 0) ∧ k' = 0 ∧ k = 0 := by
  subst hl hh
  have hq := D.upper.strands.pos
  have hqz : (0 : ℤ) < q := by exact_mod_cast hq
  have hπ := Real.pi_pos
  have hconst := D.apply_eq_of_mem_component hf
  have hout : ∀ {θ : ℝ}, θ ≤ -(1 / 2) ∨ θ = -(1 / 4) →
      θ ∉ Ioo (-(1 / 2) : ℝ) (-(1 / 4)) ∪ Ioo l₂ h₂ := by
    rintro θ h (h' | h') <;> rcases h with h | h <;>
      linarith [h'.1, h'.2, D.zone_le]
  have h35 : (-(3 / 5) : ℝ) ∈ Icc (-(3 / 4) : ℝ) (-(1 / 2)) := ⟨by norm_num, by norm_num⟩
  have R₀ := hrows _ h35
  have hεq : 0 ≤ ε * q := mul_nonneg R₀.width.le (Nat.cast_nonneg q)
  -- along the middle height up to the opposite radius
  have hmid : ∀ s ∈ Icc F.s₀ (F.s₀ + π), f (F.band F.μ (s, -(1 / 4))) = 0 := by
    intro s hs
    rw [← hw]
    refine Plus.eq_of_isPreconnected hconst ((isPreconnected_Icc (a := F.s₀) (b := s)).image
      (fun y => F.band F.μ (y, -(1 / 4))) (((F.isBand F.μ).contMDiff.continuous.comp
        (by fun_prop)).continuousOn)) ?_ ⟨s, right_mem_Icc.2 hs.1, rfl⟩
      ⟨F.s₀, left_mem_Icc.2 hs.1, rfl⟩
    rintro _ ⟨y, hy, rfl⟩ hm
    obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    have key : ∀ {u : ℝ} {j : ℤ}, u - slotLevel q ε j ∈ Ico B' (B' + ε) → y ≠ u :=
      fun {u j} hu e => by
        subst e
        obtain ⟨a₁, -, a₃, -⟩ := slot_cases hq R'.width hu
        rcases lt_or_ge j 0 with hj | hj
        · linarith [a₁ hj, hy.1]
        · linarith [a₃ hj, hy.2, hs.2, R'.lt]
    exact D.band_notMem_families (by norm_num) (by norm_num)
      (fun i => hfree i y ⟨hy.1, hy.2.trans hs.2⟩)
      (fun j => key (j := j - (c + d)) (by simpa using R'.cell' (j - (c + d))))
      (fun j => key (j := j - c) (by simpa using R'.cell (j - c))) i hi
  -- the top of the middle slots
  have hA' := hmid (F.s₀ + π) ⟨by linarith, le_rfl⟩
  have hpos' : ∀ {s θ A₁ B₁ : ℝ} {c₁ c₂ : ℤ}, IsStepRow q ε η F.s₀ L' L c₁ c₂ A₁ B₁ θ →
      |θ| < 3 / 4 → θ ≠ 0 → A₁ ≤ s → s < A₁ + η → s < A₁ + 2 * π →
      (s < B₁ ∨ B₁ + ε * q ≤ s) → 0 ≤ f (F.band F.μ (s, θ)) :=
    fun R₁ hθ h0 h1 h2 h3 hs => hpos _ fun hm => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hm
      exact D.band_notMem_families hθ.le h0 (D.row_off_level R₁ h1 h2)
        (fun j => (R₁.ne_strands hq h1 h3 hs j).1) (fun j => (R₁.ne_strands hq h1 h3 hs j).2) i hi
  have hK : 0 ≤ k' + k := by
    have e := D.row_top_sub hf hk' hk R' (by norm_num) (by norm_num) (hout (Or.inr rfl)) le_rfl
      R'.lt_gap R'.lt_turn
    rw [hA', sub_zero] at e
    have := hpos' R' (by norm_num) (by norm_num) (by linarith [R'.lt]) R'.lt_gap R'.lt_turn
      (Or.inr le_rfl)
    rw [e] at this
    exact nonneg_of_mul_nonneg_right this hqz
  -- a generic segment through the descent
  set cL := f (F.band F.μ (F.s₀, -(3 / 5))) with hcL
  have hcL0 : 0 ≤ cL := hpos' R₀ (by norm_num) (by norm_num) le_rfl (by linarith [G.pos])
    (by linarith) (Or.inl R₀.lt)
  have hvert : cL + ((c : ℤ) + d) * k' + c * k = 0 := by
    have hcount : {y : ℝ | ∃ i j θ, L' j θ = L i θ ∧ L i θ = y}.Countable := by
      refine (countable_iUnion fun i : ℤ => ((?_ : ({θ : ℝ | ∃ j, L' j θ = L i θ}).Countable).image
        (L i))).mono fun y hy => ?_
      · by_cases hi : (q : ℤ) ∣ i - r₀
        · obtain ⟨θ₁, -, u₁⟩ := D.pair.existsUnique_first i hi
          obtain ⟨θ₂, -, u₂⟩ := D.pair.existsUnique_second i hi
          refine ((countable_singleton θ₂).insert θ₁).mono ?_
          rintro θ ⟨j, hj⟩
          obtain ⟨rfl, -, hθ⟩ := D.pair.meet i j θ hj
          rcases hθ with h | h
          exacts [Or.inl (u₁ θ ⟨h, hj⟩), Or.inr (u₂ θ ⟨h, hj⟩)]
        · refine countable_empty.mono ?_
          rintro θ ⟨j, hj⟩
          exact absurd (D.pair.meet i j θ hj).2.1 hi
      · obtain ⟨i, j, θ, h1, h2⟩ := hy
        exact mem_iUnion.2 ⟨i, θ, ⟨j, h1⟩, h2⟩
    obtain ⟨s, hs, hgen⟩ := (hcount.dense_compl ℝ).inter_open_nonempty _ isOpen_Ioo
      (nonempty_Ioo.2 R₀.lt)
    have hd0 : 0 ≤ d := by omega
    have e := D.vertical_sub hf hk' hk (c' := c + d.toNat) (c := c)
      (fun θ hθ => hrows θ ⟨by linarith [hθ.1], hθ.2⟩)
      (by simpa [Int.toNat_of_nonneg hd0] using R') hB hB' hd' hdL hs
      (fun i j θ h1 h2 => hgen ⟨i, j, θ, h1, h2⟩)
    have e₁ := hmid s ⟨hs.1.le, hs.2.le.trans hB⟩
    have e₀ := D.row_sub_eq hf hk' hk R₀ (by norm_num) (by norm_num)
      (hout (Or.inl (by norm_num))) hs.1.le (by linarith [hs.2, R₀.lt_gap])
      (by linarith [hs.2, R₀.lt_turn])
      (R₀.ne_strands hq hs.1.le (by linarith [hs.2, R₀.lt_turn]) (Or.inl hs.2))
    rw [Finset.sum_eq_zero fun i _ => ?_] at e₀
    · rw [e₁, sub_eq_zero.1 e₀] at e
      push_cast [Int.toNat_of_nonneg hd0] at e
      linarith
    · rw [if_neg, if_neg, add_zero] <;> refine not_lt.2 (hs.2.le.trans ?_)
      exacts [(slot_cases hq R₀.width (R₀.cell _)).2.2.1 (by omega),
        (slot_cases hq R₀.width (R₀.cell' _)).2.2.1 (by omega)]
  have hcz : (q : ℤ) ≤ c := by exact_mod_cast hc
  -- the signs at the pair
  have hmain : k' + k = 0 ∧ cL = 0 ∧ k' = 0 ∧ k = 0 := by
    rcases hd with rfl | rfl
    · have hK0 : k' + k = 0 := by nlinarith
      have hcL' : cL = 0 := by linear_combination hvert - (c : ℤ) * hK0
      obtain ⟨h1, h2⟩ := D.jumps_eq_zero_of_orders hf hk' hk (c₁ := 0) (c₂ := c)
        (A₁ := F.s₀) (B₁ := B) (by simpa using hrows (-(1 / 2)) ⟨by norm_num, le_rfl⟩) R'
        (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ hpos
        (by
          refine Eq.trans ?_ hcL'
          refine Plus.eq_of_isPreconnected hconst ((isPreconnected_Icc (a := (-(3 / 5) : ℝ))
            (b := -(1 / 2))).image (fun θ => F.band F.μ (F.s₀, θ))
            (((F.isBand F.μ).contMDiff.continuous.comp (by fun_prop)).continuousOn)) ?_
            ⟨_, right_mem_Icc.2 (by norm_num), rfl⟩ ⟨_, left_mem_Icc.2 (by norm_num), rfl⟩
          rintro _ ⟨θ, hθ, rfl⟩ hm
          obtain ⟨i, hi⟩ := mem_iUnion.1 hm
          have hθ' : θ ∈ Icc (-(3 / 4) : ℝ) (-(1 / 2)) := ⟨by linarith [hθ.1], hθ.2⟩
          have R₁ := hrows θ hθ'
          exact D.band_notMem_families (abs_le.2 ⟨hθ'.1, by linarith [hθ.2]⟩)
            (show θ ≠ 0 by linarith [hθ.2]) (D.row_off_level R₁ le_rfl (by linarith [G.pos]))
            (fun j => (R₁.ne_strands hq le_rfl (by linarith) (Or.inl R₁.lt) j).1)
            (fun j => (R₁.ne_strands hq le_rfl (by linarith) (Or.inl R₁.lt) j).2) i hi)
        hA' hK0
      exact ⟨hK0, hcL', h1, h2⟩
    · have hlt : L' (r₀ + 1) (-(1 / 4)) < L r₀ (-(1 / 4)) := by
        have Rl := hrows (-(1 / 2)) ⟨by norm_num, le_rfl⟩
        have c1 := Rl.cell' (r₀ + 1)
        have c2 := Rl.cell r₀
        simp only [add_zero, mem_Ico] at c1 c2
        have := slotLevel_add_le hq Rl.width Rl.width_le (show r₀ < r₀ + 1 by omega)
        rcases mul_neg_iff.1 (D.pair.order r₀ (by simp)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · linarith
        · linarith
      have e := D.row_pair_nonneg hf hk' hk R' (by norm_num) (by norm_num) (hout (Or.inr rfl))
        hpos r₀
      rw [hA', if_pos hlt, zero_add] at e
      have hi1 := Int.emod_lt_of_pos (r₀ - c) hqz
      have hK0 : k' + k = 0 := by nlinarith
      rw [hK0, mul_zero, zero_add] at e
      have h2 : cL + k' = 0 := by linear_combination hvert - (c : ℤ) * hK0
      exact ⟨hK0, by omega, by omega, by omega⟩
  obtain ⟨hK0, hcL', h1, h2⟩ := hmain
  refine ⟨fun u hu => ?_, h1, h2⟩
  obtain ⟨r, hr, l, hr1, hr2, hlev⟩ := P.exists_reach_above G D.upper.frame
  have htop := D.row_top_sub hf hk' hk R₀ (by norm_num) (by norm_num)
    (hout (Or.inl (by norm_num))) le_rfl R₀.lt_gap R₀.lt_turn
  rw [hK0, mul_zero, D.top_eq_far G hf hrows h35 hr l hr1 hr2 fun y hy => (hlev y hy).1,
    ← hcL, hcL', sub_zero] at htop
  exact D.eq_zero_on_far P G hf
    (by rw [(F.isBand F.μ).periodic_int]; exact (P.radii_far r hr).1)
    (P.far_mem_component hquad (by linarith [G.pos]) hlev) htop hpos hu

end IsStepSystem

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
