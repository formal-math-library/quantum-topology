/-
Strands of Legendrian curves over the disc with bands.
-/
import Canon.Lemmas.FloerApplications.Contact.BandedDisc.Disc
import Canon.Lemmas.FurtherProofs.ContactClass.SlabChart
import Canon.Lemmas.FurtherProofs.ContactClass.Slabs.Direction
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# Strands

A Legendrian curve over the disc with bands whose height has isolated critical points, none of them
over the skeleton or the middle of a band, consists of finitely many strands: on each of them the
direction is strictly monotone, and the height is a function of the direction.

## Main definitions

* `FurtherProofs.ContactClass.IsStrand`: a part of a curve with its directions and sizes.

## Main results

* `FurtherProofs.ContactClass.exists_isStrand`: near each parameter the curve is two strands.
* `FurtherProofs.ContactClass.exists_pieces`: finitely many strands suffice.
* `FurtherProofs.ContactClass.exists_graph`: a strand as a graph over its directions.
-/

open Set Function Filter Complex Topology FarFloer.Contact.BandedDisc ContactClass
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass

variable {d : ℕ} {e : Fin d × Bool → Fin (2 * d)} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] {B : BandedPlane e Y} [IsManifold (𝓡 2) ∞ Y]
  {lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ}

/-- On the interval from `a` to `b` the curve `p` in the disc with bands has the direction `y`, with
the slope that belongs to a Legendrian curve of the height `t` without critical points. -/
def IsStrand (B : BandedPlane e Y) (C : ℝ) (p : ℝ → Y) (t : ℝ → ℝ) (a b : ℝ) (y v : ℝ → ℝ) :
    Prop :=
  ContinuousOn y (Icc a b) ∧ ContinuousOn v (Ioo a b) ∧ ∀ u ∈ Ioo a b,
    HasDirection B (p u) (y u) (v u) ∧ deriv t u ≠ 0 ∧ HasDerivAt y (-(C * deriv t u) / v u) u

/-- The contraction is continuous up to the middle of a band. -/
theorem continuousOn_contraction : ContinuousOn contraction (Ico 0 5) := fun t ht => by
  rcases ht.1.eq_or_lt with rfl | h0
  · exact continuousWithinAt_contraction_zero.mono Ico_subset_Ici_self
  · exact (hasDerivAt_contraction h0 ht.2).continuousAt.continuousWithinAt

variable {C : ℝ} {p : ℝ → Y} {t : ℝ → ℝ}

omit [IsManifold (𝓡 2) ∞ Y] in
/-- A part of a strand is a strand. -/
theorem IsStrand.mono {a b a' b' : ℝ} {y v : ℝ → ℝ} (h : IsStrand B C p t a b y v) (ha : a ≤ a')
    (hb : b' ≤ b) : IsStrand B C p t a' b' y v :=
  ⟨h.1.mono (Icc_subset_Icc ha hb), h.2.1.mono (Ioo_subset_Ioo ha hb), fun u hu =>
    h.2.2 u (Ioo_subset_Ioo ha hb hu)⟩

/-- A curve in the coordinates of an end is a strand. -/
theorem isStrand_of_lift (hB : B.IsLiouville lam) {a b : ℝ} {z : ℝ → ℂ} {j : ℕ}
    (hz : ∀ r ∈ Icc a b, DifferentiableAt ℝ z r)
    (hleg : ∀ r ∈ Ioo a b,
      C * deriv t r = -lam (p r) ![mfderiv 𝓘(ℝ, ℝ) (𝓡 2) p r (1 : ℝ)])
    (h0 : ∀ r ∈ Ioo a b, 0 ≤ B.height (p r)) (ht : ∀ r ∈ Ioo a b, deriv t r ≠ 0)
    (hp : ∀ r ∈ Ioo a b, p r = B.disc (endMap d j (z r)))
    (him : ∀ r ∈ Icc a b, (z r).im ∈ Ico 0 5) (him' : ∀ r ∈ Ioo a b, 0 < (z r).im)
    (hre : ∀ r ∈ Ioo a b, (z r).im < 1 / 2 → |(z r).re| < π / (2 * d)) :
    IsStrand B C p t a b (fun r => π * j / d + contraction (z r).im * (z r).re)
      fun r => exitSize (z r).im := by
  refine ⟨continuousOn_const.add ((continuousOn_contraction.comp (f := fun r => (z r).im) ?_
    him).mul ?_), fun r hr => ?_, fun r hr => ⟨⟨j, z r, ⟨him' r hr,
      (him r (Ioo_subset_Icc_self hr)).2⟩, hre r hr, (hp r hr).symm, rfl, rfl⟩, ht r hr, ?_⟩⟩
  · exact continuous_im.comp_continuousOn fun r hr => (hz r hr).continuousAt.continuousWithinAt
  · exact continuous_re.comp_continuousOn fun r hr => (hz r hr).continuousAt.continuousWithinAt
  · exact ((hasDerivAt_exitSize (him' r hr) (him r (Ioo_subset_Icc_self hr)).2).continuousAt.comp
      (f := fun r => (z r).im) (continuous_im.continuousAt.comp
        (hz r (Ioo_subset_Icc_self hr)).continuousAt)).continuousWithinAt
  · rw [hleg r hr, neg_neg]
    exact hasDerivAt_direction hB (hz r (Ioo_subset_Icc_self hr)).hasDerivAt
      (eventually_of_mem (isOpen_Ioo.mem_nhds hr) hp)
      ⟨him' r hr, (him r (Ioo_subset_Icc_self hr)).2⟩ (hre r hr) (h0 r hr)

/-- Near each parameter a Legendrian curve in general position consists of two strands. -/
theorem exists_isStrand (hB : B.IsLiouville lam) (hC : C ≠ 0) {u : ℝ}
    (hp : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 2) ∞ p u)
    (hleg : ∀ᶠ r in 𝓝 u, C * deriv t r = -lam (p r) ![mfderiv 𝓘(ℝ, ℝ) (𝓡 2) p r (1 : ℝ)])
    (h0 : ∀ᶠ r in 𝓝 u, 0 ≤ B.height (p r)) (ht : ∀ᶠ r in 𝓝[≠] u, deriv t r ≠ 0)
    (hcrit : deriv t u = 0 → p u ∉ B.skeleton ∪ B.cocores) :
    ∃ ε > 0, (∃ y v, IsStrand B C p t u (u + ε) y v) ∧ ∃ y v, IsStrand B C p t (u - ε) u y v := by
  -- it suffices to lift the curve near `u`
  have key : ∀ {z : ℝ → ℂ} {j : ℕ}, ContDiffAt ℝ ∞ z u →
      (∀ᶠ r in 𝓝 u, p r = B.disc (endMap d j (z r))) → (z u).im ∈ Ioo 0 5 →
      (∀ᶠ r in 𝓝 u, (z r).im < 1 / 2 → |(z r).re| < π / (2 * d)) →
      ∃ ε > 0, (∃ y v, IsStrand B C p t u (u + ε) y v) ∧
        ∃ y v, IsStrand B C p t (u - ε) u y v := by
    intro z j hz hpz hu hre
    have hev := ((((((hz.of_le (m := 1) (by simp)).eventually (by simp)).and hleg).and h0).and
      hpz).and hre).and ((hz.continuousAt.eventually (continuous_im.continuousAt.eventually
        (isOpen_Ioo.mem_nhds hu))).and (eventually_nhdsWithin_iff.1 ht))
    obtain ⟨ε, hε, h⟩ := (nhds_basis_Icc_pos u).eventually_iff.1 hev
    refine ⟨ε, hε, ⟨_, _, isStrand_of_lift hB (z := z) (j := j) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩,
      ⟨_, _, isStrand_of_lift hB (z := z) (j := j) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩⟩
    all_goals
      intro r hr
      have hr' : r ∈ Icc (u - ε) (u + ε) := ⟨by linarith [hr.1], by linarith [hr.2]⟩
      obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6, h7⟩ := h hr'
      first
        | exact h1.differentiableAt (by simp)
        | exact h2
        | exact h3
        | exact h4
        | exact h5
        | exact h6.1
        | exact Ioo_subset_Ico_self h6
        | exact h7 hr.1.ne'
        | exact h7 hr.2.ne
  rcases B.exists_eq_of_nonneg h0.self_of_nhds with ⟨ζ, hζ, hpu⟩ | ⟨i, w, hw, hcos, hpu⟩
  · -- in the disc
    have hd := B.isLocalDiffeomorphAt_disc ζ (by linarith)
    obtain ⟨c, hc, hcu, hpc⟩ := exists_lift hd hp hpu.symm
    have hζ0 : ζ ≠ 0 := by
      rintro rfl
      have h1 := hleg.self_of_nhds
      rw [mfderiv_curve (hc.differentiableAt (by simp)).hasDerivAt (by rwa [hcu]) hpc, hcu, ← hpu,
        hB.apply_disc 0 (by simp; norm_num)] at h1
      exact hcrit (by simpa [hC] using h1) (Or.inl (Or.inl ⟨0, ⟨by simp, Or.inl rfl⟩, hpu⟩))
    have hn : 0 < normSq ζ := normSq_pos.2 hζ0
    have hz0 : endMap d 0 ⟨ζ.arg, 5 - normSq ζ⟩ = ζ := by
      rw [endMap, exp_add, sub_sub_cancel, ← ofReal_exp, normSq_eq_norm_sq,
        Real.log_pow, Nat.cast_two, mul_div_cancel_left₀ _ two_ne_zero,
        Real.exp_log (norm_pos_iff.2 hζ0)]
      simp
    obtain ⟨z, hz, hzu, hcz⟩ := exists_lift (isLocalDiffeomorphAt_endMap d 0
      (z := ⟨ζ.arg, 5 - normSq ζ⟩) (by simpa using hζ0)) hc.contMDiffAt (hcu.trans hz0.symm)
    refine key (j := 0) hz ?_ (by rw [hzu]; exact ⟨by simp; linarith, by simpa using hζ0⟩) ?_
    · filter_upwards [hpc, hcz] with r h1 h2 using by rw [h1, h2]
    · have : ∀ᶠ r in 𝓝 u, 1 / 2 < (z r).im := hz.continuousAt.eventually
        (continuous_im.continuousAt.eventually (lt_mem_nhds (by rw [hzu]; simp; linarith)))
      filter_upwards [this] with r hr h using absurd h hr.not_gt
  · -- in a band
    have hd := B.isLocalDiffeomorphAt_strip i w hw
    obtain ⟨c, hc, hcu, hpc⟩ := exists_lift hd hp hpu.symm
    have hband : ∀ᶠ r in 𝓝 u, c r ∈ band d :=
      hc.continuousAt.eventually ((isOpen_band d).mem_nhds (hcu ▸ hw))
    have hmem : ∀ (b : Bool) {z : ℂ}, z ∈ band d → (sideSign b : ℂ) * z ∈ band d := fun b z hz => by
      cases b
      · simpa [sideSign] using neg_mem_band hz
      · simpa [sideSign] using hz
    have hdisc : ∀ (b : Bool) {r : ℝ}, p r = B.strip i (c r) → c r ∈ band d →
        0 < ((sideSign b : ℂ) * c r).im →
        p r = B.disc (endMap d (e (i, b)) ((sideSign b : ℂ) * c r)) := fun b r h1 h2 h3 => by
      rw [B.disc_endMap (i, b) (hmem b h2) h3, ← mul_assoc, ← ofReal_mul, sideSign_mul_self,
        ofReal_one, one_mul, h1]
    by_cases hw0 : w.im = 0
    · -- in the middle of the band
      have ht0 : deriv t u ≠ 0 := fun h => hcrit h (Or.inr (mem_iUnion.2 ⟨i, w, ⟨hw, hw0⟩, hpu⟩))
      have hc' := (hc.differentiableAt (by simp)).hasDerivAt
      have hs0 : saddleProfile 0 = 0 := by
        have := saddleProfile_neg 0
        rw [neg_zero] at this
        linarith
      have him0 : (deriv c u).im ≠ 0 := fun h => by
        have h1 := hleg.self_of_nhds
        rw [mfderiv_curve hc' (by rwa [hcu]) hpc, hcu, ← hpu, hB.apply_strip i w hw hcos, h, hw0,
          hs0] at h1
        exact ht0 (by simpa [hC] using h1)
      obtain ⟨b, hb⟩ : ∃ b, 0 < ((sideSign b : ℂ) * deriv c u).im := by
        rcases lt_or_gt_of_ne him0 with h | h
        · exact ⟨false, by simpa [sideSign] using h⟩
        · exact ⟨true, by simpa [sideSign] using h⟩
      have hf : HasDerivAt (fun r => ((sideSign b : ℂ) * c r).im)
          ((sideSign b : ℂ) * deriv c u).im u :=
        imCLM.hasFDerivAt.comp_hasDerivAt u (hc'.const_mul (sideSign b : ℂ))
      have hsign := eventually_nhdsWithin_sign_eq_of_deriv_pos (x₀ := u)
        (f := fun r => ((sideSign b : ℂ) * c r).im) (by rwa [hf.deriv])
        (show ((sideSign b : ℂ) * c u).im = 0 by simp [hcu, hw0])
      have hev := (((((hc.of_le (m := 1) (by simp)).eventually (by simp)).and hleg).and h0).and
        hpc).and ((hband.and hsign).and (eventually_nhdsWithin_iff.1 ht))
      obtain ⟨ε, hε, h⟩ := (nhds_basis_Icc_pos u).eventually_iff.1 hev
      refine ⟨ε, hε, ⟨_, _, isStrand_of_lift hB (z := fun r => (sideSign b : ℂ) * c r)
        (j := e (i, b)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩, ⟨_, _, isStrand_of_lift hB
        (z := fun r => (sideSign !b : ℂ) * c r) (j := e (i, !b)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩⟩
      all_goals
        intro r hr
        have hr' : r ∈ Icc (u - ε) (u + ε) := ⟨by linarith [hr.1], by linarith [hr.2]⟩
        obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, ⟨h5, h6⟩, h7⟩ := h hr'
        have hpos : u < r → 0 < ((sideSign b : ℂ) * c r).im := fun h =>
          sign_eq_one_iff.1 (h6.trans (sign_pos (sub_pos.2 h)))
        have hneg : r < u → 0 < ((sideSign !b : ℂ) * c r).im := fun h => by
          have := sign_eq_neg_one_iff.1 (h6.trans (sign_neg (sub_neg.2 h)))
          cases b <;> simpa [sideSign] using this
        have hlt : ∀ b : Bool, ((sideSign b : ℂ) * c r).im < 5 := fun b => by
          linarith [(abs_lt.1 (hmem b h5).2).2]
        first
          | exact (h1.differentiableAt (by simp)).const_mul _
          | exact h2
          | exact h3
          | exact h7 hr.1.ne'
          | exact h7 hr.2.ne
          | exact hdisc _ h4 h5 (hpos hr.1)
          | exact hdisc _ h4 h5 (hneg hr.2)
          | exact hpos hr.1
          | exact hneg hr.2
          | exact fun _ => (hmem _ h5).1
          | exact ⟨hr.1.eq_or_lt.elim (fun h => by simp [← h, hcu, hw0]) fun h => (hpos h).le,
              hlt _⟩
          | exact ⟨hr.2.eq_or_lt.elim (fun h => by simp [h, hcu, hw0]) fun h => (hneg h).le,
              hlt _⟩
    · obtain ⟨b, hb⟩ : ∃ b, 0 < ((sideSign b : ℂ) * w).im := by
        rcases lt_or_gt_of_ne hw0 with h | h
        · exact ⟨false, by simpa [sideSign] using h⟩
        · exact ⟨true, by simpa [sideSign] using h⟩
      have hz : ContDiffAt ℝ ∞ (fun r => (sideSign b : ℂ) * c r) u := contDiffAt_const.mul hc
      have hev : ∀ᶠ r in 𝓝 u, 0 < ((sideSign b : ℂ) * c r).im := hz.continuousAt.eventually
        (continuous_im.continuousAt.eventually (lt_mem_nhds (by simpa only [hcu] using hb)))
      refine key (j := e (i, b)) hz ?_ ⟨by simpa only [hcu] using hb, ?_⟩ ?_
      · filter_upwards [hpc, hband, hev] with r h1 h2 h3 using hdisc b h1 h2 h3
      · simp only [hcu]
        linarith [(abs_lt.1 (hmem b hw).2).2]
      · filter_upwards [hband] with r hr _ using (hmem b hr).1

/-- A property of intervals that passes to smaller ones and holds on both sides of each point cuts
an interval into finitely many pieces. -/
theorem exists_pieces {P : ℝ → ℝ → Prop} (hP : ∀ a b a' b', P a b → a ≤ a' → b' ≤ b → P a' b')
    {a b : ℝ} (hab : a ≤ b) (h : ∀ u ∈ Icc a b, ∃ ε > 0, P (u - ε) u ∧ P u (u + ε)) :
    ∃ (n : ℕ) (α β : Fin n × Bool → ℝ), (∀ i, a ≤ α i ∧ α i ≤ β i ∧ β i ≤ b ∧ P (α i) (β i)) ∧
      (Pairwise fun i j => Disjoint (Ioo (α i) (β i)) (Ioo (α j) (β j))) ∧
      {u ∈ Icc a b | ∀ i, u ∉ Ioo (α i) (β i)}.Finite := by
  choose! ε hε hl hr using h
  obtain ⟨τ, hτ0, hτ, ⟨m, hm⟩, hc⟩ := exists_monotone_Icc_subset_open_cover_Icc hab
    (c := fun u : Icc a b => {r : Icc a b | (r : ℝ) ∈ Ioo (u - ε u) (u + ε u)})
    (fun u => isOpen_Ioo.preimage continuous_subtype_val) fun u _ => mem_iUnion.2
      ⟨u, by linarith [hε u u.2], by linarith [hε u u.2]⟩
  choose c hc using hc
  let μ : ℕ → ℝ := fun n => max (τ n) (min (c n) (τ (n + 1)))
  have hτ1 : ∀ n, (τ n : ℝ) ≤ τ (n + 1) := fun n => hτ n.le_succ
  have hμ : ∀ n, (τ n : ℝ) ≤ μ n ∧ μ n ≤ τ (n + 1) := fun n =>
    ⟨le_max_left _ _, max_le (hτ1 n) (min_le_right _ _)⟩
  have hend : ∀ n, (c n : ℝ) - ε (c n) < τ n ∧ (τ (n + 1) : ℝ) < c n + ε (c n) := fun n =>
    ⟨(hc n (left_mem_Icc.2 (hτ n.le_succ))).1, (hc n (right_mem_Icc.2 (hτ n.le_succ))).2⟩
  have hmem : ∀ n, (τ n : ℝ) ∈ Icc a b := fun n => (τ n).2
  have hτ' : ∀ {i j : ℕ}, i ≤ j → (τ i : ℝ) ≤ τ j := fun h => hτ h
  have h1 : ∀ n, P (τ n) (μ n) := fun n => by
    rcases le_or_gt (μ n) (c n) with h | h
    · exact hP _ _ _ _ (hl _ (c n).2) (hend n).1.le h
    · have : μ n = τ n := max_eq_left (le_of_not_gt fun h' =>
        h.not_ge ((max_eq_right h'.le).trans_le (min_le_left _ _)))
      rw [this] at h ⊢
      exact hP _ _ _ _ (hr _ (c n).2) h.le (by linarith [hend n, hτ1 n])
  have h2 : ∀ n, P (μ n) (τ (n + 1)) := fun n => by
    rcases le_or_gt (c n : ℝ) (μ n) with h | h
    · exact hP _ _ _ _ (hr _ (c n).2) h (hend n).2.le
    · have : (τ (n + 1) : ℝ) ≤ μ n := by
        rcases min_le_iff.1 (le_max_right (τ n : ℝ) (min (c n) (τ (n + 1)))) with h' | h'
        · exact absurd h' h.not_ge
        · exact h'
      exact hP _ _ _ _ (hl _ (c n).2) (by linarith [hend n, hμ n]) (this.trans h.le)
  refine ⟨m, fun i => if i.2 then μ i.1 else τ i.1, fun i => if i.2 then τ (i.1 + 1) else μ i.1,
    ?_, ?_, ?_⟩
  · rintro ⟨i, b⟩
    cases b
    · exact ⟨(hmem i).1, (hμ i).1, (hμ i).2.trans (hmem _).2, h1 i⟩
    · exact ⟨(hmem i).1.trans (hμ i).1, (hμ i).2, (hmem _).2, h2 i⟩
  · have hlt : ∀ {i j : Fin m} (b b' : Bool), i < j → (if b then (τ (i + 1) : ℝ) else μ i) ≤
        if b' then μ j else τ j := fun {i j} b b' hij => by
      have h3 : (τ (i + 1) : ℝ) ≤ τ j := hτ' hij
      cases b <;> cases b' <;> simp only [Bool.false_eq_true, if_false, if_true] <;>
        linarith [hμ i, hμ j]
    rintro ⟨i, b⟩ ⟨j, b'⟩ hne
    rw [Set.disjoint_left]
    rintro x hx hx'
    rcases lt_trichotomy i j with h | rfl | h
    · exact absurd (hx.2.trans_le (hlt b b' h)) hx'.1.not_gt
    · cases b <;> cases b'
      · exact hne rfl
      · exact absurd (hx.2.trans hx'.1) (lt_irrefl _)
      · exact absurd (hx'.2.trans hx.1) (lt_irrefl _)
      · exact hne rfl
    · exact absurd (hx'.2.trans_le (hlt b' b h)) hx.1.not_gt
  · refine (((Set.finite_Iic m).image fun n => (τ n : ℝ)).union ((Set.finite_Iio m).image μ)).subset
      fun u hu => ?_
    have h3 : ∀ k, u ≤ τ k → u = τ 0 ∨ ∃ n < k, (τ n : ℝ) < u ∧ u ≤ τ (n + 1) := fun k => by
      induction k with
      | zero => exact fun h => Or.inl (le_antisymm h (by rw [hτ0]; exact hu.1.1))
      | succ k ih =>
        intro h
        rcases le_or_gt u (τ k) with h' | h'
        · exact (ih h').imp_right fun ⟨n, hn, h⟩ => ⟨n, hn.trans k.lt_succ_self, h⟩
        · exact Or.inr ⟨k, k.lt_succ_self, h', h⟩
    rcases h3 m (by rw [hm m le_rfl]; exact hu.1.2) with h | ⟨n, hn, h4, h5⟩
    · exact Or.inl ⟨0, Nat.zero_le m, h.symm⟩
    have h6 := hu.2 (⟨n, hn⟩, false)
    have h7 := hu.2 (⟨n, hn⟩, true)
    simp only [Bool.false_eq_true, if_false, if_true, mem_Ioo, not_and, not_lt] at h6 h7
    rcases (h6 h4).eq_or_lt with h | h
    · exact Or.inr ⟨n, hn, h⟩
    · exact Or.inl ⟨n + 1, hn, le_antisymm (h7 h) h5⟩

/-- A strand is a graph over its directions. -/
theorem exists_graph {a b : ℝ} (hab : a ≤ b) {y v t : ℝ → ℝ} {C : ℝ} (hC : 0 < C)
    (hy : ContinuousOn y (Icc a b)) (ht : ContinuousOn t (Icc a b))
    (h : ∀ u ∈ Ioo a b, 0 < v u ∧ DifferentiableAt ℝ t u ∧ deriv t u ≠ 0 ∧
      HasDerivAt y (-(C * deriv t u) / v u) u) :
    ∃ (l r : ℝ) (σ : ℝ → ℝ), l ≤ r ∧ (∀ u ∈ Icc a b, y u ∈ Icc l r ∧ σ (y u) = u) ∧
      (∀ u ∈ Ioo a b, y u ∈ Ioo l r) ∧ (∀ x ∈ Icc l r, σ x ∈ Icc a b ∧ y (σ x) = x) ∧
      (∀ x ∈ Ioo l r, σ x ∈ Ioo a b) ∧ ContinuousOn σ (Icc l r) ∧ ContinuousOn (t ∘ σ) (Icc l r) ∧
      ∀ x ∈ Ioo l r, HasDerivAt (t ∘ σ) (-(v (σ x) / C)) x := by
  have hne : ∀ u ∈ Ioo a b, deriv y u ≠ 0 := fun u hu => by
    obtain ⟨h1, -, h2, h3⟩ := h u hu
    rw [h3.deriv]
    exact div_ne_zero (neg_ne_zero.2 (mul_ne_zero hC.ne' h2)) h1.ne'
  have hinj : InjOn y (Icc a b) := by
    have : ∀ u ∈ Icc a b, ∀ w ∈ Icc a b, u < w → y u ≠ y w := fun u hu w hw huw heq => by
      obtain ⟨c, hc, h0⟩ := exists_deriv_eq_zero huw (hy.mono (Icc_subset_Icc hu.1 hw.2)) heq
      exact hne c ⟨hu.1.trans_lt hc.1, hc.2.trans_le hw.2⟩ h0
    intro u hu w hw heq
    rcases lt_trichotomy u w with h' | h' | h'
    exacts [absurd heq (this u hu w hw h'), h', absurd heq.symm (this w hw u hu h')]
  obtain ⟨l, r, hlr, h1, h2, h3, h4⟩ : ∃ l r, l ≤ r ∧ (∀ u ∈ Icc a b, y u ∈ Icc l r) ∧
      (∀ u ∈ Ioo a b, y u ∈ Ioo l r) ∧ (∀ x ∈ Icc l r, ∃ u ∈ Icc a b, y u = x) ∧
      ∀ u ∈ Icc a b, y u ∈ Ioo l r → u ∈ Ioo a b := by
    have ha := left_mem_Icc.2 hab
    have hb := right_mem_Icc.2 hab
    have hend : ∀ {u l r}, u ∈ Icc a b → y u ∈ Ioo l r → (y a = l ∧ y b = r ∨ y a = r ∧ y b = l) →
        u ∈ Ioo a b := fun {u l r} hu hx h => by
      refine ⟨hu.1.lt_of_ne ?_, hu.2.lt_of_ne ?_⟩ <;> rintro rfl <;> rcases h with h | h
      exacts [hx.1.ne' h.1, hx.2.ne h.1, hx.2.ne h.2, hx.1.ne' h.2]
    rcases hy.strictMonoOn_of_injOn_Icc' hab hinj with hm | hm
    · exact ⟨y a, y b, hm.monotoneOn ha hb hab, fun u hu =>
        ⟨hm.monotoneOn ha hu hu.1, hm.monotoneOn hu hb hu.2⟩, fun u hu =>
        ⟨hm ha (Ioo_subset_Icc_self hu) hu.1, hm (Ioo_subset_Icc_self hu) hb hu.2⟩,
        fun x hx => intermediate_value_Icc hab hy hx, fun u hu hx => hend hu hx (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨y b, y a, hm.antitoneOn ha hb hab, fun u hu =>
        ⟨hm.antitoneOn hu hb hu.2, hm.antitoneOn ha hu hu.1⟩, fun u hu =>
        ⟨hm (Ioo_subset_Icc_self hu) hb hu.2, hm ha (Ioo_subset_Icc_self hu) hu.1⟩,
        fun x hx => intermediate_value_Icc' hab hy hx,
        fun u hu hx => hend hu hx (Or.inr ⟨rfl, rfl⟩)⟩
  choose! σ hσ hyσ using h3
  have hσy : ∀ u ∈ Icc a b, σ (y u) = u := fun u hu =>
    hinj (hσ _ (h1 u hu)) hu (hyσ _ (h1 u hu))
  have hσ' : ∀ x ∈ Ioo l r, σ x ∈ Ioo a b := fun x hx =>
    h4 _ (hσ x (Ioo_subset_Icc_self hx)) (by rwa [hyσ x (Ioo_subset_Icc_self hx)])
  have himg : y '' Icc a b = Icc l r := Subset.antisymm (image_subset_iff.2 h1) fun x hx =>
    ⟨σ x, hσ x hx, hyσ x hx⟩
  have hcont : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc a b) → ContinuousOn (f ∘ σ) (Icc l r) :=
    fun {f} hf => by
      rw [← himg]
      exact continuousOn_image_of_comp isCompact_Icc hy (hf.congr fun u hu => by
        simp [hσy u hu])
  refine ⟨l, r, σ, hlr, fun u hu => ⟨h1 u hu, hσy u hu⟩, h2, fun x hx => ⟨hσ x hx, hyσ x hx⟩, hσ',
    hcont continuousOn_id, hcont ht, fun x hx => ?_⟩
  obtain ⟨hv, htd, ht0, hyd⟩ := h _ (hσ' x hx)
  have hσc : ContinuousAt σ x := (hcont continuousOn_id).continuousAt (Icc_mem_nhds hx.1 hx.2)
  have hσd := HasDerivAt.of_local_left_inverse hσc hyd
    (div_ne_zero (neg_ne_zero.2 (mul_ne_zero hC.ne' ht0)) hv.ne')
    (eventually_of_mem (Icc_mem_nhds hx.1 hx.2) hyσ)
  refine (htd.hasDerivAt.comp x hσd).congr_deriv ?_
  field_simp

end FurtherProofs.ContactClass
