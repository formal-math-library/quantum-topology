/-
Solutions with little energy on pieces of the ends of a four-manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.CalmEnd
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.LimitsBefore
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.PieceEnergy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.LocalEquivalence

/-!
# Calm pieces of the ends

A connection on a four-manifold with ends solves the equation on a piece of an end and has little
energy on all windows of length one there.  Then it is close to a constant connection on this piece,
in one gauge of the cylinder.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.exists_norm_sub_le_of_calm`: pieces with
  little energy.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.exists_norm_sub_le_of_isQuietBefore`:
  solutions up to a given time on some ends, with few other windows.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.exists_norm_sub_le_of_isQuietOff`: the same
  for solutions on the whole manifold.
-/

open scoped Manifold ContDiff Quaternion ENNReal Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
  {W : F.Ends N ε} {P : Perturbation F} {R : ℝ} {k : κ} {A : M → FormSpace}

omit [BoundarylessManifold I M] [J.Boundaryless] in
/-- Windows of length one which are far from the places have little energy. -/
theorem IsQuietBefore.lintegral_piece_le {Z : Set κ} {c : ℝ} {S : Finset (κ × ℕ)} {e : ℝ≥0∞}
    (hS : W.IsQuietBefore Z c A S e) {a b t : ℝ} (h : ∀ j : ℕ, (k, j) ∈ S → j + 1 ≤ a ∨ b < j)
    (h0 : 0 ≤ a) (ha : a ≤ t) (hb : t + 1 ≤ b) (hc : k ∈ Z → b ≤ c) :
    ∫⁻ x in W.piece k (Ico t (t + 1)), F.endDensity W.time A x ∂T.volume ≤ 2 * e := by
  set j := ⌊t⌋₊
  have h1 : (j : ℝ) ≤ t := Nat.floor_le (h0.trans ha)
  have h2 : t < j + 1 := Nat.lt_floor_add_one t
  have h3 : (k, j) ∉ S := fun hj => (h j hj).elim (fun h => by linarith) fun h => by linarith
  have h4 : (k, j + 1) ∉ S := fun hj => (h (j + 1) hj).elim
    (fun h => by push_cast at h; linarith) fun h => by push_cast at h; linarith
  refine (lintegral_mono_set fun x hx => ?_).trans ((lintegral_union_le _ _ _).trans
    ((add_le_add (hS k j h3) (hS k (j + 1) h4)).trans_eq (two_mul e).symm))
  have hxc : x ∈ W.beforeOn Z c :=
    W.piece_subset_beforeOn (fun hk s hs => hs.2.trans_le (hb.trans (hc hk))) hx
  rcases lt_or_ge (W.time x) (j + 1) with h5 | h5
  · exact .inl ⟨⟨hx.1, h1.trans hx.2.1, h5⟩, hxc⟩
  · refine .inr ⟨⟨hx.1, ?_, ?_⟩, hxc⟩
    · push_cast
      exact h5
    · push_cast
      exact hx.2.2.trans (by linarith)

variable [Finite κ]

/-- **Calm pieces of the ends.**  A connection which solves the equation on a piece of an end, with
little energy on all its windows of length one, is close to a constant critical connection there, in
one gauge. -/
theorem exists_norm_sub_le_of_calm (hP : ∀ k, (W.toEnd k).IsSliceTermAfter P.toFun R)
    (hN : ∀ k, (N k).term.IsRegular) (hc : ∀ k, ConnectedSpace (N k).Slice) :
    ∃ e : ℝ≥0∞, 0 < e ∧ ∃ δ > 0, ∃ C > 0, ∃ r : ℝ, ∀ A, F.IsConnection A → ∀ k a, r ≤ a →
      (∀ b, a + r ≤ b → (∀ x ∈ W.piece k (Ioo a b), P.equation A x = 0) →
        (∀ t, a ≤ t → t + 1 ≤ b →
          ∫⁻ x in W.piece k (Ico t (t + 1)), F.endDensity W.time A x ∂T.volume ≤ e) →
        ∃ x : (N k).CriticalClass, ∃ g ∈ (N k).bundle.cylinder.gaugeGroup,
          ∀ p : ℝ × (N k).Slice, ε k * p.1 ∈ Icc (a + 1) (b - 1) →
            ‖(N k).bundle.cylinder.gaugeTransform g (A ∘ (W.endAt k).map) p -
              liftForm (x.out.1 p.2)‖ ≤
                C * Real.exp (-δ * min (ε k * p.1 - a) (b - ε k * p.1))) ∧
      ((∀ x ∈ W.piece k (Ioi a), P.equation A x = 0) →
        (∀ t, a ≤ t →
          ∫⁻ x in W.piece k (Ico t (t + 1)), F.endDensity W.time A x ∂T.volume ≤ e) →
        ∃ x : (N k).CriticalClass, ∃ g ∈ (N k).bundle.cylinder.gaugeGroup,
          ∀ p : ℝ × (N k).Slice, a + r ≤ ε k * p.1 →
            ‖(N k).bundle.cylinder.gaugeTransform g (A ∘ (W.endAt k).map) p -
              liftForm (x.out.1 p.2)‖ ≤ C * Real.exp (-δ * (ε k * p.1 - a))) := by
  choose ε₁ hε₁ δ₁ hδ₁ C₁ hC₁ r₁ h₁ using fun k =>
    haveI := hc k; SliceTerm.exists_norm_sub_le_of_calm (hN k)
  choose ε₂ hε₂ δ₂ hδ₂ C₂ hC₂ r₂ h₂ using fun k =>
    haveI := hc k; SliceTerm.exists_norm_sub_le_of_calmEnd (hN k)
  have hmin {f g : κ → ℝ} (hf : ∀ k, 0 < f k) (hg : ∀ k, 0 < g k) :
      ∃ e > 0, ∀ k, e ≤ f k ∧ e ≤ g k := by
    have h : ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ k, e ≤ f k ∧ e ≤ g k := nhdsWithin_le_nhds
      (eventually_all.2 fun k => (eventually_le_nhds (hf k)).and (eventually_le_nhds (hg k)))
    exact (h.and self_mem_nhdsWithin).exists.imp fun e h => ⟨h.2, h.1⟩
  have hmax (f g : κ → ℝ) : ∀ᶠ c in atTop, ∀ k, f k ≤ c ∧ g k ≤ c :=
    eventually_all.2 fun k => (eventually_ge_atTop (f k)).and (eventually_ge_atTop (g k))
  obtain ⟨e, he, he'⟩ := hmin hε₁ hε₂
  obtain ⟨δ, hδ, hδ'⟩ := hmin hδ₁ hδ₂
  obtain ⟨C, hC', hC⟩ := ((hmax C₁ C₂).and (eventually_gt_atTop 0)).exists
  obtain ⟨r, hr', hr⟩ := ((hmax r₁ r₂).and (eventually_gt_atTop (max R 0))).exists
  have hr0 := (le_max_right R 0).trans_lt hr
  refine ⟨ENNReal.ofReal e, by simpa using he, δ, hδ, C, hC, r, fun A hA k a ha => ?_⟩
  have hσ := W.sign_mul_self k
  have hmul (t : ℝ) : ε k * (ε k * t) = t := by rw [← mul_assoc, hσ, one_mul]
  have hPk : (W.toEnd k).IsSliceTermAfter P.toFun (max R 0) :=
    fun A hA t y h => hP k A hA t y ((le_max_left _ _).trans_lt h)
  have hexp {C' δ' m : ℝ} (hC' : C' ≤ C) (hδ' : δ ≤ δ') (hm : 0 ≤ m) :
      C' * Real.exp (-δ' * m) ≤ C * Real.exp (-δ * m) := by
    have : -δ' * m ≤ -δ * m := by nlinarith
    gcongr
  refine ⟨fun b hb h0 h => ?_, fun h0 h => ?_⟩
  · obtain ⟨D, hD, hDA, hDe⟩ := exists_isSolutionOn_piece hPk hA (le_max_right _ _) hr
      (fun t ht => ha.trans ht.1.le) h0
    obtain ⟨X, hX, g, hg, hgX⟩ := h₁ k D (ε k) a b hσ hD ((add_le_add_right (hr' k).1 a).trans hb)
      fun t hat htb => ((ENNReal.ofReal_le_ofReal_iff he.le).1
        ((hDe _ _ (ha.trans hat) (lt_add_one t).le).trans_le (h t hat htb))).trans (he' k).1
    set x : (N k).CriticalClass := ⟦⟨X, hX⟩⟧
    obtain ⟨v, hv, hvX⟩ : (N k).bundle.IsGaugeEquivalent X x.out.1 := Quotient.exact x.out_eq.symm
    have hv' := static_mem_gaugeGroup hv
    refine ⟨x, g * fun p => v p.2, mul_mem hg hv', fun p hp => ?_⟩
    have h3 := (hgX (ε k * p.1) hp p.2).2
    rw [hmul] at h3
    rw [← gaugeTransform_apply_congr _ (hDA p (by linarith [hp.1])).eq_of_nhds,
      gaugeTransform_mul hg hv', ← hvX]
    exact (norm_gaugeTransform_static_sub hv _ _ p.1 p.2).trans_le (h3.trans
      (hexp (hC' k).1 (hδ' k).1 (le_min (by linarith [hp.1]) (by linarith [hp.2]))))
  · obtain ⟨D, hD, hDA, hDe⟩ := exists_isSolutionOn_piece hPk hA (le_max_right _ _) hr
      (fun t ht => ha.trans (le_of_lt ht)) h0
    obtain ⟨x, g, hg, hgx⟩ := h₂ k D (ε k) a hσ hD fun t hat => ((ENNReal.ofReal_le_ofReal_iff
      he.le).1 ((hDe _ _ (ha.trans hat) (lt_add_one t).le).trans_le (h t hat))).trans (he' k).2
    refine ⟨x, g, hg, fun p hp => ?_⟩
    have h3 := (hgx (ε k * p.1) ((add_le_add_right (hr' k).2 a).trans hp) p.2).2
    rw [hmul] at h3
    rw [← gaugeTransform_apply_congr g (hDA p (by linarith)).eq_of_nhds]
    exact h3.trans (hexp (hC' k).2 (hδ' k).2 (by linarith))

/-- **Quiet pieces of the ends.**  A solution up to the time `c` of the ends in `Z`, with little
energy on all windows of a piece of an end before this time, is close to a constant critical
connection there, in one gauge. -/
theorem exists_norm_sub_le_of_isQuietBefore (hP : ∀ k, (W.toEnd k).IsSliceTermAfter P.toFun R)
    (hN : ∀ k, (N k).term.IsRegular) (hc : ∀ k, ConnectedSpace (N k).Slice) :
    ∃ e : ℝ≥0∞, 0 < e ∧ ∃ δ > 0, ∃ C > 0, ∃ r : ℝ, ∀ (Z : Set κ) (c : ℝ) A S, F.IsConnection A →
      (∀ x ∈ W.beforeOn Z c, P.equation A x = 0) → W.IsQuietBefore Z c A S e → ∀ k a, r ≤ a →
        (∀ b, a + r ≤ b → (k ∈ Z → b ≤ c) → (∀ j : ℕ, (k, j) ∈ S → j + 1 ≤ a ∨ b < j) →
          ∃ x : (N k).CriticalClass, ∃ g ∈ (N k).bundle.cylinder.gaugeGroup,
            ∀ p : ℝ × (N k).Slice, ε k * p.1 ∈ Icc (a + 1) (b - 1) →
              ‖(N k).bundle.cylinder.gaugeTransform g (A ∘ (W.endAt k).map) p -
                liftForm (x.out.1 p.2)‖ ≤
                  C * Real.exp (-δ * min (ε k * p.1 - a) (b - ε k * p.1))) ∧
        (k ∉ Z → (∀ j : ℕ, (k, j) ∈ S → j + 1 ≤ a) →
          ∃ x : (N k).CriticalClass, ∃ g ∈ (N k).bundle.cylinder.gaugeGroup,
            ∀ p : ℝ × (N k).Slice, a + r ≤ ε k * p.1 →
              ‖(N k).bundle.cylinder.gaugeTransform g (A ∘ (W.endAt k).map) p -
                liftForm (x.out.1 p.2)‖ ≤ C * Real.exp (-δ * (ε k * p.1 - a))) := by
  obtain ⟨e, he, δ, hδ, C, hC, r, h⟩ := exists_norm_sub_le_of_calm hP hN hc
  refine ⟨e / 2, ENNReal.half_pos he.ne', δ, hδ, C, hC, max r 0,
    fun Z c A S hA h1 hS k a ha => ?_⟩
  obtain ⟨ha, h0⟩ := max_le_iff.1 ha
  have h2 := ENNReal.mul_div_cancel (a := 2) (b := e) two_ne_zero ENNReal.ofNat_ne_top
  refine ⟨fun b hb hbc hj => (h A hA k a ha).1 b
    ((add_le_add_right (le_max_left r 0) a).trans hb)
    (fun x hx => h1 x (W.piece_subset_beforeOn (fun hk t ht => ht.2.trans_le (hbc hk)) hx))
      fun t hat htb => (hS.lintegral_piece_le hj h0 hat htb hbc).trans_eq h2, fun hk hj => ?_⟩
  obtain ⟨x, g, hg, hgx⟩ := (h A hA k a ha).2
    (fun x hx => h1 x (W.piece_subset_beforeOn (fun h => absurd h hk) hx)) fun t hat =>
      (hS.lintegral_piece_le (fun j hj' => .inl (hj j hj')) h0 hat le_rfl
        fun h => absurd h hk).trans_eq h2
  exact ⟨x, g, hg, fun p hp => hgx p ((add_le_add_right (le_max_left r 0) a).trans hp)⟩

/-- **Quiet pieces of the ends.**  A solution with little energy on all windows of a piece of an end
is close to a constant critical connection there, in one gauge. -/
theorem exists_norm_sub_le_of_isQuietOff (hP : ∀ k, (W.toEnd k).IsSliceTermAfter P.toFun R)
    (hN : ∀ k, (N k).term.IsRegular) (hc : ∀ k, ConnectedSpace (N k).Slice) :
    ∃ e : ℝ≥0∞, 0 < e ∧ ∃ δ > 0, ∃ C > 0, ∃ r : ℝ, ∀ A S, F.IsSolution P.toFun A →
      W.IsQuietOff A S e → ∀ k a, r ≤ a →
        (∀ b, a + r ≤ b → (∀ j : ℕ, (k, j) ∈ S → j + 1 ≤ a ∨ b < j) →
          ∃ x : (N k).CriticalClass, ∃ g ∈ (N k).bundle.cylinder.gaugeGroup,
            ∀ p : ℝ × (N k).Slice, ε k * p.1 ∈ Icc (a + 1) (b - 1) →
              ‖(N k).bundle.cylinder.gaugeTransform g (A ∘ (W.endAt k).map) p -
                liftForm (x.out.1 p.2)‖ ≤
                  C * Real.exp (-δ * min (ε k * p.1 - a) (b - ε k * p.1))) ∧
        ((∀ j : ℕ, (k, j) ∈ S → j + 1 ≤ a) →
          ∃ x : (N k).CriticalClass, ∃ g ∈ (N k).bundle.cylinder.gaugeGroup,
            ∀ p : ℝ × (N k).Slice, a + r ≤ ε k * p.1 →
              ‖(N k).bundle.cylinder.gaugeTransform g (A ∘ (W.endAt k).map) p -
                liftForm (x.out.1 p.2)‖ ≤ C * Real.exp (-δ * (ε k * p.1 - a))) := by
  obtain ⟨e, he, δ, hδ, C, hC, r, h⟩ := exists_norm_sub_le_of_isQuietBefore hP hN hc
  refine ⟨e, he, δ, hδ, C, hC, r, fun A S hA hS k a ha => ?_⟩
  obtain ⟨h1, h2⟩ := h ∅ 0 A S hA.isConnection
    (fun x _ => congrFun (Perturbation.isSolution_iff.1 hA).2 x) hS.isQuietBefore k a ha
  exact ⟨fun b hb => h1 b hb (notMem_empty k).elim, h2 (notMem_empty k)⟩

end FurtherProofs.InstantonKnot.QuaternionBundle.Ends
