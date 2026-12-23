/-
Solutions on one half of four-orbifolds with longer and longer necks.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.BrokenEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.NearUntil

/-!
# Classes on one half

Some ends of a four-orbifold belong to longer and longer necks.  Solutions of the equation up to
later and later times on the necks, with bounded energy, are near classes far out.  On the other
ends they lose trajectories.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsHalfNear`: the classes and the losses.

## Main results

* `FurtherProofs.Orbifold.Family.IsAdapted.exists_isHalfNear`: the classes exist.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {η κ : Type*} {K : η → SliceDatum J} {N : κ → SliceDatum J} {σ : ℝ}
  {ε : κ → ℝ} {ι : Type*}

/-- The ends `.inl k` belong to longer and longer necks.  Up to the times `t n` the connections
`A n` have little energy far out, where they are near the classes `u`, and their charge tends to
`q₀`.  On the ends `.inr k` they lose trajectories with the charge `q k`, and their limits are
`x k`. -/
structure QuaternionBundle.Ends.IsHalfNear (W : F.Ends (Sum.elim K N) (Sum.elim (fun _ => σ) ε))
    (l : Filter ι) (A : ι → M → FormSpace) (t : ι → ℝ) (x : ∀ k, (N k).CriticalClass)
    (u : ∀ k, (Sum.elim K N k).CriticalClass) (q₀ : ℝ) (q : κ → ℝ) : Prop
    extends W.IsNearUntil l A t u q₀ where
  isBrokenAfter (k : κ) : W.IsBrokenAfter l A t (.inr k) (u (.inr k)) (x k) (q k)
  exists_isSegmentBetween (k : κ) (β : ι → ℝ) : ∃ b, (∀ n, β n ≤ b n) ∧
    W.IsSegmentBetween l A t b (.inr k) (u (.inr k)) (x k) (q k)
  integrableOn (n : ι) (k : κ) :
    IntegrableOn (fun p => F.chargeDensity (A n) ((W.endAt (.inr k)).map p)) {p | 0 < ε k * p.1}
      (N k).frame.cylinder.volume
  tendsto_end (k : κ) : Tendsto (fun n => (Real.pi ^ 2)⁻¹ *
    ∫ p in {p | t n < ε k * p.1}, F.chargeDensity (A n) ((W.endAt (.inr k)).map p)
      ∂(N k).frame.cylinder.volume) l (𝓝 (q k))

/-- **Classes on one half** of solutions on longer and longer necks. -/
theorem Family.IsAdapted.exists_isHalfNear [T2Space M] [Finite η] [Finite κ]
    [∀ k, ConnectedSpace (Sum.elim K N k).Slice] {Λ Φ : Type*} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] {P : Family F Λ} {W : F.Ends (Sum.elim K N) (Sum.elim (fun _ => σ) ε)}
    {s : M → ℝ} {l : Ultrafilter ι} {z : ι → Λ × (M → FormSpace)} {ρ : ι → ℝ} {l₀ : Λ}
    {C : Λ → (M → FormSpace) → Φ} {x : ∀ k, (N k).CriticalClass} (hP : P.IsAdapted W)
    (hN : ∀ k, (Sum.elim K N k).term.IsRegular)
    (hs : IsEndTime (fun k => (W.toEnd (.inl k)).toEnd) s) (hρ : Tendsto ρ l atTop)
    (hl : Tendsto (fun n => (z n).1) l (𝓝 l₀)) (hz : ∀ n, F.IsConnection (z n).2)
    (h0 : ∀ᶠ n in l, ∀ x, s x < ρ n → (P.problem C).equation (z n) x = 0)
    (hE : ∃ C : ℝ≥0, ∀ᶠ n in l,
      ∫⁻ x in {x | s x < ρ n}, F.endDensity W.time (z n).2 x ∂T.volume ≤ C)
    (hx : ∀ n k, ∀ δ > 0, ∃ R, W.IsNearAfter (z n).2 (.inr k) (x k) δ R)
    (hi : ∀ n k, IntegrableOn (fun p => F.chargeDensity (z n).2 ((W.endAt (.inr k)).map p))
      {p | 0 < ε k * p.1} (N k).frame.cylinder.volume) :
    ∃ t u q₀ q, (∀ r, ∀ᶠ n in l, t n + r ≤ ρ n) ∧
      (∀ r, ∀ᶠ n in l, ∀ x, W.time x < t n + r → (P.problem C).equation (z n) x = 0) ∧
        W.IsHalfNear l (fun n => (z n).2) t x u q₀ q := by
  obtain ⟨R, hR, h⟩ := hP.exists_forall_selfDualCurvature_add
  have hpos := hρ.eventually_gt_atTop 0
  have hle (n : ι) (hn : 0 < ρ n) {x : M} (hx : W.time x < ρ n) : s x < ρ n :=
    hs.lt_of_lt hn (hx.trans (lt_add_of_pos_right _ three_pos))
  have hE' : ∃ C : ℝ≥0, ∀ᶠ n in l,
      ∫⁻ x in {x | W.time x < ρ n}, F.endDensity W.time (z n).2 x ∂T.volume ≤ C :=
    hE.imp fun C hC => by
      filter_upwards [hC, hpos] with n h1 h2
      exact (lintegral_mono_set fun x hx => hle n h2 hx).trans h1
  obtain ⟨t, ht, htρ, hq⟩ := W.exists_quiet hρ hz hE'
  have ht0 (r : ℝ) : ∀ᶠ n in l, ∀ x, W.time x < t n + r → (P.problem C).equation (z n) x = 0 := by
    filter_upwards [h0, hpos, htρ r] with n h1 h2 h3 x hx
    exact h1 x (hle n h2 (hx.trans_le h3))
  obtain ⟨u, q₀, hu⟩ := hP.exists_isNearUntil hN hl hz ht0 ⟨ht, hE'.imp fun C hC => by
      filter_upwards [hC, htρ 1] with n h1 h2
      exact (lintegral_mono_set fun x (hx : W.time x ≤ t n) =>
        show W.time x < ρ n by linarith).trans h1, fun hδ => hq _ hδ⟩
  -- the other ends
  have hε (k : κ) : ε k * ε k = 1 := W.sign_mul_self (.inr k)
  have hend (k : κ) := W.exists_isBrokenAfter (k := .inr k) (hN (.inr k)) hz ht
    ⟨R, by
      filter_upwards [h0, hpos] with n h1 h2 τ y (hτ : R < ε k * τ) i
      exact h _ _ (hz n) (.inr k) τ y hτ
        (h1 _ ((hs.apply_inr k (hR.trans_lt hτ)).trans_lt (by linarith))) i⟩
    (hE.imp fun C hC => by
      filter_upwards [hC, hpos] with n h1 h2
      refine (lintegral_mono_set fun x hx => ?_).trans h1
      obtain ⟨p, hp, rfl⟩ := (W.endAt (.inr k)).map.image_source_eq_target.ge hx
      have h3 := hs.apply_inr k (((W.endAt (.inr k)).mem_source_map p).1 hp)
      exact h3.trans_lt (by linarith))
    (W.tendsto_lintegral_of_quiet ht hq) (s := u (.inr k)) (fun δ hδ => by
      obtain ⟨S, hS⟩ := hu.exists_isNear hδ
      filter_upwards [hS, ht.eventually_ge_atTop S] with n h1 h2
      have h3 : ε k * (ε k * t n) = t n := by rw [← mul_assoc, hε, one_mul]
      exact h1 (.inr k) _ (h2.trans_eq h3.symm) h3.le)
    (s' := x k) (.of_forall fun n => hx n k) (.of_forall fun n => hi n k)
  choose q hbr hqc hseg using hend
  exact ⟨t, u, q₀, q, htρ, ht0, hu, hbr, hseg, hi, hqc⟩

end FurtherProofs.Orbifold
