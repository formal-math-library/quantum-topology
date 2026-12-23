/-
Maps with windows at a vertex away from the non-constant discs.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.LongNeck.Windows
import Canon.Lemmas.FloerAnalysis.GLUB.ModuliQuotient

/-!
# Between the discs at a vertex

Let maps have windows at a vertex without points of concentration.  Then late in the sequence, far
out and away from the windows of the non-constant discs, they are near the generators between these
discs: constant discs change nothing.

## Main results

* `FloerAnalysis.MultiAnalyticData.NeckWindows.node_eq`: the points between the windows.
* `FloerAnalysis.MultiAnalyticData.NeckWindows.eventually_dist_lt`: the maps away from the
  non-constant discs.
-/

open Complex Filter Set Metric HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerAnalysis

/-- A property of the members of `Fin m` that passes to smaller ones holds below some place. -/
theorem exists_forall_iff_castSucc_lt {m : ℕ} {P : Fin m → Prop}
    (hP : ∀ i j, i ≤ j → P j → P i) : ∃ j : Fin (m + 1), ∀ i, P i ↔ i.castSucc < j := by
  by_cases h : ∀ i, P i
  · exact ⟨Fin.last m, fun i => ⟨fun _ => Fin.castSucc_lt_last i, fun _ => h i⟩⟩
  · push Not at h
    obtain ⟨i₀, hi₀, hmin⟩ := (toFinite {i | ¬ P i}).exists_minimal h
    refine ⟨i₀.castSucc, fun i => ⟨fun hi => Fin.castSucc_lt_castSucc_iff.2
      (lt_of_not_ge fun h => hi₀ (hP _ _ h hi)), fun hi => by_contra fun hn =>
        have hlt := Fin.castSucc_lt_castSucc_iff.1 hi
        hlt.not_ge (hmin hn hlt.le)⟩⟩

namespace MultiAnalyticData.NeckWindows

variable {N : ℕ} {D : MultiDiagram N} {Δ : MultiAnalyticData D} {κ : Type*}
  {h : κ → C(SymmetricProductSpace D.Surface D.d, Circle)} {W : Type*} [NormedAddCommGroup W]
  {e : SymmetricProductSpace D.Surface D.d → W} {a b : Fin N} {r : ℂ} {σ : ℝ}
  {S : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {J J' : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {ρ : ℕ → EReal} {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  {x₀ x₁ : D.Generator a b} {δ : ℝ} (L : Δ.NeckWindows h e r σ S J J' ρ u x₀ x₁ δ)

/-- **The points between the windows** are the generators between the non-constant discs. -/
theorem node_eq (i : Fin (L.size + 1)) (j : Fin (L.length + 1))
    (h₁ : ∀ k, k.castSucc < j → (L.place k).castSucc < i)
    (h₂ : ∀ k, j ≤ k.castSucc → i ≤ (L.place k).castSucc) : L.node i = (L.corner j).1 := by
  induction i using Fin.induction with
  | zero =>
    obtain rfl : j = 0 := by
      by_contra hj
      obtain ⟨k, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj
      exact absurd (h₁ k (Fin.castSucc_lt_succ)) (Fin.not_lt_zero _)
    rw [L.node_zero, L.first]
  | succ i ih =>
    by_cases hi : i ∈ range L.place
    · obtain ⟨k, rfl⟩ := hi
      obtain rfl : j = k.succ := by
        refine le_antisymm (le_of_not_gt fun hj => ?_) (le_of_not_gt fun hj => ?_)
        · obtain ⟨k', hk'⟩ := Fin.exists_castSucc_eq.2 (hj.trans_le (Fin.le_last j)).ne
          have := L.strictMono.le_iff_le.1 (Fin.castSucc_lt_succ_iff.1 (h₁ k' (hk' ▸ hj)))
          exact absurd hk' (Fin.castSucc_lt_succ_iff.2 this).ne
        · exact absurd (h₂ k (Fin.le_castSucc_iff.2 hj)) (not_le.2 Fin.castSucc_lt_succ)
      exact (L.moves k).2.1
    · have hc := L.stays i hi StripPath.bottomPoint
      rw [(L.windows.whitney i).1 StripPath.bottomPoint rfl] at hc
      rw [← hc]
      refine ih (fun k hk => ?_) fun k hk => (Fin.castSucc_lt_succ.le).trans (h₂ k hk)
      refine lt_of_le_of_ne (Fin.le_castSucc_iff.2 (h₁ k hk)) fun he => hi ⟨k, ?_⟩
      exact Fin.castSucc_injective _ he

/-- In a window without points of concentration the maps are late in the sequence near its disc,
on every bounded part of the strip. -/
theorem eventually_window_dist_lt {i : Fin L.size} (hB : L.points i = ∅) (R : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-R) R,
      dist (e (cornerForm r (diskExtension (u n)) (z.1, z.2 + L.time n i)))
        (e (stripForm (L.disc i) z)) < ε := by
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-R) R) := isCompact_Icc.prod isCompact_Icc
  have h := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1
    ((L.windows.tendsto i).mono fun z hz => ⟨⟨hz.1, mem_univ _⟩, by rw [hB]; exact notMem_empty z⟩)
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 h ε hε] with n hn z hz
  rw [dist_comm]
  exact hn z hz

/-- **Away from the non-constant discs** the maps are late in the sequence near the generators
between these discs. -/
theorem eventually_dist_lt (hB : ∀ i, L.points i = ∅) (hδ : 0 < δ) :
    ∃ R > 0, ∀ᶠ n in atTop, ∀ (j : Fin (L.length + 1)) (t : ℝ), R ≤ σ * t →
      (∀ k, k.castSucc < j → L.time n (L.place k) + R ≤ t) →
      (∀ k, j ≤ k.castSucc → t ≤ L.time n (L.place k) - R) → ∀ s ∈ Icc (0 : ℝ) 1,
        dist (e (cornerForm r (diskExtension (u n)) (s, t))) (e (L.corner j).1) < δ := by
  set R := max L.radius 1 with hR
  have hR0 : 0 < R := one_pos.trans_le (le_max_right _ _)
  have hRr : L.radius ≤ R := le_max_left _ _
  refine ⟨R, hR0, ?_⟩
  filter_upwards [L.gaps, eventually_all.2 fun i => eventually_all.2 fun j =>
      eventually_imp_distrib_left.2 fun hij : i < j => (L.drift i j hij).eventually_gt_atTop 0,
    eventually_all.2 fun i => L.eventually_window_dist_lt (hB i) R hδ]
    with n hgap hmono hwin j t ht h₁ h₂ s hs
  have hle : ∀ i i', i ≤ i' → L.time n i ≤ L.time n i' := fun i i' hi => by
    rcases hi.eq_or_lt with rfl | hi
    exacts [le_rfl, (sub_pos.1 (hmono _ _ hi)).le]
  by_cases hc : ∃ i ∉ range L.place, |t - L.time n i| < R
  · -- in the window of a constant disc
    obtain ⟨i, hi, hti⟩ := hc
    rw [abs_lt] at hti
    have hd := hwin i (s, t - L.time n i) ⟨hs, hti.1.le, hti.2.le⟩
    rw [show stripForm (L.disc i) (s, t - L.time n i) = L.node i.succ from
      (GLUB.apply_stripPointIn (L.disc i) ⟨s, hs⟩ _).symm.trans (L.stays i hi _)] at hd
    rw [← L.node_eq i.succ j (fun k hk => ?_) fun k hk => ?_]
    · simpa using hd
    · refine Fin.castSucc_lt_succ_iff.2 (le_of_not_gt fun hlt => ?_)
      linarith [h₁ k hk, hmono _ _ hlt]
    · refine Fin.succ_le_castSucc_iff.2 (lt_of_not_ge fun hge => ?_)
      linarith [h₂ k hk, hle _ _ hge]
  · -- between the windows
    push Not at hc
    obtain ⟨j', hj'⟩ := exists_forall_iff_castSucc_lt (P := fun i => L.time n i + R ≤ t)
      fun i i' hi h => (add_le_add (hle _ _ hi) le_rfl).trans h
    rw [← L.node_eq j' j (fun k hk => (hj' _).1 (h₁ k hk)) fun k hk => ?_]
    · refine hgap j' t (hRr.trans ht) (fun i hi => (add_le_add le_rfl hRr).trans ((hj' i).2 hi))
        (fun i hi => ?_) s hs
      have hlt := lt_of_not_ge fun hP => (hi.trans_lt ((hj' i).1 hP)).false
      by_cases hi' : i ∈ range L.place
      · obtain ⟨k, rfl⟩ := hi'
        rcases lt_or_ge k.castSucc j with hk | hk
        · exact absurd (h₁ k hk) hlt.not_ge
        · exact (h₂ k hk).trans (sub_le_sub le_rfl hRr)
      · rcases le_abs'.1 (hc i hi') with h | h
        · linarith
        · linarith
    · refine le_of_not_gt fun hlt => ?_
      linarith [(hj' _).2 hlt, h₂ k hk]

end MultiAnalyticData.NeckWindows

end FloerAnalysis
