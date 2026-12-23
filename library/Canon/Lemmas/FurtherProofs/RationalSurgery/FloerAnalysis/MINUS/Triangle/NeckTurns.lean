/-
Turns of maps to the circle along a growing neck of maps of the disc.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Triangle.EndTurns

/-!
# Turns along a neck

Between two parts of a sequence of maps of the disc the chart of the strip has a neck, whose
length tends to infinity.  Angles of maps to the circle increase along it as along given discs if,
whenever at a time far from the lower end of the neck they are less than a half turn from a lift
of a given value, they are at the same distance from the upper end within a quarter turn of that
lift moved by the increases along the discs.

## Main definitions

* `FloerAnalysis.Bubble.HasNeckTurns`: angles along a neck increase as along given discs.

## Main results

* `FloerAnalysis.Bubble.HasNeckTurns.of_subfamily`: discs with equal total increases.
* `FloerAnalysis.Bubble.exists_radius_neck_turns`: the angle along a neck.
-/

open Complex Filter Set Metric Topology HeegaardFloer
open scoped Real

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Bubble

open _root_.FloerAnalysis _root_.FloerAnalysis.Bubble

/-- In the chart of the strip, on the neck of length `H n`, angles of the maps `h` along `u n`
that at a far time `R'` are less than a half turn from a lift `L` of the value at `x₀` are at the
time `H n - R'`, all over the slices, within a quarter turn of `L` plus their increases along the
discs `v j`. -/
def HasNeckTurns {X : Type*} [TopologicalSpace X] {κ : Type*} (h : κ → C(X, Circle))
    (H : ℕ → ℝ) (u : ℕ → C(closedBall (0 : ℂ) 1, X)) (x₀ : X) {m : ℕ}
    (v : Fin m → C(closedBall (0 : ℂ) 1, X)) : Prop :=
  ∃ R₀ : ℝ, ∀ i, ∀ R' ≥ R₀, ∀ᶠ n in atTop, ∀ Θ : C(closedBall (0 : ℂ) 1, ℝ),
    (∀ z, Circle.exp (Θ z) = h i (u n z)) → ∀ Θ' : Fin m → C(closedBall (0 : ℂ) 1, ℝ),
    (∀ j z, Circle.exp (Θ' j z) = h i (v j z)) →
    ∀ z z' : closedBall (0 : ℂ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
      (z : ℂ) = discChart 1 (s + (R' : ℝ) * I) →
      (z' : ℂ) = discChart 1 (s' + (H n - R' : ℝ) * I) →
      ∀ L : ℝ, Circle.exp L = h i x₀ → |Θ z - L| < π →
        |Θ z' - (L + ∑ j, (Θ' j StripPath.topPoint - Θ' j StripPath.bottomPoint))| < π / 2

variable {X : Type*} [TopologicalSpace X] {κ : Type*} {h : κ → C(X, Circle)} {H : ℕ → ℝ}
  {u : ℕ → C(closedBall (0 : ℂ) 1, X)} {x₀ : X} {m : ℕ} {v : Fin m → C(closedBall (0 : ℂ) 1, X)}

/-- Turns of a sequence are those of every sequence that moves out along it. -/
theorem HasNeckTurns.comp_tendsto (hv : HasNeckTurns h H u x₀ v) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) :
    HasNeckTurns h (fun n => H (φ n)) (fun n => u (φ n)) x₀ v :=
  hv.imp fun _ hR i R' hR' => hφ.eventually (hR i R' hR')

/-- Turns along a family of discs are those along a subfamily with the same total increases. -/
theorem HasNeckTurns.of_subfamily (hv : HasNeckTurns h H u x₀ v) {l : ℕ} (ι : Fin l → Fin m)
    {f : Fin m → κ → ℝ}
    (hf : ∀ j i (Θ : C(closedBall (0 : ℂ) 1, ℝ)), (∀ z, Circle.exp (Θ z) = h i (v j z)) →
      Θ StripPath.topPoint - Θ StripPath.bottomPoint = f j i)
    (hsum : ∑ a, f (ι a) = ∑ j, f j) : HasNeckTurns h H u x₀ (v ∘ ι) := by
  obtain ⟨R₀, hR₀⟩ := hv
  refine ⟨R₀, fun i R' hR' => ?_⟩
  choose L hL using fun j => exists_angle_closedBall ((h i).comp (v j))
  filter_upwards [hR₀ i R' hR'] with n hn Θ hΘ Θ' hΘ' z z' s hs s' hs' hz hz' L₀ hL₀ hd
  have hrw : ∑ j, (L j StripPath.topPoint - L j StripPath.bottomPoint) =
      ∑ a, (Θ' a StripPath.topPoint - Θ' a StripPath.bottomPoint) := by
    simp only [hf _ i _ (hL _), hf _ i _ (hΘ' _)]
    simpa using (congrFun hsum i).symm
  exact hrw ▸ hn Θ hΘ L hL z z' s hs s' hs' hz hz' L₀ hL₀ hd

/-- **Turns along a neck.**  Near enough to the common ends in the gaps, angles of maps to the
circle increase along the neck as along the limit discs. -/
theorem exists_radius_neck_turns {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {W : Type*} [MetricSpace W] {e : X → W} (he : IsEmbedding e) {κ : Type*} [Finite κ]
    (h : κ → C(X, Circle)) :
    ∃ ρ > 0, ∀ {m : ℕ} {R₁ : ℝ} {H : ℕ → ℝ} {c : ℕ → Fin m → ℝ} {B : Fin m → Set (ℝ × ℝ)}
      {u : ℕ → C(closedBall (0 : ℂ) 1, X)} {v : Fin m → C(closedBall (0 : ℂ) 1, X)}
      {p : Fin (m + 1) → X},
      (∀ i j, i < j → Tendsto (fun n => c n j - c n i) atTop atTop) →
      (∀ i, Tendsto (fun n => c n i) atTop atTop) →
      (∀ i, Tendsto (fun n => H n - c n i) atTop atTop) → Tendsto H atTop atTop →
      (∀ i, (B i).Finite) →
      (∀ i, TendstoLocallyUniformlyOn
        (fun n z => e (shiftTime (cornerForm 1 (diskExtension (u n))) (c n i) z))
        (fun z => e (stripForm (v i) z)) atTop (Icc (0 : ℝ) 1 ×ˢ univ \ B i)) →
      (∀ i, v i StripPath.bottomPoint = p i.castSucc ∧ v i StripPath.topPoint = p i.succ) →
      (∀ᶠ n in atTop, ∀ (j : Fin (m + 1)) (t : ℝ), R₁ ≤ t → t ≤ H n - R₁ →
        (∀ i, i.castSucc < j → c n i + R₁ ≤ t) → (∀ i, j ≤ i.castSucc → t ≤ c n i - R₁) →
          ∀ s ∈ Icc (0 : ℝ) 1,
            dist (e (cornerForm 1 (diskExtension (u n)) (s, t))) (e (p j)) < ρ) →
      HasNeckTurns h H u (p 0) v := by
  obtain ⟨ρ, hρ, hh⟩ := exists_radius_dist_lt he h
  refine ⟨ρ, hρ, fun {m R₁ H c B u v p} hdrift hmoves hmoves' hH hB hlim hv hgaps =>
    ⟨R₁, fun i R' hR' => ?_⟩⟩
  -- a line of the strip off the finite sets
  obtain ⟨s₀, hs₀, hs₀B⟩ := exists_line_avoiding hB
  let pt : ℝ → closedBall (0 : ℂ) 1 := fun t => StripPath.stripPoint (t, ⟨s₀, hs₀⟩)
  have hpt : Continuous pt := StripPath.stripPoint.continuous.comp (by fun_prop)
  have hbot : Tendsto pt atBot (𝓝 StripPath.bottomPoint) := fun U hU => by
    obtain ⟨R'', hR''⟩ := StripPath.exists_forall_mem_bottom hU
    exact mem_map.2 (mem_of_superset (Iic_mem_atBot R'') fun t ht => hR'' _ ht)
  have htop : Tendsto pt atTop (𝓝 StripPath.topPoint) := fun U hU => by
    obtain ⟨R'', hR''⟩ := StripPath.exists_forall_mem_top hU
    exact mem_map.2 (mem_of_superset (Ici_mem_atTop R'') fun t ht => hR'' _ ht)
  -- the points of the chart
  let qt : ℝ × unitInterval → closedBall (0 : ℂ) 1 := fun x =>
    ⟨discChart 1 (((x.2 : ℝ) : ℂ) + x.1 * I),
      mem_closedBall_zero_iff.2 (norm_discChart_le norm_one (by simp))⟩
  have hqt : Continuous qt := Continuous.subtype_mk
    ((continuous_subtype_val.comp StripPath.stripPoint.continuous).congr
      fun x => by simp [discChart, StripPath.coe_stripPoint, StripPath.stripPair]) _
  have hqval : ∀ (n : ℕ) (x : ℝ × unitInterval),
      cornerForm 1 (diskExtension (u n)) ((x.2 : ℝ), x.1) = u n (qt x) := fun n x =>
    dif_pos (qt x).2
  obtain ⟨R₂, ⟨hR₂, hR₂0⟩, hlo, hhi⟩ :=
    exists_time_near_ends he.continuous hv ⟨s₀, hs₀⟩ hρ R₁
  have hsep : ∀ᶠ n in atTop, ∀ j l : Fin m, j < l → c n j + R₂ ≤ c n l - R₂ :=
    eventually_all.2 fun j => eventually_all.2 fun l => by
      by_cases hjl : j < l
      · exact ((hdrift j l hjl).eventually_ge_atTop (2 * R₂)).mono fun n hn _ => by linarith
      · exact Eventually.of_forall fun n h' => absurd h' hjl
  have hdeep : ∀ᶠ n in atTop, ∀ j, R' + R₂ ≤ c n j ∧ c n j + R₂ ≤ H n - R' :=
    eventually_all.2 fun j => ((hmoves j).eventually_ge_atTop (R' + R₂)).and
      (((hmoves' j).eventually_ge_atTop (R' + R₂)).mono fun n hn => by linarith)
  have hwin := eventually_near_windows hlim hs₀ hs₀B hρ R₂
  filter_upwards [hsep, hdeep, hwin, hgaps, hH.eventually_ge_atTop (2 * R')]
    with n hsep hdeep hwin hgaps hlong Θ hΘ Θ' hΘ' z z' s hs s' hs' hz hz' L hL hd
  obtain rfl : qt (R', ⟨s, hs⟩) = z := Subtype.ext hz.symm
  obtain rfl : qt (H n - R', ⟨s', hs'⟩) = z' := Subtype.ext hz'.symm
  have hza : ∀ j, Circle.exp (Θ' j StripPath.bottomPoint) = h i (p j.castSucc) := fun j => by
    rw [hΘ', (hv j).1]
  have hzb : ∀ j, Circle.exp (Θ' j StripPath.topPoint) = h i (p j.succ) := fun j => by
    rw [hΘ', (hv j).2]
  obtain ⟨C, hC0, hC, hCs, hClast⟩ := exists_gap_lifts (z := fun j => h i (p j)) hza hzb hL
  -- all over a slice in a gap the angle is near one lift
  have hslice : ∀ (j : Fin (m + 1)) (t : ℝ), R₁ ≤ t → t ≤ H n - R₁ →
      (∀ l, l.castSucc < j → c n l + R₁ ≤ t) → (∀ l, j ≤ l.castSucc → t ≤ c n l - R₁) →
      ∀ σ σ' : unitInterval, |Θ (qt (t, σ)) - C j| < π → |Θ (qt (t, σ')) - C j| < π / 2 := by
    intro j t h₁ h₂ h₃ h₄ σ σ' hσ
    have h' := abs_lt_of_cos_pos (D := fun τ => Θ (qt (t, projIcc 0 1 zero_le_one τ)) - C j)
      isPreconnected_Icc ((Θ.continuous.comp (hqt.comp
        (continuous_const.prodMk continuous_projIcc))).sub continuous_const).continuousOn
      (fun τ _ => cos_sub_pos_of_dist (by
        rw [hΘ, hC]
        refine hh i _ _ ?_
        rw [← hqval]
        exact hgaps j t h₁ h₂ h₃ h₄ _ (projIcc 0 1 zero_le_one τ).2))
      σ.2 (by simpa only [projIcc_val] using hσ) σ'.2
    simpa only [projIcc_val] using h'
  have hstart := hslice 0 R' hR' (by linarith) (fun l hl => absurd hl (Fin.not_lt_zero _))
    (fun l _ => by linarith [(hdeep l).1]) ⟨s, hs⟩ ⟨s₀, hs₀⟩ (by rwa [hC0])
  let Φ : ℝ → ℝ := fun t => Θ (qt (t, ⟨s₀, hs₀⟩))
  have hΦ : Continuous Φ := Θ.continuous.comp (hqt.comp (by fun_prop))
  have hline := abs_sub_lift_lt (Φ := Φ) (z := fun j => h i (p j)) (Θ := fun j => Θ' j ∘ pt)
    (a := fun j => Θ' j StripPath.bottomPoint) (b := fun j => Θ' j StripPath.topPoint)
    hR₂0 hsep (s := Icc R' (H n - R')) ordConnected_Icc
    (fun j t ht => ⟨by linarith [ht.1, (hdeep j).1], by linarith [ht.2, (hdeep j).2]⟩) hΦ
    (fun j t ht h1 h2 => by
      simp only [Φ, hΘ]
      refine hh i _ _ ?_
      rw [← hqval]
      exact hgaps j t (hR'.trans ht.1) (ht.2.trans (by linarith))
        (fun l hl => le_trans (by linarith) (h1 l hl))
        (fun l hl => le_trans (h2 l hl) (by linarith)) s₀ hs₀)
    (fun j => (Θ' j).continuous.comp hpt) (fun j => ((Θ' j).continuous.tendsto _).comp hbot)
    (fun j => ((Θ' j).continuous.tendsto _).comp htop) hza hzb
    (fun j τ hτ => by
      simp only [Function.comp_apply, Φ, hΘ, hΘ']
      refine hh i _ _ ?_
      rw [← hqval]
      exact hwin j τ hτ)
    (fun j τ hτ => by simp only [Function.comp_apply, hΘ']; exact hh i _ _ (hlo j τ hτ))
    (fun j τ hτ => by simp only [Function.comp_apply, hΘ']; exact hh i _ _ (hhi j τ hτ))
    hC hCs (t₀ := R') ⟨le_rfl, by linarith⟩ (fun j => by linarith [(hdeep j).1])
    (hstart.trans (half_lt_self Real.pi_pos)) (Fin.last m) (t := H n - R') ⟨by linarith, le_rfl⟩
    (fun j _ => (hdeep j).2) fun j hj => absurd hj (not_le.2 (Fin.castSucc_lt_last j))
  rw [← hClast]
  exact hslice (Fin.last m) (H n - R') (by linarith) (by linarith)
    (fun l _ => by linarith [(hdeep l).2])
    (fun l hl => absurd hl (not_le.2 (Fin.castSucc_lt_last l)))
    ⟨s₀, hs₀⟩ ⟨s', hs'⟩ (hline.trans (half_lt_self Real.pi_pos))

end FurtherProofs.RationalSurgery.FloerAnalysis.Bubble
