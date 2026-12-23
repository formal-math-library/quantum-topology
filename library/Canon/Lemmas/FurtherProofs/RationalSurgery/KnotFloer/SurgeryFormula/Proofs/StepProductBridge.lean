/-
The product at the triangles of a bridge.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.StepLensWindow
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.StepProduct
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.StepSweeps

/-!
# The product at a bridge

Two steps of a bridge cross at the two sides of a wiggle.  A point where strands of two steps meet
is between them only over windows of its residue, so the triangles from one of the crossings to
the passages of one period miss the other, and between the crossings the step that is below
outside is above.  So the lens between the crossings and the triangles from its rising corner are
what the product of two steps needs.  The product has the label one at the passage where the
slots wrap about the longitude and zero at the others, and zero at all of them in the last step.

## Main results

* `KnotFloer.SurgeryFormula.exists_window_of_crossing_mem`: the windows over a crossing in a strip.
* `KnotFloer.SurgeryFormula.second_crossing_notMem`, `first_crossing_notMem`: the other crossing
  is outside.
* `KnotFloer.SurgeryFormula.IsStepPair.lt_between`: the order inside the wiggle.
* `KnotFloer.SurgeryFormula.bridgeStrip_label`: the labels.
* `KnotFloer.SurgeryFormula.IsStepSystem.exists_bridgeLens`, `exists_bridgeLens_above`: the lenses.
* `KnotFloer.SurgeryFormula.IsStepSystem.exists_generic_product_bridge`,
  `exists_generic_product_bridge_last`: cycles and products at generic choices.
-/

open scoped Manifold ContDiff Topology Real ENNReal
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FurtherProofs.RationalSurgery.FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.HS FloerAnalysis.Weighted
  HeegaardFloer HeegaardFloer.CurveFamily
open FloerAnalysis.Diag (level)
open FloerAnalysis.Isotopy (abs_wave_le)
open FloerAnalysis.Degeneration (Gen)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1} {t : ℕ}
  {T : Knot.Tube K} {φT : Fin t → E3 → Y} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  {ι : S → Y} {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ} {q : ℕ} {N : ℤ}
  {ε b' b : ℝ} {L' L : ℤ → ℝ → ℝ}

section Crossings

variable (W : IsTubeFrame T φT ι F a₀ δ₀ σ) (hι : Injective ι)
  (hL' : IsBandStrands q N ε b' L') (hL : IsBandStrands q N ε b L)

include W hι hL' hL

/-- **The windows over a crossing in a strip**: a point where the strands `j` meet is between the
curves only over a window whose strand has the residue of `j`. -/
theorem exists_window_of_crossing_mem {j : ℤ} {θ x₀ x₁ : ℝ} (hθ : |θ| ≤ 3 / 4)
    (he : L' j θ = L j θ)
    (h : F.band F.μ (L j θ, θ) ∈ pairStrip T ι (stackedLevel N a₀ δ₀ (angleStrands σ L))
      (stackedLevel N a₀ δ₀ (angleStrands σ L')) x₀ x₁) :
    ∃ w : ℤ, (q : ℤ) ∣ N * w - j ∧ a₀ + w * (2 * π) - δ₀ * θ ∈ uIcc x₀ x₁ := by
  obtain ⟨w, l, hx, hs⟩ := (band_mem_stepStrip_iff W hι hθ).1 h
  refine ⟨w, ⟨l, ?_⟩, hx⟩
  suffices j + l * q = N * w by linarith
  have e' : L' (j + l * q) θ = L j θ + l * (2 * π) := by rw [hL'.add_mul, he]
  rw [← e'] at hs
  rw [← hL.add_mul] at e'
  rcases lt_trichotomy (j + l * q) (N * w) with hlt | heq | hgt
  · have h1 := hL'.strictMono θ hlt
    have h2 := hL.strictMono θ hlt
    rcases mem_uIcc.1 hs with hs | hs <;> linarith [hs.1, hs.2]
  · exact heq
  · have h1 := hL'.strictMono θ hgt
    have h2 := hL.strictMono θ hgt
    rcases mem_uIcc.1 hs with hs | hs <;> linarith [hs.1, hs.2]

/-- **The second crossing is outside** the triangles from the first to the passages of the period
after it. -/
theorem second_crossing_notMem {n₀ i : ℤ} {θ₁ θ₂ : ℝ} (hθ : θ₁ < θ₂) (hθ₁ : |θ₁| ≤ 3 / 4)
    (hθ₂ : θ₂ ∈ Ioo (-(3 / 4)) 0) (he : L' (N * n₀) θ₂ = L (N * n₀) θ₂)
    (hi : i ∈ Ioc n₀ (n₀ + q)) :
    F.band F.μ (L (N * n₀) θ₂, θ₂) ∉ pairStrip T ι (stackedLevel N a₀ δ₀ (angleStrands σ L))
      (stackedLevel N a₀ δ₀ (angleStrands σ L'))
      (a₀ + n₀ * (2 * π) - δ₀ * θ₁) (a₀ + i * (2 * π)) := by
  intro h
  obtain ⟨w, hw, hx⟩ := exists_window_of_crossing_mem W hι hL' hL
    (abs_le.2 ⟨hθ₂.1.le, by linarith [hθ₂.2]⟩) he h
  have hδ := W.pos
  have hδ1 := W.le_one
  have hπ := Real.pi_gt_three
  have hn : (n₀ : ℝ) + 1 ≤ i := by exact_mod_cast hi.1
  have h1 := mul_le_mul_of_nonneg_left (abs_le.1 hθ₁).1 hδ.le
  rw [uIcc_of_le (by nlinarith)] at hx
  have hlo : (n₀ : ℝ) < w := by nlinarith [hx.1, mul_lt_mul_of_pos_left hθ hδ]
  have hhi : (w : ℝ) < i := by nlinarith [hx.2, mul_lt_mul_of_pos_left hθ₂.2 hδ]
  have hlo' : n₀ < w := by exact_mod_cast hlo
  have hhi' : w < i := by exact_mod_cast hhi
  obtain ⟨c, hc⟩ : (q : ℤ) ∣ w - n₀ :=
    hL.coprime.dvd_of_dvd_mul_left (by rwa [mul_sub])
  have := Int.le_of_dvd (by linarith) (Dvd.intro c hc.symm)
  linarith [hi.2]

/-- **The first crossing is outside** the triangles from the second to the passages of the period
before it. -/
theorem first_crossing_notMem {n₀ i : ℤ} {θ₁ θ₂ : ℝ} (hθ : θ₁ < θ₂) (hθ₁ : |θ₁| ≤ 3 / 4)
    (hθ₂ : θ₂ < 0) (he : L' (N * n₀) θ₁ = L (N * n₀) θ₁) (hi : i ∈ Ioc (n₀ - q) n₀) :
    F.band F.μ (L (N * n₀) θ₁, θ₁) ∉ pairStrip T ι (stackedLevel N a₀ δ₀ (angleStrands σ L))
      (stackedLevel N a₀ δ₀ (angleStrands σ L'))
      (a₀ + n₀ * (2 * π) - δ₀ * θ₂) (a₀ + i * (2 * π)) := by
  intro h
  obtain ⟨w, hw, hx⟩ := exists_window_of_crossing_mem W hι hL' hL hθ₁ he h
  have hδ := W.pos
  have hδ1 := W.le_one
  have hπ := Real.pi_gt_three
  have hn : (i : ℝ) ≤ n₀ := by exact_mod_cast hi.2
  have h1 := mul_le_mul_of_nonneg_left (abs_le.1 hθ₁).1 hδ.le
  rw [uIcc_of_ge (by nlinarith [mul_lt_mul_of_pos_left hθ₂ hδ])] at hx
  have hhi : (w : ℝ) < n₀ := by nlinarith [hx.2, mul_lt_mul_of_pos_left hθ hδ]
  have hlo : (i : ℝ) < w + 1 := by nlinarith [hx.1]
  have hlo' : i < w + 1 := by exact_mod_cast hlo
  have hhi' : w < n₀ := by exact_mod_cast hhi
  obtain ⟨c, hc⟩ : (q : ℤ) ∣ n₀ - w := hL.coprime.dvd_of_dvd_mul_left (by
    rw [mul_sub]; exact dvd_sub_comm.1 hw)
  have := Int.le_of_dvd (by linarith) (Dvd.intro c hc.symm)
  linarith [hi.1]

end Crossings

/-- **Between the two crossings** the step of the lower base is above. -/
theorem IsStepPair.lt_between {r : ℤ} {l₁ h₁ l₂ h₂ : ℝ}
    (hP : IsStepPair q 0 r L' L l₁ h₁ l₂ h₂) (hL' : IsBandStrands q N ε b' L')
    (hL : IsBandStrands q N ε b L) (hb : b' < b) (hle : h₁ ≤ l₂) {i : ℤ} {θ₁ θ₂ θ : ℝ}
    (hθ₁ : θ₁ ∈ Ioo l₁ h₁) (hθ₂ : θ₂ ∈ Ioo l₂ h₂) (e₁ : L' i θ₁ = L i θ₁)
    (e₂ : L' i θ₂ = L i θ₂) (hθ : θ ∈ Ioo θ₁ θ₂) : L i θ < L' i θ := by
  have hr := (hP.meet i i θ₁ e₁).2.1
  obtain ⟨_, -, u₁⟩ := hP.existsUnique_first i hr
  obtain ⟨_, -, u₂⟩ := hP.existsUnique_second i hr
  simp only [add_zero] at u₁ u₂
  have hd : deriv (fun x => L' i x - L i x) θ₂ ≠ 0 := by
    rw [deriv_fun_sub ((hL'.contDiff i).differentiable (by simp) θ₂)
      ((hL.contDiff i).differentiable (by simp) θ₂)]
    exact sub_ne_zero.2 (hP.deriv_ne i i θ₂ e₂)
  have h := mul_neg_of_unique_zero (f := fun x => L' i x - L i x)
    ((hL'.contDiff i).continuous.sub (hL.contDiff i).continuous)
    (show θ₂ ∈ Ioo θ h₂ from ⟨hθ.2, hθ₂.2⟩) (sub_eq_zero.2 e₂) hd fun x hx h0 => by
      rcases (hP.meet i i x (sub_eq_zero.1 h0)).2.2 with h' | h'
      · linarith [hx.1, hθ.1, (u₁ x ⟨h', sub_eq_zero.1 h0⟩).trans (u₁ θ₁ ⟨hθ₁, e₁⟩).symm]
      · exact (u₂ x ⟨h', sub_eq_zero.1 h0⟩).trans (u₂ θ₂ ⟨hθ₂, e₂⟩).symm
  exact sub_pos.1 (pos_of_mul_neg_left h
    (sub_nonpos.2 (hP.lt_of_ge hL' hL hb hle i le_rfl).le))

/-- **The labels of the triangles of a bridge**: one at the passage where the slots wrap, zero at
the others of the period. -/
theorem bridgeStrip_label (W : IsTubeFrame T φT ι F a₀ δ₀ σ) (hι : Injective ι) {n : ℤ}
    {m p k : ℕ} {ξ ζ : ℝ} {κ : ℤ → ℝ} (hN : IsCoprime (q : ℤ) N) (hq : 0 < q) (hε : 0 < ε)
    (hξ : 0 ≤ ξ) (hζ : 0 ≤ ζ) (hlo : F.s₀ - π < b - (p + 1) * ξ)
    (hhi : b + ε * q + (p + 1) * ζ ≤ F.s₀ + π) {θ₁ : ℝ}
    (hθ₁ : θ₁ ∈ Ioo (-(3 / 4) : ℝ) (-(1 / 4))) {n₀ i : ℤ} (hi : i ∈ Ioc n₀ (n₀ + q)) :
    let Z := pairStrip T ι
      (stackedLevel N a₀ δ₀ (angleStrands σ (stepLevel q n m ε b ξ (fun _ => ζ) κ p)))
      (stackedLevel N a₀ δ₀ (angleStrands σ (stepLevel q n m ε b ξ (fun _ => ζ) κ (p + 1))))
      (a₀ + n₀ * (2 * π) - δ₀ * θ₁) (a₀ + i * (2 * π))
    Z.indicator (1 : S → ZMod k) F.zPoint - Z.indicator 1 F.wPoint =
      if (q : ℤ) ∣ N * i - p then 1 else 0 := by
  intro Z
  classical
  have hz : F.zPoint ∈ Z ↔ ∃ w ∈ Ioc n₀ i, (q : ℤ) ∣ N * w - p :=
    zPoint_mem_bridgeStrip_iff W hι hq hε hξ hζ hlo hhi hθ₁ hi.1
  have hw : F.wPoint ∈ Z ↔ ∃ w ∈ Ioo n₀ i, (q : ℤ) ∣ N * w - p :=
    wPoint_mem_bridgeStrip_iff W hι hq hε hξ hζ hlo hhi hθ₁ hi.1
  simp only [indicator_apply, Pi.one_apply]
  by_cases hd : (q : ℤ) ∣ N * i - p
  · rw [if_pos (hz.2 ⟨i, ⟨hi.1, le_rfl⟩, hd⟩),
      if_neg fun h => let ⟨_, hw', hdw⟩ := hw.1 h; not_dvd_of_mem_Ioo hN hi hw' hd hdw,
      if_pos hd, sub_zero]
  · have hzw : F.zPoint ∈ Z ↔ F.wPoint ∈ Z := by
      rw [hz, hw]
      exact ⟨fun ⟨w, hw', hdw⟩ => ⟨w, ⟨hw'.1, hw'.2.lt_of_ne fun e => hd (e ▸ hdw)⟩, hdw⟩,
        fun ⟨w, hw', hdw⟩ => ⟨w, ⟨hw'.1, hw'.2.le⟩, hdw⟩⟩
    rw [if_neg hd]
    simp only [hzw, sub_self]

section Lens

variable [RiemannSurface S] {η : ℝ} {v' v : ℝ × ℝ} {γ' γ : Circle → S} {r : ℤ} {l₁ h₁ l₂ h₂ : ℝ}

omit [RiemannSurface S] in
/-- The common points of two steps are the crossings of any one strand of the residue. -/
theorem IsStepSystem.inter_eq_of_crossings
    (D : IsStepSystem T φT ι F a₀ δ₀ σ q N ε b' b η L' L v' v γ' γ 0 r l₁ h₁ l₂ h₂) {i : ℤ}
    {θ₁ θ₂ : ℝ} (hθ₁ : θ₁ ∈ Ioo l₁ h₁) (hθ₂ : θ₂ ∈ Ioo l₂ h₂) (e₁ : L' i θ₁ = L i θ₁)
    (e₂ : L' i θ₂ = L i θ₂) :
    range γ' ∩ range γ = {F.band F.μ (L i θ₁, θ₁), F.band F.μ (L i θ₂, θ₂)} := by
  obtain ⟨l, hl⟩ := (D.pair.meet i i θ₁ e₁).2.1
  obtain rfl : i = r + l * q := by linarith
  obtain ⟨t₁, t₂, m₁, m₂, f₁, f₂, -, he⟩ := D.inter_curves
  obtain ⟨_, -, u₁⟩ := D.pair.existsUnique_first r (by simp)
  obtain ⟨_, -, u₂⟩ := D.pair.existsUnique_second r (by simp)
  have base : ∀ {θ}, L' (r + l * q) θ = L (r + l * q) θ → L' (r + 0) θ = L r θ := fun {θ} e => by
    rw [D.upper.strands.add_mul, D.lower.strands.add_mul] at e
    rw [add_zero]
    linarith
  obtain rfl : θ₁ = t₁ := (u₁ θ₁ ⟨hθ₁, base e₁⟩).trans (u₁ t₁ ⟨m₁, f₁⟩).symm
  obtain rfl : θ₂ = t₂ := (u₂ θ₂ ⟨hθ₂, base e₂⟩).trans (u₂ t₂ ⟨m₂, f₂⟩).symm
  rw [D.lower.strands.add_mul, D.lower.strands.add_mul, (F.isBand F.μ).periodic_int,
    (F.isBand F.μ).periodic_int]
  exact he

variable [Nonempty S]

/-- **The lens of a bridge**, rising at the first crossing: the step of the lower base is above
between the crossings, and the two curves meet nowhere else. -/
theorem IsStepSystem.exists_bridgeLens
    (D : IsStepSystem T φT ι F a₀ δ₀ σ q N ε b' b η L' L v' v γ' γ 0 r l₁ h₁ l₂ h₂) (hb : b' < b)
    {p₀ : S} (hp₀ : p₀ ∉ circleSet (waveFamily F v' γ') ∪ circleSet (waveFamily F v γ))
    {i : ℤ} {θ₁ θ₂ : ℝ} (hθ₁ : θ₁ ∈ Ioo l₁ h₁) (hθ₂ : θ₂ ∈ Ioo l₂ h₂)
    (e₁ : L' i θ₁ = L i θ₁) (e₂ : L' i θ₂ = L i θ₂) :
    ∃ (G : ℝ × ℝ → S) (lo hi ρ s₁ s₂ : ℝ) (hh : ℝ → ℝ),
      IsLensWindow (D.isMovePair.diagram hp₀) G lo hi ρ s₁ s₂ hh F.μ F.μ ∧
      G (s₁, 0) = F.band F.μ (L i θ₁, θ₁) ∧ G (s₂, 0) = F.band F.μ (L i θ₂, θ₂) ∧
      (∀ x ∈ range γ', x ∈ range γ → x = G (s₁, 0) ∨ x = G (s₂, 0)) ∧
      G '' lensSet s₁ s₂ hh ⊆
        F.band F.μ '' {x | x.2 ∈ Ioo θ₁ θ₂ ∧ x.1 ∈ uIcc (L' i x.2) (L i x.2)} := by
  obtain ⟨G, lo, hi, ρ, s₁, s₂, hh, hW, h1, h2, h3⟩ := D.exists_lensWindow hp₀ hθ₁ hθ₂
    (by rwa [add_zero]) (by rwa [add_zero]) (ta := θ₁) (tb := θ₂) rfl fun θ hθ => by
      rw [add_zero]
      exact mul_pos_of_neg_of_neg (sub_neg.2 (hθ.1.trans hθ.2)) (sub_neg.2
        (D.pair.lt_between D.upper.strands D.lower.strands hb D.zone_le hθ₁ hθ₂ e₁ e₂ hθ))
  refine ⟨G, lo, hi, ρ, s₁, s₂, hh, hW, h1, h2, fun x hx hx' => ?_,
    by simpa only [add_zero] using h3⟩
  rw [h1, h2]
  exact (D.inter_eq_of_crossings hθ₁ hθ₂ e₁ e₂).subset ⟨hx, hx'⟩

/-- **The lens under a curve of higher base**, rising at the second crossing, as in the last step
of a bridge. -/
theorem IsStepSystem.exists_bridgeLens_above
    (D : IsStepSystem T φT ι F a₀ δ₀ σ q N ε b' b η L' L v' v γ' γ 0 r l₁ h₁ l₂ h₂) (hb : b < b')
    {p₀ : S} (hp₀ : p₀ ∉ circleSet (waveFamily F v' γ') ∪ circleSet (waveFamily F v γ))
    {i : ℤ} {θ₁ θ₂ : ℝ} (hθ₁ : θ₁ ∈ Ioo l₁ h₁) (hθ₂ : θ₂ ∈ Ioo l₂ h₂)
    (e₁ : L' i θ₁ = L i θ₁) (e₂ : L' i θ₂ = L i θ₂) :
    ∃ (G : ℝ × ℝ → S) (lo hi ρ s₁ s₂ : ℝ) (hh : ℝ → ℝ),
      IsLensWindow (D.isMovePair.diagram hp₀) G lo hi ρ s₁ s₂ hh F.μ F.μ ∧
      G (s₁, 0) = F.band F.μ (L i θ₂, θ₂) ∧ G (s₂, 0) = F.band F.μ (L i θ₁, θ₁) ∧
      (∀ x ∈ range γ', x ∈ range γ → x = G (s₁, 0) ∨ x = G (s₂, 0)) ∧
      G '' lensSet s₁ s₂ hh ⊆
        F.band F.μ '' {x | x.2 ∈ Ioo θ₁ θ₂ ∧ x.1 ∈ uIcc (L' i x.2) (L i x.2)} := by
  obtain ⟨G, lo, hi, ρ, s₁, s₂, hh, hW, h1, h2, h3⟩ := D.exists_lensWindow hp₀ hθ₁ hθ₂
    (by rwa [add_zero]) (by rwa [add_zero]) (ta := θ₂) (tb := θ₁) (pair_comm _ _) fun θ hθ => by
      rw [add_zero]
      exact mul_pos (sub_pos.2 (hθ.1.trans hθ.2)) (sub_pos.2 (D.pair.symm_zero.lt_between
        D.lower.strands D.upper.strands hb D.zone_le hθ₁ hθ₂ e₁.symm e₂.symm hθ))
  refine ⟨G, lo, hi, ρ, s₁, s₂, hh, hW, h1, h2, fun x hx hx' => ?_,
    by simpa only [add_zero] using h3⟩
  rw [h1, h2]
  exact ((D.inter_eq_of_crossings hθ₁ hθ₂ e₁ e₂).subset ⟨hx, hx'⟩).symm

end Lens

section Product

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace E3 Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1} {t : ℕ} {T : Knot.Tube K}
  {φT : Fin t → E3 → Y} {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  {oX : Manifold.Orientation (𝓡 2) X} {C : X × ℝ → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S]
  {Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X} {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ}
  {q : ℕ} {N : ℤ} {ε b' b η : ℝ} {L' L : ℤ → ℝ → ℝ} {v' v : ℝ × ℝ} {γ' γ : Circle → S}
  {r : ℤ} {l₁ h₁ l₂ h₂ : ℝ}

/-- In every period some passage has each residue. -/
theorem exists_passage_of_residue {q : ℕ} (hq : 0 < q) {N : ℤ} (hN : IsCoprime (q : ℤ) N)
    (n₀ k : ℤ) : ∃ i ∈ Ioc n₀ (n₀ + q), (q : ℤ) ∣ N * i - k := by
  have hqz : (0 : ℤ) < q := by exact_mod_cast hq
  set w := strandWindow q N k with hw
  refine ⟨n₀ + 1 + (w - (n₀ + 1)) % q, ⟨by linarith [Int.emod_nonneg (w - (n₀ + 1)) hqz.ne'],
    by linarith [Int.emod_lt_of_pos (w - (n₀ + 1)) hqz]⟩,
    ⟨-(N * ((w - (n₀ + 1)) / q)) - strandTurns q N k, ?_⟩⟩
  linear_combination N * Int.emod_add_mul_ediv (w - (n₀ + 1)) q + strandWindow_spec hN k

/-- Strands of one residue are at one point of the band. -/
theorem IsBandStrands.band_eq (hL : IsBandStrands q N ε b L) {i j : ℤ} (h : (q : ℤ) ∣ i - j)
    (θ : ℝ) : F.band F.μ (L i θ, θ) = F.band F.μ (L j θ, θ) := by
  obtain ⟨l, hl⟩ := h
  rw [show i = j + l * q by linarith, hL.add_mul, (F.isBand F.μ).periodic_int]

omit [T2Space Y] [IsManifold (𝓡 3) ∞ Y] [IsManifold (𝓡 2) ∞ X] in
/-- A point between two strands in one window is in their strips over it. -/
theorem band_mem_windowStrip (W : IsTubeFrame T φT (level C ∘ Φ) F a₀ δ₀ σ)
    (hι : Injective (level C ∘ Φ)) {w : ℤ} {s θ : ℝ} (hθ : |θ| ≤ 3 / 4)
    (hs : s ∈ uIcc (L' (N * w) θ) (L (N * w) θ)) :
    F.band F.μ (s, θ) ∈ pairStrip T (level C ∘ Φ) (stackedLevel N a₀ δ₀ (angleStrands σ L))
      (stackedLevel N a₀ δ₀ (angleStrands σ L')) (a₀ + w * (2 * π) - δ₀ * θ)
      (a₀ + w * (2 * π) - δ₀ * θ) :=
  (band_mem_stepStrip_iff W hι hθ).2 ⟨w, 0, left_mem_uIcc, by simpa using hs⟩

variable [RiemannSurface S]

omit [T2Space Y] [IsManifold (𝓡 3) ∞ Y] [IsManifold (𝓡 2) ∞ X] [RiemannSurface S] in
/-- The segment between the basepoints misses both families and the tunnels. -/
theorem IsStepSystem.segment_mem_tripleOutside
    (D : IsStepSystem T φT (level C ∘ Φ) F a₀ δ₀ σ q N ε b' b η L' L v' v γ' γ 0 r l₁ h₁ l₂ h₂)
    (hfree' : ∀ j (s : ℝ), |s| ≤ 1 / 4 → F.s₀ ≠ L' j s)
    (hfree : ∀ j (s : ℝ), |s| ≤ 1 / 4 → F.s₀ ≠ L j s) {θ : ℝ} (hθ : |θ| ≤ 1 / 4) :
    F.band F.μ (F.s₀, θ) ∉ circleSet (waveFamily F v' γ') ∪ circleSet (waveFamily F v γ) ∧
      (θ ≠ 0 → F.band F.μ (F.s₀, θ) ∈
        tripleOutside F (waveFamily F v' γ') (waveFamily F v γ) F.core) := by
  have hθ1 : |θ| < 1 := hθ.trans_lt (by norm_num)
  have hoff : F.band F.μ (F.s₀, θ) ∉
      circleSet (waveFamily F v' γ') ∪ circleSet (waveFamily F v γ) := fun e => e.elim
    (D.upper.band_notMem_wave D.waves.small' (hθ.trans (by norm_num)) fun j => hfree' j _ hθ)
    (D.lower.band_notMem_wave D.waves.small (hθ.trans (by norm_num)) fun j => hfree j _ hθ)
  refine ⟨hoff, fun h0 => ⟨fun e => e.elim hoff (F.notMem_core hθ1 h0), fun j hj u hu e => ?_⟩⟩
  refine hj (F.band_disjoint j F.μ _ _ ?_ hθ1 e)
  rw [abs_div, abs_two]
  linarith

variable [Nonempty S] [PreconnectedSpace S] {n : ℤ} {m p : ℕ} {ξ ζ : ℝ} {κ : ℤ → ℝ}

open Classical in
/-- **The product at a bridge.**  At generic choices the first crossing of two steps of a bridge
and the crossings of all residues with the core are cycles, and their product is the crossing of
the same residue, with the label one at the residue of `p` and zero at the others. -/
theorem IsStepSystem.exists_generic_product_bridge [Fact (1 ≤ (3 : ℝ≥0∞))]
    (D : IsStepSystem T φT (level C ∘ Φ) F a₀ δ₀ σ q N ε (b - (p + 1 : ℕ) * ξ) (b - p * ξ) η
      (stepLevel q n m ε b ξ (fun _ => ζ) κ (p + 1)) (stepLevel q n m ε b ξ (fun _ => ζ) κ p)
      v' v γ' γ 0 r l₁ h₁ l₂ h₂)
    (h : SurfaceCollar oY T φT oX C) (hφ : IsTunnelCharts T.closedTube φT) (hε : 0 < ε)
    (hεq : ε * q ≤ 2 * π) (hξ : 0 < ξ) (hξε : ξ < ε) (hζ : 0 ≤ ζ) (hl₁ : -(3 / 4) ≤ l₁)
    (hh₂ : h₂ ≤ -(1 / 4)) (hlo : F.s₀ - π < b - (p + 1) * ξ)
    (hhi : b + ε * q + (p + 1) * ζ ≤ F.s₀ + π)
    (hout : ∀ j, ∃ k : ℤ, |b - p * ξ + slotLevel q ε j - k * (2 * π) - F.s₀| < η ∧
      |b - (p + 1 : ℕ) * ξ + slotLevel q ε j - k * (2 * π) - F.s₀| < η)
    {x₀ : S}
    (hx₀ : ∀ i, x₀ ∉ circleSet (stepFamilies F v' v γ' γ i))
    (hx₀t : ∀ j, j ≠ F.μ → ∀ u : ℝ × ℝ, |u.2| < 1 → tunnelBand F j u ≠ x₀)
    (hx₀K : ∀ x₁ x₂, x₀ ∉ pairStrip T (level C ∘ Φ) (stackedLevel N a₀ δ₀ (angleStrands σ
      (stepLevel q n m ε b ξ (fun _ => ζ) κ p))) (stackedLevel N a₀ δ₀ (angleStrands σ
      (stepLevel q n m ε b ξ (fun _ => ζ) κ (p + 1)))) x₁ x₂)
    (hfree' : ∀ j (s : ℝ), |s| ≤ 1 / 4 → F.s₀ ≠ (stepLevel q n m ε b ξ (fun _ => ζ) κ (p + 1)) j s)
    (hfree : ∀ j (s : ℝ), |s| ≤ 1 / 4 → F.s₀ ≠ (stepLevel q n m ε b ξ (fun _ => ζ) κ p) j s)
    (hadm : (D.quadruple x₀ hx₀).IsAdmissible) (Δ : MultiAnalyticData (D.quadruple x₀ hx₀))
    (I : MinusParity.SystemInputs)
    (hhat : (Δ.pairData 1 2 (by decide)).HoldsForGenericPath fun J =>
      (D.isMovePair.diagram (fun e => e.elim (hx₀ 1) (hx₀ 2) : x₀ ∉ circleSet
        (waveFamily F v' γ') ∪ circleSet (waveFamily F v γ))).hatDifferential J = 0)
    {θ₁ : ℝ} (hθ₁ : θ₁ ∈ Ioo l₁ h₁)
    (he : (stepLevel q n m ε b ξ (fun _ => ζ) κ (p + 1)) r θ₁ =
      (stepLevel q n m ε b ξ (fun _ => ζ) κ p) r θ₁)
    {x : Gen (waveFamily F v' γ') (waveFamily F v γ)} {y : Fin q → Gen (waveFamily F v γ) F.core}
    {z₀ : Fin q → Gen (waveFamily F v' γ') F.core}
    (hx : x.1 = moveTuple F v' v (F.band F.μ ((stepLevel q n m ε b ξ (fun _ => ζ) κ p) r θ₁, θ₁)))
    (hy : ∀ c : Fin q, (y c).1 = moveTuple F v 0
      (F.band F.μ ((stepLevel q n m ε b ξ (fun _ => ζ) κ p) (c : ℕ) 0, 0)))
    (hz : ∀ c : Fin q, (z₀ c).1 = moveTuple F v' 0
      (F.band F.μ ((stepLevel q n m ε b ξ (fun _ => ζ) κ (p + 1)) (c : ℕ) 0, 0)))
    (N₁ M : ℕ) :
    ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace (D.quadruple x₀ hx₀).Surface
        (D.quadruple x₀ hx₀).d) : (D.quadruple x₀ hx₀).PathOn),
      ∃ P₁₂ P₂₃ P₁₃ : (D.quadruple x₀ hx₀).PathOn → Prop,
      (Δ.pairData 1 2 (by decide)).HoldsForGenericPath P₁₂ ∧
      (Δ.pairData 2 3 (by decide)).HoldsForGenericPath P₂₃ ∧
      (Δ.pairData 1 3 (by decide)).HoldsForGenericPath P₁₃ ∧
      ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O, (Δ.pairData 1 2 (by decide)).IsPath J₁ →
        (Δ.pairData 2 3 (by decide)).IsPath J₂ → (Δ.pairData 1 3 (by decide)).IsPath J₃ →
        P₁₂ J₁ → P₂₃ J₂ → P₁₃ J₃ →
        (∀ u, discSum (twistedValue N₁ M) (waveFamily F v' γ') (waveFamily F v γ)
          ![x₀, F.wPoint, F.zPoint]
          (show ℝ → ∀ p : SymmetricProductSpace S (t + 1),
            TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) p
            from J₁) x u = 0) ∧
        (∀ c u, discSum (twistedValue N₁ M) (waveFamily F v' γ') F.core ![x₀, F.wPoint, F.zPoint]
          (show ℝ → ∀ p : SymmetricProductSpace S (t + 1),
            TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) p
            from J₃) (z₀ c) u = 0) ∧
        (∀ c u, discSum (twistedValue N₁ M) (waveFamily F v γ) F.core ![x₀, F.wPoint, F.zPoint]
          (show ℝ → ∀ p : SymmetricProductSpace S (t + 1),
            TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) p
            from J₂) (y c) u = 0) ∧
        ∀ Q, HoldsForGenericTriangleFamily (range ∘ (D.quadruple x₀ hx₀).curve 1)
            (range ∘ (D.quadruple x₀ hx₀).curve 2) (range ∘ (D.quadruple x₀ hx₀).curve 3)
            Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ Q →
          ∃ L₀, Q L₀ ∧ ∀ c u,
            triangleSum (twistedValue N₁ M) (waveFamily F v' γ') (waveFamily F v γ) F.core
              ![x₀, F.wPoint, F.zPoint]
              (show ℂ → ∀ p : SymmetricProductSpace S (t + 1),
                TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) p
                from L₀) x (y c) u =
              if u = z₀ c then AddMonoidAlgebra.single
                (if (q : ℤ) ∣ ((c : ℕ) : ℤ) - p then (1 : ZMod M) else 0) 1
              else 0 := by
  have hL' := D.upper.strands
  have hL := D.lower.strands
  have hb : b - (p + 1 : ℕ) * ξ < b - p * ξ := by push_cast; linarith
  have hW₀ := D.upper.frame
  have hι := D.upper.injective
  set n₀ := strandWindow q N r with hn
  have hn₀ : (q : ℤ) ∣ N * n₀ - r :=
    ⟨-strandTurns q N r, by linear_combination strandWindow_spec hL.coprime r⟩
  obtain ⟨l, hl⟩ := hn₀
  have hl' : N * n₀ = r + l * q := by linarith
  have e₁ : (stepLevel q n m ε b ξ (fun _ => ζ) κ (p + 1)) (N * n₀) θ₁ =
      (stepLevel q n m ε b ξ (fun _ => ζ) κ p) (N * n₀) θ₁ := by
    rw [hl', hL'.add_mul, hL.add_mul, he]
  obtain ⟨θ₂, ⟨hθ₂, e₂⟩, -⟩ := D.pair.existsUnique_second (N * n₀) ⟨l, by linarith⟩
  rw [add_zero] at e₂
  obtain ⟨G, lo, hi, ρ, s₁, s₂, hh, hW, hG₁, hG₂, hmeet, himg⟩ := D.exists_bridgeLens hb
    (fun e => e.elim (hx₀ 1) (hx₀ 2) : x₀ ∉ circleSet (waveFamily F v' γ') ∪
      circleSet (waveFamily F v γ)) hθ₁ hθ₂ e₁ e₂
  choose i hi hires using fun c : Fin q => exists_passage_of_residue hL.pos hL.coprime n₀ (c : ℕ)
  choose E Φ' Ψ ψ hreg hmI hI h1 hK hreach using fun c => D.exists_crossingRegion h hφ hε hεq hb
    (by push_cast; linarith) (by linarith) hout ⟨l, by linarith⟩ hθ₁ e₁ (hi c)
  obtain ⟨hθ₁0, hθ₂0⟩ : |θ₁| ≤ 3 / 4 ∧ |θ₂| ≤ 3 / 4 :=
    ⟨(D.zone θ₁ (Or.inl hθ₁)).2.le, (D.zone θ₂ (Or.inr hθ₂)).2.le⟩
  have hθ₁m : θ₁ ∈ Ioo (-(3 / 4) : ℝ) (-(1 / 4)) :=
    ⟨by linarith [hθ₁.1], by linarith [hθ₁.2, D.zone_le, hθ₂.1, hθ₂.2]⟩
  have hseg := fun {θ : ℝ} (hθ : |θ| ≤ 1 / 4) => D.segment_mem_tripleOutside hfree' hfree hθ
  obtain ⟨O, hO, P₁, P₂, P₃, g₁, g₂, g₃, hgen⟩ := D.exists_generic_product_of_regions hx₀ hadm Δ I
    (w := ![x₀, F.wPoint, F.zPoint]) rfl
    (Fin.forall_fin_succ.2 ⟨⟨fun e => e.elim (fun e => e.elim (hx₀ 1) (hx₀ 2)) (hx₀ 3), hx₀t⟩,
      Fin.forall_fin_two.2 ⟨(hseg (by norm_num)).2 (by norm_num),
        (hseg (by norm_num)).2 (by norm_num)⟩⟩)
    (Z := (fun θ => F.band F.μ (F.s₀, θ)) '' Icc (-(1 / 4)) (1 / 4))
    (isPreconnected_Icc.image _ (((F.isBand F.μ).contMDiff.continuous.comp
      (by fun_prop)).continuousOn))
    ⟨-(1 / 4), ⟨le_rfl, by norm_num⟩, rfl⟩ ⟨1 / 4, ⟨by norm_num, le_rfl⟩, rfl⟩
    (by rintro _ ⟨θ, hθ, rfl⟩; exact (hseg (abs_le.2 hθ)).1) hW
    (fun e => by
      obtain ⟨⟨s, θ⟩, ⟨hθ, hs⟩, e'⟩ := himg e
      exact hx₀K _ _ (e' ▸ band_mem_windowStrip hW₀ hι
        (abs_le.2 ⟨by linarith [hθ.1, hθ₁m.1], by linarith [hθ.2, hθ₂.2]⟩) hs))
    hmeet hhat hreg (fun c k hk u hu => hK c k hk u (hu.trans (by norm_num)))
    (fun c => ⟨hreach c v' γ' (Or.inl ⟨rfl, rfl⟩), hreach c v γ (Or.inr ⟨rfl, rfl⟩)⟩)
    (fun c => (h1 c).trans hG₁.symm) (fun c => hx₀K _ _)
    (fun c => hG₂ ▸ second_crossing_notMem hW₀ hι hL' hL
      ((hθ₁.2.trans_le D.zone_le).trans hθ₂.1) hθ₁0
      ⟨by linarith [hθ₁m.1, hθ₁.2, D.zone_le, hθ₂.1], by linarith [hθ₂.2]⟩ e₂ (hi c))
    (x := x) (y := y) (z₀ := z₀) (by
      rw [hx, hG₁, hL.band_eq (i := r) (j := N * n₀) ⟨-l, by linarith⟩])
    (fun c => by rw [hy c, hI c, hL.band_eq (hires c)])
    (fun c => by rw [hz c, hmI c, hL'.band_eq (hires c)]) N₁ M
  refine ⟨O, hO, P₁, P₂, P₃, g₁, g₂, g₃, fun J₁ o₁ J₂ o₂ J₃ o₃ p₁ p₂ p₃ q₁ q₂ q₃ => ?_⟩
  obtain ⟨c₁, c₂, c₃, hfam⟩ := hgen J₁ o₁ J₂ o₂ J₃ o₃ p₁ p₂ p₃ q₁ q₂ q₃
  refine ⟨c₁, c₂, c₃, fun Q hQ => ?_⟩
  obtain ⟨L₀, hQL, hsum⟩ := hfam Q hQ
  refine ⟨L₀, hQL, fun c u => (hsum c u).trans ?_⟩
  have hlab := bridgeStrip_label (n := n) (m := m) (k := M) (κ := κ) hW₀ hι hL.coprime hL.pos hε
    hξ.le hζ hlo hhi hθ₁m (hi c)
  have hcg : (q : ℤ) ∣ N * i c - p ↔ (q : ℤ) ∣ ((c : ℕ) : ℤ) - p := by
    rw [show N * i c - p = N * i c - (c : ℕ) + (((c : ℕ) : ℤ) - p) by ring,
      dvd_add_right (hires c)]
  simp only [hcg] at hlab
  simp only [Matrix.cons_val, hlab]

open Classical in
/-- **The product at the last step of a bridge**, rising at the second crossing: all labels are
zero. -/
theorem IsStepSystem.exists_generic_product_bridge_last [Fact (1 ≤ (3 : ℝ≥0∞))] {a : ℕ}
    (hp : p = a * q) {τ : ℝ}
    (D : IsStepSystem T φT (level C ∘ Φ) F a₀ δ₀ σ q N ε (b - p * ξ + τ) (b - p * ξ) η
      (twistLevel q n m a ε (b - p * ξ + τ)) (stepLevel q n m ε b ξ (fun _ => ζ) κ p)
      v' v γ' γ 0 r l₁ h₁ l₂ h₂)
    (h : SurfaceCollar oY T φT oX C) (hφ : IsTunnelCharts T.closedTube φT) (hε : 0 < ε)
    (hεq : ε * q ≤ 2 * π) (hξ : 0 ≤ ξ) (hτ : 0 < τ) (hτε : τ < ε) (hζ : 0 ≤ ζ)
    (hh₂ : h₂ ≤ 0) (hlo : F.s₀ - π < b - p * ξ) (hhi : b + ε * q + p * ζ ≤ F.s₀ + π)
    (hout : ∀ j, ∃ k : ℤ, |b - p * ξ + slotLevel q ε j - k * (2 * π) - F.s₀| < η ∧
      |b - p * ξ + τ + slotLevel q ε j - k * (2 * π) - F.s₀| < η)
    {x₀ : S}
    (hx₀ : ∀ i, x₀ ∉ circleSet (stepFamilies F v' v γ' γ i))
    (hx₀t : ∀ j, j ≠ F.μ → ∀ u : ℝ × ℝ, |u.2| < 1 → tunnelBand F j u ≠ x₀)
    (hx₀K : ∀ x₁ x₂, x₀ ∉ pairStrip T (level C ∘ Φ) (stackedLevel N a₀ δ₀ (angleStrands σ
      (stepLevel q n m ε b ξ (fun _ => ζ) κ p))) (stackedLevel N a₀ δ₀ (angleStrands σ
      (twistLevel q n m a ε (b - p * ξ + τ)))) x₁ x₂)
    (hfree' : ∀ j (s : ℝ), |s| ≤ 1 / 4 → F.s₀ ≠ (twistLevel q n m a ε (b - p * ξ + τ)) j s)
    (hfree : ∀ j (s : ℝ), |s| ≤ 1 / 4 → F.s₀ ≠ (stepLevel q n m ε b ξ (fun _ => ζ) κ p) j s)
    (hadm : (D.quadruple x₀ hx₀).IsAdmissible) (Δ : MultiAnalyticData (D.quadruple x₀ hx₀))
    (I : MinusParity.SystemInputs)
    (hhat : (Δ.pairData 1 2 (by decide)).HoldsForGenericPath fun J =>
      (D.isMovePair.diagram (fun e => e.elim (hx₀ 1) (hx₀ 2) : x₀ ∉ circleSet
        (waveFamily F v' γ') ∪ circleSet (waveFamily F v γ))).hatDifferential J = 0)
    {θ₂ : ℝ} (hθ₂ : θ₂ ∈ Ioo l₂ h₂)
    (he : (twistLevel q n m a ε (b - p * ξ + τ)) r θ₂ =
      (stepLevel q n m ε b ξ (fun _ => ζ) κ p) r θ₂)
    {x : Gen (waveFamily F v' γ') (waveFamily F v γ)} {y : Fin q → Gen (waveFamily F v γ) F.core}
    {z₀ : Fin q → Gen (waveFamily F v' γ') F.core}
    (hx : x.1 = moveTuple F v' v (F.band F.μ ((stepLevel q n m ε b ξ (fun _ => ζ) κ p) r θ₂, θ₂)))
    (hy : ∀ c : Fin q, (y c).1 = moveTuple F v 0
      (F.band F.μ ((stepLevel q n m ε b ξ (fun _ => ζ) κ p) (c : ℕ) 0, 0)))
    (hz : ∀ c : Fin q, (z₀ c).1 = moveTuple F v' 0
      (F.band F.μ ((twistLevel q n m a ε (b - p * ξ + τ)) (c : ℕ) 0, 0)))
    (N₁ M : ℕ) :
    ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace (D.quadruple x₀ hx₀).Surface
        (D.quadruple x₀ hx₀).d) : (D.quadruple x₀ hx₀).PathOn),
      ∃ P₁₂ P₂₃ P₁₃ : (D.quadruple x₀ hx₀).PathOn → Prop,
      (Δ.pairData 1 2 (by decide)).HoldsForGenericPath P₁₂ ∧
      (Δ.pairData 2 3 (by decide)).HoldsForGenericPath P₂₃ ∧
      (Δ.pairData 1 3 (by decide)).HoldsForGenericPath P₁₃ ∧
      ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O, (Δ.pairData 1 2 (by decide)).IsPath J₁ →
        (Δ.pairData 2 3 (by decide)).IsPath J₂ → (Δ.pairData 1 3 (by decide)).IsPath J₃ →
        P₁₂ J₁ → P₂₃ J₂ → P₁₃ J₃ →
        (∀ u, discSum (twistedValue N₁ M) (waveFamily F v' γ') (waveFamily F v γ)
          ![x₀, F.wPoint, F.zPoint]
          (show ℝ → ∀ p : SymmetricProductSpace S (t + 1),
            TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) p
            from J₁) x u = 0) ∧
        (∀ c u, discSum (twistedValue N₁ M) (waveFamily F v' γ') F.core ![x₀, F.wPoint, F.zPoint]
          (show ℝ → ∀ p : SymmetricProductSpace S (t + 1),
            TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) p
            from J₃) (z₀ c) u = 0) ∧
        (∀ c u, discSum (twistedValue N₁ M) (waveFamily F v γ) F.core ![x₀, F.wPoint, F.zPoint]
          (show ℝ → ∀ p : SymmetricProductSpace S (t + 1),
            TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) p
            from J₂) (y c) u = 0) ∧
        ∀ Q, HoldsForGenericTriangleFamily (range ∘ (D.quadruple x₀ hx₀).curve 1)
            (range ∘ (D.quadruple x₀ hx₀).curve 2) (range ∘ (D.quadruple x₀ hx₀).curve 3)
            Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ Q →
          ∃ L₀, Q L₀ ∧ ∀ c u,
            triangleSum (twistedValue N₁ M) (waveFamily F v' γ') (waveFamily F v γ) F.core
              ![x₀, F.wPoint, F.zPoint]
              (show ℂ → ∀ p : SymmetricProductSpace S (t + 1),
                TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) p
                from L₀) x (y c) u =
              if u = z₀ c then AddMonoidAlgebra.single (0 : ZMod M) 1
              else 0 := by
  have hL' := D.upper.strands
  have hL := D.lower.strands
  have hb : b - p * ξ < b - p * ξ + τ := by linarith
  have hW₀ := D.upper.frame
  have hι := D.upper.injective
  set n₀ := strandWindow q N r with hn
  have hn₀ : (q : ℤ) ∣ N * n₀ - r :=
    ⟨-strandTurns q N r, by linear_combination strandWindow_spec hL.coprime r⟩
  obtain ⟨l, hl⟩ := hn₀
  have hl' : N * n₀ = r + l * q := by linarith
  have e₂ : (twistLevel q n m a ε (b - p * ξ + τ)) (N * n₀) θ₂ =
      (stepLevel q n m ε b ξ (fun _ => ζ) κ p) (N * n₀) θ₂ := by
    rw [hl', hL'.add_mul, hL.add_mul, he]
  obtain ⟨θ₁, ⟨hθ₁, e₁⟩, -⟩ := D.pair.existsUnique_first (N * n₀) ⟨l, by linarith⟩
  rw [add_zero] at e₁
  obtain ⟨G, lo, hi, ρ, s₁, s₂, hh, hW, hG₁, hG₂, hmeet, himg⟩ := D.exists_bridgeLens_above hb
    (fun e => e.elim (hx₀ 1) (hx₀ 2) : x₀ ∉ circleSet (waveFamily F v' γ') ∪
      circleSet (waveFamily F v γ)) hθ₁ hθ₂ e₁ e₂
  choose i hi hires using fun c : Fin q =>
    exists_passage_of_residue hL.pos hL.coprime (n₀ - q) (c : ℕ)
  simp only [sub_add_cancel] at hi
  choose E Φ' Ψ ψ hreg hmI hI h1 hK hreach using fun c => D.exists_crossingRegion_above h hφ hε hεq
    hb (by linarith) hh₂ hout ⟨l, by linarith⟩ hθ₂ e₂ (hi c)
  obtain ⟨hθ₁0, hθ₂0⟩ : |θ₁| ≤ 3 / 4 ∧ |θ₂| ≤ 3 / 4 :=
    ⟨(D.zone θ₁ (Or.inl hθ₁)).2.le, (D.zone θ₂ (Or.inr hθ₂)).2.le⟩
  have hseg := fun {θ : ℝ} (hθ : |θ| ≤ 1 / 4) => D.segment_mem_tripleOutside hfree' hfree hθ
  obtain ⟨O, hO, P₁, P₂, P₃, g₁, g₂, g₃, hgen⟩ := D.exists_generic_product_of_regions hx₀ hadm Δ I
    (w := ![x₀, F.wPoint, F.zPoint]) rfl
    (Fin.forall_fin_succ.2 ⟨⟨fun e => e.elim (fun e => e.elim (hx₀ 1) (hx₀ 2)) (hx₀ 3), hx₀t⟩,
      Fin.forall_fin_two.2 ⟨(hseg (by norm_num)).2 (by norm_num),
        (hseg (by norm_num)).2 (by norm_num)⟩⟩)
    (Z := (fun θ => F.band F.μ (F.s₀, θ)) '' Icc (-(1 / 4)) (1 / 4))
    (isPreconnected_Icc.image _ (((F.isBand F.μ).contMDiff.continuous.comp
      (by fun_prop)).continuousOn))
    ⟨-(1 / 4), ⟨le_rfl, by norm_num⟩, rfl⟩ ⟨1 / 4, ⟨by norm_num, le_rfl⟩, rfl⟩
    (by rintro _ ⟨θ, hθ, rfl⟩; exact (hseg (abs_le.2 hθ)).1) hW
    (fun e => by
      obtain ⟨⟨s, θ⟩, ⟨hθ, hs⟩, e'⟩ := himg e
      exact hx₀K _ _ (e' ▸ band_mem_windowStrip hW₀ hι
        (abs_le.2 ⟨by linarith [hθ.1, (abs_le.1 hθ₁0).1], by linarith [hθ.2, hθ₂.2]⟩) hs))
    hmeet hhat hreg (fun c k hk u hu => hK c k hk u (hu.trans (by norm_num)))
    (fun c => ⟨hreach c v' γ' (Or.inl ⟨rfl, rfl⟩), hreach c v γ (Or.inr ⟨rfl, rfl⟩)⟩)
    (fun c => (h1 c).trans hG₁.symm) (fun c => hx₀K _ _)
    (fun c => hG₂ ▸ first_crossing_notMem hW₀ hι hL' hL
      ((hθ₁.2.trans_le D.zone_le).trans hθ₂.1) hθ₁0 (by linarith [hθ₂.2]) e₁ (hi c))
    (x := x) (y := y) (z₀ := z₀) (by
      rw [hx, hG₁, hL.band_eq (i := r) (j := N * n₀) ⟨-l, by linarith⟩])
    (fun c => by rw [hy c, hI c, hL.band_eq (hires c)])
    (fun c => by rw [hz c, hmI c, hL'.band_eq (hires c)]) N₁ M
  refine ⟨O, hO, P₁, P₂, P₃, g₁, g₂, g₃, fun J₁ o₁ J₂ o₂ J₃ o₃ p₁ p₂ p₃ q₁ q₂ q₃ => ?_⟩
  obtain ⟨c₁, c₂, c₃, hfam⟩ := hgen J₁ o₁ J₂ o₂ J₃ o₃ p₁ p₂ p₃ q₁ q₂ q₃
  refine ⟨c₁, c₂, c₃, fun Q hQ => ?_⟩
  obtain ⟨L₀, hQL, hsum⟩ := hfam Q hQ
  refine ⟨L₀, hQL, fun c u => (hsum c u).trans ?_⟩
  obtain ⟨hnz, hnw⟩ := basepoints_notMem_lastStrip (N := N) (n := n) (m := m) (κ := κ) hW₀ hι hL.pos
    hε hζ hξ hp hτ.le hτε hlo hhi (a₀ + n₀ * (2 * π) - δ₀ * θ₂) (a₀ + i c * (2 * π))
  simp only [Matrix.cons_val, indicator_of_notMem hnz, indicator_of_notMem hnw, sub_self]

end Product

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
