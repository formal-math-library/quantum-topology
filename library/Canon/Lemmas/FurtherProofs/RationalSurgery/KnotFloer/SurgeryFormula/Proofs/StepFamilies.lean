/-
The families of two consecutive steps and their quadruple.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.ProductPairs
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.StepProfiles
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.StepWaves

/-!
# The families of two consecutive steps

A step system has two curves of one slope whose strands are a step pair, with waves over the cores
of the tunnels in general position.  The two families have exactly two common points of every
index and none of two indices; with the lower circles and the cores they are a quadruple about
every basepoint off them.

## Main definitions

* `KnotFloer.SurgeryFormula.IsStepSystem`: the position.
* `KnotFloer.SurgeryFormula.stepFamilies`: the four families.
* `KnotFloer.SurgeryFormula.IsStepSystem.quadruple`: the quadruple.

## Main results

* `KnotFloer.SurgeryFormula.exists_stepCurve`: curves whose families do not disconnect.
* `KnotFloer.SurgeryFormula.IsStepSystem.curves_cases`, `inter_curves`: the common points at the
  meridian.
* `KnotFloer.SurgeryFormula.IsStepSystem.exists_inter_eq_pair`: the two points of every index.
* `KnotFloer.SurgeryFormula.IsStepSystem.isMovePair`, `crosses`.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FloerAnalysis.Surgery FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Diag
  HeegaardFloer
open FloerAnalysis.Isotopy (IsBand bandDeriv wave periodic_wave abs_wave_le exists_phase wave_sub)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

section Existence

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace E3 Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1} {t : ℕ} {T : Knot.Tube K}
  {φ : Fin t → E3 → Y} {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  {oX : Manifold.Orientation (𝓡 2) X} {C : X × ℝ → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] {Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X}
  {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ} {q : ℕ} {N : ℤ} {ε b η : ℝ}
  {L : ℤ → ℝ → ℝ}

/-- **The curve of band strands with every small wave** over the cores of the tunnels does not
disconnect the surface. -/
theorem exists_stepCurve (h : SurfaceCollar oY T φ oX C) (hφ : IsTunnelCharts T.closedTube φ)
    (W : IsTubeFrame T φ (level C ∘ Φ) F a₀ δ₀ σ)
    (hgap : IsFamilyGap T φ (level C ∘ Φ) F σ η) (hL : IsBandStrands q N ε b L)
    (hb : ∀ j, ∃ k : ℤ, |b + slotLevel q ε j - k * (2 * π) - F.s₀| < η)
    (hd : ∀ j θ i, |θ| < 3 / 4 → L j θ ∈ F.level F.μ i → deriv (L j) θ ≠ 0)
    (hfree : ∀ l i, L l 0 ∉ F.level F.μ i) :
    ∃ γ, IsFractionalSystem T φ (level C ∘ Φ) F a₀ δ₀ σ q N ε b η L γ ∧
      ∀ v : ℝ × ℝ, |v.1| + |v.2| ≤ 1 / 4 → IsPreconnected (circleSet (waveFamily F v γ))ᶜ := by
  obtain ⟨γ, hγ, hfeet⟩ := exists_isFractionalCurve h hφ W hL hgap.toIsSlotGap hb
  exact ⟨γ, ⟨hγ, hL, W, fun x y e => Φ.injective (congrArg Prod.fst (h.injective e)), hgap, hb, hd,
    hfree, hγ.isPreconnected_family h hφ W hL hgap hb hfeet⟩, fun v hv =>
    hγ.isPreconnected_graphs h hφ W hL hgap hb hfeet (periodic_wave v)
      fun s => (abs_wave_le v s).trans hv⟩

end Existence

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1} {t : ℕ}
  {T : Knot.Tube K} {φT : Fin t → E3 → Y} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [RiemannSurface S] {ι : S → Y} {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ}
  {q : ℕ} {N : ℤ} {ε b' b η : ℝ} {L' L : ℤ → ℝ → ℝ} {v' v : ℝ × ℝ} {γ' γ : Circle → S}
  {d r : ℤ} {l₁ h₁ l₂ h₂ : ℝ}

/-- *A step system*: two curves of one slope whose strands form a step pair that meets away from
the meridian and off the levels of the lower circles, with waves in general position, the two
families not disconnecting the surface. -/
structure IsStepSystem (T : Knot.Tube K) (φT : Fin t → E3 → Y) (ι : S → Y)
    (F : WindingFrame S (t + 1)) (a₀ δ₀ : ℝ) (σ : ℝ × ℝ → ℝ) (q : ℕ) (N : ℤ) (ε b' b η : ℝ)
    (L' L : ℤ → ℝ → ℝ) (v' v : ℝ × ℝ) (γ' γ : Circle → S) (d r : ℤ) (l₁ h₁ l₂ h₂ : ℝ) : Prop where
  upper : IsFractionalSystem T φT ι F a₀ δ₀ σ q N ε b' η L' γ'
  lower : IsFractionalSystem T φT ι F a₀ δ₀ σ q N ε b η L γ
  pair : IsStepPair q d r L' L l₁ h₁ l₂ h₂
  zone : ∀ θ ∈ Ioo l₁ h₁ ∪ Ioo l₂ h₂, θ ≠ 0 ∧ |θ| < 3 / 4
  zone_le : h₁ ≤ l₂
  meet_off : ∀ i j θ k, L' j θ = L i θ → L i θ ∉ F.level F.μ k
  waves : IsStepWaves F v' v
  preconnected' : IsPreconnected (circleSet (waveFamily F v' γ'))ᶜ
  preconnected : IsPreconnected (circleSet (waveFamily F v γ))ᶜ

/-- The four families of two steps. -/
def stepFamilies (F : WindingFrame S (t + 1)) (v' v : ℝ × ℝ) (γ' γ : Circle → S) :
    Fin 4 → Fin (t + 1) → Circle → S :=
  ![F.lower, waveFamily F v' γ', waveFamily F v γ, F.core]

omit [RiemannSurface S] in
/-- The core of the meridian misses the middle halves of the other bands. -/
theorem missesTunnels_core (F : WindingFrame S (t + 1)) : MissesTunnels F (F.core F.μ) :=
  missesTunnels_graphCircle (h := 0) fun _ => by simp

omit [RiemannSurface S] in
/-- A family of waves and the cores meet only at one index: at a zero of the wave, or where the
curve meets the core of the meridian. -/
theorem waveFamily_core_cases {v : ℝ × ℝ} {γ : Circle → S} (hv : |v.1| + |v.2| ≤ 1 / 2)
    (hγ : MissesTunnels F γ) {i j : Fin (t + 1)} {u u' : Circle}
    (he : waveFamily F v γ i u = F.core j u') :
    i = j ∧ ((i ≠ F.μ ∧ ∃ s, u = Circle.exp s ∧ u' = Circle.exp s ∧ wave v s = 0) ∨
      (i = F.μ ∧ γ u = F.core F.μ u')) := by
  rw [← waveFamily_core (F := F)] at he
  obtain ⟨rfl, h | h⟩ := waveFamily_cases hv (by simp) hγ (missesTunnels_core F) he
  · obtain ⟨hi, s, h1, h2, h3⟩ := h
    exact ⟨rfl, Or.inl ⟨hi, s, h1, h2, by simpa [wave] using h3⟩⟩
  · exact ⟨rfl, Or.inr h⟩

namespace IsStepSystem

variable (D : IsStepSystem T φT ι F a₀ δ₀ σ q N ε b' b η L' L v' v γ' γ d r l₁ h₁ l₂ h₂)

include D

omit [RiemannSurface S] in
/-- **The common points of the two curves** are the crossings of their strands. -/
theorem curves_cases {u w : Circle} (he : γ' u = γ w) :
    ∃ (i : ℤ) (θ : ℝ), (q : ℤ) ∣ i - r ∧ θ ∈ Ioo l₁ h₁ ∪ Ioo l₂ h₂ ∧
      L' (i + d) θ = L i θ ∧ γ w = F.band F.μ (L i θ, θ) := by
  obtain ⟨i, j, l, θ, hθ, hband⟩ := D.upper.curve.exists_strand_eq D.lower.curve D.upper.strands
    D.lower.strands D.upper.frame D.upper.injective he
  have e : L' i θ = L (j + l * q) θ := by rw [D.lower.strands.add_mul, hθ]
  obtain ⟨hi, hr, hzone⟩ := D.pair.meet _ _ θ e
  refine ⟨j + l * q, θ, hr, hzone, hi ▸ e, ?_⟩
  rw [← he, hband (D.zone θ hzone).2.le, e]

omit [RiemannSurface S] in
/-- A crossing of the strands is a common point. -/
theorem band_mem_inter {i : ℤ} {θ : ℝ} (hθ : θ ∈ Ioo l₁ h₁ ∪ Ioo l₂ h₂)
    (he : L' (i + d) θ = L i θ) : F.band F.μ (L i θ, θ) ∈ range γ' ∩ range γ :=
  ⟨(D.upper.curve.band_mem_middle_iff D.upper.strands D.upper.frame D.upper.injective
      (D.zone θ hθ).2.le).2 ⟨_, he.symm⟩,
    (D.lower.curve.band_mem_middle_iff D.lower.strands D.lower.frame D.lower.injective
      (D.zone θ hθ).2.le).2 ⟨i, rfl⟩⟩

omit [RiemannSurface S] in
/-- **Two points at the meridian**: the crossings of the strand `r`. -/
theorem inter_curves : ∃ θ₁ θ₂, θ₁ ∈ Ioo l₁ h₁ ∧ θ₂ ∈ Ioo l₂ h₂ ∧
    L' (r + d) θ₁ = L r θ₁ ∧ L' (r + d) θ₂ = L r θ₂ ∧
    F.band F.μ (L r θ₁, θ₁) ≠ F.band F.μ (L r θ₂, θ₂) ∧
    range γ' ∩ range γ = {F.band F.μ (L r θ₁, θ₁), F.band F.μ (L r θ₂, θ₂)} := by
  obtain ⟨θ₁, ⟨m₁, e₁⟩, u₁⟩ := D.pair.existsUnique_first r (by simp)
  obtain ⟨θ₂, ⟨m₂, e₂⟩, u₂⟩ := D.pair.existsUnique_second r (by simp)
  have h1 := (D.zone θ₁ (Or.inl m₁)).2.trans (by norm_num : (3 / 4 : ℝ) < 1)
  have h2 := (D.zone θ₂ (Or.inr m₂)).2.trans (by norm_num : (3 / 4 : ℝ) < 1)
  refine ⟨θ₁, θ₂, m₁, m₂, e₁, e₂, fun e => ?_, Subset.antisymm ?_ ?_⟩
  · have := ((F.isBand F.μ).injective (_, θ₁) (_, θ₂) h1 h2 e).1
    simp only at this
    linarith [m₁.2, m₂.1, D.zone_le]
  · rintro x ⟨⟨u, hu⟩, w, rfl⟩
    obtain ⟨i, θ, ⟨k, hk⟩, hθ, he, hpt⟩ := D.curves_cases hu
    rw [hpt]
    obtain rfl : i = r + k * q := by rw [mul_comm] at hk; linarith
    have e : L' (r + d) θ = L r θ := by
      rw [add_right_comm, D.upper.strands.add_mul, D.lower.strands.add_mul] at he
      linarith
    rw [D.lower.strands.add_mul, (F.isBand F.μ).periodic_int]
    rcases hθ with hθ | hθ
    exacts [Or.inl (by rw [u₁ θ ⟨hθ, e⟩]), Or.inr (by rw [u₂ θ ⟨hθ, e⟩, mem_singleton_iff])]
  · rintro x (rfl | rfl)
    exacts [D.band_mem_inter (Or.inl m₁) e₁, D.band_mem_inter (Or.inr m₂) e₂]

/-- The curves are transverse. -/
theorem curves_crosses {u w : Circle} (he : γ' u = γ w) :
    ((starRingEnd ℂ) (velocity γ' u) * velocity γ w).im ≠ 0 := by
  obtain ⟨i, θ, -, hθ, hlev, hpt⟩ := D.curves_cases he
  have hθ' := (D.zone θ hθ).2
  obtain ⟨n, rfl, k, hk⟩ := D.upper.curve.exists_window_of_eq D.upper.strands D.upper.frame
    D.upper.injective hθ'.le (he.trans hpt)
  obtain ⟨n', rfl, k', hk'⟩ := D.lower.curve.exists_window_of_eq D.lower.strands D.lower.frame
    D.lower.injective hθ'.le hpt
  have hne := D.pair.deriv_ne (N * n' + k' * q) (N * n + k * q) θ (by
    rw [D.upper.strands.add_mul, D.lower.strands.add_mul]
    exact hk.symm.trans hk')
  rw [funext fun x => D.upper.strands.add_mul (N * n) k x, deriv_add_const,
    funext fun x => D.lower.strands.add_mul (N * n') k' x, deriv_add_const] at hne
  rw [D.upper.curve.velocity_exp_band D.upper.strands D.upper.frame D.upper.injective n hθ',
    D.lower.curve.velocity_exp_band D.lower.strands D.lower.frame D.lower.injective n' hθ']
  have e1 : bandDeriv (F.band F.μ) (L' (N * n) θ, θ) = bandDeriv (F.band F.μ) (L i θ, θ) := by
    rw [hk, (F.isBand F.μ).bandDeriv_periodic_int]
  have e2 : bandDeriv (F.band F.μ) (L (N * n') θ, θ) = bandDeriv (F.band F.μ) (L i θ, θ) := by
    rw [hk', (F.isBand F.μ).bandDeriv_periodic_int]
  rw [e1, e2]
  refine (F.isBand F.μ).im_conj_mul_ne_zero (hθ'.trans (by norm_num)) ?_
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast D.upper.strands.pos.ne'
  simpa [hq, D.upper.frame.pos.ne', sub_eq_zero, mul_comm] using hne

/-- **The two families are a pair of the move.** -/
theorem isMovePair : IsMovePair F v' v γ' γ where
  small := D.waves.small'
  small' := D.waves.small
  ne := D.waves.ne
  smooth := D.upper.curve.isSmoothEmbedding
  smooth' := D.lower.curve.isSmoothEmbedding
  misses := D.upper.missesTunnels
  misses' := D.lower.missesTunnels
  crosses := fun _ _ he => D.curves_crosses he
  preconnected := D.preconnected'
  preconnected' := D.preconnected

omit [RiemannSurface S] in
/-- **Exactly two common points of every index**, and none of two indices. -/
theorem exists_inter_eq_pair (k : Fin (t + 1)) :
    (∃ x y, x ≠ y ∧ range (waveFamily F v' γ' k) ∩ range (waveFamily F v γ k) = {x, y}) ∧
      ∀ l, l ≠ k → Disjoint (range (waveFamily F v' γ' k)) (range (waveFamily F v γ l)) := by
  have h' : |v'.1| + |v'.2| ≤ 1 / 2 := D.waves.small'.trans (by norm_num)
  have h : |v.1| + |v.2| ≤ 1 / 2 := D.waves.small.trans (by norm_num)
  refine ⟨?_, fun l hl => disjoint_left.2 ?_⟩
  swap
  · rintro x ⟨u, rfl⟩ ⟨w, hw⟩
    exact hl (waveFamily_cases h' h D.upper.missesTunnels D.lower.missesTunnels hw.symm).1.symm
  rcases eq_or_ne k F.μ with rfl | hk
  · obtain ⟨θ₁, θ₂, -, -, -, -, hne, he⟩ := D.inter_curves
    rw [waveFamily_self, waveFamily_self]
    exact ⟨_, _, hne, he⟩
  obtain ⟨φ, hφ⟩ := exists_phase (sub_ne_zero.2 D.waves.ne)
  have hlt : ∀ s, |wave v s| < 1 := fun s => ((abs_wave_le v s).trans h).trans_lt (by norm_num)
  refine ⟨F.band k (φ, wave v φ), F.band k (φ + π, wave v (φ + π)), fun e => ?_,
    Subset.antisymm ?_ ?_⟩
  · obtain ⟨-, m, hm⟩ := (F.isBand k).injective (φ, wave v φ) (φ + π, _) (hlt _) (hlt _) e
    simp only at hm
    have h0 : ((2 * m + 1 : ℤ) : ℝ) = 0 := by
      push_cast
      nlinarith [Real.pi_pos]
    have : 2 * m + 1 = 0 := by exact_mod_cast h0
    omega
  · rintro x ⟨⟨u, hu⟩, w, rfl⟩
    obtain ⟨-, ⟨-, s, rfl, rfl, hs⟩ | ⟨hμ, -⟩⟩ :=
      waveFamily_cases h' h D.upper.missesTunnels D.lower.missesTunnels hu
    swap
    · exact absurd hμ hk
    obtain ⟨m, rfl⟩ := (hφ s).1 (by rw [wave_sub, hs, sub_self])
    rw [waveFamily_exp v γ hk]
    have hper : ∀ (x : ℝ) (l : ℤ), F.band k (x + l * (2 * π), wave v (x + l * (2 * π))) =
        F.band k (x, wave v x) := fun x l => by
      rw [(periodic_wave v).int_mul l x, (F.isBand k).periodic_int]
    rcases Int.even_or_odd' m with ⟨l, rfl | rfl⟩
    · rw [show φ + ((2 * l : ℤ) : ℝ) * π = φ + l * (2 * π) by push_cast; ring, hper]
      exact Or.inl rfl
    · rw [show φ + ((2 * l + 1 : ℤ) : ℝ) * π = φ + π + l * (2 * π) by push_cast; ring, hper]
      exact Or.inr rfl
  · have hmem : ∀ s, wave (v' - v) s = 0 →
        F.band k (s, wave v s) ∈ range (waveFamily F v' γ' k) ∩ range (waveFamily F v γ k) :=
      fun s hs => ⟨⟨Circle.exp s, by
        rw [waveFamily_exp v' γ' hk, sub_eq_zero.1 ((wave_sub v' v s).symm.trans hs)]⟩,
        ⟨Circle.exp s, waveFamily_exp v γ hk s⟩⟩
    rintro x (rfl | rfl)
    exacts [hmem _ ((hφ _).2 ⟨0, by simp⟩), hmem _ ((hφ _).2 ⟨1, by simp⟩)]

omit [RiemannSurface S] in
/-- **No point is on three of the families.** -/
theorem disjoint_three (m₀ m₁ m₂ m₃ : Fin (t + 1)) :
    range (F.lower m₀) ∩ range (waveFamily F v' γ' m₁) ∩ range (waveFamily F v γ m₂) = ∅ ∧
      range (F.lower m₀) ∩ range (waveFamily F v' γ' m₁) ∩ range (F.core m₃) = ∅ ∧
      range (F.lower m₀) ∩ range (waveFamily F v γ m₂) ∩ range (F.core m₃) = ∅ ∧
      range (waveFamily F v' γ' m₁) ∩ range (waveFamily F v γ m₂) ∩ range (F.core m₃) = ∅ := by
  have hv' : |v'.1| + |v'.2| ≤ 1 / 2 := D.waves.small'.trans (by norm_num)
  have hv : |v.1| + |v.2| ≤ 1 / 2 := D.waves.small.trans (by norm_num)
  have hlt : ∀ {u : ℝ × ℝ}, |u.1| + |u.2| ≤ 1 / 2 → ∀ s, |wave u s| < 1 := fun hu s =>
    ((abs_wave_le _ s).trans hu).trans_lt (by norm_num)
  have hcore : ∀ {b₁ : ℝ} {L₁ : ℤ → ℝ → ℝ} {γ₁ : Circle → S} {u₁ : ℝ × ℝ},
      IsFractionalSystem T φT ι F a₀ δ₀ σ q N ε b₁ η L₁ γ₁ → |u₁.1| + |u₁.2| ≤ 1 / 2 →
      (∀ j i s, j ≠ F.μ → wave u₁ s = 0 → s ∉ F.level j i) →
      ∀ m₁, range (F.lower m₀) ∩ range (waveFamily F u₁ γ₁ m₁) ∩ range (F.core m₃) = ∅ := by
    intro b₁ L₁ γ₁ u₁ E hu hoff m₁
    refine eq_empty_of_forall_notMem ?_
    rintro x ⟨⟨h0, u, rfl⟩, w, hw⟩
    obtain ⟨rfl, ⟨hi, s, rfl, -, hs⟩ | ⟨rfl, hpt⟩⟩ :=
      waveFamily_core_cases hu E.missesTunnels hw.symm
    · rw [waveFamily_exp u₁ γ₁ hi] at h0
      exact hoff m₁ m₀ s hi hs (((F.isRadial m₁).mem_iff m₀ (s, _) (hlt hu s)).1 h0)
    · obtain ⟨x, hx, hc⟩ := F.exists_core_eq F.μ w
      rw [hc] at hpt
      obtain ⟨l, hl⟩ := (E.curve.band_mem_middle_iff E.strands E.frame E.injective (s := x)
        (θ := 0) (by norm_num)).1 ⟨u, hpt⟩
      rw [waveFamily_self, hpt] at h0
      exact E.free l m₀ (hl ▸ ((F.isRadial F.μ).mem_iff m₀ (x, 0) (by simp)).1 h0)
  refine ⟨eq_empty_of_forall_notMem ?_, hcore D.upper hv' D.waves.zero_off' m₁,
    hcore D.lower hv D.waves.zero_off m₂, eq_empty_of_forall_notMem ?_⟩
  · rintro x ⟨⟨h0, u, hu⟩, w, rfl⟩
    obtain ⟨rfl, ⟨hi, s, rfl, rfl, hs⟩ | ⟨rfl, he⟩⟩ :=
      waveFamily_cases hv' hv D.upper.missesTunnels D.lower.missesTunnels hu
    · rw [waveFamily_exp v γ hi] at h0
      exact D.waves.meet_off m₁ m₀ s hi hs (((F.isRadial m₁).mem_iff m₀ (s, _) (hlt hv s)).1 h0)
    · obtain ⟨i, θ, -, hθ, hlev, hpt⟩ := D.curves_cases he
      rw [waveFamily_self, hpt] at h0
      exact D.meet_off i _ θ m₀ hlev (((F.isRadial F.μ).mem_iff m₀ (_, θ)
        ((D.zone θ hθ).2.trans (by norm_num))).1 h0)
  · rintro x ⟨⟨⟨u, hu⟩, w, rfl⟩, z, hz⟩
    obtain ⟨rfl, ⟨hi, s, rfl, -, hs⟩ | ⟨rfl, he⟩⟩ :=
      waveFamily_core_cases hv D.lower.missesTunnels hz.symm
    · obtain ⟨rfl, ⟨-, s', rfl, hs', hm⟩ | ⟨hμ, -⟩⟩ :=
        waveFamily_cases hv' hv D.upper.missesTunnels D.lower.missesTunnels hu
      · obtain ⟨l, rfl⟩ := Circle.exp_eq_exp.1 hs'
        rw [(periodic_wave v).int_mul] at hs
        exact D.waves.wave_ne_zero (hm.trans hs) hs
      · exact hi hμ
    · obtain ⟨rfl, ⟨hi, -⟩ | ⟨-, he'⟩⟩ :=
        waveFamily_cases hv' hv D.upper.missesTunnels D.lower.missesTunnels hu
      · exact hi rfl
      obtain ⟨i, θ, -, hθ, -, hpt⟩ := D.curves_cases he'
      obtain ⟨x, -, hc⟩ := F.exists_core_eq F.μ z
      have := ((F.isBand F.μ).injective (_, θ) (x, 0) ((D.zone θ hθ).2.trans (by norm_num))
        (by simp) (hpt.symm.trans (he.trans hc))).1
      exact (D.zone θ hθ).1 this

/-- Any two of the families cross. -/
theorem crosses (i j : Fin 4) (hij : i ≠ j) :
    CurveFamily.Crosses (stepFamilies F v' v γ' γ i) (stepFamilies F v' v γ' γ j) := by
  have hs : ∀ {a b : Fin (t + 1) → Circle → S}, CurveFamily.Crosses a b →
      CurveFamily.Crosses b a := fun h i j u v e hne => h j i v u e.symm <| by
    rw [Complex.mul_im, Complex.conj_re, Complex.conj_im] at hne ⊢
    linarith
  have key : ∀ {b₁ : ℝ} {L₁ : ℤ → ℝ → ℝ} {γ₁ : Circle → S} {u₁ : ℝ × ℝ},
      IsFractionalSystem T φT ι F a₀ δ₀ σ q N ε b₁ η L₁ γ₁ → |u₁.1| + |u₁.2| ≤ 1 / 4 → u₁ ≠ 0 →
      CurveFamily.Crosses F.lower (waveFamily F u₁ γ₁) ∧
        CurveFamily.Crosses (waveFamily F u₁ γ₁) F.core := by
    intro b₁ L₁ γ₁ u₁ E hu hne
    refine ⟨crosses_lower_waveFamily (hu.trans_lt (by norm_num)) fun i u w he => ?_, ?_⟩
    · have := E.curve.crosses_lower_family E.strands E.frame E.injective E.gap E.slots E.steep
        i F.μ u w (by rwa [fractionalFamily_self])
      rwa [fractionalFamily_self] at this
    · rw [← waveFamily_core (F := F)]
      refine crosses_waveFamily (hu.trans (by norm_num)) (by simp) hne E.missesTunnels
        (missesTunnels_core F) fun u w he => ?_
      have := E.curve.crosses_family_core E.strands E.frame E.injective E.gap E.slots F.μ F.μ u w
        (by rwa [fractionalFamily_self])
      rwa [fractionalFamily_self] at this
  obtain ⟨h01, h13⟩ := key D.upper D.waves.small' D.waves.ne_zero.1
  obtain ⟨h02, h23⟩ := key D.lower D.waves.small D.waves.ne_zero.2
  have h12 := D.isMovePair.crosses_families
  fin_cases i <;> fin_cases j
  exacts [absurd rfl hij, h01, h02, F.crosses_lower_core,
    hs h01, absurd rfl hij, h12, h13,
    hs h02, hs h12, absurd rfl hij, h23,
    hs F.crosses_lower_core, hs h13, hs h23, absurd rfl hij]

/-- The families are curve families. -/
theorem isCurveFamily (i : Fin 4) : CurveFamily.IsCurveFamily (stepFamilies F v' v γ' γ i) := by
  fin_cases i
  exacts [F.isCurveFamily_lower, D.isMovePair.isCurveFamily, D.isMovePair.isCurveFamily',
    F.isCurveFamily_core]

/-- The families are closed. -/
theorem isClosed_families : IsClosed (⋃ i, circleSet (stepFamilies F v' v γ' γ i)) :=
  isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun k =>
    (isCompact_range ((D.isCurveFamily i).continuous k)).isClosed

/-- **The quadruple** about a basepoint off the four families. -/
def quadruple [Nonempty S] (x : S) (hx : ∀ i, x ∉ circleSet (stepFamilies F v' v γ' γ i)) :
    MultiDiagram 4 where
  two_le := by norm_num
  genus := t + 1
  k := 1
  d := t + 1
  d_add_one := rfl
  d_pos := Nat.succ_pos t
  Surface := S
  isOfType := F.isOfType
  curve := stepFamilies F v' v γ' γ
  w := fun _ => x
  curve_isSmoothEmbedding := by
    intro i
    fin_cases i
    exacts [F.lower_isSmoothEmbedding,
      isSmoothEmbedding_waveFamily (D.waves.small'.trans_lt (by norm_num))
        D.upper.curve.isSmoothEmbedding,
      isSmoothEmbedding_waveFamily (D.waves.small.trans_lt (by norm_num))
        D.lower.curve.isSmoothEmbedding,
      F.isSmoothEmbedding_core]
  curve_disjoint := fun i => (D.isCurveFamily i).disjoint
  transverse := fun i j hij m₀ m₁ s u he => D.crosses i j hij m₀ m₁ s u he
  no_triple_point := by
    intro i j l hij hjl hil m₀ m₁ m₂
    refine eq_empty_of_forall_notMem fun y hy => ?_
    -- the three are all but one
    obtain ⟨o, ho⟩ := (by decide : ∀ i j l : Fin 4, i ≠ j → j ≠ l → i ≠ l →
      ∃ o, ∀ k, k ≠ o → k = i ∨ k = j ∨ k = l) i j l hij hjl hil
    have hmem : ∀ k, k ≠ o → ∃ m, y ∈ range (stepFamilies F v' v γ' γ k m) := fun k hk => by
      rcases ho k hk with rfl | rfl | rfl
      exacts [⟨m₀, hy.1.1⟩, ⟨m₁, hy.1.2⟩, ⟨m₂, hy.2⟩]
    fin_cases o
    · obtain ⟨a₁, h₁⟩ := hmem 1 (by decide)
      obtain ⟨a₂, h₂⟩ := hmem 2 (by decide)
      obtain ⟨a₃, h₃⟩ := hmem 3 (by decide)
      exact (D.disjoint_three m₀ a₁ a₂ a₃).2.2.2.subset ⟨⟨h₁, h₂⟩, h₃⟩
    · obtain ⟨a₀, h₀⟩ := hmem 0 (by decide)
      obtain ⟨a₂, h₂⟩ := hmem 2 (by decide)
      obtain ⟨a₃, h₃⟩ := hmem 3 (by decide)
      exact (D.disjoint_three a₀ m₀ a₂ a₃).2.2.1.subset ⟨⟨h₀, h₂⟩, h₃⟩
    · obtain ⟨a₀, h₀⟩ := hmem 0 (by decide)
      obtain ⟨a₁, h₁⟩ := hmem 1 (by decide)
      obtain ⟨a₃, h₃⟩ := hmem 3 (by decide)
      exact (D.disjoint_three a₀ a₁ m₀ a₃).2.1.subset ⟨⟨h₀, h₁⟩, h₃⟩
    · obtain ⟨a₀, h₀⟩ := hmem 0 (by decide)
      obtain ⟨a₁, h₁⟩ := hmem 1 (by decide)
      obtain ⟨a₂, h₂⟩ := hmem 2 (by decide)
      exact (D.disjoint_three a₀ a₁ a₂ m₀).1.subset ⟨⟨h₀, h₁⟩, h₂⟩
  w_injective := fun _ _ _ => Subsingleton.elim _ _
  w_notMem := fun _ i => hx i
  component := by
    intro i y hy
    refine ⟨0, ?_, fun m _ => Subsingleton.elim _ _⟩
    have hC : IsPreconnected (circleSet (stepFamilies F v' v γ' γ i))ᶜ := by
      fin_cases i
      exacts [F.lower_isPreconnected, D.preconnected', D.preconnected, F.core_isPreconnected]
    exact hC.subset_connectedComponentIn hy subset_rfl (hx i)

end IsStepSystem

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
