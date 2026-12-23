/-
The curves of all steps on one surgery geometry.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.Geometry
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.StepFamilies

/-!
# The chains of steps

On a surgery geometry one base, one shift and one family of waves serve all chains of at most `P`
steps from the twisted curve without left turns, on the seam and in a bridge, for every number of
turns: the base avoids the countably many values that would put a crossing of two steps on a lower
circle, and everything else of a step system follows from the gap about the longitude, as slots
and plateaus stay within it.  The chain of either kind ends, after `a q` steps, beside a twisted
curve with `a` left turns.

## Main results

* `KnotFloer.SurgeryFormula.IsStepPair.countable_values`: the levels of the crossings.
* `KnotFloer.SurgeryFormula.IsSlotGap.stepLevel_zero_notMem`, `deriv_stepLevel_ne_zero`: a step
  is free and steep at the lower circles.
* `KnotFloer.SurgeryFormula.SurgeryGeometry.exists_stepChain`: the chains.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FloerAnalysis.Surgery FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Diag
  HeegaardFloer

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

variable {q : ℕ} {n : ℤ} {m : ℕ} {ε b c ξ ζ K : ℝ} {e κ : ℤ → ℝ} {p : ℕ} {j : ℤ} {θ : ℝ}

/-- The base moves all strands of a step alike. -/
theorem stepLevel_add (c : ℝ) :
    stepLevel q n m ε (b + c) ξ e κ p j θ = stepLevel q n m ε b ξ e κ p j θ + c := by
  simp only [stepLevel]
  ring

/-- So it does for the twisted curve. -/
theorem twistLevel_add {a : ℕ} (c : ℝ) :
    twistLevel q n m a ε (b + c) j θ = twistLevel q n m a ε b j θ + c := by
  simp only [twistLevel]
  ring

/-- The levels at which two steps meet are countable. -/
theorem IsStepPair.countable_values {d r : ℤ} {L' L : ℤ → ℝ → ℝ} {l₁ h₁ l₂ h₂ : ℝ}
    (h : IsStepPair q d r L' L l₁ h₁ l₂ h₂) :
    {x | ∃ i j θ, L' j θ = L i θ ∧ L i θ = x}.Countable := by
  refine (countable_iUnion fun i : ℤ => ?_ :
    (⋃ i : ℤ, {x | ∃ j θ, L' j θ = L i θ ∧ L i θ = x}).Countable).mono
    fun x ⟨i, hx⟩ => mem_iUnion.2 ⟨i, hx⟩
  by_cases hi : (q : ℤ) ∣ i - r
  · obtain ⟨θ₁, -, u₁⟩ := h.existsUnique_first i hi
    obtain ⟨θ₂, -, u₂⟩ := h.existsUnique_second i hi
    refine (((Set.finite_singleton (L i θ₂)).insert (L i θ₁)).countable).mono ?_
    rintro x ⟨j, θ, e, rfl⟩
    obtain ⟨rfl, -, hθ | hθ⟩ := h.meet i j θ e
    exacts [Or.inl (by rw [u₁ θ ⟨hθ, e⟩]), Or.inr (by rw [u₂ θ ⟨hθ, e⟩, mem_singleton_iff])]
  · refine countable_empty.mono ?_
    rintro x ⟨j, θ, e, rfl⟩
    exact hi (h.meet i j θ e).2.1

section Gap

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {L : Knot.Link (𝓡 3) Y 1}
  {t : ℕ} {T : Knot.Tube L} {φ : Fin t → E3 → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] {F : WindingFrame S (t + 1)} {σ : ℝ × ℝ → ℝ} {η : ℝ}
  (hgap : IsSlotGap T φ F σ η) (hq : 0 < q) (hε : 0 < ε) (he : ∀ i, |e i| ≤ ζ)
  (hκ : ∀ i, κ i ∈ Icc 0 K) (hb : |b - p * ξ - F.s₀| + p * ζ + p * K + ε * q < η)

include hgap hq hε he hκ hb

/-- The plateau misses the levels of the lower circles. -/
theorem IsSlotGap.stepLevel_middle_ne {i : Fin (t + 1)} {x : ℝ} (hx : x ∈ F.level F.μ i)
    (h : θ ∈ Icc (-(1 / 4) : ℝ) (1 / 4)) : stepLevel q n m ε b ξ e κ p j θ ≠ x := by
  rw [stepLevel_middle h, stepPlateau]
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hKp : (0 : ℝ) ≤ p * K := mul_nonneg hp ((hκ 0).1.trans (hκ 0).2)
  have h1 : |(p : ℝ) * e (j - p)| ≤ p * ζ := by
    rw [abs_mul, abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_left (he _) hp
  have h2 : |b - p * ξ + p * e (j - p) - F.s₀| + ε * q < η := by
    have := abs_add_le (b - p * ξ - F.s₀) ((p : ℝ) * e (j - p))
    rw [show b - p * ξ - F.s₀ + p * e (j - p) = b - p * ξ + p * e (j - p) - F.s₀ by ring] at this
    linarith
  refine fun e' => hgap.level_ne_slot hq hε h2 hx (j - p) (-1) ?_
  rw [← e']
  push_cast
  ring

/-- **A step is free**: at height zero it misses the lower circles. -/
theorem IsSlotGap.stepLevel_zero_notMem (i : Fin (t + 1)) :
    stepLevel q n m ε b ξ e κ p j 0 ∉ F.level F.μ i := fun hx =>
  hgap.stepLevel_middle_ne hq hε he hκ hb hx ⟨by norm_num, by norm_num⟩ rfl

/-- **A step is steep** at the levels of the lower circles. -/
theorem IsSlotGap.deriv_stepLevel_ne_zero (hεq : ε * q ≤ 2 * π) (hπ : p * ζ < π)
    (hpm : p + q ≤ q * m) {i : Fin (t + 1)}
    (hx : stepLevel q n m ε b ξ e κ p j θ ∈ F.level F.μ i) :
    deriv (stepLevel q n m ε b ξ e κ p j) θ ≠ 0 := by
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hζp : (0 : ℝ) ≤ p * ζ := mul_nonneg hp ((abs_nonneg _).trans (he 0))
  have hK : (0 : ℝ) ≤ p * K := mul_nonneg hp ((hκ 0).1.trans (hκ 0).2)
  have hnear : ∀ u ∈ Icc (0 : ℝ) (p * K), |b - p * ξ + u - F.s₀| + ε * q < η := fun u hu => by
    have := abs_add_le (b - p * ξ - F.s₀) u
    rw [show b - p * ξ - F.s₀ + u = b - p * ξ + u - F.s₀ by ring, abs_of_nonneg hu.1] at this
    linarith [hu.2]
  rcases le_or_gt θ (-(1 / 2)) with h | h
  · exfalso
    rw [stepLevel_of_le h] at hx
    have hB := stepBump_mem θ
    refine hgap.level_ne_slot hq hε (hnear (p * κ j * stepBump θ)
      ⟨mul_nonneg (mul_nonneg hp (hκ j).1) hB.1, ?_⟩) hx j 0 (by push_cast; ring)
    exact (mul_le_of_le_one_right (mul_nonneg hp (hκ j).1) hB.2).trans
      (mul_le_mul_of_nonneg_left (hκ j).2 hp)
  rcases lt_or_ge θ (-(1 / 4)) with h' | h'
  · exact (deriv_stepLevel_neg hq hε hεq he hπ hpm (Or.inl ⟨h, h'⟩)).ne
  rcases le_or_gt θ (1 / 4) with h'' | h''
  · exact absurd rfl (hgap.stepLevel_middle_ne hq hε he hκ hb hx ⟨h', h''⟩)
  rcases lt_or_ge θ (1 / 2) with h₃ | h₃
  · exact (deriv_stepLevel_neg hq hε hεq he hπ hpm (Or.inr ⟨h'', h₃⟩)).ne
  -- right of the descent
  rw [stepLevel_of_ge hq h₃] at hx
  have hne : ∀ (l k : ℤ), b - p * ξ + turnLevel q n ε (j - m * q) θ ≠
      b - p * ξ + slotLevel q ε l + k * π := fun l k =>
    hgap.level_ne_slot hq hε (by simpa using hnear 0 ⟨le_rfl, hK⟩) hx l k
  have hθ := mem_Ioo_of_turnLevel_eq hne rfl
  have hev : stepLevel q n m ε b ξ e κ p j =ᶠ[𝓝 θ]
      fun u => b - p * ξ + turnLevel q n ε (j - m * q) u := by
    filter_upwards [Ioi_mem_nhds (show (1 / 2 : ℝ) < θ by linarith [hθ.1])] with u hu
    exact stepLevel_of_ge hq (le_of_lt hu)
  rw [hev.deriv_eq, deriv_const_add]
  exact deriv_turnLevel_ne_zero hne rfl

end Gap

namespace SurgeryGeometry

variable {K₀ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K₀}
  (G : SurgeryGeometry T q n)

/-- The bounds of the parameters of a geometry that steps use. -/
theorem bounds (m : ℕ) (hm : |n| < q * m) :
    G.ε * q ≤ 2 * π ∧ IsCoprime (q : ℤ) n ∧ G.F.s₀ + G.ε / 2 < G.b ∧
      G.b + G.ε * q ≤ G.F.s₀ + G.η / 2 ∧ G.ε * q < π ∧ G.b + G.ε * q < G.F.s₀ + π := by
  have hq := G.q_pos
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · exact absurd hm (by simp)
    · exact h
  have D := G.system (-(G.ε / 2)) (neg_lt_zero.2 (half_pos G.width_pos)) (neg_neg _).le m 0 hm0 hm
  exact ⟨D.width_le, D.first.strands.coprime, by linarith [D.radius_lt], G.le_half,
    by linarith [D.spread, D.neg], D.lt_half⟩

/-- The curves of one kind of steps from a twisted curve without left turns. -/
private theorem exists_curves {P : ℕ} (hc : c < 0) (hc' : -c ≤ G.ε / 2) (hξ : 0 < ξ)
    (hξP : 16 * ((P + 1) * ξ) ≤ G.ε) (hcξ : (P + 1) * ξ < G.ε / 2 + c)
    (he : ∀ i, |e i| ≤ 2 * ξ) (heper : ∀ i k : ℤ, e (i + k * q) = e i)
    (hκ : ∀ i, κ i ∈ Icc 0 (4 * ξ)) (hκper : ∀ i k : ℤ, κ (i + k * q) = κ i)
    (hm : |n| < q * m) (hPm : P + q ≤ q * m) :
    ∃ γ : ℕ → Circle → G.S, γ 0 = G.δ c m 0 ∧ ∀ p ≤ P,
      IsFractionalSystem T G.φT (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ q (n + q * m) G.ε
        (G.b + c - p * ξ) G.η (stepLevel q n m G.ε (G.b + c) ξ e κ p) (γ p) ∧
      ∀ v : ℝ × ℝ, |v.1| + |v.2| ≤ 1 / 4 → (p ≠ 0 ∨ v = (1 / 4, 0)) →
        IsPreconnected (circleSet (waveFamily G.F v (γ p)))ᶜ := by
  classical
  obtain ⟨hεq, hn, hs, hbη, hεπ, -⟩ := G.bounds m hm
  have hε := G.width_pos
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · exact absurd hm (by simp)
    · exact h
  have hq := G.q_pos
  have hεq0 : 0 ≤ G.ε * q := mul_nonneg hε.le (Nat.cast_nonneg q)
  have hex : ∀ p, ∃ γ : Circle → G.S, p ≤ P → p ≠ 0 →
      IsFractionalSystem T G.φT (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ q (n + q * m) G.ε
        (G.b + c - p * ξ) G.η (stepLevel q n m G.ε (G.b + c) ξ e κ p) γ ∧
      ∀ v : ℝ × ℝ, |v.1| + |v.2| ≤ 1 / 4 → IsPreconnected (circleSet (waveFamily G.F v γ))ᶜ := by
    intro p
    by_cases hp : p ≤ P
    swap
    · exact ⟨G.γ, fun h => absurd h hp⟩
    have hpP : (p : ℝ) * ξ ≤ P * ξ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hp) hξ.le
    have hp0 : 0 ≤ (p : ℝ) * ξ := mul_nonneg (Nat.cast_nonneg p) hξ.le
    have hlo : G.F.s₀ < G.b + c - p * ξ := by linarith
    have hnear : |G.b + c - p * ξ - G.F.s₀| + p * (2 * ξ) + p * (4 * ξ) + G.ε * q < G.η := by
      rw [abs_of_pos (sub_pos.2 hlo)]
      linarith [G.gap.pos]
    have hpm : p + q ≤ q * m := le_trans (Nat.add_le_add_right hp q) hPm
    obtain ⟨γ, hγ⟩ := exists_stepCurve G.isCollar G.isTunnel G.frame G.gap.toIsFamilyGap
      (isBandStrands_stepLevel hq hε hεq he hκ (by linarith) (by linarith) hn heper hκper
        : IsBandStrands q (n + q * m) G.ε (G.b + c - p * ξ)
          (stepLevel q n m G.ε (G.b + c) ξ e κ p))
      (fun j => by
        obtain ⟨e1, e2⟩ := slotLevel_mem hq hε j
        exact ⟨j / q, abs_lt.2 ⟨by linarith [G.gap.pos], by linarith [G.gap.pos]⟩⟩)
      (fun j θ i _ hx => G.gap.toIsSlotGap.deriv_stepLevel_ne_zero hq hε he hκ hnear hεq
        (by nlinarith [show (1 : ℝ) ≤ q by exact_mod_cast hq]) hpm hx)
      (fun l i => G.gap.toIsSlotGap.stepLevel_zero_notMem hq hε he hκ hnear i)
    exact ⟨γ, fun _ _ => hγ⟩
  choose γ hγ using hex
  refine ⟨fun p => if p = 0 then G.δ c m 0 else γ p, if_pos rfl, fun p hp => ?_⟩
  beta_reduce
  rcases eq_or_ne p 0 with rfl | hp0
  · have D := G.system c hc hc' m 0 hm0 hm
    refine ⟨?_, fun v _ hv => ?_⟩
    · rw [if_pos rfl, Nat.cast_zero, zero_mul, sub_zero,
        funext (stepLevel_zero (q := q) (n := n) (m := m) (ε := G.ε) (b := G.b + c) (ξ := ξ)
          (e := e) (κ := κ))]
      exact D.second
    · rw [if_pos rfl, hv.resolve_left (absurd rfl), waveFamily_translate]
      exact D.second.preconnected
  · rw [if_neg hp0]
    exact ⟨(hγ p hp hp0).1, fun v hv _ => (hγ p hp hp0).2 v hv⟩

/-- **The chains of steps.**  Below every positive bound `w` one shift of the slots, one shift of a
step and one family of waves serve every chain of at most `P` steps of either kind from the curve
without left turns, and the twisted curve beside the end of each. -/
theorem exists_stepChain (P : ℕ) {w : ℝ} (hw : 0 < w) :
    ∃ (c ξ : ℝ) (v : ℕ → ℝ × ℝ), c < 0 ∧ -c ≤ G.ε / 2 ∧ -c + (P + 1) * ξ < w ∧
      0 < ξ ∧ 16 * ((P + 1) * ξ) ≤ G.ε ∧
      2 * ((P + 1) * ξ) < -c ∧ 8 * ((P + 1) * ξ) ≤ G.ε / 2 + c ∧ v 0 = (1 / 4, 0) ∧
      ∀ m : ℕ, |n| < q * m → P + q ≤ q * m → ∀ r : ℤ,
        (∃ γ : ℕ → Circle → G.S, γ 0 = G.δ c m 0 ∧
          (∀ p < P, IsStepSystem T G.φT (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ q (n + q * m)
            G.ε (G.b + c - (p + 1 : ℕ) * ξ) (G.b + c - p * ξ) G.η
            (stepLevel q n m G.ε (G.b + c) ξ (residueShift q r (-(2 * ξ)) (2 * ξ))
              (fun _ => 0) (p + 1))
            (stepLevel q n m G.ε (G.b + c) ξ (residueShift q r (-(2 * ξ)) (2 * ξ))
              (fun _ => 0) p)
            (v (p + 1)) (v p) (γ (p + 1)) (γ p) 1 (r + p)
            (-(1 / 2)) (-(1 / 4)) (1 / 4) (1 / 2)) ∧
          ∀ a, 0 < a → a * q ≤ P → IsStepSystem T G.φT (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ
            q (n + q * m) G.ε (G.b + (c - (a * q : ℕ) * ξ - ξ)) (G.b + c - (a * q : ℕ) * ξ) G.η
            (twistLevel q n m a G.ε (G.b + (c - (a * q : ℕ) * ξ - ξ)))
            (stepLevel q n m G.ε (G.b + c) ξ (residueShift q r (-(2 * ξ)) (2 * ξ))
              (fun _ => 0) (a * q))
            (1 / 4, 0) (v (a * q)) (G.δ (c - (a * q : ℕ) * ξ - ξ) m a) (γ (a * q)) 0
            (r + (a * q : ℕ)) (-(1 / 2)) (-(1 / 4)) (1 / 4) (1 / 2)) ∧
        ∃ γ : ℕ → Circle → G.S, γ 0 = G.δ c m 0 ∧
          (∀ p < P, IsStepSystem T G.φT (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ q (n + q * m)
            G.ε (G.b + c - (p + 1 : ℕ) * ξ) (G.b + c - p * ξ) G.η
            (stepLevel q n m G.ε (G.b + c) ξ (fun _ => 2 * ξ) (residueShift q r (4 * ξ) 0) (p + 1))
            (stepLevel q n m G.ε (G.b + c) ξ (fun _ => 2 * ξ) (residueShift q r (4 * ξ) 0) p)
            (v (p + 1)) (v p) (γ (p + 1)) (γ p) 0 r
            (-(11 / 16)) (-(5 / 8)) (-(5 / 8)) (-(9 / 16))) ∧
          ∀ a, 0 < a → a * q ≤ P → IsStepSystem T G.φT (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ
            q (n + q * m) G.ε (G.b + (c + 2 * ((a * q : ℕ) * ξ))) (G.b + c - (a * q : ℕ) * ξ) G.η
            (twistLevel q n m a G.ε (G.b + (c + 2 * ((a * q : ℕ) * ξ))))
            (stepLevel q n m G.ε (G.b + c) ξ (fun _ => 2 * ξ) (residueShift q r (4 * ξ) 0)
              (a * q))
            (1 / 4, 0) (v (a * q)) (G.δ (c + 2 * ((a * q : ℕ) * ξ)) m a) (γ (a * q)) 0 r
            (-(11 / 16)) (-(5 / 8)) (-(5 / 8)) (-(9 / 16)) := by
  classical
  have hε := G.width_pos
  have hq := G.q_pos
  obtain ⟨v, hv0, hv, hvlast⟩ := exists_stepWaves G.F P
  set w' : ℝ := min G.ε w
  have hw' : 0 < w' := lt_min hε hw
  have hwε : w' ≤ G.ε := min_le_left _ _
  have hww : w' ≤ w := min_le_right _ _
  set ξ : ℝ := w' / (64 * (P + 1)) with hξdef
  have hξ : 0 < ξ := by positivity
  have hξP : (P + 1) * ξ = w' / 64 := by
    rw [hξdef]
    field_simp
  have hbound : ∀ p : ℕ, p ≤ P → (p : ℝ) * ξ + ξ ≤ w' / 64 := fun p hp => by
    have := mul_le_mul_of_nonneg_right (show (p : ℝ) ≤ P by exact_mod_cast hp) hξ.le
    linarith
  have hξ1 : ξ ≤ w' / 64 := by simpa using hbound 0 (Nat.zero_le _)
  -- the levels of the crossings with base `G.b`
  let Λ : Set ℝ := ⋃ (m : ℕ) (_ : |n| < q * m) (p : ℕ) (_ : p < P) (r : ℤ),
    ({x | ∃ i j θ,
        stepLevel q n m G.ε G.b ξ (residueShift q r (-(2 * ξ)) (2 * ξ)) (fun _ => 0) (p + 1) j θ =
          stepLevel q n m G.ε G.b ξ (residueShift q r (-(2 * ξ)) (2 * ξ)) (fun _ => 0) p i θ ∧
        stepLevel q n m G.ε G.b ξ (residueShift q r (-(2 * ξ)) (2 * ξ)) (fun _ => 0) p i θ = x} ∪
      {x | ∃ i j θ,
        stepLevel q n m G.ε G.b ξ (fun _ => 2 * ξ) (residueShift q r (4 * ξ) 0) (p + 1) j θ =
          stepLevel q n m G.ε G.b ξ (fun _ => 2 * ξ) (residueShift q r (4 * ξ) 0) p i θ ∧
        stepLevel q n m G.ε G.b ξ (fun _ => 2 * ξ) (residueShift q r (4 * ξ) 0) p i θ = x})
  let Λ' : Set ℝ := ⋃ (m : ℕ) (_ : |n| < q * m) (a : ℕ) (_ : 0 < a ∧ a * q ≤ P) (r : ℤ),
    ({x | ∃ i j θ, twistLevel q n m a G.ε (G.b - (a * q : ℕ) * ξ - ξ) j θ =
          stepLevel q n m G.ε G.b ξ (residueShift q r (-(2 * ξ)) (2 * ξ)) (fun _ => 0) (a * q) i θ ∧
        stepLevel q n m G.ε G.b ξ (residueShift q r (-(2 * ξ)) (2 * ξ)) (fun _ => 0) (a * q) i θ =
          x} ∪
      {x | ∃ i j θ, twistLevel q n m a G.ε (G.b - (a * q : ℕ) * ξ + 3 * ((a * q : ℕ) * ξ)) j θ =
          stepLevel q n m G.ε G.b ξ (fun _ => 2 * ξ) (residueShift q r (4 * ξ) 0) (a * q) i θ ∧
        stepLevel q n m G.ε G.b ξ (fun _ => 2 * ξ) (residueShift q r (4 * ξ) 0) (a * q) i θ = x})
  have hΛ : (Λ ∪ Λ').Countable := by
    refine (countable_iUnion fun m => countable_iUnion fun hm => countable_iUnion fun p =>
        countable_iUnion fun hp => countable_iUnion fun r => ?_).union
      (countable_iUnion fun m => countable_iUnion fun hm => countable_iUnion fun a =>
        countable_iUnion fun ha => countable_iUnion fun r => ?_)
    all_goals obtain ⟨hεq, -⟩ := G.bounds m hm
    · have h := hbound p hp.le
      exact (isStepPair_seam (r := r) (n := n) (m := m) (b := G.b) hq hε hεq hξ
          (by linarith) (by linarith)).countable_values.union
        (isStepPair_bridge (r := r) (n := n) (m := m) (b := G.b) hq hε hεq hξ
          (by linarith) (by linarith) (by linarith) (by linarith)).countable_values
    · have h := hbound _ ha.2
      have h1 : (1 : ℝ) ≤ (a * q : ℕ) := by exact_mod_cast Nat.mul_pos ha.1 hq
      have h2 := mul_le_mul_of_nonneg_right h1 hξ.le
      exact (isStepPair_seam_last (r := r) (n := n) (m := m) (b := G.b) (a := a) hq hε hεq hξ
          (by linarith) rfl hξ (by linarith) (by linarith)).countable_values.union
        (isStepPair_bridge_last (r := r) (n := n) (m := m) (b := G.b) (a := a) hq hε hεq hξ
          (by linarith) (by linarith) rfl (by linarith) (by linarith)
          (by linarith)).countable_values
  -- the base
  have hbad : (⋃ (i : Fin (G.t + 1)), ⋃ x ∈ Λ ∪ Λ',
      (fun c : ℝ => x + c) ⁻¹' G.F.level G.F.μ i).Countable :=
    countable_iUnion fun i => hΛ.biUnion fun x _ =>
      (countable_level G.F G.F.μ i).preimage (add_right_injective x)
  obtain ⟨c, ⟨hclo, hchi⟩, hcbad⟩ := (hbad.dense_compl ℝ).inter_open_nonempty
    (Ioo (-(w' / 3)) (-(w' / 6))) isOpen_Ioo (nonempty_Ioo.2 (by linarith))
  simp only [mem_compl_iff, mem_iUnion, not_exists, mem_preimage] at hcbad
  have hc : c < 0 := by linarith
  have hc' : -c ≤ G.ε / 2 := by linarith
  refine ⟨c, ξ, v, hc, hc', by linarith, hξ, by linarith, by linarith, by linarith, hv0,
    fun m hm hPm r => ?_⟩
  obtain ⟨hεq, -⟩ := G.bounds m hm
  -- the part common to both kinds
  have mk : ∀ (e κ : ℤ → ℝ) (γ : ℕ → Circle → G.S),
      (∀ p ≤ P, IsFractionalSystem T G.φT (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ q (n + q * m)
          G.ε (G.b + c - p * ξ) G.η (stepLevel q n m G.ε (G.b + c) ξ e κ p) (γ p) ∧
        ∀ u : ℝ × ℝ, |u.1| + |u.2| ≤ 1 / 4 → (p ≠ 0 ∨ u = (1 / 4, 0)) →
          IsPreconnected (circleSet (waveFamily G.F u (γ p)))ᶜ) →
      ∀ (d : ℤ) (r' : ℕ → ℤ) (l₁ h₁ l₂ h₂ : ℝ),
      (∀ θ ∈ Ioo l₁ h₁ ∪ Ioo l₂ h₂, θ ≠ 0 ∧ |θ| < 3 / 4) → h₁ ≤ l₂ →
      ∀ p < P, IsStepPair q d (r' p) (stepLevel q n m G.ε (G.b + c) ξ e κ (p + 1))
        (stepLevel q n m G.ε (G.b + c) ξ e κ p) l₁ h₁ l₂ h₂ →
      (∀ i j θ, stepLevel q n m G.ε G.b ξ e κ (p + 1) j θ = stepLevel q n m G.ε G.b ξ e κ p i θ →
        stepLevel q n m G.ε G.b ξ e κ p i θ ∈ Λ ∪ Λ') →
      IsStepSystem T G.φT (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ q (n + q * m) G.ε
        (G.b + c - (p + 1 : ℕ) * ξ) (G.b + c - p * ξ) G.η
        (stepLevel q n m G.ε (G.b + c) ξ e κ (p + 1)) (stepLevel q n m G.ε (G.b + c) ξ e κ p)
        (v (p + 1)) (v p) (γ (p + 1)) (γ p) d (r' p) l₁ h₁ l₂ h₂ := by
    intro e κ γ hγ d r' l₁ h₁ l₂ h₂ hzone hle p hp hpair hval
    refine ⟨(hγ _ hp).1, (hγ p hp.le).1, hpair, hzone, hle, fun i j θ k he hk => ?_, hv p hp,
      (hγ _ hp).2 _ (hv p hp).small' (Or.inl (Nat.succ_ne_zero p)),
      (hγ p hp.le).2 _ (hv p hp).small ((ne_or_eq p 0).imp id fun h : p = 0 => by rw [h, hv0])⟩
    rw [stepLevel_add, stepLevel_add, add_left_inj] at he
    rw [stepLevel_add] at hk
    exact hcbad k _ (hval i j θ he) hk
  have mk' : ∀ (e κ : ℤ → ℝ) (γ : ℕ → Circle → G.S),
      (∀ p ≤ P, IsFractionalSystem T G.φT (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ q (n + q * m)
          G.ε (G.b + c - p * ξ) G.η (stepLevel q n m G.ε (G.b + c) ξ e κ p) (γ p) ∧
        ∀ u : ℝ × ℝ, |u.1| + |u.2| ≤ 1 / 4 → (p ≠ 0 ∨ u = (1 / 4, 0)) →
          IsPreconnected (circleSet (waveFamily G.F u (γ p)))ᶜ) →
      ∀ (r' : ℤ) (l₁ h₁ l₂ h₂ : ℝ),
      (∀ θ ∈ Ioo l₁ h₁ ∪ Ioo l₂ h₂, θ ≠ 0 ∧ |θ| < 3 / 4) → h₁ ≤ l₂ →
      ∀ a, 0 < a → a * q ≤ P → ∀ c' : ℝ, c + c' < 0 → -(c + c') ≤ G.ε / 2 →
      IsStepPair q 0 r' (twistLevel q n m a G.ε (G.b + c + c'))
        (stepLevel q n m G.ε (G.b + c) ξ e κ (a * q)) l₁ h₁ l₂ h₂ →
      (∀ i j θ, twistLevel q n m a G.ε (G.b + c') j θ =
          stepLevel q n m G.ε G.b ξ e κ (a * q) i θ →
        stepLevel q n m G.ε G.b ξ e κ (a * q) i θ ∈ Λ ∪ Λ') →
      IsStepSystem T G.φT (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ q (n + q * m) G.ε
        (G.b + (c + c')) (G.b + c - (a * q : ℕ) * ξ) G.η
        (twistLevel q n m a G.ε (G.b + (c + c'))) (stepLevel q n m G.ε (G.b + c) ξ e κ (a * q))
        (1 / 4, 0) (v (a * q)) (G.δ (c + c') m a) (γ (a * q)) 0 r' l₁ h₁ l₂ h₂ := by
    intro e κ γ hγ r' l₁ h₁ l₂ h₂ hzone hle a ha haP c' hc0 hc1 hpair hval
    have ham : a < m := by
      by_contra! hle'
      have := Nat.mul_le_mul_right q hle'
      linarith [mul_comm q m]
    have D := G.system (c + c') hc0 hc1 m a ham hm
    have hw := hvlast (a * q) (Nat.mul_pos ha hq) haP
    rw [add_assoc] at hpair
    refine ⟨D.second, (hγ _ haP).1, hpair, hzone, hle,
      fun i j θ k he hk => ?_, hw,
      by rw [waveFamily_translate]; exact D.second.preconnected,
      (hγ _ haP).2 _ hw.small (Or.inl (Nat.mul_pos ha hq).ne')⟩
    rw [← add_assoc, add_right_comm, twistLevel_add, stepLevel_add, add_left_inj] at he
    rw [stepLevel_add] at hk
    exact hcbad k _ (hval i j θ he) hk
  have hzs : ∀ θ ∈ Ioo (-(1 / 2) : ℝ) (-(1 / 4)) ∪ Ioo (1 / 4 : ℝ) (1 / 2),
      θ ≠ 0 ∧ |θ| < 3 / 4 := by
    rintro θ (⟨h, h'⟩ | ⟨h, h'⟩) <;>
      exact ⟨fun e => by linarith, abs_lt.2 ⟨by linarith, by linarith⟩⟩
  have hzb : ∀ θ ∈ Ioo (-(11 / 16) : ℝ) (-(5 / 8)) ∪ Ioo (-(5 / 8) : ℝ) (-(9 / 16)),
      θ ≠ 0 ∧ |θ| < 3 / 4 := by
    rintro θ (⟨h, h'⟩ | ⟨h, h'⟩) <;>
      exact ⟨fun e => by linarith, abs_lt.2 ⟨by linarith, by linarith⟩⟩
  have hξP' : 16 * ((P + 1) * ξ) ≤ G.ε := by linarith
  have hcξ : (P + 1) * ξ < G.ε / 2 + c := by linarith
  obtain ⟨γs, hs0, hγs⟩ := G.exists_curves hc hc' hξ hξP' hcξ
    (fun i => abs_le.2 (residueShift_mem (r := r) ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ i))
    (residueShift_add_mul _ _) (κ := fun _ => 0) (fun _ => ⟨le_rfl, by linarith⟩)
    (fun _ _ => rfl) hm hPm
  obtain ⟨γb, hb0, hγb⟩ := G.exists_curves hc hc' hξ hξP' hcξ (e := fun _ => 2 * ξ)
    (fun _ => (abs_of_pos (by linarith)).le) (fun _ _ => rfl)
    (fun i => residueShift_mem (r := r) ⟨by linarith, le_rfl⟩ ⟨le_rfl, by linarith⟩ i)
    (residueShift_add_mul _ _) hm hPm
  refine ⟨⟨γs, hs0, fun p hp => ?_, fun a ha haP => ?_⟩, γb, hb0, fun p hp => ?_,
    fun a ha haP => ?_⟩
  · have h := hbound p hp.le
    exact mk _ _ γs hγs 1 (fun p => r + p) _ _ _ _ hzs (by norm_num) p hp
      (isStepPair_seam hq hε hεq hξ (by linarith) (by linarith))
      fun i j θ he => Or.inl <| mem_iUnion.2 ⟨m, mem_iUnion.2 ⟨hm, mem_iUnion.2 ⟨p,
        mem_iUnion.2 ⟨hp, mem_iUnion.2 ⟨r, Or.inl ⟨i, j, θ, he, rfl⟩⟩⟩⟩⟩⟩
  · have h := hbound _ haP
    have h1 : (1 : ℝ) ≤ (a * q : ℕ) := by exact_mod_cast Nat.mul_pos ha hq
    have h2 := mul_le_mul_of_nonneg_right h1 hξ.le
    rw [show c - (a * q : ℕ) * ξ - ξ = c + (-((a * q : ℕ) * ξ) - ξ) by ring]
    refine mk' _ _ γs hγs _ _ _ _ _ hzs (by norm_num) a ha haP _ (by linarith) (by linarith)
      ?_ fun i j θ he => Or.inr <| mem_iUnion.2 ⟨m, mem_iUnion.2 ⟨hm, mem_iUnion.2 ⟨a,
        mem_iUnion.2 ⟨⟨ha, haP⟩, mem_iUnion.2 ⟨r, Or.inl ⟨i, j, θ, ?_, rfl⟩⟩⟩⟩⟩⟩
    · rw [show G.b + c + (-((a * q : ℕ) * ξ) - ξ) = G.b + c - (a * q : ℕ) * ξ - ξ by ring]
      exact isStepPair_seam_last hq hε hεq hξ (by linarith) rfl hξ (by linarith) (by linarith)
    · rw [← he, show G.b + (-((a * q : ℕ) * ξ) - ξ) = G.b - (a * q : ℕ) * ξ - ξ by ring]
  · have h := hbound p hp.le
    exact mk _ _ γb hγb 0 (fun _ => r) _ _ _ _ hzb (by norm_num) p hp
      (isStepPair_bridge hq hε hεq hξ (by linarith) (by linarith) (by linarith) (by linarith))
      fun i j θ he => Or.inl <| mem_iUnion.2 ⟨m, mem_iUnion.2 ⟨hm, mem_iUnion.2 ⟨p,
        mem_iUnion.2 ⟨hp, mem_iUnion.2 ⟨r, Or.inr ⟨i, j, θ, he, rfl⟩⟩⟩⟩⟩⟩
  · have h := hbound _ haP
    have h1 : (1 : ℝ) ≤ (a * q : ℕ) := by exact_mod_cast Nat.mul_pos ha hq
    have h2 := mul_le_mul_of_nonneg_right h1 hξ.le
    refine mk' _ _ γb hγb _ _ _ _ _ hzb (by norm_num) a ha haP _ (by linarith) (by linarith)
      ?_ fun i j θ he => Or.inr <| mem_iUnion.2 ⟨m, mem_iUnion.2 ⟨hm, mem_iUnion.2 ⟨a,
        mem_iUnion.2 ⟨⟨ha, haP⟩, mem_iUnion.2 ⟨r, Or.inr ⟨i, j, θ, ?_, rfl⟩⟩⟩⟩⟩⟩
    · rw [show G.b + c + 2 * ((a * q : ℕ) * ξ) =
        G.b + c - (a * q : ℕ) * ξ + 3 * ((a * q : ℕ) * ξ) by ring]
      exact isStepPair_bridge_last hq hε hεq hξ (by linarith) (by linarith) rfl (by linarith)
        (by linarith) (by linarith)
    · rw [← he, show G.b + 2 * ((a * q : ℕ) * ξ) =
        G.b - (a * q : ℕ) * ξ + 3 * ((a * q : ℕ) * ξ) by ring]

end SurgeryGeometry

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
