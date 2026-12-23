/-
The chain of a bridge read from the twisted curve at its top.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.StepChainAdmissible
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.StepProfileBand

/-!
# The families of a bridge

A bridge is read from the twisted curve with `a` left turns, position `0`, to the one without,
position `a q + 1`: every two neighbours are a step system of shift zero, and all its steps after
the first are steps of a chain.  The segment between the basepoints and the far basepoint miss
every family, every step is admissible at the far basepoint, which is in no strip between two
neighbours and on no band of a tunnel, and the families stay connected outside when their waves
are straightened.

## Main definitions

* `KnotFloer.SurgeryFormula.SurgeryGeometry.IsBridgeChain`: the indexed families of one bridge.

## Main results

* `KnotFloer.SurgeryFormula.IsFractionalSystem.isPreconnected_waveFamily`: every small wave.
* `KnotFloer.SurgeryFormula.IsFarPicture.notMem_pairStrip`: the far points are in no strip.
* `KnotFloer.SurgeryFormula.SurgeryGeometry.isBridgeChain_of_stepChain`: a chain gives a bridge.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FloerAnalysis.Surgery FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Diag
  HeegaardFloer

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

section Connected

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace E3 Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1} {t : ℕ} {T : Knot.Tube K}
  {φT : Fin t → E3 → Y} {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  {oX : Manifold.Orientation (𝓡 2) X} {C : X × ℝ → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] {Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X}
  {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ} {q : ℕ} {N : ℤ} {ε b η : ℝ}
  {L : ℤ → ℝ → ℝ} {γ : Circle → S}

/-- **No small wave disconnects the surface**: a curve of slope `N / q` is the one with the
angles of its strands. -/
theorem IsFractionalSystem.isPreconnected_waveFamily
    (D : IsFractionalSystem T φT (level C ∘ Φ) F a₀ δ₀ σ q N ε b η L γ)
    (h : SurfaceCollar oY T φT oX C) (hφ : IsTunnelCharts T.closedTube φT) {v : ℝ × ℝ}
    (hv : |v.1| + |v.2| ≤ 1 / 4) : IsPreconnected (circleSet (waveFamily F v γ))ᶜ := by
  obtain ⟨γ₀, hγ₀, hfeet⟩ :=
    exists_isFractionalCurve h hφ D.frame D.strands D.gap.toIsSlotGap D.slots
  obtain rfl : γ = γ₀ := funext fun u => D.injective ((D.curve.apply_eq u).trans
    (hγ₀.apply_eq u).symm)
  exact D.curve.isPreconnected_graphs h hφ D.frame D.strands D.gap D.slots hfeet
    (Isotopy.periodic_wave v) fun s => (Isotopy.abs_wave_le v s).trans hv

end Connected

section Far

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1} {t : ℕ}
  {T : Knot.Tube K} {φT : Fin t → E3 → Y} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  {ι : S → Y} {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ} {q : ℕ} {N : ℤ}
  {ε b' b η : ℝ} {L' L : ℤ → ℝ → ℝ} {n : ℕ} {cs : Fin n → Circle → S} {Q Kf C : Set S}
  {circ : S → Fin (t + 1)} {lo hi : S → ℝ} {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ}
  {sq : S → ZMod 4 → S} {z : Finset S} {p : S} {R : Set ℝ}
  (P : IsFarPicture F cs Q Kf C circ lo hi ch sq z p R) {x : S} (hx : x ∈ Kf ∪ C)

include P hx

/-- A far point is on no band of a tunnel. -/
theorem IsFarPicture.tunnelBand_ne (j : Fin (t + 1)) {u : ℝ × ℝ} (hu : |u.2| < 1) :
    tunnelBand F j u ≠ x := fun e =>
  P.strip j (u.1, u.2 / 2) (by rw [abs_div, abs_two]; linarith)
    (by rw [tunnelBand] at e; rwa [e])

/-- **A far point is in no strip** between two curves with near slots: over a window it would be
in the band of the meridian, and elsewhere in the gap. -/
theorem IsFarPicture.notMem_pairStrip (G : IsFarGap T φT ι F σ (Kf ∪ C) R η)
    (W : IsTubeFrame T φT ι F a₀ δ₀ σ) (hι : Injective ι) (hL' : IsBandStrands q N ε b' L')
    (hL : IsBandStrands q N ε b L)
    (hout : ∀ j, ∃ k : ℤ, |b + slotLevel q ε j - k * (2 * π) - F.s₀| < η ∧
      |b' + slotLevel q ε j - k * (2 * π) - F.s₀| < η) (x₁ x₂ : ℝ) :
    x ∉ pairStrip T ι (stackedLevel N a₀ δ₀ (angleStrands σ L))
      (stackedLevel N a₀ δ₀ (angleStrands σ L')) x₁ x₂ := by
  rintro ⟨y, -, c, hc, e⟩
  by_cases hy : ∀ i : ℤ, δ₀ * (7 / 8) ≤ |y - a₀ - i * (2 * π)|
  · obtain ⟨j, hj', hj⟩ : ∃ j, stackedLevel N a₀ δ₀ (angleStrands σ L') y = b' + slotLevel q ε j ∧
        stackedLevel N a₀ δ₀ (angleStrands σ L) y = b + slotLevel q ε j := by
      have key : ∀ j, angleStrands σ L' j (-1) = b' + slotLevel q ε j ∧
          angleStrands σ L j (-1) = b + slotLevel q ε j := fun j => by
        refine ⟨?_, ?_⟩ <;>
          rw [angleStrands, heightCutoff_of_ge (by norm_num)
            (show (7 / 8 : ℝ) ≤ |-1| by norm_num), zero_mul, zero_add, sub_zero, one_mul]
        exacts [hL'.left j (-1) (by norm_num), hL.left j (-1) (by norm_num)]
      have hA' := hL'.isAngleStrands W hι
      have hA := hL.isAngleStrands W hι
      rw [stackedLevel, stackedLevel]
      rcases le_abs'.1 (hy (windowIndex a₀ y)) with h | h
      · refine ⟨N * windowIndex a₀ y - N, ?_⟩
        have hb := (le_div_iff₀ W.pos).2 (show (7 / 8 : ℝ) * δ₀ ≤
          -(y - a₀ - windowIndex a₀ y * (2 * π)) by linarith)
        rw [hA'.right _ _ hb, hA.right _ _ hb]
        exact key _
      · refine ⟨N * windowIndex a₀ y, ?_⟩
        have hb := (div_le_iff₀ W.pos).2 (show -(y - a₀ - windowIndex a₀ y * (2 * π)) ≤
          -(7 / 8 : ℝ) * δ₀ by linarith)
        rw [hA'.left _ _ hb, hA.left _ _ hb]
        exact key _
    obtain ⟨k, hk, hk'⟩ := hout j
    rw [hj, hj'] at hc
    refine G.avoid y (c - k * (2 * π)) (abs_lt.2 ?_) x hx
      (e.trans (torusPoint_eq_iff.2 ⟨⟨0, by simp⟩, k, by ring⟩))
    obtain ⟨h1, h2⟩ := abs_lt.1 hk
    obtain ⟨h1', h2'⟩ := abs_lt.1 hk'
    rcases mem_uIcc.1 hc with h | h <;> constructor <;> linarith [h.1, h.2]
  · push Not at hy
    obtain ⟨i, hi⟩ := hy
    have hθ : |-(y - a₀ - i * (2 * π)) / δ₀| < 7 / 8 := by
      rw [abs_div, abs_neg, abs_of_pos W.pos, div_lt_iff₀ W.pos]
      linarith
    obtain ⟨s, -, rfl⟩ := exists_band_eq W hι (hθ.trans (by norm_num)) (m := i)
      (by field_simp [W.pos.ne']; ring) e
    exact P.strip F.μ (s, _) hθ.le hx

end Far

variable {q : ℕ} {n : ℤ}

namespace SurgeryGeometry

variable {K₀ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K₀}
  (G : SurgeryGeometry T q n)

/-- *The families of one bridge*: from the twisted curve with `a` left turns at position `0` down
to the one without at `a q + 1`, with curves `γ`, waves `v`, bases `b` and profiles `L`, every
step of residue `r` and shift `0`. -/
structure IsBridgeChain (m a : ℕ) (c ξ : ℝ) (r : ℤ) (v : ℕ → ℝ × ℝ) (γ : ℕ → Circle → G.S)
    (b : ℕ → ℝ) (L : ℕ → ℤ → ℝ → ℝ) : Prop where
  /-- The shift of the slots is negative. -/
  shift_neg : c < 0
  /-- The shift of a step is positive. -/
  pos : 0 < ξ
  /-- All steps together are small beside a slot. -/
  small : 16 * ((((a * q : ℕ) : ℝ) + 1) * ξ) ≤ G.ε
  /-- They stay in the first half slot. -/
  half : 8 * ((((a * q : ℕ) : ℝ) + 1) * ξ) ≤ G.ε / 2 + c
  /-- The top is below the first slot. -/
  below : 2 * ((((a * q : ℕ) : ℝ) + 1) * ξ) < -c
  /-- The slope is not near zero. -/
  slope : |n| < q * m
  /-- There is room for the turns. -/
  room : a * q + q ≤ q * m
  /-- The top has a turn. -/
  turns_pos : 0 < a
  /-- The top curve. -/
  curve_top : γ 0 = G.δ (c + 2 * ((a * q : ℕ) * ξ)) m a
  /-- Its waves are the translates. -/
  wave_top : v 0 = (1 / 4, 0)
  /-- Its base. -/
  base_top : b 0 = G.b + (c + 2 * ((a * q : ℕ) * ξ))
  /-- Its profiles. -/
  level_top : L 0 = twistLevel q n m a G.ε (G.b + (c + 2 * ((a * q : ℕ) * ξ)))
  /-- The bottom curve. -/
  curve_bottom : γ (a * q + 1) = G.δ c m 0
  /-- Its waves are the translates. -/
  wave_bottom : v (a * q + 1) = (1 / 4, 0)
  /-- The bases after the top. -/
  base_step : ∀ p ≤ a * q, b (a * q + 1 - p) = G.b + c - p * ξ
  /-- The profiles after the top. -/
  level_step : ∀ p ≤ a * q, L (a * q + 1 - p) =
    stepLevel q n m G.ε (G.b + c) ξ (fun _ => 2 * ξ) (residueShift q r (4 * ξ) 0) p
  /-- The steps. -/
  step : ∀ i < a * q + 1, IsStepSystem T G.φT (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ q
    (n + q * m) G.ε (b i) (b (i + 1)) G.η (L i) (L (i + 1)) (v i) (v (i + 1)) (γ i) (γ (i + 1))
    0 r (-(11 / 16)) (-(5 / 8)) (-(5 / 8)) (-(9 / 16))

/-- **A chain of steps gives the families of a bridge**, read from its top. -/
theorem isBridgeChain_of_stepChain {m a : ℕ} {c ξ : ℝ} {r : ℤ} {v : ℕ → ℝ × ℝ}
    {γ : ℕ → Circle → G.S} (hc : c < 0) (hξ : 0 < ξ)
    (hξP : 16 * ((((a * q : ℕ) : ℝ) + 1) * ξ) ≤ G.ε)
    (hcξ : 8 * ((((a * q : ℕ) : ℝ) + 1) * ξ) ≤ G.ε / 2 + c)
    (hξc : 2 * ((((a * q : ℕ) : ℝ) + 1) * ξ) < -c)
    (hm : |n| < q * m) (ham : a * q + q ≤ q * m) (ha : 0 < a)
    (hv : v 0 = (1 / 4, 0)) (hγ : γ 0 = G.δ c m 0)
    (hstep : ∀ p < a * q, IsStepSystem T G.φT (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ q
      (n + q * m) G.ε (G.b + c - (p + 1 : ℕ) * ξ) (G.b + c - p * ξ) G.η
      (stepLevel q n m G.ε (G.b + c) ξ (fun _ => 2 * ξ) (residueShift q r (4 * ξ) 0) (p + 1))
      (stepLevel q n m G.ε (G.b + c) ξ (fun _ => 2 * ξ) (residueShift q r (4 * ξ) 0) p)
      (v (p + 1)) (v p) (γ (p + 1)) (γ p) 0 r (-(11 / 16)) (-(5 / 8)) (-(5 / 8)) (-(9 / 16)))
    (hlast : IsStepSystem T G.φT (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ q (n + q * m) G.ε
      (G.b + (c + 2 * ((a * q : ℕ) * ξ))) (G.b + c - (a * q : ℕ) * ξ) G.η
      (twistLevel q n m a G.ε (G.b + (c + 2 * ((a * q : ℕ) * ξ))))
      (stepLevel q n m G.ε (G.b + c) ξ (fun _ => 2 * ξ) (residueShift q r (4 * ξ) 0) (a * q))
      (1 / 4, 0) (v (a * q)) (G.δ (c + 2 * ((a * q : ℕ) * ξ)) m a) (γ (a * q)) 0 r
      (-(11 / 16)) (-(5 / 8)) (-(5 / 8)) (-(9 / 16))) :
    G.IsBridgeChain m a c ξ r (fun i => if i = 0 then (1 / 4, 0) else v (a * q + 1 - i))
      (fun i => if i = 0 then G.δ (c + 2 * ((a * q : ℕ) * ξ)) m a else γ (a * q + 1 - i))
      (fun i => if i = 0 then G.b + (c + 2 * ((a * q : ℕ) * ξ))
        else G.b + c - (a * q + 1 - i : ℕ) * ξ)
      (fun i => if i = 0 then twistLevel q n m a G.ε (G.b + (c + 2 * ((a * q : ℕ) * ξ)))
        else stepLevel q n m G.ε (G.b + c) ξ (fun _ => 2 * ξ) (residueShift q r (4 * ξ) 0)
          (a * q + 1 - i)) where
  shift_neg := hc
  pos := hξ
  small := hξP
  half := hcξ
  below := hξc
  slope := hm
  room := ham
  turns_pos := ha
  curve_top := if_pos rfl
  wave_top := if_pos rfl
  base_top := if_pos rfl
  level_top := if_pos rfl
  curve_bottom := by simp [hγ]
  wave_bottom := by simp [hv]
  base_step p hp := by
    rw [if_neg (by omega), show a * q + 1 - (a * q + 1 - p) = p by omega]
  level_step p hp := by
    rw [if_neg (by omega), show a * q + 1 - (a * q + 1 - p) = p by omega]
  step i hi := by
    simp only [Nat.succ_ne_zero, if_false]
    rcases Nat.eq_zero_or_pos i with rfl | h
    · simpa using hlast
    · rw [if_neg h.ne', if_neg h.ne', if_neg h.ne', if_neg h.ne',
        show a * q + 1 - i = a * q - i + 1 by omega, show a * q + 1 - (i + 1) = a * q - i by omega]
      exact hstep _ (by omega)

namespace IsBridgeChain

variable {G} {m a : ℕ} {c ξ : ℝ} {r : ℤ} {v : ℕ → ℝ × ℝ} {γ : ℕ → Circle → G.S} {b : ℕ → ℝ}
  {L : ℕ → ℤ → ℝ → ℝ} (h : G.IsBridgeChain m a c ξ r v γ b L)

include h

/-- The values of a step after the first: it is a step of the chain. -/
theorem step_values {i : ℕ} (hi : i < a * q + 1) (h0 : i ≠ 0) :
    ∃ p, p < a * q ∧ i + p = a * q ∧ b i = G.b + c - (p + 1 : ℕ) * ξ ∧
      b (i + 1) = G.b + c - p * ξ ∧
      L i = stepLevel q n m G.ε (G.b + c) ξ (fun _ => 2 * ξ) (residueShift q r (4 * ξ) 0) (p + 1) ∧
      L (i + 1) =
        stepLevel q n m G.ε (G.b + c) ξ (fun _ => 2 * ξ) (residueShift q r (4 * ξ) 0) p := by
  refine ⟨a * q - i, by omega, by omega, ?_, ?_, ?_, ?_⟩
  all_goals
    first
    | conv_lhs => rw [show i + 1 = a * q + 1 - (a * q - i) by omega]
    | conv_lhs => rw [show i = a * q + 1 - (a * q - i + 1) by omega]
  exacts [h.base_step _ (by omega), h.base_step _ (by omega), h.level_step _ (by omega),
    h.level_step _ (by omega)]

/-- The values of the first step: it is the last step of the chain. -/
theorem first_values : b 1 = G.b + c - (a * q : ℕ) * ξ ∧
    L 1 =
      stepLevel q n m G.ε (G.b + c) ξ (fun _ => 2 * ξ) (residueShift q r (4 * ξ) 0) (a * q) :=
  ⟨by simpa using h.base_step (a * q) le_rfl, by simpa using h.level_step (a * q) le_rfl⟩

/-- Every curve of a bridge is one of the curves of a step. -/
theorem system {i : ℕ} (hi : i ≤ a * q + 1) :
    IsFractionalSystem T G.φT (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ q (n + q * m) G.ε (b i)
      G.η (L i) (γ i) := by
  rcases Nat.eq_zero_or_pos i with rfl | h0
  · exact (h.step 0 (Nat.succ_pos _)).upper
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
    exact (h.step j (by omega)).lower

/-- The waves of a bridge are small and not zero. -/
theorem wave {i : ℕ} (hi : i ≤ a * q + 1) :
    |(v i).1| + |(v i).2| ≤ 1 / 4 ∧ v i ≠ 0 ∧
      IsPreconnected (circleSet (waveFamily G.F (v i) (γ i)))ᶜ := by
  rcases Nat.eq_zero_or_pos i with rfl | h0
  · have D := h.step 0 (Nat.succ_pos _)
    exact ⟨D.waves.small', D.waves.ne_zero.1, D.preconnected'⟩
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
    have D := h.step j (by omega)
    exact ⟨D.waves.small, D.waves.ne_zero.2, D.preconnected⟩

/-- The families stay connected outside when their waves are straightened. -/
theorem isPreconnected_zero {i : ℕ} (hi : i ≤ a * q + 1) :
    IsPreconnected (circleSet (waveFamily G.F 0 (γ i)))ᶜ :=
  (h.system hi).isPreconnected_waveFamily G.isCollar G.isTunnel (by simp)

/-- The residues' shifts of a chain. -/
theorem shift_mem (k : ℤ) : residueShift q r (4 * ξ) 0 k ∈ Icc 0 (4 * ξ) := by
  have := h.pos
  exact residueShift_mem ⟨by linarith, le_rfl⟩ ⟨le_rfl, by linarith⟩ k

/-- **The steps at the far basepoint**: the segment from `w` to `z` misses the families but the
meridian, and the step is admissible at the basepoint. -/
theorem step_facts {i : ℕ} (hi : i < a * q + 1) :
    (∀ θ ∈ Icc (-(1 / 4) : ℝ) (1 / 4), ∀ k : Fin 4, (θ ≠ 0 ∨ k ≠ 3) →
      G.F.band G.F.μ (G.F.s₀, θ) ∉
        circleSet (stepFamilies G.F (v i) (v (i + 1)) (γ i) (γ (i + 1)) k)) ∧
    ((h.step i hi).quadruple G.p
      ((h.step i hi).far_notMem G.picture G.gap G.picture.base_mem)).IsAdmissible := by
  have he : ∀ k : ℤ, |(fun _ : ℤ => 2 * ξ) k| ≤ 2 * ξ := fun _ =>
    (abs_of_pos (by linarith [h.pos])).le
  have hb := h.below
  have hc : c + 2 * ((a * q : ℕ) * ξ) < 0 := by nlinarith [h.pos]
  rcases eq_or_ne i 0 with rfl | h0
  · obtain ⟨e₁, e₂⟩ := h.first_values
    have D : IsStepSystem T G.φT (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ q (n + q * m) G.ε
        (G.b + (c + 2 * ((a * q : ℕ) * ξ))) (G.b + c - (a * q : ℕ) * ξ) G.η
        (twistLevel q n m a G.ε (G.b + (c + 2 * ((a * q : ℕ) * ξ))))
        (stepLevel q n m G.ε (G.b + c) ξ (fun _ => 2 * ξ) (residueShift q r (4 * ξ) 0) (a * q))
        (v 0) (v 1) (γ 0) (γ 1) 0 r (-(11 / 16)) (-(5 / 8)) (-(5 / 8)) (-(9 / 16)) := by
      rw [← h.level_top, ← h.base_top, ← e₁, ← e₂]
      exact h.step 0 hi
    exact G.bridge_last h.shift_neg h.pos h.small h.half h.slope he h.shift_mem hc le_rfl D
  · obtain ⟨p, hp, -, e₁, e₂, e₃, e₄⟩ := h.step_values hi h0
    have D : IsStepSystem T G.φT (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ q (n + q * m) G.ε
        (G.b + c - (p + 1 : ℕ) * ξ) (G.b + c - p * ξ) G.η
        (stepLevel q n m G.ε (G.b + c) ξ (fun _ => 2 * ξ) (residueShift q r (4 * ξ) 0) (p + 1))
        (stepLevel q n m G.ε (G.b + c) ξ (fun _ => 2 * ξ) (residueShift q r (4 * ξ) 0) p)
        (v i) (v (i + 1)) (γ i) (γ (i + 1)) 0 r (-(11 / 16)) (-(5 / 8)) (-(5 / 8))
        (-(9 / 16)) := by
      rw [← e₃, ← e₄, ← e₁, ← e₂]
      exact h.step i hi
    exact G.bridge_step h.shift_neg h.pos h.small h.half h.slope he h.shift_mem hp D

/-- The bases are in the first half of the gap, and above the radius. -/
theorem base_mem {i : ℕ} (hi : i ≤ a * q + 1) :
    G.F.s₀ < b i ∧ b i + G.ε * q ≤ G.F.s₀ + G.η / 2 := by
  obtain ⟨-, -, hlo, hη, -, -⟩ := G.bounds m h.slope
  have h1 := h.pos
  have h2 := h.half
  have h3 := h.below
  rcases Nat.eq_zero_or_pos i with rfl | h0
  · rw [h.base_top]
    have : (0 : ℝ) ≤ (a * q : ℕ) * ξ := mul_nonneg (Nat.cast_nonneg _) h1.le
    exact ⟨by nlinarith [h.shift_neg, h.small, G.width_pos], by nlinarith⟩
  · rw [show i = a * q + 1 - (a * q + 1 - i) by omega, h.base_step _ (by omega)]
    have h4 := mul_le_mul_of_nonneg_right
      (show ((a * q + 1 - i : ℕ) : ℝ) ≤ (a * q : ℕ) by exact_mod_cast (by omega)) h1.le
    have h5 : (0 : ℝ) ≤ (a * q + 1 - i : ℕ) * ξ := mul_nonneg (Nat.cast_nonneg _) h1.le
    exact ⟨by nlinarith [G.width_pos], by nlinarith [h.shift_neg]⟩

/-- The slots of two positions are near the radius by the same number of turns. -/
theorem exists_turn {i j : ℕ} (hi : i ≤ a * q + 1) (hj : j ≤ a * q + 1) (k : ℤ) :
    ∃ l : ℤ, |b i + slotLevel q G.ε k - l * (2 * π) - G.F.s₀| < G.η ∧
      |b j + slotLevel q G.ε k - l * (2 * π) - G.F.s₀| < G.η := by
  obtain ⟨h1, h2⟩ := h.base_mem hi
  obtain ⟨h3, h4⟩ := h.base_mem hj
  obtain ⟨e1, e2⟩ := slotLevel_mem G.q_pos G.width_pos k
  exact ⟨k / q, abs_lt.2 ⟨by linarith [G.gap.pos], by linarith [G.gap.pos]⟩,
    abs_lt.2 ⟨by linarith [G.gap.pos], by linarith [G.gap.pos]⟩⟩

/-- The far basepoint is in no strip between two positions. -/
theorem base_notMem_strip {i j : ℕ} (hi : i ≤ a * q + 1) (hj : j ≤ a * q + 1) (x₁ x₂ : ℝ) :
    G.p ∉ pairStrip T (level G.collar ∘ G.Φ)
      (stackedLevel (n + q * m) G.a₀ G.δ₀ (angleStrands G.σ (L j)))
      (stackedLevel (n + q * m) G.a₀ G.δ₀ (angleStrands G.σ (L i))) x₁ x₂ :=
  G.picture.notMem_pairStrip (Or.inl (G.picture.far.subset G.picture.base_mem)) G.gap G.frame
    (h.system hi).injective (h.system hi).strands (h.system hj).strands (h.exists_turn hj hi) x₁ x₂

/-- In the middle no profile meets the radius of the longitude. -/
theorem radius_ne {i : ℕ} (hi : i ≤ a * q + 1) (j : ℤ) (x : ℝ) (hx : |x| ≤ 1 / 4) :
    G.F.s₀ ≠ L i j x := by
  rcases Nat.eq_zero_or_pos i with rfl | h0
  · obtain ⟨h1, h2⟩ := h.base_mem hi
    rw [h.base_top] at h1 h2
    obtain ⟨-, -, -, -, -, hπ⟩ := G.bounds m h.slope
    rw [h.level_top]
    have := h.below
    exact (twistLevel_middle_ne_radius G.q_pos G.width_pos (by linarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos, h.pos]) (abs_le.1 hx) j).symm
  · rw [show i = a * q + 1 - (a * q + 1 - i) by omega, h.level_step _ (by omega)]
    exact (G.step_ne_radius h.shift_neg h.pos h.small h.half h.slope
      (fun _ => (abs_of_pos (by linarith [h.pos])).le) (by omega) x (abs_le.1 hx) j).symm

end IsBridgeChain

end SurgeryGeometry

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
