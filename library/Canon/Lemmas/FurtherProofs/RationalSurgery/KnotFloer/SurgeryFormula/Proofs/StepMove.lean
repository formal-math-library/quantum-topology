/-
The move of a step with a slight side is injective.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.Geometry
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.ProductSteps
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.StepInjective
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.StepJoined
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.StepLensExists

/-!
# The move of a step with a slight side

On a surgery geometry one width serves all steps.  For a basepoint away from the strands of the
first curve, and joined off both families to a level just past a pair, a step with a slight side
has a small wave about the first family that completes the lower circles and the two families to an
admissible quadruple in which the map of the first corners is generically injective.

## Main results

* `KnotFloer.SurgeryFormula.isPastPair_of_gap`: a level between two pairs is past one.
* `KnotFloer.SurgeryFormula.mk_stepCorner`: the corner as the tuple of a move.
* `KnotFloer.SurgeryFormula.band_ne_stacked`, `IsCurveBand.ne_far`: points away from the strands.
* `KnotFloer.SurgeryFormula.SurgeryGeometry.exists_stepWidth`: the width.
* `KnotFloer.SurgeryFormula.SurgeryGeometry.exists_injectiveMove`: the injective move.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FloerAnalysis.Surgery FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Diag
  HeegaardFloer

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

/-- **Between two pairs is just past one of them**, on either side. -/
theorem isPastPair_of_gap {L' L : ℤ → ℝ → ℝ} {d k : ℤ} {s θ : ℝ} (h₁ : L' (k + d) θ < s)
    (h₂ : L k θ < s) (h₃ : s < L' (k + 1 + d) θ) (h₄ : s < L (k + 1) θ) (r : Bool) :
    IsPastPair L' L d r (cond r (k + 1) k) s θ := by
  cases r
  · simp only [IsPastPair, turnSign, turnStep, cond_false, one_mul,
      show k + d + 1 = k + 1 + d by ring]
    exact ⟨sub_pos.2 h₁, sub_pos.2 h₂, sub_pos.2 h₃, sub_pos.2 h₄⟩
  · simp only [IsPastPair, turnSign, turnStep, cond_true,
      show k + 1 + d + -1 = k + d by ring, add_neg_cancel_right, neg_one_mul, neg_sub]
    exact ⟨sub_pos.2 h₃, sub_pos.2 h₄, sub_pos.2 h₁, sub_pos.2 h₂⟩

/-- Slots inside a turn after `s₀` keep away from all its translates. -/
theorem le_abs_sub_of_slot {q : ℕ} (hq : 0 < q) {ε g X X' s₀ y : ℝ} (hε : 0 < ε) {i : ℤ}
    (hy : y - slotLevel q ε i ∈ Icc X X') (h₀ : s₀ + g ≤ X)
    (h₁ : X' + ε * q - ε + g ≤ s₀ + 2 * π) (l : ℤ) : g ≤ |s₀ + l * (2 * π) - y| := by
  have hqz : (0 : ℤ) < q := by exact_mod_cast hq
  have h3 : slotLevel q ε i + ε ≤ 2 * π * (i / q : ℤ) + ε * q := by
    rw [slotLevel]
    have : ((i % q : ℤ) : ℝ) + 1 ≤ q := by exact_mod_cast Int.emod_lt_of_pos i hqz
    nlinarith
  have h2 := (slotLevel_mem hq hε i).1
  rcases le_or_gt l (i / q) with h | h
  · refine le_trans ?_ (neg_le_abs _)
    have : (l : ℝ) ≤ (i / q : ℤ) := by exact_mod_cast h
    nlinarith [hy.1, Real.pi_pos]
  · refine le_trans ?_ (le_abs_self _)
    have : ((i / q : ℤ) : ℝ) + 1 ≤ l := by exact_mod_cast h
    nlinarith [hy.2, Real.pi_pos]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1} {t : ℕ}
  {T : Knot.Tube K} {φT : Fin t → E3 → Y} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  {ι : S → Y} {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ} {q : ℕ} {N : ℤ}
  {ε b η γ₀ ρ δ : ℝ} {L : ℤ → ℝ → ℝ}

/-- **The corner of a lens** is the tuple of a move at its crossing. -/
theorem mk_stepCorner [RiemannSurface S] (F : WindingFrame S (t + 1)) (L' : ℤ → ℝ → ℝ)
    (v' v : ℝ × ℝ) (i : ℤ) (θ : ℝ) :
    SymmetricProductSpace.mk (stepCorner F L' v' v i θ) =
      moveTuple F v' v (F.band F.μ (L' i θ, θ)) := by
  refine congrArg SymmetricProductSpace.mk (funext fun k => ?_)
  rcases eq_or_ne k F.μ with rfl | hk
  · simp [stepCorner]
  · simp [stepCorner, hk, FloerAnalysis.Isotopy.topPoint, FloerAnalysis.Isotopy.topAngle,
      F.isPositiveAt_band]

/-- A smaller bound on near levels does as well. -/
theorem IsBandWidth.mono (h : IsBandWidth σ γ₀ ρ δ) {δ' : ℝ} (h0 : 0 < δ') (hle : δ' ≤ δ) :
    IsBandWidth σ γ₀ ρ δ' :=
  ⟨h.pos, h0, h.le, h.apart, fun θ s s' hθ hs => h.near θ s s' hθ (hs.trans hle)⟩

/-- **A point of the band of the meridian away from the strands** has other angles. -/
theorem band_ne_stacked (W : IsTubeFrame T φT ι F a₀ δ₀ σ)
    (hW : IsBandWidth σ γ₀ ρ δ) {s θ : ℝ} (hθ : |θ| ≤ 3 / 4)
    (h : ∀ j, ∀ l : ℤ, γ₀ ≤ |s + l * (2 * π) - L j θ|) {y w : ℝ} (hw : |w| < ρ) :
    ι (F.band F.μ (s, θ)) ≠
      torusPoint T y (stackedLevel N a₀ δ₀ (angleStrands σ L) y + w) := by
  intro e
  rw [W.level_band _ (hθ.trans_lt (by norm_num))] at e
  obtain ⟨⟨k, hk⟩, l, hl⟩ := torusPoint_eq_iff.1 e
  rw [show y = a₀ + (-k : ℤ) * (2 * π) - δ₀ * θ by push_cast; linarith,
    IsAngleStrands.stackedLevel_band W.pos W.le_one _ (hθ.trans (by norm_num)),
    angleStrands_middle hθ] at hl
  set j := N * -k
  have e' : σ (s + (-l : ℤ) * (2 * π), θ) - σ (L j θ, θ) = w := by
    rw [angle_add_int_mul W]
    push_cast
    linarith
  have hθ' : |θ| ≤ 15 / 16 := hθ.trans (by norm_num)
  obtain ⟨hw1, hw2⟩ := abs_lt.1 hw
  rcases le_abs.1 (h j (-l)) with h' | h'
  · linarith [hW.apart θ (L j θ) (s + (-l : ℤ) * (2 * π)) hθ' h', hW.pos]
  · linarith [hW.apart θ (s + (-l : ℤ) * (2 * π)) (L j θ) hθ' (by linarith), hW.pos]

namespace IsCurveBand

variable {Λ : ℝ → ℝ} {G₀ : ℝ × ℝ → S} {x : S}

/-- A point off a band has other angles. -/
theorem torusPoint_ne (hG₀ : IsCurveBand T ι q Λ ρ G₀) (hι : Injective ι) (hq : 0 < q)
    (hx : ∀ y w, |w| < 1 → x ≠ G₀ (y, w)) {y w : ℝ} (hw : |w| < ρ) :
    ι x ≠ torusPoint T y (Λ y + w) := fun e => by
  have hw' : |w / ρ| < 1 := by rwa [abs_div, abs_of_pos hG₀.pos, div_lt_one hG₀.pos]
  refine hx (y / q) (w / ρ) hw' (hι ?_)
  rw [hG₀.apply_eq _ hw', e, mul_div_cancel₀ _ hG₀.pos.ne',
    mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hq.ne')]

variable {n : ℕ} {cs : Fin n → Circle → S} {Q Kf C : Set S} {circ : S → Fin (t + 1)}
  {lo hi : S → ℝ} {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {sq : S → ZMod 4 → S}
  {z : Finset S} {p : S} {R : Set ℝ}

/-- **A band inside a far gap misses the compact sets.** -/
theorem ne_far (hG₀ : IsCurveBand T ι q (stackedLevel N a₀ δ₀ (angleStrands σ L)) ρ G₀)
    (P : IsFarPicture F cs Q Kf C circ lo hi ch sq z p R)
    (G : IsFarGap T φT ι F σ (Kf ∪ C) R η) (W : IsTubeFrame T φT ι F a₀ δ₀ σ) (hι : Injective ι)
    (hL : IsBandStrands q N ε b L)
    (hb : ∀ j, ∃ k : ℤ, |b + slotLevel q ε j - k * (2 * π) - F.s₀| + ρ ≤ η)
    (hx : x ∈ Kf ∪ C) {y w : ℝ} (hw : |w| < 1) : x ≠ G₀ (y, w) := by
  intro e
  by_cases hout : ∀ i : ℤ, δ₀ * (7 / 8) ≤ |(q : ℝ) * y - a₀ - i * (2 * π)|
  · obtain ⟨j, hj⟩ := (hL.isAngleStrands W hι).stackedLevel_outside W.pos hout
    obtain ⟨k, hk⟩ := hb j
    refine G.avoid ((q : ℝ) * y) (b + slotLevel q ε j - k * (2 * π) + ρ * w) ?_ x hx ?_
    · rw [show b + slotLevel q ε j - k * (2 * π) + ρ * w - F.s₀ =
        b + slotLevel q ε j - k * (2 * π) - F.s₀ + ρ * w by ring]
      refine (abs_add_le _ _).trans_lt (lt_of_lt_of_le ?_ hk)
      rw [abs_mul, abs_of_pos hG₀.pos]
      linarith [mul_lt_of_lt_one_right hG₀.pos hw]
    · rw [e, hG₀.apply_eq _ hw, hj, angleStrands, heightCutoff_of_ge (by norm_num)
        (show (7 / 8 : ℝ) ≤ |-1| by norm_num), hL.left j (-1) (by norm_num)]
      exact torusPoint_eq_iff.2 ⟨⟨0, by simp⟩, k, by ring⟩
  · push Not at hout
    obtain ⟨i, hi⟩ := hout
    set θ := -((q : ℝ) * y - a₀ - i * (2 * π)) / δ₀ with hθ
    have hθ1 : |θ| < 7 / 8 := by
      rw [hθ, abs_div, abs_neg, abs_of_pos W.pos, div_lt_iff₀ W.pos]
      linarith
    obtain ⟨s, -, hs⟩ := hG₀.exists_band_eq W hι (θ := θ) (n := i) (y := y) (by
      rw [hθ]
      field_simp [W.pos.ne']
      ring) (hθ1.trans (by norm_num)) hw
    exact P.strip F.μ (s, θ) hθ1.le (by rwa [← hs, ← e])

end IsCurveBand

namespace SurgeryGeometry

variable {K₀ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K₀}
  {n : ℤ} (G : SurgeryGeometry T q n)

/-- **The width of a geometry.** -/
theorem exists_stepWidth : ∃ γ₀ ρ δ, IsBandWidth G.σ γ₀ ρ δ ∧
    γ₀ ≤ G.ε / 2 ∧ 8 * ρ ≤ G.η ∧ δ ≤ ρ / 2 ∧ δ ≤ G.ε / 8 := by
  have hι : Injective (level G.collar ∘ G.Φ) := fun x y e =>
    G.Φ.injective (congrArg Prod.fst (G.isCollar.injective e))
  obtain ⟨ρ, δ, h⟩ := exists_isBandWidth G.frame hι (lt_min (half_pos G.width_pos) G.gap.pos)
  refine ⟨_, ρ, min δ (min (ρ / 2) (G.ε / 8)), h.mono ?_ (min_le_left _ _), min_le_left _ _,
    h.le.trans (min_le_right _ _), (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _)⟩
  exact lt_min h.near_pos (lt_min (half_pos h.pos) (by linarith [G.width_pos]))

/-- Slots of a base near the radius of the longitude are well inside the gap. -/
theorem exists_slot_near {b : ℝ} (h : |b - G.F.s₀| + G.ε * q ≤ G.η / 2) (hρ : 8 * ρ ≤ G.η)
    (k : ℤ) :
    ∃ l : ℤ, |b + slotLevel q G.ε k - l * (2 * π) - G.F.s₀| + 4 * ρ ≤ G.η := by
  obtain ⟨e₁, e₂⟩ := slotLevel_mem G.q_pos G.width_pos k
  refine ⟨k / q, ?_⟩
  have := abs_add_le (b - G.F.s₀) (slotLevel q G.ε k - (k / q : ℤ) * (2 * π))
  rw [abs_of_nonneg (show 0 ≤ slotLevel q G.ε k - (k / q : ℤ) * (2 * π) by linarith)] at this
  rw [show b + slotLevel q G.ε k - (k / q : ℤ) * (2 * π) - G.F.s₀ =
    b - G.F.s₀ + (slotLevel q G.ε k - (k / q : ℤ) * (2 * π)) by ring]
  linarith

/-- **The move of a step with a slight side is injective.**  The basepoint `x` is away from the
strands of the first curve and joined to a level just past a pair; some small wave about the first
family, off finitely many given points off it, makes the admissible quadruple. -/
theorem exists_injectiveMove {m : ℕ} {b' b : ℝ} {L' L : ℤ → ℝ → ℝ} {v' v : ℝ × ℝ}
    {γ' γ : Circle → G.S} {d r₀ : ℤ} {l₁ h₁ l₂ h₂ δ₁ : ℝ} {r : Bool}
    (D : IsStepSystem T G.φT (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ q (n + q * m) G.ε b' b G.η
      L' L v' v γ' γ d r₀ l₁ h₁ l₂ h₂)
    (hW : IsBandWidth G.σ γ₀ ρ δ) (hδ : δ ≤ ρ / 2) (H : IsStepSide L' L d r₀ l₁ δ₁ r)
    (hδ₁ : δ₁ ≤ δ) (hgap : ∀ k θ, γ₀ ≤ L' (k + 1) θ - L' k θ)
    (hgapL : ∀ k θ, γ₀ + δ ≤ L (k + 1) θ - L k θ)
    (hb : ∀ k, ∃ l : ℤ, |b' + slotLevel q G.ε k - l * (2 * π) - G.F.s₀| + 4 * ρ ≤ G.η)
    {x : G.S} (hx : ∀ i, x ∉ circleSet (stepFamilies G.F v' v γ' γ i))
    (hxt : ∀ k, k ≠ G.F.μ → ∀ p : ℝ × ℝ, |p.2| ≤ 3 / 4 → x ≠ G.F.band k p)
    (hxs : ∀ y w, |w| < ρ → (level G.collar ∘ G.Φ) x ≠
      torusPoint T y (stackedLevel (n + q * m) G.a₀ G.δ₀ (angleStrands G.σ L') y + w))
    (hreach : ∃ s θ k, |θ| ≤ 3 / 4 ∧ IsPastPair L' L d r k s θ ∧
      G.F.band G.F.μ (s, θ) ∈ connectedComponentIn
        (circleSet (waveFamily G.F v' γ') ∪ circleSet (waveFamily G.F v γ))ᶜ x)
    (I : BP.MoveInputs) (hadm : (D.quadruple x hx).IsAdmissible)
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
    {oM : Manifold.Orientation (𝓡 3) M} (hM : IsOrientedDehnSurgery (Manifold.sphereOrientation 3)
      T (fun _ => n + q * m) (fun _ => (q : ℤ)) oM)
    {Z : Set G.S} (hZ : Z.Finite) (hz : Disjoint Z (circleSet (waveFamily G.F v' γ'))) :
    let T₀ := subfamilies (D.quadruple x hx) (by norm_num : 2 ≤ 3) (f := ![0, 1, 2]) (by decide)
    ∃ (Ω₄ : Fin (G.t + 1) → Circle → G.S) (hΩ : T₀.IsFurtherFamily Ω₄),
      (T₀.addFamily hΩ).IsAdmissible ∧ Disjoint Z (circleSet Ω₄) ∧
      ∃ θ₁ ∈ Ioo l₁ h₁, ∃ θ₂ ∈ Ioo l₂ h₂,
        L r₀ θ₁ = L' (r₀ + d) θ₁ ∧ L r₀ θ₂ = L' (r₀ + d) θ₂ ∧
        ∃ θ : (T₀.addFamily hΩ).Generator 1 2,
          θ.1 = SymmetricProductSpace.mk
            (stepCorner G.F L' v' v (r₀ + d) (cond r θ₁ θ₂)) ∧
          ∀ Δ : MultiAnalyticData (T₀.addFamily hΩ), IsGenericallyInjective Δ θ := by
  intro T₀
  obtain ⟨G₀, hG₀⟩ := hW.exists_isCurveBand G.isCollar G.isTunnel D.upper.frame D.upper.strands
    D.upper.gap.toIsSlotGap hgap hb
  obtain ⟨θlo, θ₁, θ₂, θhi, hm₁, hm₂, hlens⟩ := D.exists_isStepLens hW hδ (H.mono hδ₁) hgap hG₀
    (fun k => (hb k).imp fun _ hl => by linarith [hW.pos]) hgapL hreach
  have hj := D.isJoinedToWaves G.isCollar G.isTunnel G.isHandlebody hM
    (fun e => e.elim (hx 1) (hx 2) :
      x ∉ circleSet (waveFamily G.F v' γ') ∪ circleSet (waveFamily G.F v γ))
  obtain ⟨Ω₄, hΩ, hadm', hzΩ, θ, hθ, hinj⟩ := hlens.exists_isGenericallyInjective G.isCollar
    G.isTunnel D hW hb hx hxt hxs I hadm hj hZ hz
  exact ⟨Ω₄, hΩ, hadm', hzΩ, θ₁, hm₁, θ₂, hm₂, hlens.zero θ₁ (by simp), hlens.zero θ₂ (by simp),
    θ, hθ, hinj⟩

end SurgeryGeometry

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
