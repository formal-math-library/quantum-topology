/-
Where the band about a curve of band strands lies.
-/
import Canon.Lemmas.FloerAnalysis.Diagram.ReparamFamilies
import Canon.Lemmas.FloerAnalysis.ISO.BandPair
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.FractionalFamily
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.StepBandWidth

/-!
# The places of the band about a curve of band strands

Over a window the band about the curve is, at every height of the band of the meridian, the
interval of angles about the strand, and elsewhere it is among parallels near the longitude, so it
misses the middle three quarters of the other bands.  A band run forwards or backwards from
another starting point is a band of the same orientation, if both coordinates change their sign
together.

## Main results

* `KnotFloer.SurgeryFormula.IsCurveBand.exists_band_eq`: the band over a window.
* `KnotFloer.SurgeryFormula.IsCurveBand.band_ne`: it misses the bands of the tunnels.
* `FloerAnalysis.Isotopy.IsBand.turn`: a band run from another point.
* `KnotFloer.SurgeryFormula.exists_avoiding_phases`: generic phases.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Diag
open FloerAnalysis.Isotopy (IsBand IsPositiveAt)

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Isotopy.IsBand

open _root_.FloerAnalysis.Isotopy

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {G : ℝ × ℝ → S}

/-- The map of a turn on the coordinates. -/
private theorem contDiff_turn (c e : ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => (c + e * p.1, e * p.2) :=
  (contDiff_const.add (contDiff_const.mul contDiff_fst)).prodMk (contDiff_const.mul contDiff_snd)

/-- **A band run from another point**, both coordinates with one sign. -/
theorem turn [RiemannSurface S] (hG : IsBand G) (c : ℝ) (r : Bool) :
    IsBand (fun p : ℝ × ℝ => G (c + turnSign r * p.1, turnSign r * p.2)) ∧
      (IsPositiveAt G 0 →
        IsPositiveAt (fun p : ℝ × ℝ => G (c + turnSign r * p.1, turnSign r * p.2)) 0) := by
  have he2 : turnSign r * turnSign r = 1 := by cases r <;> simp [turnSign]
  have habs : ∀ y, |turnSign r * y| = |y| := fun y => by cases r <;> simp [turnSign]
  let A : (ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ) :=
    { toFun := fun p => (c + turnSign r * p.1, turnSign r * p.2)
      invFun := fun p => (-(turnSign r * c) + turnSign r * p.1, turnSign r * p.2)
      left_inv := fun p => Prod.ext
        (by simp only; linear_combination p.1 * he2) (by simp [← mul_assoc, he2])
      right_inv := fun p => Prod.ext
        (by simp only; linear_combination (p.1 - c) * he2) (by simp [← mul_assoc, he2])
      contMDiff_toFun := (contDiff_turn _ _).contMDiff
      contMDiff_invFun := (contDiff_turn _ _).contMDiff }
  refine ⟨⟨hG.contMDiff.comp A.contMDiff, fun s y => ?_, fun p hp => ?_,
    fun p p' hp hp' e => ?_⟩, fun hpos => ?_⟩
  · cases r <;> simp only [turnSign, cond_true, cond_false]
    · rw [show c + 1 * (s + 2 * π) = c + 1 * s + ((1 : ℤ) : ℝ) * (2 * π) by push_cast; ring,
        hG.periodic_int]
    · rw [show c + -1 * (s + 2 * π) = c + -1 * s + ((-1 : ℤ) : ℝ) * (2 * π) by push_cast; ring,
        hG.periodic_int]
  · exact (A.isLocalDiffeomorph p).comp _ _
      (hG.isLocalDiffeomorphAt (A p) (show |turnSign r * p.2| < 1 by rwa [habs]))
  · obtain ⟨h2, k, hk⟩ := hG.injective (c + turnSign r * p.1, turnSign r * p.2)
      (c + turnSign r * p'.1, turnSign r * p'.2) (by rwa [habs]) (by rwa [habs]) e
    simp only at h2 hk
    refine ⟨by linear_combination turnSign r * h2 + (p'.2 - p.2) * he2, ?_⟩
    cases r <;> simp only [turnSign, cond_true, cond_false] at hk
    · exact ⟨k, by linarith⟩
    · exact ⟨-k, by push_cast; linarith⟩
  · refine (hG.isPositiveAt_comp (A := A)
      ((contDiff_turn c (turnSign r)).differentiable (by simp)).differentiableAt
      (show |turnSign r * (0 : ℝ)| < 1 by simp) ?_).2 hpos
    have hd : HasFDerivAt A ((turnSign r • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (turnSign r • ContinuousLinearMap.snd ℝ ℝ ℝ)) (0, 0) :=
      ((hasFDerivAt_fst.const_mul (turnSign r)).const_add c).prodMk
        (hasFDerivAt_snd.const_mul (turnSign r))
    rw [hd.fderiv]
    simp [he2]

end FurtherProofs.RationalSurgery.FloerAnalysis.Isotopy.IsBand

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

/-- **Generic phases.**  A phase in an interval and a number in another with their translates by
multiples of `π` off given countable sets. -/
theorem exists_avoiding_phases {B : Set ℝ} (hB : B.Countable) {a b : ℝ} (hab : a < b) :
    ∃ φ ∈ Ioo a b, ∀ m : ℤ, φ + m * π ∉ B := by
  have h : (⋃ m : ℤ, (fun s => s - m * π) '' B).Countable :=
    countable_iUnion fun m => hB.image _
  obtain ⟨φ, hφ, hφ'⟩ := (h.dense_compl ℝ).inter_open_nonempty _ isOpen_Ioo (nonempty_Ioo.2 hab)
  exact ⟨φ, hφ, fun m hm => hφ' (mem_iUnion.2 ⟨m, _, hm, by ring⟩)⟩

/-- The angles at which an injective circle is in a finite set are countable. -/
theorem countable_exp_mem {S : Type*} {c : Circle → S} (hc : Injective c) {B : Set S}
    (hB : (B ∩ range c).Finite) : {s : ℝ | c (Circle.exp s) ∈ B}.Countable := by
  have hfin : (c ⁻¹' B).Finite := by
    rw [← preimage_inter_range]
    exact hB.preimage hc.injOn
  have hu : (⋃ u ∈ c ⁻¹' B, {s : ℝ | Circle.exp s = u}).Countable :=
    hfin.countable.biUnion fun u _ => ?_
  · exact hu.mono fun s hs => mem_iUnion₂.2 ⟨Circle.exp s, hs, rfl⟩
  obtain ⟨s₁, rfl⟩ := Circle.exp_surjective u
  exact (countable_range fun m : ℤ => s₁ + m * (2 * π)).mono fun s hs =>
    (Circle.exp_eq_exp.1 hs).imp fun _ h => h.symm

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {t : ℕ} {T : Knot.Tube K} {φ : Fin t → E3 → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] {ι : S → Y} {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ}

namespace IsBandWidth

variable {γ₀ ρ δ : ℝ} (hW : IsBandWidth σ γ₀ ρ δ)

include hW

/-- Levels `γ₀` apart in either order. -/
theorem abs_apart {θ s s' : ℝ} (hθ : |θ| ≤ 15 / 16) (h : γ₀ ≤ |s' - s|) :
    8 * ρ ≤ |σ (s', θ) - σ (s, θ)| := by
  rcases le_abs.1 h with h | h
  · exact (hW.apart θ s s' hθ h).trans (le_abs_self _)
  · exact (hW.apart θ s' s hθ (by linarith)).trans ((le_abs_self _).trans_eq (abs_sub_comm _ _))

end IsBandWidth

namespace IsCurveBand

variable {q : ℕ} {N : ℤ} {A : ℤ → ℝ → ℝ} {ρ : ℝ} {G : ℝ × ℝ → S}
  (hG : IsCurveBand T ι q (stackedLevel N a₀ δ₀ A) ρ G) (W : IsTubeFrame T φ ι F a₀ δ₀ σ)
  (hι : Injective ι)

include hG W hι

/-- **The band over a window**: the angles within the width of the strand. -/
theorem exists_band_eq {y θ w : ℝ} {n : ℤ} (hy : (q : ℝ) * y = a₀ + n * (2 * π) - δ₀ * θ)
    (hθ : |θ| < 1) (hw : |w| < 1) :
    ∃ s, σ (s, θ) = A (N * n) θ + ρ * w ∧ G (y, w) = F.band F.μ (s, θ) := by
  obtain ⟨s, hs⟩ := exists_angle_eq W θ (A (N * n) θ + ρ * w)
  refine ⟨s, hs, hι ?_⟩
  rw [hG.apply_eq _ hw, W.level_band _ hθ, hy,
    IsAngleStrands.stackedLevel_band W.pos W.le_one n hθ.le, hs]
  exact torusPoint_eq_iff.2 ⟨⟨n, by ring⟩, 0, by simp⟩

/-- **The band misses the middle three quarters of the other bands.** -/
theorem band_ne {η : ℝ} {ε b : ℝ} (hA : IsAngleStrands q N A) (hgap : IsFamilyGap T φ ι F σ η)
    (hend : ∀ j, A j (-1) = b + slotLevel q ε j)
    (hb : ∀ j, ∃ k : ℤ, |b + slotLevel q ε j - k * (2 * π) - F.s₀| + ρ ≤ η) {j : Fin (t + 1)}
    (hj : j ≠ F.μ) {p : ℝ × ℝ} (hp : |p.2| ≤ 3 / 4) {y w : ℝ} (hw : |w| < 1) :
    F.band j p ≠ G (y, w) := by
  intro e
  by_cases hout : ∀ i : ℤ, δ₀ * (7 / 8) ≤ |(q : ℝ) * y - a₀ - i * (2 * π)|
  · obtain ⟨l, hl⟩ := hA.stackedLevel_outside W.pos hout
    obtain ⟨k, hk⟩ := hb l
    refine hgap.band j hj p ((q : ℝ) * y) (b + slotLevel q ε l - k * (2 * π) + ρ * w) hp ?_ ?_
    · rw [show b + slotLevel q ε l - k * (2 * π) + ρ * w - F.s₀ =
        b + slotLevel q ε l - k * (2 * π) - F.s₀ + ρ * w by ring]
      refine (abs_add_le _ _).trans_lt (lt_of_lt_of_le ?_ hk)
      rw [abs_mul, abs_of_pos hG.pos]
      linarith [mul_lt_of_lt_one_right hG.pos hw]
    · rw [e, hG.apply_eq _ hw, hl, hend]
      exact torusPoint_eq_iff.2 ⟨⟨0, by simp⟩, k, by ring⟩
  · push Not at hout
    obtain ⟨i, hi⟩ := hout
    set θ := -((q : ℝ) * y - a₀ - i * (2 * π)) / δ₀ with hθ
    have hθ1 : |θ| < 1 := by
      rw [hθ, abs_div, abs_neg, abs_of_pos W.pos, div_lt_one W.pos]
      linarith [W.pos]
    obtain ⟨s, -, hs⟩ := hG.exists_band_eq W hι (θ := θ) (n := i) (y := y) (by
      rw [hθ]
      field_simp [W.pos.ne']
      ring) hθ1 hw
    exact hj (F.band_disjoint j F.μ p (s, θ) (hp.trans_lt (by norm_num)) hθ1 (e.trans hs))

end IsCurveBand

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
