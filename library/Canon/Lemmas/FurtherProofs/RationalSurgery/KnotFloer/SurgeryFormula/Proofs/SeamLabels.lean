/-
The labels across one step between curves of one slope.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.EndClassLabels
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.StepFamilies
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.SurgeryLabels

/-!
# The labels across one step

Where two consecutive steps meet at the meridian, the strand of the upper one is `d` above that of
the lower one, so `q` times the difference of the lifts there is `d` turns modulo the slope; over
the other cores the two waves are lifted alike.  So a triangle at any generator of the two families
raises `q` times the label by `d`.

## Main results

* `KnotFloer.SurgeryFormula.IsStepSystem.exists_lift_sub`: the lifts at a common point.
* `KnotFloer.SurgeryFormula.IsStepSystem.surgeryLabel_of_triangle`: the shift.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Diag HeegaardFloer
open FloerAnalysis.Isotopy (wave periodic_wave)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open FurtherProofs.RationalSurgery

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1} {t : ℕ}
  {T : Knot.Tube K} {φT : Fin t → E3 → Y} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [RiemannSurface S] {ι : S → Y} {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ}
  {q : ℕ} {N : ℤ} {ε b' b η : ℝ} {L' L : ℤ → ℝ → ℝ} {v' v : ℝ × ℝ} {γ' γ : Circle → S}
  {d r : ℤ} {l₁ h₁ l₂ h₂ : ℝ} {Hb : Fin (t + 1) → ℝ → ℝ} {M : Fin (t + 1) → ℝ × ℝ → ℝ}
  {R' R : ℝ × ℝ → ℝ} {Hw' Hw : ℝ → ℝ}

namespace IsStepSystem

variable (D : IsStepSystem T φT ι F a₀ δ₀ σ q N ε b' b η L' L v' v γ' γ d r l₁ h₁ l₂ h₂)
  (hM : F.IsBandLifts Hb M)
  (hHw' : IsFractionalLift F a₀ δ₀ q N ε b' L' γ' (M F.μ) R' Hw')
  (hHw : IsFractionalLift F a₀ δ₀ q N ε b L γ (M F.μ) R Hw)

include D hM hHw' hHw

omit [RiemannSurface S] in
/-- **The lifts at a common point** of the two curves differ by turns that are `d / q` modulo the
slope. -/
theorem exists_lift_sub {u w : Circle} (he : γ' u = γ w) :
    ∃ (x' x : ℝ) (m : ℤ), u = Circle.exp x' ∧ w = Circle.exp x ∧
      Hw x - Hw' x' = m * (2 * π) ∧ (q : ZMod N.natAbs) * m = d := by
  obtain ⟨i, θ, -, hθ, hlev, hpt⟩ := D.curves_cases he
  have hθ' := (D.zone θ hθ).2.le
  obtain ⟨n', rfl, k', hk'⟩ := D.upper.curve.exists_window_of_eq D.upper.strands D.upper.frame
    D.upper.injective hθ' (he.trans hpt)
  obtain ⟨n, rfl, k, hk⟩ := D.lower.curve.exists_window_of_eq D.lower.strands D.lower.frame
    D.lower.injective hθ' hpt
  -- the strands of the two windows
  have e' : N * n' + k' * q = i + d :=
    (D.pair.meet _ _ θ (by rw [D.upper.strands.add_mul, ← hk'])).1
  have e : i + d = N * n + k * q + d :=
    (D.pair.meet _ _ θ (by rw [hlev, D.lower.strands.add_mul, ← hk])).1
  have hper : ∀ (x : ℝ) (l : ℤ), M F.μ (x + l * (2 * π), θ) = M F.μ (x, θ) + l * (2 * π) :=
    fun x l => by
      simpa [WindingFrame.coreDegree] using
        IsCircleLift.add_int_mul (H := fun s => M F.μ (s, θ))
          (fun s => hM.add_two_pi F.μ s θ) x l
  refine ⟨_, _, k' - k, rfl, rfl, ?_, ?_⟩
  · rw [hHw.window n θ hθ', hHw'.window n' θ hθ']
    have h1 := hper (L (N * n) θ) k
    have h2 := hper (L' (N * n') θ) k'
    rw [← hk] at h1
    rw [← hk'] at h2
    push_cast
    linarith
  · have hN : (N : ZMod N.natAbs) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 Int.natAbs_dvd_self
    have h0 : ((N * n' + k' * q : ℤ) : ZMod N.natAbs) = ((N * n + k * q + d : ℤ) : ZMod N.natAbs) :=
      by rw [e', e]
    push_cast [hN] at h0 ⊢
    linear_combination h0

/-- **Triangles at the generators of the two families shift the label** by `d / q`. -/
theorem surgeryLabel_of_triangle {x y z : SymmetricProductSpace S (t + 1)}
    (hy : y ∈ torus (range ∘ waveFamily F v' γ') ∩ torus (range ∘ waveFamily F v γ))
    (ψ : TriangleClass (torus (range ∘ F.lower)) (torus (range ∘ waveFamily F v' γ'))
      (torus (range ∘ waveFamily F v γ)) x y z) :
    (q : ZMod N.natAbs) * surgeryLabel N.natAbs (waveFamily F v γ)
        (update (fun j s => M j (s, wave v s)) F.μ Hw) z =
      (q : ZMod N.natAbs) * surgeryLabel N.natAbs (waveFamily F v' γ')
        (update (fun j s => M j (s, wave v' s)) F.μ Hw') x + d := by
  have hlifts := fun {b₁ : ℝ} {L₁ : ℤ → ℝ → ℝ} {γ₁ : Circle → S} {R₁ : ℝ × ℝ → ℝ} {H₁ : ℝ → ℝ}
      (u₁ : ℝ × ℝ) (hH : IsFractionalLift F a₀ δ₀ q N ε b₁ L₁ γ₁ (M F.μ) R₁ H₁) (j) =>
    hH.family_lifts (periodic_wave u₁) (Isotopy.contDiff_wave u₁).continuous hM j
  have hdeg : ∀ j, ((update (fun _ => (0 : ℤ)) F.μ N j : ℤ) : ZMod N.natAbs) = 0 := fun j => by
    rcases eq_or_ne j F.μ with rfl | hj
    · rw [update_self, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact Int.natAbs_dvd_self
    · rw [update_of_ne hj, Int.cast_zero]
  have hb := D.isMovePair.isCurveFamily
  have hc := D.isMovePair.isCurveFamily'
  -- the parameters of the vertex on the two families
  obtain ⟨σ, hσ⟩ := (mk_fibres _ _).1
    ((mk_torusParam hy.1).trans (mk_torusParam hy.2).symm)
  have hk : ∀ k, ∃ (x' x : ℝ) (m : ℤ), torusParam (waveFamily F v' γ') y k = Circle.exp x' ∧
      torusParam (waveFamily F v γ) y k = Circle.exp x ∧
      waveFamily F v γ k (Circle.exp x) = waveFamily F v' γ' k (Circle.exp x') ∧
      update (fun j s => M j (s, wave v s)) F.μ Hw k x -
          update (fun j s => M j (s, wave v' s)) F.μ Hw' k x' = m * (2 * π) ∧
      (q : ZMod N.natAbs) * m = if k = F.μ then (d : ZMod N.natAbs) else 0 := by
    intro k
    have he := congrFun hσ k
    simp only [comp_apply] at he
    obtain ⟨hi, hcase⟩ := waveFamily_cases (D.waves.small'.trans (by norm_num))
      (D.waves.small.trans (by norm_num)) D.upper.missesTunnels D.lower.missesTunnels he.symm
    rw [hi] at hcase
    obtain ⟨hne, s, h1, h2, h3⟩ | ⟨hμ, h⟩ := hcase
    · refine ⟨s, s, 0, h1, h2, ?_, ?_, by simp [hne]⟩
      · rw [waveFamily_exp v γ hne, waveFamily_exp v' γ' hne, h3]
      · simp [update_of_ne hne, h3]
    · subst hμ
      obtain ⟨x', x, m, h1, h2, h3, h4⟩ := D.exists_lift_sub hM hHw' hHw h
      refine ⟨x', x, m, h1, h2, ?_, by simpa using h3, by simpa using h4⟩
      rw [waveFamily_self, waveFamily_self, ← h1, ← h2, h]
  choose x' xv m hx' hxv heq hm hqm using hk
  have key := surgeryLabel_eq_add_of_triangleClass (N := N.natAbs) F.isCurveFamily_lower hb hc
    F.map_lower (fun j => (hlifts v' hHw' j).1) (fun j => (hlifts v hHw j).1)
    (fun j => (hlifts v' hHw' j).2) (fun j => (hlifts v hHw j).2) hdeg hdeg
    (by simp only [← hx']; exact mk_torusParam hy.1)
    (by simp only [← hxv]; exact mk_torusParam hy.2) hm ψ
  rw [key, mul_add, Finset.mul_sum]
  simp only [hqm, Finset.sum_ite_eq', Finset.mem_univ, if_true]

end IsStepSystem

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
