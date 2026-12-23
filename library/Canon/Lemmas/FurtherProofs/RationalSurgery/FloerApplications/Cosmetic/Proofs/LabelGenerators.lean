/-
Generators of a surgery diagram that differ by one strand.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.WindingLevels
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.FractionalLarge

/-!
# Generators on neighbouring strands

Over a generator of the knot's diagram, whose point on the meridian is at the level `x`, every
crossing of a strand with the level gives a generator of the surgery, and `q` times its label
falls by one from a strand to the next.

## Main results

* `FarFloer.Cosmetic.exists_strand_generators`: the generators and their labels.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FloerAnalysis.Surgery FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Diag
  HeegaardFloer KnotFloer KnotFloer.SurgeryFormula
  FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

noncomputable section

namespace FurtherProofs.RationalSurgery.FarFloer.Cosmetic

open FurtherProofs.RationalSurgery

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {t : ℕ} {T : Knot.Tube K} {φT : Fin t → E3 → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] {ι : S → Y} {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ}
  {σ : ℝ × ℝ → ℝ} {q : ℕ} {N : ℤ} {ε b η : ℝ} {L : ℤ → ℝ → ℝ} {γ : Circle → S} {h : ℝ → ℝ}
  {Hb : Fin (t + 1) → ℝ → ℝ} {M : Fin (t + 1) → ℝ × ℝ → ℝ} {R : ℝ × ℝ → ℝ} {Hw : ℝ → ℝ}

omit [RiemannSurface S] in
/-- **The generators over one generator of the knot's diagram**, one for each crossing of a
strand with its level on the meridian, and their labels. -/
theorem exists_strand_generators (D : IsFractionalSystem T φT ι F a₀ δ₀ σ q N ε b η L γ)
    (hhp : Periodic h (2 * π)) (hM : F.IsBandLifts Hb M)
    (hHw : IsFractionalLift F a₀ δ₀ q N ε b L γ (M F.μ) R Hw) (hh1 : ∀ s, |h s| < 1)
    {ρ : Fin (t + 1) → Circle} (hρ : IsCrossingTuple (range ∘ F.lower) F.core ρ) :
    ∃ (p : Equiv.Perm (Fin (t + 1))) (τ : Fin (t + 1) → Circle) (c : ZMod N.natAbs),
      coreLevel F.s₀ (ρ F.μ) ∈ F.level F.μ (p F.μ) ∧
      ∀ (j : ℤ) (θ : ℝ), |θ| < 3 / 4 → L j θ = coreLevel F.s₀ (ρ F.μ) →
        IsCrossingTuple (range ∘ F.lower) (update (fun k => graphCircle (F.band k) h) F.μ γ)
            (update τ F.μ (strandParam a₀ δ₀ q N j θ)) ∧
          (∀ k, update (fun k => graphCircle (F.band k) h) F.μ γ k
            (update τ F.μ (strandParam a₀ δ₀ q N j θ) k) ∈ range (F.lower (p k))) ∧
          (q : ZMod N.natAbs) * ∑ k, turnLabel N.natAbs
            (update (fun k s => M k (s, h s)) F.μ Hw k)
            (update τ F.μ (strandParam a₀ δ₀ q N j θ) k) = c - j := by
  obtain ⟨p, hp⟩ := hρ
  set x := coreLevel F.s₀ (ρ F.μ)
  have hx : x ∈ F.level F.μ (p F.μ) := by
    have hp' := hp F.μ
    rw [← exp_coreLevel F.s₀ (ρ F.μ), F.core_exp] at hp'
    exact ((F.isRadial F.μ).mem_iff (p F.μ) (x, 0) (by simp)).1 hp'
  refine ⟨p, ρ, (q : ZMod N.natAbs) * turns (fun s => M F.μ (s, 0)) x +
    (q : ZMod N.natAbs) * ∑ k ∈ Finset.univ.erase F.μ, turnLabel N.natAbs
      (update (fun k s => M k (s, h s)) F.μ Hw k) (ρ k), hx, fun j θ hθ he => ?_⟩
  have hmem : ∀ k, update (fun k => graphCircle (F.band k) h) F.μ γ k
      (update ρ F.μ (strandParam a₀ δ₀ q N j θ) k) ∈ range (F.lower (p k)) := fun k => by
    rcases eq_or_ne k F.μ with rfl | hk
    · rw [update_self, update_self, D.apply_strandParam j hθ.le, he]
      exact ((F.isRadial F.μ).mem_iff _ (x, θ) (hθ.trans (by norm_num))).2 hx
    · obtain ⟨s, hs⟩ := Circle.exp_surjective (ρ k)
      have hk' := hp k
      rw [← hs, F.core_exp, comp_apply, (F.isRadial k).mem_iff (p k) (s, 0) (by simp)] at hk'
      rw [update_of_ne hk, update_of_ne hk, ← hs, graphCircle,
        Manifold.circleDescent_exp ((F.isBand k).periodic_graph hhp)]
      exact ((F.isRadial k).mem_iff (p k) (s, h s) (hh1 s)).2 hk'
  refine ⟨⟨p, hmem⟩, hmem, ?_⟩
  have hμ := D.turnLabel_strandParam_natAbs (hM.continuous F.μ) (hM.exp_eq F.μ)
    (fun s u => by simp [hM.add_two_pi, WindingFrame.coreDegree]) hHw hx hθ.le he
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ F.μ), update_self, update_self, mul_add, hμ,
    Finset.sum_congr rfl fun k hk => by
      rw [update_of_ne (Finset.ne_of_mem_erase hk) (strandParam a₀ δ₀ q N j θ) ρ]]
  push_cast
  ring

end FurtherProofs.RationalSurgery.FarFloer.Cosmetic

end
