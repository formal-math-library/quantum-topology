/-
The discs between a family of a fractional curve and a family that leaves a horizontal line free.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.WindingRadius
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.CircleWindows
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.ProductEnds

/-!
# Flat discs at the meridian

Let a horizontal line in the middle of the band of the meridian miss a family, and let a fractional
curve be given waves over the cores of the tunnels.  The line meets each residue of the curve once
a period, so a disc of the two families passes no window on it.  If the two families meet on the
curve only at one height for each residue, below the line, both ends then take the same point
there and the domain does not jump across the curve.  This holds for the cores, which meet the
curve only at the height zero, and for a periodic height when the middles of the strands are a
cluster.

## Main results

* `KnotFloer.SurgeryFormula.IsFractionalSystem.hasFlatDiscs_waveFamily`: the discs are flat.
* `KnotFloer.SurgeryFormula.IsFractionalSystem.hasFlatDiscs_core`: the discs to the cores are flat.
* `KnotFloer.SurgeryFormula.IsFractionalSystem.hasFlatDiscs`: those to a family below a line.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3 Manifold3.TunnelFilling
  FloerAnalysis FloerAnalysis.Surgery FurtherProofs.RationalSurgery.FloerAnalysis.Surgery
open FloerAnalysis.Degeneration (Gen)
open FloerAnalysis.Isotopy (wave abs_wave_le)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {t : ℕ} {T : Knot.Tube K} {φT : Fin t → E3 → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] {ι : S → Y} {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ}
  {σ : ℝ × ℝ → ℝ} {q : ℕ} {N : ℤ} {ε b η : ℝ} {L : ℤ → ℝ → ℝ} {γ : Circle → S} {a : ℕ}
  {C : Fin (t + 1) → Circle → S} {θ₁ : ℝ}

namespace IsFractionalSystem

variable [Nonempty S] (D : IsFractionalSystem T φT ι F a₀ δ₀ σ q N ε b η L γ)

include D

section Line

variable (hC : IsCurveFamily C) (hθ₁ : |θ₁| ≤ 1 / 4)
  (hline : ∀ r, F.band F.μ (r, θ₁) ∉ circleSet C)

include hC hθ₁ hline

/-- **The discs are flat** if the families meet on the curve only at the height of the residue of
the strand. -/
theorem hasFlatDiscs_waveFamily {v : ℝ × ℝ} (hv : |v.1| + |v.2| ≤ 1 / 4) {H : ℤ → ℝ}
    (hH : ∀ j l : ℤ, H (j + l * q) = H j)
    (hmeet : ∀ y, γ (Circle.exp y) ∈ circleSet C → ∃ j, H j ∈ Icc (-(1 / 4)) θ₁ ∧
      Circle.exp y = strandParam a₀ δ₀ q N j (H j))
    (z₀ : Gen (waveFamily F v γ) C) : HasFlatDiscs F (waveFamily F v γ) C z₀ := by
  have hA := isCurveFamily_waveFamily (hv.trans (by norm_num)) D.curve.isSmoothEmbedding
    D.missesTunnels
  intro z φ g hg
  obtain ⟨s, s', -, -, hs, hs', -, -, hja, -⟩ :=
    exists_boundary_jumps hA hC hg
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast D.strands.pos.ne'
  have hπ := Real.pi_pos
  have hend : ∀ {x : Gen (waveFamily F v γ) C} {p : Fin (t + 1) → ℝ},
      SymmetricProductSpace.mk (fun k => waveFamily F v γ k (Circle.exp (p k))) = x.1 →
      γ (Circle.exp (p F.μ)) ∈ circleSet C ∧
        γ (Circle.exp (p F.μ)) ∈ SymmetricProductSpace.points x.1 := by
    intro x p hp
    obtain ⟨c, hc, hcx⟩ := x.2.2
    have hm : γ (Circle.exp (p F.μ)) ∈ SymmetricProductSpace.points x.1 := by
      rw [← hp]
      exact SymmetricProductSpace.mem_points_mk.2
        ⟨F.μ, congrFun (waveFamily_self v γ) _⟩
    refine ⟨?_, hm⟩
    rw [← hcx] at hm
    obtain ⟨k, hk⟩ := SymmetricProductSpace.mem_points_mk.1 hm
    exact mem_iUnion.2 ⟨k, hk ▸ hc k⟩
  obtain ⟨hm, hp⟩ := hend hs
  obtain ⟨hm', hp'⟩ := hend hs'
  obtain ⟨j, hθ, he⟩ := hmeet _ hm
  obtain ⟨j', hθ', he'⟩ := hmeet _ hm'
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 he
  obtain ⟨k', hk'⟩ := Circle.exp_eq_exp.1 he'
  -- the windows of the ends
  have hwin : ∀ {y θ : ℝ} {w k : ℤ}, θ ∈ Icc (-(1 / 4)) θ₁ →
      y = (a₀ + w * (2 * π) - δ₀ * θ) / q + k * (2 * π) →
      ⌊((q : ℝ) * y - (a₀ - δ₀ * θ₁)) / (2 * π)⌋ = w + k * q := fun {y θ w k} hθ e => by
    have hlo : 0 ≤ δ₀ * (θ₁ - θ) := mul_nonneg D.frame.pos.le (by linarith [hθ.2])
    have hhi : δ₀ * (θ₁ - θ) < 2 * π := by
      nlinarith [D.frame.pos, D.frame.le_one, Real.pi_gt_three, hθ.1, (abs_le.1 hθ₁).2]
    rw [e, Int.floor_eq_iff, le_div_iff₀ Real.two_pi_pos, div_lt_iff₀ Real.two_pi_pos]
    field_simp
    push_cast
    constructor <;> nlinarith
  have hzero := D.crossCount_eq_zero_of_circle hA (waveFamily_self v γ)
    (fun j hj u r e => by
      obtain ⟨p, rfl⟩ := Circle.exp_surjective u
      rw [waveFamily_exp v γ hj] at e
      exact hj (F.band_disjoint j F.μ _ _ ((abs_wave_le v p).trans_lt (hv.trans_lt (by norm_num)))
        (hθ₁.trans_lt (by norm_num)) e))
    hC (hθ₁.trans_lt (by norm_num)) hline
    (eq_of_domain_component hA hC hg) (s₁ := s F.μ) (s₂ := s' F.μ)
    fun y hy => by
      simpa only [waveFamily_self] using
        hja F.μ y (by simpa only [waveFamily_self] using hy)
  rw [crossCount, hwin hθ hk, hwin hθ' hk', sub_eq_zero] at hzero
  -- so the strands and the heights are equal
  have hj : j' = j + (strandTurns q N j' - strandTurns q N j + N * (k - k')) * q := by
    linear_combination strandWindow_spec D.strands.coprime j -
      strandWindow_spec D.strands.coprime j' + N * hzero
  have hθe : H j' = H j := by rw [hj, hH]
  have hys : s' F.μ = s F.μ := by
    have hzR : (strandWindow q N j' : ℝ) + k' * q = strandWindow q N j + k * q := by
      exact_mod_cast hzero
    rw [hk, hk', hθe]
    field_simp
    linear_combination (2 * π) * hzR
  refine ⟨fun y hy => ?_, γ (Circle.exp (s F.μ)), ⟨_, congrFun (waveFamily_self v γ) _⟩,
    hp, hys ▸ hp'⟩
  have := hja F.μ y hy
  rwa [hys, crossCount_self] at this

end Line

/-- **The discs are flat** if the middles of the strands are a cluster and the families meet on
the curve only where strands cross a periodic height below the line. -/
theorem hasFlatDiscs (hmid : IsMiddleCluster F q a ε b L) (hC : IsCurveFamily C)
    (hθ₁ : |θ₁| ≤ 1 / 4) (hline : ∀ r, F.band F.μ (r, θ₁) ∉ circleSet C) {h : ℝ → ℝ}
    (hper : Periodic h (2 * π))
    (hmeet : ∀ y, γ (Circle.exp y) ∈ circleSet C → ∃ j θ, θ ∈ Icc (-(1 / 4)) θ₁ ∧
      Circle.exp y = strandParam a₀ δ₀ q N j θ ∧ θ = h (L j θ))
    (z₀ : Gen (fractionalFamily F γ) C) : HasFlatDiscs F (fractionalFamily F γ) C z₀ := by
  revert z₀
  rw [← waveFamily_translate γ]
  refine D.hasFlatDiscs_waveFamily hC hθ₁ hline (by norm_num)
    (H := fun j => h (b + slotLevel q ε j - π * (2 * a + 1))) (fun j l => ?_) fun y hy => ?_
  · rw [slotLevel_add_mul D.strands.pos,
      show b + (slotLevel q ε j + l * (2 * π)) - π * (2 * a + 1) =
        b + slotLevel q ε j - π * (2 * a + 1) + l * (2 * π) by ring]
    exact hper.int_mul l _
  · obtain ⟨j, θ, hθ, he, hh⟩ := hmeet y hy
    have e : h (b + slotLevel q ε j - π * (2 * a + 1)) = θ := by
      rw [← hmid.middle j θ (abs_le.2 ⟨hθ.1, hθ.2.trans (abs_le.1 hθ₁).2⟩), ← hh]
    exact ⟨j, e.symm ▸ hθ, e.symm ▸ he⟩

/-- **The discs of the family and the cores are flat**: they meet on the curve at the height
zero only. -/
theorem hasFlatDiscs_core {v : ℝ × ℝ} (hv : |v.1| + |v.2| ≤ 1 / 4)
    (z₀ : Gen (waveFamily F v γ) F.core) : HasFlatDiscs F (waveFamily F v γ) F.core z₀ := by
  refine D.hasFlatDiscs_waveFamily F.isCurveFamily_core (θ₁ := 1 / 8) (by norm_num)
    (fun r => F.band_notMem_core (by norm_num) (by norm_num)) hv (H := fun _ => 0) (fun _ _ => rfl)
    (fun y hy => ?_) z₀
  obtain ⟨j, u, hu⟩ := mem_iUnion.1 hy
  obtain ⟨s, rfl⟩ := Circle.exp_surjective u
  rw [F.core_exp] at hu
  rcases eq_or_ne j F.μ with rfl | hj
  · obtain ⟨l, hl⟩ := (D.curve.band_mem_middle_iff D.strands D.frame D.injective (θ := 0)
      (by norm_num)).1 ⟨_, hu.symm⟩
    refine ⟨l, ⟨by norm_num, by norm_num⟩, D.curve.isSmoothEmbedding.isEmbedding.injective ?_⟩
    rw [D.apply_strandParam l (by norm_num), ← hl, hu]
  · exact absurd hu (D.missesTunnels j hj (s, 0) (by norm_num) _)

end IsFractionalSystem

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
