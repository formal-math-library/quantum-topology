/-
The strands of the second curve of a twisted system as upright strands of the band of the meridian.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.FractionalCrossings
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.ProductBands
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedFamilies

/-!
# Upright strands of a twisted system

Where the strands of a fractional system are constant their curve runs straight across the band of
the meridian, and it is all of its family there.  For the second curve of a twisted system this is
the middle of the band, where the strands lie in one cluster next to the radius opposite to that
of the longitude, at the offsets `strandOffset` modulo periods.

## Main definitions

* `KnotFloer.SurgeryFormula.strandOffset`: the offset of a strand in the cluster.

## Main results

* `KnotFloer.SurgeryFormula.IsFractionalSystem.isUprightStrand`.
* `KnotFloer.SurgeryFormula.twistLevel_offset`: the levels in the middle.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.isUprightStrand`.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery HeegaardFloer

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

/-- The offset of the strand `j` of the second curve at the base `x` from the radius opposite to
that at `s₀`. -/
def strandOffset (q : ℕ) (ε x s₀ : ℝ) (j : ℤ) : ℝ :=
  x - s₀ + ε * (j % q : ℤ)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {t : ℕ} {T : Knot.Tube K} {φT : Fin t → E3 → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] {ι : S → Y} {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ}
  {σ : ℝ × ℝ → ℝ}

variable {q : ℕ} {N : ℤ} {ε b η : ℝ} {L : ℤ → ℝ → ℝ} {γ : Circle → S}

section Fractional

/-- **Constant strands are upright.**  Where the strands are constant and at least `w` apart each
is an upright strand of the family in the band of the meridian. -/
theorem IsFractionalSystem.isUprightStrand
    (D : IsFractionalSystem T φT ι F a₀ δ₀ σ q N ε b η L γ) {r w : ℝ} (hr : 0 < r) (hr' : r ≤ 3 / 4)
    (hw : 0 < w) (hflat : ∀ j θ, |θ| < r → L j θ = L j 0)
    (hsep : ∀ i j, i ≠ j → w ≤ |L i 0 - L j 0|) (j : ℤ) :
    IsUprightStrand (F.band F.μ) (fractionalFamily F γ) F.μ (L j 0) w r where
  width_pos := hw
  height_pos := hr
  mem t ht := by
    have ht' : |t| < r := abs_lt.2 ht
    refine ⟨strandParam a₀ δ₀ q N j t, ?_⟩
    rw [fractionalFamily_self, D.apply_strandParam j (ht'.le.trans hr'), hflat j t ht']
  only p hp hp' hmem := by
    have hp3 : |p.2| ≤ 3 / 4 := hp'.le.trans hr'
    obtain ⟨i, u, hu⟩ := mem_iUnion.1 hmem
    rcases eq_or_ne i F.μ with rfl | hi
    · rw [fractionalFamily_self] at hu
      obtain ⟨l, hl⟩ := (D.curve.band_mem_middle_iff D.strands D.frame D.injective (s := p.1)
        (θ := p.2) hp3).1 ⟨u, hu⟩
      rw [hflat l p.2 hp'] at hl
      by_contra hne
      exact absurd (hsep l j fun e => hne (e ▸ hl)) (not_le.2 (hl ▸ hp))
    · obtain ⟨s, rfl⟩ := Circle.exp_surjective u
      rw [fractionalFamily_exp γ hi] at hu
      exact absurd (F.band_disjoint i F.μ _ p ((translateHeight_spec.2.2 s).trans_lt (by norm_num))
        (hp3.trans_lt (by norm_num)) hu) hi
  velocity t ht u hu := by
    have hq : (q : ℝ) ≠ 0 := by exact_mod_cast D.strands.pos.ne'
    have hδ := D.frame.pos
    have ht' : |t| < r := abs_lt.2 ht
    rw [fractionalFamily_self] at hu
    have hu' : u = strandParam a₀ δ₀ q N j t := D.curve.isSmoothEmbedding.isEmbedding.injective
      (by rw [hu, D.apply_strandParam j (ht'.le.trans hr'), hflat j t ht'])
    refine ⟨fun φ => (L j 0, t - q * φ / δ₀), -(q : ℝ) / δ₀, div_ne_zero (neg_ne_zero.2 hq) hδ.ne',
      ?_, by simp, ?_⟩
    · refine (hasDerivAt_const (0 : ℝ) (L j 0)).prodMk ?_
      exact ((((hasDerivAt_id (0 : ℝ)).const_mul (q : ℝ)).div_const δ₀).const_sub t).congr_deriv
        (by ring)
    · have hev : ∀ᶠ φ in 𝓝 (0 : ℝ), |t - q * φ / δ₀| < r :=
        (continuous_const.sub ((continuous_const.mul continuous_id).div_const δ₀)).abs.continuousAt
          |>.preimage_mem_nhds (Iio_mem_nhds (by simpa using ht'))
      filter_upwards [hev] with φ hφ
      rw [fractionalFamily_self, hu', comp_apply, ← hflat j _ hφ,
        ← D.apply_strandParam j (hφ.le.trans hr'), strandParam, strandParam, ← Circle.exp_add]
      congr 1
      field_simp
      ring_nf

end Fractional

variable {n : ℤ} {m a : ℕ} {c φ : ℝ} {δ : Circle → S}

/-- **The levels of the middle** are the offsets from the opposite radius, modulo periods. -/
theorem twistLevel_offset (x s₀ : ℝ) (j : ℤ) {θ : ℝ} (hθ : |θ| ≤ 1 / 4) :
    twistLevel q n m a ε x j θ =
      s₀ + π + strandOffset q ε x s₀ j + ((j / q - a - 1 : ℤ) : ℝ) * (2 * π) := by
  rw [twistLevel_middle (abs_le.1 hθ), strandOffset, slotLevel]
  push_cast
  ring

namespace IsTwistedSystem

variable (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ)

include D

/-- The offsets lie in the cluster. -/
theorem strandOffset_mem (j : ℤ) :
    0 < strandOffset q ε (b + c) F.s₀ j ∧
      strandOffset q ε (b + c) F.s₀ j < b + ε * q - F.s₀ := by
  have hq : 0 < q := D.second.strands.pos
  have h0 : (0 : ℝ) ≤ (j % q : ℤ) := by exact_mod_cast Int.emod_nonneg j (by omega)
  have h1 : ((j % q : ℤ) : ℝ) < q := by
    exact_mod_cast Int.emod_lt_of_pos j (by exact_mod_cast hq)
  have h2 := D.radius_lt
  have h3 := D.neg
  constructor <;> simp only [strandOffset] <;> nlinarith [D.width_pos]

/-- **The strands of the second curve are upright in the middle of the band.** -/
theorem isUprightStrand (j : ℤ) :
    IsUprightStrand (F.band F.μ) (fractionalFamily F δ) F.μ
      (twistLevel q n m a ε (b + c) j 0) ε (1 / 4) := by
  have h0 : |(0 : ℝ)| ≤ 1 / 4 := by norm_num
  refine D.second.isUprightStrand (by norm_num) (by norm_num) D.width_pos
    (fun l θ hθ => by rw [twistLevel_middle (abs_le.1 hθ.le), twistLevel_middle (abs_le.1 h0)])
    (fun i l hil => ?_) j
  rw [twistLevel_middle (abs_le.1 h0), twistLevel_middle (abs_le.1 h0)]
  rcases lt_or_gt_of_ne hil with h | h
  · have := slotLevel_add_le D.second.strands.pos D.width_pos D.width_le h
    rw [abs_of_nonpos (by linarith [D.width_pos])]
    linarith
  · have := slotLevel_add_le D.second.strands.pos D.width_pos D.width_le h
    rw [abs_of_nonneg (by linarith [D.width_pos])]
    linarith

end IsTwistedSystem

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
