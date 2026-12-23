/-
Narrowing the bands of a relative framed link.
-/
import Canon.Lemmas.FurtherNotions.TransverseEnds.Reparam
import Canon.Lemmas.Skein.Relative.IsoNarrow

/-!
# Narrowing the bands of a relative framed link

The bands of a relative framed link which is transverse to the boundary are made narrower away from
their ends.  The narrow bands lie in the given ones, so they are transverse to the boundary as well,
and the narrow link is isotopic to the given one.

## Main results

* `Skein.IsRelBandSystem.relBandIsotopic_narrowSet`: narrowing is an isotopy.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein

open KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {N : Set W} {k n m : ℕ} {ξ : Fin k → ℝ → W}
  {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} {c : ℝ} {w : ℝ → ℝ}

/-- Narrowed bands of a relative framed link are the bands of a relative framed link. -/
theorem IsRelBandSystem.narrow (h : IsRelBandSystem I N ξ b a) (ht : IsTaper c w) :
    IsRelBandSystem I N ξ (thinBand c b) (narrowArc (fun _ => w) a) := by
  obtain ⟨⟨δ, hδ, hp⟩, htr⟩ := h
  have hp' := hp.narrow_of_isTaper ht
  exact ⟨⟨δ, hδ, hp'⟩, htr.of_inter_subset hp hp' isOpen_univ rfl (fun _ _ _ => mem_univ _)
    (inter_subset_left.trans (narrowSet_subset ht))⟩

/-- **Narrowing is an isotopy.** -/
theorem IsRelBandSystem.relBandIsotopic_narrowSet (h : IsRelBandSystem I N ξ b a)
    (ht : IsTaper c w) : RelBandIsotopic I N ξ (bandSet b ∪ arcSet a) (narrowSet c w b a) := by
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = Real.smoothTransition := ⟨_, rfl⟩
  have hφd : ContDiff ℝ ∞ φ := hφ ▸ Real.smoothTransition.contDiff
  have hφI : ∀ u, φ u ∈ Icc (0 : ℝ) 1 := fun u => by
    rw [hφ]
    exact ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hu : ∀ u, IsTaper ((1 - φ u) * 1 + φ u * c) fun s => (1 - φ u) * 1 + φ u * w s := fun u =>
    isTaper_one.convex ht (hφI u)
  have hp := h.1.choose_spec.2
  refine ⟨n, m, fun u => thinBand ((1 - φ u) * 1 + φ u * c) b,
    fun u => narrowArc (fun _ s => (1 - φ u) * 1 + φ u * w s) a,
    contMDiff_thinBand (b := fun _ => b) (τ := id) (fun i => (hp.1.1 i).comp contDiff_snd.contMDiff)
      contDiff_id (((contDiff_const.sub hφd).mul contDiff_const).add (hφd.mul contDiff_const)),
    contMDiffOn_narrowArc (a := fun _ => a) (τ := id)
      (Wd := fun q => (1 - φ q.1) * 1 + φ q.1 * w q.2)
      (fun j => (hp.2.2.1 j).comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2) contDiff_id
      (((contDiff_const.sub (hφd.comp contDiff_fst)).mul contDiff_const).add
        ((hφd.comp contDiff_fst).mul (ht.contDiff.comp contDiff_snd)))
      fun u s hs => ?_, fun u _ => h.narrow (hu u), ?_, ?_⟩
  · rw [abs_of_pos ((hu u).width_pos s hs)]
    exact (hu u).width_le_one s hs
  · simp [hφ, thinBand_one, narrowArc_one]
  · simp [hφ, narrowSet]

end Skein
