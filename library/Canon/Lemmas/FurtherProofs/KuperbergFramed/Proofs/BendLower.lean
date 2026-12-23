/-
The fan of the lower handlebody after a bend of the Heegaard surface.
-/
import Canon.Lemmas.Manifold.HalfSpaceAffineChart
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.BendPinned
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.BendStretch
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Handle.Attach
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Shrink

/-!
# The fan of the lower handlebody after a bend

A Heegaard surface is bent in a chart in which the framing is constant. On the lower side a handle
is attached, and the framing has a fan up to homotopy there for the old circles and the new one.

## Main results

* `HasLooseFan.bend`: the fan.
-/

open Set Metric Kuperberg Manifold Manifold3.KKT
open Canon.BirthModel (Space flat)
open scoped Manifold ContDiff Topology

namespace FurtherProofs.KuperbergFramed

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {F : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {h h' : M → ℝ} {g : ℕ} {γ : Fin g → Circle → M} {χ : VecThree → M}
  {ψ : OpenPartialHomeomorph M Space} {d : ℝ}

/-- **The fan of the lower handlebody after a bend** in a chart in which the framing is constant. -/
theorem HasLooseFan.bend (hF : HasLooseFan o h (-1) γ χ F) (hb : IsBentSurface h h' ψ)
    (hFψ : ∀ y ∈ closedBall (0 : Space) 60, ∀ v : VecThree,
      F (ψ.symm y) v = mfderiv (𝓡 3) (𝓡 3) ψ.symm y (!₂[v 2, v 0, v 1] : VecThree))
    (hχ : IsSurfaceChart o h χ) (hγc : ∀ j, Continuous (γ j)) (hγ : ∀ v j z, χ v ≠ γ j z)
    (hψχ : ψ.symm '' closedBall 0 64 ⊆ range χ)
    (hdisj : Disjoint (ψ.symm '' closedBall 0 64) (χ '' closedBall 0 1)) (hd : d = 1 ∨ d = -1) :
    HasLooseFan o h' (-1) (Fin.cons (fun z => ψ.symm (bendOval d z)) γ) χ F := by
  obtain ⟨χ', hχ', hχχ, hψχ', hγ', hF'⟩ := hF.exists_bendCut hb.contMDiff hb.regular
    hb.mem_maximalAtlas hb.closedBall_subset hb.sign_eq hFψ hχ hγc hγ hψχ hdisj
  obtain ⟨hFr, δ, hδ, hp⟩ := hF.exists_isSidePinned
  obtain ⟨-, δ', hδ', hp'⟩ := hF'.exists_isSidePinned
  have hball' : ∀ r ≤ 64, ψ.symm '' closedBall (0 : Space) r ⊆ ψ.symm '' closedBall 0 64 :=
    fun r hr => image_mono (closedBall_subset_closedBall hr)
  have hχψ : ∀ v ∈ startBall (-1), χ v ∉ ψ.symm '' closedBall 0 60 := fun v hv h1 =>
    disjoint_left.1 hdisj (hball' 60 (by norm_num) h1) (mem_image_of_mem χ
      (mem_closedBall_zero_iff.2 (norm_le_one_of_mem_startBall (.inr rfl) hv)))
  have hγ0 : ∀ j z, h (γ j z) = 0 := by
    obtain ⟨_, _, _, hΘ⟩ := hF
    exact fun j z => eq_zero_of_isFan (by norm_num) hΘ j z
  have hγψ : ∀ j z, γ j z ∉ ψ.symm '' closedBall 0 60 := fun j z h1 => by
    obtain ⟨v, hv⟩ := hψχ (hball' 60 (by norm_num) h1)
    exact hγ v j z hv
  have hbox : ∀ {q}, q ∈ neckBox → bendMorse.symm q ∈ closedBall (0 : Space) 60 := fun hq =>
    mem_closedBall_zero_iff.2 (by linarith [(bendMorse_symm_spec hq).2.2])
  have hsub : (ψ.trans bendMorse).symm '' neckBox ⊆ ψ.symm '' closedBall 0 60 := by
    rintro _ ⟨q, hq, rfl⟩
    exact mem_image_of_mem ψ.symm (hbox hq)
  have hcut : ContDiff ℝ ∞ (bendCut 1) := contDiff_bendCut.comp (contDiff_const.prodMk contDiff_id)
  have hcut' : ∀ y : Space, 47 ≤ ‖y‖ → bendCut 1 y = flat 1 (-1) y := fun y hy => by
    rw [bendCut, cutoff_eq_zero_of_le_norm (by linarith), zero_mul, mul_zero, add_zero]
  have hmix : ∀ {y : Space}, ‖y‖ ≤ 128 →
      SignType.sign (bendMix ψ (bendCut 1) h (ψ.symm y)) = SignType.sign (bendCut 1 y) := fun hy =>
    sign_bendMix hb.closedBall_subset hb.sign_eq hcut' hy
  have hpos : ∀ x : ℝ, SignType.sign (3 / 2 * x) = SignType.sign x := fun x => by
    rw [sign_mul, sign_pos (by norm_num), one_mul]
  have hφ : IsNeckChart (bendMix ψ (bendCut 1) h) h' (ψ.trans bendMorse) := by
    refine ⟨trans_mem_maximalAtlas_of_mem_groupoid hb.mem_maximalAtlas
      bendMorse_mem_contDiffGroupoid, fun q hq => ?_, fun q hq => ?_, fun q hq => ?_,
      fun p hp => ?_⟩
    · rw [OpenPartialHomeomorph.trans_target]
      exact ⟨(bendMorse_symm_spec hq).1, hb.closedBall_subset
        (closedBall_subset_closedBall (by norm_num) (hbox hq))⟩
    · obtain ⟨h1, h2, h3⟩ := bendMorse_symm_spec hq
      have h4 := neckCut_eq_bendCut (y := bendMorse.symm q) (by linarith) h2.le
      rw [bendMorse.right_inv h1] at h4
      rw [h4, hpos]
      exact hmix (y := bendMorse.symm q) (by linarith)
    · obtain ⟨h1, h2, h3⟩ := bendMorse_symm_spec hq
      have h5 := neck_eq_height (y := bendMorse.symm q) (by linarith) (by linarith)
      rw [bendMorse.right_inv h1] at h5
      rw [h5, hpos]
      exact hb.sign_bent (bendMorse.symm q) (mem_closedBall_zero_iff.2 (by linarith))
    · by_cases h1 : p ∈ ψ.symm '' closedBall 0 60
      · obtain ⟨y, hy, rfl⟩ := h1
        have hy1 : ‖y‖ ≤ 128 := (mem_closedBall_zero_iff.1 hy).trans (by norm_num)
        rw [hmix hy1, hb.sign_bent y (mem_closedBall_zero_iff.2 hy1)]
        exact sign_height_eq_sign_bendCut fun ⟨q, hq, e⟩ => hp ⟨q, hq, congrArg ψ.symm e⟩
      · rw [bendMix_of_notMem h1, hb.sign_eq_sign h1]
  have h1 := ((hF'.of_isSideHomotopic (isSideHomotopic_bendFrame hFr hδ' hp' hb.closedBall_subset
    hχψ)).congr_chart (.inr rfl) hχχ).attach (φ := ψ.trans bendMorse) (h' := h') (d := d)
      (contMDiff_bendMix hb.mem_maximalAtlas hb.closedBall_subset hcut hb.contMDiff)
      (fun p => mfderiv_bendMix_ne_zero hb.mem_maximalAtlas hb.closedBall_subset hb.sign_eq hcut
        hcut' (fun y _ h0 h1 => fderiv_bendCut_ne_zero h0 (by rw [h1]; rfl) (by rw [h1]; rfl))
        hb.contMDiff hb.regular) hb.contMDiff_bent hb.regular_bent hχ' hγc hγ' hφ
      (fun q hq => bendFrame_apply hb.mem_maximalAtlas hb.closedBall_subset hFψ hq)
      (hsub.trans ((hball' 60 (by norm_num)).trans hψχ')) ?_ hd
  · exact (h1.congr_chart (.inr rfl) (hχχ.mono fun v => Eq.symm)).of_isSideHomotopic
      (isSideHomotopic_bendFrame hFr (lt_min hδ Real.pi_pos) (hp.bend hb hFψ (fun j => hγ0 j 1)
        (fun j => hγψ j 1) hd) hb.closedBall_subset hχψ).symm
  · rw [image_congr fun v hv => hχχ.self_of_nhdsSet v hv]
    exact hdisj.mono_left (hsub.trans (hball' 60 (by norm_num)))

end FurtherProofs.KuperbergFramed
