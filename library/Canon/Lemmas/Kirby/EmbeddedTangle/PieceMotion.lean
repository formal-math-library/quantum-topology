/-
Motions of space that follow a motion of the parameters of a flat piece of a surface.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.Basic
import Canon.Lemmas.Kirby.EmbeddedTangle.Carried
import Canon.Lemmas.Kirby.EmbeddedTangle.DrawnStack
import Canon.Lemmas.Kirby.EmbeddedTangle.GraphIsotopy
import Canon.Lemmas.Manifold.SupportedFamilyFibre

/-!
# Motions in a flat piece

An isotopy of the parameters of a flat piece of a surface is carried to an isotopy of space, which
keeps the direction `y` near the piece.

## Main results

* `Kirby.exists_isSupportedFamily_piece`: the isotopy of space.
-/

open Set Function Filter Metric Topology Manifold TangleB
open scoped ContDiff

noncomputable section

namespace Kirby

open CubeTangle

/-- **Motions in a flat piece.**  Inside an open set `P` of parameters of a flat piece the isotopy
`θ` is followed by an isotopy of space, which keeps the direction `y` near the piece.  Its support
lies in a given neighbourhood of the image of `P`, away from the rest of `F`. -/
theorem exists_isSupportedFamily_piece {b : ℝ × ℝ → ℝ × ℝ × ℝ} {R P : Set (ℝ × ℝ)}
    (hb : IsFlatPiece b R) (hR : IsCompact R) (hP : IsOpen P) (hPR : P ⊆ R)
    {θ : ℝ → ℝ × ℝ → ℝ × ℝ} (hθ : IsSupportedFamily P θ) {F N : Set (ℝ × ℝ × ℝ)}
    (hF : IsClosed (F \ b '' P)) (hN : IsOpen N) (hPN : MapsTo b P N) :
    ∃ Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, ∃ s > 0, IsSupportedFamily (N ∩ openBox 1 1) Θ ∧
      (∀ q ∈ P, ∀ y, |y| < s → Θ 1 (b q + (0, y, 0)) = b (θ 1 q) + (0, y, 0)) ∧
      ∀ p ∈ F \ b '' P, Θ 1 =ᶠ[𝓝 p] id := by
  obtain ⟨hbs, hbi, hbm, hbd⟩ := hb
  let T : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => b p.2 + (0, p.1, 0)
  have hT : ContDiff ℝ ∞ T := by fun_prop
  have hT0 : ∀ q, T (0, q) = b q := fun q => by simp [T]
  let σ : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
  have hTσ : ∀ p, fderiv ℝ T p = (fderiv ℝ (pieceSlab b) (σ p)).comp σ := fun p =>
    (((contDiff_pieceSlab hbs).differentiable (by simp) (σ p)).hasFDerivAt.comp p
      σ.hasFDerivAt).fderiv
  -- coordinates near the piece
  obtain ⟨Ω, hΩ, hRΩ, hΩi, -, hΩb⟩ := exists_isOpen_embedded hT (isCompact_singleton.prod hR)
    isOpen_univ (by
      rintro ⟨_, q⟩ ⟨rfl, hq⟩ ⟨_, q'⟩ ⟨rfl, hq'⟩ h
      exact congrArg (Prod.mk 0) (hbi hq hq' ((hT0 q).symm.trans (h.trans (hT0 q')))))
    (fun _ _ => mem_univ _) (by
      rintro ⟨_, q⟩ ⟨rfl, hq⟩ h0
      refine (LinearMap.bot_lt_ker_of_det_eq_zero h0).ne'
        ((Submodule.eq_bot_iff _).2 fun v hv => ?_)
      have h1 : fderiv ℝ T (0, q) v = 0 := hv
      rw [hTσ, ContinuousLinearMap.comp_apply] at h1
      have h2 : σ v = 0 := LinearMap.ker_eq_bot'.1 (LinearMap.ker_eq_bot.2
        (((fderiv ℝ (pieceSlab b) (σ (0, q))).toContinuousLinearEquivOfDetNeZero
          (det_fderiv_pieceSlab_ne_zero hbs (hbd q hq))).injective)) _ h1
      simp only [Prod.ext_iff, σ] at h2
      exact Prod.ext h2.2.1 (Prod.ext h2.1 h2.2.2))
  obtain ⟨V₁, R', hV₁, -, h0V₁, hRR', hVR⟩ := generalized_tube_lemma isCompact_singleton hR hΩ hRΩ
  -- the support of the isotopy
  obtain ⟨h1, h2, h3, C, hC, hCP, hid⟩ := id hθ
  have hO : IsOpen (N ∩ openBox 1 1 ∩ (F \ b '' P)ᶜ) :=
    (hN.inter (isOpen_openBox 1 1)).inter hF.isOpen_compl
  obtain ⟨V₂, C', hV₂, hC', h0V₂, hCC', hVC⟩ := generalized_tube_lemma isCompact_singleton hC
    (hO.preimage hT.continuous) (by
      rintro ⟨_, q⟩ ⟨rfl, hq⟩
      rw [mem_preimage, hT0]
      exact ⟨⟨hPN (hCP hq), hbm (hPR (hCP hq))⟩, fun h => h.2 (mem_image_of_mem b (hCP hq))⟩)
  obtain ⟨β, hβ, -, hβ1, D, hD, hDV, hβ0⟩ := exists_contDiff_eq_one_near isCompact_singleton
    (hV₁.inter hV₂) (singleton_subset_iff.2 ⟨h0V₁ rfl, h0V₂ rfl⟩)
  set V := V₁ ∩ V₂
  have hθ' : IsSupportedFamily (C' ∩ P) θ := ⟨h1, h2, h3, C, hC, subset_inter hCC' hCP, hid⟩
  have hΨ := hθ'.fibre_snd hβ hD hDV hβ0
  have hG : IsOpen (V ×ˢ (C' ∩ P)) := (hV₁.inter hV₂).prod (hC'.inter hP)
  have hGΩ : V ×ˢ (C' ∩ P) ⊆ Ω := fun p hp => hVR ⟨hp.1.1, hRR' (hPR hp.2.2)⟩
  have hGO : T '' (V ×ˢ (C' ∩ P)) ⊆ N ∩ openBox 1 1 ∩ (F \ b '' P)ᶜ :=
    image_subset_iff.2 fun p hp => hVC ⟨hp.1.2, hp.2.1⟩
  obtain ⟨Θ, hΘ, hΘT⟩ := hΨ.exists_conj hG hT.contDiffOn (hΩi.mono hGΩ) fun p hp => hΩb p (hGΩ hp)
  obtain ⟨s, hs, hsV⟩ := Metric.eventually_nhds_iff.1 ((nhdsSet_singleton (x := (0 : ℝ)) ▸ hβ1 :
    ∀ᶠ y in 𝓝 (0 : ℝ), β y = 1).and ((hV₁.inter hV₂).mem_nhds ⟨h0V₁ rfl, h0V₂ rfl⟩))
  refine ⟨Θ, s, hs, hΘ.mono (hGO.trans inter_subset_left), fun q hq y hy => ?_, fun p hp => ?_⟩
  · obtain ⟨hy1, hyV⟩ := hsV (by rwa [dist_zero_right, Real.norm_eq_abs] : dist y 0 < s)
    by_cases hqC : q ∈ C'
    · exact (hΘT 1 (y, q) ⟨hyV, hqC, hq⟩).trans (by simp [T, hy1])
    · rw [hid 1 q fun h => hqC (hCC' h)]
      refine hΘ.eq_of_notMem 1 fun ⟨p, hp, e⟩ => hqC ?_
      have h4 : p = (y, q) := hΩi (hGΩ hp) (hVR ⟨hyV.1, hRR' (hPR hq)⟩) e
      exact (h4 ▸ hp).2.1
  · exact hΘ.eventually_eq 1 fun h => (hGO h).2 hp

end Kirby

end
