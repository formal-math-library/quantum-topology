/-
Pushes along the fibres of bands that depend smoothly on a parameter.
-/
import Canon.Lemmas.HeegaardFloer.SmallTranslateTriple.BandPush

/-!
# Isotopies by pushes

A smooth family of changes of height of the strip has a smooth family of inverses, and the pushes
along the fibres of disjoint bands by such a family form an isotopy of the surface: they and
their inverses are smooth in the parameter and the point together, and they keep the orientation.

## Main results

* `FloerAnalysis.SmallTranslate.exists_inverse_family`: the inverse changes of height.
* `FloerAnalysis.SmallTranslate.contMDiff_bandPush_prod`: the pushes are smooth jointly.
* `FloerAnalysis.SmallTranslate.exists_pushIsotopy`: the isotopy.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter

noncomputable section

namespace FloerAnalysis.SmallTranslate

open Isotopy (IsBandFamily)

variable {δ : ℝ} {f : ℝ → ℝ × ℝ → ℝ}

/-- The inverses of a smooth family of changes of height form a smooth family. -/
theorem exists_inverse_family (hf : ContDiff ℝ ∞ (uncurry f)) (h : ∀ τ, IsPush δ (f τ)) :
    ∃ g : ℝ → ℝ × ℝ → ℝ, ContDiff ℝ ∞ (uncurry g) ∧ (∀ τ, IsPush δ (g τ)) ∧
      (∀ τ (p : ℝ × ℝ), g τ (p.1, f τ p) = p.2) ∧
      ∀ τ (p : ℝ × ℝ), f τ (p.1, g τ p) = p.2 := by
  choose g hg hgf hfg using fun τ => (h τ).exists_inverse
  refine ⟨g, ?_, hg, hgf, hfg⟩
  set F : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun q => (q.1, q.2.1, f q.1 q.2) with hF
  have hFd : ContDiff ℝ ∞ F :=
    contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk hf)
  have hloc : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ F := by
    intro q
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => hFd.contMDiff y) ?_
    rw [mfderiv_eq_fderiv]
    have hd : HasFDerivAt (uncurry f) (fderiv ℝ (uncurry f) q) q :=
      (hf.differentiable (by simp) q).hasFDerivAt
    set L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
        (fderiv ℝ (uncurry f) q)) with hL
    have hLd : HasFDerivAt F L q :=
      hasFDerivAt_fst.prodMk ((hasFDerivAt_fst.comp q hasFDerivAt_snd).prodMk hd)
    rw [hLd.fderiv]
    have h01 : fderiv ℝ (uncurry f) q (0, 0, 1) = deriv (fun u => f q.1 (q.2.1, u)) q.2.2 :=
      (hd.comp_hasDerivAt_of_eq q.2.2 ((hasDerivAt_const _ q.1).prodMk
        ((hasDerivAt_const _ q.2.1).prodMk (hasDerivAt_id _))) rfl).unique
          ((h q.1).hasDerivAt _ _)
    have hinj : Injective L := by
      refine (injective_iff_map_eq_zero _).2 fun ⟨a, b, c⟩ hab => ?_
      obtain rfl : a = 0 := by simpa [L] using congrArg Prod.fst hab
      obtain rfl : b = 0 := by simpa [L] using congrArg (fun w => w.2.1) hab
      have h2 : c * deriv (fun u => f q.1 (q.2.1, u)) q.2.2 = 0 := by
        rw [← h01, ← smul_eq_mul, ← map_smul]
        simpa [L] using congrArg (fun w => w.2.2) hab
      rw [(mul_eq_zero.1 h2).resolve_right ((h q.1).deriv_pos _ _).ne']
      rfl
    exact ⟨hinj, (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 hinj⟩
  have hbij : Bijective F := bijective_iff_has_inverse.2
    ⟨fun q => (q.1, q.2.1, g q.1 q.2), fun q => by simp [hF, hgf q.1 q.2],
      fun q => by simp [hF, hfg q.1 q.2]⟩
  set Φ := hloc.diffeomorphOfBijective hbij
  have e : ∀ q, (Φ.symm q).2.2 = uncurry g q := fun q => by
    rw [show Φ.symm q = (q.1, q.2.1, g q.1 q.2) from Φ.injective (by
      show Φ (Φ.symm q) = F (q.1, q.2.1, g q.1 q.2)
      rw [Φ.apply_symm_apply]
      simp [hF, hfg q.1 q.2])]
    rfl
  rw [← funext e]
  exact (contDiff_snd.comp contDiff_snd).comp Φ.symm.contMDiff.contDiff

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {n : Type*}
  [Finite n] {G : n → ℝ × ℝ → S} {K : Set S}

/-- Pushes that depend smoothly on a parameter are smooth in the point and the parameter
together. -/
theorem contMDiff_bandPush_prod (hG : IsBandFamily K G) (hf : ContDiff ℝ ∞ (uncurry f))
    (h : ∀ τ, IsPush δ (f τ)) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      fun p : ℝ × S => bandPush G (f p.1) p.2 := by
  rintro ⟨τ, x⟩
  by_cases hx : x ∈ ⋃ i, G i '' (univ ×ˢ Icc (-δ) δ)
  · obtain ⟨i, p, ⟨-, hp⟩, rfl⟩ := mem_iUnion.1 hx
    have hp1 : |p.2| < 1 := (abs_le.2 hp).trans_lt (h τ).lt_one
    have hd := (hG.isBand i).isLocalDiffeomorphAt p hp1
    set V := hd.localInverse.source ∩ hd.localInverse ⁻¹' (univ ×ˢ Ioo (-1 : ℝ) 1)
    have hVo : IsOpen V := hd.contmdiffOn_localInverse.continuousOn.isOpen_inter_preimage
      hd.localInverse_open_source (isOpen_univ.prod isOpen_Ioo)
    have hpV : G i p ∈ V := by
      refine ⟨hd.localInverse_mem_source, ?_⟩
      rw [mem_preimage, show hd.localInverse (G i p) = p from
        hd.localInverse_eqOn_left hd.localInverse_mem_target]
      exact ⟨mem_univ _, abs_lt.1 hp1⟩
    have hF : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun q : ℝ × ℝ × ℝ =>
        (q.2.1, f q.1 q.2) :=
      ((contDiff_fst.comp contDiff_snd).prodMk hf).contMDiff
    have hinv : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
        (fun q : ℝ × S => (q.1, hd.localInverse q.2)) (univ ×ˢ V) :=
      contMDiffOn_fst.prodMk_space
        ((hd.contmdiffOn_localInverse.mono inter_subset_left).comp contMDiffOn_snd
          fun q hq => hq.2)
    refine ((((hG.isBand i).contMDiff.comp hF).comp_contMDiffOn hinv).congr
      fun q hq => ?_).contMDiffAt ((isOpen_univ.prod hVo).mem_nhds ⟨mem_univ _, hpV⟩)
    conv_lhs => rw [← hd.localInverse_right_inv hq.2.1]
    exact bandPush_apply hG (h q.1) i (abs_lt.2 hq.2.2.2)
  · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
    filter_upwards [((isClosed_middles hG).isOpen_compl.preimage continuous_snd).mem_nhds
      (show (τ, x).2 ∈ (⋃ i, G i '' (univ ×ˢ Icc (-δ) δ))ᶜ from hx)] with q hq
    exact bandPush_eq_self hG (h q.1) fun i r hr hrq =>
      hq (mem_iUnion.2 ⟨i, r, ⟨mem_univ _, abs_le.1 hr.le⟩, hrq⟩)

/-- **The isotopy by pushes**: the pushes by a smooth family of changes of height are orientation
preserving diffeomorphisms, smooth with their inverses in the point and the parameter. -/
theorem exists_pushIsotopy (hG : IsBandFamily K G) (hf : ContDiff ℝ ∞ (uncurry f))
    (h : ∀ τ, IsPush δ (f τ)) :
    ∃ F : ℝ → S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S, (∀ τ x, F τ x = bandPush G (f τ) x) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ (fun p : ℝ × S => F p.1 p.2) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ (fun p : ℝ × S => (F p.1).symm p.2) ∧
      ∀ τ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (F τ) x : ℂ →L[ℝ] ℂ).det := by
  obtain ⟨g, hgd, hg, -, hfg⟩ := exists_inverse_family hf h
  choose F hF hFix hdet using fun τ => exists_pushDiffeomorph hG (h τ)
  have heq : ∀ τ x, F τ x = bandPush G (f τ) x := fun τ x => by
    by_cases hx : ∀ i (p : ℝ × ℝ), |p.2| < 1 → G i p ≠ x
    · rw [hFix τ x hx, bandPush_of_notMem hx]
    push Not at hx
    obtain ⟨i, p, hp, rfl⟩ := hx
    rw [hF τ i p hp, bandPush_apply hG (h τ) i hp]
  have hsymm : ∀ τ x, (F τ).symm x = bandPush G (g τ) x := fun τ x => (F τ).injective <| by
    show F τ ((F τ).symm x) = F τ (bandPush G (g τ) x)
    rw [(F τ).apply_symm_apply]
    by_cases hx : ∀ i (p : ℝ × ℝ), |p.2| < 1 → G i p ≠ x
    · rw [bandPush_of_notMem hx, hFix τ x hx]
    push Not at hx
    obtain ⟨i, p, hp, rfl⟩ := hx
    rw [bandPush_apply hG (hg τ) i hp, hF τ i _ ((hg τ).abs_lt_one hp), hfg]
  refine ⟨F, heq, ?_, ?_, hdet⟩
  · simpa only [heq] using contMDiff_bandPush_prod hG hf h
  · simpa only [hsymm] using contMDiff_bandPush_prod hG hgd hg

end FloerAnalysis.SmallTranslate

end
