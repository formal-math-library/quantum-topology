/-
Two product coordinates of one morphism differ by a map of the round shell.
-/
import Canon.Lemmas.FloerLinks.Ball.CoordChange.ShellMap
import Canon.Lemmas.FloerLinks.Ball.CoordChange.PolarChart
import Canon.Lemmas.FloerLinks.BallCoordinates.BottomBoundary

/-!
# Change of product coordinates

Read in the same nested round balls, two product coordinates of a morphism of linked balls are two
diffeomorphisms near the round shell that carry it and its two spheres to themselves, with positive
Jacobian.  The inverse of the first after the second is a map of the shell, and it turns the
first coordinates into the second.

## Main results

* `FloerLinks.Ball.exists_shellMap_of_charts`: the change of coordinates.
-/

open Set Function Metric Filter Manifold FoamCat
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerLinks.Ball

/-- Euclidean four-space. -/
private abbrev E₄ : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere of four-space. -/
private abbrev S₃ : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {X Y : BallLink} {f : BallCobordism X Y} {Θ Θ' : S₃ × ℝ → Y.space}
  {P : UnitBall.Pt ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Y.space} {Q : UnitBall.Pt ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ X.space}
  {K : OpenPartialHomeomorph E₄ E₄}

/-- Product coordinates read in nested round balls send each of the two spheres, and it alone, to
itself. -/
theorem norm_shellCoordinates_iff (hΘ : f.IsAnnulusChart Θ)
    (hPQ : ∀ q, P (UnitBall.half q) = f.embedding (Q q))
    (hKE : ∀ p : S₃, ∀ t ∈ Icc (0 : ℝ) 1,
      K ((1 / 2 + 1 / 2 * t) • (p : E₄)) = UnitBall.val (P.symm (Θ (p, t))))
    {x : E₄} (hx : x ∈ roundShell) :
    (‖K x‖ = 1 ↔ ‖x‖ = 1) ∧ (‖K x‖ = 1 / 2 ↔ ‖x‖ = 1 / 2) := by
  obtain ⟨-, hinj, -, -, htop, hbot, -⟩ := hΘ
  have hxp := shellAt_radialDir (ne_zero_of_mem_roundShell hx)
  have ht := shellLevel_mem_Icc hx
  have hn : ‖x‖ = 1 / 2 + 1 / 2 * shellLevel x := by unfold shellLevel; ring
  generalize LinkedBall.radialDir x = p, shellLevel x = t at hxp ht hn
  have hK : K x = UnitBall.val (P.symm (Θ (p, t))) := by
    conv_lhs => rw [← hxp, shellAt, hKE p t ht]
  rw [hK]
  refine ⟨(nested_norms hPQ _).2.2.symm.trans ?_, (nested_norms hPQ _).2.1.symm.trans ?_⟩
  · rw [← htop.2.2.1]
    constructor
    · rintro ⟨p', hp'⟩
      have h := congrArg Prod.snd
        (hinj ⟨mem_univ _, right_mem_Icc.2 zero_le_one⟩ ⟨mem_univ _, ht⟩ hp')
      simp only at h
      rw [hn, ← h]
      norm_num
    · intro h1
      exact ⟨p, by rw [show t = 1 by linarith]⟩
  · rw [← hbot]
    constructor
    · rintro ⟨⟨p', t'⟩, ⟨-, ht' : t' = 0⟩, hp'⟩
      subst ht'
      have h := congrArg Prod.snd
        (hinj ⟨mem_univ _, left_mem_Icc.2 zero_le_one⟩ ⟨mem_univ _, ht⟩ hp')
      simp only at h
      rw [hn, ← h]
      norm_num
    · intro h1
      exact ⟨(p, t), ⟨mem_univ _, show t = 0 by linarith⟩, rfl⟩

/-- **Change of product coordinates.**  Two product coordinates of one morphism differ by a map of
the shell. -/
theorem exists_shellMap_of_charts (hΘ : f.IsAnnulusChart Θ) (hΘ' : f.IsAnnulusChart Θ') :
    ∃ D : E₄ → E₄, IsShellMap D ∧ ∀ p : S₃, ∀ t ∈ Icc (0 : ℝ) 1,
      Θ' (p, t) = Θ (LinkedBall.radialDir (D (shellAt p t)), shellLevel (D (shellAt p t))) := by
  obtain ⟨P, Q, K, hP, hQ, hPQ, hK, -, hKs, hKs', hKd, hKA, hKE⟩ := exists_shellCoordinates hΘ
  obtain ⟨K', hK', -, hLs, hLs', hLd, hLA, hLE⟩ := exists_shellCoordinates_of hΘ' hPQ
  have hmem : ∀ x ∈ roundShell, K' x ∈ K.target := fun x hx => by
    obtain ⟨y, hy, hyx⟩ := hKA.ge (hLA.le (mem_image_of_mem K' hx))
    exact hyx ▸ K.map_source (hK hy)
  have hright : ∀ x ∈ roundShell, K (K.symm (K' x)) = K' x := fun x hx => K.right_inv (hmem x hx)
  have hD : MapsTo (K.symm ∘ K') roundShell roundShell := fun x hx => by
    obtain ⟨y, hy, hyx⟩ := hKA.ge (hLA.le (mem_image_of_mem K' hx))
    rwa [comp_apply, ← hyx, K.left_inv (hK hy)]
  refine ⟨K.symm ∘ K', ⟨⟨K'.source ∩ K' ⁻¹' K.target,
    K'.isOpen_inter_preimage K.open_target, fun x hx => ⟨hK' hx, hmem x hx⟩,
    hKs'.comp (hLs.mono inter_subset_left) fun x hx => hx.2⟩,
    ⟨hD, fun x hx y hy h => K'.injOn (hK' hx) (hK' hy) ?_, fun z hz => ?_⟩,
    fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩, fun p t ht => ?_⟩
  · rw [← hright x hx, ← hright y hy]
    exact congrArg K h
  · obtain ⟨x, hx, hxz⟩ := hLA.ge (hKA.le (mem_image_of_mem K hz))
    exact ⟨x, hx, by rw [comp_apply, hxz, K.left_inv (hK hz)]⟩
  · rw [← (norm_shellCoordinates_iff hΘ hPQ hKE (hD hx)).1, comp_apply, hright x hx]
    exact (norm_shellCoordinates_iff hΘ' hPQ hLE hx).1
  · rw [← (norm_shellCoordinates_iff hΘ hPQ hKE (hD hx)).2, comp_apply, hright x hx]
    exact (norm_shellCoordinates_iff hΘ' hPQ hLE hx).2
  · have hsymm : DifferentiableAt ℝ K.symm (K' x) :=
      (hKs'.contDiffAt (K.open_target.mem_nhds (hmem x hx))).differentiableAt (by simp)
    have hL : DifferentiableAt ℝ K' x :=
      (hLs.contDiffAt (K'.open_source.mem_nhds (hK' hx))).differentiableAt (by simp)
    have hKdiff : DifferentiableAt ℝ K ((K.symm ∘ K') x) :=
      (hKs.contDiffAt (K.open_source.mem_nhds (hK (hD hx)))).differentiableAt (by simp)
    have heq : K ∘ (K.symm ∘ K') =ᶠ[𝓝 x] K' := by
      filter_upwards [(K'.isOpen_inter_preimage K.open_target).mem_nhds ⟨hK' hx, hmem x hx⟩]
        with y hy using K.right_inv hy.2
    have h := heq.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp x hKdiff (hsymm.comp x hL)] at h
    have hdet := det_pos_of_isBoundary_top hΘ' hP hPQ hK' hLs hLd hLA hLE hx
    rw [← h, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp] at hdet
    exact (mul_pos_iff_of_pos_left
      (det_pos_of_isBoundary_top hΘ hP hPQ hK hKs hKd hKA hKE (hD hx))).1 hdet
  · have hx : shellAt p t ∈ roundShell := shellAt_mem_roundShell p ht
    have hy := hD hx
    have h := hKE (LinkedBall.radialDir ((K.symm ∘ K') (shellAt p t))) _ (shellLevel_mem_Icc hy)
    rw [← shellAt, shellAt_radialDir (ne_zero_of_mem_roundShell hy), comp_apply, hright _ hx,
      shellAt, hLE p t ht] at h
    rw [comp_apply, shellAt, hLE p t ht]
    exact P.symm.injective (UnitBall.val_injective h)

end FloerLinks.Ball

end
