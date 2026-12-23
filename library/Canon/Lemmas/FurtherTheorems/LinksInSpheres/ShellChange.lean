/-
Two product coordinates on a bordism of 3-spheres differ by a map of the round shell.
-/
import Canon.Lemmas.FloerLinks.Ball.CoordChange.EndMaps
import Canon.Lemmas.FloerLinks.BallCoordinates.BottomBoundary
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.SlabChart

/-!
# Change of product coordinates

Laid on the round shell of four-space, product coordinates with a smooth inverse turn other product
coordinates of the same bordism into a map of the shell.

## Main results

* `FurtherTheorems.LinksInSpheres.toShell`: the bordism laid on the shell.
* `FurtherTheorems.LinksInSpheres.exists_shellMap`: the change of coordinates.
-/

open BordismB Set Manifold Function Metric Module FloerLinks FloerLinks.Ball
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace FurtherTheorems.LinksInSpheres

/-- Euclidean four-space. -/
private abbrev E₄ : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere of four-space. -/
private abbrev S₃ : Type := sphere (0 : E₄) 1

variable {M N : ClosedOrientedManifold 3} {W : BordismB M N}

/-- The bordism laid on the round shell by inverse product coordinates. -/
def toShell {Z : Type} (Φ : Z → S₃ × ℝ) (w : Z) : E₄ :=
  shellAt (Φ w).1 (Φ w).2

/-- The point of a direction and a level moves smoothly with both. -/
theorem contMDiff_uncurry_shellAt :
    ContMDiff ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) ∞ fun q : S₃ × ℝ => shellAt q.1 q.2 := by
  have : Fact (finrank ℝ E₄ = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact (contMDiff_const.add (contMDiff_const.mul contMDiff_snd)).smul
    (contMDiff_coe_sphere.comp contMDiff_fst)

section

variable {f : S₃ → M.carrier} {g : S₃ → N.carrier} {Θ : S₃ × ℝ → W.carrier}
  {Φ : W.carrier → S₃ × ℝ} (hΘ : IsSlabChart W f g Θ) (hΦ : IsSlabInverse Θ Φ)

include hΦ in
/-- Laying on the shell is smooth. -/
theorem contMDiff_toShell : ContMDiff (𝓡∂ 4) (𝓡 4) ∞ (toShell Φ) :=
  contMDiff_uncurry_shellAt.comp hΦ.contMDiff

include hΦ in
/-- The point with given coordinates lies at the point of the shell with these coordinates. -/
theorem toShell_apply (p : S₃) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    toShell Φ (Θ (p, t)) = shellAt p t := by
  rw [toShell, hΦ.leftInvOn ⟨mem_univ _, ht⟩]

include hΘ hΦ

/-- The coordinates are read off from the shell. -/
theorem apply_toShell (w : W.carrier) : toShell Φ w ∈ roundShell ∧
    Θ (LinkedBall.radialDir (toShell Φ w), shellLevel (toShell Φ w)) = w := by
  obtain ⟨⟨p, t⟩, ⟨-, ht⟩, rfl⟩ := hΘ.surjOn (mem_univ w)
  rw [toShell_apply hΦ p ht, radialDir_shellAt p (by linarith [ht.1]),
    shellLevel_shellAt p (by linarith [ht.1])]
  exact ⟨shellAt_mem_roundShell p ht, rfl⟩

/-- Laying on the shell is one to one. -/
theorem injective_toShell : Injective (toShell Φ) := fun w w' h => by
  rw [← (apply_toShell hΘ hΦ w).2, ← (apply_toShell hΘ hΦ w').2, h]

/-- Laying on the shell has injective differentials. -/
theorem injective_mfderiv_toShell (w : W.carrier) :
    Injective (mfderiv (𝓡∂ 4) (𝓡 4) (toShell Φ) w) := by
  have hback : ContMDiffOn (𝓡 4) (𝓡∂ 4) ∞
      (fun y => Θ (LinkedBall.radialDir y, shellLevel y)) roundShell :=
    hΘ.contMDiffOn.comp ((LinkedBall.contMDiffOn_radialDir.mono
      fun y hy => ne_zero_of_mem_roundShell hy).prodMk (contMDiffOn_iff_contDiffOn.2 fun y hy =>
        ((contDiffAt_const.mul (contDiffAt_norm ℝ (ne_zero_of_mem_roundShell hy))).sub
          contDiffAt_const).contDiffWithinAt)) fun y hy => ⟨mem_univ _, shellLevel_mem_Icc hy⟩
  have h := ((hback _ (apply_toShell hΘ hΦ w).1).mdifferentiableWithinAt
    (by simp)).hasMFDerivWithinAt.comp w (((contMDiff_toShell hΦ w).mdifferentiableAt
      (by simp)).hasMFDerivAt.hasMFDerivWithinAt (s := univ))
      fun v _ => (apply_toShell hΘ hΦ v).1
  have hid := (hasMFDerivWithinAt_id (I := 𝓡∂ 4) univ w).congr_mono
    (fun v _ => (apply_toShell hΘ hΦ v).2) (apply_toShell hΘ hΦ w).2 subset_rfl
  have he := (hasMFDerivWithinAt_univ.1 h).mfderiv.symm.trans (hasMFDerivWithinAt_univ.1 hid).mfderiv
  exact fun u v huv => (DFunLike.congr_fun he u).symm.trans
    ((congrArg (mfderivWithin (𝓡 4) (𝓡∂ 4)
      (fun y => Θ (LinkedBall.radialDir y, shellLevel y)) roundShell (toShell Φ w)) huv).trans
      (DFunLike.congr_fun he v))

end

/-- **Change of product coordinates.**  Two product coordinates of one bordism differ by a map of
the shell. -/
theorem exists_shellMap {f f' : S₃ ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M.carrier} {g g' : S₃ ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N.carrier}
    (hf : (sphereOrientation 3).Preserves M.orientation f)
    (hf' : (sphereOrientation 3).Preserves M.orientation f') {Θ Θ' : S₃ × ℝ → W.carrier}
    {Φ : W.carrier → S₃ × ℝ} (hΘ : IsSlabChart W f g Θ) (hΦ : IsSlabInverse Θ Φ)
    (hΘ' : IsSlabChart W f' g' Θ') :
    ∃ D : E₄ → E₄, IsShellMap D ∧ ∀ p : S₃, ∀ t ∈ Icc (0 : ℝ) 1,
      Θ' (p, t) = Θ (LinkedBall.radialDir (D (shellAt p t)), shellLevel (D (shellAt p t))) := by
  set D : Set (S₃ × ℝ) := univ ×ˢ Icc 0 1
  have I0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have I1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨K, hK, -, hKs, -, hKd, hKE⟩ := exists_shell_partialHomeomorph (E := toShell Φ ∘ Θ')
    ((contMDiff_toShell hΦ).comp_contMDiffOn hΘ'.contMDiffOn)
    ((injective_toShell hΘ hΦ).comp_injOn hΘ'.injOn) fun q hq => by
      have hu : UniqueMDiffWithinAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) D q :=
        (uniqueMDiffOn_univ.prod (uniqueDiffOn_Icc (zero_lt_one' ℝ)).uniqueMDiffOn) q hq
      rw [mfderiv_comp_mfderivWithin q ((contMDiff_toShell hΦ _).mdifferentiableAt (by simp))
        ((hΘ'.contMDiffOn q hq).mdifferentiableWithinAt (by simp)) hu]
      let A : E₄ →L[ℝ] E₄ := mfderiv (𝓡∂ 4) (𝓡 4) (toShell Φ) (Θ' q)
      have hA : Injective A := injective_mfderiv_toShell hΘ hΦ _
      exact ((LinearMap.injective_iff_surjective (f := A.toLinearMap)).1 hA).comp
        (hΘ'.bijective q hq).2
  have hKE' : ∀ p : S₃, ∀ t ∈ Icc (0 : ℝ) 1, K (shellAt p t) = toShell Φ (Θ' (p, t)) :=
    fun p t ht => hKE (p, t) ⟨mem_univ _, ht⟩
  have hpt : ∀ x ∈ roundShell, ∃ p : S₃, ∃ t ∈ Icc (0 : ℝ) 1, shellAt p t = x := fun x hx =>
    ⟨_, _, shellLevel_mem_Icc hx, shellAt_radialDir (ne_zero_of_mem_roundShell hx)⟩
  have hmaps : MapsTo K roundShell roundShell := fun x hx => by
    obtain ⟨p, t, ht, rfl⟩ := hpt x hx
    exact hKE' p t ht ▸ (apply_toShell hΘ hΦ _).1
  have hsurj : SurjOn K roundShell roundShell := fun y hy => by
    obtain ⟨p, t, ht, rfl⟩ := hpt y hy
    obtain ⟨⟨p', t'⟩, ⟨-, ht'⟩, h⟩ := hΘ'.surjOn (mem_univ (Θ (p, t)))
    exact ⟨_, shellAt_mem_roundShell p' ht', by rw [hKE' p' t' ht', h, toShell_apply hΦ p ht]⟩
  have hKA : K '' roundShell = roundShell := (image_subset_iff.2 hmaps).antisymm hsurj
  -- the two spheres
  let k := f'.trans f.symm
  have hK0 : ∀ p, K (shellAt p 0) = shellAt (k p) 0 := fun p => by
    rw [hKE' p 0 I0, hΘ'.bottom, ← f.apply_symm_apply (f' p), ← hΘ.bottom, toShell_apply hΦ _ I0]
    rfl
  have hK1 : ∀ p, K (shellAt p 1) = shellAt (g'.trans g.symm p) 1 := fun p => by
    rw [hKE' p 1 I1, hΘ'.top, ← g.apply_symm_apply (g' p), ← hΘ.top, toShell_apply hΦ _ I1]
    rfl
  have hnorm : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → ∀ h : S₃ ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S₃,
      (∀ p, K (shellAt p s) = shellAt (h p) s) → ∀ x ∈ roundShell,
        (‖K x‖ = 1 / 2 + 1 / 2 * s ↔ ‖x‖ = 1 / 2 + 1 / 2 * s) := fun {s} hs h hh x hx => by
    have key : ∀ y ∈ roundShell, ‖y‖ = 1 / 2 + 1 / 2 * s →
        y = shellAt (LinkedBall.radialDir y) s := fun y hy hn => by
      rw [show s = shellLevel y by rw [shellLevel]; linarith]
      exact (shellAt_radialDir (ne_zero_of_mem_roundShell hy)).symm
    constructor <;> intro hn
    · have h1 := key _ (hmaps hx) hn
      rw [← h.apply_symm_apply (LinkedBall.radialDir (K x)), ← hh] at h1
      rw [K.injOn (hK hx) (hK (shellAt_mem_roundShell _ hs)) h1, norm_shellAt _ (by linarith [hs.1])]
    · rw [key x hx hn, hh, norm_shellAt _ (by linarith [hs.1])]
  have hhalf : ∀ p : S₃, (1 / 2 : ℝ) • (p : E₄) = shellAt p 0 := fun p => by simp [shellAt]
  let e : S₃ := ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨hd, hrad⟩ := inner_fderiv_pos_scaled (a := 1 / 2) (σ := 1) (Or.inr ⟨rfl, rfl⟩) hK hKs hKd
    hKA (fun y hy => by
      rw [hhalf ⟨y, hy⟩, hK0, norm_shellAt _ (by norm_num)]
      norm_num) (norm_eq_of_mem_sphere e)
  have he : (1 / 2 : ℝ) • (e : E₄) ∈ roundShell := hhalf e ▸ shellAt_mem_roundShell e I0
  have hdet := (preservesAt_sphere_iff_det_pos (g := fun y => (1 / 2 : ℝ)⁻¹ • K ((1 / 2 : ℝ) • y))
    (k := k) (fun p => by rw [hhalf, hK0, ← hhalf, inv_smul_smul₀ (by norm_num)])
    (k.contMDiff.mdifferentiable (by simp) e) hd.differentiableAt
    (hd.fderiv.symm ▸ hKd _ (hK he)) (hd.fderiv.symm ▸ hrad)).1
      (hf'.diffeomorph_trans hf.diffeomorph_symm e)
  rw [hd.fderiv] at hdet
  refine ⟨K, ⟨⟨K.source, K.open_source, hK, hKs⟩, ⟨hmaps, K.injOn.mono hK, hsurj⟩,
    fun x hx => ?_, fun x hx => ?_, fun x hx => det_fderiv_pos_of_bijective isPreconnected_roundShell
      ((hKs.continuousOn_fderiv_of_isOpen K.open_source (by simp)).mono hK)
      (fun y hy => hKd y (hK hy)) he hdet hx⟩, fun p t ht => ?_⟩
  · have h := hnorm I1 (g'.trans g.symm) hK1 x hx
    rwa [show (1 / 2 + 1 / 2 * 1 : ℝ) = 1 by norm_num] at h
  · simpa using hnorm I0 k hK0 x hx
  · rw [hKE' p t ht]
    exact (apply_toShell hΘ hΦ _).2.symm

end FurtherTheorems.LinksInSpheres

end
