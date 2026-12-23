/-
A segment of the product that misses the surface.
-/
import Canon.Lemmas.FloerLinks.BallCoordinates.ShellCoordinates
import Canon.Lemmas.Manifold.DenseComplImage

/-!
# A segment off the surface

The cone over the surface of a morphism of linked balls, read in product coordinates, is the image
of a manifold of dimension three, so some radius of the shell misses the surface.

## Main results

* `FloerLinks.Ball.exists_point_off_surface`: a point of the sphere whose segment misses the
  surface.
-/

open Set Function Metric Module Manifold FoamCat
open scoped Manifold ContDiff

noncomputable section

namespace FloerLinks.Ball

/-- Euclidean four-space. -/
private abbrev E₄ : Type := EuclideanSpace ℝ (Fin 4)

/-- **A segment off the surface.** -/
theorem exists_point_off_surface {X Y : BallLink} {f : BallCobordism X Y}
    {Θ : sphere (0 : E₄) 1 × ℝ → Y.space} (hΘ : f.IsAnnulusChart Θ) :
    ∃ q, ∀ t ∈ Icc (0 : ℝ) 1, Θ (q, t) ∉ f.surface.carrier := by
  obtain ⟨P, Q, K, -, -, hPQ, hK, -, -, hKs', -, hKA, hKE⟩ := exists_shellCoordinates hΘ
  obtain ⟨S, _, _, _, _, _, _, ι, hι, -, -, hcar, -, -⟩ := f.surface.exists_parametrization'
  have : SecondCountableTopology (EuclideanHalfSpace 2) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  have : SecondCountableTopology S :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) S
  have : IsManifold ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 1 (S × ℝ) := IsManifold.of_le (n := ∞) (by simp)
  set ρ : S → E₄ := fun s => K.symm (UnitBall.val (P.symm (ι s))) with hρ
  have hmem : ∀ s, UnitBall.val (P.symm (ι s)) ∈ roundShell := fun s =>
    ⟨(nested_norms hPQ _).1.1 (f.surface_subset' (hcar ▸ mem_range_self s)),
      UnitBall.norm_val_le _⟩
  have hρs : ContMDiff (𝓡∂ 2) (𝓡 4) ∞ ρ :=
    hKs'.contMDiffOn.comp_contMDiff (UnitBall.contMDiff_val.comp (P.symm.contMDiff.comp hι))
      fun s => by
        obtain ⟨x, hx, hxs⟩ := hKA.ge (hmem s)
        exact hxs ▸ K.map_source (hK hx)
  have hG : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡 4) 1 fun q : S × ℝ => q.2 • ρ q.1 :=
    (contMDiff_snd.smul ((hρs.of_le (by simp)).comp contMDiff_fst))
  have hdense := dense_compl_image_of_contMDiffOn (isOpen_univ (X := S × ℝ)) hG.contMDiffOn
    (by simp)
  obtain ⟨x, hxO, hx⟩ := hdense.inter_open_nonempty {x : E₄ | x ≠ 0} isOpen_ne
    ⟨EuclideanSpace.single 0 1, by simp⟩
  refine ⟨⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hxO)⟩, fun t ht hmemS => hx ?_⟩
  obtain ⟨s, hs⟩ : ∃ s, ι s = Θ (_, t) := (hcar ▸ hmemS :)
  have hr : 0 < 1 / 2 + 1 / 2 * t := by linarith [ht.1]
  have hn : ‖(1 / 2 + 1 / 2 * t) • ‖x‖⁻¹ • x‖ = 1 / 2 + 1 / 2 * t := by
    rw [norm_smul, show ‖‖x‖⁻¹ • x‖ = 1 from norm_smul_inv_norm (𝕜 := ℝ) hxO, mul_one, Real.norm_of_nonneg hr.le]
  have hA : (1 / 2 + 1 / 2 * t) • ‖x‖⁻¹ • x ∈ roundShell :=
    ⟨by rw [hn]; linarith [ht.1], by rw [hn]; linarith [ht.2]⟩
  refine ⟨(s, ‖x‖ / (1 / 2 + 1 / 2 * t)), mem_univ _, ?_⟩
  show (‖x‖ / (1 / 2 + 1 / 2 * t)) • ρ s = x
  rw [hρ]
  dsimp only
  rw [hs, ← hKE _ t ht, K.left_inv (hK hA), smul_smul, smul_smul]
  convert one_smul ℝ x using 2
  have hxn := norm_ne_zero_iff.2 hxO
  field_simp
  exact div_self (by linarith [ht.1])

end FloerLinks.Ball

end
