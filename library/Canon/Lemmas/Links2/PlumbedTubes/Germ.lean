/-
Tubes of knots in space with a prescribed germ along the core.
-/
import Canon.Knot.Tube
import Canon.Lemmas.Analysis.ThinTube
import Canon.Lemmas.Manifold.RadialSqueeze

/-!
# Tubes with a prescribed germ along the core

A smooth map `Φ : ℝ × ℂ → ℝ³`, periodic in the first variable, that embeds the circle `ℂ = 0` and is
a local diffeomorphism along it need not embed all of `S¹ × ℂ`.  It does so near the circle, and
squeezing the plane into a small disc, without moving a smaller disc, gives a tubular neighbourhood
that agrees with `Φ` near its core.

## Main results

* `Published2.PlumbedTubes.exists_tube_eq_near_core`
-/

open Function Metric
open scoped Manifold ContDiff

namespace Published2.PlumbedTubes

/-- **A tube with a prescribed germ along the core.**  The smooth map `Φ : ℝ × ℂ → ℝ³` has period
`2π` in the first variable, it takes different values at points `(s, 0)` and `(t, 0)` unless `s` and
`t` differ by a multiple of the period, and its differential is injective at these points.  Then a
tubular neighbourhood of the knot `t ↦ Φ (t, 0)` agrees with `Φ` near the core. -/
theorem exists_tube_eq_near_core {Φ : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} (hΦ : ContDiff ℝ ∞ Φ)
    (hper : ∀ t w, Φ (t + 2 * Real.pi, w) = Φ (t, w))
    (hcore : ∀ s t, Φ (s, 0) = Φ (t, 0) → ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hinj : ∀ t, Injective (fderiv ℝ Φ (t, 0))) :
    ∃ (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (T : Knot.Tube K) (r : ℝ), 0 < r ∧
      ∀ t w, ‖w‖ ≤ r → T 0 (t, w) = Φ (t, w) := by
  have hΦ1 : ContDiff ℝ 1 Φ := hΦ.of_le (by norm_cast)
  have hinv : ∀ t, ∃ e : (ℝ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
      (e : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)) = fderiv ℝ Φ (t, 0) := fun t =>
    ⟨(LinearMap.linearEquivOfInjective (fderiv ℝ Φ (t, 0) : ℝ × ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
      (hinj t) (by simp [Module.finrank_prod])).toContinuousLinearEquiv,
      ContinuousLinearMap.ext fun _ => rfl⟩
  obtain ⟨ε₁, hε₁, h1⟩ := ThinTube.exists_pos_forall_eq_imp hΦ1 hper hinv hcore
  obtain ⟨ε₂, hε₂, h2⟩ := ThinTube.exists_pos_forall_fderiv_invertible hΦ1 hper hinv
  set b := min ε₁ ε₂
  have hb : 0 < b := lt_min hε₁ hε₂
  obtain ⟨ψ, σ, hψ, hσ, hψb, hσψ, -, hψc, -⟩ :=
    Manifold.exists_radialSqueeze (E := ℂ) (half_pos hb).le (half_lt_self hb)
  have hψ0 : ψ 0 = 0 := hψc 0 (by simpa using (half_pos hb).le)
  have hψd : ∀ w, Injective (fderiv ℝ ψ w) := fun w => by
    have h3 := ((hσ.contDiffAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (hψb w)))).differentiableAt
      (by simp)).hasFDerivAt.comp w (hψ.differentiable (by simp) w).hasFDerivAt
    have h4 := h3.unique ((hasFDerivAt_id w).congr_of_eventuallyEq (.of_forall hσψ))
    exact LeftInverse.injective (g := fderiv ℝ σ (ψ w)) fun v => DFunLike.congr_fun h4 v
  have hnorm : ∀ w, ‖ψ w‖ < ε₁ ∧ ‖ψ w‖ < ε₂ := fun w => lt_min_iff.1 (hψb w)
  have hG : ContDiff ℝ ∞ fun p : ℝ × ℂ => Φ (p.1, ψ p.2) :=
    hΦ.comp (contDiff_fst.prodMk (hψ.comp contDiff_snd))
  have hGd : ∀ p, Injective (fderiv ℝ (fun p : ℝ × ℂ => Φ (p.1, ψ p.2)) p) := fun p => by
    obtain ⟨e, he⟩ := h2 p.1 (ψ p.2) (hnorm p.2).2
    have h3 : HasFDerivAt (fun p : ℝ × ℂ => Φ (p.1, ψ p.2)) _ p :=
      (hΦ.differentiable (by simp) (p.1, ψ p.2)).hasFDerivAt.comp p
        (hasFDerivAt_fst.prodMk
          ((hψ.differentiable (by simp) p.2).hasFDerivAt.comp p hasFDerivAt_snd))
    rw [h3.fderiv, ← he]
    intro u v huv
    have h4 : ((u.1, fderiv ℝ ψ p.2 u.2) : ℝ × ℂ) = (v.1, fderiv ℝ ψ p.2 v.2) := e.injective huv
    exact Prod.ext (Prod.mk.inj h4).1 (hψd p.2 (Prod.mk.inj h4).2)
  let K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 :=
    { toFun := fun _ t => Φ (t, 0)
      contMDiff' := fun _ => (hΦ.comp (contDiff_id.prodMk contDiff_const)).contMDiff
      periodic' := fun _ t => hper t 0
      mfderiv_ne_zero' := fun _ t h => by
        have h3 : HasDerivAt (fun t : ℝ => Φ (t, 0)) (fderiv ℝ Φ (t, 0) (1, 0)) t :=
          (hΦ.differentiable (by simp) (t, 0)).hasFDerivAt.comp_hasDerivAt t
            ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (0 : ℂ)))
        rw [mfderiv_eq_fderiv, h3.hasFDerivAt.fderiv] at h
        have h4 : fderiv ℝ Φ (t, 0) (1, 0) = fderiv ℝ Φ (t, 0) 0 :=
          ((one_smul ℝ _).symm.trans (DFunLike.congr_fun h (1 : ℝ))).trans (map_zero _).symm
        exact one_ne_zero (Prod.mk.inj (hinj t h4)).1
      injective' := fun _ _ s t h => ⟨Subsingleton.elim _ _, hcore s t h⟩ }
  refine ⟨K, ⟨fun _ p => Φ (p.1, ψ p.2), fun _ => ?_, fun _ t w => hper t _, fun _ p => ?_,
    fun _ _ s t w w' h => ?_, fun _ t => congrArg (fun z => Φ (t, z)) hψ0⟩, b / 2, half_pos hb,
    fun t w hw => congrArg (fun z => Φ (t, z)) (hψc w hw)⟩
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hG.contMDiff
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv]
    exact hGd p
  · obtain ⟨h3, h4⟩ := h1 s t _ _ (hnorm w).1 (hnorm w').1 h
    refine ⟨Subsingleton.elim _ _, ?_, h4⟩
    rw [← hσψ w, ← hσψ w']
    exact congrArg σ h3

end Published2.PlumbedTubes
