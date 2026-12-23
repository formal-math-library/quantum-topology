/-
The field of another manifold carried by a map of a common part.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Fields.FrameChange
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Fields.LevelPositive
import Canon.Lemmas.FloerAnalysis.SpinClass.LogBeside
import Canon.Lemmas.FloerAnalysis.SpinClass.SurfaceSign

/-!
# The field carried over

A map on a compact part of a manifold is read in another along an injective map by the change of
frame.  If the map of the parts carries the lower body and the surface of a gradient-like field to
those of one of the other manifold, the field carried over crosses the surface with the sign of
the one there.

## Main results

* `FloerTheory.NegativeDefinite.exists_carried`: the carried map.
* `FloerTheory.NegativeDefinite.exists_carried_sign`: the sign at the surface.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function PoleDegree EulerVect FloerAnalysis.SpinClass

noncomputable section

namespace FloerTheory.NegativeDefinite

/-- **A map carried along an injective one.** -/
theorem exists_carried {N M : Type*} [TopologicalSpace N] [TopologicalSpace M] [T2Space M]
    {K : Set N} (hK : IsCompact K) {Ψ : N → M} (hΨ : ContinuousOn Ψ K) (hi : InjOn Ψ K)
    {G : N → (ℝ × ℂ) →L[ℝ] ℝ × ℂ} (hG : ContinuousOn G K)
    (hdet : ∀ x ∈ K, 0 < LinearMap.det (G x).toLinearMap) {n : N → ℝ × ℂ} (hn : ContinuousOn n K)
    (hn0 : ∀ x ∈ K, n x ≠ 0) :
    ∃ n' : M → ℝ × ℂ, ContinuousOn n' (Ψ '' K) ∧ (∀ q ∈ Ψ '' K, n' q ≠ 0) ∧
      ∀ x ∈ K, n' (Ψ x) = G x (n x) := by
  classical
  rcases isEmpty_or_nonempty N with hN | hN
  · exact ⟨fun _ => 0, continuousOn_const, fun q ⟨x, _, _⟩ => isEmptyElim x,
      fun x => isEmptyElim x⟩
  set n' : M → ℝ × ℂ := fun q => G (invFunOn Ψ K q) (n (invFunOn Ψ K q))
  have he : ∀ x ∈ K, n' (Ψ x) = G x (n x) := fun x hx => by
    simp only [n', hi.leftInvOn_invFunOn hx]
  refine ⟨n', continuousOn_image_of_comp hK hΨ ((hG.clm_apply hn).congr he), ?_, he⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [he x hx]
  exact fun e => hn0 x hx (((G x).toLinearMap.equivOfDetNeZero (hdet x hx).ne').injective
    (e.trans (map_zero _).symm))

variable {N M : Type} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {g : ℕ}
  {w : ∀ q : M, TangentSpace (𝓡 3) q} {w' : ∀ q : N, TangentSpace (𝓡 3) q}

/-- **The field carried over crosses the surface with the same sign.** -/
theorem exists_carried_sign (F : LowerFlow w g) (F' : LowerFlow w' g)
    {e : Fin 3 → (x : N) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {e' : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ) {U : Set N} (hU : IsOpen U)
    {Ψ : N → M} (hΨ : ContMDiffOn (𝓡 3) (𝓡 3) 1 Ψ U) (hi : InjOn Ψ U)
    (hdet : ∀ x ∈ U, 0 < LinearMap.det (frameChange he' e Ψ x).toLinearMap)
    (hbU : F'.below ⊆ U) (hb : Ψ '' F'.below = F.below) (hl : Ψ '' F'.level ⊆ F.level)
    {ι : S → N} (hι : range ι ⊆ F'.level) (hd : ∀ p, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (Ψ ∘ ι) p))
    (hι' : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ (Ψ ∘ ι)) {τ : ℤ} (hτ : τ = 1 ∨ τ = -1)
    (hsign : ∀ p₀ : S, ∀ u ∈ (chartAt ℂ p₀).target,
      0 < (τ : ℝ) * surfaceTriple (Ψ ∘ ι) (fun q => frameMap he' q) w (chartAt ℂ p₀) u) :
    ∃ V : ∀ q : M, TangentSpace (𝓡 3) q,
      (∀ p, frameMap he' (Ψ (ι p)) (V (Ψ (ι p))) =
        frameChange he' e Ψ (ι p) (frameMap he (ι p) (w' (ι p)))) ∧
      ∀ p₀ : S, ∀ u ∈ (chartAt ℂ p₀).target,
        0 < (τ : ℝ) * surfaceTriple (Ψ ∘ ι) (fun q => frameMap he' q) V (chartAt ℂ p₀) u := by
  classical
  rcases isEmpty_or_nonempty S with hS | ⟨⟨p₁⟩⟩
  · exact ⟨w, fun p => isEmptyElim p, fun p => isEmptyElim p⟩
  have : Nonempty N := ⟨ι p₁⟩
  have hlU : F'.level ⊆ U := fun x hx => hbU (F'.mem_below_of_level hx)
  let V : ∀ q : M, TangentSpace (𝓡 3) q := fun q =>
    (show EuclideanSpace ℝ (Fin 3) from
      mfderiv (𝓡 3) (𝓡 3) Ψ (invFunOn Ψ F'.level q) (w' (invFunOn Ψ F'.level q)))
  have hV : ∀ p, V (Ψ (ι p)) = (show EuclideanSpace ℝ (Fin 3) from
      mfderiv (𝓡 3) (𝓡 3) Ψ (ι p) (w' (ι p))) := fun p => by
    have key : ∀ x y, x = y → (show EuclideanSpace ℝ (Fin 3) from mfderiv (𝓡 3) (𝓡 3) Ψ x (w' x)) =
        (show EuclideanSpace ℝ (Fin 3) from mfderiv (𝓡 3) (𝓡 3) Ψ y (w' y)) := by
      rintro x y rfl
      rfl
    exact key _ _ ((hi.mono hlU).leftInvOn_invFunOn (hι (mem_range_self p)))
  refine ⟨V, fun p => ?_, fun p₀ u hu => ?_⟩
  · rw [frameMap_apply he (ι p), frameChange_frameCoord he' he, frameMap_apply, hV]
  have hpos : ∀ p, 0 < (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F.f (Ψ (ι p)) (V (Ψ (ι p)))) := by
    intro p
    have hp : ι p ∈ F'.level := hι (mem_range_self p)
    have hpU : U ∈ 𝓝 (ι p) := hU.mem_nhds (hlU hp)
    have hdi : Injective (mfderiv (𝓡 3) (𝓡 3) Ψ (ι p)) :=
      (injective_iff_map_eq_zero _).2 fun v hv => injective_frameMap he (ι p) <| by
        rw [map_zero]
        refine ((frameChange he' e Ψ (ι p)).toLinearMap.equivOfDetNeZero
          (hdet _ (hlU hp)).ne').injective ?_
        show frameChange he' e Ψ (ι p) (frameMap he (ι p) v) =
          frameChange he' e Ψ (ι p) (0 : ℝ × ℂ)
        rw [frameMap_apply, frameChange_frameCoord he' he, hv, ← frameMap_apply, map_zero,
          map_zero]
    have hlev : Ψ (ι p) ∈ F.level := hl (mem_image_of_mem _ hp)
    have h := mfderiv_pos_of_map F' (Ψ := Ψ) (f := F.f) (c := F.c) hp
      ((hΨ.contMDiffAt hpU).mdifferentiableAt one_ne_zero)
      ⟨hdi, (LinearMap.injective_iff_surjective (f := show EuclideanSpace ℝ (Fin 3) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin 3) from (mfderiv (𝓡 3) (𝓡 3) Ψ (ι p)).toLinearMap)).1 hdi⟩
      (F.f_smooth.mdifferentiableAt (by simp))
      (Eventually.of_forall fun x hx => hl (mem_image_of_mem _ hx))
      (mem_of_superset hpU fun x hx hlt => le_of_lt <| not_le.1 fun hle => by
        obtain ⟨y, hy, hye⟩ := hb.ge (show Ψ x ∈ F.below from hle)
        rw [hi (hbU hy) hx hye] at hy
        exact hlt.not_ge hy)
      fun e0 => by
        have := F.increasing _ (F.ne_zero_of_level hlev)
        rw [e0] at this
        exact lt_irrefl _ this
    rwa [hV]
  have h1 := hsign p₀ u hu
  have h2 := surfaceTriple_mul_pos (V := w) (V' := V) hι' hd (fun q => injective_frameMap he' q)
    F.f_smooth (fun p => show F.f ((Ψ ∘ ι) p) = F.c from
      hl (mem_image_of_mem _ (hι (mem_range_self p))))
    (fun p => F.increasing _ (F.ne_zero_of_level
      (hl (mem_image_of_mem _ (hι (mem_range_self p))))))
    hpos p₀ hu
  rcases hτ with rfl | rfl <;> push_cast at h1 ⊢ <;> nlinarith

end FloerTheory.NegativeDefinite

end
