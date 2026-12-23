import Canon.Bridge.Proofs.Knot.CircleTube
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Minimal.Exterior

/-!
# A 3-manifold as the exterior of a knot

`Manifold3.CyclicSurgery.IsTubeExterior j ν` presents a manifold with boundary as the outside of a
tube `ν : S¹ × ℂ → W`.  Such a tube is an official tubular neighbourhood of a knot, the core of the
tube, and the outside is the official exterior of this knot.

## Main results

* `Published3.Links.TubeExterior.exists_tube`: the tubes are the tubular neighbourhoods of knots.
* `Published3.Links.TubeExterior.isTubeExterior_iff`: the exteriors agree.
-/

open Set Metric Topology Function
open scoped Manifold ContDiff

namespace Published3.Links.TubeExterior

open Manifold3.CyclicSurgery

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W]
  [IsManifold (𝓡 3) ∞ W] [T2Space W]

/-- A smooth open embedding of `S¹ × ℂ` is a tubular neighbourhood of a knot, the image of the
circle `S¹ × {0}`. -/
theorem exists_tube {ν : Circle × ℂ → W} (hν : IsOpenEmbedding ν)
    (hd : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ ν) :
    ∃ (K : Knot.Link (𝓡 3) W 1) (T : Knot.Tube K), ∀ t w, T 0 (t, w) = ν (Circle.exp t, w) := by
  have hF : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞
      fun p : ℝ × ℂ => ν (Circle.exp p.1, p.2) := fun p =>
    IsLocalDiffeomorphAt.comp _ _ ((Manifold.isLocalDiffeomorph_circleExp.prodMap
      (Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph) p) (hd _)
  have hinj : ∀ p, Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3)
      (fun p : ℝ × ℂ => ν (Circle.exp p.1, p.2)) p) := fun p =>
    ((hF p).mfderivToContinuousLinearEquiv (by simp)).injective
  have hper : ∀ t w, ν (Circle.exp (t + 2 * Real.pi), w) = ν (Circle.exp t, w) := fun t w => by
    rw [Circle.periodic_exp]
  have heq : ∀ {s t w w'}, ν (Circle.exp s, w) = ν (Circle.exp t, w') →
      w = w' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := fun {s t w w'} h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hν.injective h)
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
    exact ⟨h2, m, by linarith⟩
  let K : Knot.Link (𝓡 3) W 1 :=
    { toFun := fun _ t => ν (Circle.exp t, 0)
      contMDiff' := fun _ => hF.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
      periodic' := fun _ t => hper t 0
      mfderiv_ne_zero' := fun _ t => Knot.Tube.mfderiv_comp_ne_zero hF.contMDiff (hasDerivAt_id t)
        (hasDerivAt_const t 0) (.inl one_ne_zero) (hinj _)
      injective' := fun _ _ s t h => ⟨Subsingleton.elim _ _, (heq h).2⟩ }
  exact ⟨K, ⟨fun _ p => ν (Circle.exp p.1, p.2), fun _ => hF.contMDiff, fun _ => hper,
    fun _ => hinj, fun _ _ s t w w' h => ⟨Subsingleton.elim _ _, heq h⟩, fun _ _ => rfl⟩,
    fun _ _ => rfl⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

/-- **The exterior of a knot.**  The map `j` presents `M` as the outside of the tube `ν` exactly
when `ν` is a tubular neighbourhood of a knot, and `j` is an embedding of `M` onto the exterior of
the knot, smooth with smooth inverse, under which the boundary of `M` is the boundary torus. -/
theorem isTubeExterior_iff (j : C(M, W)) (ν : Circle × ℂ → W) :
    IsTubeExterior j ν ↔ ∃ (K : Knot.Link (𝓡 3) W 1) (T : Knot.Tube K),
      (∀ t w, T 0 (t, w) = ν (Circle.exp t, w)) ∧ IsEmbedding j ∧ range j = T.exterior ∧
        ContMDiff (𝓡∂ 3) (𝓡 3) ∞ j ∧
        (∀ r : W → M, LeftInverse r j → ContMDiffOn (𝓡 3) (𝓡∂ 3) ∞ r T.exterior) ∧
        (𝓡∂ 3).boundary M = j ⁻¹' T.boundaryTorus 0 := by
  have himg : ∀ {K : Knot.Link (𝓡 3) W 1} {T : Knot.Tube K},
      (∀ t w, T 0 (t, w) = ν (Circle.exp t, w)) → ∀ S : Set ℂ,
        T 0 '' (univ ×ˢ S) = ν '' (univ ×ˢ S) := fun {K T} h S => by
    ext x
    constructor
    · rintro ⟨⟨t, w⟩, hw, rfl⟩
      exact ⟨(Circle.exp t, w), hw, (h t w).symm⟩
    · rintro ⟨⟨z, w⟩, hw, rfl⟩
      obtain ⟨t, rfl⟩ : ∃ t, Circle.exp t = z := ⟨_, Circle.exp_arg z⟩
      exact ⟨(t, w), hw, h t w⟩
  have hext : ∀ {K : Knot.Link (𝓡 3) W 1} {T : Knot.Tube K},
      (∀ t w, T 0 (t, w) = ν (Circle.exp t, w)) →
        T.exterior = (ν '' (univ ×ˢ ball 0 1))ᶜ := fun {K T} h => by
    rw [Knot.Tube.exterior, Knot.Tube.openTube, iUnion_eq_const fun i => by
      rw [Subsingleton.elim i 0], himg h]
  constructor
  · intro h
    obtain ⟨K, T, hT⟩ := exists_tube h.isOpenEmbedding h.isLocalDiffeomorph
    have he := h.range_eq.trans (hext hT).symm
    exact ⟨K, T, hT, h.isEmbedding, he, h.contMDiff_incl,
      fun r hr => he ▸ h.contMDiffOn_inverse r hr, by rw [h.boundary_eq, ← himg hT]; rfl⟩
  · rintro ⟨K, T, hT, h₁, h₂, h₃, h₄, h₅⟩
    obtain rfl : T.circleTube 0 = ν := funext fun ⟨z, w⟩ => (hT _ w).trans (by rw [Circle.exp_arg])
    exact ⟨h₁, T.isOpenEmbedding_circleTube 0, T.isLocalDiffeomorph_circleTube 0,
      h₂.trans (hext hT), h₃, fun r hr => h₂ ▸ h₄ r hr, by rw [h₅, ← himg hT]; rfl⟩

end Published3.Links.TubeExterior
