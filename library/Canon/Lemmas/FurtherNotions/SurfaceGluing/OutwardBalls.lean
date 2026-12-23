import Canon.Lemmas.CGP.DiffeomorphicEquivalence
import Canon.Lemmas.FurtherNotions.SurfaceGluing.BallUnique
import Canon.Lemmas.FurtherNotions.SurfaceGluing.SphereFillings
import Canon.FurtherNotions.SurfaceGluing.ArcBalls

/-!
# The filling of round spheres by balls with one arc directed outwards

A surface that consists of round spheres with a marked point at each pole has, up to diffeomorphism,
one filling by unit balls in which two bands run from a coupon to the poles.

## Main results

* `FurtherNotions.SurfaceGluing.IsBallReading.comp_diffeomorph`: coordinates of a diffeomorphic filling.
* `FurtherNotions.SurfaceGluing.exists_isOutwardArcBalls_iff_isDiffeomorphic`: the filling.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR RibbonGraphB Set Manifold
open DefectTQFT DefectTQFT.FRS DefectTQFT.RoundSphere FurtherTheory.FRSGluing
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace FurtherNotions.SurfaceGluing

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {H : DecoratedSurface C}
  {ι : Type} {sphere : ι → S2 → H.surface.carrier} {U U' : ι → C}

omit [Preadditive C] [BraidedCategory C] in
/-- The coordinates of a filling by balls are coordinates of every diffeomorphic filling. -/
theorem IsBallReading.comp_diffeomorph {B B' : DecoratedCobordism DecoratedSurface.empty H}
    {label : ι → Arrow C} {shape : unitSquare → ℝ × ℝ × ℝ}
    {Ψ : B.toBordismB.carrier → ι × (ℝ × ℝ × ℝ)} (h : IsBallReading sphere U U' label shape B Ψ)
    {ψ : B'.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ B.toBordismB.carrier}
    (hψ : CGP.IsBordismEquiv B'.toBordismB B.toBordismB ψ)
    (hfig : B'.graph.figure.map ψ = B.graph.figure) :
    IsBallReading sphere U U' label shape B' (Ψ ∘ ψ) := by
  have hd (x) := ψ.mdifferentiable (by simp) x
  have hc (x) (v : TangentSpace (𝓡∂ (2 + 1)) x) :
      mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (Ψ (ψ y)).2) x v =
        mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (Ψ y).2) (ψ x)
          (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ψ x v) :=
    mfderiv_comp_apply x (h.contMDiff.mdifferentiableAt (by simp)) (hd x) v
  refine ⟨fun i => (h.isOpen i).preimage ψ.continuous, h.injective.comp ψ.injective, ?_,
    h.contMDiff.comp ψ.contMDiff, fun x => (h.preserves (ψ x)).comp (hψ.1 x)
      (h.contMDiff.mdifferentiableAt (by simp)) (hd x), fun i u => ?_, ?_, ?_⟩
  · exact (ψ.surjective.range_comp Ψ).trans h.range_eq
  · exact (congrArg Ψ (hψ.apply_outEnd _)).trans (h.outEnd i u)
  · ext ⟨x, τ, ν, X⟩
    have key : ⟨x, τ, ν, X⟩ ∈ B'.graph.figure.1 ↔ ⟨ψ x, mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ψ x τ,
        mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ψ x ν, X⟩ ∈ B.graph.figure.1 := by
      rw [← hfig]
      refine ⟨fun hx => ⟨_, hx, rfl⟩, ?_⟩
      rintro ⟨⟨x', τ', ν', X'⟩, hx, e⟩
      obtain ⟨e1, e2⟩ := Sigma.mk.inj_iff.1 e
      obtain rfl := ψ.injective e1
      have hi := (ψ.mfderivToContinuousLinearEquiv (by simp) x').injective
      obtain ⟨e3, e4⟩ := Prod.mk.inj (eq_of_heq e2)
      obtain ⟨e5, rfl⟩ := Prod.mk.inj e4
      obtain rfl := hi e3
      obtain rfl := hi e5
      exact hx
    rw [key, h.figure_fst]
    simp only [mem_ofPred_eq, Function.comp_apply, hc]
  · ext ⟨w, f⟩
    have key : (w, f) ∈ B'.graph.figure.2 ↔ (ψ ∘ w, f) ∈ B.graph.figure.2 := by
      rw [← hfig]
      refine ⟨fun hx => ⟨_, hx, rfl⟩, ?_⟩
      rintro ⟨⟨w', f'⟩, hx, e⟩
      obtain ⟨e1, rfl⟩ := Prod.mk.inj e
      obtain rfl := ψ.injective.comp_left e1
      exact hx
    rw [key, h.figure_snd]
    rfl

/-- Fillings by balls with one arc directed outwards have coordinates in round balls. -/
theorem isOutwardArcBalls_iff_exists_isBallReading {θ : 𝟭 C ≅ 𝟭 C} {e : ∀ i, U i ≅ (U' i)ᘁ}
    {B : DecoratedCobordism DecoratedSurface.empty H} :
    SurfaceGluing.IsOutwardArcBalls k θ sphere e B ↔ B.weight = 0 ∧
      ∃ Ψ, IsBallReading sphere U U' (fun i => Arrow.mk (copairing k θ (e i))) sector B Ψ := by
  have hs : bentCoupon = sector := by
    funext q
    rw [sector_eq]
    rfl
  rw [← hs]
  exact ⟨fun ⟨h0, Ψ, h1, h2, h3, h4, h5, h6, h7, h8⟩ => ⟨h0, Ψ, h1, h2, h3, h4, h5, h6, h7, h8⟩,
    fun ⟨h0, Ψ, h1, h2, h3, h4, h5, h6, h7, h8⟩ => ⟨h0, Ψ, h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

/-- **The filling of round spheres by balls with one arc directed outwards.**  A surface that
consists of round spheres with marked points at the poles has such a filling, and the others are
those that are diffeomorphic to it. -/
theorem exists_isOutwardArcBalls_iff_isDiffeomorphic [Finite ι] (h : IsSpheres sphere U U')
    (θ : 𝟭 C ≅ 𝟭 C) (e : ∀ i, U i ≅ (U' i)ᘁ) :
    ∃ B : DecoratedCobordism DecoratedSurface.empty H, ∀ B',
      SurfaceGluing.IsOutwardArcBalls k θ sphere e B' ↔ B'.IsDiffeomorphic B := by
  obtain ⟨B, hw, Ψ, hB⟩ := exists_isBallReading_of_isSpheres h fun i => copairing k θ (e i)
  refine ⟨B, fun B' => isOutwardArcBalls_iff_exists_isBallReading.trans ⟨?_, ?_⟩⟩
  · rintro ⟨hw', Ψ', hB'⟩
    exact hB.isDiffeomorphic hB' h.surjective (hw.trans hw'.symm)
  · rintro ⟨ψ, hψ, hfig, hw'⟩
    exact ⟨hw'.trans hw, _, hB.comp_diffeomorph hψ hfig⟩

end FurtherNotions.SurfaceGluing

end
