/-
The surface of a morphism of linked balls read in four-space.
-/
import Canon.FoamCategories.Ball.Cobordism
import Canon.Lemmas.FloerLinks.Ball.SurfaceParam

/-!
# The positive pairs of a surface read in four-space

An injective immersion of the outer ball in four-space reads its surface as a parametrised surface
of four-space, with the positive bases going to the positive pairs.

## Main results

* `FloerLinks.Ball.exists_readSurface`: that parametrised surface.
* `FloerLinks.Ball.hasDerivWithinAt_read`: velocities of curves read in four-space.
-/

open Set Function Filter Module Manifold FoamCat
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerLinks.Ball

/-- Euclidean four-space. -/
private abbrev E₄ : Type := EuclideanSpace ℝ (Fin 4)

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W]

/-- **A surface read in four-space.** -/
theorem exists_readSurface (A : OrientedSurface (𝓡∂ 4) W) {J : W → E₄}
    (hJ : ContMDiff (𝓡∂ 4) (𝓡 4) ∞ J) (hJi : Injective J)
    (hJd : ∀ y, Injective (mfderiv (𝓡∂ 4) (𝓡 4) J y)) :
    ∃ (F C : Set E₄) (P : Set (E₄ × E₄ × E₄)),
      IsCompact F ∧ F = J '' A.carrier ∧ C = J '' A.boundary ∧ C ⊆ F ∧
      (∀ y (u v : TangentSpace (𝓡∂ 4) y),
        ((⟨y, u⟩, ⟨y, v⟩) : TangentBundle (𝓡∂ 4) W × TangentBundle (𝓡∂ 4) W) ∈ A.frames ↔
          (J y, (mfderiv (𝓡∂ 4) (𝓡 4) J y u : E₄), (mfderiv (𝓡∂ 4) (𝓡 4) J y v : E₄)) ∈ P) ∧
      ∀ z ∈ F, ∃ (D : Set (EuclideanSpace ℝ (Fin 2))) (e : EuclideanSpace ℝ (Fin 2) → E₄) (q : _),
        q ∈ D ∧ 0 ≤ q 0 ∧ e q = z ∧ LinkedBall.IsSurfaceParam F C P D e := by
  obtain ⟨S, _, _, _, _, _, oS, ι, hι, hιi, hιd, hc, hb, hf⟩ := A.exists_parametrization'
  set j : S → E₄ := J ∘ ι with hj
  have hjd : ∀ s w, (mfderiv (𝓡∂ 2) (𝓡 4) j s w : E₄) =
      (mfderiv (𝓡∂ 4) (𝓡 4) J (ι s) (mfderiv (𝓡∂ 2) (𝓡∂ 4) ι s w) : E₄) := fun s w =>
    DFunLike.congr_fun (mfderiv_comp s ((hJ _).mdifferentiableAt (by simp))
      ((hι s).mdifferentiableAt (by simp))) w
  have hd : ∀ s, Injective (mfderiv (𝓡∂ 2) (𝓡 4) j s) := fun s v w e =>
    hιd s (hJd _ ((hjd s v).symm.trans (Eq.trans e (hjd s w))))
  refine ⟨range j, j '' (𝓡∂ 2).boundary S, LinkedBall.positivePairs oS j,
    isCompact_range (hJ.comp hι).continuous, ?_, ?_, image_subset_range _ _, fun y u v => ?_,
    fun z hz => ?_⟩
  · rw [hc, ← range_comp]
  · rw [hb, image_image]
    rfl
  · rw [hf]
    constructor
    · rintro ⟨s, b, hbo, e⟩
      obtain rfl : y = ι s :=
        congrArg (fun p : TangentBundle (𝓡∂ 4) W × TangentBundle (𝓡∂ 4) W => p.1.proj) e
      simp only [Prod.mk.injEq, Bundle.TotalSpace.mk_inj] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨s, b, hbo, Prod.ext rfl (Prod.ext (hjd s _).symm (hjd s _).symm)⟩
    · rintro ⟨s, b, hbo, e⟩
      obtain rfl : y = ι s := hJi (congrArg Prod.fst e)
      refine ⟨s, b, hbo, ?_⟩
      have e1 : u = mfderiv (𝓡∂ 2) (𝓡∂ 4) ι s (b 0) :=
        hJd _ ((congrArg (fun p : E₄ × E₄ × E₄ => p.2.1) e).trans (hjd s _))
      have e2 : v = mfderiv (𝓡∂ 2) (𝓡∂ 4) ι s (b 1) :=
        hJd _ ((congrArg (fun p : E₄ × E₄ × E₄ => p.2.2) e).trans (hjd s _))
      rw [e1, e2]
  · obtain ⟨s, rfl⟩ := hz
    exact LinkedBall.exists_param_of_surface oS (hJ.comp hι) (hJi.comp hιi) hd s

omit [IsManifold (𝓡∂ 4) ∞ W] in
/-- The velocity of a curve read in four-space is the reading of its velocity. -/
theorem hasDerivWithinAt_read {J : W → E₄} (hJ : ContMDiff (𝓡∂ 4) (𝓡 4) ∞ J) {γ : ℝ → W}
    {A : Set ℝ} {t : ℝ} (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 4) γ A t) :
    HasDerivWithinAt (J ∘ γ)
      (mfderiv (𝓡∂ 4) (𝓡 4) J (γ t) (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 4) γ A t (1 : ℝ)) : E₄) A t := by
  have h := ((hJ _).mdifferentiableAt (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt t
    hγ.hasMFDerivWithinAt
  have h' : HasFDerivWithinAt (J ∘ γ)
      (((mfderiv (𝓡∂ 4) (𝓡 4) J (γ t)).comp
        (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 4) γ A t)) : ℝ →L[ℝ] E₄) A t :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 h
  exact HasFDerivWithinAt.hasDerivWithinAt (𝕜 := ℝ) (F := E₄) h'

end FloerLinks.Ball

end
