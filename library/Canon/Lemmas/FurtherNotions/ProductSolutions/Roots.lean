/-
Square roots of the equations of the surface over the product cobordism.
-/
import Canon.InstantonFloer.CobordismSign
import Canon.Lemmas.InstantonFloer.CylinderData
import Canon.Lemmas.FurtherProofs.SingularCobordism.Collars

/-!
# Square roots over the product cobordism

Over the cylinder over a link in the three-sphere let the product metric be smooth on the double
cover which is branched along a local equation of the surface.  Then this equation has a smooth
square root on the cylinder over the double cover of the sphere.

## Main result

* `FurtherProofs.Orbifold.exists_isRootAt_cylinder`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold SingularInstanton

noncomputable section

namespace FurtherProofs.Orbifold

variable {n : ℕ} {Γ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {ζ : SimpleFunction}

/-- **Square roots** of the equations of the surface. -/
theorem exists_isRootAt_cylinder (hζ : IsDefiningFunction Γ ζ.toFun) (g : ConeMetric ζ)
    {U : Set (ℝ × ℍ[ℝ])} {ξ : ℝ → ℍ[ℝ] → ℂ} (hξ : IsSurfaceFunctionOn Γ.linkCylinder U ξ)
    (hQ : IsSmoothOnCover (fun _ x => productGram (g.gram x)) U ξ) {q : ℝ × DoubleCover ζ}
    (hq : (q.1, q.2.point) ∈ U) :
    ∃ f : ℝ × DoubleCover ζ → ℂ, (∀ᶠ z in 𝓝 q, ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ f z) ∧
      ∀ᶠ z in 𝓝 q, f z ^ 2 = ξ z.1 z.2.point := by
  obtain ⟨Q, h1, h2, h3, h4⟩ := hQ
  have h5 (y : DoubleCover ζ) : toQuaternion ((toConeSphere ζ).symm y.proj) = y.point :=
    congrArg Subtype.val ((toConeSphere ζ).apply_symm_apply y.proj)
  have h6 : IsCoverMetric (fun _ x => productGram (g.gram x)) U ξ Q :=
    ⟨h1, h2, fun {t x w} c hx hw => h3 t x w hx hw c, fun {t x w c z} hx => h4 t x w hx c z⟩
  have h7 := h6.isConformalAt_of_product isOpen_univ (fun _ hx => (hζ.2.1 _ hx).symm)
    (fun _ _ _ => rfl) hξ (p := (q.1, (toConeSphere ζ).symm q.2.proj)) (mem_univ _) (by rwa [h5])
  obtain ⟨f, hf⟩ := (q.2.isRootAt.prod q.1).exists_of_isConformalAt h7
  exact ⟨f, hf.eventually_contMDiffAt, hf.eventually_sq.mono fun z hz => hz.trans
    (congrArg (ξ z.1) (h5 z.2))⟩

end FurtherProofs.Orbifold
