/-
A disc glued to an annulus, as a gluing of polarised manifolds.
-/
import Canon.Lemmas.Bordism.CylinderEnds
import Canon.Lemmas.Manifold.LocalCohomology.BumpForm
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.GluedDiscs

/-!
# A disc glued to an annulus

The boundary of the disc is in the `B`-representation, that of the annulus in the
`A`-representation.  The length form of the circle is a residual field of the annulus.

## Main results

* `FurtherTheorems.BVBFVGluing.exists_gluedAnnulus`
-/

open scoped Manifold ContDiff
open BVBFV Manifold Set

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.BVBFVGluing

variable {n : ℕ}

/-- A manifold with its whole boundary in the `A`-representation. -/
abbrev allA (P : PolarisedManifold n) : PolarisedManifold n :=
  { P with
    aPart := univ
    isClopen_aPart := isClopen_univ }

/-- If the whole boundary of the second piece is put in the `A`-representation, and the first has
none in it, the glued manifold has its boundary in the `A`-representation. -/
def glueAllA {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
    (h : range G.seam₁ = univ) : BoundaryGluing P₁ (allA P₂) (allA P) :=
  { G with
    seam₂_spec := ⟨G.seam₂_spec.1, G.seam₂_spec.2.1, G.seam₂_spec.2.2.1, G.seam₂_spec.2.2.2.1,
      subset_univ _⟩
    outer_spec := ⟨G.outer_spec.1, G.outer_spec.2.1, G.outer_spec.2.2.1, G.outer_spec.2.2.2.1, by
      refine (eq_univ_of_forall fun z => ?_).symm
      obtain ⟨y, hy, -⟩ | ⟨y, -, hy⟩ := G.outer_spec.2.2.1.le (mem_range_self z)
      · exact absurd (h ▸ mem_univ y) hy
      · exact Or.inr ⟨y, mem_univ _, hy⟩⟩ }

/-- A cylinder carries a closed form with an integral over its incoming end. -/
theorem exists_form_cylinder (M : BordismB.ClosedOrientedManifold n) (x : M.carrier) :
    ∃ β : (z : (BordismB.cylinder M).carrier) → TangentSpace (𝓡∂ (n + 1)) z [⋀^Fin n]→L[ℝ] ℝ,
      IsSmoothForm (𝓡∂ (n + 1)) β ∧ Manifold.extDeriv (𝓡∂ (n + 1)) β = 0 ∧
        integral (𝓡 n) M.orientation
          (pullback (𝓡 n) (𝓡∂ (n + 1)) (BordismB.cylinder M).inEnd β) ≠ 0 := by
  obtain ⟨θ, -, hθ, -, -, -, -, hne⟩ := LocalCohomology.exists_integral_ne_zero M.orientation
    finrank_euclideanSpace_fin.symm isOpen_univ (mem_univ x) (by
      rw [(isOpen_extChartAt_target x).interior_eq]
      exact mem_extChartAt_target x)
  have hπ : ContMDiff (𝓡∂ (n + 1)) (𝓡 n) ∞ (Prod.snd ∘ BordismB.cylinderDiffeomorph M) :=
    contMDiff_snd.comp (BordismB.cylinderDiffeomorph M).contMDiff
  have h0 : Manifold.extDeriv (𝓡 n) θ = 0 := eq_zero_of_finrank_lt (by simp) _
  refine ⟨pullback (𝓡∂ (n + 1)) (𝓡 n) (Prod.snd ∘ BordismB.cylinderDiffeomorph M) θ,
    hθ.pullback hπ, (extDeriv_pullback hθ hπ).trans (h0 ▸ rfl), ?_⟩
  rw [← pullback_comp (hπ.mdifferentiable (by simp))
    ((BordismB.cylinder M).contMDiff_inEnd.mdifferentiable (by simp)),
    show (Prod.snd ∘ BordismB.cylinderDiffeomorph M) ∘ (BordismB.cylinder M).inEnd = id from
      funext fun x => congrArg Prod.snd (BordismB.inEnd_cylinder_apply M x), pullback_id]
  exact hne

/-- **A disc is glued to an annulus.** -/
theorem exists_gluedAnnulus : ∃ (P₁ P₂ P : PolarisedManifold 1) (G : BoundaryGluing P₁ P₂ P)
    (β : P₂.closedB 1) (x : P₁.M), PreconnectedSpace P₁.M ∧ P₁.aPart = ∅ ∧
      (𝓡∂ (1 + 1)).IsInteriorPoint x ∧ integral (𝓡 1) G.seamOrientation
        (pullback (𝓡 1) (𝓡∂ (1 + 1)) (P₂.incl ∘ G.seam₂) β.1.1) ≠ 0 := by
  obtain ⟨X, j₁, j₂, h⟩ := BordismB.exists_isGluing BordismB.disc
    (BordismB.cylinder BordismB.circle)
  have := BordismB.connectedSpace_disc
  obtain ⟨β, hβ, hd, hne⟩ := exists_form_cylinder BordismB.circle (1 : Circle)
  obtain ⟨x, hx⟩ := ((𝓡∂ (1 + 1)).dense_interior (M := BordismB.disc.carrier)).nonempty
  have hs : range (ofIsGluing h).seam₁ = univ := eq_univ_of_forall <| by
    rintro (y | y)
    exacts [isEmptyElim y, ⟨y, rfl⟩]
  exact ⟨_, _, _, glueAllA (ofIsGluing h) hs, ⟨⟨β, hβ, fun y hy => absurd (mem_univ y) hy⟩, LinearMap.mem_ker.2 hd⟩, x,
    inferInstanceAs (PreconnectedSpace BordismB.disc.carrier),
    range_eq_empty_iff.2 inferInstance, hx, hne⟩

end FurtherTheorems.BVBFVGluing

end
