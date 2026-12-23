/-
The tangent planes and the ends of the surface of a link cobordism.
-/
import Canon.Lemmas.Lasagna.Twist.Handle.Exists.SurfaceOrientation

/-!
# The surface of a link cobordism

The surface of a link cobordism between the times `0` and `1` meets them in the two links, and a
map of the plane into the cobordism is tangent to it.

## Main results

* `Lasagna.mem_surface_levels`: the two ends.
* `Lasagna.mem_range_mfderiv_val`: the tangent planes.
-/

open scoped Manifold ContDiff Topology
open Function

noncomputable section

namespace Lasagna

/-- Space times time. -/
private abbrev E31 : Type := EuclideanSpace ℝ (Fin 3) × ℝ

variable {m m' : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
  {L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m'} {S : Knot.LinkCobordism L L'}

/-- A point of a cobordism at one of its levels. -/
theorem mem_surface_levels {x : EuclideanSpace ℝ (Fin 3)} :
    ((x, (0 : ℝ)) ∈ S.surface ↔ x ∈ L.carrier) ∧
      ((x, (1 : ℝ)) ∈ S.surface ↔ x ∈ L'.carrier) := by
  obtain ⟨ε, hε, hbot⟩ := S.bottom'
  obtain ⟨η, hη, htop⟩ := S.top'
  exact ⟨(and_iff_left ⟨le_rfl, zero_le_one⟩).trans ((hbot 0 hε).1 x),
    (and_iff_left ⟨zero_le_one, le_rfl⟩).trans ((htop 1 (by linarith)).1 x)⟩

/-- The derivatives of a map of the plane into a cobordism are tangent to its surface. -/
theorem mem_range_mfderiv_val [ChartedSpace (EuclideanHalfSpace 2) S.surface]
    (hι : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E31) ∞ (Subtype.val : S.surface → E31))
    (hinj : ∀ x : S.surface,
      Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E31) (Subtype.val : S.surface → E31) x))
    {Φ : ℝ × ℝ → E31} {q : ℝ × ℝ} {x : S.surface} (hΦ : DifferentiableAt ℝ Φ q)
    (hev : ∀ᶠ r in 𝓝 q, Φ r ∈ S.carrier) (hx : Φ q = x) (v : ℝ × ℝ) :
    ∃ u : EuclideanSpace ℝ (Fin 2),
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, E31) (Subtype.val : S.surface → E31) x :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] E31) u = fderiv ℝ Φ q v := by
  obtain ⟨V, χ, hχ, r, hr, hrx⟩ := S.exists_chart' x.1 x.2.1
  obtain ⟨g, hg⟩ := hχ.exists_coordinate (F := S.surface) (fun _ hy => hy.1) hι ⟨r, hr, hrx⟩
  obtain ⟨hgx, hgV, hgχ⟩ := hg.self_of_nhds
  obtain ⟨dv, hdv⟩ : ∃ dv : EuclideanSpace ℝ (Fin 2) →L[ℝ] E31,
      dv = mfderiv (𝓡∂ 2) 𝓘(ℝ, E31) (Subtype.val : S.surface → E31) x := ⟨_, rfl⟩
  have hdinj : Injective dv.toLinearMap := hdv ▸ hinj x
  set r' := Complex.equivRealProdCLM (g x)
  have hle : LinearMap.range dv.toLinearMap ≤
      LinearMap.range (fderiv ℝ χ r' : ℝ × ℝ →ₗ[ℝ] E31) := by
    rintro _ ⟨u, rfl⟩
    subst hdv
    exact ⟨_, (Knot.mfderiv_val_eq_of_coordinate (hgx.mdifferentiableAt (by simp))
      (hχ.differentiableAt hgV) (hg.mono fun y hy => hy.2.2) u).symm⟩
  have heq := Submodule.eq_of_le_of_finrank_eq hle (by
    rw [LinearMap.finrank_range_of_inj hdinj,
      LinearMap.finrank_range_of_inj (f := (fderiv ℝ χ r' : ℝ × ℝ →ₗ[ℝ] E31))
        (hχ.injective_fderiv hgV)]
    simp)
  have hmem : fderiv ℝ Φ q v ∈ LinearMap.range (fderiv ℝ χ r' : ℝ × ℝ →ₗ[ℝ] E31) :=
    hχ.fderiv_mem_range_of_eventually_mem hΦ hev hgV (hx.trans hgχ) v
  rw [← heq] at hmem
  obtain ⟨u, hu⟩ := hmem
  subst hdv
  exact ⟨u, hu⟩

end Lasagna

end
