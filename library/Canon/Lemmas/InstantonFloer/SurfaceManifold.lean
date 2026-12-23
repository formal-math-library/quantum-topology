/-
Surfaces in `ℝ × S³` as manifolds.
-/
import Canon.Lemmas.InstantonFloer.SurfaceTangent
import Canon.Lemmas.Links3.Manifold.LevelSubmanifold

/-!
# Surfaces in `ℝ × S³` as manifolds

A surface in `ℝ × S³` is a submanifold of `ℝ × ℍ`: near each of its points it is given there by the
defining function and the length.

## Main results

* `SingularInstanton.IsSurface.exists_equation`: the equation.
* `SingularInstanton.IsSurface.exists_isEmbeddedSubmanifold`: the submanifold.
-/

open scoped Quaternion ContDiff Topology Manifold RealInnerProductSpace
open Set Filter Function

noncomputable section

namespace SingularInstanton

variable {S : Set (ℝ × ℍ[ℝ])}

/-- Near each of its points a surface is the set of zeros of a function on `ℝ × ℍ` whose derivative
is onto there. -/
theorem IsSurface.exists_equation (hS : IsSurface S) {p : ℝ × ℍ[ℝ]} (hp : p ∈ S) :
    ∃ (f : ℝ × ℍ[ℝ] → ℂ × ℝ) (O : Set (ℝ × ℍ[ℝ])), IsOpen O ∧ p ∈ O ∧ ContDiffOn ℝ ∞ f O ∧
      (∀ q ∈ O, q ∈ S ↔ f q = 0) ∧ Surjective (fderiv ℝ f p) := by
  have hp1 := hS.1 p hp
  have hp2 : p.2 ≠ 0 := fun h0 => by simp [h0] at hp1
  obtain ⟨U, ζ, hU, hζ⟩ := hS.2 p.1 p.2 hp1
  have hO := isOpen_overCylinder hζ.1
  have hpO : p ∈ overCylinder U := ⟨hp2, by rwa [toCylinder_of_norm_eq_one hp1]⟩
  set g : ℝ × ℍ[ℝ] → ℂ := fun q => ζ q.1 (‖q.2‖⁻¹ • q.2)
  have hg : ContDiffOn ℝ ∞ g (overCylinder U) := hζ.2.1
  have hg1 := (hg.contDiffAt (hO.mem_nhds hpO)).differentiableAt (by simp)
  refine ⟨fun q => (g q, ‖q.2‖ ^ 2 - 1), overCylinder U, hO, hpO,
    hg.prodMk (((contDiff_norm_sq ℝ).comp_contDiffOn contDiffOn_snd).sub contDiffOn_const),
    fun q hq => ?_, ?_⟩
  · have h1 (h : ‖q.2‖ = 1) : q ∈ S ↔ g q = 0 := by
      have h2 := hq.2
      rw [toCylinder_of_norm_eq_one h] at h2
      simpa [g, h] using (hζ.2.2.1 q.1 q.2 h h2).symm
    refine ⟨fun h => Prod.ext ((h1 (hS.1 q h)).1 h) (by simp [hS.1 q h]), fun h => ?_⟩
    exact (h1 ((pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1
      (sub_eq_zero.1 (congrArg Prod.snd h)))).2 (congrArg Prod.fst h)
  -- the defining function is constant on the rays
  have hr : fderiv ℝ g p (0, p.2) = 0 := by
    have h1 : HasDerivAt (fun s : ℝ => (p.1, (1 + s) • p.2)) ((0 : ℝ), p.2) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) p.1).prodMk
        (((hasDerivAt_id (0 : ℝ)).const_add 1).smul_const p.2)
    refine (hg1.hasFDerivAt.comp_hasDerivAt_of_eq 0 h1 (by simp)).unique
      ((hasDerivAt_const (0 : ℝ) (g p)).congr_of_eventuallyEq ?_)
    filter_upwards [lt_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with s hs
    simp only [Function.comp_apply, g, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ 1 + s),
      hp1, mul_one, smul_smul, inv_mul_cancel₀ (by linarith : 1 + s ≠ 0), inv_one]
  have hf' := hg1.hasFDerivAt.prodMk ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).norm_sq.sub_const 1)
  rw [hf'.fderiv]
  rintro ⟨z, r⟩
  obtain ⟨c, rfl⟩ := hζ.2.2.2 p ⟨hp, hU⟩ z
  let v := ofComponents p c
  have h1 : fderiv ℝ g p v = surfaceDeriv ζ p c := (surfaceDeriv_eq_fderiv hp1 hg1 c).symm
  refine ⟨v + ((r - 2 * ⟪p.2, v.2⟫) / 2) • ((0 : ℝ), p.2), Prod.ext ?_ ?_⟩
  · exact ((fderiv ℝ g p).map_add _ _).trans (by rw [map_smul, hr, smul_zero, add_zero, h1])
  · simp [inner_add_right, inner_smul_right, hp1]
    ring

/-- **Surfaces are submanifolds** of `ℝ × ℍ`. -/
theorem IsSurface.exists_isEmbeddedSubmanifold (hS : IsSurface S) :
    ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) S) (_ : IsManifold (𝓡 2) ∞ S),
      Manifold.IsEmbeddedSubmanifold (𝓡 2) 𝓘(ℝ, ℝ × ℍ[ℝ]) (Subtype.val : S → ℝ × ℍ[ℝ]) := by
  refine Published3.exists_isEmbeddedSubmanifold_of_equations (F := ℂ × ℝ) (k := 2)
    (by simp [Complex.finrank_real_complex, Quaternion.finrank_eq_four])
    (fun p _ => BoundarylessManifold.isInteriorPoint' p) fun p hp => ?_
  obtain ⟨f, O, hO, hpO, hf, hfS, hs⟩ := hS.exists_equation hp
  refine ⟨f, ?_, by rwa [mfderiv_eq_fderiv]⟩
  filter_upwards [hO.mem_nhds hpO] with q hq
  exact ⟨(hf.contDiffAt (hO.mem_nhds hq)).contMDiffAt, hfS q hq⟩

end SingularInstanton
