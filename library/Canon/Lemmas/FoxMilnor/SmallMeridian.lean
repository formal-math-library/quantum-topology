/-
Small chart meridians carry the first homology of the complement, when a chart tube does.
-/
import Canon.Lemmas.FoxMilnor.Meridian
import Canon.Lemmas.FundamentalGroup.FreeLoop

/-!
# Small meridians of a chart tube that carries the first homology

Let `Φ` be a flat chart of a pair `(S, Z)` with values in `ℝᵏ⁺²`, carrying `Z` onto the
coordinate `k`-plane, and suppose that the chart image contains a tube `T₀ × {‖z‖ < δ}` whose
punctured part maps onto the first integral homology of the complement of `Z`.  By
`FoxMilnor.exists_eq_zsmul_loopClass_of_surjective_chart_tube` every chart meridian of the tube
generates that homology group.  Hence every point of `Z` in the tube has, in each of its
neighbourhoods, a meridian circle whose inclusion in the complement of `Z` is surjective on the
first integral homology (`FoxMilnor.exists_surjective_homology_circle_of_surjective_chart_tube`).
This is the form in which the vanishing of the rational homology of the complement of a locally
flat submanifold in the top degrees takes the tube
(`Canon.Lemmas.Duality.EndVanishing`).
-/

open Set Metric Topology CategoryTheory AlgebraicTopology

namespace FoxMilnor

variable {k : ℕ} {S : Type} [TopologicalSpace S] {Z : Set S}

/-- **A circle map is surjective on first homology when its loop generates.**  If every class
of the first integral homology of `A` is an integral multiple of the homology class of an
element of the fundamental group that represents the circle map `μ`, then `μ` is surjective on
first integral homology. -/
theorem surjective_homology_circle_of_forall_exists_zsmul_loopClass {A : Type}
    [TopologicalSpace A] (μ : C(Circle, A))
    (h : ∀ c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of A),
      ∃ i : ℤ, c = i • Hurewicz.loopClass (A₀ := ModuleCat.of ℤ ℤ) (LinearEquiv.refl ℤ ℤ)
        (μ ((ContinuousMap.id Circle) 1))
        (Additive.ofMul (FundamentalGroup.map μ ((ContinuousMap.id Circle) 1)
          (FundamentalGroup.circleClass (ContinuousMap.id Circle))))) :
    Function.Surjective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom μ)).hom := by
  intro c
  obtain ⟨i, rfl⟩ := h c
  refine ⟨i • Hurewicz.loopClass (A₀ := ModuleCat.of ℤ ℤ) (LinearEquiv.refl ℤ ℤ)
    ((ContinuousMap.id Circle) 1)
    (Additive.ofMul (FundamentalGroup.circleClass (ContinuousMap.id Circle))), ?_⟩
  rw [map_zsmul, Hurewicz.loopClass_map]
  rfl

/-- **Small meridians of a chart tube that carries the first homology.**  Let `Φ` be a chart of
a space `S` with values in `ℝᵏ⁺²` that carries a subset `Z` onto the coordinate `k`-plane.  Let
`T₀` be a convex subset of `ℝᵏ` and `δ` a radius such that the chart image contains the tube
`T₀ × {‖z‖ < δ}`, in the adapted coordinates, and suppose that the punctured tube lies in the
complement of `Z` and that its inclusion is surjective on first integral homology.  Then for
every point `x` of `Z` whose image lies in the tube, every neighbourhood `N` of `x` contains
the image of a circle map into the complement of `Z` that is surjective on first integral
homology: a chart meridian of small radius. -/
theorem exists_surjective_homology_circle_of_surjective_chart_tube
    (Φ : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin (k + 2))))
    (hΦ : Φ '' (Φ.source ∩ Z) = Φ.target ∩ TopManifold.coordPlane (k + 2) k)
    {T₀ : Set (EuclideanSpace ℝ (Fin k))} (hT₀ : Convex ℝ T₀) {δ : ℝ}
    (hT : flatCoord k '' (T₀ ×ˢ ball (0 : ℂ) δ) ⊆ Φ.target)
    (hsub : Φ.symm '' (flatCoord k '' (T₀ ×ˢ ball (0 : ℂ) δ) \
      TopManifold.coordPlane (k + 2) k) ⊆ Zᶜ)
    (hsurj : Function.Surjective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).map (SingularHomology.subspaceInclusion hsub)).hom)
    {x : S} (hx : x ∈ Φ.source) (hxZ : x ∈ Z)
    (hxT : Φ x ∈ flatCoord k '' (T₀ ×ˢ ball (0 : ℂ) δ)) {N : Set S} (hN : N ∈ 𝓝 x) :
    ∃ μ : C(Circle, ↥Zᶜ), (∀ u, ((μ u : ↥Zᶜ) : S) ∈ N) ∧
      Function.Surjective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom μ)).hom := by
  -- the adapted coordinates of the point `Φ x` of the coordinate plane
  obtain ⟨⟨a, z₀⟩, ⟨ha, hz₀⟩, haz⟩ := hxT
  have hz₀δ : ‖z₀‖ < δ := mem_ball_zero_iff.1 hz₀
  have hδ : 0 < δ := lt_of_le_of_lt (norm_nonneg z₀) hz₀δ
  have hplane : Φ x ∈ TopManifold.coordPlane (k + 2) k :=
    (TopManifold.mem_iff_of_image_source_inter_eq Φ hΦ hx).1 hxZ
  obtain rfl : z₀ = 0 := by
    rw [← haz] at hplane
    exact flatCoord_mem_coordPlane.1 hplane
  -- the normal disc at `a` is carried into `N` near its centre
  have hc : ContinuousAt (fun z : ℂ => Φ.symm (flatCoord k (a, z))) 0 := by
    have h1 : ContinuousAt Φ.symm (flatCoord k (a, (0 : ℂ))) :=
      Φ.continuousAt_symm (hT ⟨(a, 0), ⟨ha, hz₀⟩, rfl⟩)
    exact h1.comp (f := fun z : ℂ => flatCoord k (a, z))
      ((flatCoord k).continuous.comp (by fun_prop)).continuousAt
  have hx0 : Φ.symm (flatCoord k (a, (0 : ℂ))) = x := by
    rw [haz]
    exact Φ.left_inv hx
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hc.preimage_mem_nhds (by rw [hx0]; exact hN))
  -- a meridian of small radius
  set ρ : ℝ := min ε δ / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρε : ρ < ε := lt_of_lt_of_le (half_lt_self (lt_min hε hδ)) (min_le_left _ _)
  have hρδ : ρ < δ := lt_of_lt_of_le (half_lt_self (lt_min hε hδ)) (min_le_right _ _)
  have hζ : ((ρ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hρ0.ne'
  have hnorm : ‖((ρ : ℝ) : ℂ)‖ = ρ := by
    rw [Complex.norm_real, Real.norm_of_nonneg hρ0.le]
  have hdisc : ∀ z : ℂ, ‖z‖ ≤ ‖((ρ : ℝ) : ℂ)‖ → flatCoord k (a, z) ∈ Φ.target := fun z hz =>
    hT ⟨(a, z), ⟨ha, mem_ball_zero_iff.2 (lt_of_le_of_lt (hz.trans hnorm.le) hρδ)⟩, rfl⟩
  obtain ⟨μ, hμ⟩ := exists_meridianCircle Φ hΦ a hζ hdisc
  refine ⟨μ, fun u => ?_, ?_⟩
  · rw [hμ u]
    refine hball (mem_ball_zero_iff.2 ?_)
    rw [norm_mul, Circle.norm_coe, mul_one, hnorm]
    exact hρε
  · exact surjective_homology_circle_of_forall_exists_zsmul_loopClass μ fun c =>
      exists_eq_zsmul_loopClass_of_surjective_chart_tube Φ hT₀ hT hsub hsurj ha hζ
        (by rw [hnorm]; exact hρδ) μ hμ
        ((FundamentalGroup.representsLoop_circleClass (ContinuousMap.id Circle)).map μ) c

end FoxMilnor
