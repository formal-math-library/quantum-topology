import Canon.Lemmas.Links2.Proofs.SingularHomology.EuclideanDegree
import Canon.Lemmas.Links2.SingularHomology.ChartDegree
import Canon.Other.Proofs.Lemmas.Manifold.Chart.Degree

/-!
# Local degrees in charts

The proofs read the degree at a point `y` of a singular chain of a manifold in a chart: up to chains
that miss `y` it comes from a chain of the domain of the chart, which has a degree in Euclidean
space.  Up to one sign for each dimension this is the official local degree in the chart, and the
same holds for the degree in an oriented atlas.

## Main results

* `Published2.Links.ChartDegree.exists_hasChartDegree_iff`: the degree in a chart.
* `Published2.Links.ChartDegree.exists_atlasDegree_eq`: the degree in an atlas.
-/

open AlgebraicTopology Published2.SingularHomology Published2.Links.SingularHomology

noncomputable section

namespace Published2.Links.ChartDegree

variable {M : Type} [TopologicalSpace M] {m : ℕ}
  {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (m + 1)))} {y : M}

/-- A chart is a chart of its domain, and some positively oriented simplex of the domain is
positively oriented in the manifold and in Euclidean space. -/
theorem exists_isPositiveSimplex_source (hy : y ∈ φ.source) :
    ∃ (χ : OpenPartialHomeomorph φ.source (EuclideanSpace ℝ (Fin (m + 1))))
      (τ : C(stdSimplex ℝ (Fin (m + 1 + 1)), φ.source)), IsPositiveSimplex χ ⟨y, hy⟩ τ ∧
        IsPositiveSimplex φ y ((Canon.subtypeInclusion φ.source).comp τ) ∧
        IsPositiveSimplex (.refl _) (φ y) ((Canon.chartMapOn φ).comp τ) := by
  have : Nonempty φ.source := ⟨⟨y, hy⟩⟩
  let χ := (φ.open_source.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).trans φ
  have hχ : (⟨y, hy⟩ : φ.source) ∈ χ.source := ⟨trivial, hy⟩
  obtain ⟨τ, a, t, hτ, hdet, -, ht, hyt⟩ := exists_isPositiveSimplex hχ
  have h1 : ∀ s, φ (τ s) = ∑ i, s i • a i := fun s => by
    rw [(hτ s).2]
    exact χ.right_inv (hτ s).1
  exact ⟨χ, τ, ⟨a, t, hτ, hdet, hχ, ht, hyt⟩,
    ⟨a, t, fun s => ⟨(hτ s).1.1, by rw [← h1]; exact (φ.left_inv (τ s).2).symm⟩, hdet, hy, ht, hyt⟩,
    ⟨a, t, fun s => ⟨trivial, h1 s⟩, hdet, trivial, ht, hyt⟩⟩

/-- The official degree of a chain in a chart is read off from a positively oriented simplex. -/
theorem hasChartDegree_iff_isNullAway {τ : Canon.SingularSimplex M (m + 1)}
    (hτ : IsPositiveSimplex φ y τ) {z : Canon.singularChains M (m + 1)} {k : ℤ} :
    HasChartDegree φ y (intEquiv M (m + 1) z) k ↔ Canon.IsNullAway {y} (z - k • τ.toChain) := by
  have h := hasChartDegree_iff (z := intEquiv M (m + 1) z) (k := k) hτ
  rw [← Finsupp.smul_single_one] at h
  rw [isNullAway_iff, map_sub, map_zsmul, intEquiv_toChain]
  exact h.trans sub_mem_relativeBoundaries_int.symm

/-- The boundary of a positively oriented simplex around a point misses the point. -/
theorem isCycleAway_of_isPositiveSimplex {τ : Canon.SingularSimplex M (m + 1)}
    (hτ : IsPositiveSimplex φ y τ) : Canon.IsCycleAway {y} τ.toChain := by
  obtain ⟨a, ha, t, b, hy, ht, hyt, hb, -, e⟩ := hτ.exists_affineSimplexOn
  rw [isCycleAway_iff, intEquiv_toChain]
  refine mem_relativeCycles_int.2 ?_
  change singularChainBoundary M (m + 1) (Finsupp.single (SingularSimplex.ofMap τ) 1) ∈ _
  rw [e]
  refine singularChainBoundary_single_affineSimplexOn_mem _ a ha 1 fun s ⟨i, hi⟩ hs => ?_
  have h1 : SingularSimplex.affine a s = SingularSimplex.affine a t := by
    rw [hyt, ← φ.right_inv (ha s)]
    exact congrArg φ hs
  rw [affine_injective_of_basis a b hb h1] at hi
  exact (ht i).ne' hi

/-- **Degree in a chart.** In every dimension there is a sign `ε` such that, for every chart of a
Hausdorff space and every point `y` of its domain, a chain has the degree `k` at `y` in the sense of
the proofs exactly when its official local degree at `y` in the chart is `ε k`. -/
theorem exists_hasChartDegree_iff (m : ℕ) : ∃ ε : ℤˣ, ∀ (M : Type) [TopologicalSpace M] [T2Space M]
    (φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (m + 1)))) (y : M) (_ : y ∈ φ.source)
    (z : Canon.singularChains M (m + 1)) (k : ℤ),
    Canon.HasChartDegree φ y z k ↔ HasChartDegree φ y (intEquiv M (m + 1) z) (ε * k) := by
  obtain ⟨ε, hε⟩ := EuclideanDegree.exists_degreeAt_eq m
  refine ⟨ε, fun M _ _ φ y hy z k => ?_⟩
  obtain ⟨χ, τ, hτχ, hτφ, hτ⟩ := exists_isPositiveSimplex_source hy
  have hpre : (Subtype.val : φ.source → M) ⁻¹' {y} = {⟨y, hy⟩} :=
    Set.ext fun p => (Subtype.ext_iff (a1 := p) (a2 := ⟨y, hy⟩)).symm
  have hχ : (⟨y, hy⟩ : φ.source) ∈ χ.source := by
    obtain ⟨-, -, -, -, h, -⟩ := hτχ
    exact h
  have key : ∀ k, Canon.HasChartDegree φ y z k →
      HasChartDegree φ y (intEquiv M (m + 1) z) (ε * k) := by
    rintro _ ⟨c, hc, hzc, rfl⟩
    have hcφ := isCycleAway_iff.1 (Canon.IsCycleAway.pushChain (B := {φ y}) (Canon.chartMapOn φ)
      (Canon.mapsTo_chartMapOn hy) hc)
    rw [hpre] at hc
    obtain ⟨d, hd⟩ := hτχ.isOrientationCycleAt.exists_homologousRel_zsmul m.succ_ne_zero _
      (mem_relativeCycles_int.1 (isCycleAway_iff.1 hc))
    have hcd := (hasChartDegree_iff_isNullAway hτχ).1
      ((hasChartDegree_iff_homologousRel hχ hτχ.isOrientationCycleAt).2 hd)
    rw [← hpre] at hcd
    have h1 := hcd.pushChain (B := {y}) (Canon.subtypeInclusion φ.source) fun p hp => hp
    have h2 := hcd.pushChain (B := {φ y}) (Canon.chartMapOn φ) (Canon.mapsTo_chartMapOn hy)
    rw [map_sub, map_zsmul, Canon.pushChain_toChain] at h1 h2
    have h3 : localDegree (φ y) ⟨_, hcφ⟩ = d :=
      (localDegree_eq_iff_homologousRel hτ.isOrientationCycleAt).2
        ((hasChartDegree_iff_homologousRel (Set.mem_univ _) hτ.isOrientationCycleAt).1
          ((hasChartDegree_iff_isNullAway hτ).2 h2))
    rw [(hε _ _).1 hcφ, h3, ← mul_assoc, Int.units_coe_mul_self, one_mul,
      hasChartDegree_iff_isNullAway hτφ]
    simpa using hzc.add h1
  refine ⟨key k, fun h => ?_⟩
  have hz : Canon.IsCycleAway {y} z := by
    have h1 := ((hasChartDegree_iff_isNullAway hτφ).1 h).isCycleAway
    have h2 := (isCycleAway_of_isPositiveSimplex hτφ).zsmul (ε * k)
    rw [Canon.IsCycleAway] at h1 h2 ⊢
    rw [map_sub] at h1
    simpa using add_mem h1 h2
  obtain ⟨l, hl⟩ := Canon.exists_hasChartDegree hy hz
  have hiff := fun k => hasChartDegree_iff_homologousRel (z := intEquiv M (m + 1) z) (k := k) hy
    hτφ.isOrientationCycleAt
  have hlk := (existsUnique_homologousRel_zsmul m.succ_ne_zero hτφ.isOrientationCycleAt
    (mem_relativeCycles_int.1 (isCycleAway_iff.1 hz))).unique ((hiff _).1 (key l hl)) ((hiff _).1 h)
  exact mul_left_cancel₀ ε.ne_zero hlk ▸ hl

/-- **Degree in an atlas.** In every dimension there is a sign `ε` such that, for every set of
charts of a Hausdorff space whose coordinate changes preserve the orientation, the degree of the
proofs of a chain at a point is `ε` times the official local degree. -/
theorem exists_atlasDegree_eq (m : ℕ) : ∃ ε : ℤˣ, ∀ (M : Type) [TopologicalSpace M] [T2Space M]
    (A : Set (OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (m + 1)))))
    (_ : Canon.ChangesPreserveOrientation A) (y : M) (z : Canon.singularChains M (m + 1)),
    Canon.atlasDegree A y z = ε * atlasDegree A y (intEquiv M (m + 1) z) := by
  obtain ⟨ε, hε⟩ := exists_hasChartDegree_iff m
  refine ⟨ε, fun M _ _ A hA y z => ?_⟩
  have hε' : ∀ φ ∈ A, ∀ k, HasChartDegree φ y (intEquiv M (m + 1) z) k →
      y ∈ φ.source ∧ Canon.HasChartDegree φ y z (ε * k) := fun φ _ k hk =>
    ⟨hk.mem_source, (hε M φ y hk.mem_source z _).2
      (by rwa [← mul_assoc, Int.units_coe_mul_self, one_mul])⟩
  by_cases h : ∃ k, ∃ φ ∈ A, y ∈ φ.source ∧ Canon.HasChartDegree φ y z k
  · obtain ⟨k, φ, hφ, hy, hk⟩ := h
    have h1 : atlasDegree A y (intEquiv M (m + 1) z) = ε * k :=
      atlasDegree_eq_of_forall hφ ((hε M φ y hy z k).1 hk) fun ψ hψ l hl => by
        obtain ⟨hyψ, hl⟩ := hε' ψ hψ l hl
        rw [hk.eq hy hyψ (hA φ hφ ψ hψ y ⟨hy, hyψ⟩) hl, ← mul_assoc, Int.units_coe_mul_self,
          one_mul]
    rw [Canon.atlasDegree_eq hA hφ hy hk, h1, ← mul_assoc, Int.units_coe_mul_self, one_mul]
  · have h1 : atlasDegree A y (intEquiv M (m + 1) z) = 0 :=
      dif_neg fun ⟨k, ⟨φ, hφ, hk⟩, _⟩ => h ⟨ε * k, φ, hφ, hε' φ hφ k hk⟩
    rw [h1, mul_zero]
    exact dif_neg h

end Published2.Links.ChartDegree
