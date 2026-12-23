/-
The index of a vector field is read off from any small affine simplex around the zero.
-/
import Canon.Lemmas.Links2.SingularHomology.LocalDegreePush
import Canon.Published2.VectorField.Index

/-!
# The index of a vector field at an isolated zero

The index of a vector field on `ℝⁿ` at an isolated zero is the local degree at the origin of the
field along any small positively oriented simplex around the zero.

## Main results

* `Published2.VectorField.hasIndexAt_iff_localDegree`
* `Published2.VectorField.exists_hasIndexAt`
* `Published2.VectorField.index_eq`: the case of a vector field on `ℝⁿ`, seen as a manifold.
-/

noncomputable section

namespace Published2.VectorField

open AlgebraicTopology Module Topology Set
open Published2.SingularHomology
open scoped Manifold

variable {n : ℕ} {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {p : EuclideanSpace ℝ (Fin n)} {w : C(stdSimplex ℝ (Fin (n + 1)), EuclideanSpace ℝ (Fin n))}
  {k : ℤ}

/-- Along an affine simplex around the zero the local degree of the field is the index, up to the
sign of the simplex. -/
theorem HasIndexAt.localDegree_eq (h : HasIndexAt v p k)
    {a : Fin (n + 1) → EuclideanSpace ℝ (Fin n)} {t : stdSimplex ℝ (Fin (n + 1))}
    {b : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} (hb : ∀ i, b i = a i.succ - a 0)
    (ht : ∀ i, 0 < t i) (hp : SingularSimplex.affine a t = p)
    (hw : ∀ s, w s = v (SingularSimplex.affine a s))
    (h0 : ∀ s, w s = 0 → SingularSimplex.affine a s = p)
    (hw' : Finsupp.single (SingularSimplex.ofMap w) 1 ∈ relativeCycles ℤ {0}ᶜ n) :
    localDegree 0 ⟨_, hw'⟩ =
      SignType.sign ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det b) * k := by
  obtain ⟨τ, u, ⟨a', t', hτ, hdet, -, ht', hp'⟩, hu, hu0, hk⟩ := h
  obtain ⟨b', hb', hbo'⟩ := exists_basis_of_det_pos hdet
  obtain ⟨ρ, hρ⟩ := exists_isPositiveSimplex
    (φ := OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n))) (y := 0) trivial
  have hτa : ∀ s, τ s = SingularSimplex.affine a' s := fun s => (hτ s).2
  have h1 : ∀ s, u s = v (SingularSimplex.affine a' s) := fun s => hτa s ▸ hu s
  have h2 : ∀ s, u s = 0 → SingularSimplex.affine a' s = p := fun s hs => hτa s ▸ hu0 s hs
  have hu' := single_mem_relativeCycles hb' ht' hp'.symm h1 h2
  have h3 : localDegree 0 ⟨_, hu'⟩ = k := by
    rw [localDegree_eq_iff_homologousRel hρ.isOrientationCycleAt, Finsupp.smul_single_one]
    exact (hasChartDegree_iff hρ).1 hk
  have h4 := sign_mul_localDegree_eq hb ht hp hw h0 hb' ht' hp'.symm h1 h2 hw' hu'
  rw [h3, sign_pos hbo', SignType.coe_one, one_mul] at h4
  rw [← h4, ← mul_assoc]
  rcases lt_or_gt_of_ne (Basis.isUnit_det (EuclideanSpace.basisFun (Fin n) ℝ).toBasis b).ne_zero
    with hlt | hlt
  · simp [sign_neg hlt]
  · simp [sign_pos hlt]

/-- The field along a small positively oriented simplex is a cycle relative to the complement of the
origin, and its local degree is the index. -/
theorem hasIndexAt_iff_localDegree {τ : C(stdSimplex ℝ (Fin (n + 1)), EuclideanSpace ℝ (Fin n))}
    (hτ : IsPositiveSimplex (OpenPartialHomeomorph.refl _) p τ) (hw : ∀ t, w t = v (τ t))
    (h0 : ∀ t, w t = 0 → τ t = p) :
    ∃ h : Finsupp.single (SingularSimplex.ofMap w) 1 ∈ relativeCycles ℤ {0}ᶜ n,
      ∀ k, HasIndexAt v p k ↔ localDegree 0 ⟨_, h⟩ = k := by
  obtain ⟨a, t, hta, hdet, -, ht, hp⟩ := id hτ
  obtain ⟨b, hb, hbo⟩ := exists_basis_of_det_pos hdet
  obtain ⟨ρ, hρ⟩ := exists_isPositiveSimplex
    (φ := OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n))) (y := 0) trivial
  have hτa : ∀ s, τ s = SingularSimplex.affine a s := fun s => (hta s).2
  have h1 : ∀ s, w s = v (SingularSimplex.affine a s) := fun s => hτa s ▸ hw s
  have h2 : ∀ s, w s = 0 → SingularSimplex.affine a s = p := fun s hs => hτa s ▸ h0 s hs
  have hw' := single_mem_relativeCycles hb ht hp.symm h1 h2
  refine ⟨hw', fun k => ⟨fun h => ?_, fun h => ⟨τ, w, hτ, hw, h0, (hasChartDegree_iff hρ).2 ?_⟩⟩⟩
  · rw [h.localDegree_eq hb ht hp.symm h1 h2 hw', sign_pos hbo, SignType.coe_one, one_mul]
  · rw [localDegree_eq_iff_homologousRel hρ.isOrientationCycleAt, Finsupp.smul_single_one] at h
    exact h

/-- The index is unique. -/
theorem HasIndexAt.unique {k' : ℤ} (h : HasIndexAt v p k) (h' : HasIndexAt v p k') : k = k' := by
  obtain ⟨τ, w, hτ, hw, h0, -⟩ := id h
  obtain ⟨_, h1⟩ := hasIndexAt_iff_localDegree hτ hw h0
  exact ((h1 k).1 h).symm.trans ((h1 k').1 h')

/-- There are small positively oriented simplices around every point. -/
theorem exists_isPositiveSimplex_mem {U : Set (EuclideanSpace ℝ (Fin n))} (hU : U ∈ 𝓝 p) :
    ∃ τ, IsPositiveSimplex (OpenPartialHomeomorph.refl _) p τ ∧ ∀ t, τ t ∈ U := by
  obtain ⟨τ, a, t, hτ, hdet, -, ht, hp⟩ := exists_isPositiveSimplex
    (φ := OpenPartialHomeomorph.ofSet (interior U) isOpen_interior) (mem_interior_iff_mem_nhds.2 hU)
  exact ⟨τ, ⟨a, t, fun s => ⟨trivial, (hτ s).2⟩, hdet, trivial, ht, hp⟩,
    fun s => (hτ s).2 ▸ interior_subset (hτ s).1⟩

/-- A vector field which is continuous near a point and has no other zeros there has an index. -/
theorem exists_hasIndexAt (hv : ∀ᶠ q in 𝓝 p, ContinuousAt v q) (h0 : ∀ᶠ q in 𝓝[≠] p, v q ≠ 0) :
    ∃ k, HasIndexAt v p k := by
  obtain ⟨τ, hτ, hU⟩ := exists_isPositiveSimplex_mem (hv.and (eventually_nhdsWithin_iff.1 h0))
  have hc : Continuous fun s => v (τ s) := continuous_iff_continuousAt.2 fun s =>
    (hU s).1.comp τ.continuous.continuousAt
  obtain ⟨h, hk⟩ := hasIndexAt_iff_localDegree (v := v) (w := ⟨_, hc⟩) hτ (fun _ => rfl)
    fun s hs => by_contra fun hne => (hU s).2 hne hs
  exact ⟨_, (hk _).2 rfl⟩

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The index of a vector field on a manifold is read in the preferred chart. -/
theorem index_eq_of_hasIndexAt {V : ∀ x : M, TangentSpace I x} {p : M}
    (h : HasIndexAt (VectorField.mpullbackWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I
      (extChartAt I p).symm V (range I)) (extChartAt I p p) k) : index I V p = k := by
  have h1 : ∃ k, HasIndexAt (VectorField.mpullbackWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I
    (extChartAt I p).symm V (range I)) (extChartAt I p p) k := ⟨k, h⟩
  rw [index, dif_pos h1]
  exact h1.choose_spec.unique h

/-- A vector field on `ℝⁿ` is represented by itself in the preferred charts. -/
theorem mpullbackWithin_extChartAt_self (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n)) : VectorField.mpullbackWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p).symm v
        (range 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) = v := by
  funext x
  rw [modelWithCornersSelf_coe, range_id]
  exact VectorField.mpullbackWithin_id (uniqueMDiffWithinAt_univ _)

/-- The index of a vector field on `ℝⁿ`. -/
theorem index_eq (h : HasIndexAt v p k) : index 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) v p = k := by
  refine index_eq_of_hasIndexAt ?_
  rw [mpullbackWithin_extChartAt_self]
  exact h

end Published2.VectorField

end
