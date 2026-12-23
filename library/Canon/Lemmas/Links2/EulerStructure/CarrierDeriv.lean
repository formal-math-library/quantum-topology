/-
The differential of a triangulation along the closed simplex carrying a point.
-/
import Canon.EulerStructure.Canonical

/-!
# The differential of a triangulation along a carrying simplex

A triangulation of a manifold is a homeomorphism, and only its restrictions to the closed simplices
have differentials.  In the directions of the smallest closed simplex containing a point, the
differential is the same for every closed simplex containing it.

* `Published2.EulerStructure.hasMFDerivWithinAt_closedFace_unique`: the derivative along a closed
  simplex is determined in the directions of the simplex.
* `Published2.EulerStructure.mfderivWithin_carrier`: the derivative along the smallest closed
  simplex is that along every other one.
-/

open scoped Manifold
open AbstractSimplicialComplex

namespace Published2.EulerStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Two maps that agree on the closed simplex spanned by `s` have the same derivative there, at a
point whose coordinates on `s` do not vanish, in the directions of the simplex. -/
theorem hasMFDerivWithinAt_closedFace_unique {n : ℕ} {s : Finset (Fin n)} {g g' : (Fin n → ℝ) → M}
    (hgg : ∀ y ∈ closedFace s, g y = g' y) {y : Fin n → ℝ} (hy : y ∈ closedFace s)
    (hpos : ∀ i ∈ s, y i ≠ 0) {L L' : (Fin n → ℝ) →L[ℝ] E}
    (hL : HasMFDerivWithinAt 𝓘(ℝ, Fin n → ℝ) I g (closedFace s) y L)
    (hL' : HasMFDerivWithinAt 𝓘(ℝ, Fin n → ℝ) I g' (closedFace s) y L')
    {v : Fin n → ℝ} (hv : ∀ i, i ∉ s → v i = 0) (hsum : ∑ i, v i = 0) : L v = L' v := by
  set γ : ℝ → Fin n → ℝ := fun t => y + t • v with hγ
  have hγ0 : γ 0 = y := by simp [hγ]
  have hγd : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, Fin n → ℝ) γ 0
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v) := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
    rw [one_smul] at h
    exact h.hasFDerivAt.hasMFDerivAt
  have hnear : γ ⁻¹' closedFace s ∈ nhds (0 : ℝ) := by
    have hcont : Continuous γ := by fun_prop
    have : ∀ i ∈ s, ∀ᶠ t in nhds (0 : ℝ), 0 < γ t i := by
      intro i hi
      have h0 : 0 < γ 0 i := by
        rw [hγ0]
        exact lt_of_le_of_ne (hy.1.1 i) (hpos i hi).symm
      exact ((continuous_apply i).comp hcont).continuousAt.eventually (lt_mem_nhds h0)
    filter_upwards [(Filter.eventually_all_finset s).2 this] with t ht
    refine ⟨⟨fun i => ?_, ?_⟩, fun i hi => ?_⟩
    · by_cases hi : i ∈ s
      · exact (ht i hi).le
      · simp [hγ, hv i hi, hy.2 i hi]
    · simp only [hγ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hsum, hy.1.2]
      simp
    · simp [hγ, hv i hi, hy.2 i hi]
  have h1 : HasMFDerivAt 𝓘(ℝ) I (g ∘ γ) 0
      (L.comp (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v)) :=
    (HasMFDerivWithinAt.comp (g := g) (x := (0 : ℝ)) (by rwa [hγ0]) hγd.hasMFDerivWithinAt
      (subset_refl (γ ⁻¹' closedFace s))).hasMFDerivAt hnear
  have h2 : HasMFDerivAt 𝓘(ℝ) I (g' ∘ γ) 0
      (L'.comp (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v)) :=
    (HasMFDerivWithinAt.comp (g := g') (x := (0 : ℝ)) (by rwa [hγ0]) hγd.hasMFDerivWithinAt
      (subset_refl (γ ⁻¹' closedFace s))).hasMFDerivAt hnear
  have h3 : g ∘ γ =ᶠ[nhds 0] g' ∘ γ := Filter.eventually_of_mem hnear fun t ht => hgg _ ht
  have h4 := hasMFDerivAt_unique h1 (h2.congr_of_eventuallyEq h3)
  have h5 : L ((1 : ℝ) • v) = L' ((1 : ℝ) • v) := congrArg (fun A : ℝ →L[ℝ] E => A 1) h4
  rwa [one_smul] at h5

/-- At a point `y` of the closed simplex spanned by `s`, and in the directions of the smallest
closed simplex containing `y`, the derivative of a triangulation along the smallest simplex is its
derivative along `s`. -/
theorem mfderivWithin_carrier (T : TriangulationB M) {s : Finset (Fin T.numVertices)}
    (hs : s ∈ T.complex.faces) {g : (Fin T.numVertices → ℝ) → M}
    (hg : ∀ y : T.complex.stdRealization,
      (y : Fin T.numVertices → ℝ) ∈ closedFace s → g y = T.toHomeomorph y)
    (y : T.complex.stdRealization) (hys : (y : Fin T.numVertices → ℝ) ∈ closedFace s)
    {L : (Fin T.numVertices → ℝ) →L[ℝ] E}
    (hL : HasMFDerivWithinAt 𝓘(ℝ, Fin T.numVertices → ℝ) I g (closedFace s) y L)
    {v : Fin T.numVertices → ℝ} (hv : ∀ i, (y : Fin T.numVertices → ℝ) i = 0 → v i = 0)
    (hsum : ∑ i, v i = 0) :
    (mfderivWithin 𝓘(ℝ, Fin T.numVertices → ℝ) I
      (Function.extend Subtype.val T.toHomeomorph fun _ => T.toHomeomorph y)
      (closedFace (Finset.univ.filter fun i => (y : Fin T.numVertices → ℝ) i ≠ 0))
      (y : Fin T.numVertices → ℝ) : (Fin T.numVertices → ℝ) →L[ℝ] E) v = L v := by
  set t : Finset (Fin T.numVertices) :=
    Finset.univ.filter fun i => (y : Fin T.numVertices → ℝ) i ≠ 0 with ht
  have hmem : ∀ i, i ∉ t → (y : Fin T.numVertices → ℝ) i = 0 := fun i hi => by
    by_contra h
    exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩)
  have hts : t ⊆ s := fun i hi => by
    by_contra h
    exact (Finset.mem_filter.1 hi).2 (hys.2 i h)
  have hsub : closedFace t ⊆ closedFace s := fun w hw =>
    ⟨hw.1, fun i hi => hw.2 i fun h => hi (hts h)⟩
  have hyt : (y : Fin T.numVertices → ℝ) ∈ closedFace t := ⟨hys.1, hmem⟩
  set e : (Fin T.numVertices → ℝ) → M :=
    Function.extend Subtype.val T.toHomeomorph fun _ => T.toHomeomorph y with he
  have heg : ∀ w ∈ closedFace t, e w = g w := fun w hw => by
    have hwr : w ∈ T.complex.stdRealization := Set.mem_biUnion hs (hsub hw)
    rw [hg ⟨w, hwr⟩ (hsub hw)]
    exact Subtype.val_injective.extend_apply T.toHomeomorph _ (⟨w, hwr⟩ : T.complex.stdRealization)
  have hLe : HasMFDerivWithinAt 𝓘(ℝ, Fin T.numVertices → ℝ) I e (closedFace t) y L :=
    (hL.mono hsub).congr_of_eventuallyEq (Filter.eventually_of_mem self_mem_nhdsWithin heg)
      (heg _ hyt)
  exact hasMFDerivWithinAt_closedFace_unique heg hyt (fun i hi => (Finset.mem_filter.1 hi).2)
    hLe.mdifferentiableWithinAt.hasMFDerivWithinAt (hL.mono hsub) (fun i hi => hv i (hmem i hi))
    hsum

end Published2.EulerStructure
