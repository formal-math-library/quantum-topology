/-
Coordinates of a change of PL charts along a ray.
-/
import Canon.Lemmas.HandleCalculus.LineField.Transition

/-!
# Signs along rays

A change of PL cubes is affine on finitely many polyhedral pieces, so each of its coordinates has
a sign on a small initial piece of every ray.

## Main results

* `HandleCalculus.LineField.eventually_sign_along_ray`: the sign.
-/

noncomputable section

open Set Filter Topology Geometry Geometry.SimplicialComplex

namespace HandleCalculus.LineField

/-- An affine function keeps a sign on a small initial piece of a ray. -/
theorem eventually_sign_affine {n : ℕ} (l : (Fin n → ℝ) →ᵃ[ℝ] ℝ) (d : Fin n → ℝ) :
    (∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ l (t • d)) ∨ ∀ᶠ t in 𝓝[>] (0 : ℝ), l (t • d) < 0 := by
  have he : ∀ t : ℝ, l (t • d) = t * l.linear d + l 0 := fun t => by
    have h := congrFun (AffineMap.decomp l) (t • d)
    simpa [map_smul] using h
  simp_rw [he]
  have hlim : Tendsto (fun t : ℝ => t * l.linear d + l 0) (𝓝[>] 0) (𝓝 (l 0)) :=
    (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  rcases lt_trichotomy (l 0) 0 with h | h | h
  · exact .inr (hlim.eventually (Iio_mem_nhds h))
  · rcases le_or_gt 0 (l.linear d) with hb | hb
    · exact .inl (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) => by
        rw [h, add_zero]; exact mul_nonneg ht.le hb)
    · exact .inr (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) => by
        rw [h, add_zero]; exact mul_neg_of_pos_of_neg ht hb)
  · exact .inl ((hlim.eventually (Ioi_mem_nhds h)).mono fun _ => le_of_lt)

/-- A coordinate of a change of PL cubes keeps a sign on a small initial piece of a ray. -/
theorem eventually_sign_along_ray {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    {g g' : (Fin n → ℝ) → E} (hg : IsPLEmbeddingOn (Icc (-1) 1) g)
    (hg' : IsPLEmbeddingOn (Icc (-1) 1) g') {U : Set (Fin n → ℝ)} (hU : IsOpen U) (h0 : 0 ∈ U)
    (hUc : U ⊆ Icc (-1) 1) (hUm : MapsTo g U (g' '' Icc (-1) 1)) (d : Fin n → ℝ) (j : Fin n) :
    (∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ Function.invFunOn g' (Icc (-1) 1) (g (t • d)) j) ∨
      ∀ᶠ t in 𝓝[>] (0 : ℝ), Function.invFunOn g' (Icc (-1) 1) (g (t • d)) j ≤ 0 := by
  obtain ⟨m, C, A, hCA⟩ := exists_pieces hg hg'
  obtain ⟨hcover, heq⟩ := hCA U hU hUc hUm
  have hmem : ∀ᶠ t in 𝓝[>] (0 : ℝ), t • d ∈ U :=
    ((Continuous.tendsto' (by fun_prop) (0 : ℝ) (0 : Fin n → ℝ) (by simp)).eventually_mem
      (hU.mem_nhds h0)).filter_mono nhdsWithin_le_nhds
  by_cases hex : ∃ i, ∀ l ∈ C i, ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ l (t • d)
  · obtain ⟨i, hi⟩ := hex
    have hin := hmem.and ((Finset.eventually_all (C i)).2 hi)
    have hA : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        Function.invFunOn g' (Icc (-1) 1) (g (t • d)) j =
          ((LinearMap.proj j).toAffineMap.comp (A i) : (Fin n → ℝ) →ᵃ[ℝ] ℝ) (t • d) :=
      hin.mono fun t ht => congrFun (heq i _ ht.1 ht.2) j
    rcases eventually_sign_affine ((LinearMap.proj j).toAffineMap.comp (A i)) d with h | h
    · exact .inl ((hA.and h).mono fun t ht => ht.1 ▸ ht.2)
    · exact .inr ((hA.and h).mono fun t ht => ht.1 ▸ ht.2.le)
  · push Not at hex
    have hneg : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, ∃ l ∈ C i, l (t • d) < 0 := by
      rw [eventually_all]
      intro i
      obtain ⟨l, hl, hne⟩ := hex i
      rcases eventually_sign_affine l d with h | h
      · obtain ⟨t, ht, ht'⟩ := (hne.and_eventually h).exists
        linarith
      · exact h.mono fun t ht => ⟨l, hl, ht⟩
    obtain ⟨t, ht, htn⟩ := (hmem.and hneg).exists
    obtain ⟨i, hi⟩ := hcover _ ht
    obtain ⟨l, hl, hlt⟩ := htn i
    exact absurd (hi l hl) (not_le.2 hlt)

end HandleCalculus.LineField

end
