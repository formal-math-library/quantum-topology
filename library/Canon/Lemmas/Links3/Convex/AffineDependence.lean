/-
Affine dependences of finite families of points of a real vector space.
-/
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Linarith

/-!
# Affine dependences

For points `p j` of a real vector space, `j` in a finite type, an affine dependence is a family of
coefficients `w j` with `∑ j, w j = 0` and `∑ j, w j • p j = 0`.

## Main results

* `Published3.AffineDependence.exists_weights`,
  `Published3.AffineDependence.sum_smul_mem_convexHull`: the convex hull of the points with labels
  in a set.
* `Published3.AffineDependence.affineIndependent_diff`: if, up to a factor, a set of labels carries
  only one affine dependence, it becomes affinely independent when a label with a coefficient other
  than zero is left out.
* `Published3.AffineDependence.exists_affineMap_eq`: affine functions with given values on affinely
  independent points.
-/

namespace Published3.AffineDependence

variable {J E : Type*} [AddCommGroup E] [Module ℝ E] {p : J → E} {P : Set J}

/-- A point of the convex hull of the points with labels in `P` is a convex combination of them. -/
theorem exists_weights [Fintype J] {x : E} (hx : x ∈ convexHull ℝ (p '' P)) :
    ∃ a : J → ℝ, (∀ j, 0 ≤ a j) ∧ (∀ j ∉ P, a j = 0) ∧ ∑ j, a j = 1 ∧ ∑ j, a j • p j = x := by
  classical
  refine convexHull_min (t := {x | ∃ a : J → ℝ, (∀ j, 0 ≤ a j) ∧ (∀ j ∉ P, a j = 0) ∧
    ∑ j, a j = 1 ∧ ∑ j, a j • p j = x}) ?_ ?_ hx
  · rintro _ ⟨j, hj, rfl⟩
    refine ⟨Pi.single j 1, fun i => ?_, fun i hi => ?_, ?_, ?_⟩
    · rw [Pi.single_apply]
      split_ifs
      exacts [zero_le_one, le_rfl]
    · exact Pi.single_eq_of_ne (fun h => hi (by rwa [h])) 1
    · simp
    · simp [Pi.single_apply]
  · rintro x ⟨a, ha, ha', ha1, rfl⟩ y ⟨b, hb, hb', hb1, rfl⟩ s t hs ht hst
    refine ⟨fun j => s * a j + t * b j,
      fun j => add_nonneg (mul_nonneg hs (ha j)) (mul_nonneg ht (hb j)), fun j hj => ?_, ?_, ?_⟩
    · simp only [ha' j hj, hb' j hj, mul_zero, add_zero]
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ha1, hb1, mul_one, mul_one,
        hst]
    · simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]

/-- A convex combination of points with labels in `P` lies in their convex hull. -/
theorem sum_smul_mem_convexHull [Fintype J] {a : J → ℝ} (ha : ∀ j, 0 ≤ a j)
    (ha' : ∀ j ∉ P, a j = 0) (ha1 : ∑ j, a j = 1) : ∑ j, a j • p j ∈ convexHull ℝ (p '' P) := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ {j | j ∈ P}) fun j _ hj => by
    rw [ha' j (by simpa using hj), zero_smul]]
  refine (convex_convexHull ℝ _).sum_mem (fun j _ => ha j) ?_ fun j hj =>
    subset_convexHull ℝ _ ⟨j, by simpa using hj, rfl⟩
  rw [Finset.sum_subset (Finset.subset_univ {j | j ∈ P}) fun j _ hj => ha' j (by simpa using hj),
    ha1]

/-- An affine function with given values on affinely independent points exists. -/
theorem exists_affineMap_eq {ι : Type*} {q : ι → E} (hq : AffineIndependent ℝ q) (h : ι → ℝ) :
    ∃ f : E →ᵃ[ℝ] ℝ, ∀ i, f (q i) = h i := by
  classical
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact ⟨AffineMap.const ℝ E 0, fun i => hι.elim i⟩
  · have hv := (affineIndependent_iff_linearIndependent_vsub ℝ q i₀).mp hq
    obtain ⟨φ, hφ⟩ := ((Module.Basis.span hv).constr ℝ fun i => h i - h i₀).exists_extend
    have hval (i : {i // i ≠ i₀}) : φ (q i - q i₀) = h i - h i₀ := by
      have h1 := LinearMap.congr_fun hφ (Module.Basis.span hv i)
      rw [LinearMap.comp_apply, Module.Basis.constr_basis, Submodule.subtype_apply,
        Module.Basis.span_apply] at h1
      exact h1
    refine ⟨φ.toAffineMap + AffineMap.const ℝ E (h i₀ - φ (q i₀)), fun i => ?_⟩
    by_cases hi : i = i₀
    · simp [hi]
    · have h1 := hval ⟨i, hi⟩
      rw [map_sub] at h1
      simp only [AffineMap.coe_add, Pi.add_apply, LinearMap.coe_toAffineMap, AffineMap.const_apply]
      linarith

/-- The values of an affine function satisfy every affine dependence of the points. -/
theorem sum_mul_eq_zero [Fintype J] {w : J → ℝ} (hs : ∑ j, w j = 0) (hv : ∑ j, w j • p j = 0)
    (f : E →ᵃ[ℝ] ℝ) : ∑ j, w j * f (p j) = 0 := by
  have h1 (j : J) : w j * f (p j) = f.linear (w j • p j) + w j * f 0 := by
    rw [f.decomp, Pi.add_apply, map_smul, smul_eq_mul, mul_add]
    simp
  simp only [h1]
  rw [Finset.sum_add_distrib, ← map_sum, hv, map_zero, ← Finset.sum_mul, hs, zero_mul, add_zero]

/-- If `w` is, up to a factor, the only affine dependence with coefficients at the labels in `Z`
alone, the points with labels in `Z` other than `x` are affinely independent, when `w x ≠ 0`. -/
theorem affineIndependent_diff [Fintype J] {Z : Set J} {w : J → ℝ}
    (huniq : ∀ v : J → ℝ, (∀ j ∉ Z, v j = 0) → ∑ j, v j = 0 → ∑ j, v j • p j = 0 →
      ∃ c : ℝ, v = c • w) {x : J} (hx : w x ≠ 0) :
    AffineIndependent ℝ fun y : ↥(Z \ {x}) => p y := by
  classical
  rw [affineIndependent_iff]
  intro t v hvs hvv y hy
  obtain ⟨c, hc⟩ := huniq (fun j => ∑ i ∈ t, if (i : J) = j then v i else 0)
    (fun j hj => Finset.sum_eq_zero fun i _ => if_neg fun (h : (i : J) = j) => hj (h ▸ i.2.1))
    (by rw [Finset.sum_comm]; simpa using hvs)
    (by
      simp only [Finset.sum_smul]
      rw [Finset.sum_comm]
      simpa [ite_smul] using hvv)
  have hc0 : c = 0 := by
    have h4 : ∑ i ∈ t, (if (i : J) = x then v i else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => if_neg fun h => i.2.2 h
    exact (mul_eq_zero.mp ((congrFun hc x).symm.trans h4)).resolve_right hx
  have h5 := congrFun hc y
  rw [hc0, zero_smul, Pi.zero_apply, Finset.sum_eq_single_of_mem y hy fun i _ hi =>
    if_neg fun h => hi (Subtype.ext h), if_pos rfl] at h5
  exact h5

/-- Points are affinely independent when, for each of them, some affine function vanishes at all
other ones but not at this one. -/
theorem affineIndependent_of_affineMap {ι : Type*} {q : ι → E}
    (h : ∀ i, ∃ f : E →ᵃ[ℝ] ℝ, f (q i) ≠ 0 ∧ ∀ j, j ≠ i → f (q j) = 0) : AffineIndependent ℝ q := by
  rw [affineIndependent_iff]
  intro t v hvs hvv i hi
  obtain ⟨f, hfi, hf⟩ := h i
  have h1 : ∑ j ∈ t, v j * f (q j) = 0 := by
    have h2 (j : ι) : v j * f (q j) = f.linear (v j • q j) + v j * f 0 := by
      rw [f.decomp, Pi.add_apply, map_smul, smul_eq_mul, mul_add]
      simp
    simp only [h2]
    rw [Finset.sum_add_distrib, ← map_sum, hvv, map_zero, ← Finset.sum_mul, hvs, zero_mul, add_zero]
  rw [Finset.sum_eq_single_of_mem i hi fun j _ hj => by rw [hf j hj, mul_zero]] at h1
  exact (mul_eq_zero.mp h1).resolve_right hfi

/-- A point with a coefficient that is not zero in an affine dependence lies in the affine span of
the other points. -/
theorem mem_affineSpan_of_dependence [Fintype J] {w : J → ℝ} (hs : ∑ j, w j = 0)
    (hv : ∑ j, w j • p j = 0) {x : J} (hx : w x ≠ 0)
    (hi : AffineIndependent ℝ fun y : {y // y ≠ x} => p y) :
    p x ∈ affineSpan ℝ (p '' {y | y ≠ x}) := by
  by_contra h
  exact hx (affineIndependent_iff.mp (hi.affineIndependent_of_notMem_span h) Finset.univ w hs hv x
    (Finset.mem_univ x))

end Published3.AffineDependence
