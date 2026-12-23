import Canon.Lemmas.KhovanovRozansky.Rasmussen.Gradings
import Canon.Lemmas.Homology.PageHomology

/-!
# Rasmussen's complex of a braid word is a filtered complex

For every braid word `w` the sum `d₋ + d_v` anticommutes with `d₊` and squares to zero on the
cube of resolutions, so that it induces a differential on the homology `H⁺` of `d₊`; the pieces
of the cube give a decreasing filtration of finite length in every bidegree, which the
differential preserves.

## Main results

* `KhovanovRozansky.Rasmussen.isInducedDifferential_differential`: the differential of the
  complex is the map induced by `d₋ + d_v`.
* `KhovanovRozansky.Rasmussen.differential_comp_differential`: it squares to zero.
* `KhovanovRozansky.Rasmussen.filtration_antitone`, `filtration_le_comap_differential`,
  `filtration_bounded`: the filtration decreases, is preserved by the differential, which raises
  the homological degree by one, and has finite length.
* `KhovanovRozansky.Rasmussen.nonempty_homology_pageDifferential_equiv`: the homology of the
  differentials of a page is the next page.
-/

namespace KhovanovRozansky
namespace Rasmussen

/-! ### Classes in `H⁺` -/

section Classes

variable (n : ℕ) {m : ℕ} (w : List (Fin (m - 1) × Bool))

/-- The class in `H⁺` of a cycle of `d₊`. -/
noncomputable def cycleClass : ↥(LinearMap.ker (dPlusPoly n w)) →ₗ[ℚ] homologyPlus n w :=
  Submodule.mkQ _

/-- Every element of `H⁺` is the class of a cycle. -/
theorem cycleClass_surjective : Function.Surjective (cycleClass n w) :=
  Submodule.mkQ_surjective _

/-- The class of a cycle vanishes exactly when the cycle is a boundary of `d₊`. -/
theorem cycleClass_eq_zero_iff (z : ↥(LinearMap.ker (dPlusPoly n w))) :
    cycleClass n w z = 0 ↔
      (z : CubeSpace w (MvPolynomial (Mark w) ℚ)) ∈ LinearMap.range (dPlusPoly n w) :=
  Submodule.Quotient.mk_eq_zero _

/-- The filtration consists of the classes of the cycles in the pieces of the cube. -/
theorem mem_filtration_iff (i j p : ℤ) (y : homologyPlus n w) :
    y ∈ filtration n w i j p ↔ ∃ z : ↥(LinearMap.ker (dPlusPoly n w)),
      (z : CubeSpace w (MvPolynomial (Mark w) ℚ)) ∈ cubePiece n w i j p ∧ cycleClass n w z = y :=
  Iff.rfl

/-- When `d₋ + d_v` preserves the cycles and the boundaries of `d₊`, the differential sends the
class of a cycle `z` to the class of `(d₋ + d_v) z`. -/
theorem differential_cycleClass
    (h : (∀ z ∈ LinearMap.ker (dPlusPoly n w), dTotalPoly n w z ∈ LinearMap.ker (dPlusPoly n w)) ∧
      ∀ z ∈ LinearMap.range (dPlusPoly n w), dTotalPoly n w z ∈ LinearMap.range (dPlusPoly n w))
    (z : ↥(LinearMap.ker (dPlusPoly n w))) :
    differential n w (cycleClass n w z) = cycleClass n w ⟨dTotalPoly n w z, h.1 z z.2⟩ := by
  have key : differential n w =
      (Submodule.mapQ _ _ ((dTotalPoly n w).restrict h.1) (fun z hz => h.2 z hz) :
        homologyPlus n w →ₗ[ℚ] homologyPlus n w) :=
    dif_pos h
  rw [key]
  rfl

end Classes

/-! ### The complex of a braid word is a filtered complex -/

section Complex

variable (n : ℕ) {m : ℕ} (w : List (Fin (m - 1) × Bool))

/-- The differential `d₊` squares to zero on the cube over the polynomial ring. -/
theorem dPlusPoly_dPlusPoly (z : CubeSpace w (MvPolynomial (Mark w) ℚ)) :
    dPlusPoly n w (dPlusPoly n w z) = 0 :=
  LinearMap.congr_fun (dPlus_comp_dPlus n w (MvPolynomial.X : Mark w → MvPolynomial (Mark w) ℚ)) z

/-- The sum `d₋ + d_v` anticommutes with `d₊`. -/
theorem dTotalPoly_dPlusPoly (z : CubeSpace w (MvPolynomial (Mark w) ℚ)) :
    dTotalPoly n w (dPlusPoly n w z) = -dPlusPoly n w (dTotalPoly n w z) := by
  have h1 := LinearMap.congr_fun
    (dPlus_comp_dMinus_add n w (MvPolynomial.X : Mark w → MvPolynomial (Mark w) ℚ)) z
  have h2 := LinearMap.congr_fun
    (dVert_comp_dPlus_add n w (MvPolynomial.X : Mark w → MvPolynomial (Mark w) ℚ)) z
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] at h1 h2
  simp only [dTotalPoly, dPlusPoly, LinearMap.restrictScalars_apply, LinearMap.add_apply, map_add]
  linear_combination h1 + h2

/-- The sum `d₋ + d_v` squares to zero on the cube over the polynomial ring. -/
theorem dTotalPoly_dTotalPoly (z : CubeSpace w (MvPolynomial (Mark w) ℚ)) :
    dTotalPoly n w (dTotalPoly n w z) = 0 := by
  have h1 := LinearMap.congr_fun
    (dMinus_comp_dMinus n w (MvPolynomial.X : Mark w → MvPolynomial (Mark w) ℚ)) z
  have h2 := LinearMap.congr_fun
    (dVert_comp_dVert w (MvPolynomial.X : Mark w → MvPolynomial (Mark w) ℚ)) z
  have h3 := LinearMap.congr_fun
    (dVert_comp_dMinus_add n w (MvPolynomial.X : Mark w → MvPolynomial (Mark w) ℚ)) z
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] at h1 h2 h3
  simp only [dTotalPoly, LinearMap.restrictScalars_apply, LinearMap.add_apply, map_add]
  linear_combination h1 + h2 + h3

/-- The sum `d₋ + d_v` preserves the cycles and the boundaries of `d₊`, for every braid word: the
condition under which the differential of the complex is the induced map. -/
theorem dTotalPoly_stable :
    (∀ z ∈ LinearMap.ker (dPlusPoly n w), dTotalPoly n w z ∈ LinearMap.ker (dPlusPoly n w)) ∧
      ∀ z ∈ LinearMap.range (dPlusPoly n w),
        dTotalPoly n w z ∈ LinearMap.range (dPlusPoly n w) := by
  constructor
  · intro z hz
    rw [LinearMap.mem_ker] at hz ⊢
    have h := dTotalPoly_dPlusPoly n w z
    rw [hz, map_zero] at h
    exact neg_eq_zero.mp h.symm
  · rintro _ ⟨y, rfl⟩
    exact ⟨-dTotalPoly n w y, by rw [map_neg, dTotalPoly_dPlusPoly]⟩

/-- The differential of the complex sends the class of a cycle `z` of `d₊` to the class of
`(d₋ + d_v) z`, for every braid word. -/
theorem differential_cycleClass_eq (z : ↥(LinearMap.ker (dPlusPoly n w))) :
    differential n w (cycleClass n w z) =
      cycleClass n w ⟨dTotalPoly n w z, (dTotalPoly_stable n w).1 z z.2⟩ :=
  differential_cycleClass n w (dTotalPoly_stable n w) z

/-- The differential of the complex is induced by `d₋ + d_v`, for every braid word. -/
theorem isInducedDifferential_differential : IsInducedDifferential n w (differential n w) :=
  fun z => ⟨(dTotalPoly_stable n w).1 z z.2, differential_cycleClass_eq n w z⟩

/-- The differential of the complex of a braid word squares to zero. -/
theorem differential_comp_differential : differential n w ∘ₗ differential n w = 0 := by
  refine LinearMap.ext fun y => ?_
  obtain ⟨z, rfl⟩ := cycleClass_surjective n w y
  rw [LinearMap.comp_apply, differential_cycleClass_eq, differential_cycleClass_eq,
    LinearMap.zero_apply]
  have : (⟨dTotalPoly n w (dTotalPoly n w z), (dTotalPoly_stable n w).1 _
      ((dTotalPoly_stable n w).1 z z.2)⟩ : ↥(LinearMap.ker (dPlusPoly n w))) = 0 :=
    Subtype.ext (dTotalPoly_dTotalPoly n w z)
  rw [show (⟨dTotalPoly n w (⟨dTotalPoly n w z, (dTotalPoly_stable n w).1 z z.2⟩ :
      ↥(LinearMap.ker (dPlusPoly n w))), (dTotalPoly_stable n w).1 _
      ((dTotalPoly_stable n w).1 z z.2)⟩ : ↥(LinearMap.ker (dPlusPoly n w))) = 0 from this,
    map_zero]

/-- The filtration of the complex of a braid word is decreasing. -/
theorem filtration_antitone (i j : ℤ) : Antitone (filtration n w i j) := by
  intro p q hpq y hy
  rw [mem_filtration_iff] at hy ⊢
  obtain ⟨z, hz, rfl⟩ := hy
  exact ⟨z, cubePiece_antitone n w i j hpq hz, rfl⟩

/-- The differential of the complex of a braid word raises the homological degree by one and
preserves the quantum degree and the filtration. -/
theorem filtration_le_comap_differential (i j p : ℤ) :
    filtration n w i j p ≤ (filtration n w (i + 1) j p).comap (differential n w) := by
  intro y hy
  rw [mem_filtration_iff] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  rw [Submodule.mem_comap, differential_cycleClass_eq, mem_filtration_iff]
  exact ⟨_, dTotalPoly_mem_cubePiece n w i j p z hz, rfl⟩

/-- Below the index `-writhe w - m` the filtration of the complex of a braid word is constant. -/
theorem filtration_eq_of_le (i j p : ℤ) (hp : p ≤ -writhe w - m) :
    filtration n w i j p = filtration n w i j (-writhe w - m) := by
  unfold filtration
  rw [cubePiece_eq_of_le n w i j p hp]

/-- Above the index `2 (w.length + 1) m - writhe w - m` the filtration of the complex of a braid
word is zero. -/
theorem filtration_eq_bot_of_lt (i j p : ℤ)
    (hp : 2 * (((w.length + 1) * m : ℕ) : ℤ) - writhe w - m < p) :
    filtration n w i j p = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro y hy
  rw [mem_filtration_iff] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  rw [cubePiece_eq_bot_of_lt n w i j p hp] at hz
  have hz0 : z = 0 := Subtype.ext ((Submodule.mem_bot ℚ).mp hz)
  rw [hz0, map_zero]

/-- The filtration of the complex of a braid word is bounded, uniformly in the two degrees. -/
theorem filtration_bounded : ∃ p₀ p₁ : ℤ, ∀ i j p : ℤ,
    (p ≤ p₀ → filtration n w i j p = filtration n w i j p₀) ∧
      (p₁ ≤ p → filtration n w i j p = ⊥) :=
  ⟨-writhe w - m, 2 * (((w.length + 1) * m : ℕ) : ℤ) - writhe w - m + 1, fun i j p =>
    ⟨filtration_eq_of_le n w i j p, fun hp => filtration_eq_bot_of_lt n w i j p (by omega)⟩⟩

/-- For every braid word the homology of the differentials `d_k` of the spectral sequence is the
next page, term by term: the kernel of the differential out of the term `E_k^(p+k)` of
homological degree `i` modulo the image of the differential into it is isomorphic to the term
`E_(k+1)^(p+k)`. -/
theorem nonempty_homology_pageDifferential_equiv (k i j p : ℤ) :
    Nonempty ((↥(LinearMap.ker (FilteredComplex.pageDifferential
        (differential n w) (differential n w) (differential n w)
        (filtration n w (i - 1) j) (filtration n w i j)
        (filtration n w (i + 1) j) (filtration n w (i + 2) j)
        (differential_comp_differential n w) (differential_comp_differential n w) k (p + k))) ⧸
      (LinearMap.range (FilteredComplex.pageDifferential
        (differential n w) (differential n w) (differential n w)
        (filtration n w (i - 2) j) (filtration n w (i - 1) j)
        (filtration n w i j) (filtration n w (i + 1) j)
        (differential_comp_differential n w) (differential_comp_differential n w)
        k p)).submoduleOf _) ≃ₗ[ℚ]
      FilteredComplex.page (differential n w) (differential n w)
        (filtration n w (i - 1) j) (filtration n w i j)
        (filtration n w (i + 1) j) (k + 1) (p + k)) :=
  FilteredComplex.nonempty_homology_pageDifferential_equiv _ _ _ _ _ _ _ _ _ _ _ _
    (fun q => filtration_antitone n w (i - 1) j (by omega))
    (fun q => filtration_antitone n w i j (by omega))
    (fun q => filtration_antitone n w (i + 1) j (by omega)) k p

end Complex

end Rasmussen
end KhovanovRozansky
