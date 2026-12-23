/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Checks.Khovanov.LongKnightMoves

/-!
# The zeroth page of the Lee spectral sequence

Manolescu and Marengon begin the Lee spectral sequence with Khovanov's complex and its usual
differential `d_0`, so that `E_1` is Khovanov homology.  In `KhovanovB.leePage` the zeroth page
consists of classes of filtered chains; a class has one representative whose generators all have the
bidegree of the place, and on these representatives the differential is Khovanov's.

## Main statements

* `KhovanovB.existsUnique_leePageDifferential_zero`.
-/

namespace KhovanovB

open Diagram FilteredComplex DegreeTotal Checks.KnightMove

variable {D : PD}

/-- `KhovanovB.leePageDifferential` is Khovanov's differential on the zeroth page: a class of
`E_0^{i,j}` has exactly one representative `x` among Khovanov's chains of the bidegree `(i, j)`, and
`d_0` takes it to the class of `d x`. -/
theorem existsUnique_leePageDifferential_zero (o : D.Orientation) (i j : ℤ)
    (ξ : leePage D o 0 i j) :
    ∃! x : ↥(homologicalGrading ℚ D o i ⊓ quantumGrading ℚ D o j), ∃ hx hdx,
      ξ = (Submodule.Quotient.mk ⟨x, hx⟩ : leePage D o 0 i j) ∧
        leePageDifferential D o 0 i j ξ = (Submodule.Quotient.mk ⟨differential ℚ D x, hdx⟩ :
          leePage D o 0 (i + 1) (j + 4 * (0 : ℕ))) := by
  let q : EnhancedState D → ℤ := fun y => y.quantumDegree o
  let δ := leeDifferential D - differential ℚ D
  have hδ : ∀ f, leeDifferential D f = differential ℚ D f + δ f := fun f => by simp [δ]
  have hA : ∀ i f, f ∈ homologicalGrading ℚ D o i ↔ ∀ x, f x ≠ 0 → x.homologicalDegree o = i :=
    fun _ _ => mem_homologicalGrading_iff_forall o
  have hB : ∀ j f, f ∈ quantumGrading ℚ D o j ↔ ∀ x, f x ≠ 0 → q x = j :=
    fun _ _ => mem_quantumGrading_iff_forall o
  have hF : ∀ i p f, f ∈ qFiltrationDegree D o i p ↔
      ∀ x, f x ≠ 0 → x.homologicalDegree o = i ∧ p ≤ q x := mem_qFiltrationDegree o
  have hd := differential_mem_gradings (R := ℚ) D.isPlanar o
  have he := leeDifferential_sub_mem (D := D) o
  have hAF : ∀ {i p j f}, f ∈ homologicalGrading ℚ D o i → f ∈ quantumGrading ℚ D o j → p ≤ j →
      f ∈ qFiltrationDegree D o i p := fun ha hb hp => (hF _ _ _).2 fun x hx =>
    ⟨(hA _ _).1 ha x hx, hp.trans ((hB _ _).1 hb x hx).ge⟩
  have h0 : ∀ {i p j f}, f ∈ qFiltrationDegree D o i p → j < p → restr ℚ q j f = 0 := fun hf hj =>
    funext fun x => by
      rw [restr_apply]
      split_ifs with hx
      · by_contra hne
        exact absurd ((hF _ _ _).1 hf x hne).2 (by omega)
      · rfl
  have hcyc : ∀ {i j p f}, f ∈ homologicalGrading ℚ D o i → f ∈ quantumGrading ℚ D o j → j = p →
      f ∈ cycles (leeDifferential D) (qFiltrationDegree D o i) (qFiltrationDegree D o (i + 1))
        (4 * ((0 : ℕ) : ℤ)) p := fun ha hb hp => mem_cycles.2 ⟨hAF ha hb hp.ge, by
      rw [hδ]
      exact add_mem (hAF (hd.1 _ _ ha) (hd.2 _ _ hb) (by simp [hp]))
        (hAF (he.1 _ _ ha) (he.2 _ _ hb) (by simp [hp]))⟩
  obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ ξ
  obtain ⟨hz1, hz2⟩ := mem_cycles.1 hz
  have hxA : restr ℚ q j z ∈ homologicalGrading ℚ D o i :=
    restr_mem_of_mem hA ((hA _ _).2 fun x hx => ((hF _ _ _).1 hz1 x hx).1) j
  have hxB : restr ℚ q j z ∈ quantumGrading ℚ D o j := restr_mem hB j z
  have hzx : z - restr ℚ q j z ∈ qFiltrationDegree D o i (j + 1) := (hF _ _ _).2 fun x hx => by
    rw [Pi.sub_apply, restr_apply] at hx
    split_ifs at hx with hq
    · simp at hx
    · obtain ⟨h1, h2⟩ := (hF _ _ _).1 hz1 x (by simpa using hx)
      exact ⟨h1, by omega⟩
  refine ⟨⟨_, hxA, hxB⟩, ⟨hcyc hxA hxB rfl, hcyc (hd.1 _ _ hxA) (hd.2 _ _ hxB) (by simp),
    (Submodule.Quotient.eq _).2 ?_, (Submodule.Quotient.eq _).2 ?_⟩, ?_⟩
  · change z - restr ℚ q j z ∈ boundaries _ _ _ _ _ _ _
    refine mem_boundaries.2 ⟨_, 0, hzx, ?_, zero_mem _, by simp, by simp⟩
    rw [map_sub]
    exact sub_mem hz2 (mem_cycles.1 (hcyc hxA hxB rfl)).2
  · change leeDifferential D z - differential ℚ D (restr ℚ q j z) ∈ boundaries _ _ _ _ _ _ _
    rw [show leeDifferential D z - differential ℚ D (restr ℚ q j z) =
      δ (restr ℚ q j z) + leeDifferential D (z - restr ℚ q j z) by
        rw [map_sub, hδ (restr ℚ q j z)]
        abel]
    have hA' := he.1 _ _ hxA
    have hB' := he.2 _ _ hxB
    refine mem_boundaries.2
      ⟨_, z - restr ℚ q j z, hAF hA' hB' (by simp), ?_, by simpa using hzx, ?_, rfl⟩
    · exact qFiltrationDegree_antitone o _ (by simp) (mem_cycles.1 (hcyc hA' hB' rfl)).2
    · rw [map_sub]
      exact sub_mem hz2 (mem_cycles.1 (hcyc hxA hxB rfl)).2
  · rintro ⟨x, hxA', hxB'⟩ ⟨hx, -, h, -⟩
    replace h := (Submodule.Quotient.eq _).1 h
    change z - x ∈ boundaries _ _ _ _ _ _ _ at h
    obtain ⟨a, b, ha, -, hb, -, hab⟩ := mem_boundaries.1 h
    have hc₀ := restr_comm hB hd.2 j b
    have hc₁ := restr_map (e := Equiv.addRight 4) hB he.2 (j - 4) b
    rw [show Equiv.addRight 4 (j - 4) = j from sub_add_cancel j 4] at hc₁
    have := congrArg (restr ℚ q j) hab
    rw [map_sub, map_add, restr_of_mem hB hxB', h0 ha (by omega), hδ, map_add, hc₀, hc₁,
      h0 hb (by simp), h0 hb (by push_cast; omega), map_zero, map_zero, add_zero, add_zero,
      sub_eq_zero] at this
    exact Subtype.ext this.symm

end KhovanovB
