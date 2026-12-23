/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.AlgebraicTopology.Prism
import Canon.Lemmas.SingularCohomology.Chains
import Canon.Lemmas.SingularCohomology.Simplex

/-!
# The boundary of a simplex

Maps of the faces of a standard simplex that agree on their intersections glue to a map of the
boundary, and a coboundary vanishes on the alternating sum of the faces.

## Main definitions

* `Supplements.simplexFace`: the inclusion of a face.
* `Supplements.SimplexBoundary`: the boundary of the standard simplex.

## Main results

* `Supplements.exists_glue_faces`: maps of the faces glue.
* `Supplements.sum_boundaryFace_singularCoboundary`: coboundaries vanish on the boundary.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology Topology

noncomputable section

namespace Supplements

/-- The inclusion of the `i`-th face of the standard simplex. -/
def simplexFace {n : ℕ} (i : Fin (n + 2)) :
    C(stdSimplex ℝ (Fin (n + 1)), stdSimplex ℝ (Fin (n + 2))) :=
  ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map _⟩

/-- The coordinate opposite to a face vanishes on it. -/
theorem simplexFace_self {n : ℕ} (i : Fin (n + 2)) (y : stdSimplex ℝ (Fin (n + 1))) :
    simplexFace i y i = 0 :=
  stdSimplex_map_apply_eq_zero _ _ _ fun j => Fin.succAbove_ne i j

/-- The other coordinates on a face are those of the smaller simplex. -/
theorem simplexFace_succAbove {n : ℕ} (i : Fin (n + 2)) (y : stdSimplex ℝ (Fin (n + 1)))
    (j : Fin (n + 1)) : simplexFace i y (i.succAbove j) = y j := by
  refine (stdSimplex_map_apply _ _ _).trans ?_
  rw [Finset.sum_eq_single_of_mem j (by simp)]
  intro k hk hkj
  exact absurd (Fin.succAbove_right_injective (Finset.mem_filter.1 hk).2) hkj

/-- The inclusion of a face is injective. -/
theorem simplexFace_injective {n : ℕ} (i : Fin (n + 2)) : Function.Injective (simplexFace i) :=
  fun y y' h => stdSimplex.ext (funext fun j => by
    rw [← simplexFace_succAbove i, h, simplexFace_succAbove])

/-- A point with a vanishing coordinate lies on the opposite face. -/
theorem exists_simplexFace_eq {n : ℕ} {i : Fin (n + 2)} {x : stdSimplex ℝ (Fin (n + 2))}
    (h : x i = 0) : ∃ y, simplexFace i y = x := by
  have hsum := x.2.2
  rw [Fin.sum_univ_succAbove _ i] at hsum
  refine ⟨⟨fun j => x (i.succAbove j), fun j => x.2.1 _,
    (zero_add _).symm.trans ((congrArg (· + _) h.symm).trans hsum)⟩, stdSimplex.ext
      (funext fun k => ?_)⟩
  rcases eq_or_ne k i with rfl | hk
  · exact (simplexFace_self _ _).trans h.symm
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
    exact simplexFace_succAbove _ _ _

/-- A face of a face, in two ways. -/
theorem simplexFace_simplexFace {m : ℕ} {i j : Fin (m + 2)} (h : i ≤ j)
    (z : stdSimplex ℝ (Fin (m + 1))) :
    simplexFace i.castSucc (simplexFace j z) = simplexFace j.succ (simplexFace i z) := by
  change stdSimplex.map _ (stdSimplex.map _ z) = stdSimplex.map _ (stdSimplex.map _ z)
  rw [stdSimplex.map_comp_apply, stdSimplex.map_comp_apply]
  congr 1
  exact congrArg (fun f : SimplexCategory.mk m ⟶ SimplexCategory.mk (m + 2) =>
    (f.toOrderHom : Fin (m + 1) → Fin (m + 3))) (SimplexCategory.δ_comp_δ h).symm

/-- The intersection of two faces is a common face. -/
theorem exists_common_face {m : ℕ} {i j : Fin (m + 3)} (hij : i < j)
    {y y' : stdSimplex ℝ (Fin (m + 2))} (h : simplexFace i y = simplexFace j y') :
    ∃ (i₀ j₀ : Fin (m + 2)) (z : stdSimplex ℝ (Fin (m + 1))), i₀ ≤ j₀ ∧ i = i₀.castSucc ∧
      j = j₀.succ ∧ y = simplexFace j₀ z ∧ y' = simplexFace i₀ z := by
  obtain ⟨i₀, rfl⟩ := Fin.exists_castSucc_eq.2 (ne_of_lt (hij.trans_le (Fin.le_last j)))
  obtain ⟨j₀, rfl⟩ := Fin.exists_succ_eq.2 (ne_of_gt ((Fin.zero_le _).trans_lt hij))
  have hle : i₀ ≤ j₀ := Fin.castSucc_lt_succ_iff.1 hij
  have e₁ : i₀.castSucc.succAbove j₀ = j₀.succ :=
    Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.2 hle)
  have h₁ : y j₀ = 0 := by
    rw [← simplexFace_succAbove i₀.castSucc y j₀, e₁, h, simplexFace_self]
  obtain ⟨z, rfl⟩ := exists_simplexFace_eq h₁
  exact ⟨i₀, j₀, z, hle, rfl, rfl, rfl, simplexFace_injective j₀.succ
    (h.symm.trans (simplexFace_simplexFace hle z))⟩

/-- Two different faces of an interval are disjoint. -/
theorem simplexFace_ne {i j : Fin 2} (hij : i ≠ j) (y y' : stdSimplex ℝ (Fin 1)) :
    simplexFace i y ≠ simplexFace j y' := fun h => by
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij.symm
  have h₁ := simplexFace_succAbove i y k
  have h₂ := y.2.2
  rw [h, simplexFace_self] at h₁
  rw [Fin.sum_univ_one, ← Subsingleton.elim k 0] at h₂
  exact zero_ne_one (h₁.trans h₂)

/-- The boundary of the standard simplex. -/
abbrev SimplexBoundary (n : ℕ) : Type :=
  {x : stdSimplex ℝ (Fin (n + 1)) // ∃ i, x i = 0}

/-- The inclusion of the boundary. -/
def boundaryInclusion (n : ℕ) : C(SimplexBoundary n, stdSimplex ℝ (Fin (n + 1))) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- The inclusion of a face in the boundary. -/
def boundaryFace {n : ℕ} (i : Fin (n + 2)) :
    C(stdSimplex ℝ (Fin (n + 1)), SimplexBoundary (n + 1)) :=
  ⟨fun y => ⟨simplexFace i y, i, simplexFace_self i y⟩, (simplexFace i).continuous.subtype_mk _⟩

/-- Every point of the boundary lies on a face. -/
theorem exists_boundaryFace_eq {n : ℕ} (x : SimplexBoundary (n + 1)) :
    ∃ i y, boundaryFace i y = x := by
  obtain ⟨x, i, h⟩ := x
  obtain ⟨y, rfl⟩ := exists_simplexFace_eq h
  exact ⟨i, y, rfl⟩

/-- **Maps of the faces glue** to a map of the boundary when they agree on intersections. -/
theorem exists_glue_faces {n : ℕ} {X : Type*} [TopologicalSpace X]
    (h : Fin (n + 2) → C(stdSimplex ℝ (Fin (n + 1)), X))
    (hh : ∀ i j y y', simplexFace i y = simplexFace j y' → h i y = h j y') :
    ∃ f : C(SimplexBoundary (n + 1), X), ∀ i, f.comp (boundaryFace i) = h i := by
  let q : (Σ _ : Fin (n + 2), stdSimplex ℝ (Fin (n + 1))) → SimplexBoundary (n + 1) :=
    fun p => boundaryFace p.1 p.2
  have hq : Continuous q := continuous_sigma fun i => (boundaryFace i).continuous
  have hs : Function.Surjective q := fun x => by
    obtain ⟨i, y, h⟩ := exists_boundaryFace_eq x
    exact ⟨⟨i, y⟩, h⟩
  have hquot : IsQuotientMap q := hq.isClosedMap.isQuotientMap hq hs
  let F : C(Σ _ : Fin (n + 2), stdSimplex ℝ (Fin (n + 1)), X) :=
    ⟨fun p => h p.1 p.2, continuous_sigma fun i => (h i).continuous⟩
  have hF : ∀ a b, q a = q b → F a = F b := fun a b e =>
    hh _ _ _ _ (congrArg Subtype.val e)
  let g : C(SimplexBoundary (n + 1), X) :=
    IsQuotientMap.lift (f := ⟨q, hq⟩) hquot F fun a b e => hF a b e
  have hg : ∀ p, g (q p) = F p := fun p =>
    congrArg (fun k => k p) (IsQuotientMap.lift_comp (f := ⟨q, hq⟩) hquot F fun a b e => hF a b e)
  exact ⟨g, fun i => ContinuousMap.ext fun y => hg ⟨i, y⟩⟩

open Classical in
/-- A cochain of a subspace extends by zero. -/
theorem exists_extend_cochain {n m : ℕ} (ψ : singularCochain (SimplexBoundary m) ℤ n) :
    ∃ ψ' : singularCochain (stdSimplex ℝ (Fin (m + 1))) ℤ n,
      singularCochainMap ℤ ℤ n (boundaryInclusion m) ψ' = ψ := by
  refine ⟨fun σ => if h : ∀ x, ∃ i, SingularSimplex.toMap σ x i = 0 then
    ψ (SingularSimplex.ofMap ⟨fun x => ⟨SingularSimplex.toMap σ x, h x⟩,
      (SingularSimplex.toMap σ).continuous.subtype_mk _⟩) else 0, funext fun σ => ?_⟩
  exact (dif_pos fun x => (SingularSimplex.toMap σ x).2).trans
    (congrArg ψ (SingularSimplex.ofMap_toMap σ))

/-- **A coboundary vanishes on the boundary of a simplex**, the alternating sum of the faces. -/
theorem sum_boundaryFace_singularCoboundary {n : ℕ}
    (ψ : singularCochain (SimplexBoundary (n + 2)) ℤ n) :
    ∑ i : Fin (n + 3), (-1 : ℤ) ^ (i : ℕ) •
      singularCoboundary ℤ _ ℤ n ψ (SingularSimplex.ofMap (boundaryFace i)) = 0 := by
  obtain ⟨ψ', rfl⟩ := exists_extend_cochain ψ
  rw [← singularCochainMap_singularCoboundary]
  exact congrFun (singularCoboundary_sq_apply ℤ (stdSimplex ℝ (Fin (n + 3))) ℤ n ψ')
    (SingularSimplex.ofMap (ContinuousMap.id _))

end Supplements
