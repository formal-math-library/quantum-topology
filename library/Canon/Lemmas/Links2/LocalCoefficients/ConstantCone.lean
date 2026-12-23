import Canon.Lemmas.Links2.LocalCoefficients.Relative
import Canon.Lemmas.Links2.SingularSimplex.Cone

/-!
# Chains with constant coefficients and cones

For constant coefficients the cone on singular simplices of a star convex set gives a contraction of
the singular chains, so that the relative homology of star convex sets about one point vanishes. The
homology in degree zero of a nonempty space does not.
-/

universe u v w

open CategoryTheory

namespace Published2.LocalCoefficients.Constant

open SingularSimplex

variable {R : Type v} [CommRing R] (M : ModuleCat.{w} R)

open scoped Classical in
/-- A singular simplex as a chain with constant coefficients. -/
noncomputable def single {X : Type u} [TopologicalSpace X] {n : ℕ}
    (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) : M →ₗ[R] Chain (constant X M) n :=
  DFinsupp.lsingle (M := fun τ => (constant X M).obj ⟨τ (stdSimplex.vertex 0)⟩) σ

/-- Maps of chains with constant coefficients agree if they agree on simplices. -/
theorem hom_ext {X : Type u} [TopologicalSpace X] {n : ℕ} {N : Type*} [AddCommGroup N]
    [Module R N] {f g : Chain (constant X M) n →ₗ[R] N}
    (h : ∀ σ a, f (single M σ a) = g (single M σ a)) : f = g := by
  classical exact DFinsupp.lhom_ext h

/-- The boundary of a simplex with a constant coefficient. -/
theorem boundary_single {X : Type u} [TopologicalSpace X] {n : ℕ}
    (σ : C(stdSimplex ℝ (Fin (n + 2)), X)) (a : M) :
    boundary (constant X M) n (single M σ a) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • single M (σ.comp (simplexMap i.succAbove)) a :=
  LocalCoefficients.boundary_single (constant X M) σ a

/-- A simplex in a subspace is a chain of the subspace. -/
theorem single_mem {X : Type u} [TopologicalSpace X] {n : ℕ} {S : Set X}
    {σ : C(stdSimplex ℝ (Fin (n + 1)), X)} (h : Set.range σ ⊆ S) (a : M) :
    single M σ a ∈ chainsIn _ S n := fun τ hτ => by
  classical
  by_cases e : σ = τ
  · exact e ▸ h
  · exact absurd (DFinsupp.single_eq_of_ne (Ne.symm e)) hτ

/-- The homology in degree zero of a nonempty space does not vanish for constant coefficients other
than zero. -/
theorem not_isZero_relativeHomology_empty {X : Type u} [TopologicalSpace X] [Nonempty X]
    [Nontrivial M] : ¬ Limits.IsZero (relativeHomology (constant X M) ∅ 0) := fun h => by
  classical
  obtain ⟨a, ha⟩ := exists_ne (0 : M)
  obtain ⟨c, hc⟩ := isZero_relativeHomology_zero_iff.1 h (single M (.const _ (Classical.arbitrary X)) a)
  have hc' : boundary _ 0 c - single M (.const _ (Classical.arbitrary X)) a = 0 := by
    ext1 σ
    by_contra hσ
    exact hc σ hσ ⟨stdSimplex.vertex 0, rfl⟩
  let ε : Chain (constant X M) 0 →ₗ[R] M := DFinsupp.lsum R fun _ => LinearMap.id
  have hε (σ : C(stdSimplex ℝ (Fin 1), X)) (m : M) : ε (single M σ m) = m := DFinsupp.lsum_single ..
  have hd : ε ∘ₗ boundary _ 0 = 0 := hom_ext M fun σ m => by
    rw [LinearMap.comp_apply, boundary_single, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp [hε]
  have := congrArg ε hc'
  rw [map_sub, hε, map_zero, ← LinearMap.comp_apply, hd] at this
  exact ha (by simpa using this)

section StarConvex

/-- The coordinates of a point of a face. -/
theorem simplexMap_succAbove {n : ℕ} (i : Fin (n + 2)) (x : stdSimplex ℝ (Fin (n + 1)))
    (j : Fin (n + 1)) : simplexMap i.succAbove x (i.succAbove j) = x j := by
  rw [simplexMap, ContinuousMap.coe_mk, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  simp [Finset.filter_eq']

/-- On the face opposite a vertex its coordinate is zero. -/
theorem simplexMap_self {n : ℕ} (i : Fin (n + 2)) (x : stdSimplex ℝ (Fin (n + 1))) :
    simplexMap i.succAbove x i = 0 := by
  rw [simplexMap, ContinuousMap.coe_mk, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  simp [Fin.succAbove_ne]

variable {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E] {Y : Set E} {b : Y} (hb : StarConvex ℝ (b : E) Y)

/-- The face of the cone opposite its apex. -/
theorem cone_comp_zero {n : ℕ} (σ : C(stdSimplex ℝ (Fin (n + 1)), Y)) :
    (cone b hb σ).comp (simplexMap (Fin.succAbove 0)) = σ := by
  ext x
  have h0 := simplexMap_self 0 x
  refine (cone_apply hb σ _ x fun i => ?_).trans
    (by rw [h0, zero_smul, zero_add, sub_zero, one_smul])
  rw [h0, sub_zero, one_mul]
  exact simplexMap_succAbove 0 x i

/-- The other faces of the cone. -/
theorem cone_comp_succ {n : ℕ} (σ : C(stdSimplex ℝ (Fin (n + 2)), Y)) (i : Fin (n + 2)) :
    (cone b hb σ).comp (simplexMap i.succ.succAbove) =
      cone b hb (σ.comp (simplexMap i.succAbove)) := by
  ext t
  obtain ⟨x, hx⟩ := exists_eq_mul t
  have h0 : simplexMap i.succ.succAbove t 0 = t 0 := simplexMap_succAbove i.succ t 0
  rw [cone_apply hb _ t x hx, ContinuousMap.comp_apply,
    cone_apply hb σ _ (simplexMap i.succAbove x), h0]
  · rfl
  · intro j
    rw [h0]
    rcases eq_or_ne j i with rfl | hj
    · rw [simplexMap_self, simplexMap_self, mul_zero]
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
      rw [simplexMap_succAbove, ← hx, ← Fin.succ_succAbove_succ, simplexMap_succAbove]

open scoped Classical in
/-- The cone operator on chains with constant coefficients. -/
noncomputable def coneChain (n : ℕ) :
    Chain (constant Y M) n →ₗ[R] Chain (constant Y M) (n + 1) :=
  DFinsupp.lsum R fun σ => single M (cone b hb σ)

/-- The cone operator on a simplex. -/
theorem coneChain_single {n : ℕ} (σ : C(stdSimplex ℝ (Fin (n + 1)), Y)) (a : M) :
    coneChain M hb n (single M σ a) = single M (cone b hb σ) a := by
  classical exact DFinsupp.lsum_single ..

/-- In positive degrees the cone operator is a contraction. -/
theorem boundary_coneChain_succ {n : ℕ} (c : Chain (constant Y M) (n + 1)) :
    boundary _ (n + 1) (coneChain M hb (n + 1) c) = c - coneChain M hb n (boundary _ n c) := by
  refine LinearMap.congr_fun (f := boundary _ (n + 1) ∘ₗ coneChain M hb (n + 1))
    (g := LinearMap.id - coneChain M hb n ∘ₗ boundary _ n) (hom_ext M fun σ a => ?_) c
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, coneChain_single,
    boundary_single, map_sum, map_zsmul]
  rw [Fin.sum_univ_succ]
  simp only [cone_comp_zero, cone_comp_succ]
  simp [pow_succ, sub_eq_add_neg]

/-- In degree zero the cone operator joins a chain to one at the apex. -/
theorem sub_boundary_coneChain_zero (c : Chain (constant Y M) 0) {S : Set Y} (hbS : b ∈ S) :
    c - boundary _ 0 (coneChain M hb 0 c) ∈ chainsIn _ S 0 := by
  refine (Submodule.Quotient.mk_eq_zero (chainsIn _ S 0)).1 (LinearMap.congr_fun
    (f := (chainsIn _ S 0).mkQ ∘ₗ (LinearMap.id - boundary _ 0 ∘ₗ coneChain M hb 0)) (g := 0)
    (hom_ext M fun σ a => (Submodule.Quotient.mk_eq_zero _).2 ?_) c)
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, coneChain_single,
    boundary_single]
  have h : Set.range ((cone b hb σ).comp (simplexMap (Fin.succAbove (Fin.succ 0)))) ⊆ S := by
    rintro _ ⟨t, rfl⟩
    have ht : simplexMap (Fin.succAbove (Fin.succ 0)) t 0 = 1 := by
      rw [← stdSimplex.sum_eq_one t, Fin.sum_univ_one]
      exact simplexMap_succAbove (Fin.succ 0) t 0
    obtain ⟨x, hx⟩ := exists_eq_mul (simplexMap (Fin.succAbove (Fin.succ 0)) t)
    have hc := cone_apply hb σ _ x hx
    rw [ht, one_smul, sub_self, zero_smul, add_zero] at hc
    rwa [ContinuousMap.comp_apply, Subtype.ext hc]
  rw [Fin.sum_univ_succ, cone_comp_zero, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simpa using single_mem M h a

include hb in
/-- The relative homology of a star convex set and a smaller set that is star convex about the same
point vanishes for constant coefficients. -/
theorem isZero_relativeHomology_of_starConvex {S : Set Y} (hbS : b ∈ S)
    (hS : StarConvex ℝ (b : E) (Subtype.val '' S)) (n : ℕ) :
    Limits.IsZero (relativeHomology (constant Y M) S n) := by
  have hcone {n : ℕ} {σ : C(stdSimplex ℝ (Fin (n + 1)), Y)} (h : Set.range σ ⊆ S) :
      Set.range (cone b hb σ) ⊆ S := by
    rintro _ ⟨t, rfl⟩
    obtain ⟨x, hx⟩ := exists_eq_mul t
    obtain ⟨y, hy, hy'⟩ := hS ⟨σ x, h ⟨x, rfl⟩, rfl⟩ (stdSimplex.zero_le t 0)
      (sub_nonneg.2 (stdSimplex.le_one t 0)) (add_sub_cancel _ _)
    rwa [Subtype.ext ((cone_apply hb σ t x hx).trans hy'.symm)]
  have hmem {n : ℕ} {c : Chain (constant Y M) n} (hc : c ∈ chainsIn _ S n) :
      coneChain M hb n c ∈ chainsIn _ S (n + 1) := by
    classical
    rw [← DFinsupp.sum_single (f := c), DFinsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun σ hσ => ?_
    exact (coneChain_single M hb σ (c σ)).symm ▸
      single_mem M (hcone (hc σ (DFinsupp.mem_support_iff.1 hσ))) _
  cases n with
  | zero => exact isZero_relativeHomology_zero_iff.2 fun c =>
      ⟨coneChain M hb 0 c, sub_mem_comm_iff.1 (sub_boundary_coneChain_zero M hb c hbS)⟩
  | succ n =>
    refine isZero_relativeHomology_succ_iff.2 fun c hc =>
      ⟨coneChain M hb (n + 1) c, sub_mem_comm_iff.1 ?_⟩
    rw [boundary_coneChain_succ, sub_sub_cancel]
    exact hmem hc

end StarConvex

end Published2.LocalCoefficients.Constant
