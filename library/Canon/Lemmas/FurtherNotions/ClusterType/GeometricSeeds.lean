/-
Labelled seeds with frozen variables as images of seeds of geometric type.
-/
import Canon.Cluster.ReachableClusters
import Canon.Lemmas.Cluster.ExchangeType
import Canon.Lemmas.StatementNotions.UpperClusterAlgebra.AtOne
import Canon.MarkedSurface.BandGraph.GeometricType

/-!
# Labelled seeds and seeds of geometric type

A labelled seed with frozen variables is a family in a field and a matrix with a row for each
variable.  It can be the image of a seed with tropical coefficients whose extended exchange matrix
is this matrix.  Then the labelled seeds reached from it are the images of the seeds reached from
the other one.

## Main definitions

* `FurtherNotions.IsGeometricImage`: a labelled seed is the image of a seed of geometric type.

## Main results

* `FurtherNotions.IsGeometricImage.mutationAt`: mutation keeps this.
* `FurtherNotions.IsGeometricImage.clusterVariables_eq`: the cluster variables.
-/

open Cluster Cluster.SemifieldSeed ClusterAlgebra
open StatementNotions.UpperClusterAlgebra (prod_zpow_add_one)

noncomputable section

namespace FurtherNotions

variable {P F ι J : Type*} [CoefficientSemifield P] [Field F] [Algebra (MonoidAlgebra ℤ P) F]
  [Fintype ι] [Fintype J] {S : SemifieldSeed P F ι} {u : J → P} {E : Matrix (ι ⊕ J) ι ℤ}

/-- The exchange relation of geometric type, in the cluster and the frozen variables. -/
theorem exchangeVariable_eq (h : S.IsGeometricType u E) (k : ι) :
    S.exchangeVariable k = (∏ v, Sum.elim S.x (fun j => coeff (u j)) v ^ (E v k).toNat +
      ∏ v, Sum.elim S.x (fun j => coeff (u j)) v ^ (-E v k).toNat) / S.x k := by
  have hB : ∀ i, E (Sum.inl i) k = S.B i k := fun i => congrFun (congrFun h.toRows₁_eq i) k
  have hu : ∀ j, (coeff (u j) : F) ≠ 0 := fun j => ((Group.isUnit _).map coeff).ne_zero
  have h1 : (coeff (S.y k + 1) : F) * ∏ j, coeff (u j) ^ (-E (Sum.inr j) k).toNat = 1 := by
    rw [h.y_eq k, prod_zpow_add_one h.isTropicalSemifield, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun j _ => ?_
    rw [map_zpow, ← zpow_natCast, ← zpow_add₀ (hu j)]
    convert zpow_zero _ using 2
    show min (E (Sum.inr j) k) 0 + _ = 0
    omega
  have h2 : (coeff (S.y k) : F) * ∏ j, coeff (u j) ^ (-E (Sum.inr j) k).toNat =
      ∏ j, coeff (u j) ^ (E (Sum.inr j) k).toNat := by
    rw [h.y_eq k, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [map_zpow, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hu j)]
    congr 1
    show E (Sum.inr j) k + _ = _
    omega
  simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, hB]
  rw [exchangeVariable, ← div_div]
  congr 1
  rw [div_eq_iff (left_ne_zero_of_mul_eq_one h1), ← h2]
  linear_combination -(∏ i, S.x i ^ (-S.B i k).toNat +
    coeff (S.y k) * ∏ i, S.x i ^ (S.B i k).toNat) * h1

variable [DecidableEq ι] [DecidableEq J]

/-- The mutation of a seed of geometric type is of geometric type, with the mutated matrix. -/
theorem mutate_isGeometricType (h : S.IsGeometricType u E) (k : ι) :
    (S.mutate k).IsGeometricType u (matrixMutation Sum.inl E k) := by
  have hB : ∀ i j, E (Sum.inl i) j = S.B i j := fun i j => congrFun (congrFun h.toRows₁_eq i) j
  refine ⟨h.isTropicalSemifield, Matrix.ext fun i j => ?_, fun j => ?_⟩
  · simp [SemifieldSeed.mutate, matrixMutation, hB]
  by_cases hj : j = k
  · subst hj
    simp [SemifieldSeed.mutate, matrixMutation, h.y_eq]
  have key : ∀ r, E.toRows₂ r j + E.toRows₂ r k * max (S.B k j) 0 + min (E.toRows₂ r k) 0 *
      -S.B k j = (matrixMutation Sum.inl E k).toRows₂ r j := fun r => by
    simp only [Matrix.toRows₂_apply]
    rw [matrixMutation_of_ne _ _ _ _ _ Sum.inr_ne_inl hj, hB]
    rcases le_total 0 (E (Sum.inr r) k) with h1 | h1 <;>
      rcases le_total 0 (S.B k j) with h2 | h2 <;>
        simp only [max_eq_left, max_eq_right, min_eq_left, min_eq_right, neg_nonneg.2,
          neg_nonpos.2, h1, h2] <;> ring
  simp only [SemifieldSeed.mutate, if_neg hj]
  rw [h.y_eq k, prod_zpow_add_one h.isTropicalSemifield, h.y_eq j,
    ← Finset.prod_zpow, ← Finset.prod_zpow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun r _ => by rw [← key, zpow_add, zpow_add, zpow_mul, zpow_mul]

variable {K : Type*} [Field K] {m : ℕ} {ex : Finset (Fin m)}

/-- The labelled seed `T` is the image under `f` of the seed `S` of geometric type with frozen
variables `u`; the labels `φ` are the exchangeable ones, by `e`, and the frozen ones. -/
structure IsGeometricImage (φ : ι ⊕ J ≃ Fin m) (e : ι ≃ ex) (f : F →+* K) (u : J → P)
    (S : SemifieldSeed P F ι) (T : (Fin m → K) × Matrix (Fin m) ex ℤ) : Prop where
  /-- The matrix of the labelled seed is the extended exchange matrix. -/
  isGeometricType : S.IsGeometricType u (T.2.submatrix φ e)
  /-- The members are the images of the cluster variables and of the frozen variables. -/
  apply_eq : ∀ v, T.1 (φ v) = f (Sum.elim S.x (fun j => coeff (u j)) v)

variable {φ : ι ⊕ J ≃ Fin m} {e : ι ≃ ex} {f : F →+* K}
  {T : (Fin m → K) × Matrix (Fin m) ex ℤ}

/-- Mutation keeps being an image. -/
theorem IsGeometricImage.mutationAt (hφ : ∀ i, φ (Sum.inl i) = e i)
    (h : IsGeometricImage φ e f u S T) (k : ι) :
    IsGeometricImage φ e f u (S.mutate k) (SkewSymmetrizableSeed.mutationAt (e k) T.1 T.2) := by
  refine ⟨?_, fun v => ?_⟩
  · convert mutate_isGeometricType h.isGeometricType k using 1
    ext v j
    simp [SkewSymmetrizableSeed.mutationAt, matrixMutation, ← hφ]
  rcases eq_or_ne v (Sum.inl k) with rfl | hv
  · have hx : f (S.x k) = T.1 (e k) := by rw [← hφ, h.apply_eq, Sum.elim_inl]
    have hp : ∀ n : Fin m → ℕ, f (∏ v, Sum.elim S.x (fun j => coeff (u j)) v ^ n (φ v)) =
        ∏ i, T.1 i ^ n i := fun n => by
      rw [map_prod, ← φ.prod_comp]
      exact Finset.prod_congr rfl fun v _ => by rw [map_pow, h.apply_eq]
    rw [Sum.elim_inl, hφ]
    simp only [SkewSymmetrizableSeed.mutationAt, SemifieldSeed.mutate, Function.update_self]
    rw [exchangeVariable_eq h.isGeometricType, map_div₀, map_add, hx]
    exact congrArg₂ _ (congrArg₂ _ (hp fun i => (T.2 i (e k)).toNat).symm
      (hp fun i => (-T.2 i (e k)).toNat).symm) rfl
  · have hne : φ v ≠ e k := fun h' => hv (φ.injective (h'.trans (hφ k).symm))
    simp only [SkewSymmetrizableSeed.mutationAt, Function.update_of_ne hne, h.apply_eq]
    rcases v with i | j
    · have hi : i ≠ k := fun h' => hv (congrArg _ h')
      simp [SemifieldSeed.mutate, hi]
    · rfl

/-- The seeds reached from an image are images. -/
theorem IsGeometricImage.exists_reachable (hφ : ∀ i, φ (Sum.inl i) = e i)
    (h : IsGeometricImage φ e f u S T) {T' : (Fin m → K) × Matrix (Fin m) ex ℤ}
    (hT : SkewSymmetrizableSeed.LabelledReachable T T') :
    ∃ S', S.Reachable S' ∧ IsGeometricImage φ e f u S' T' := by
  induction hT with
  | refl => exact ⟨S, .refl, h⟩
  | tail _ hk ih =>
    obtain ⟨k, rfl⟩ := hk
    obtain ⟨S', hS, h'⟩ := ih
    exact ⟨S'.mutate (e.symm k), hS.tail ⟨_, rfl⟩, by
      simpa using h'.mutationAt hφ (e.symm k)⟩

/-- The seeds reached from a seed have images reached from the image. -/
theorem IsGeometricImage.exists_labelledReachable (hφ : ∀ i, φ (Sum.inl i) = e i)
    (h : IsGeometricImage φ e f u S T) {S' : SemifieldSeed P F ι} (hS : S.Reachable S') :
    ∃ T', SkewSymmetrizableSeed.LabelledReachable T T' ∧ IsGeometricImage φ e f u S' T' := by
  induction hS with
  | refl => exact ⟨T, .refl, h⟩
  | tail _ hk ih =>
    obtain ⟨k, rfl⟩ := hk
    obtain ⟨T', hT, h'⟩ := ih
    exact ⟨_, hT.tail ⟨e k, rfl⟩, h'.mutationAt hφ k⟩

/-- The cluster variables of an image are the images of the cluster variables and the frozen
variables. -/
theorem IsGeometricImage.clusterVariables_eq (hφ : ∀ i, φ (Sum.inl i) = e i)
    (h : IsGeometricImage φ e f u S T) :
    SkewSymmetrizableSeed.clusterVariables T =
      f '' S.clusterVariables ∪ Set.range fun j => f (coeff (u j)) := by
  ext z
  constructor
  · rintro ⟨T', hT, i, rfl⟩
    obtain ⟨S', hS, h'⟩ := h.exists_reachable hφ hT
    obtain ⟨v, rfl⟩ := φ.surjective i
    rw [h'.apply_eq]
    rcases v with i | j
    · exact .inl ⟨_, Set.mem_biUnion hS ⟨i, rfl⟩, rfl⟩
    · exact .inr ⟨j, rfl⟩
  · rintro (⟨x, hx, rfl⟩ | ⟨j, rfl⟩)
    · obtain ⟨S', hS, i, rfl⟩ := Set.mem_iUnion₂.1 hx
      obtain ⟨T', hT, h'⟩ := h.exists_labelledReachable hφ hS
      exact ⟨T', hT, φ (.inl i), h'.apply_eq _⟩
    · exact ⟨T, .refl, φ (.inr j), h.apply_eq _⟩

end FurtherNotions
