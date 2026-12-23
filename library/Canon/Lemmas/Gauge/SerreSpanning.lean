/-
Spanning sets of the Lie algebra of a Cartan matrix from a table of positive root vectors.
-/
import Canon.Lemmas.Gauge.Serre

/-!
# Spanning sets of the Lie algebra of a Cartan matrix

Let `H i`, `E i`, `F i` satisfy the relations of Chevalley (`CartanMatrix.ChevalleyRelations`)
and let `x k` be vectors, each either some `E j` or a bracket `[E j, x k']` with `k' < k`. If the
span of the `x k` contains the `E i` and is stable under every `ad E j`, then the span of the
`H i` together with the `x k` is stable under all `ad H i` and `ad E i`, and `ad F i` takes
each `x k` into it (`CartanMatrix.ChevalleyRelations.lie_mem_posSpan`). With the same statement
for the negative side this gives a spanning set of `Matrix.ToLieAlgebra ℂ A`
(`CartanMatrix.serre_span_eq_top_of_rootVectors`).
-/

noncomputable section

namespace CartanMatrix

variable {ι : Type*} [DecidableEq ι]

/-- The image in the Lie algebra of a Cartan matrix of an iterated adjoint action is the iterated
bracket. -/
theorem serreMk_ad_pow (A : Matrix ι ι ℤ) (x y : FreeLieAlgebra ℂ (Generators ι)) (n : ℕ) :
    serreMk A ((LieAlgebra.ad ℂ _ x ^ n) y) = (fun z => ⁅serreMk A x, z⁆)^[n] (serreMk A y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, LieAlgebra.ad_apply, serreMk_lie, ih,
      Function.iterate_succ_apply']

/-- The relation of Serre `(ad E i)^(-A i j) [E i, E j] = 0`. -/
theorem serre_ad_E_pow (A : Matrix ι ι ℤ) (i j : ι) :
    (fun z => ⁅serreE A i, z⁆)^[(-A i j).toNat] ⁅serreE A i, serreE A j⁆ = 0 := by
  have h := serreMk_eq_zero_of_mem A
    (x := Relations.adE ℂ A (i, j)) (Or.inl (Or.inr ⟨(i, j), rfl⟩))
  simp only [Relations.adE, Function.uncurry_apply_pair, Function.comp_apply,
    serreMk_ad_pow, serreMk_lie] at h
  exact h

/-- The relation of Serre `(ad F i)^(-A i j) [F i, F j] = 0`. -/
theorem serre_ad_F_pow (A : Matrix ι ι ℤ) (i j : ι) :
    (fun z => ⁅serreF A i, z⁆)^[(-A i j).toNat] ⁅serreF A i, serreF A j⁆ = 0 := by
  have h := serreMk_eq_zero_of_mem A (x := Relations.adF ℂ A (i, j)) (Or.inr ⟨(i, j), rfl⟩)
  simp only [Relations.adF, Function.uncurry_apply_pair, Function.comp_apply,
    serreMk_ad_pow, serreMk_lie] at h
  exact h

/-- The relations of Chevalley for a family `H i`, `E i`, `F i` in a Lie algebra. -/
structure ChevalleyRelations {L : Type*} [LieRing L] [LieAlgebra ℂ L] (A : Matrix ι ι ℤ)
    (H E F : ι → L) : Prop where
  /-- The `H i` commute. -/
  lie_H_H : ∀ i j, ⁅H i, H j⁆ = 0
  /-- `[E i, F j] = δ_{ij} H i`. -/
  lie_E_F : ∀ i j, ⁅E i, F j⁆ = if i = j then H i else 0
  /-- `[H i, E j] = A i j E j`. -/
  lie_H_E : ∀ i j, ⁅H i, E j⁆ = A i j • E j
  /-- `[H i, F j] = -A i j F j`. -/
  lie_H_F : ∀ i j, ⁅H i, F j⁆ = -(A i j • F j)

/-- The generators of the Lie algebra of a Cartan matrix satisfy the relations of Chevalley. -/
theorem chevalleyRelations_serre (A : Matrix ι ι ℤ) :
    ChevalleyRelations A (serreH A) (serreE A) (serreF A) :=
  ⟨serre_lie_H_H A, serre_lie_E_F A, serre_lie_H_E A, serre_lie_H_F A⟩

namespace ChevalleyRelations

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] {A : Matrix ι ι ℤ} {H E F : ι → L}

/-- The relations are kept by exchanging `E` and `F` and negating `H`. -/
theorem swap (R : ChevalleyRelations A H E F) : ChevalleyRelations A (-H) F E where
  lie_H_H i j := by simp [R.lie_H_H]
  lie_E_F i j := by
    rw [← lie_skew, R.lie_E_F]
    by_cases h : i = j
    · subst h
      simp
    · simp [h, Ne.symm h]
  lie_H_E i j := by simp [R.lie_H_F]
  lie_H_F i j := by simp [R.lie_H_E]

variable (R : ChevalleyRelations A H E F) {m : ℕ} {x : Fin m → L}
  (hgen : ∀ k, (∃ j, x k = E j) ∨ ∃ j, ∃ k' < k, x k = ⁅E j, x k'⁆)
  (hE : ∀ i, E i ∈ Submodule.span ℂ (Set.range x))
  (hadE : ∀ j k, ⁅E j, x k⁆ ∈ Submodule.span ℂ (Set.range x))

include R hgen in
/-- A vector built from the `E j` by brackets is an eigenvector of every `ad H i`. -/
theorem exists_lie_H_eq_smul (i : ι) (k : Fin m) : ∃ c : ℂ, ⁅H i, x k⁆ = c • x k := by
  induction k using WellFoundedLT.induction with
  | _ k ih =>
    rcases hgen k with ⟨j, hj⟩ | ⟨j, k', hk', hj⟩
    · refine ⟨(A i j : ℂ), ?_⟩
      rw [hj, R.lie_H_E, Int.cast_smul_eq_zsmul]
    · obtain ⟨c, hc⟩ := ih k' hk'
      refine ⟨(A i j : ℂ) + c, ?_⟩
      rw [hj, leibniz_lie, R.lie_H_E, hc, lie_smul, smul_lie, add_smul,
        Int.cast_smul_eq_zsmul]

/-- A bracket with a fixed element takes a span into a subspace if it takes the spanning set
there. -/
theorem lie_mem_of_mem_span {g : L} {s : Set L} {W : Submodule ℂ L}
    (h : ∀ y ∈ s, ⁅g, y⁆ ∈ W) {y : L} (hy : y ∈ Submodule.span ℂ s) : ⁅g, y⁆ ∈ W := by
  have hle : Submodule.span ℂ s ≤ W.comap (LieAlgebra.ad ℂ L g) :=
    Submodule.span_le.mpr fun y hy => h y hy
  exact hle hy

include R hgen hE hadE in
/-- The span of the `H i` and the positive root vectors is stable under `ad H i` and `ad E i`,
and `ad F i` takes the root vectors into it. -/
theorem lie_mem_posSpan (i : ι) :
    (∀ k, ⁅H i, x k⁆ ∈ Submodule.span ℂ (Set.range H ∪ Set.range x)) ∧
    (∀ y ∈ Submodule.span ℂ (Set.range H ∪ Set.range x),
      ⁅E i, y⁆ ∈ Submodule.span ℂ (Set.range H ∪ Set.range x)) ∧
    (∀ k, ⁅F i, x k⁆ ∈ Submodule.span ℂ (Set.range H ∪ Set.range x)) := by
  set W := Submodule.span ℂ (Set.range H ∪ Set.range x) with hW
  have hxW : Submodule.span ℂ (Set.range x) ≤ W := Submodule.span_mono Set.subset_union_right
  have hHW : ∀ j, H j ∈ W := fun j => Submodule.subset_span (Or.inl ⟨j, rfl⟩)
  have hadH : ∀ i k, ⁅H i, x k⁆ ∈ W := fun i k => by
    obtain ⟨c, hc⟩ := exists_lie_H_eq_smul R hgen i k
    rw [hc]
    exact W.smul_mem c (Submodule.subset_span (Or.inr ⟨k, rfl⟩))
  have hadEW : ∀ j, ∀ y ∈ W, ⁅E j, y⁆ ∈ W := fun j y hy => by
    refine lie_mem_of_mem_span ?_ hy
    rintro _ (⟨l, rfl⟩ | ⟨k, rfl⟩)
    · rw [← lie_skew, R.lie_H_E]
      exact W.neg_mem (Submodule.smul_of_tower_mem W _ (hxW (hE j)))
    · exact hxW (hadE j k)
  refine ⟨hadH i, hadEW i, fun k => ?_⟩
  induction k using WellFoundedLT.induction with
  | _ k ih =>
    rcases hgen k with ⟨j, hj⟩ | ⟨j, k', hk', hj⟩
    · rw [hj, ← lie_skew, R.lie_E_F]
      split_ifs
      · exact W.neg_mem (hHW j)
      · exact W.neg_mem W.zero_mem
    · rw [hj, leibniz_lie, ← lie_skew (F i) (E j), R.lie_E_F, neg_lie]
      refine W.add_mem (W.neg_mem ?_) (hadEW j _ (ih k' hk'))
      split_ifs
      · exact hadH j k'
      · rw [zero_lie]
        exact W.zero_mem

end ChevalleyRelations

/-- If the span of positive root vectors `x k`, built from the `E j` by brackets, contains the
`E i` and is stable under the `ad E j`, and likewise for negative root vectors `y k` and the
`F j`, then the `H i`, `x k` and `y k` span the Lie algebra of the Cartan matrix. -/
theorem serre_span_eq_top_of_rootVectors (A : Matrix ι ι ℤ) {m : ℕ}
    {x y : Fin m → Matrix.ToLieAlgebra ℂ A}
    (hx : ∀ k, (∃ j, x k = serreE A j) ∨ ∃ j, ∃ k' < k, x k = ⁅serreE A j, x k'⁆)
    (hxE : ∀ i, serreE A i ∈ Submodule.span ℂ (Set.range x))
    (hxadE : ∀ j k, ⁅serreE A j, x k⁆ ∈ Submodule.span ℂ (Set.range x))
    (hy : ∀ k, (∃ j, y k = serreF A j) ∨ ∃ j, ∃ k' < k, y k = ⁅serreF A j, y k'⁆)
    (hyF : ∀ i, serreF A i ∈ Submodule.span ℂ (Set.range y))
    (hyadF : ∀ j k, ⁅serreF A j, y k⁆ ∈ Submodule.span ℂ (Set.range y)) :
    Submodule.span ℂ (Set.range (serreH A) ∪ (Set.range x ∪ Set.range y)) = ⊤ := by
  set W := Submodule.span ℂ (Set.range (serreH A) ∪ (Set.range x ∪ Set.range y)) with hW
  have R := chevalleyRelations_serre A
  have P := R.lie_mem_posSpan hx hxE hxadE
  have N := R.swap.lie_mem_posSpan hy hyF hyadF
  have hxW : Submodule.span ℂ (Set.range x) ≤ W :=
    Submodule.span_mono fun z hz => Or.inr (Or.inl hz)
  have hyW : Submodule.span ℂ (Set.range y) ≤ W :=
    Submodule.span_mono fun z hz => Or.inr (Or.inr hz)
  have hHW : ∀ i, serreH A i ∈ W := fun i => Submodule.subset_span (Or.inl ⟨i, rfl⟩)
  have hP : Submodule.span ℂ (Set.range (serreH A) ∪ Set.range x) ≤ W :=
    Submodule.span_mono (Set.union_subset_union_right _ Set.subset_union_left)
  have hN : Submodule.span ℂ (Set.range (-serreH A) ∪ Set.range y) ≤ W := by
    refine Submodule.span_le.mpr ?_
    rintro _ (⟨i, rfl⟩ | ⟨k, rfl⟩)
    · exact W.neg_mem (hHW i)
    · exact hyW (Submodule.subset_span ⟨k, rfl⟩)
  refine serre_eq_top_of_lie_mem A W hHW (fun i => hxW (hxE i)) (fun i => hyW (hyF i))
    ?_ ?_ ?_ <;> intro i w hw <;> refine ChevalleyRelations.lie_mem_of_mem_span ?_ hw
  · rintro _ (⟨j, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩)
    · rw [serre_lie_H_H]
      exact W.zero_mem
    · exact hP ((P i).1 k)
    · have h := W.neg_mem (hN ((N i).1 k))
      simpa using h
  · rintro _ (⟨j, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩)
    · exact hP ((P i).2.1 _ (Submodule.subset_span (Or.inl ⟨j, rfl⟩)))
    · exact hxW (hxadE i k)
    · exact hN ((N i).2.2 k)
  · rintro _ (⟨j, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩)
    · rw [← lie_skew, serre_lie_H_F]
      exact W.neg_mem (W.neg_mem (Submodule.smul_of_tower_mem W _ (hyW (hyF i))))
    · exact hP ((P i).2.2 k)
    · exact hyW (hyadF i k)

end CartanMatrix
