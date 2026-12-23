import Canon.Lemmas.Jacobi.TreeWord
import Canon.Lemmas.Jacobi.TreeCount
import Canon.Lemmas.Algebra.Lie.BracketKernel

/-!
# The tree tensor lies in the kernel of the bracket map

For a tree with `n + 1` coloured legs, each word `T_v` is a Lie monomial of degree `n`, and the
tensor `∑_v a_{c(v)} ⊗ T_v` is sent to zero by the bracket `a ⊗ y ↦ ⁅a, y⁆`: it lies in `D_n(H)`.
The bracket of the root tensor `Ψ(J, K)` is `⁅J, K⁆`, so the bracket of `Ψ(J, K) + Ψ(K, J)`
vanishes; this is applied to the words seen through the two halves of an edge of the tree.
-/

noncomputable section

open TensorProduct

namespace FreeLieAlgebra

variable {R : Type*} [CommRing R] {X : Type*}

/-- The bracket of the root tensor: `Ψ(J, K)` is sent to `⁅J, K⁆`. -/
theorem tensorBracket_rootTensor (J K : FreeLieAlgebra R X) :
    tensorBracket R X (rootTensor R X J K) = ⁅J, K⁆ := by
  let S : Submodule R (FreeLieAlgebra R X) :=
    { carrier := {J | ∀ K, tensorBracket R X (rootTensor R X J K) = ⁅J, K⁆}
      add_mem' := fun {a b} ha hb K => by
        rw [map_add, LinearMap.add_apply, map_add, ha K, hb K, add_lie]
      zero_mem' := fun K => by rw [map_zero, LinearMap.zero_apply, map_zero, zero_lie]
      smul_mem' := fun c a ha K => by
        rw [map_smul, LinearMap.smul_apply, map_smul, ha K, smul_lie] }
  refine mem_of_monomial_mem S (fun m => ?_) J K
  induction m with
  | ih1 x =>
    intro K
    rw [monomial_of, rootTensor_of, tensorBracket_single_tmul]
  | ih2 a b iha ihb =>
    intro K
    rw [monomial_mul, rootTensor_lie, map_sub, iha, ihb, lie_lie]

end FreeLieAlgebra

namespace Jacobi

namespace Diagram

variable {V L : Type*} {R : Type*} [CommRing R] {X : Type*}

/-- The word read to any depth is homogeneous, of degree the number of legs met. -/
theorem lieWord_mem_gradedPart (D : Diagram V L) (c : L → X) (n : ℕ) (x : HalfEdge V L) :
    D.lieWord R c n x ∈ FreeLieAlgebra.gradedPart R X (Multiset.card (D.leaves n x)) := by
  induction n generalizing x with
  | zero => exact Submodule.zero_mem _
  | succ n ih =>
    rcases hp : D.pair x with ⟨v, i⟩ | l
    · rw [lieWord_succ_of_inl D c n hp, leaves_succ_of_inl D n hp, Multiset.card_add, add_comm]
      exact FreeLieAlgebra.lie_mem_gradedPart
        (p := Multiset.card (D.leaves n (Sum.inl (v, i + 2))))
        (q := Multiset.card (D.leaves n (Sum.inl (v, i + 1)))) (ih _) (ih _)
    · rw [lieWord_succ_of_inr D c n hp, leaves_succ_of_inr D n hp, Multiset.card_singleton]
      exact FreeLieAlgebra.of_mem_gradedPart_one _

variable [Fintype V] [Fintype L]

/-- In a connected graph without cycles the reading from a leg meets every other leg once. -/
theorem card_leaves_inr {D : Diagram V L} (hc : D.Connected) (hD : ¬ D.HasCycle) (l : L) :
    Multiset.card (D.leaves (Fintype.card (HalfEdge V L)) (Sum.inr l)) + 1 =
      Fintype.card L := by
  have h := congrArg Multiset.card (edgeLeaves_eq_univ hc hD (Sum.inr l))
  rw [edgeLeaves, Multiset.card_add] at h
  have h1 : D.leaves (Fintype.card (HalfEdge V L)) (D.pair (Sum.inr l)) = {l} := by
    rw [card_halfEdge_eq_succ (Sum.inr l : HalfEdge V L),
      leaves_succ_of_inr D _ (D.pair_pair (Sum.inr l))]
  rw [h1, Multiset.card_singleton] at h
  rw [h]
  rfl

/-- In a tree with `n + 1` legs the word seen from a leg has degree `n`. -/
theorem word_inr_mem_gradedPart {D : Diagram V L} (hc : D.Connected) (hD : ¬ D.HasCycle)
    (c : L → X) (l : L) :
    D.word R c (Sum.inr l) ∈ FreeLieAlgebra.gradedPart R X (Fintype.card L - 1) := by
  have h := lieWord_mem_gradedPart (R := R) D c (Fintype.card (HalfEdge V L)) (Sum.inr l)
  have h1 := card_leaves_inr hc hD l
  have h2 : Multiset.card (D.leaves (Fintype.card (HalfEdge V L)) (Sum.inr l)) =
      Fintype.card L - 1 := by omega
  rw [h2] at h
  exact h

/-- In a tree with `n + 1` coloured legs the tensor `∑_v a_{c(v)} ⊗ T_v` lies in `D_n(H)`. -/
theorem sum_single_tmul_word_mem_bracketKernel {D : Diagram V L} (hc : D.Connected)
    (hD : ¬ D.HasCycle) (c : L → X) :
    ∑ l : L, Finsupp.single (c l) (1 : R) ⊗ₜ[R] D.word R c (Sum.inr l) ∈
      FreeLieAlgebra.bracketKernelB R X (Fintype.card L - 1) := by
  rw [FreeLieAlgebra.mem_bracketKernel_iff_tensorBracket]
  refine ⟨Submodule.sum_mem _ fun l _ => ?_, ?_⟩
  · exact ⟨Finsupp.single (c l) (1 : R) ⊗ₜ[R]
      ⟨D.word R c (Sum.inr l), word_inr_mem_gradedPart hc hD c l⟩, by simp⟩
  · obtain ⟨a⟩ := hc.1
    obtain ⟨x, -⟩ := exists_vertexOf_eq a
    rw [sum_single_tmul_word hc hD c x, map_add, FreeLieAlgebra.tensorBracket_rootTensor,
      FreeLieAlgebra.tensorBracket_rootTensor, ← lie_skew (D.word R c x), neg_add_cancel]

end Diagram

namespace TangleDiagram

variable {S : Type}

/-- The tree tensor of a tree with `n + 1` legs lies in `D_n(H)`. -/
theorem treeTensor_mem_bracketKernel (R : Type*) [CommRing R] {D : TangleDiagram S}
    (hD : D.IsTree) :
    D.treeTensor R ∈ FreeLieAlgebra.bracketKernelB R S (Fintype.card D.L - 1) :=
  Diagram.sum_single_tmul_word_mem_bracketKernel hD.1 hD.2 D.site

/-- The tree tensor of a tree of degree `n` lies in `D_n(H)`. -/
theorem treeTensor_mem_bracketKernel_degree (R : Type*) [CommRing R] {D : TangleDiagram S}
    (hD : D.IsTree) : D.treeTensor R ∈ FreeLieAlgebra.bracketKernelB R S D.degree := by
  have h := treeTensor_mem_bracketKernel R hD
  rwa [hD.card_eq_degree_add_one, Nat.add_sub_cancel] at h

end TangleDiagram

end Jacobi

end
