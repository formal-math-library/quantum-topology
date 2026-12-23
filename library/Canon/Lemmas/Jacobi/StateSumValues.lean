import Canon.Lemmas.Jacobi.StateSum
import Canon.Lemmas.Jacobi.Sum
import Canon.Jacobi.Operations

/-!
# State sums of the alternating tensor on the theta graph, the tripod and the necklace graph

The state sum of a graph with renamed legs, the state sum of a disjoint union, which is the
product of the state sums, and the values of the state sum of the alternating tensor on three
colours on the theta graph, on two disjoint theta graphs, on the tripod and on the necklace
graph, the connected sum of two theta graphs.
-/

noncomputable section

namespace Jacobi

open Diagram

namespace Diagram

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]
variable {V L L' : Type*} [Fintype V] [Fintype L] [Fintype L'] [DecidableEq V] [DecidableEq L]
  [DecidableEq L']

/-- The state sum of a graph with renamed legs is the state sum with the colours of the legs
read through the renaming. -/
theorem stateSum_relabelLegs (f : ι → ι → ι → R) (D : Diagram V L) (g : L ≃ L') (c' : L' → ι) :
    stateSum f (D.relabelLegs g) c' = stateSum f D (c' ∘ g) := by
  rw [relabelLegs, stateSum_map]
  unfold stateSum vertexProd
  refine Finset.sum_congr rfl fun col _ => ?_
  refine if_congr (and_congr Iff.rfl ?_) rfl rfl
  constructor
  · intro h l
    have := h (g l)
    simpa [legEquiv] using this
  · intro h l'
    have := h (g.symm l')
    simpa [legEquiv] using this

variable {W M : Type*} [Fintype W] [Fintype M] [DecidableEq W] [DecidableEq M]

/-- The state sum of a disjoint union of two graphs is the product of their state sums. -/
theorem stateSum_sum (f : ι → ι → ι → R) (D : Diagram V L) (E : Diagram W M) (c : L → ι)
    (d : M → ι) :
    stateSum f (D.sum E) (Sum.elim c d) = stateSum f D c * stateSum f E d := by
  unfold stateSum
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Fintype.sum_equiv (((sumEquiv V W L M).symm.arrowCongr (Equiv.refl ι)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)) _ _ fun col => ?_
  rw [ite_zero_mul_ite_zero]
  refine if_congr ?_ ?_ rfl
  · constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⟨fun x => ?_, fun l => ?_⟩, ⟨fun y => ?_, fun m => ?_⟩⟩
      · have := h1 (sumEquiv V W L M (Sum.inl x))
        rw [sum_pair_inl] at this
        simpa using this
      · simpa [sumEquiv] using h2 (Sum.inl l)
      · have := h1 (sumEquiv V W L M (Sum.inr y))
        rw [sum_pair_inr] at this
        simpa using this
      · simpa [sumEquiv] using h2 (Sum.inr m)
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      refine ⟨fun z => ?_, fun l => ?_⟩
      · obtain ⟨z, rfl⟩ := (sumEquiv V W L M).surjective z
        rcases z with x | y
        · rw [sum_pair_inl]
          simpa using h1 x
        · rw [sum_pair_inr]
          simpa using h3 y
      · rcases l with l | m
        · simpa [sumEquiv] using h2 l
        · simpa [sumEquiv] using h4 m
  · unfold vertexProd
    rw [Fintype.prod_sum_type]
    rfl

end Diagram

/-- The edge of the theta graph to which a half-edge belongs. -/
def thetaEdge : HalfEdge (Fin 2) Empty → Fin 3
  | Sum.inl (v, i) => if v = 0 then i else -i
  | Sum.inr e => e.elim

/-- The state sum of the alternating tensor on the theta graph. -/
theorem stateSum_epsilonInt_theta (c : Empty → Fin 3) : theta.stateSum epsilonInt c = -6 := by
  rw [stateSum_eq_sum_comp epsilonInt theta c thetaEdge (by decide) (by decide)]
  simp only [sum_fin_succ_fun, sum_fin_zero_fun, IsEmpty.forall_iff, if_true]
  decide

/-- The state sum of the alternating tensor on two disjoint theta graphs. -/
theorem stateSum_epsilonInt_theta_sum_theta (c : Empty ⊕ Empty → Fin 3) :
    (theta.sum theta).stateSum epsilonInt c = 36 := by
  rw [← Sum.elim_comp_inl_inr c, stateSum_sum, stateSum_epsilonInt_theta,
    stateSum_epsilonInt_theta]
  norm_num

/-- The edge of the tripod to which a half-edge belongs, named by its leg. -/
def tripodEdge : HalfEdge (Fin 1) (Fin 3) → Fin 3
  | Sum.inl (_, i) => i
  | Sum.inr i => i

/-- The state sum of the alternating tensor on the tripod is the tensor itself. -/
theorem stateSum_epsilonInt_tripod (c : Fin 3 → Fin 3) :
    tripod.stateSum epsilonInt c = epsilonInt (c 0) (c 1) (c 2) := by
  rw [stateSum_eq_sum_comp epsilonInt tripod c tripodEdge (by decide) (by decide)]
  have h : ∀ k : Fin 3 → Fin 3, (∀ l, k (tripodEdge (Sum.inr l)) = c l) ↔ k = c := fun k =>
    ⟨fun hk => funext hk, fun hk l => congrFun hk l⟩
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [vertexProd, Fintype.prod_unique]
  rfl

namespace Diagram

/-- The pairing of the graph with four vertices made of two double edges joined in a ring. -/
def necklaceFun : HalfEdge (Fin 4) Empty → HalfEdge (Fin 4) Empty
  | Sum.inl (v, i) => Sum.inl (if i = 0 then 3 - v else if v = 0 then 1 else if v = 1 then 0
      else if v = 2 then 3 else 2, -i)
  | Sum.inr e => Sum.inr e

theorem necklaceFun_involutive : Function.Involutive necklaceFun := by
  intro x; revert x; decide

/-- The graph with four vertices `0, 1, 2, 3` in which `0, 1` and `2, 3` are joined by double
edges, and `0, 3` and `1, 2` by single edges: the connected sum of two theta graphs. -/
def necklace : Diagram (Fin 4) Empty where
  pair := necklaceFun_involutive.toPerm
  pair_pair := necklaceFun_involutive
  pair_ne := by decide

end Diagram

/-- The edge of the necklace graph to which a half-edge belongs. -/
def necklaceEdge : HalfEdge (Fin 4) Empty → Fin 6
  | Sum.inl (v, i) => ![![0, 2, 3], ![1, 3, 2], ![1, 4, 5], ![0, 5, 4]] v i
  | Sum.inr e => e.elim

/-- The state sum of the alternating tensor on the necklace graph. -/
theorem stateSum_epsilonInt_necklace (c : Empty → Fin 3) :
    necklace.stateSum epsilonInt c = 12 := by
  rw [stateSum_eq_sum_comp epsilonInt necklace c necklaceEdge (by decide) (by decide)]
  have h (k : Fin 6 → Fin 3) : vertexProd epsilonInt (k ∘ necklaceEdge) =
      epsilonInt (k 0) (k 2) (k 3) * epsilonInt (k 1) (k 3) (k 2) * epsilonInt (k 1) (k 4) (k 5) *
        epsilonInt (k 0) (k 5) (k 4) := Fin.prod_univ_four _
  simp only [h, sum_fin_succ_fun, sum_fin_zero_fun, IsEmpty.forall_iff, if_true]
  change ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, epsilonInt a c d * epsilonInt b d c * epsilonInt b e f *
    epsilonInt a f e = 12
  decide

namespace Diagram

/-- The connected sum of two theta graphs along their first half-edges is the necklace graph, up
to the names of the vertices. -/
theorem connSum_theta_theta :
    ((theta.connSum theta (Sum.inl (0, 0)) (Sum.inl (0, 0))).relabelLegs
      (Equiv.sumEmpty Empty Empty)).relabel finSumFinEquiv = necklace := by
  ext x
  revert x
  decide

end Diagram

end Jacobi
