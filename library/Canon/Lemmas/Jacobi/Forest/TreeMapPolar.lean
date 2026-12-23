import Canon.Jacobi.TreeMap
import Canon.Lemmas.Jacobi.Forest.PolarTreeMap
import Canon.Lemmas.Jacobi.TreeMapValues
import Canon.Lemmas.Jacobi.VertexFree

/-!
# The tree map from the polarised tree maps

The polarised tree map at a colour `j` sends a diagram without cycles to the sum, over its legs
`l` of the colour `j`, of the word read from `l` tensor the class of the other trees of the
diagram. Taking the coefficient of the empty diagram in the second factor keeps the terms of the
connected diagrams only, so that the sum over the colours is the map from trees to `H ⊗ L(H)`.

## Main definitions

* `Jacobi.TangleSpace.vertexFreeQuot k κ`: the coefficient of the empty diagram, on the space of
  diagrams modulo the diagrams with a cycle.

## Main results

* `Jacobi.Forest.treeMap_eq_sum_polarTreeMap`: the tree map is the sum over the colours `j` of
  `a_j ⊗ (1 ⊗ ε) (polarised tree map at j)`, where `ε` is the coefficient of the empty
  diagram.
-/

noncomputable section

open TensorProduct

namespace Jacobi

open Diagram

namespace TangleSpace

variable (k : Type*) [CommRing k] {S : Type} (κ : S → SiteKind)

/-- The coefficient of the empty diagram vanishes on the diagrams with a cycle. -/
theorem cyclePart_le_ker_vertexFree : cyclePart k κ ≤ LinearMap.ker (vertexFree k κ 0) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨D, ⟨x, -⟩, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, vertexFree_of, if_neg]
  rintro ⟨hV, hL⟩
  rcases x with ⟨v, i⟩ | l
  · exact (Fintype.card_pos_iff.mpr ⟨v⟩).ne' hV
  · exact (Fintype.card_pos_iff.mpr ⟨l⟩).ne' hL

/-- The coefficient of the empty diagram, on the space of diagrams modulo the diagrams with a
cycle. -/
def vertexFreeQuot : (TangleSpace k κ ⧸ cyclePart k κ) →ₗ[k] k :=
  (cyclePart k κ).liftQ (vertexFree k κ 0) (cyclePart_le_ker_vertexFree k κ)

variable {k κ}

/-- The coefficient of the empty diagram in a class modulo cycles. -/
theorem vertexFreeQuot_mkQ (x : TangleSpace k κ) :
    vertexFreeQuot k κ ((cyclePart k κ).mkQ x) = vertexFree k κ 0 x :=
  rfl

variable (k κ)

/-- The coefficient of the empty diagram in the class of the empty diagram is `1`. -/
theorem vertexFreeQuot_mkQ_of_empty :
    vertexFreeQuot k κ ((cyclePart k κ).mkQ (of k κ (TangleDiagram.empty S))) = 1 := by
  rw [vertexFreeQuot_mkQ, vertexFree_of,
    if_pos (⟨rfl, rfl⟩ : Fintype.card (TangleDiagram.empty S).V = 0 ∧
      Fintype.card (TangleDiagram.empty S).L = 0)]

end TangleSpace

namespace TangleDiagram

variable {S : Type}

/-- A diagram is connected exactly if nothing is left of it without the component of a leg. -/
theorem card_without_eq_zero_iff (D : TangleDiagram S) (l : D.L) :
    (Fintype.card (D.without l).V = 0 ∧ Fintype.card (D.without l).L = 0) ↔
      D.graph.Connected := by
  rw [Fintype.card_eq_zero_iff, Fintype.card_eq_zero_iff]
  constructor
  · rintro ⟨hV, hL⟩
    have key : ∀ a : D.V ⊕ D.L, D.graph.Linked a (Sum.inr l) := by
      intro a
      have ht : D.Touches (· = l) a := by
        by_contra h
        rcases a with v | l'
        · exact hV.false (⟨v, eq_false h⟩ : {v : D.V // D.Touches (· = l) (Sum.inl v) = False})
        · exact hL.false
            (⟨l', eq_false h⟩ : {l' : D.L // D.Touches (· = l) (Sum.inr l') = False})
      obtain ⟨l', rfl, h⟩ := ht
      exact h
    exact ⟨⟨Sum.inr l⟩, fun a b => (key a).trans (key b).symm⟩
  · intro hc
    refine ⟨⟨fun v => ?_⟩, ⟨fun l' => ?_⟩⟩
    · have hv : D.Touches (· = l) (Sum.inl v.1) = False := v.2
      exact hv.mp ⟨l, rfl, hc.2 _ _⟩
    · have hl : D.Touches (· = l) (Sum.inr l'.1) = False := l'.2
      exact hl.mp ⟨l, rfl, hc.2 _ _⟩

/-- A sum over the legs, taken site by site. -/
theorem sum_map_legs_sum [Fintype S] {M : Type*} [AddCommMonoid M] (D : TangleDiagram S)
    (F : D.L → M) : ∑ j, ((D.legs j).map F).sum = ∑ l, F l := by
  classical
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := D.site) (f := F)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← List.sum_toFinset F (D.legs_nodup j)]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext l
  simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => D.site_eq_of_mem h, fun h => h ▸ D.mem_legs_site l⟩

end TangleDiagram

namespace Forest

open TangleDiagram TangleSpace

variable {k : Type*} [CommRing k] {m : ℕ}

/-- **The tree map from the polarised tree maps.** The map from trees to `H ⊗ L(H)` is the sum
over the colours `j` of `a_j ⊗ (1 ⊗ ε) (𝔡_j b)`, where `𝔡_j` is the polarised tree map at `j`
and `ε` the coefficient of the empty diagram: the terms of a diagram that is not connected are
killed by `ε`. -/
theorem treeMap_eq_sum_polarTreeMap (b : TangleSpace k (fun _ : Fin m => SiteKind.asterisk)) :
    treeMap k m b = ∑ j, Finsupp.single j (1 : k) ⊗ₜ[k]
      TensorProduct.rid k (FreeLieAlgebra k (Fin m))
        (((vertexFreeQuot k (fun _ : Fin m => SiteKind.asterisk)).lTensor
          (FreeLieAlgebra k (Fin m))) (polarTreeMap k m j b)) := by
  classical
  have key : treeMap k m = ∑ j,
      (TensorProduct.mk k (Fin m →₀ k) (FreeLieAlgebra k (Fin m)) (Finsupp.single j 1)) ∘ₗ
        (TensorProduct.rid k (FreeLieAlgebra k (Fin m))).toLinearMap ∘ₗ
          ((vertexFreeQuot k (fun _ : Fin m => SiteKind.asterisk)).lTensor
            (FreeLieAlgebra k (Fin m))) ∘ₗ polarTreeMap k m j := by
    refine hom_ext (M := (Fin m →₀ k) ⊗[k] FreeLieAlgebra k (Fin m)) fun D => ?_
    refine Eq.trans ?_ (LinearMap.sum_apply _ _ _).symm
    by_cases hD : D.graph.HasCycle
    · rw [treeMap_of_not_isTree k m fun h => h.2 hD]
      refine (Finset.sum_eq_zero fun j _ => ?_).symm
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, polarTreeMap_of,
        if_pos hD, map_zero, map_zero, map_zero]
    · have hterm : ∀ j, ((TensorProduct.mk k (Fin m →₀ k) (FreeLieAlgebra k (Fin m))
            (Finsupp.single j 1)) ∘ₗ
          (TensorProduct.rid k (FreeLieAlgebra k (Fin m))).toLinearMap ∘ₗ
            ((vertexFreeQuot k (fun _ : Fin m => SiteKind.asterisk)).lTensor
              (FreeLieAlgebra k (Fin m))) ∘ₗ polarTreeMap k m j)
              (of k (fun _ : Fin m => SiteKind.asterisk) D)
          = ((D.legs j).map fun l => (if D.graph.Connected then (1 : k) else 0) •
              (Finsupp.single (D.site l) (1 : k) ⊗ₜ[k]
                D.graph.word k D.site (Sum.inr l))).sum := by
        intro j
        rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, polarTreeMap_of,
          if_neg hD, map_list_sum, map_list_sum, map_list_sum, List.map_map, List.map_map,
          List.map_map]
        refine congrArg List.sum (List.map_congr_left fun l hl => ?_)
        simp only [Function.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
          TensorProduct.rid_tmul, TensorProduct.mk_apply, vertexFreeQuot_mkQ, vertexFree_of]
        rw [if_congr (D.card_without_eq_zero_iff l) rfl rfl, tmul_smul, D.site_eq_of_mem hl]
      rw [Finset.sum_congr rfl fun j _ => hterm j, D.sum_map_legs_sum]
      by_cases hc : D.graph.Connected
      · rw [treeMap_of_isTree k m ⟨hc, hD⟩]
        exact Finset.sum_congr rfl fun l _ => by rw [if_pos hc, one_smul]; rfl
      · rw [treeMap_of_not_isTree k m fun h => hc h.1]
        exact (Finset.sum_eq_zero fun l _ => by rw [if_neg hc, zero_smul]).symm
  exact (congrArg (fun f => f b) key).trans (LinearMap.sum_apply _ _ _)

end Forest

end Jacobi

end
