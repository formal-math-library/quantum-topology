/-
The sign of the number of components of Jacobi diagrams.
-/
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.YFiltration
import Canon.Models.FurtherTheory.LoopGrading

/-!
# The sign of the number of components

The relations AS and IHX keep the number of components of a Jacobi diagram.  So there is an
automorphism of the series of coloured diagrams that changes the sign of the diagrams with an odd
number of components.

## Main definitions

* `FurtherTheorems.LMOFunctor.componentSign`: the automorphism.
-/

open Jacobi Jacobi.Diagram FiniteTypeFoundations FurtherTheory.LoopGrading

noncomputable section

namespace FurtherTheorems.LMOFunctor

/-- Renaming, AS and IHX keep the parity of the number of components. -/
theorem even_components_stable {C : Type} : DiagramSpace.Condition.Stable (C := C)
    fun _ _ G _ => Even (Nat.card (Quotient (componentSetoid G))) := by
  have h : ∀ {V L : Type} {G G' : Diagram V L}, (∀ a b, G'.Linked a b ↔ G.Linked a b) →
      (Even (Nat.card (Quotient (componentSetoid G'))) ↔
        Even (Nat.card (Quotient (componentSetoid G)))) := fun {_ _ G G'} h => by
    rw [show componentSetoid G' = componentSetoid G from Setoid.ext h]
  refine ⟨fun V W L M f g G _ => ?_, fun V L _ _ G _ v i j => h fun p q =>
    linked_conj_swap_iff G (Sum.inl (v, i)) (Sum.inl (v, j)) (Linked.refl G (Sum.inl v))
      (Linked.refl _ (Sum.inl v)) p q, fun V L _ _ G _ v w j hG hj => ?_⟩
  · beta_reduce
    rw [Nat.card_congr (Quotient.congr (ra := componentSetoid G) (rb := componentSetoid
      (G.map (Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) g))) (Equiv.sumCongr f g)
      fun a b => (linked_map_sumCongr_iff G f g a b).symm)]
  · have h1 : G.Linked (Sum.inl v) (Sum.inl w) := by
      have h := G.linked_pair (Sum.inl (v, 0))
      rwa [hG] at h
    exact h fun p q => linked_conj_swap_iff G (Sum.inl (v, 2)) (Sum.inl (w, j)) h1
      (Linked.conj_swap_ihx hG (by decide) hj h1) p q

variable {C : Type}

/-- The automorphism that changes the sign of the diagrams with an odd number of components. -/
def componentSign : JacobiSeries ℚ C →ₗ[ℚ] JacobiSeries ℚ C :=
  GradedCompletion.mapL ((2 : ℚ) • DiagramSpace.keep ℚ even_components_stable - LinearMap.id)
    fun d x hx => Submodule.sub_mem _ (Submodule.smul_mem _ _
      (DiagramSpace.keep_mem_degreePart even_components_stable d x hx)) hx

/-- The terms of the image. -/
theorem component_componentSign (x : JacobiSeries ℚ C) (d : ℕ) :
    GradedCompletion.component _ d (componentSign x) =
      (2 : ℚ) • DiagramSpace.keep ℚ even_components_stable (GradedCompletion.component _ d x) -
        GradedCompletion.component (DiagramSpace.degreePart ℚ C) d x := by
  rw [componentSign, GradedCompletion.component_mapL]
  rfl

/-- The automorphism is an involution. -/
theorem componentSign_componentSign (x : JacobiSeries ℚ C) :
    componentSign (componentSign x) = x := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_componentSign, component_componentSign, map_sub, map_smul,
    DiagramSpace.keep_keep_self]
  module

/-- The value on a diagram. -/
theorem componentSign_ofDiagram {V L : Type} [Fintype V] [Fintype L] (G : Diagram V L)
    (col : L → C) : componentSign (JacobiSeries.ofDiagram ℚ G col) =
      (-1 : ℤ) ^ Nat.card (Quotient (componentSetoid G)) • JacobiSeries.ofDiagram ℚ G col := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_componentSign, map_zsmul, JacobiSeries.ofDiagram,
    GradedCompletion.component_ofHomogeneous]
  split_ifs with hd
  · rw [DiagramSpace.keep_of]
    split_ifs with h
    · rw [h.neg_one_pow, one_zsmul]
      module
    · rw [(Nat.not_even_iff_odd.1 h).neg_one_pow, smul_zero, zero_sub, neg_one_zsmul]
  · rw [map_zero, smul_zero, smul_zero, sub_zero]

/-- Series without struts of one internal degree are kept. -/
theorem componentSign_mem_strutless {g f i : ℕ} {x : JacobiSeries ℚ (Fin g ⊕ Fin f)}
    (hx : x ∈ strutless g f i) : componentSign x ∈ strutless g f i := by
  obtain ⟨a, rfl⟩ := hx
  refine ⟨componentSign a, GradedCompletion.ext fun d => ?_⟩
  simp only [JacobiSeries.yPart, JacobiSeries.iDegreePart, LinearMap.comp_apply,
    GradedCompletion.component_mapL, component_componentSign, map_smul, map_sub,
    DiagramSpace.keep_keep_comm even_components_stable]

end FurtherTheorems.LMOFunctor

end
