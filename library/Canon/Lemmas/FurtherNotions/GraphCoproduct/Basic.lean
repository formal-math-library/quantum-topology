import Canon.Lemmas.Checks.Jacobi.SymmetricAlgebra
import Canon.Lemmas.Jacobi.Truncation
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The coproduct of trivalent graphs

A trivalent graph can be split in two by sending some of its components to one side and the others
to the other side. The sum of the tensor products of the two sides over all ways of doing this is
the coproduct of the graph. It is a homomorphism of algebras for the disjoint union, and the
connected graphs are its primitive graphs.

## Main definitions and results

* `FurtherNotions.GraphCoproduct.coproduct`: the coproduct, as a homomorphism of algebras.
* `FurtherNotions.GraphCoproduct.coproduct_of_mem_connSubmodule`: connected graphs are primitive.
* `FurtherNotions.GraphCoproduct.coproduct_cls`: the coproduct of a graph.
* `FurtherNotions.GraphCoproduct.truncatedCoproduct`: the coproduct between truncated algebras.
-/

open scoped TensorProduct
open Jacobi Jacobi.Diagram Function Checks.ConnectedPart

noncomputable section

namespace FurtherNotions.GraphCoproduct

variable (R : Type*) [CommRing R]

/-- The coproduct of trivalent graphs: the homomorphism of algebras for which the connected graphs
are primitive. -/
def coproduct : Space R Empty →ₐ[R] Space R Empty ⊗[R] Space R Empty :=
  valueAlgHom (((Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := Space R Empty)
    (B := Space R Empty)).toLinearMap + (Algebra.TensorProduct.includeRight (R := R)
      (A := Space R Empty) (B := Space R Empty)).toLinearMap) ∘ₗ (connSubmodule R Empty).subtype)

/-- Connected graphs are primitive. -/
theorem coproduct_of_mem_connSubmodule {x : Space R Empty} (hx : x ∈ connSubmodule R Empty) :
    coproduct R x = x ⊗ₜ 1 + 1 ⊗ₜ x :=
  valueAlgHom_coe _ ⟨x, hx⟩

variable {V ι : Type*}

/-- A graph is the product of its components. -/
theorem prod_comp_cls [Fintype V] [Fintype ι] [DecidableEq ι] {D : Diagram V Empty} {c : V → ι}
    (hc : IsComponents D c) : ∏ i, (hc.comp i).cls R = D.cls R := by
  have h : ∀ x, valueAlgHom (connSubmodule R Empty).subtype x = x := fun x => by
    induction x using Space.induction_on with
    | h0 => exact map_zero _
    | hof n D =>
      exact of_mem R (S := AlgHom.equalizer (valueAlgHom (connSubmodule R Empty).subtype)
        (AlgHom.id R _)) (fun x hx => valueAlgHom_coe _ ⟨x, hx⟩) n D
    | hadd x y hx hy => rw [map_add, hx, hy]
    | hsmul r x hx => rw [map_smul, hx]
  exact (valueHom_cls (connSubmodule R Empty).subtype hc).symm.trans (h (D.cls R))

/-- A choice of sides for the vertices of a graph that is constant along the edges. -/
def IsSides (D : Diagram V Empty) (c : V → Bool) : Prop :=
  ∀ x, c (vert (D.pair x)) = c (vert x)

/-- Linked vertices are on one side. -/
theorem IsSides.of_linked {D : Diagram V Empty} {c : V → Bool} (hc : IsSides D c) (b : Bool)
    (v w : V) (h : D.Linked (Sum.inl v) (Sum.inl w)) (hv : c v = b) : c w = b :=
  (eq_of_linked hc h).symm.trans hv

open Classical in
/-- The part of a graph on one side. -/
def side [Fintype V] (D : Diagram V Empty) (c : V → Bool) (b : Bool) : Space R Empty :=
  if h : IsSides D c then (part D (fun v => c v = b) (h.of_linked b)).cls R else 0

/-- The side of a graph is the product of the components on this side. -/
theorem side_eq_prod [Fintype V] [Fintype ι] [DecidableEq ι] {D : Diagram V Empty} {c : V → ι}
    (hc : IsComponents D c) (s : ι → Bool) (b : Bool) :
    side R D (s ∘ c) b = ∏ i with s i = b, (hc.comp i).cls R := by
  have hs : IsSides D (s ∘ c) := fun x =>
    congrArg s ((hc.linked_iff _ _).1 (linked_vert_pair D x)).symm
  have hp : IsComponents (part D (fun v => (s ∘ c) v = b) (hs.of_linked b))
      (fun v => (⟨c v.1, v.2⟩ : {i // s i = b})) := by
    refine ⟨fun i => ?_, fun v w => ⟨fun h => Subtype.ext ?_, fun h => ?_⟩⟩
    · obtain ⟨v, hv⟩ := hc.surjective i.1
      exact ⟨⟨v, (congrArg s hv).trans i.2⟩, Subtype.ext hv⟩
    · exact (hc.linked_iff _ _).1 ((isOver_part D _ (hs.of_linked b)).linked h)
    · obtain ⟨w', hw, h'⟩ := linked_part D _ (hs.of_linked b) v
        ((hc.linked_iff v.1 w.1).2 (congrArg Subtype.val h))
      rwa [Subtype.ext (Sum.inl_injective hw)]
  rw [side, dif_pos hs, ← prod_comp_cls R hp, Finset.prod_subtype (p := fun i => s i = b) _
    (fun i => by simp)]
  refine Finset.prod_congr rfl fun i _ => ?_
  refine cls_eq_cls R ((isOver_part D _ (hs.of_linked b)).comp (hp.isOver_comp i))
    (hc.isOver_comp i.1) Subtype.val_injective ?_ ?_
  · exact (Equiv.subtypeSubtypeEquivSubtypeExists _ _).trans (Equiv.subtypeEquivRight fun v =>
      ⟨fun ⟨_, h⟩ => congrArg Subtype.val h, fun h => ⟨(congrArg s h).trans i.2, Subtype.ext h⟩⟩)
  · rintro ⟨⟨v, hv⟩, h⟩
    rfl

open Classical in
/-- **The coproduct of a graph** is the sum, over the ways of sending each component to one of two
sides, of the tensor products of the two sides. -/
theorem coproduct_cls [Fintype V] (D : Diagram V Empty) :
    coproduct R (D.cls R) = ∑ c : V → Bool, side R D c false ⊗ₜ[R] side R D c true := by
  have hc := isComponents_mk D
  have h1 : coproduct R (D.cls R) = ∏ i, ∑ b : Bool,
      (if b = true then 1 ⊗ₜ[R] (hc.comp i).cls R else (hc.comp i).cls R ⊗ₜ[R] 1) :=
    (valueHom_cls _ hc).trans (Finset.prod_congr rfl fun i _ => by
      rw [Fintype.sum_bool, if_pos rfl, if_neg (by decide), add_comm]
      rfl)
  rw [h1, Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Fintype.sum_of_injective (fun s : Quotient (linkedSetoid D) → Bool => s ∘ Quotient.mk _)
    (fun s t h => hc.surjective.injective_comp_right h) _ _ (fun c hc' => ?_) fun s => ?_
  · have h : ¬ IsSides D c := fun h => hc' ⟨fun i => c (surjInv hc.surjective i), funext fun v =>
      h.of_linked _ _ _ ((hc.linked_iff _ _).2 (surjInv_eq hc.surjective _)) rfl |>.symm⟩
    rw [side, dif_neg h, TensorProduct.zero_tmul]
  · have hl := map_prod (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := Space R Empty)
      (B := Space R Empty)) (fun i => (hc.comp i).cls R) ({i | s i = false} : Finset _)
    have hr := map_prod (Algebra.TensorProduct.includeRight (R := R) (A := Space R Empty)
      (B := Space R Empty)) (fun i => (hc.comp i).cls R) ({i | s i = true} : Finset _)
    simp only [Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.includeRight_apply] at hl hr
    simp only [side_eq_prod R hc, Finset.prod_ite, Bool.not_eq_true, ← hl, ← hr,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

/-- A side is a combination of graphs with the vertices on this side. -/
theorem side_mem_trivalentPart [Fintype V] (D : Diagram V Empty) (c : V → Bool) (b : Bool) :
    side R D c b ∈ Space.trivalentPart R Empty (Fintype.card {v // c v = b}) := by
  rw [side]
  split_ifs with h
  · exact Space.cls_mem_trivalentPart R _
  · exact zero_mem _

/-- The coproduct from the graphs of degree at most `n₁ + n₂` to the pairs of graphs of degrees at
most `n₁` and `n₂`. -/
def truncatedCoproduct (n₁ n₂ : ℕ) :
    Space.Truncated R (n₁ + n₂) →ₐ[R] Space.Truncated R n₁ ⊗[R] Space.Truncated R n₂ :=
  Ideal.Quotient.liftₐ (Space.degreeGT R (n₁ + n₂))
    ((Algebra.TensorProduct.map (Space.Truncated.mk R n₁) (Space.Truncated.mk R n₂)).comp
      (coproduct R)) fun x hx => by
    classical
    refine (Ideal.span_le (I := RingHom.ker ((Algebra.TensorProduct.map (Space.Truncated.mk R n₁)
      (Space.Truncated.mk R n₂)).comp (coproduct R)))).2 ?_ hx
    rintro _ ⟨n, hn, D, rfl⟩
    change Algebra.TensorProduct.map _ _ (coproduct R (Space.of R n D)) = 0
    rw [← cls_fin, coproduct_cls, map_sum]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [Algebra.TensorProduct.map_tmul]
    have h := Fintype.card_subtype_compl (fun v => c v = false)
    have h' : Fintype.card {v // ¬ c v = false} = Fintype.card {v // c v = true} :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun v => by simp)
    have hle := Fintype.card_subtype_le fun v => c v = false
    rw [Fintype.card_fin] at h hle
    obtain h1 | h1 := Nat.lt_or_ge (2 * n₁) (Fintype.card {v // c v = false})
    · rw [Space.Truncated.mk_eq_zero_of_mem R h1 (side_mem_trivalentPart R D c false),
        TensorProduct.zero_tmul]
    · rw [Space.Truncated.mk_eq_zero_of_mem R (by omega) (side_mem_trivalentPart R D c true),
        TensorProduct.tmul_zero]

/-- The truncated coproduct of a class. -/
theorem truncatedCoproduct_mk (n₁ n₂ : ℕ) (x : Space R Empty) :
    truncatedCoproduct R n₁ n₂ (Space.Truncated.mk R (n₁ + n₂) x) =
      Algebra.TensorProduct.map (Space.Truncated.mk R n₁) (Space.Truncated.mk R n₂)
        (coproduct R x) :=
  rfl

end FurtherNotions.GraphCoproduct

end
