/-
The bialgebra of open Jacobi diagrams.
-/
import Canon.FurtherTheory.ConnectedPart
import Canon.Jacobi.Coproduct
import Canon.Lemmas.FurtherTheory.StringLinkIntegral.ConnectedGenerate
import Canon.Lemmas.Jacobi.SplitSumUnion
import Canon.Lemmas.Jacobi.Wheeling.Closing
import Mathlib.RingTheory.Bialgebra.Basic

/-!
# The bialgebra of open Jacobi diagrams

The open Jacobi diagrams over a ring in which `2` is invertible form a bialgebra: the product is the
disjoint union, the coproduct distributes the components over the two factors, and the counit is the
coefficient of the empty diagram.  The connected diagrams are primitive and generate the algebra,
and this gives the laws of a coalgebra.

In characteristic three the diagram of three struts is primitive, too, and it is no combination of
connected diagrams.

## Main results

* `Published3.OpenBialgebra.adjoin_connected`: the connected diagrams generate the algebra.
* `Published3.OpenBialgebra.bialgebra`: the bialgebra.
* `Published3.OpenBialgebra.comulHom_strut_pow_three`,
  `Published3.OpenBialgebra.strut_pow_three_notMem`: three struts in characteristic three.
-/

noncomputable section

namespace Published3.OpenBialgebra

open Jacobi TangleDiagram TangleSpace SmallDiagram TensorProduct

/-- The coproduct of a diagram is the sum over the ways of colouring its components with two
colours. -/
theorem coproduct_of (k : Type*) [CommRing k] (D : TangleDiagram Unit) :
    OpenSpace.coproduct k (of k _ D) =
      splitSum (TensorProduct.mk k (OpenSpace k) (OpenSpace k)) D :=
  lift_of _ _ _ _ _ _ D

/-- A connected diagram is primitive. -/
theorem coproduct_of_connected (k : Type*) [CommRing k] {D : TangleDiagram Unit}
    (hD : D.graph.Connected) :
    OpenSpace.coproduct k (of k _ D) =
      of k _ D ⊗ₜ[k] of k _ (empty Unit) + of k _ (empty Unit) ⊗ₜ[k] of k _ D := by
  rw [coproduct_of, splitSum_of_connected _ D hD]
  rfl

section Bialgebra

variable (k : Type*) [CommRing k] [Invertible (2 : k)]

/-- The coproduct of a disjoint union is the product of the coproducts. -/
theorem coproduct_mul (x y : OpenSpace k) :
    OpenSpace.coproduct k (x * y) = OpenSpace.coproduct k x * OpenSpace.coproduct k y := by
  induction x using TangleSpace.induction_on with
  | h0 => rw [zero_mul, map_zero, zero_mul]
  | hadd a b ha hb => rw [add_mul, map_add, ha, hb, map_add, add_mul]
  | hsmul r a ha => rw [smul_mul_assoc, map_smul, ha, map_smul, smul_mul_assoc]
  | hof D =>
    induction y using TangleSpace.induction_on with
    | h0 => rw [mul_zero, map_zero, mul_zero]
    | hadd a b ha hb => rw [mul_add, map_add, ha, hb, map_add, mul_add]
    | hsmul r a ha => rw [mul_smul_comm, map_smul, ha, map_smul, mul_smul_comm]
    | hof E =>
      rw [OpenSpace.of_mul_of, coproduct_of, coproduct_of, coproduct_of, splitSum_unionAt]
      unfold splitSum
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => ?_
      by_cases hc : D.IsNodeColoring c
      · by_cases he : E.IsNodeColoring e
        · rw [dif_pos ⟨hc, he⟩, dif_pos hc, dif_pos he]
          simp only [TensorProduct.mk_apply, Algebra.TensorProduct.tmul_mul_tmul,
            OpenSpace.of_mul_of]
        · rw [dif_neg fun h => he h.2, dif_neg he, mul_zero]
      · rw [dif_neg fun h => hc h.1, dif_neg hc, zero_mul]

/-- The connected diagrams generate the algebra of open diagrams. -/
theorem adjoin_connected : Algebra.adjoin k {x : OpenSpace k | ∃ D : TangleDiagram Unit,
    D.graph.Connected ∧ x = of k _ D} = ⊤ := by
  classical
  set A := Algebra.adjoin k {x : OpenSpace k | ∃ D : TangleDiagram Unit,
    D.graph.Connected ∧ x = of k _ D} with hA
  suffices key : ∀ (n : ℕ) (D : TangleDiagram Unit), Fintype.card (D.V ⊕ D.L) = n → of k _ D ∈ A by
    refine eq_top_iff.2 fun x _ => ?_
    induction x using TangleSpace.induction_on with
    | h0 => exact A.zero_mem
    | hof D => exact key _ D rfl
    | hadd x y hx hy => exact A.add_mem (hx trivial) (hy trivial)
    | hsmul c x hx => exact A.smul_mem (hx trivial) c
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro D hD
    rcases isEmpty_or_nonempty (D.V ⊕ D.L) with he | ⟨⟨a₀⟩⟩
    · have := (isEmpty_sum.1 he).1
      have := (isEmpty_sum.1 he).2
      rw [of_iso (iso_empty_of_isEmpty D)]
      exact A.one_mem
    let c : D.V ⊕ D.L → Fin 2 := fun z => if D.graph.Linked a₀ z then 0 else 1
    have hc : D.IsNodeColoring c := fun x => by
      have e : D.graph.Linked a₀ (Diagram.vertexOf x) ↔
          D.graph.Linked a₀ (Diagram.vertexOf (D.graph.pair x)) :=
        ⟨fun h => h.trans (Diagram.linked_pair _ x), fun h => h.trans (Diagram.linked_pair _ x).symm⟩
      simp [c, e]
    have h0 : c a₀ = 0 := if_pos (Diagram.Linked.refl _ _)
    by_cases h1 : ∃ a, c a = 1
    · obtain ⟨a₁, h1⟩ := h1
      have h01 (l : D.L) : decide (c (Sum.inr l) = 1) = !decide (c (Sum.inr l) = 0) := by
        rcases Fin.exists_fin_two.mp ⟨c (Sum.inr l), rfl⟩ with h | h <;> simp [h]
      have e : (of k _ D : OpenSpace k) = of k _ (D.part c hc 0) * of k _ (D.part c hc 1) := by
        rw [OpenSpace.of_mul_of, ← stack_eq_unionAt]
        refine of_iso (iso_stack_part_part _ D c hc fun s => ?_)
        rw [List.filter_congr (p := fun l => decide (c (Sum.inr l) = 1)) fun l _ => h01 l]
        exact (List.filter_append_perm _ _).symm
      have hlt (i : Fin 2) (a : D.V ⊕ D.L) (ha : c a ≠ i) :
          Fintype.card ((D.part c hc i).V ⊕ (D.part c hc i).L) < n := by
        rw [← hD]
        refine Fintype.card_lt_of_injective_of_notMem (b := a)
          (Sum.map Subtype.val Subtype.val : {v // c (Sum.inl v) = i} ⊕ {l // c (Sum.inr l) = i} → _)
          (Sum.map_injective.2 ⟨Subtype.val_injective, Subtype.val_injective⟩) ?_
        rintro ⟨⟨v, hv⟩ | ⟨l, hl⟩, rfl⟩
        exacts [ha hv, ha hl]
      rw [e]
      exact A.mul_mem (ih _ (hlt 0 a₁ (by simp [h1])) _ rfl) (ih _ (hlt 1 a₀ (by simp [h0])) _ rfl)
    · have hall : ∀ a, D.graph.Linked a₀ a := fun a => by
        by_contra h
        exact h1 ⟨a, if_neg h⟩
      exact Algebra.subset_adjoin ⟨D, ⟨⟨a₀⟩, fun a b => (hall a).symm.trans (hall b)⟩, rfl⟩

/-- The coproduct as a homomorphism of algebras. -/
def comulHom : OpenSpace k →ₐ[k] OpenSpace k ⊗[k] OpenSpace k :=
  AlgHom.ofLinearMap (OpenSpace.coproduct k) (by
      rw [OpenSpace.one_def, coproduct_of, splitSum_empty]
      rfl) (coproduct_mul k)

/-- The coefficient of the empty diagram as a homomorphism of algebras. -/
def counitHom : OpenSpace k →ₐ[k] k :=
  AlgHom.ofLinearMap (vertexFree k _ 0) (by
      rw [OpenSpace.one_def, vertexFree_of]
      exact if_pos ⟨rfl, rfl⟩) fun x y => by
    induction x using TangleSpace.induction_on with
    | h0 => rw [zero_mul, map_zero, zero_mul]
    | hadd a b ha hb => rw [add_mul, map_add, map_add, ha, hb, add_mul]
    | hsmul r a ha => rw [smul_mul_assoc, map_smul, map_smul, ha, smul_mul_assoc]
    | hof D =>
      induction y using TangleSpace.induction_on with
      | h0 => rw [mul_zero, map_zero, mul_zero]
      | hadd a b ha hb => rw [mul_add, map_add, map_add, ha, hb, mul_add]
      | hsmul r a ha => rw [mul_smul_comm, map_smul, map_smul, ha, mul_smul_comm]
      | hof E =>
        rw [OpenSpace.of_mul_of, vertexFree_of, vertexFree_of, vertexFree_of]
        have hV : Fintype.card (unionAt () D E).V = Fintype.card D.V + Fintype.card E.V :=
          Fintype.card_sum
        have hL : Fintype.card (unionAt () D E).L = Fintype.card D.L + Fintype.card E.L :=
          Fintype.card_sum
        rw [hV, hL, ite_zero_mul_ite_zero, mul_one]
        exact if_congr (by omega) rfl rfl

variable {k}

/-- The coproduct of a connected diagram. -/
theorem comulHom_of_connected {D : TangleDiagram Unit} (hD : D.graph.Connected) :
    comulHom k (of k _ D) = of k _ D ⊗ₜ[k] 1 + 1 ⊗ₜ[k] of k _ D :=
  coproduct_of_connected k hD

/-- A connected diagram is not empty. -/
theorem counitHom_of_connected {D : TangleDiagram Unit} (hD : D.graph.Connected) :
    counitHom k (of k _ D) = 0 := by
  refine (vertexFree_of k (fun _ => SiteKind.asterisk) 0 D).trans (if_neg fun h => ?_)
  obtain ⟨v | l⟩ := hD.1
  · exact (Fintype.card_eq_zero_iff.1 h.1).false v
  · exact (Fintype.card_eq_zero_iff.1 h.2).false l

variable (k)

/-- The bialgebra `B` of open diagrams. -/
abbrev bialgebra : Bialgebra k (OpenSpace k) :=
  Bialgebra.ofAlgHom (comulHom k) (counitHom k)
    (AlgHom.ext_of_adjoin_eq_top (adjoin_connected k) fun _ ⟨D, hD, h⟩ => by
      simp [h, comulHom_of_connected hD, tmul_add, add_tmul, Algebra.TensorProduct.one_def, add_assoc])
    (AlgHom.ext_of_adjoin_eq_top (adjoin_connected k) fun _ ⟨D, hD, h⟩ => by
      simp [h, comulHom_of_connected hD, counitHom_of_connected hD])
    (AlgHom.ext_of_adjoin_eq_top (adjoin_connected k) fun _ ⟨D, hD, h⟩ => by
      simp [h, comulHom_of_connected hD, counitHom_of_connected hD])

end Bialgebra

/-- A diagram with more than two legs and without trivalent vertices is no combination of connected
diagrams. -/
theorem notMem_connectedPart (k : Type*) [CommRing k] [Nontrivial k] (D : TangleDiagram Unit)
    (hV : Fintype.card D.V = 0) (hL : 2 < Fintype.card D.L) :
    of k _ D ∉ FurtherTheory.connectedPart k (fun _ : Unit => SiteKind.asterisk) := by
  have h : FurtherTheory.connectedPart k (fun _ : Unit => SiteKind.asterisk) ≤
      LinearMap.ker (vertexFree k _ (Fintype.card D.L)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨E, hE, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, vertexFree_of, if_neg]
    rintro ⟨hV, hL⟩
    have : IsEmpty E.V := Fintype.card_eq_zero_iff.mp hV
    obtain ⟨l⟩ : Nonempty E.L := Fintype.card_pos_iff.mp (by omega)
    rcases hp : E.graph.pair (Sum.inr l) with ⟨v, -⟩ | l'
    · exact isEmptyElim v
    have h2 : (Finset.univ : Finset E.L) ⊆ {l, l'} := fun x _ => by
      simpa using FurtherTheory.StringLinkIntegral.eq_or_eq_of_connected hE hp x
    exact absurd ((Finset.card_le_card h2).trans Finset.card_le_two) (by
      rw [Finset.card_univ]
      omega)
  intro hx
  have h1 := h hx
  rw [LinearMap.mem_ker, vertexFree_of, if_pos ⟨hV, rfl⟩] at h1
  exact one_ne_zero h1

/-- In characteristic three the cube of a sum is the sum of the cubes. -/
theorem add_pow_three {A : Type*} [CommRing A] [Algebra (ZMod 3) A] (a b : A) :
    (a + b) ^ 3 = b ^ 3 + a ^ 3 := by
  have h : (3 : A) = 0 := by
    rw [← map_ofNat (algebraMap (ZMod 3) A) 3, show (OfNat.ofNat 3 : ZMod 3) = 0 from rfl, map_zero]
  linear_combination (a ^ 2 * b + a * b ^ 2) * h

variable [Invertible (2 : ZMod 3)]

/-- In characteristic three the cube of the strut, the diagram of three struts, is primitive. -/
theorem comulHom_strut_pow_three :
    comulHom (ZMod 3) (of (ZMod 3) _ strut ^ 3) =
      1 ⊗ₜ (of (ZMod 3) _ strut ^ 3) + (of (ZMod 3) _ strut ^ 3) ⊗ₜ 1 := by
  rw [map_pow, comulHom_of_connected connected_strut, add_pow_three,
    Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, one_pow]

/-- In characteristic three the diagram of three struts is no combination of connected diagrams. -/
theorem strut_pow_three_notMem : (of (ZMod 3) _ strut : OpenSpace (ZMod 3)) ^ 3 ∉
    FurtherTheory.connectedPart (ZMod 3) (fun _ : Unit => SiteKind.asterisk) := by
  rw [pow_succ, pow_two, OpenSpace.of_mul_of, OpenSpace.of_mul_of]
  exact notMem_connectedPart _ _ rfl (by decide)

end Published3.OpenBialgebra

end
