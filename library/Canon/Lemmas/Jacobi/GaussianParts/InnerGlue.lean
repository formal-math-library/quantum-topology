import Canon.Lemmas.Jacobi.FullOpenExamples
import Canon.Lemmas.Jacobi.GaussianParts.TwoColours
import Canon.Jacobi.InnerProduct

/-!
# Gluing through struts as an inner product

Gluing all legs of a graph through struts of one weight is closing up what the operators of the
powers of the strut leave, and closing up what an operator leaves is the inner product. So an open
diagram glued with a wheels element through unit struts and with itself is the inner product with
the product of the wheels element and the exponential of the strut.

## Main results

* `Jacobi.GaussianParts.closedPart_diffOp_cls`: the operator and the inner product.
* `Jacobi.GaussianParts.strutPairing_two_colours`: the inner product with struts.
-/

noncomputable section

namespace Jacobi

namespace GaussianParts

open Diagram TangleSpace TangleDiagram

section ring

variable {R : Type*} [CommRing R]

/-- A graph with a leg has no closed part. -/
theorem closedPart_cls_of_nonempty {V L : Type*} [Fintype V] [Fintype L] [DecidableEq V]
    [DecidableEq L] [Nonempty L] (G : Diagram V L) :
    FullOpenSpace.closedPart R (FullOpenSpace.cls R G) = 0 := by
  rw [← FullOpenSpace.ofSpace_cls, FullOpenSpace.ofSpace, LinearMap.comp_apply,
    FullOpenSpace.closedPart_ofNamed_of_ne Fintype.card_ne_zero]

/-- A graph without legs is its closed part. -/
theorem closedPart_cls_of_isEmpty {V L : Type*} [Fintype V] [Fintype L] [DecidableEq V]
    [DecidableEq L] [IsEmpty L] (G : Diagram V L) :
    FullOpenSpace.closedPart R (FullOpenSpace.cls R G) =
      Space.relabelLegs R (Equiv.equivOfIsEmpty L Empty) (G.cls R) := by
  rw [FullOpenSpace.cls_eq_ofSpace_empty, FullOpenSpace.closedPart_ofSpace]

variable {V L W M : Type} [Fintype V] [Fintype L] [Fintype W] [Fintype M] [DecidableEq V]
  [DecidableEq L] [DecidableEq W] [DecidableEq M]

omit [DecidableEq V] [DecidableEq W] in
/-- The inner product of two classes. -/
theorem innerProduct_cls (C : Diagram V L) (D : Diagram W M) :
    FullOpenSpace.innerProduct R (FullOpenSpace.cls R C) (FullOpenSpace.cls R D) =
      ∑ φ : L ≃ M, Space.relabelLegs R (Equiv.equivEmpty _)
        (Space.contract R 0 (pairLegs φ) (pairLegs_pairLegs φ) ((C.sum D).cls R)) := by
  rw [FullOpenSpace.cls, FullOpenSpace.cls, FullOpenSpace.innerProduct, FullOpenSpace.lift_of,
    FullOpenSpace.lift_of, ← Space.relabelLegs_of, ← Space.relabelLegs_of,
    Space.legPairing_relabelLegs]
  change Space.legPairing R (C.cls R) (D.cls R) = _
  rw [Space.legPairing_apply, Space.union_cls_cls]

omit [Fintype V] [Fintype W] [Fintype M] [DecidableEq L] in
/-- A bijection pairs like the matching along it. -/
theorem pairLegs_eq_matching (φ : L ≃ M) : pairLegs φ = Diagram.matching φ.toEmbedding := by
  funext x
  rcases x with l | y
  · rfl
  · have h := Diagram.matching_inr_apply φ.toEmbedding (φ.symm y)
    rw [Equiv.coe_toEmbedding, Equiv.apply_symm_apply] at h
    rw [h]
    rfl

omit [DecidableEq V] [DecidableEq W] in
/-- The two orders of two graphs glued leg to leg. -/
theorem relabelLegs_contract_pairLegs_symm (δ : R) (φ : L ≃ M) (C : Diagram V L)
    (D : Diagram W M) :
    Space.relabelLegs R (Equiv.equivEmpty _)
        (Space.contract R δ (pairLegs φ.symm) (pairLegs_pairLegs φ.symm) ((D.sum C).cls R)) =
      Space.relabelLegs R (Equiv.equivEmpty _)
        (Space.contract R δ (pairLegs φ) (pairLegs_pairLegs φ) ((C.sum D).cls R)) := by
  have hcomm : ∀ z : L ⊕ M, pairLegs φ.symm (Equiv.sumComm _ _ z) =
      Equiv.sumComm _ _ (pairLegs φ z) := by
    rintro (l | y) <;> simp [pairLegs]
  rw [← Space.union_cls_cls, ← Space.union_cls_cls, ← Space.union_comm R (C.cls R) (D.cls R),
    Space.contract_relabelLegs R δ (Equiv.sumComm _ _) (pairLegs_pairLegs φ)
      (pairLegs_pairLegs _) hcomm, Space.relabelLegs_relabelLegs]
  exact LinearMap.congr_fun (Space.relabelLegs_eq_of_isEmpty _ _) _

/-- **Closing up what an operator leaves** is the inner product, on a graph without struts. -/
theorem closedPart_diffOp_cls [Invertible (2 : R)] (C : Diagram V L) (D : Diagram W M)
    (hC : C.LegsOnVertices) :
    FullOpenSpace.closedPart R
        (FullOpenSpace.diffOp R (FullOpenSpace.cls R D) (FullOpenSpace.cls R C)) =
      FullOpenSpace.innerProduct R (FullOpenSpace.cls R C) (FullOpenSpace.cls R D) := by
  classical
  rw [innerProduct_cls, FullOpenSpace.diffOp_cls_cls, map_sum]
  by_cases hcard : Fintype.card M = Fintype.card L
  · refine (Fintype.sum_equiv
      { toFun := fun φ : L ≃ M => φ.symm.toEmbedding
        invFun := fun ψ : M ↪ L => (Equiv.ofBijective ψ
          ((Fintype.bijective_iff_injective_and_card _).2 ⟨ψ.injective, hcard⟩)).symm
        left_inv := fun φ => by ext x; simp
        right_inv := fun ψ => by ext x; simp } _ _ fun φ => ?_).symm
    change _ = FullOpenSpace.closedPart R (FullOpenSpace.cls R ((D.sum C).glue
      (Diagram.matching φ.symm.toEmbedding) _))
    have h0 : (C.sum D).glueLoops (pairLegs φ) = 0 := by
      rw [pairLegs_eq_matching]
      exact Diagram.glueLoops_eq_zero_of_glueProper (Diagram.glueProper_sum_matching hC D _)
    have h1 : Space.relabelLegs R (Equiv.equivEmpty _)
          (Space.contract R 0 (pairLegs φ) (pairLegs_pairLegs φ) ((C.sum D).cls R)) =
        Space.relabelLegs R (Equiv.equivEmpty _)
          (Space.contract R 1 (pairLegs φ) (pairLegs_pairLegs φ) ((C.sum D).cls R)) := by
      rw [Space.contract_cls, Space.contract_cls, h0, pow_zero, pow_zero]
    have key : ∀ (m : M ⊕ L → M ⊕ L) (h : (D.sum C).GlueValid m)
        (h' : (D.sum C).GlueValid (pairLegs φ.symm)), m = pairLegs φ.symm →
        FullOpenSpace.closedPart R (FullOpenSpace.cls R ((D.sum C).glue m h)) =
          Space.relabelLegs R (Equiv.equivEmpty _)
            (((D.sum C).glue (pairLegs φ.symm) h').cls R) := by
      rintro m _ _ rfl
      exact (closedPart_cls_of_isEmpty _).trans
        (LinearMap.congr_fun (Space.relabelLegs_eq_of_isEmpty _ _) _)
    rw [key _ _ ((D.sum C).glueValid_of_involutive (pairLegs_pairLegs φ.symm))
      (pairLegs_eq_matching φ.symm).symm, h1, ← relabelLegs_contract_pairLegs_symm,
      Space.contract_cls, one_pow, one_smul]
  · have hL : IsEmpty (L ≃ M) := ⟨fun φ => hcard (Fintype.card_congr φ).symm⟩
    rw [Finset.sum_of_isEmpty (s := (Finset.univ : Finset (L ≃ M)))]
    refine Finset.sum_eq_zero fun ψ _ => ?_
    obtain ⟨y, hy⟩ : ∃ y, y ∉ Set.range ψ := by
      by_contra! hall
      exact hcard (Fintype.card_of_bijective ⟨ψ.injective, hall⟩)
    have : Nonempty {x // Diagram.matching ψ x = x} :=
      ⟨⟨Sum.inr y, Diagram.matching_inr_of_not_exists ψ hy⟩⟩
    exact closedPart_cls_of_nonempty _

end ring

section field

variable {k : Type*} [Field k] [CharZero k] {q : ℕ}

/-- **Gluing all legs through struts of one weight** is closing up the gluings of the legs to one
another with that weight. -/
theorem glueThroughStruts_const {L : Type} [Fintype L] [DecidableEq L]
    (A : Matrix (Colour q) (Colour q) k) (w : Colour q) (x : Space k L) :
    glueThroughStruts A (fun _ => w) x =
      FullOpenSpace.closedPart k (selfGlue (-A w w) 0 (FullOpenSpace.ofSpace k L x)) := by
  classical
  rw [selfGlue_ofSpace, selfGlueAt, glueThroughStruts_eq_sum, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [LinearMap.smul_apply, LinearMap.comp_apply, map_smul]
  by_cases hm : ∀ l, m.1 l ≠ l
  · have : IsEmpty {l : L // m.1 l = l} := ⟨fun l => hm l.1 l.2⟩
    rw [Fintype.card_eq_zero, pow_zero, mul_one, closeUp_of_ne,
      ← FullOpenSpace.ofSpace_relabelLegs (Equiv.equivOfIsEmpty {l // m.1 l = l} Empty),
      FullOpenSpace.closedPart_ofSpace, pairWeight,
      Finset.prod_congr rfl (g := fun _ => -A w w) fun z _ => ?_, Finset.prod_const]
    induction z using Sym2.ind with
    | h a b => simp [symEntry]
  · obtain ⟨l, hl⟩ := not_forall_not.mp hm
    rw [closeUp_of_fixed m hl, zero_pow (@Fintype.card_ne_zero _ _ ⟨⟨l, hl⟩⟩)]
    simp

/-- Gluing with nothing beside closes up the gluings of the legs to one another. -/
theorem glueWith_empty_eq (A : Matrix (Colour q) (Colour q) k) (w : Colour q)
    (z : FullOpenSpace k) :
    glueWith A w (TangleDiagram.empty (Colour q)).site
        ((TangleDiagram.empty (Colour q)).graph.cls k) z =
      FullOpenSpace.closedPart k (selfGlue (-A w w) 0 z) := by
  induction z using FullOpenSpace.induction_on with
  | h0 => simp
  | hadd a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | hsmul r a ha => rw [map_smul, map_smul, map_smul, ha]
  | hof n m D =>
    have hs : Sum.elim (fun _ : Fin m => w) (TangleDiagram.empty (Colour q)).site = fun _ => w := by
      funext l
      rcases l with l | l
      · rfl
      · exact l.elim
    rw [← FullOpenSpace.cls_fin, ← FullOpenSpace.ofSpace_cls, glueWith_ofSpace, hs,
      glueThroughStruts_const, Space.union_cls_cls, FullOpenSpace.ofSpace_cls,
      FullOpenSpace.ofSpace_cls, ← FullOpenSpace.cls_mul_cls]
    have : IsEmpty (TangleDiagram.empty (Colour q)).V := inferInstanceAs (IsEmpty Empty)
    have : IsEmpty (TangleDiagram.empty (Colour q)).L := inferInstanceAs (IsEmpty Empty)
    have he : FullOpenSpace.cls k (TangleDiagram.empty (Colour q)).graph = 1 := by
      rw [FullOpenSpace.cls_eq_of _ (Equiv.equivOfIsEmpty _ (Fin 0))
        (Equiv.equivOfIsEmpty _ (Fin 0)), FullOpenSpace.of_zero_zero]
    rw [he, mul_one]

/-- The closed part of the gluings of the legs to one another, as operators of struts. -/
theorem closedPart_selfGlue_zero {V L : Type} [Fintype V] [DecidableEq V] [Fintype L]
    [DecidableEq L] {G : Diagram V L} (hG : G.LegsOnVertices) (a : k) {N : ℕ}
    (hN : Fintype.card L < 2 * N) :
    FullOpenSpace.closedPart k (selfGlue a 0 (FullOpenSpace.cls k G)) =
      ∑ s ∈ Finset.range N, ((a / 2) ^ s / (s.factorial : k)) • FullOpenSpace.closedPart k
        (FullOpenSpace.diffOp k (FullOpenSpace.of k 0 2 OpenGraph.strut ^ s)
          (FullOpenSpace.cls k G)) := by
  classical
  have hzero : ∀ s, 2 * s ≠ Fintype.card L → FullOpenSpace.closedPart k (FullOpenSpace.diffOp k
      (FullOpenSpace.of k 0 2 OpenGraph.strut ^ s) (FullOpenSpace.cls k G)) = 0 := fun s hs => by
    rw [← cls_strutEnds, closedPart_diffOp_cls _ _ hG, innerProduct_cls]
    refine Finset.sum_eq_zero fun φ _ => absurd (Fintype.card_congr φ) fun e => hs ?_
    simpa [mul_comm] using e.symm
  rw [selfGlue_eq_sum_diffOp hG, map_sum]
  simp only [map_smul]
  rw [Finset.sum_subset (s₂ := Finset.range N) (Finset.range_mono (by omega))
    fun s _ hs => ?_]
  · refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h : 2 * s = Fintype.card L
    · rw [← h, Nat.sub_self, pow_zero, mul_one, div_pow, div_div]
    · rw [hzero s h, smul_zero, smul_zero]
  · rw [hzero s (by simp only [Finset.mem_range] at hs; omega), smul_zero]

/-- A gluing leaves no more legs than the second graph has. -/
theorem card_fixed_matching_le {L M : Type} [Fintype L] [Fintype M] [DecidableEq L]
    [DecidableEq M] (φ : L ↪ M) :
    Fintype.card {x // Diagram.matching φ x = x} ≤ Fintype.card M := by
  refine Fintype.card_le_of_embedding ⟨fun x => x.1.elim φ id, fun x y h => ?_⟩
  rcases x with ⟨l | m, hx⟩
  · exact absurd hx (by simp [Diagram.matching])
  rcases y with ⟨l' | m', hy⟩
  · exact absurd hy (by simp [Diagram.matching])
  simp only [Sum.elim_inr, id_eq] at h
  subst h
  rfl

/-- **An open diagram glued with another and with itself** is the inner product with that other
times the exponential of the strut. -/
theorem strutPairing_two_colours {A : Matrix (Colour q) (Colour q) k} (hA : A.IsSymm)
    {u w : Colour q} (huu : A u u = 0) (huw : A u w = -1) {i : ℕ} {g : OpenSpace k}
    (hg : g ∈ OpenSpace.wheelsSpan k i) {C : TangleDiagram Unit} (hC : C.graph.LegsOnVertices)
    {N : ℕ} (hN : Fintype.card C.L < 2 * N) :
    strutPairing A (atColour k u g * atColour k w (of k _ C)) =
      ∑ s ∈ Finset.range N, ((-A w w / 2) ^ s / (s.factorial : k)) •
        FullOpenSpace.innerProduct k (FullOpenSpace.cls k C.graph)
          (FullOpenSpace.ofOpen k g * FullOpenSpace.of k 0 2 OpenGraph.strut ^ s) := by
  classical
  rw [strutPairing_atColour_mul hA hg (Submodule.subset_span ⟨C, hC, rfl, rfl⟩), huu, huw,
    neg_zero, neg_neg]
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨D, hD, -, rfl⟩ := hg
    rw [FullOpenSpace.ofOpen_of, FullOpenSpace.ofOpen_of, selfGlue_eq_sum_diffOp hD,
      Finset.sum_eq_single 0 (fun s _ hs => by simp [hs])
        (fun h => absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h)]
    simp only [pow_zero, one_pow, mul_one, Nat.factorial_zero, Nat.cast_one, div_one, one_smul]
    rw [show FullOpenSpace.diffOp k (1 : FullOpenSpace k) (FullOpenSpace.cls k D.graph) =
      FullOpenSpace.cls k D.graph from FullOpenSpace.diffOp_one _,
      glueWith_empty_eq, FullOpenSpace.diffOp_cls_cls, map_sum, map_sum]
    have key : ∀ φ : D.L ↪ C.L, FullOpenSpace.closedPart k (selfGlue (-A w w) 0
        (FullOpenSpace.cls k ((D.graph.sum C.graph).glue (Diagram.matching φ)
          ((D.graph.sum C.graph).glueValid_of_involutive (Diagram.matching_matching φ))))) =
        ∑ s ∈ Finset.range N, ((-A w w / 2) ^ s / (s.factorial : k)) •
          FullOpenSpace.closedPart k (FullOpenSpace.diffOp k
            (FullOpenSpace.of k 0 2 OpenGraph.strut ^ s)
            (FullOpenSpace.cls k ((D.graph.sum C.graph).glue (Diagram.matching φ)
              ((D.graph.sum C.graph).glueValid_of_involutive (Diagram.matching_matching φ))))) :=
      fun φ => closedPart_selfGlue_zero ((hD.sum hC).glue (matching_matching φ) _) _
        (by have := card_fixed_matching_le φ; omega)
    rw [Finset.sum_congr rfl fun φ _ => key φ, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.smul_sum, mul_comm (FullOpenSpace.cls k D.graph), ← map_sum, ← map_sum,
      ← FullOpenSpace.diffOp_cls_cls, ← FullOpenSpace.diffOp_mul, ← cls_strutEnds,
      FullOpenSpace.cls_mul_cls, closedPart_diffOp_cls _ _ hC]
  | zero => simp
  | add a b _ _ ha hb =>
    simp only [map_add, LinearMap.add_apply, add_mul, smul_add, Finset.sum_add_distrib, ha, hb]
  | smul r a _ ha =>
    simp only [map_smul, LinearMap.smul_apply, smul_mul_assoc, smul_comm _ r, ← Finset.smul_sum,
      ha]

end field

end GaussianParts

end Jacobi

end
