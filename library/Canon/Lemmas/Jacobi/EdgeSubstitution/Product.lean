/-
The edge substitution is multiplicative.
-/
import Canon.Lemmas.Jacobi.EdgeSubstitution.Union

/-!
# The edge substitution is multiplicative

A series is put into the edges of a disjoint union by being put into the edges of both parts, so the
edge substitution is a homomorphism for the disjoint union of open diagrams.

## Main statements

* `Jacobi.substitutedEdges_unionAt`: the series in the edges of a disjoint union.
* `Jacobi.edgeMap_mul`: the edge substitution is multiplicative.
-/

noncomputable section

namespace Jacobi

open TangleSpace TangleDiagram Diagram GradedCompletion
open Finset (antidiagonal mem_antidiagonal)
open Finset.Nat (antidiagonalTuple mem_antidiagonalTuple)

/-- Numbers with a given sum at places of two kinds. -/
theorem sum_antidiagonalTuple_eq {A : Type*} [AddCommMonoid A] {p q m : ℕ}
    (τ : Fin p ⊕ Fin q ≃ Fin m) (N : ℕ) (Φ : (Fin m → ℕ) → A) :
    ∑ d ∈ antidiagonalTuple m N, Φ d = ∑ x ∈ antidiagonal N, ∑ d₁ ∈ antidiagonalTuple p x.1,
      ∑ d₂ ∈ antidiagonalTuple q x.2, Φ fun i => Sum.elim d₁ d₂ (τ.symm i) := by
  have hsum : ∀ d : Fin m → ℕ, ∑ i, d i = ∑ i, d (τ (Sum.inl i)) + ∑ j, d (τ (Sum.inr j)) :=
    fun d => (Equiv.sum_comp τ d).symm.trans (Fintype.sum_sum_type _)
  rw [← Finset.sum_fiberwise_of_maps_to (t := antidiagonal N)
    (g := fun d : Fin m → ℕ => (∑ i, d (τ (Sum.inl i)), ∑ j, d (τ (Sum.inr j))))
    (fun d hd => mem_antidiagonal.mpr ((hsum d).symm.trans (mem_antidiagonalTuple.mp hd)))]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun d => (fun i => d (τ (Sum.inl i)), fun j => d (τ (Sum.inr j))))
    (fun y i => Sum.elim y.1 y.2 (τ.symm i)) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    rw [← (Finset.mem_filter.mp hd).2]
    exact Finset.mem_product.mpr ⟨mem_antidiagonalTuple.mpr rfl, mem_antidiagonalTuple.mpr rfl⟩
  · rintro ⟨d₁, d₂⟩ h
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp h
    rw [mem_antidiagonalTuple] at h₁ h₂
    refine Finset.mem_filter.mpr ⟨mem_antidiagonalTuple.mpr ?_, ?_⟩
    · rw [hsum]
      simpa [h₁, h₂] using mem_antidiagonal.mp hx
    · simp [h₁, h₂]
  · intro d _
    funext i
    obtain ⟨i | j, rfl⟩ := τ.surjective i <;> simp
  · rintro ⟨d₁, d₂⟩ -
    simp
  · intro d _
    refine congrArg Φ (funext fun i => ?_)
    obtain ⟨i | j, rfl⟩ := τ.surjective i <;> simp

variable {k : Type*} [Field k] [CharZero k]
  {β : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))}

/-- **The series in the edges of a disjoint union.** -/
theorem substitutedEdges_unionAt {p q : ℕ} (D E : TangleDiagram Unit)
    (c₁ : Fin p → HalfEdge D.V D.L) (c₂ : Fin q → HalfEdge E.V E.L) (N : ℕ) :
    substitutedEdges k β (unionAt () D E) (unionCuts finSumFinEquiv c₁ c₂) N =
      ∑ x ∈ antidiagonal N, substitutedEdges k β D c₁ x.1 * substitutedEdges k β E c₂ x.2 := by
  have key : ∀ {n : ℕ} (D : TangleDiagram Unit) (c : Fin n → HalfEdge D.V D.L) (N : ℕ),
      substitutedEdges k β D c N = ((2 : k) ^ n)⁻¹ • ∑ d ∈ antidiagonalTuple n N,
        freeGluing k (D.cutEdges c)
          (List.ofFn fun i => atChord k i (component _ (d i) β)).prod := fun D c N =>
    congrArg _ (map_sum (freeGluing k (D.cutEdges c)) _ _)
  refine (key (unionAt () D E) _ N).trans ?_
  rw [sum_antidiagonalTuple_eq finSumFinEquiv, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [key, key, smul_mul_smul_comm, Finset.sum_mul_sum, pow_add, mul_inv]
  refine congrArg _ (Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ _ => ?_)
  rw [← freeGluing_stack finSumFinEquiv, prod_atChord_eq finSumFinEquiv]
  simp only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
  exact congrArg (fun X => gluingPairing k (freeKinds (Unit ⊕ Colour (p + q))) (fun _ => Or.inl rfl)
    X _) (of_iso (iso_cutEdges_unionAt D E c₁ c₂))

/-- The parts of a product with the series in the edges. -/
theorem insertEdges_mul (N : ℕ) (x y : OpenSpace k) :
    insertEdges k β N (fun _ : Unit => by simp) (x * y) = ∑ z ∈ antidiagonal N,
      (insertEdges k β z.1 (fun _ : Unit => by simp) x : OpenSpace k) *
        insertEdges k β z.2 (fun _ : Unit => by simp) y := by
  induction x using TangleSpace.induction_on with
  | h0 => simp
  | hof D =>
    induction y using TangleSpace.induction_on with
    | h0 => simp
    | hof E =>
      obtain ⟨p, c₁, h₁⟩ := D.graph.exists_isSpreadByDegree
      obtain ⟨q, c₂, h₂⟩ := E.graph.exists_isSpreadByDegree
      simp only [OpenSpace.of_mul_of, insertEdges_of]
      refine (substitutedEdges_eq k β (unionAt () D E) (unionCuts finSumFinEquiv c₁ c₂)
        (h₁.sum finSumFinEquiv h₂) N).symm.trans ((substitutedEdges_unionAt D E c₁ c₂ N).trans ?_)
      exact Finset.sum_congr rfl fun z _ => congrArg₂ (fun a b : OpenSpace k => a * b)
        (substitutedEdges_eq k β D c₁ h₁ z.1) (substitutedEdges_eq k β E c₂ h₂ z.2)
    | hadd a b ha hb => simp only [mul_add, map_add, ha, hb, Finset.sum_add_distrib]
    | hsmul r a ha =>
      refine (congrArg _ (mul_smul_comm r (of k _ D : OpenSpace k) a)).trans ?_
      simp only [mul_smul_comm, map_smul, ha, Finset.smul_sum]
  | hadd a b ha hb => simp only [add_mul, map_add, ha, hb, Finset.sum_add_distrib]
  | hsmul r a ha =>
    refine (congrArg _ (smul_mul_assoc r (a : OpenSpace k) y)).trans ?_
    simp only [smul_mul_assoc, map_smul, ha, Finset.smul_sum]

/-- **The edge substitution is multiplicative.** -/
theorem edgeMap_mul (hβ : IsTwoLegged k β)
    (x y : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))) :
    edgeMap hβ (x * y) = edgeMap hβ x * edgeMap hβ y := by
  refine ofParts_mul _ (fun d a ha N hN => Subtype.ext ?_) (fun N => insertEdges_mul N) x y
  refine (Submodule.span_le.mpr ?_ : degreePart k (fun _ : Unit => SiteKind.asterisk) d ≤
    LinearMap.ker (insertEdges k β N fun _ => by simp)) ha
  rintro _ ⟨D, rfl, rfl⟩
  exact (insertEdges_of k β N _ D).trans (edgeInserted_of_lt hβ.component_zero hN)

end Jacobi

end
