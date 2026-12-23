import Canon.Lemmas.Jacobi.Wheeling.Contract
import Canon.Lemmas.Jacobi.Wheeling.Locality

/-!
# The contraction of two colours acts on one factor of a product

In the stacking algebra of Jacobi diagrams on strands and plain colours, the contraction
`Jacobi.TangleSpace.contract` of two colours `s` and `t` joins the legs of colour `s` to the legs
of colour `t`. A factor of a product without legs of these two colours is not touched: it
comes out of the contraction.

## Main results

* `Jacobi.TangleDiagram.glueSum_stack_of_legs_left_eq_nil`: gluing an open diagram, each leg at
  its site, into two stacked diagrams the first of which has no legs at these sites.
* `Jacobi.TangleSpace.contract_legFree_mul`: a first factor projected onto the diagrams without
  legs of the two colours comes out of the contraction.
* `Jacobi.TangleSpace.contract_mul_of_legFree_eq_left`: the same for a first factor that the two
  projections fix.
* `Jacobi.TangleSpace.contract_mul_of_legFree_eq`: the mirror statement for a second factor.
-/

noncomputable section

namespace Jacobi

namespace TangleDiagram

open Diagram TangleSpace

variable {S : Type} (C : TangleDiagram Unit) (D E : TangleDiagram S) (k : Type*) [CommRing k]
  (κ : S → SiteKind) [hκ : Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)]
  (A : C.L → S)

/-- The sum of all ways of gluing an open diagram, each leg at its site, into a diagram `D`
without legs at these sites followed by a diagram `E` is `D` followed by the sum of all ways of
gluing it into `E`. -/
theorem glueSum_stack_of_legs_left_eq_nil (hD : ∀ l, D.legs (A l) = []) :
    C.glueSum k κ A (D.stack E) = of k κ D * C.glueSum k κ A E := by
  classical
  unfold glueSum
  rw [Finset.mul_sum]
  symm
  refine Fintype.sum_of_injective
    (fun φ : C.L ↪ E.L => (φ.trans Function.Embedding.inr : C.L ↪ (D.stack E).L))
    (fun φ ψ h => ?_) _ _ (fun φ hφ => ?_) fun φ => ?_
  · ext l
    exact Sum.inr_injective (DFunLike.congr_fun h l)
  · refine dif_neg fun h => hφ ?_
    have hl : ∀ l, ∃ e, φ l = Sum.inr e := by
      intro l
      have h1 : φ l ∈ (D.legs (A l)).map Sum.inl ++ (E.legs (A l)).map Sum.inr := h.1 l
      rw [hD, List.map_nil, List.nil_append] at h1
      obtain ⟨e, -, he⟩ := List.mem_map.mp h1
      exact ⟨e, he.symm⟩
    choose e he using hl
    refine ⟨⟨e, fun l l' hll' => φ.injective ?_⟩, ?_⟩
    · rw [he l, he l', hll']
    · ext l
      exact (he l).symm
  · by_cases h : (∀ l, φ l ∈ E.legs (A l)) ∧ C.GlueAdmissible E φ
    · have h' : (∀ l, (φ.trans Function.Embedding.inr : C.L ↪ (D.stack E).L) l
          ∈ (D.stack E).legs (A l)) ∧
          C.GlueAdmissible (D.stack E) (φ.trans Function.Embedding.inr) :=
        ⟨fun l => (inr_mem_stack_legs_iff D E (A l) (φ l)).mpr (h.1 l),
          (glueAdmissible_stack_right_iff C D E φ).mpr h.2⟩
      rw [dif_pos h, dif_pos h', of_mul_of]
      exact (of_iso (iso_glueInto_stack_right C D E φ κ h.2 h'.2)).symm
    · have h' : ¬ ((∀ l, (φ.trans Function.Embedding.inr : C.L ↪ (D.stack E).L) l
          ∈ (D.stack E).legs (A l)) ∧
          C.GlueAdmissible (D.stack E) (φ.trans Function.Embedding.inr)) := fun h' =>
        h ⟨fun l => (inr_mem_stack_legs_iff D E (A l) (φ l)).mp (h'.1 l),
          (glueAdmissible_stack_right_iff C D E φ).mp h'.2⟩
      rw [dif_neg h, dif_neg h', mul_zero]

/-- The sum of all ways of gluing an open diagram, each leg at its site, into a diagram `D`
followed by a diagram `E` without legs at these sites is the sum of all ways of gluing it into
`D`, followed by `E`. -/
theorem glueSum_stack_of_legs_right_eq_nil (hE : ∀ l, E.legs (A l) = []) :
    C.glueSum k κ A (D.stack E) = C.glueSum k κ A D * of k κ E := by
  classical
  unfold glueSum
  rw [Finset.sum_mul]
  symm
  refine Fintype.sum_of_injective
    (fun φ : C.L ↪ D.L => (φ.trans Function.Embedding.inl : C.L ↪ (D.stack E).L))
    (fun φ ψ h => ?_) _ _ (fun φ hφ => ?_) fun φ => ?_
  · ext l
    exact Sum.inl_injective (DFunLike.congr_fun h l)
  · refine dif_neg fun h => hφ ?_
    have hl : ∀ l, ∃ d, φ l = Sum.inl d := by
      intro l
      have h1 : φ l ∈ (D.legs (A l)).map Sum.inl ++ (E.legs (A l)).map Sum.inr := h.1 l
      rw [hE, List.map_nil, List.append_nil] at h1
      obtain ⟨d, -, hd⟩ := List.mem_map.mp h1
      exact ⟨d, hd.symm⟩
    choose d hd using hl
    refine ⟨⟨d, fun l l' hll' => φ.injective ?_⟩, ?_⟩
    · rw [hd l, hd l', hll']
    · ext l
      exact (hd l).symm
  · by_cases h : (∀ l, φ l ∈ D.legs (A l)) ∧ C.GlueAdmissible D φ
    · have h' : (∀ l, (φ.trans Function.Embedding.inl : C.L ↪ (D.stack E).L) l
          ∈ (D.stack E).legs (A l)) ∧
          C.GlueAdmissible (D.stack E) (φ.trans Function.Embedding.inl) :=
        ⟨fun l => (inl_mem_stack_legs_iff D E (A l) (φ l)).mpr (h.1 l),
          (glueAdmissible_stack_left_iff C D E φ).mpr h.2⟩
      rw [dif_pos h, dif_pos h', of_mul_of]
      exact (of_iso (iso_glueInto_stack_left C D E φ κ h.2 h'.2)).symm
    · have h' : ¬ ((∀ l, (φ.trans Function.Embedding.inl : C.L ↪ (D.stack E).L) l
          ∈ (D.stack E).legs (A l)) ∧
          C.GlueAdmissible (D.stack E) (φ.trans Function.Embedding.inl)) := fun h' =>
        h ⟨fun l => (inl_mem_stack_legs_iff D E (A l) (φ l)).mp (h'.1 l),
          (glueAdmissible_stack_left_iff C D E φ).mp h'.2⟩
      rw [dif_neg h, dif_neg h', zero_mul]

variable (s t : S) (n : ℕ)

/-- Joining legs of colour `s` to legs of colour `t` in a diagram `D` followed by a diagram `E`
without legs of these colours is the result of joining them in `D`, followed by `E`. -/
theorem strutSum_stack_of_legs_right_eq_nil (hs : E.legs s = []) (ht : E.legs t = []) :
    strutSum k κ s t n (D.stack E) = strutSum k κ s t n D * of k κ E :=
  glueSum_stack_of_legs_right_eq_nil (openStruts n) D E k κ _ fun l => by
    rcases l with i | i
    · exact hs
    · exact ht

/-- Joining legs of colour `s` to legs of colour `t` in a diagram `D` without legs of these
colours followed by a diagram `E` is `D` followed by the result of joining them in `E`. -/
theorem strutSum_stack_of_legs_left_eq_nil (hs : D.legs s = []) (ht : D.legs t = []) :
    strutSum k κ s t n (D.stack E) = of k κ D * strutSum k κ s t n E :=
  glueSum_stack_of_legs_left_eq_nil (openStruts n) D E k κ _ fun l => by
    rcases l with i | i
    · exact hs
    · exact ht

end TangleDiagram

namespace TangleSpace

open TangleDiagram

variable {k : Type*} [Field k] {S : Type} (κ : S → SiteKind)
  [hκ : Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)] (s t : S)
  (hs : κ s = SiteKind.asterisk) (ht : κ t = SiteKind.asterisk)

/-- The contraction of two colours, on the class of a diagram `D` without legs of the two
colours followed by a diagram `E`: `D` comes out. -/
theorem contract_of_mul_of_left (D E : TangleDiagram S) (hDs : D.numLegs s = 0)
    (hDt : D.numLegs t = 0) :
    contract κ s t hs ht (of k κ D * of k κ E) = of k κ D * contract κ s t hs ht (of k κ E) := by
  rw [of_mul_of, contract_of, contract_of, numLegs_stack, numLegs_stack, hDs, hDt, zero_add,
    zero_add, strutSum_stack_of_legs_left_eq_nil D E k κ s t _ (List.length_eq_zero_iff.mp hDs)
      (List.length_eq_zero_iff.mp hDt)]
  split_ifs
  · rw [mul_smul_comm]
  · rw [mul_zero]

/-- The contraction of two colours acts on a product through the second factor when the first
has no legs of the two colours: `Θ (f g) = f (Θ g)`. -/
theorem contract_legFree_mul (f g : TangleSpace k κ) :
    contract κ s t hs ht (legFree κ s (Or.inl hs) (legFree κ t (Or.inl ht) f) * g)
      = legFree κ s (Or.inl hs) (legFree κ t (Or.inl ht) f) * contract κ s t hs ht g := by
  induction f using induction_on with
  | h0 => simp
  | hof D =>
    induction g using induction_on with
    | h0 => simp
    | hof E =>
      rw [legFree_of]
      by_cases hDt : D.numLegs t = 0
      · rw [if_pos hDt, legFree_of]
        by_cases hDs : D.numLegs s = 0
        · rw [if_pos hDs]
          exact contract_of_mul_of_left κ s t hs ht D E hDs hDt
        · rw [if_neg hDs, zero_mul, map_zero, zero_mul]
      · rw [if_neg hDt, map_zero, zero_mul, map_zero, zero_mul]
    | hadd x y hx hy => simp only [mul_add, map_add, hx, hy]
    | hsmul r x hx => simp only [mul_smul_comm, map_smul, hx]
  | hadd a b ha hb => simp only [add_mul, map_add, ha, hb]
  | hsmul r a ha => simp only [smul_mul_assoc, map_smul, ha]

/-- The contraction of two colours acts on a product through the second factor when the first
is fixed by the projections onto the diagrams without legs of each of the two colours. -/
theorem contract_mul_of_legFree_eq_left {f : TangleSpace k κ}
    (hfs : legFree κ s (Or.inl hs) f = f) (hft : legFree κ t (Or.inl ht) f = f)
    (g : TangleSpace k κ) :
    contract κ s t hs ht (f * g) = f * contract κ s t hs ht g := by
  have h := contract_legFree_mul κ s t hs ht f g
  rwa [hft, hfs] at h

/-- The contraction of two colours, on the class of a diagram `D` followed by a diagram `E`
without legs of the two colours: `E` comes out. -/
theorem contract_of_mul_of_right (D E : TangleDiagram S) (hEs : E.numLegs s = 0)
    (hEt : E.numLegs t = 0) :
    contract κ s t hs ht (of k κ D * of k κ E) = contract κ s t hs ht (of k κ D) * of k κ E := by
  rw [of_mul_of, contract_of, contract_of, numLegs_stack, numLegs_stack, hEs, hEt, add_zero,
    add_zero, strutSum_stack_of_legs_right_eq_nil D E k κ s t _ (List.length_eq_zero_iff.mp hEs)
      (List.length_eq_zero_iff.mp hEt)]
  split_ifs
  · rw [smul_mul_assoc]
  · rw [zero_mul]

/-- The contraction of two colours acts on a product through the first factor when the second
has no legs of the two colours: `Θ (f g) = (Θ f) g`. -/
theorem contract_mul_legFree (f g : TangleSpace k κ) :
    contract κ s t hs ht (f * legFree κ s (Or.inl hs) (legFree κ t (Or.inl ht) g))
      = contract κ s t hs ht f * legFree κ s (Or.inl hs) (legFree κ t (Or.inl ht) g) := by
  induction g using induction_on with
  | h0 => simp
  | hof E =>
    induction f using induction_on with
    | h0 => simp
    | hof D =>
      rw [legFree_of]
      by_cases hEt : E.numLegs t = 0
      · rw [if_pos hEt, legFree_of]
        by_cases hEs : E.numLegs s = 0
        · rw [if_pos hEs]
          exact contract_of_mul_of_right κ s t hs ht D E hEs hEt
        · rw [if_neg hEs, mul_zero, map_zero, mul_zero]
      · rw [if_neg hEt, map_zero, mul_zero, map_zero, mul_zero]
    | hadd x y hx hy => simp only [add_mul, map_add, hx, hy]
    | hsmul r x hx => simp only [smul_mul_assoc, map_smul, hx]
  | hadd a b ha hb => simp only [mul_add, map_add, ha, hb]
  | hsmul r a ha => simp only [mul_smul_comm, map_smul, ha]

/-- The contraction of two colours acts on a product through the first factor when the second
is fixed by the projections onto the diagrams without legs of each of the two colours. -/
theorem contract_mul_of_legFree_eq (f : TangleSpace k κ) {g : TangleSpace k κ}
    (hgs : legFree κ s (Or.inl hs) g = g) (hgt : legFree κ t (Or.inl ht) g = g) :
    contract κ s t hs ht (f * g) = contract κ s t hs ht f * g := by
  have h := contract_mul_legFree κ s t hs ht f g
  rwa [hgt, hgs] at h

end TangleSpace

end Jacobi

end
