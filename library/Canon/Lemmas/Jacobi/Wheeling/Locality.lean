import Canon.Lemmas.Jacobi.Wheeling.GlueStack
import Canon.Lemmas.Jacobi.Wheeling.LinkKernel
import Canon.Lemmas.Jacobi.Wheeling.StackAlgebra

/-!
# The diagrammatic differential operators act on one factor of a product

In the stacking algebra of Jacobi diagrams on strands and plain colours, the operator `∂_c` of
an open diagram `c` at a colour `x` acts on a product `f g` through the factor `f` when `g` has
no legs of colour `x`, and through `g` when `f` has none: all legs of `c` are glued to legs of
the one factor, and the other factor is not touched. The projection onto the diagrams without
legs of a colour is multiplicative.

## Main results

* `Jacobi.TangleDiagram.diffOp_stack_of_legs_right_eq_nil`,
  `Jacobi.TangleDiagram.diffOp_stack_of_legs_left_eq_nil`: the two statements for diagrams.
* `Jacobi.TangleSpace.diffOp_mul_legFree`: `∂_c (f g) = (∂_c f) g` when `g` has no legs of
  the colour.
* `Jacobi.TangleSpace.diffOp_legFree_mul`: `∂_c (f g) = f (∂_c g)` when `f` has no legs of
  the colour.
* `Jacobi.TangleSpace.diffOp_mul_of_legFree_eq`,
  `Jacobi.TangleSpace.diffOp_mul_of_legFree_eq_left`: the same for a factor that the projection
  onto the diagrams without legs of the colour fixes.
* `Jacobi.TangleSpace.legFree_mul`: the projection onto the diagrams without legs of a colour
  is multiplicative.
-/

/-- An element of the first summand lies in a list of the first summand followed by a list of
the second exactly when it lies in the first list. -/
theorem List.inl_mem_map_inl_append_map_inr {α β : Type*} (l₁ : List α) (l₂ : List β) (a : α) :
    Sum.inl a ∈ l₁.map Sum.inl ++ l₂.map Sum.inr ↔ a ∈ l₁ := by
  rw [List.mem_append, List.mem_map_of_injective Sum.inl_injective]
  refine or_iff_left fun h => ?_
  obtain ⟨b, -, hb⟩ := List.mem_map.mp h
  exact Sum.inr_ne_inl hb

/-- An element of the second summand lies in a list of the first summand followed by a list of
the second exactly when it lies in the second list. -/
theorem List.inr_mem_map_inl_append_map_inr {α β : Type*} (l₁ : List α) (l₂ : List β) (b : β) :
    Sum.inr b ∈ l₁.map Sum.inl ++ l₂.map Sum.inr ↔ b ∈ l₂ := by
  rw [List.mem_append, List.mem_map_of_injective Sum.inr_injective]
  refine or_iff_right fun h => ?_
  obtain ⟨a, -, ha⟩ := List.mem_map.mp h
  exact Sum.inl_ne_inr ha

noncomputable section

namespace Jacobi

namespace TangleDiagram

open Diagram TangleSpace

variable {S : Type} (C : TangleDiagram Unit) (D E : TangleDiagram S) (k : Type*) [CommRing k]
  (κ : S → SiteKind) [hκ : Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)] (s : S)

/-- A leg of the first of two stacked diagrams lies at a site of the stacked diagram exactly
when it does so in the first diagram. -/
theorem inl_mem_stack_legs_iff (d : D.L) : Sum.inl d ∈ (D.stack E).legs s ↔ d ∈ D.legs s :=
  List.inl_mem_map_inl_append_map_inr (D.legs s) (E.legs s) d

/-- A leg of the second of two stacked diagrams lies at a site of the stacked diagram exactly
when it does so in the second diagram. -/
theorem inr_mem_stack_legs_iff (e : E.L) : Sum.inr e ∈ (D.stack E).legs s ↔ e ∈ E.legs s :=
  List.inr_mem_map_inl_append_map_inr (D.legs s) (E.legs s) e

/-- The number of legs of two stacked diagrams at a site is the sum of the numbers of legs. -/
theorem numLegs_stack : (D.stack E).numLegs s = D.numLegs s + E.numLegs s := by
  change ((D.legs s).map Sum.inl ++ (E.legs s).map Sum.inr).length = _
  rw [List.length_append, List.length_map, List.length_map]
  rfl

/-- The sum of all ways of gluing an open diagram into a diagram `D` followed by a diagram `E`
without legs at the site is the sum of all ways of gluing it into `D`, followed by `E`. -/
theorem diffOp_stack_of_legs_right_eq_nil (hE : E.legs s = []) :
    C.diffOp k κ s (D.stack E) = C.diffOp k κ s D * of k κ E := by
  classical
  unfold diffOp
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
      have h1 : φ l ∈ (D.legs s).map Sum.inl ++ (E.legs s).map Sum.inr := h.1 l
      rw [hE, List.map_nil, List.append_nil] at h1
      obtain ⟨d, -, hd⟩ := List.mem_map.mp h1
      exact ⟨d, hd.symm⟩
    choose d hd using hl
    refine ⟨⟨d, fun l l' hll' => φ.injective ?_⟩, ?_⟩
    · rw [hd l, hd l', hll']
    · ext l
      exact (hd l).symm
  · by_cases h : (∀ l, φ l ∈ D.legs s) ∧ C.GlueAdmissible D φ
    · have h' : (∀ l, (φ.trans Function.Embedding.inl : C.L ↪ (D.stack E).L) l
          ∈ (D.stack E).legs s) ∧
          C.GlueAdmissible (D.stack E) (φ.trans Function.Embedding.inl) :=
        ⟨fun l => (inl_mem_stack_legs_iff D E s (φ l)).mpr (h.1 l),
          (glueAdmissible_stack_left_iff C D E φ).mpr h.2⟩
      rw [dif_pos h, dif_pos h', of_mul_of]
      exact (of_iso (iso_glueInto_stack_left C D E φ κ h.2 h'.2)).symm
    · have h' : ¬ ((∀ l, (φ.trans Function.Embedding.inl : C.L ↪ (D.stack E).L) l
          ∈ (D.stack E).legs s) ∧
          C.GlueAdmissible (D.stack E) (φ.trans Function.Embedding.inl)) := fun h' =>
        h ⟨fun l => (inl_mem_stack_legs_iff D E s (φ l)).mp (h'.1 l),
          (glueAdmissible_stack_left_iff C D E φ).mp h'.2⟩
      rw [dif_neg h, dif_neg h', zero_mul]

/-- The sum of all ways of gluing an open diagram into a diagram `D` without legs at the site
followed by a diagram `E` is `D` followed by the sum of all ways of gluing it into `E`. -/
theorem diffOp_stack_of_legs_left_eq_nil (hD : D.legs s = []) :
    C.diffOp k κ s (D.stack E) = of k κ D * C.diffOp k κ s E := by
  classical
  unfold diffOp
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
      have h1 : φ l ∈ (D.legs s).map Sum.inl ++ (E.legs s).map Sum.inr := h.1 l
      rw [hD, List.map_nil, List.nil_append] at h1
      obtain ⟨e, -, he⟩ := List.mem_map.mp h1
      exact ⟨e, he.symm⟩
    choose e he using hl
    refine ⟨⟨e, fun l l' hll' => φ.injective ?_⟩, ?_⟩
    · rw [he l, he l', hll']
    · ext l
      exact (he l).symm
  · by_cases h : (∀ l, φ l ∈ E.legs s) ∧ C.GlueAdmissible E φ
    · have h' : (∀ l, (φ.trans Function.Embedding.inr : C.L ↪ (D.stack E).L) l
          ∈ (D.stack E).legs s) ∧
          C.GlueAdmissible (D.stack E) (φ.trans Function.Embedding.inr) :=
        ⟨fun l => (inr_mem_stack_legs_iff D E s (φ l)).mpr (h.1 l),
          (glueAdmissible_stack_right_iff C D E φ).mpr h.2⟩
      rw [dif_pos h, dif_pos h', of_mul_of]
      exact (of_iso (iso_glueInto_stack_right C D E φ κ h.2 h'.2)).symm
    · have h' : ¬ ((∀ l, (φ.trans Function.Embedding.inr : C.L ↪ (D.stack E).L) l
          ∈ (D.stack E).legs s) ∧
          C.GlueAdmissible (D.stack E) (φ.trans Function.Embedding.inr)) := fun h' =>
        h ⟨fun l => (inr_mem_stack_legs_iff D E s (φ l)).mp (h'.1 l),
          (glueAdmissible_stack_right_iff C D E φ).mp h'.2⟩
      rw [dif_neg h, dif_neg h', mul_zero]

end TangleDiagram

namespace TangleSpace

open TangleDiagram

variable {k : Type*} [CommRing k] {S : Type} (κ : S → SiteKind)
  [hκ : Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)] (s : S)
  (hs : κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk)

/-- The projection onto the diagrams without legs of a colour is multiplicative: a product of
two diagrams has no legs of the colour exactly when neither factor has one. -/
theorem legFree_mul (f g : TangleSpace k κ) :
    legFree κ s hs (f * g) = legFree κ s hs f * legFree κ s hs g := by
  induction f using induction_on with
  | h0 => simp
  | hof D =>
    induction g using induction_on with
    | h0 => simp
    | hof E =>
      rw [of_mul_of, legFree_of, legFree_of, legFree_of, numLegs_stack]
      by_cases hD : D.numLegs s = 0
      · by_cases hE : E.numLegs s = 0
        · rw [if_pos hD, if_pos hE, if_pos (by omega), of_mul_of]
        · rw [if_neg hE, if_neg (by omega), mul_zero]
      · rw [if_neg hD, if_neg (by omega), zero_mul]
    | hadd x y hx hy => simp only [mul_add, map_add, hx, hy]
    | hsmul r x hx => simp only [mul_smul_comm, map_smul, hx]
  | hadd a b ha hb => simp only [add_mul, map_add, ha, hb]
  | hsmul r a ha => simp only [smul_mul_assoc, map_smul, ha]

variable [Invertible (2 : k)]

/-- The operator `∂_c` at a colour acts on a product through the first factor when the second
has no legs of the colour: `∂_c (f g) = (∂_c f) g`. -/
theorem diffOp_mul_legFree (c : OpenSpace k) (f g : TangleSpace k κ) :
    diffOp k s hs c (f * legFree κ s hs g) = diffOp k s hs c f * legFree κ s hs g := by
  induction c using induction_on with
  | h0 => simp
  | hof C =>
    induction f using induction_on with
    | h0 => simp
    | hof D =>
      induction g using induction_on with
      | h0 => simp
      | hof E =>
        rw [legFree_of]
        by_cases hE : E.numLegs s = 0
        · rw [if_pos hE, of_mul_of, diffOp_of_of, diffOp_of_of]
          exact diffOp_stack_of_legs_right_eq_nil C D E k κ s (List.length_eq_zero_iff.mp hE)
        · rw [if_neg hE, mul_zero, map_zero, mul_zero]
      | hadd x y hx hy => simp only [mul_add, map_add, hx, hy]
      | hsmul r x hx => simp only [mul_smul_comm, map_smul, hx]
    | hadd a b ha hb => simp only [add_mul, map_add, ha, hb]
    | hsmul r a ha => simp only [smul_mul_assoc, map_smul, ha]
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, add_mul, ha, hb]
  | hsmul r a ha => simp only [map_smul, LinearMap.smul_apply, smul_mul_assoc, ha]

/-- The operator `∂_c` at a colour acts on a product through the second factor when the first
has no legs of the colour: `∂_c (f g) = f (∂_c g)`. -/
theorem diffOp_legFree_mul (c : OpenSpace k) (f g : TangleSpace k κ) :
    diffOp k s hs c (legFree κ s hs f * g) = legFree κ s hs f * diffOp k s hs c g := by
  induction c using induction_on with
  | h0 => simp
  | hof C =>
    induction f using induction_on with
    | h0 => simp
    | hof D =>
      induction g using induction_on with
      | h0 => simp
      | hof E =>
        rw [legFree_of]
        by_cases hD : D.numLegs s = 0
        · rw [if_pos hD, of_mul_of, diffOp_of_of, diffOp_of_of]
          exact diffOp_stack_of_legs_left_eq_nil C D E k κ s (List.length_eq_zero_iff.mp hD)
        · rw [if_neg hD, zero_mul, map_zero, zero_mul]
      | hadd x y hx hy => simp only [mul_add, map_add, hx, hy]
      | hsmul r x hx => simp only [mul_smul_comm, map_smul, hx]
    | hadd a b ha hb => simp only [add_mul, map_add, ha, hb]
    | hsmul r a ha => simp only [smul_mul_assoc, map_smul, ha]
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, mul_add, ha, hb]
  | hsmul r a ha => simp only [map_smul, LinearMap.smul_apply, mul_smul_comm, ha]

/-- The operator `∂_c` at a colour acts on a product through the first factor when the second
is fixed by the projection onto the diagrams without legs of the colour. -/
theorem diffOp_mul_of_legFree_eq (c : OpenSpace k) (f : TangleSpace k κ) {g : TangleSpace k κ}
    (hg : legFree κ s hs g = g) : diffOp k s hs c (f * g) = diffOp k s hs c f * g := by
  rw [← hg]
  exact diffOp_mul_legFree κ s hs c f g

/-- The operator `∂_c` at a colour acts on a product through the second factor when the first
is fixed by the projection onto the diagrams without legs of the colour. -/
theorem diffOp_mul_of_legFree_eq_left (c : OpenSpace k) {f : TangleSpace k κ}
    (hf : legFree κ s hs f = f) (g : TangleSpace k κ) :
    diffOp k s hs c (f * g) = f * diffOp k s hs c g := by
  rw [← hf]
  exact diffOp_legFree_mul κ s hs c f g

end TangleSpace

end Jacobi

end
