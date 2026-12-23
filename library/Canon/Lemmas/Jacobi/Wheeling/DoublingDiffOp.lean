import Canon.Lemmas.Jacobi.Wheeling.Doubling
import Canon.Lemmas.Jacobi.Wheeling.LinkKernel
import Canon.Lemmas.Jacobi.DiffOpMul
import Canon.Lemmas.Jacobi.Wheeling.DiffOpComm

/-!
# Doubling a colour and the diagrammatic differential operators

Let `x` and `y` be two distinct plain free colours and let `f` be a combination of Jacobi
diagrams without legs of colour `y`. Doubling the colour `x` of `f` into `x` and `y`, applying
the operator `∂_c` at the colour `y`, and keeping the diagrams without legs at `y`, gives
`∂_c f` at the colour `x`: the legs that `c` is glued to are exactly those that have been given
the colour `y`. This is Taylor's formula `(∂_c)_y f(x + y) |_{y = 0} = (∂_c f)(x)` for diagrams.

## Main statements

* `Jacobi.TangleSpace.legFree_diffOp_doubling`: the formula above.
* `Jacobi.TangleSpace.legFree_diffOp_diffOp_doubling`: the pairing of a doubled element with two
  open diagrams, one at each colour, is the pairing of the element with their product.
-/

noncomputable section

namespace Jacobi

/-- Entries that a partial map drops can be removed from a list, or moved within it, before the
map is applied: the list of the kept entries after a move of legs that are all dropped is the
list of the kept entries before the move. -/
theorem filterMap_movedLegs_of_eq_none {α β : Type*} [DecidableEq α] (b c : Prop) [Decidable b]
    [Decidable c] (T : Finset α) (u : α → Option β) (hu : ∀ a ∈ T, u a = none) (l m : List α) :
    (movedLegs b c T l m).filterMap u = l.filterMap u := by
  unfold movedLegs
  have h2 : (if c then m.filter (fun a => a ∈ T) else []).filterMap u = [] := by
    split_ifs
    · exact List.filterMap_eq_nil_iff.mpr fun a ha =>
        hu a (of_decide_eq_true (List.mem_filter.mp ha).2)
    · rfl
  rw [List.filterMap_append, h2, List.append_nil, List.filterMap_filter]
  refine List.filterMap_congr fun a _ => ?_
  by_cases h : b ∧ a ∈ T
  · simp [h, hu a h.2]
  · simp [h]

namespace TangleDiagram

variable {S : Type} [DecidableEq S]

/-- After a set of legs is moved from `x` to another site `y` that had no legs, the legs at `y`
are the legs of the set that lay at `x`. -/
theorem recolourLegs_of_eq_nil (D : TangleDiagram S) {x y : S} (hD : D.legs y = [])
    (T : Finset D.L) : D.recolourLegs x y T y = (D.legs x).filter (fun l => l ∈ T) := by
  rw [recolourLegs, hD]
  unfold movedLegs
  simp

/-- After a set of legs at `x` is moved to another site `y` that had no legs, the number of legs
at `y` is the size of the set. -/
theorem numLegs_recolour_of_eq_nil (D : TangleDiagram S) {x y : S} (hD : D.legs y = [])
    {T : Finset D.L} (hT : T ⊆ (D.legs x).toFinset) : (D.recolour x y T).numLegs y = T.card := by
  change (D.recolourLegs x y T y).length = T.card
  rw [recolourLegs_of_eq_nil D hD, ← List.toFinset_card_of_nodup ((D.legs_nodup x).filter _)]
  congr 1
  ext a
  rw [List.mem_toFinset, List.mem_filter]
  simp only [decide_eq_true_eq, and_iff_right_iff_imp]
  exact fun ha => List.mem_toFinset.mp (hT ha)

/-- Gluing an open diagram to legs that have all been moved to another site gives the same
diagram as gluing it to these legs in their first place. -/
theorem glueInto_recolour_range (C : TangleDiagram Unit) (D : TangleDiagram S) (x y : S)
    (φ : C.L ↪ D.L) (h : C.GlueAdmissible D φ) :
    C.glueInto (D.recolour x y (Finset.univ.map φ)) φ h = C.glueInto D φ h := by
  refine mk_legs_congr _ (funext fun t => ?_) ..
  refine filterMap_movedLegs_of_eq_none (t = x) (t = y) (Finset.univ.map φ) _ (fun a ha => ?_)
    (D.legs t) (D.legs x)
  obtain ⟨l, -, rfl⟩ := Finset.mem_map.mp ha
  rw [dif_neg]
  exact fun e => Sum.inl_ne_inr ((Diagram.matching_inr_apply φ l).symm.trans e)

variable (k : Type*) [CommRing k]

/-- A linear map applied to the sum over the ways of gluing `C` into a diagram in which legs
have been moved: the ways of gluing are those for the original diagram. -/
theorem map_diffOp_recolour {M : Type*} [AddCommGroup M] [Module k M] (κ : S → SiteKind) (s : S)
    (f : TangleSpace k κ →ₗ[k] M) (C : TangleDiagram Unit) (D : TangleDiagram S) (x y : S)
    (T : Finset D.L) :
    f (C.diffOp k κ s (D.recolour x y T))
      = ∑ φ : C.L ↪ D.L,
          if h : (∀ l, φ l ∈ D.recolourLegs x y T s) ∧ C.GlueAdmissible D φ then
            f (TangleSpace.of k κ (C.glueInto (D.recolour x y T) φ h.2))
          else 0 :=
  TangleDiagram.map_diffOp k s f C (D.recolour x y T)

end TangleDiagram

namespace TangleSpace

open TangleDiagram

variable {k : Type*} [CommRing k] {S : Type} [DecidableEq S] (κ : S → SiteKind) {x y : S}

/-- Taylor's formula on diagrams: let `D` have no legs at the colour `y`. Gluing an open diagram
`C` at `y` into the diagrams obtained from `D` by moving a set of legs from `x` to `y`, and
keeping the results without legs at `y`, gives all the ways of gluing `C` into `D` at `x`. -/
theorem legFree_sum_diffOp_recolour
    (hy : κ y = SiteKind.asterisk ∨ κ y = SiteKind.circledAsterisk) (C : TangleDiagram Unit)
    (D : TangleDiagram S) (hD : D.legs y = []) :
    legFree κ y hy (∑ T ∈ (D.legs x).toFinset.powerset, C.diffOp k κ y (D.recolour x y T))
      = C.diffOp k κ x D := by
  classical
  have h1 : ∀ T ∈ (D.legs x).toFinset.powerset,
      legFree κ y hy (C.diffOp k κ y (D.recolour x y T))
        = ∑ φ : C.L ↪ D.L,
            if (∀ l, φ l ∈ D.legs x) ∧ C.GlueAdmissible D φ ∧ T = Finset.univ.map φ then
              (if h : C.GlueAdmissible D φ then of k κ (C.glueInto D φ h) else 0)
            else 0 := by
    intro T hT
    rw [Finset.mem_powerset] at hT
    rw [map_diffOp_recolour]
    refine Finset.sum_congr rfl fun φ _ => ?_
    by_cases h : (∀ l, φ l ∈ D.recolourLegs x y T y) ∧ C.GlueAdmissible D φ
    · rw [dif_pos h, legFree_of]
      have hφ : ∀ l, φ l ∈ D.legs x ∧ φ l ∈ T := by
        intro l
        have := h.1 l
        rw [recolourLegs_of_eq_nil D hD, List.mem_filter] at this
        exact ⟨this.1, of_decide_eq_true this.2⟩
      have hsub : Finset.univ.map φ ⊆ T := by
        intro a ha
        obtain ⟨l, -, rfl⟩ := Finset.mem_map.mp ha
        exact (hφ l).2
      have hcard : (Finset.univ.map φ).card = Fintype.card C.L := by
        rw [Finset.card_map, Finset.card_univ]
      have hnum := numLegs_glueInto C (D.recolour x y T) φ y h.1 h.2
      rw [numLegs_recolour_of_eq_nil D hD hT] at hnum
      by_cases hTT : T = Finset.univ.map φ
      · subst hTT
        rw [if_pos (by omega), if_pos ⟨fun l => (hφ l).1, h.2, rfl⟩, dif_pos h.2,
          glueInto_recolour_range]
      · have hlt : (Finset.univ.map φ).card < T.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun e => hTT e.symm⟩)
        rw [if_neg (by omega), if_neg fun h' => hTT h'.2.2]
    · rw [dif_neg h, if_neg]
      rintro ⟨h1, h2, h3⟩
      refine h ⟨fun l => ?_, h2⟩
      rw [recolourLegs_of_eq_nil D hD, List.mem_filter]
      refine ⟨h1 l, decide_eq_true ?_⟩
      rw [h3]
      exact Finset.mem_map_of_mem φ (Finset.mem_univ l)
  rw [map_sum, Finset.sum_congr rfl h1, Finset.sum_comm]
  unfold TangleDiagram.diffOp
  refine Finset.sum_congr rfl fun φ _ => ?_
  by_cases h : (∀ l, φ l ∈ D.legs x) ∧ C.GlueAdmissible D φ
  · rw [dif_pos h, Finset.sum_eq_single (Finset.univ.map φ)]
    · rw [if_pos ⟨h.1, h.2, rfl⟩, dif_pos h.2]
    · intro T _ hT
      rw [if_neg fun h' => hT h'.2.2]
    · intro hT
      refine absurd (Finset.mem_powerset.mpr fun a ha => ?_) hT
      obtain ⟨l, -, rfl⟩ := Finset.mem_map.mp ha
      exact List.mem_toFinset.mpr (h.1 l)
  · rw [dif_neg h]
    exact Finset.sum_eq_zero fun T _ => if_neg fun h' => h ⟨h'.1, h'.2.1⟩

variable [Invertible (2 : k)]

/-- Taylor's formula for Jacobi diagrams, `(∂_c)_y f(x + y) |_{y = 0} = (∂_c f)(x)`: for an
element `f` without legs of the plain colour `y`, written as the image of the projection onto
the diagrams without legs at `y`, doubling the plain colour `x` into `x` and `y`, applying the
operator of `c` at `y` and keeping the diagrams without legs at `y` gives the operator of `c` at
`x` applied to `f`. -/
theorem legFree_diffOp_doubling (hx : κ x = SiteKind.asterisk) (hy : κ y = SiteKind.asterisk)
    (c : OpenSpace k) (f : TangleSpace k κ) :
    legFree κ y (Or.inl hy)
        (diffOp k y (Or.inl hy) c (doubling κ x y hx hy (legFree κ y (Or.inl hy) f)))
      = diffOp k x (Or.inl hx) c (legFree κ y (Or.inl hy) f) := by
  induction c using induction_on with
  | h0 => simp
  | hof C =>
    induction f using induction_on with
    | h0 => simp
    | hof D =>
      rw [legFree_of]
      by_cases hD : D.numLegs y = 0
      · rw [if_pos hD, doubling_of, map_sum, diffOp_of_of,
          Finset.sum_congr rfl fun T _ => diffOp_of_of k y (Or.inl hy) C (D.recolour x y T)]
        exact legFree_sum_diffOp_recolour κ (Or.inl hy) C D (List.length_eq_zero_iff.mp hD)
      · rw [if_neg hD]
        simp
    | hadd f g hf hg => simp only [map_add, hf, hg]
    | hsmul r f hf => simp only [map_smul, hf]
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | hsmul r a ha => simp only [map_smul, LinearMap.smul_apply, ha]

omit [DecidableEq S] [Invertible (2 : k)] in
/-- Gluing an open diagram to legs at the site `s` keeps the number of legs at the other
sites. -/
theorem _root_.Jacobi.TangleDiagram.numLegs_glueInto_of_ne (C : TangleDiagram Unit)
    (D : TangleDiagram S) (φ : C.L ↪ D.L) {s t : S} (hst : s ≠ t) (hφ : ∀ l, φ l ∈ D.legs s)
    (h : C.GlueAdmissible D φ) : (C.glueInto D φ h).numLegs t = D.numLegs t := by
  change ((D.legs t).filterMap fun l =>
    if hl : Diagram.matching φ (Sum.inr l) = Sum.inr l then
      some (⟨Sum.inr l, hl⟩ : {x : C.L ⊕ D.L // Diagram.matching φ x = x}) else none).length
    = (D.legs t).length
  rw [List.length_filterMap_dite, List.countP_eq_length]
  intro l hl
  refine decide_eq_true (Diagram.matching_inr_of_not_exists φ ?_)
  rintro ⟨c, rfl⟩
  exact D.legs_disjoint s t hst (hφ c) hl

omit [DecidableEq S] in
/-- The projection onto the diagrams without legs at a free colour `t` commutes with the
diagrammatic differential operators at another colour `s`. -/
theorem legFree_diffOp_of_ne {s t : S} (hst : s ≠ t)
    (hs : κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk)
    (ht : κ t = SiteKind.asterisk ∨ κ t = SiteKind.circledAsterisk) (c : OpenSpace k)
    (f : TangleSpace k κ) :
    legFree κ t ht (diffOp k s hs c f) = diffOp k s hs c (legFree κ t ht f) := by
  induction c using induction_on with
  | h0 => simp
  | hof C =>
    induction f using induction_on with
    | h0 => simp
    | hof D =>
      rw [diffOp_of_of, legFree_of, TangleDiagram.map_diffOp]
      by_cases hD : D.numLegs t = 0
      · rw [if_pos hD, diffOp_of_of]
        unfold TangleDiagram.diffOp
        refine Finset.sum_congr rfl fun φ _ => ?_
        by_cases h : (∀ l, φ l ∈ D.legs s) ∧ C.GlueAdmissible D φ
        · rw [dif_pos h, dif_pos h, legFree_of,
            if_pos ((numLegs_glueInto_of_ne C D φ hst h.1 h.2).trans hD)]
        · rw [dif_neg h, dif_neg h]
      · rw [if_neg hD, map_zero]
        refine Finset.sum_eq_zero fun φ _ => ?_
        by_cases h : (∀ l, φ l ∈ D.legs s) ∧ C.GlueAdmissible D φ
        · rw [dif_pos h, legFree_of,
            if_neg fun h0 => hD ((numLegs_glueInto_of_ne C D φ hst h.1 h.2).symm.trans h0)]
        · rw [dif_neg h]
    | hadd f g hf hg => simp only [map_add, hf, hg]
    | hsmul r f hf => simp only [map_smul, hf]
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | hsmul r a ha => simp only [map_smul, LinearMap.smul_apply, ha]

/-- The pairing of a doubled element with two elements `a` and `b` of the algebra of open
diagrams, one at each of the two plain colours `x ≠ y`, is the pairing of the element with the
product `a b` at the colour `x`: for `f` without legs at `y`, applying `∂_b` at `y` and `∂_a` at
`x` to the doubling of `f` and keeping the diagrams without legs at `y` gives `∂_{a b} f` at
`x`. -/
theorem legFree_diffOp_diffOp_doubling (hx : κ x = SiteKind.asterisk)
    (hy : κ y = SiteKind.asterisk) (hxy : x ≠ y) (a b : OpenSpace k) (f : TangleSpace k κ) :
    legFree κ y (Or.inl hy) (diffOp k x (Or.inl hx) a
        (diffOp k y (Or.inl hy) b (doubling κ x y hx hy (legFree κ y (Or.inl hy) f))))
      = diffOp k x (Or.inl hx) (a * b) (legFree κ y (Or.inl hy) f) := by
  rw [legFree_diffOp_of_ne κ hxy, legFree_diffOp_doubling, diffOp_mul, LinearMap.comp_apply]

omit [DecidableEq S] [Invertible (2 : k)] in
/-- The projections onto the diagrams without legs at two free colours commute. -/
theorem legFree_comm {s t : S} (hs : κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk)
    (ht : κ t = SiteKind.asterisk ∨ κ t = SiteKind.circledAsterisk) (f : TangleSpace k κ) :
    legFree κ s hs (legFree κ t ht f) = legFree κ t ht (legFree κ s hs f) := by
  induction f using induction_on with
  | h0 => simp
  | hof D =>
    rw [legFree_of, legFree_of]
    by_cases h1 : D.numLegs s = 0 <;> by_cases h2 : D.numLegs t = 0 <;>
      simp [h1, h2, legFree_of]
  | hadd f g hf hg => simp only [map_add, hf, hg]
  | hsmul r f hf => simp only [map_smul, hf]

end TangleSpace

end Jacobi

end
