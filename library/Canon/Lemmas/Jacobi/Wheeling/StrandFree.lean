import Canon.Lemmas.Jacobi.Wheeling.ContractAdjunction
import Canon.Lemmas.Jacobi.Wheeling.Doubling
import Canon.Lemmas.Jacobi.Wheeling.LinkRelatorOps
import Canon.Lemmas.Jacobi.Wheeling.Locality

/-!
# Dropping a component of the skeleton

The projection of a space of Jacobi diagrams onto the diagrams without legs on a component `z`
of the skeleton: the class of a diagram with a leg on `z` goes to zero. Knot-theoretically this
drops a strand. The projection is multiplicative for the stacking product, keeps the degree,
commutes with the doubling of a colour, fixes the open diagrams placed at a colour, kills the
struts that end on `z`, and keeps the link relators.

## Main definitions

* `Jacobi.TangleSpace.strandFree κ z hz`: the projection onto the diagrams without legs on the
  component `z` of the skeleton.

## Main statements

* `Jacobi.TangleSpace.strandFree_mul`: the projection is multiplicative.
* `Jacobi.TangleSpace.strandFree_doubling`: it commutes with the doubling of a colour.
* `Jacobi.TangleSpace.strandFree_mem_linkRelators`: it keeps the link relators at a colour.
-/

noncomputable section

namespace Jacobi

namespace TangleSpace

open TangleDiagram

variable {k : Type*} [CommRing k] {S : Type}

/-- The projection of the space of diagrams onto the diagrams without legs on the component `z`
of the skeleton: the class of a diagram without legs on `z` goes to itself and the class of a
diagram with a leg on `z` to zero. The relations keep the number of legs on `z`, except the STU
relations on `z` itself, whose terms all have a leg on `z`. -/
def strandFree (κ : S → SiteKind) (z : S)
    (hz : κ z = SiteKind.interval ∨ κ z = SiteKind.circle) :
    TangleSpace k κ →ₗ[k] TangleSpace k κ :=
  lift (fun D => if D.numLegs z = 0 then of k κ D else 0)
    (fun D E h => by
      rw [numLegs_eq_of_iso h z]
      split_ifs
      · exact of_iso h
      · rfl)
    (fun D v i j hij => by
      have h : (D.swapSlots v i j).numLegs z = D.numLegs z := rfl
      rw [h]
      split_ifs
      · exact of_swapSlots D v hij
      · exact neg_zero.symm)
    (fun D v w hD hvw => by
      have h1 : (D.ihxSwap v w 1 hD (by decide)).numLegs z = D.numLegs z := rfl
      have h2 : (D.ihxSwap v w 2 hD (by decide)).numLegs z = D.numLegs z := rfl
      rw [h1, h2]
      split_ifs
      · exact of_ihx D hD hvw
      · exact (add_zero 0).symm)
    (fun D t l₁ l₂ p q hpq ht hl => by
      have h2 : (D.permLegs (Equiv.swap p q)).numLegs z = D.numLegs z :=
        List.length_map _
      by_cases htz : t = z
      · subst htz
        have hp : p ∈ D.legs t := by rw [hl]; simp
        have h0 : D.numLegs t ≠ 0 := fun h0 => by
          rw [TangleDiagram.numLegs, List.length_eq_zero_iff] at h0
          rw [h0] at hp
          exact List.not_mem_nil hp
        rw [h2, if_neg h0, if_neg h0, if_neg (numLegs_fuse_ne_zero D hpq hp), sub_zero]
      · have hq : q ∉ D.legs z := fun h =>
          D.legs_disjoint t z htz (by rw [hl]; simp) h
        have h1 : (D.fuse p q hpq).numLegs z = D.numLegs z :=
          TangleDiagram.numLegs_fuse_of_notMem D p q hpq z hq
        rw [h1, h2]
        split_ifs
        · exact of_stu D hpq ht hl
        · exact (sub_zero 0).symm)
    (fun D t ℓ ht hℓ => by
      have htz : t ≠ z := by
        rintro rfl
        rcases hz with hz | hz <;> rw [hz] at ht <;> cases ht
      have hq : ℓ ∉ D.legs z := fun h => D.legs_disjoint t z htz hℓ h
      have h1 : ∀ v : {v : D.L // v ≠ ℓ},
          (D.fuse v.1 ℓ v.2).numLegs z = D.numLegs z := fun v =>
        TangleDiagram.numLegs_fuse_of_notMem D v.1 ℓ v.2 z hq
      by_cases h0 : D.numLegs z = 0
      · refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_) (of_link D ht hℓ)
        rw [h1 v, if_pos h0]
      · refine Finset.sum_eq_zero fun v _ => ?_
        rw [h1 v, if_neg h0, ite_self])

variable (κ : S → SiteKind) (z : S) (hz : κ z = SiteKind.interval ∨ κ z = SiteKind.circle)

/-- The projection onto the diagrams without legs on `z`, on the class of a diagram. -/
@[simp]
theorem strandFree_of (D : TangleDiagram S) :
    strandFree (k := k) κ z hz (of k κ D) = if D.numLegs z = 0 then of k κ D else 0 :=
  lift_of _ _ _ _ _ _ D

/-- The projection onto the diagrams without legs on `z` keeps the degree. -/
theorem strandFree_mem_degreePart {n : ℕ} {a : TangleSpace k κ} (ha : a ∈ degreePart k κ n) :
    strandFree κ z hz a ∈ degreePart k κ n := by
  have key : degreePart k κ n ≤ (degreePart k κ n).comap (strandFree κ z hz) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨D, hD, rfl⟩
    change strandFree κ z hz (of k κ D) ∈ degreePart k κ n
    rw [strandFree_of]
    split_ifs
    · exact Submodule.subset_span ⟨D, hD, rfl⟩
    · exact Submodule.zero_mem _
  exact key ha

/-- The projection onto the diagrams without legs on `z` keeps the span of the link relators at
a colour: the terms of a link relator all have the same number of legs on `z`. -/
theorem strandFree_mem_linkRelators {y : S} {R : TangleSpace k κ} (hR : R ∈ linkRelators κ y) :
    strandFree κ z hz R ∈ linkRelators (k := k) κ y := by
  have key : linkRelators (k := k) κ y ≤ (linkRelators κ y).comap (strandFree κ z hz) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨D, t, ℓ, ht, hℓ, rfl⟩
    change strandFree κ z hz (linkRelator κ y D ℓ) ∈ linkRelators κ y
    obtain ⟨n, hn⟩ := exists_numLegs_fuse_eq D ℓ z
    have e : strandFree κ z hz (linkRelator (k := k) κ y D ℓ)
        = if n = 0 then linkRelator κ y D ℓ else 0 := by
      unfold linkRelator
      rw [map_sum]
      split_ifs with h0
      · refine Finset.sum_congr rfl fun v _ => ?_
        split_ifs
        · rw [strandFree_of, if_pos ((hn v).trans h0)]
        · exact map_zero _
      · refine Finset.sum_eq_zero fun v _ => ?_
        split_ifs
        · rw [strandFree_of, if_neg (fun h => h0 ((hn v).symm.trans h))]
        · exact map_zero _
    rw [e]
    split_ifs
    · exact Submodule.subset_span ⟨D, t, ℓ, ht, hℓ, rfl⟩
    · exact Submodule.zero_mem _
  exact key hR

section doubling

variable [DecidableEq S] {x y : S}

/-- The projection onto the diagrams without legs on `z` commutes with the doubling of a
colour. -/
theorem strandFree_doubling (hx : κ x = SiteKind.asterisk) (hy : κ y = SiteKind.asterisk)
    (f : TangleSpace k κ) :
    strandFree κ z hz (doubling κ x y hx hy f) = doubling κ x y hx hy (strandFree κ z hz f) := by
  have hzx : z ≠ x := by
    rintro rfl
    rcases hz with hz | hz <;> rw [hz] at hx <;> cases hx
  have hzy : z ≠ y := by
    rintro rfl
    rcases hz with hz | hz <;> rw [hz] at hy <;> cases hy
  induction f using induction_on with
  | h0 => simp
  | hof D =>
    have hnum : ∀ T : Finset D.L, (D.recolour x y T).numLegs z = D.numLegs z := fun T =>
      congrArg List.length (D.recolourLegs_of_ne T hzx hzy)
    rw [doubling_of, map_sum, strandFree_of]
    by_cases h0 : D.numLegs z = 0
    · rw [if_pos h0, doubling_of]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [strandFree_of, if_pos ((hnum T).trans h0)]
    · rw [if_neg h0, map_zero]
      refine Finset.sum_eq_zero fun T _ => ?_
      rw [strandFree_of, if_neg fun h => h0 ((hnum T).symm.trans h)]
  | hadd f g hf hg => simp only [map_add, hf, hg]
  | hsmul r f hf => simp only [map_smul, hf]

end doubling

section algebra

variable [hκ : Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)]

/-- The projection onto the diagrams without legs on `z` is multiplicative: a product of two
diagrams has no legs on `z` exactly when neither factor has one. -/
theorem strandFree_mul (f g : TangleSpace k κ) :
    strandFree κ z hz (f * g) = strandFree κ z hz f * strandFree κ z hz g := by
  induction f using induction_on with
  | h0 => simp
  | hof D =>
    induction g using induction_on with
    | h0 => simp
    | hof E =>
      rw [of_mul_of, strandFree_of, strandFree_of, strandFree_of, numLegs_stack]
      by_cases hD : D.numLegs z = 0
      · by_cases hE : E.numLegs z = 0
        · rw [if_pos hD, if_pos hE, if_pos (by omega), of_mul_of]
        · rw [if_neg hE, if_neg (by omega), mul_zero]
      · rw [if_neg hD, if_neg (by omega), zero_mul]
    | hadd x y hx hy => simp only [mul_add, map_add, hx, hy]
    | hsmul r x hx => simp only [mul_smul_comm, map_smul, hx]
  | hadd a b ha hb => simp only [add_mul, map_add, ha, hb]
  | hsmul r a ha => simp only [smul_mul_assoc, map_smul, ha]

/-- The empty diagram has no legs: the projection onto the diagrams without legs on `z` fixes
the unit. -/
theorem strandFree_one : strandFree κ z hz (1 : TangleSpace k κ) = 1 := by
  rw [stack_one_def, strandFree_of]
  exact if_pos rfl

/-- The projection onto the diagrams without legs on the component `z` of the skeleton, as a
map of algebras for the stacking product. -/
def strandFreeAlgHom : TangleSpace k κ →ₐ[k] TangleSpace k κ :=
  AlgHom.ofLinearMap (strandFree κ z hz) (strandFree_one κ z hz) (strandFree_mul κ z hz)

variable [DecidableEq S]

/-- The class of struts with an end on `z` goes to zero. -/
theorem strandFree_of_struts {x : S} (hzx : z ≠ x) {n : ℕ} (hn : n ≠ 0) :
    strandFree (k := k) κ z hz (of k κ (struts z x hzx n)) = 0 := by
  rw [strandFree_of, if_neg]
  intro h0
  have h1 : (struts z x hzx n).numLegs z = n :=
    (congrArg List.length (struts_legs_left z x hzx n)).trans
      ((List.length_map _).trans List.length_finRange)
  exact hn (h1.symm.trans h0)

variable [Invertible (2 : k)]

/-- The projection onto the diagrams without legs on `z` fixes the open diagrams placed at a
plain colour. -/
theorem strandFree_colourHom {x : S} (hx : κ x = SiteKind.asterisk) (c : OpenSpace k) :
    strandFree κ z hz (colourHom k κ x hx c) = colourHom k κ x hx c := by
  have hzx : z ≠ x := by
    rintro rfl
    rcases hz with hz | hz <;> rw [hz] at hx <;> cases hx
  induction c using induction_on with
  | h0 => simp
  | hof C =>
    rw [colourHom_apply, stack_one_def, union_of_of, strandFree_of, if_pos]
    exact numLegs_unionAt_of_ne x C (empty S) hzx
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul r a ha => simp only [map_smul, ha]

end algebra

end TangleSpace

end Jacobi

end
