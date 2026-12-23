import Canon.Lemmas.Jacobi.DiffOpMul
import Canon.Lemmas.Jacobi.DiffOpLink
import Canon.Lemmas.Jacobi.TangleIso

/-!
# Diagrammatic differential operators kill the link relators at their colour

Let `s` be a plain free colour of a space of Jacobi diagrams. For a free leg `ℓ` of a diagram
`D`, the *link relator* of `ℓ` at `s` is the sum of the diagrams in which `ℓ` is attached to the
edge at a leg of colour `s`. This file shows that, for every element `c` of the algebra of open
diagrams, the operator `∂_c` at `s` followed by the projection onto the diagrams without legs at
`s` kills every link relator at `s`: this is the integration by parts of the diagrammatic
Kashiwara–Vergne argument.

The proof passes to the space in which the colour `s` carries link relations. The operator `∂_c`
is defined there as well and commutes with the quotient map; the projection onto the diagrams
without legs at `s` is still defined on the quotient, because every term of a link relator at `s`
has a leg at `s`; and the relator itself vanishes in the quotient.

## Main definitions

* `Jacobi.TangleSpace.toLinked κ κ' h`: the map of the spaces of diagrams that imposes link
  relations at some plain colours.
* `Jacobi.TangleSpace.legFree κ s hs`: the projection onto the diagrams without legs at the free
  colour `s`.
* `Jacobi.TangleSpace.linkRelator κ s D ℓ`: the link relator of the leg `ℓ` of `D` at `s`.

## Main statements

* `Jacobi.TangleSpace.toLinked_diffOp`: the operators `∂_c` commute with `toLinked`.
* `Jacobi.TangleSpace.legFree_diffOp_linkRelator`: `legFree s (∂_c (linkRelator s D ℓ)) = 0`.
-/

noncomputable section

namespace Jacobi

namespace TangleSpace

open TangleDiagram

variable {k : Type*} [CommRing k] {S : Type}

/-- Identified diagrams stay identified when link relations are imposed at some plain
colours. -/
theorem iso_of_linked {κ κ' : S → SiteKind}
    (h : ∀ t, κ' t = κ t ∨ (κ t = SiteKind.asterisk ∧ κ' t = SiteKind.circledAsterisk))
    {D E : TangleDiagram S} (hDE : Iso κ D E) : Iso κ' D E := by
  obtain ⟨f, g, hg, hl⟩ := hDE
  refine ⟨f, g, hg, fun t => ?_⟩
  rcases h t with h1 | ⟨h1, h2⟩
  · rw [h1]
    exact hl t
  · have := hl t
    rw [h1] at this
    rw [h2]
    exact this

/-- The map between the spaces of diagrams on the same sites that imposes the link relations at
some of the plain free colours: the kinds `κ'` differ from `κ` only in that some colours of kind
`asterisk` have become `circledAsterisk`. It sends the class of each diagram to its class. -/
def toLinked (κ κ' : S → SiteKind)
    (h : ∀ t, κ' t = κ t ∨ (κ t = SiteKind.asterisk ∧ κ' t = SiteKind.circledAsterisk)) :
    TangleSpace k κ →ₗ[k] TangleSpace k κ' :=
  lift (fun D => of k κ' D)
    (fun _ _ hDE => of_iso (iso_of_linked h hDE))
    (fun D v _ _ hij => of_swapSlots D v hij)
    (fun D _ _ hD hvw => of_ihx D hD hvw)
    (fun D s _ _ _ _ hpq hs hl => by
      refine of_stu D hpq ?_ hl
      rcases h s with h1 | ⟨h1, -⟩
      · rw [h1]
        exact hs
      · rw [h1] at hs
        rcases hs with hs | hs <;> cases hs)
    (fun D s ℓ hs hℓ => by
      refine of_link D ?_ hℓ
      rcases h s with h1 | ⟨-, h2⟩
      · rw [h1]
        exact hs
      · exact h2)

/-- The map to the space in which some plain colours carry link relations sends the class of a
diagram to the class of the same diagram. -/
@[simp]
theorem toLinked_of (κ κ' : S → SiteKind)
    (h : ∀ t, κ' t = κ t ∨ (κ t = SiteKind.asterisk ∧ κ' t = SiteKind.circledAsterisk))
    (D : TangleDiagram S) : toLinked (k := k) κ κ' h (of k κ D) = of k κ' D :=
  lift_of _ _ _ _ _ _ D

/-- The number of legs at a free colour is the same for identified diagrams. -/
theorem numLegs_eq_of_iso {κ : S → SiteKind} {D E : TangleDiagram S} (h : Iso κ D E) (s : S) :
    E.numLegs s = D.numLegs s := by
  obtain ⟨f, g, -, hl⟩ := h
  have := (SiteKind.SameLegs.perm (hl s)).length_eq
  rwa [List.length_map] at this

/-- After a leg `ℓ` is merged into a leg `v` of the site `s`, there is a leg at `s`. -/
theorem numLegs_fuse_ne_zero (D : TangleDiagram S) {v ℓ : D.L} (hv : v ≠ ℓ) {s : S}
    (hvs : v ∈ D.legs s) : (D.fuse v ℓ hv).numLegs s ≠ 0 := by
  have h : (⟨v, hv⟩ : {l : D.L // l ≠ ℓ}) ∈ (D.fuse v ℓ hv).legs s :=
    (mem_fuse_legs D hv s ⟨v, hv⟩).mpr hvs
  intro h0
  rw [TangleDiagram.numLegs, List.length_eq_zero_iff] at h0
  rw [h0] at h
  exact List.not_mem_nil h

/-- The projection of the space of diagrams onto the diagrams without legs at the free colour
`s`: the class of a diagram without legs at `s` goes to itself and the class of a diagram with
a leg at `s` to zero. All relations keep the number of legs at a free colour, except the link
relations at `s` itself, whose terms all have a leg at `s`. -/
def legFree (κ : S → SiteKind) (s : S)
    (hs : κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk) :
    TangleSpace k κ →ₗ[k] TangleSpace k κ :=
  lift (fun D => if D.numLegs s = 0 then of k κ D else 0)
    (fun D E h => by
      rw [numLegs_eq_of_iso h s]
      split_ifs
      · exact of_iso h
      · rfl)
    (fun D v i j hij => by
      have h : (D.swapSlots v i j).numLegs s = D.numLegs s := rfl
      rw [h]
      split_ifs
      · exact of_swapSlots D v hij
      · exact neg_zero.symm)
    (fun D v w hD hvw => by
      have h1 : (D.ihxSwap v w 1 hD (by decide)).numLegs s = D.numLegs s := rfl
      have h2 : (D.ihxSwap v w 2 hD (by decide)).numLegs s = D.numLegs s := rfl
      rw [h1, h2]
      split_ifs
      · exact of_ihx D hD hvw
      · exact (add_zero 0).symm)
    (fun D t l₁ l₂ p q hpq ht hl => by
      have hts : t ≠ s := by
        rintro rfl
        rcases hs with hs | hs <;> rcases ht with ht | ht <;> rw [hs] at ht <;> cases ht
      have hq : q ∉ D.legs s := fun h =>
        D.legs_disjoint t s hts (by rw [hl]; simp) h
      have h1 : (D.fuse p q hpq).numLegs s = D.numLegs s :=
        TangleDiagram.numLegs_fuse_of_notMem D p q hpq s hq
      have h2 : (D.permLegs (Equiv.swap p q)).numLegs s = D.numLegs s :=
        List.length_map _
      rw [h1, h2]
      split_ifs
      · exact of_stu D hpq ht hl
      · exact (sub_zero 0).symm)
    (fun D t ℓ ht hℓ => by
      by_cases hts : t = s
      · subst hts
        refine Finset.sum_eq_zero fun v _ => ?_
        split_ifs with hv h0
        · exact absurd h0 (numLegs_fuse_ne_zero D v.2 hv)
        · rfl
        · rfl
      · have hq : ℓ ∉ D.legs s := fun h => D.legs_disjoint t s hts hℓ h
        have h1 : ∀ v : {v : D.L // v ≠ ℓ},
            (D.fuse v.1 ℓ v.2).numLegs s = D.numLegs s := fun v =>
          TangleDiagram.numLegs_fuse_of_notMem D v.1 ℓ v.2 s hq
        by_cases h0 : D.numLegs s = 0
        · refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_) (of_link D ht hℓ)
          rw [h1 v, if_pos h0]
        · refine Finset.sum_eq_zero fun v _ => ?_
          rw [h1 v, if_neg h0, ite_self])

/-- The projection onto the diagrams without legs at `s` keeps the class of a diagram without
legs at `s` and sends the class of a diagram with a leg at `s` to zero. -/
@[simp]
theorem legFree_of (κ : S → SiteKind) (s : S)
    (hs : κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk) (D : TangleDiagram S) :
    legFree (k := k) κ s hs (of k κ D) = if D.numLegs s = 0 then of k κ D else 0 :=
  lift_of _ _ _ _ _ _ D

/-- The projection onto the diagrams without legs at `s`, from the space in which the colour
`s` carries link relations back to the space in which it is a plain colour: the class of a
diagram without legs at `s` goes to its class, the class of a diagram with a leg at `s` to
zero. It is well defined because every term of a link relator at `s` has a leg at `s`. -/
def unlinkLegFree (κ κ' : S → SiteKind) (s : S) (hs : κ s = SiteKind.asterisk)
    (hs' : κ' s = SiteKind.circledAsterisk) (hκ : ∀ t, t ≠ s → κ' t = κ t) :
    TangleSpace k κ' →ₗ[k] TangleSpace k κ :=
  lift (fun D => if D.numLegs s = 0 then of k κ D else 0)
    (fun D E h => by
      rw [numLegs_eq_of_iso h s]
      split_ifs
      · refine of_iso ?_
        obtain ⟨f, g, hg, hl⟩ := h
        refine ⟨f, g, hg, fun t => ?_⟩
        by_cases hts : t = s
        · subst hts
          have := hl t
          rw [hs'] at this
          rw [hs]
          exact this
        · rw [← hκ t hts]
          exact hl t
      · rfl)
    (fun D v i j hij => by
      have h : (D.swapSlots v i j).numLegs s = D.numLegs s := rfl
      rw [h]
      split_ifs
      · exact of_swapSlots D v hij
      · exact neg_zero.symm)
    (fun D v w hD hvw => by
      have h1 : (D.ihxSwap v w 1 hD (by decide)).numLegs s = D.numLegs s := rfl
      have h2 : (D.ihxSwap v w 2 hD (by decide)).numLegs s = D.numLegs s := rfl
      rw [h1, h2]
      split_ifs
      · exact of_ihx D hD hvw
      · exact (add_zero 0).symm)
    (fun D t l₁ l₂ p q hpq ht hl => by
      have hts : t ≠ s := by
        rintro rfl
        rcases ht with ht | ht <;> rw [hs'] at ht <;> cases ht
      have hq : q ∉ D.legs s := fun h =>
        D.legs_disjoint t s hts (by rw [hl]; simp) h
      have h1 : (D.fuse p q hpq).numLegs s = D.numLegs s :=
        TangleDiagram.numLegs_fuse_of_notMem D p q hpq s hq
      have h2 : (D.permLegs (Equiv.swap p q)).numLegs s = D.numLegs s :=
        List.length_map _
      rw [h1, h2]
      split_ifs
      · exact of_stu D hpq (by rw [← hκ t hts]; exact ht) hl
      · exact (sub_zero 0).symm)
    (fun D t ℓ ht hℓ => by
      by_cases hts : t = s
      · subst hts
        refine Finset.sum_eq_zero fun v _ => ?_
        split_ifs with hv h0
        · exact absurd h0 (numLegs_fuse_ne_zero D v.2 hv)
        · rfl
        · rfl
      · have hq : ℓ ∉ D.legs s := fun h => D.legs_disjoint t s hts hℓ h
        have h1 : ∀ v : {v : D.L // v ≠ ℓ},
            (D.fuse v.1 ℓ v.2).numLegs s = D.numLegs s := fun v =>
          TangleDiagram.numLegs_fuse_of_notMem D v.1 ℓ v.2 s hq
        by_cases h0 : D.numLegs s = 0
        · refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_)
            (of_link D (by rw [← hκ t hts]; exact ht) hℓ)
          rw [h1 v, if_pos h0]
        · refine Finset.sum_eq_zero fun v _ => ?_
          rw [h1 v, if_neg h0, ite_self])

/-- The projection back to the space in which `s` is a plain colour sends the class of a
diagram without legs at `s` to the class of the same diagram, and the class of a diagram with a
leg at `s` to zero. -/
@[simp]
theorem unlinkLegFree_of (κ κ' : S → SiteKind) (s : S) (hs : κ s = SiteKind.asterisk)
    (hs' : κ' s = SiteKind.circledAsterisk) (hκ : ∀ t, t ≠ s → κ' t = κ t)
    (D : TangleDiagram S) :
    unlinkLegFree (k := k) κ κ' s hs hs' hκ (of k κ' D)
      = if D.numLegs s = 0 then of k κ D else 0 :=
  lift_of _ _ _ _ _ _ D

/-- The projection onto the diagrams without legs at a plain colour `s` factors through the
space in which `s` carries link relations. -/
theorem unlinkLegFree_comp_toLinked (κ κ' : S → SiteKind) (s : S) (hs : κ s = SiteKind.asterisk)
    (hs' : κ' s = SiteKind.circledAsterisk) (hκ : ∀ t, t ≠ s → κ' t = κ t)
    (h : ∀ t, κ' t = κ t ∨ (κ t = SiteKind.asterisk ∧ κ' t = SiteKind.circledAsterisk)) :
    unlinkLegFree (k := k) κ κ' s hs hs' hκ ∘ₗ toLinked κ κ' h = legFree κ s (Or.inl hs) :=
  hom_ext fun D => by
    rw [LinearMap.comp_apply, toLinked_of, unlinkLegFree_of, legFree_of]

variable [Invertible (2 : k)]

/-- The diagrammatic differential operators commute with the maps that impose link relations
at plain colours. -/
theorem toLinked_diffOp (κ κ' : S → SiteKind)
    (h : ∀ t, κ' t = κ t ∨ (κ t = SiteKind.asterisk ∧ κ' t = SiteKind.circledAsterisk)) (s : S)
    (hs : κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk)
    (hs' : κ' s = SiteKind.asterisk ∨ κ' s = SiteKind.circledAsterisk) (c : OpenSpace k)
    (x : TangleSpace k κ) :
    toLinked κ κ' h (diffOp k s hs c x) = diffOp k s hs' c (toLinked κ κ' h x) := by
  induction c using induction_on with
  | h0 => simp
  | hof C =>
    induction x using induction_on with
    | h0 => simp
    | hof D =>
      rw [diffOp_of_of, toLinked_of, diffOp_of_of, TangleDiagram.map_diffOp]
      unfold TangleDiagram.diffOp
      refine Finset.sum_congr rfl fun φ _ => ?_
      by_cases hφ : (∀ l, φ l ∈ D.legs s) ∧ C.GlueAdmissible D φ
      · rw [dif_pos hφ, dif_pos hφ, toLinked_of]
      · rw [dif_neg hφ, dif_neg hφ]
    | hadd x y hx hy => simp [hx, hy]
    | hsmul r x hx => simp [hx]
  | hadd a b ha hb => simp [ha, hb]
  | hsmul r a ha => simp [ha]

/-- The link relator of a leg `ℓ` of a diagram `D` at a site `s`: the sum, over the legs `v` of
`D` at `s` other than `ℓ`, of the classes of the diagrams in which `ℓ` is attached to the edge
at `v`. -/
def linkRelator (κ : S → SiteKind) (s : S) (D : TangleDiagram S) (ℓ : D.L) : TangleSpace k κ :=
  ∑ v : {v : D.L // v ≠ ℓ}, if v.1 ∈ D.legs s then of k κ (D.fuse v.1 ℓ v.2) else 0

/-- Integration by parts: the operator `∂_c` at a plain colour `s`, followed by the projection
onto the diagrams without legs at `s`, kills the link relator at `s` of every free leg. -/
theorem legFree_diffOp_linkRelator [DecidableEq S] (κ : S → SiteKind) (s : S)
    (hs : κ s = SiteKind.asterisk) (c : OpenSpace k) (D : TangleDiagram S) {t : S} {ℓ : D.L}
    (ht : κ t = SiteKind.asterisk ∨ κ t = SiteKind.circledAsterisk) (hℓ : ℓ ∈ D.legs t) :
    legFree κ s (Or.inl hs) (diffOp k s (Or.inl hs) c (linkRelator κ s D ℓ)) = 0 := by
  set κ' : S → SiteKind := Function.update κ s SiteKind.circledAsterisk with hκ'
  have hs' : κ' s = SiteKind.circledAsterisk := Function.update_self _ _ _
  have hκ : ∀ u, u ≠ s → κ' u = κ u := fun u hu => Function.update_of_ne hu _ _
  have h : ∀ u, κ' u = κ u ∨ (κ u = SiteKind.asterisk ∧ κ' u = SiteKind.circledAsterisk) := by
    intro u
    by_cases hu : u = s
    · subst hu
      exact Or.inr ⟨hs, hs'⟩
    · exact Or.inl (hκ u hu)
  have ht' : κ' t = SiteKind.asterisk ∨ κ' t = SiteKind.circledAsterisk := by
    rcases h t with h1 | ⟨-, h2⟩
    · rw [h1]
      exact ht
    · exact Or.inr h2
  have hrel : toLinked (k := k) κ κ' h (linkRelator κ s D ℓ) = 0 := by
    unfold linkRelator
    rw [map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_) (of_link_of_mem D hs' ht' hℓ)
    split_ifs
    · exact toLinked_of κ κ' h _
    · exact map_zero _
  rw [← unlinkLegFree_comp_toLinked κ κ' s hs hs' hκ h, LinearMap.comp_apply,
    toLinked_diffOp κ κ' h s (Or.inl hs) (Or.inr hs'), hrel, map_zero, map_zero]

end TangleSpace

end Jacobi

end
