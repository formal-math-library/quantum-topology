import Canon.Lemmas.Jacobi.Wheeling.StackAlgebra
import Canon.Lemmas.Jacobi.Wheeling.LinkKernel
import Canon.Lemmas.Jacobi.ProductLaws
import Canon.Jacobi.Wheeling

/-!
# Diagrams on some of the sites

Let `e : T → S` be an injection of sets of sites, given with its partial inverse `r`. A diagram
on the sites `T` is a diagram on the sites `S`: the legs at the site `t` are placed at the site
`e t`, and the sites outside the range of `e` carry no legs. When each site `e t` has the kind of
`t`, this gives a linear map between the spaces of diagrams, which carries the stacking product
to the stacking product and commutes with the disjoint union with open diagrams, with the
diagrammatic differential operators and with the wheeling map.

## Main definitions

* `Jacobi.TangleDiagram.embedSites`: a diagram on the sites `T` as a diagram on the sites `S`.
* `Jacobi.TangleSpace.embedSites`: the linear map between the spaces of diagrams.
-/

noncomputable section

namespace Jacobi

open Function

namespace TangleDiagram

variable {S T : Type} {e : T → S} {r : S → Option T}

/-- A diagram on the sites `T` as a diagram on the sites `S`, along an injection `e : T → S` with
partial inverse `r`: the legs at the site `t` are placed at the site `e t`, in their order, and
the other sites carry no legs. -/
def embedSites (D : TangleDiagram T) (h : IsPartialInv e r) : TangleDiagram S where
  V := D.V
  L := D.L
  graph := D.graph
  legs := fun s => (r s).elim [] D.legs
  legs_nodup := fun s => by
    cases r s with
    | none => exact List.nodup_nil
    | some t => exact D.legs_nodup t
  legs_disjoint := fun s s' hss' => by
    cases hr : r s with
    | none => exact List.disjoint_nil_left _
    | some t =>
      cases hr' : r s' with
      | none => exact List.disjoint_nil_right _
      | some t' =>
        exact D.legs_disjoint t t' fun ett' =>
          hss' (by rw [← (h t s).mp hr, ← (h t' s').mp hr', ett'])
  legs_cover := fun l => by
    obtain ⟨t, ht⟩ := D.legs_cover l
    refine ⟨e t, ?_⟩
    rw [(h t (e t)).mpr rfl]
    exact ht
  linked_leg := D.linked_leg

/-- The legs of the embedded diagram at the site `e t` are the legs of the diagram at `t`. -/
theorem embedSites_legs_apply (D : TangleDiagram T) (h : IsPartialInv e r) (t : T) :
    (D.embedSites h).legs (e t) = D.legs t := by
  change (r (e t)).elim [] D.legs = D.legs t
  rw [(h t (e t)).mpr rfl]
  rfl

/-- The embedded diagram has no legs at the sites outside the range of the injection. -/
theorem embedSites_legs_of_eq_none (D : TangleDiagram T) (h : IsPartialInv e r) {s : S}
    (hs : r s = none) : (D.embedSites h).legs s = [] := by
  change (r s).elim [] D.legs = []
  rw [hs]
  rfl

/-- The number of legs of the embedded diagram at the site `e t`. -/
theorem embedSites_numLegs_apply (D : TangleDiagram T) (h : IsPartialInv e r) (t : T) :
    (D.embedSites h).numLegs (e t) = D.numLegs t :=
  congrArg List.length (D.embedSites_legs_apply h t)

/-- Identified diagrams stay identified on the larger set of sites, when each site `e t` has the
kind of `t`. -/
theorem Iso.embedSites {κT : T → SiteKind} {κ : S → SiteKind} (h : IsPartialInv e r)
    (hκ : ∀ t, κ (e t) = κT t) {D E : TangleDiagram T} (hDE : Iso κT D E) :
    Iso κ (D.embedSites h) (E.embedSites h) := by
  obtain ⟨f, g, hg, hl⟩ := hDE
  refine ⟨f, g, hg, fun s => ?_⟩
  cases hr : r s with
  | none =>
    rw [embedSites_legs_of_eq_none D h hr, embedSites_legs_of_eq_none E h hr]
    exact SiteKind.SameLegs.of_eq _ rfl
  | some t =>
    obtain rfl := (h t s).mp hr
    rw [embedSites_legs_apply, embedSites_legs_apply, hκ]
    exact hl t

/-- Merging two legs commutes with the passage to the larger set of sites. -/
theorem iso_embedSites_fuse (κ : S → SiteKind) (D : TangleDiagram T) (h : IsPartialInv e r)
    {p q : D.L} (hpq : p ≠ q) :
    Iso κ ((D.embedSites h).fuse p q hpq) ((D.fuse p q hpq).embedSites h) :=
  Iso.of_same (V := Option D.V) (L := {l : D.L // l ≠ q}) rfl
    (fun s => by
      change (r s).elim [] (D.fuse p q hpq).legs = _
      change _ = ((r s).elim [] D.legs).filterMap _
      cases r s <;> rfl) ..

/-- Renaming the legs commutes with the passage to the larger set of sites. -/
theorem iso_embedSites_permLegs (κ : S → SiteKind) (D : TangleDiagram T) (h : IsPartialInv e r)
    (σ : Equiv.Perm D.L) :
    Iso κ ((D.embedSites h).permLegs σ) ((D.permLegs σ).embedSites h) :=
  Iso.of_same rfl
    (fun s => by
      change (r s).elim [] (D.permLegs σ).legs = ((r s).elim [] D.legs).map σ
      cases r s <;> rfl) ..

/-- Stacking commutes with the passage to the larger set of sites. -/
theorem iso_embedSites_stack (κ : S → SiteKind) (D E : TangleDiagram T) (h : IsPartialInv e r) :
    Iso κ ((D.embedSites h).stack (E.embedSites h)) ((D.stack E).embedSites h) :=
  Iso.of_same (V := D.V ⊕ E.V) (L := D.L ⊕ E.L) rfl
    (fun s => by
      change ((r s).elim [] (D.stack E).legs : List (D.L ⊕ E.L)) =
        ((r s).elim [] D.legs).map (@Sum.inl D.L E.L) ++
          ((r s).elim [] E.legs).map (@Sum.inr D.L E.L)
      cases r s <;> rfl) ..

/-- The empty diagram on the larger set of sites. -/
theorem iso_embedSites_empty (κ : S → SiteKind) (h : IsPartialInv e r) :
    Iso κ (empty S) ((empty T).embedSites h) :=
  Iso.of_same (V := Empty) (L := Empty) rfl
    (fun s => by
      change (r s).elim [] (empty T).legs = []
      cases r s <;> rfl) ..

/-- The disjoint union with an open diagram commutes with the passage to the larger set of
sites. -/
theorem iso_embedSites_unionAt [DecidableEq S] [DecidableEq T] (κ : S → SiteKind)
    (h : IsPartialInv e r) (t : T) (C : TangleDiagram Unit) (D : TangleDiagram T) :
    Iso κ (unionAt (e t) C (D.embedSites h)) ((unionAt t C D).embedSites h) :=
  Iso.of_same (V := C.V ⊕ D.V) (L := C.L ⊕ D.L) rfl
    (fun s => by
      change ((r s).elim [] (unionAt t C D).legs : List (C.L ⊕ D.L)) =
        (if s = e t then (C.legs ()).map (@Sum.inl C.L D.L) else []) ++
          ((r s).elim [] D.legs).map (@Sum.inr C.L D.L)
      cases hr : r s with
      | none =>
        have hs : s ≠ e t := fun hs => by
          rw [hs, (h t (e t)).mpr rfl] at hr
          cases hr
        rw [if_neg hs]
        rfl
      | some t' =>
        obtain rfl := (h t' s).mp hr
        by_cases ht : t' = t
        · subst ht
          rw [if_pos rfl]
          change ((if t' = t' then (C.legs ()).map (@Sum.inl C.L D.L) else []) ++
            (D.legs t').map (@Sum.inr C.L D.L)) = _
          rw [if_pos rfl]
          rfl
        · have hne : e t' ≠ e t := fun he => ht (by
            have := (h t (e t')).mpr he.symm
            rw [(h t' (e t')).mpr rfl] at this
            exact Option.some.inj this)
          rw [if_neg hne]
          change ((if t' = t then (C.legs ()).map (@Sum.inl C.L D.L) else []) ++
            (D.legs t').map (@Sum.inr C.L D.L)) = _
          rw [if_neg ht]
          rfl) ..

/-- Gluing an open diagram into a diagram commutes with the passage to the larger set of
sites. -/
theorem iso_embedSites_glueInto (κ : S → SiteKind) (h : IsPartialInv e r)
    (C : TangleDiagram Unit) (D : TangleDiagram T) (φ : C.L ↪ D.L)
    (hφ : C.GlueAdmissible D φ) (hφ' : C.GlueAdmissible (D.embedSites h) φ) :
    Iso κ (C.glueInto (D.embedSites h) φ hφ') ((C.glueInto D φ hφ).embedSites h) :=
  Iso.of_same (V := C.V ⊕ D.V) (L := {x : C.L ⊕ D.L // Diagram.matching φ x = x}) rfl
    (fun s => by
      change (r s).elim [] (C.glueInto D φ hφ).legs = ((r s).elim [] D.legs).filterMap _
      cases r s <;> rfl) ..

end TangleDiagram

namespace TangleSpace

open TangleDiagram

variable (k : Type*) [CommRing k] {S T : Type} (κT : T → SiteKind) (κ : S → SiteKind)
  {e : T → S} {r : S → Option T} (h : IsPartialInv e r) (hκ : ∀ t, κ (e t) = κT t)

/-- The space of diagrams on the sites `T` in the space of diagrams on the sites `S`, along an
injection `e : T → S` with partial inverse `r` such that each site `e t` has the kind of `t`:
the class of a diagram goes to the class of the same diagram with its legs at the sites `e t`. -/
def embedSites : TangleSpace k κT →ₗ[k] TangleSpace k κ :=
  lift (fun D => of k κ (D.embedSites h))
    (fun _ _ hDE => of_iso (hDE.embedSites h hκ))
    (fun D v _ _ hij => of_swapSlots (D.embedSites h) v hij)
    (fun D _ _ hD hvw => of_ihx (D.embedSites h) hD hvw)
    (fun D t l₁ l₂ p q hpq ht hl => by
      rw [of_iso (iso_embedSites_fuse κ D h hpq),
        of_iso (iso_embedSites_permLegs κ D h (Equiv.swap p q))]
      exact of_stu (D.embedSites h) hpq (s := e t) (by rw [hκ]; exact ht)
        ((D.embedSites_legs_apply h t).trans hl))
    (fun D s ℓ hs hℓ => by
      have hℓ' : ℓ ∈ (D.embedSites h).legs (e s) := by
        rw [embedSites_legs_apply]
        exact hℓ
      refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_)
        (of_link (k := k) (κ := κ) (D.embedSites h) (s := e s) (by rw [hκ]; exact hs) hℓ')
      have hmem : v.1 ∈ (D.embedSites h).legs (e s) ↔ v.1 ∈ D.legs s :=
        iff_of_eq (congrArg (v.1 ∈ ·) (embedSites_legs_apply D h s))
      by_cases hv : v.1 ∈ D.legs s
      · rw [if_pos hv]
        exact (of_iso (iso_embedSites_fuse κ D h v.2)).trans (if_pos (hmem.mpr hv)).symm
      · rw [if_neg hv]
        exact (if_neg fun hv' => hv (hmem.mp hv')).symm)

/-- The map of an embedding of the sites sends the class of a diagram to the class of the
same diagram read on the larger set of sites. -/
@[simp]
theorem embedSites_of (D : TangleDiagram T) :
    embedSites k κT κ h hκ (of k κT D) = of k κ (D.embedSites h) :=
  lift_of _ _ _ _ _ _ D

section algebra

variable [hκT : Fact (∀ t, κT t = SiteKind.interval ∨ κT t = SiteKind.asterisk)]
  [hκS : Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)]

/-- The passage to the larger set of sites carries the stacking product to the stacking
product. -/
theorem embedSites_mul (x y : TangleSpace k κT) :
    embedSites k κT κ h hκ (x * y) = embedSites k κT κ h hκ x * embedSites k κT κ h hκ y := by
  induction x using induction_on with
  | h0 => simp
  | hof D =>
    induction y using induction_on with
    | h0 => simp
    | hof E =>
      rw [of_mul_of, embedSites_of, embedSites_of, embedSites_of, of_mul_of]
      exact of_iso (iso_embedSites_stack κ D E h)
    | hadd y y' hy hy' => rw [mul_add, map_add, map_add, mul_add, hy, hy']
    | hsmul a y hy => rw [mul_smul_comm, map_smul, map_smul, mul_smul_comm, hy]
  | hadd x x' hx hx' => rw [add_mul, map_add, map_add, add_mul, hx, hx']
  | hsmul a x hx => rw [smul_mul_assoc, map_smul, map_smul, smul_mul_assoc, hx]

end algebra

/-- The projection onto the diagrams without legs at a free colour outside the range of the
injection fixes the diagrams on the sites `T`. -/
theorem legFree_embedSites_of_eq_none {s : S}
    (hs : κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk) (hr : r s = none)
    (x : TangleSpace k κT) :
    legFree κ s hs (embedSites k κT κ h hκ x) = embedSites k κT κ h hκ x := by
  induction x using induction_on with
  | h0 => simp
  | hof D =>
    rw [embedSites_of, legFree_of]
    refine if_pos ?_
    rw [TangleDiagram.numLegs, embedSites_legs_of_eq_none D h hr]
    rfl
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hsmul a x hx => simp only [map_smul, hx]

section union

variable [DecidableEq S] [DecidableEq T] [Invertible (2 : k)]

/-- The disjoint union with an open diagram at a free colour commutes with the passage to the
larger set of sites. -/
theorem embedSites_union (t : T)
    (ht : κT t = SiteKind.asterisk ∨ κT t = SiteKind.circledAsterisk)
    (ht' : κ (e t) = SiteKind.asterisk ∨ κ (e t) = SiteKind.circledAsterisk)
    (b : OpenSpace k) (x : TangleSpace k κT) :
    embedSites k κT κ h hκ (union k κT t ht b x) =
      union k κ (e t) ht' b (embedSites k κT κ h hκ x) := by
  induction b using induction_on with
  | h0 => simp
  | hof C =>
    induction x using induction_on with
    | h0 => simp
    | hof D =>
      rw [union_of_of, embedSites_of, embedSites_of, union_of_of]
      exact of_iso (iso_embedSites_unionAt κ h t C D)
    | hadd x y hx hy => simp only [map_add, hx, hy]
    | hsmul a x hx => simp only [map_smul, hx]
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | hsmul a b hb => simp only [map_smul, LinearMap.smul_apply, hb]

end union

/-- Gluing an open diagram in all ways at a site commutes with the passage to the larger set
of sites. -/
theorem embedSites_diffOp_of (t : T) (C : TangleDiagram Unit) (D : TangleDiagram T) :
    embedSites k κT κ h hκ (C.diffOp k κT t D) = C.diffOp k κ (e t) (D.embedSites h) := by
  classical
  unfold TangleDiagram.diffOp
  rw [map_sum]
  refine Finset.sum_congr rfl fun φ _ => ?_
  have hmem : (∀ l, φ l ∈ (D.embedSites h).legs (e t)) ↔ ∀ l, φ l ∈ D.legs t :=
    iff_of_eq (congrArg (fun L : List D.L => ∀ l, φ l ∈ L) (embedSites_legs_apply D h t))
  have hadm : C.GlueAdmissible (D.embedSites h) φ ↔ C.GlueAdmissible D φ := Iff.rfl
  by_cases hc : (∀ l, φ l ∈ D.legs t) ∧ C.GlueAdmissible D φ
  · rw [dif_pos hc, dif_pos ⟨hmem.mpr hc.1, hadm.mpr hc.2⟩, embedSites_of]
    exact of_iso (iso_embedSites_glueInto κ h C D φ hc.2 (hadm.mpr hc.2))
  · rw [dif_neg hc, dif_neg (fun hc' => hc ⟨hmem.mp hc'.1, hadm.mp hc'.2⟩)]
    exact map_zero _

section diffOp

variable [Invertible (2 : k)]

/-- The diagrammatic differential operators at a free colour commute with the passage to the
larger set of sites. -/
theorem embedSites_diffOp (t : T)
    (ht : κT t = SiteKind.asterisk ∨ κT t = SiteKind.circledAsterisk)
    (ht' : κ (e t) = SiteKind.asterisk ∨ κ (e t) = SiteKind.circledAsterisk)
    (c : OpenSpace k) (x : TangleSpace k κT) :
    embedSites k κT κ h hκ (diffOp k t ht c x) =
      diffOp k (e t) ht' c (embedSites k κT κ h hκ x) := by
  induction c using induction_on with
  | h0 => simp
  | hof C =>
    induction x using induction_on with
    | h0 => simp
    | hof D => rw [diffOp_of_of, embedSites_of, diffOp_of_of, embedSites_diffOp_of]
    | hadd x y hx hy => simp only [map_add, hx, hy]
    | hsmul a x hx => simp only [map_smul, hx]
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | hsmul a b hb => simp only [map_smul, LinearMap.smul_apply, hb]

end diffOp

end TangleSpace

open TangleSpace in
/-- The wheeling map at a free colour commutes with the passage to a larger set of sites. -/
theorem TangleSpace.embedSites_wheelingMap {k : Type*} [Field k] [CharZero k] {S T : Type}
    (κT : T → SiteKind) (κ : S → SiteKind) {e : T → S} {r : S → Option T}
    (h : IsPartialInv e r) (hκ : ∀ t, κ (e t) = κT t) (t : T)
    (ht : κT t = SiteKind.asterisk ∨ κT t = SiteKind.circledAsterisk)
    (ht' : κ (e t) = SiteKind.asterisk ∨ κ (e t) = SiteKind.circledAsterisk)
    (x : TangleSpace k κT) :
    embedSites k κT κ h hκ (wheelingMap k t ht x) =
      wheelingMap k (e t) ht' (embedSites k κT κ h hκ x) := by
  induction x using induction_on with
  | h0 => simp
  | hof D =>
    have h1 : wheelingMap k t ht (of k κT D) = wheelsOperator k t ht (D.numLegs t) (of k κT D) :=
      lift_of _ _ _ _ _ _ D
    have h2 : wheelingMap k (e t) ht' (of k κ (D.embedSites h)) =
        wheelsOperator k (e t) ht' ((D.embedSites h).numLegs (e t)) (of k κ (D.embedSites h)) :=
      lift_of _ _ _ _ _ _ (D.embedSites h)
    rw [embedSites_of, h1, h2, TangleDiagram.embedSites_numLegs_apply]
    unfold wheelsOperator
    rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [embedSites_diffOp k κT κ h hκ t ht ht', embedSites_of]
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hsmul a x hx => simp only [map_smul, hx]

end Jacobi

end
