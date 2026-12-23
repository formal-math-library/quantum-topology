import Canon.Lemmas.Jacobi.Wheeling.StackAlgebra
import Canon.Jacobi.StrandAlgebra
import Canon.Lemmas.Jacobi.Join
import Canon.Lemmas.Jacobi.Product
import Canon.Lemmas.Jacobi.DiffOpLink

/-!
# Diagrams on one strand among diagrams on several sites

A Jacobi diagram on one strand is a diagram on the sites `S` with all its legs on a strand `z`
of the skeleton. This gives a linear map from the space of diagrams on one strand to the space
of diagrams on the sites `S`; it has a left inverse, which keeps the diagrams all of whose legs
lie on `z` and sends the other diagrams to zero, so it is injective; and it carries the stacking
product to the stacking product.

## Main definitions

* `Jacobi.TangleSpace.placeAt κ z hz`: diagrams on one strand as diagrams on the sites `S`.
* `Jacobi.TangleSpace.strandPart κ z hz`: the left inverse.
-/

noncomputable section

namespace Jacobi

variable {S : Type} [DecidableEq S]

/-- The pieces of the sites `S` when the one strand is the site `z`: the site `z` is the
strand, and the other sites have no piece. -/
def strandPieces (z : S) : S → List Unit := fun s => if s = z then [()] else []

/-- The strand is cut into the site `z` alone. -/
theorem isCutting_strandPieces (z : S) : IsCutting (strandPieces z) := by
  refine ⟨fun s => ?_, fun s s' h => ?_, fun t => ⟨z, ?_⟩⟩
  · unfold strandPieces
    split_ifs
    · exact List.nodup_singleton ()
    · exact List.nodup_nil
  · unfold strandPieces
    intro a ha ha'
    split_ifs at ha ha' with h1 h2
    · exact h (h1.trans h2.symm)
    · exact List.not_mem_nil ha'
    · exact List.not_mem_nil ha
    · exact List.not_mem_nil ha
  · unfold strandPieces
    rw [if_pos rfl]
    exact List.mem_singleton.mpr (Subsingleton.elim t ())

namespace TangleDiagram

/-- A diagram on one strand, as a diagram on the sites `S` with all its legs at the site `z`,
in their order. -/
def placeAt (z : S) (D : TangleDiagram Unit) : TangleDiagram S :=
  D.join (strandPieces z) (isCutting_strandPieces z)

/-- The legs of the placed diagram at the site `z` are the legs of the diagram. -/
theorem placeAt_legs_self (z : S) (D : TangleDiagram Unit) : (D.placeAt z).legs z = D.legs () := by
  change (strandPieces z z).flatMap D.legs = D.legs ()
  unfold strandPieces
  rw [if_pos rfl, List.flatMap_singleton]

/-- The placed diagram has no legs at the other sites. -/
theorem placeAt_legs_of_ne (z : S) (D : TangleDiagram Unit) {s : S} (h : s ≠ z) :
    (D.placeAt z).legs s = [] := by
  change (strandPieces z s).flatMap D.legs = []
  unfold strandPieces
  rw [if_neg h, List.flatMap_nil]

omit [DecidableEq S] in
/-- A diagram on the sites `S` all of whose legs lie at the site `z`, as a diagram on one
strand. -/
def strandAt (D : TangleDiagram S) (z : S) (h : ∀ l, l ∈ D.legs z) : TangleDiagram Unit where
  V := D.V
  L := D.L
  graph := D.graph
  legs _ := D.legs z
  legs_nodup _ := D.legs_nodup z
  legs_disjoint s t hst := absurd (Subsingleton.elim s t) hst
  legs_cover l := ⟨(), h l⟩
  linked_leg := D.linked_leg

/-- Identified diagrams on one strand stay identified when they are placed at a strand. -/
theorem Iso.placeAt {κ : S → SiteKind} (z : S) (hz : κ z = SiteKind.interval)
    {D E : TangleDiagram Unit} (h : Iso (fun _ : Unit => SiteKind.interval) D E) :
    Iso κ (D.placeAt z) (E.placeAt z) := by
  obtain ⟨f, g, hg, hl⟩ := h
  refine ⟨f, g, hg, fun s => ?_⟩
  by_cases hs : s = z
  · subst hs
    rw [placeAt_legs_self, placeAt_legs_self, hz]
    exact hl ()
  · rw [placeAt_legs_of_ne z D hs, placeAt_legs_of_ne z E hs]
    exact SiteKind.SameLegs.of_eq _ rfl

/-- Placing a stacked diagram at a strand is stacking the placed diagrams. -/
theorem placeAt_stack (z : S) (D E : TangleDiagram Unit) :
    (D.stack E).placeAt z = (D.placeAt z).stack (E.placeAt z) := by
  refine mk_legs_congr _ (funext fun s => ?_) ..
  change ((strandPieces z s).flatMap fun t => (D.legs t).map Sum.inl ++ (E.legs t).map Sum.inr) =
    ((D.placeAt z).legs s).map Sum.inl ++ ((E.placeAt z).legs s).map Sum.inr
  by_cases hs : s = z
  · subst hs
    rw [placeAt_legs_self, placeAt_legs_self]
    unfold strandPieces
    rw [if_pos rfl, List.flatMap_singleton]
    rfl
  · rw [placeAt_legs_of_ne z D hs, placeAt_legs_of_ne z E hs]
    unfold strandPieces
    rw [if_neg hs]
    rfl

/-- A diagram placed at a strand and read again as a diagram on one strand is the diagram. -/
theorem strandAt_placeAt (z : S) (D : TangleDiagram Unit) (h : ∀ l, l ∈ (D.placeAt z).legs z) :
    (D.placeAt z).strandAt z h = D := by
  obtain ⟨V, L, G, legs, h1, h2, h3, h4⟩ := D
  refine mk_legs_congr _ (funext fun u => ?_) ..
  cases u
  exact placeAt_legs_self z _

end TangleDiagram

namespace TangleSpace

open TangleDiagram

variable (k : Type*) [CommRing k] (κ : S → SiteKind) (z : S) (hz : κ z = SiteKind.interval)

/-- Diagrams on one strand as diagrams on the sites `S`, with all their legs on the strand `z`
of the skeleton: the class of a diagram goes to the class of the same diagram, placed at `z`. -/
def placeAt : TangleSpace k (fun _ : Unit => SiteKind.interval) →ₗ[k] TangleSpace k κ :=
  lift (fun D => of k κ (D.placeAt z))
    (fun _ _ h => of_iso (h.placeAt z hz))
    (fun D v _ _ hij => of_join_swapSlots D (isCutting_strandPieces z) v hij)
    (fun D _ _ hD hvw => of_join_ihx D (isCutting_strandPieces z) hD hvw)
    (fun D t l₁ l₂ p q hpq _ hl => by
      change of k κ ((D.fuse p q hpq).join _ _) = of k κ (D.join _ _) -
        of k κ ((D.permLegs (Equiv.swap p q)).join _ _)
      rw [join_fuse, join_permLegs]
      refine of_stu _ hpq (s := z) (Or.inl hz) (l₁ := l₁) (l₂ := l₂) ?_
      cases t
      exact (placeAt_legs_self z D).trans hl)
    (fun _ _ _ ht _ => absurd ht (by simp))

/-- The class of a diagram on one strand goes to the class of the diagram placed at `z`. -/
@[simp]
theorem placeAt_of (D : TangleDiagram Unit) :
    placeAt k κ z hz (of k _ D) = of k κ (D.placeAt z) :=
  lift_of _ _ _ _ _ _ D

/-- The class, in the space of diagrams on one strand, of a diagram all of whose legs lie at the
site `z`; zero for the other diagrams. -/
def strandClass (D : TangleDiagram S) : TangleSpace k (fun _ : Unit => SiteKind.interval) :=
  if h : ∀ l, l ∈ D.legs z then of k _ (D.strandAt z h) else 0

omit [DecidableEq S] in
/-- The class of a diagram all of whose legs lie at `z`. -/
theorem strandClass_of_forall {D : TangleDiagram S} (h : ∀ l, l ∈ D.legs z) :
    strandClass k z D = of k _ (D.strandAt z h) :=
  dif_pos h

omit [DecidableEq S] in
/-- A diagram with a leg away from `z` has class zero. -/
theorem strandClass_of_not {D : TangleDiagram S} (h : ¬ ∀ l, l ∈ D.legs z) :
    strandClass k z D = 0 :=
  dif_neg h

/-- The left inverse of `Jacobi.TangleSpace.placeAt`: the class of a diagram all of whose legs
lie on the strand `z` goes to the class of that diagram on one strand, and the class of any
other diagram goes to zero. -/
def strandPart : TangleSpace k κ →ₗ[k] TangleSpace k (fun _ : Unit => SiteKind.interval) :=
  lift (strandClass k z)
    (fun D E h => by
      obtain ⟨f, g, hg, hl⟩ := id h
      have hmem : ∀ l, g l ∈ E.legs z ↔ l ∈ D.legs z := fun l => by
        rw [(SiteKind.SameLegs.perm (hl z)).mem_iff, List.mem_map_of_injective g.injective]
      by_cases hD : ∀ l, l ∈ D.legs z
      · have hE : ∀ l, l ∈ E.legs z := fun l => by
          have h1 := (hmem (g.symm l)).mpr (hD _)
          rwa [g.apply_symm_apply] at h1
        rw [strandClass_of_forall k z hD, strandClass_of_forall k z hE]
        refine of_iso ⟨f, g, hg, fun _ => ?_⟩
        have h1 := hl z
        rw [hz] at h1
        exact h1
      · have hE : ¬ ∀ l, l ∈ E.legs z := fun hE => hD fun l => (hmem l).mp (hE _)
        rw [strandClass_of_not k z hD, strandClass_of_not k z hE])
    (fun D v i j hij => by
      by_cases hD : ∀ l, l ∈ D.legs z
      · rw [strandClass_of_forall k z hD,
          strandClass_of_forall k z (D := D.swapSlots v i j) hD]
        exact of_swapSlots (D.strandAt z hD) v hij
      · rw [strandClass_of_not k z hD, strandClass_of_not k z (D := D.swapSlots v i j) hD,
          neg_zero])
    (fun D v w hvw0 hvw => by
      by_cases hD : ∀ l, l ∈ D.legs z
      · rw [strandClass_of_forall k z hD,
          strandClass_of_forall k z (D := D.ihxSwap v w 1 hvw0 (by decide)) hD,
          strandClass_of_forall k z (D := D.ihxSwap v w 2 hvw0 (by decide)) hD]
        exact of_ihx (D.strandAt z hD) hvw0 hvw
      · rw [strandClass_of_not k z hD,
          strandClass_of_not k z (D := D.ihxSwap v w 1 hvw0 (by decide)) hD,
          strandClass_of_not k z (D := D.ihxSwap v w 2 hvw0 (by decide)) hD, add_zero])
    (fun D t l₁ l₂ p q hpq ht hl => by
      have hp : p ∈ D.legs t := by rw [hl]; simp
      have hq : q ∈ D.legs t := by rw [hl]; simp
      by_cases hD : ∀ l, l ∈ D.legs z
      · have htz : t = z := by
          by_contra hne
          exact D.legs_disjoint t z hne hp (hD p)
        subst htz
        have hF : ∀ l, l ∈ (D.fuse p q hpq).legs t := fun l =>
          (mem_fuse_legs D hpq t l).mpr (hD l.1)
        have hP : ∀ l, l ∈ (D.permLegs (Equiv.swap p q)).legs t := fun l =>
          List.mem_map.mpr ⟨Equiv.swap p q l, hD _, Equiv.swap_apply_self p q l⟩
        rw [strandClass_of_forall k t hD, strandClass_of_forall k t hF,
          strandClass_of_forall k t hP]
        exact of_stu (D.strandAt t hD) hpq (s := ()) (Or.inl rfl) hl
      · have hF : ¬ ∀ l, l ∈ (D.fuse p q hpq).legs z := fun hF => hD fun l => by
          by_cases hlq : l = q
          · subst hlq
            have hpz := (mem_fuse_legs D hpq z ⟨p, hpq⟩).mp (hF ⟨p, hpq⟩)
            have htz : t = z := by
              by_contra hne
              exact D.legs_disjoint t z hne hp hpz
            exact htz ▸ hq
          · exact (mem_fuse_legs D hpq z ⟨l, hlq⟩).mp (hF ⟨l, hlq⟩)
        have hP : ¬ ∀ l, l ∈ (D.permLegs (Equiv.swap p q)).legs z := fun hP => hD fun l => by
          obtain ⟨l', hl', h⟩ := List.mem_map.mp (hP (Equiv.swap p q l))
          rwa [(Equiv.swap p q).injective h] at hl'
        rw [strandClass_of_not k z hD, strandClass_of_not k z hF, strandClass_of_not k z hP,
          sub_zero])
    (fun D s ℓ hs hℓ => by
      refine Finset.sum_eq_zero fun v _ => ?_
      split_ifs with hv
      · refine strandClass_of_not k z fun hF => ?_
        have h1 : (⟨v.1, v.2⟩ : {l : D.L // l ≠ ℓ}) ∈ (D.fuse v.1 ℓ v.2).legs s :=
          (mem_fuse_legs D v.2 s _).mpr hv
        have hsz : s ≠ z := by
          rintro rfl
          rw [hz] at hs
          cases hs
        exact (D.fuse v.1 ℓ v.2).legs_disjoint s z hsz h1 (hF ⟨v.1, v.2⟩)
      · rfl)

/-- The left inverse on the class of a diagram. -/
theorem strandPart_of (D : TangleDiagram S) :
    strandPart k κ z hz (of k κ D) = strandClass k z D :=
  lift_of _ _ _ _ _ _ D

/-- Placing the diagrams on one strand at the strand `z`, and then reading the diagrams with all
legs on `z` as diagrams on one strand, is the identity. -/
theorem strandPart_comp_placeAt : strandPart k κ z hz ∘ₗ placeAt k κ z hz = LinearMap.id :=
  hom_ext fun D => by
    have h : ∀ l, l ∈ (D.placeAt z).legs z := fun l => by
      rw [placeAt_legs_self]
      exact mem_legs_unit D l
    rw [LinearMap.comp_apply, placeAt_of, strandPart_of, LinearMap.id_apply,
      strandClass_of_forall k z h, strandAt_placeAt]

/-- Placing the diagrams on one strand at a strand of a skeleton is injective. -/
theorem placeAt_injective : Function.Injective (placeAt k κ z hz) :=
  Function.LeftInverse.injective (g := strandPart k κ z hz) fun a =>
    LinearMap.congr_fun (strandPart_comp_placeAt k κ z hz) a

variable [hκ : Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)]

/-- Placing at a strand carries the stacking product of the diagrams on one strand to the
stacking product. -/
theorem placeAt_mul (a b : TangleSpace k (fun _ : Unit => SiteKind.interval)) :
    placeAt k κ z hz (a * b) = placeAt k κ z hz a * placeAt k κ z hz b := by
  induction a using induction_on with
  | h0 => simp
  | hof D =>
    induction b using induction_on with
    | h0 => simp
    | hof E =>
      have h : (of k (fun _ : Unit => SiteKind.interval) D) * of k _ E = of k _ (D.stack E) :=
        stack_of_of k _ _ D E
      rw [h, placeAt_of, placeAt_of, placeAt_of, of_mul_of, placeAt_stack]
    | hadd b b' hb hb' => rw [mul_add, map_add, hb, hb', map_add, mul_add]
    | hsmul r b hb => rw [mul_smul_comm, map_smul, hb, map_smul, mul_smul_comm]
  | hadd a a' ha ha' => rw [add_mul, map_add, ha, ha', map_add, add_mul]
  | hsmul r a ha => rw [smul_mul_assoc, map_smul, ha, map_smul, smul_mul_assoc]

end TangleSpace

end Jacobi

end
