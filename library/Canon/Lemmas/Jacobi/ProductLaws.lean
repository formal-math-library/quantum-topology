import Canon.Jacobi.Product
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Laws of the products of Jacobi diagrams

The disjoint union of open diagrams and the connected sum of closed diagrams are associative and
commutative, the empty diagram is a unit, and degrees add. The same laws hold for the actions on
diagrams with several sites.
-/

noncomputable section

namespace Jacobi

namespace TangleDiagram

open Diagram

variable {S : Type}

/-- The number of vertices of a diagram, trivalent and univalent together, is even. -/
theorem two_dvd_card (D : TangleDiagram S) : 2 ∣ Fintype.card D.V + Fintype.card D.L := by
  have h := Equiv.Perm.two_dvd_card_support (σ := D.graph.pair)
    (by ext x; simp [sq])
  have hs : D.graph.pair.support = Finset.univ := by
    ext x
    simp [Equiv.Perm.mem_support, D.graph.pair_ne]
  rw [hs, Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
  omega

theorem degree_empty : (empty S).degree = 0 := by
  change (Fintype.card Empty + Fintype.card Empty) / 2 = 0
  simp

theorem SameLegs.append_comm {α : Type*} {c : SiteKind} (hc : c ≠ SiteKind.interval)
    (l l' : List α) : c.SameLegs (l ++ l') (l' ++ l) := by
  cases c
  · exact absurd rfl hc
  · exact List.isRotated_append
  · exact List.perm_append_comm
  · exact List.perm_append_comm

theorem SameLegs.congr {α : Type*} {c : SiteKind} {l₁ l₁' l₂ l₂' : List α} (h1 : l₁ = l₁')
    (h2 : l₂ = l₂') (h : c.SameLegs l₁' l₂') : c.SameLegs l₁ l₂ := by
  subst h1 h2
  exact h

theorem legs_emptySum {B : Type*} (c : Prop) [Decidable c] (l : List B) :
    ((if c then ([] : List Empty).map Sum.inl else []) ++ l.map Sum.inr).map
      (Equiv.emptySum Empty B) = l := by
  split_ifs <;> simp [Function.comp_def]

theorem legs_sumComm {A B : Type*} (P : List A) (Q : List B) :
    (P.map Sum.inl ++ Q.map Sum.inr).map (Equiv.sumComm A B)
      = P.map Sum.inr ++ Q.map Sum.inl := by
  simp [Function.comp_def]

theorem legs_sumAssoc {A B C : Type*} (c : Prop) [Decidable c] (P : List A) (Q : List B)
    (R : List (A ⊕ B)) (hR : R = P.map Sum.inl ++ Q.map Sum.inr) (l : List C) :
    (if c then P.map Sum.inl else []) ++
        ((if c then Q.map Sum.inl else []) ++ l.map Sum.inr).map Sum.inr
      = ((if c then R.map Sum.inl else []) ++ l.map Sum.inr).map (Equiv.sumAssoc A B C) := by
  subst hR
  split_ifs <;> simp [Function.comp_def]

variable [DecidableEq S] {κ : S → SiteKind} (s : S)

/-- Degrees add under the product. -/
theorem degree_unionAt (D : TangleDiagram Unit) (E : TangleDiagram S) :
    (unionAt s D E).degree = D.degree + E.degree := by
  have h1 := D.two_dvd_card
  have h2 := E.two_dvd_card
  change (Fintype.card (D.V ⊕ E.V) + Fintype.card (D.L ⊕ E.L)) / 2
    = (Fintype.card D.V + Fintype.card D.L) / 2 + (Fintype.card E.V + Fintype.card E.L) / 2
  rw [Fintype.card_sum, Fintype.card_sum]
  omega

/-- The product with the empty diagram is identified with the other factor. -/
theorem iso_empty_unionAt (E : TangleDiagram S) : Iso κ (unionAt s (empty Unit) E) E := by
  have key : ∀ z : HalfEdge E.V E.L,
      halfEdgeEquiv (Equiv.emptySum Empty E.V) (Equiv.emptySum Empty E.L)
        (sumEquiv Empty E.V Empty E.L (Sum.inr z)) = z := by
    rintro (⟨e, i⟩ | l) <;> rfl
  refine Iso.of_pair (Equiv.emptySum Empty E.V) (Equiv.emptySum Empty E.L) (fun x => ?_)
    (fun t => ?_)
  · obtain ⟨x, rfl⟩ := (sumEquiv Empty E.V Empty E.L).surjective x
    rcases x with y | w
    · rcases y with ⟨v, _⟩ | l
      · exact v.elim
      · exact l.elim
    · refine (congrArg _ (key w)).trans ?_
      refine Eq.trans ?_ (congrArg (halfEdgeEquiv (Equiv.emptySum Empty E.V)
        (Equiv.emptySum Empty E.L)) (unionAt_pair_inr s (empty Unit) E w).symm)
      exact (key _).symm
  · exact SiteKind.SameLegs.of_eq _ (legs_emptySum (t = s) (E.legs t)).symm

/-- The two products of two diagrams on one site are identified, unless the site is an
interval. -/
theorem iso_unionAt_comm {κ' : Unit → SiteKind} (hc : κ' () ≠ SiteKind.interval)
    (D E : TangleDiagram Unit) : Iso κ' (unionAt () D E) (unionAt () E D) := by
  refine ⟨Equiv.sumComm D.V E.V, Equiv.sumComm D.L E.L, sum_comm D.graph E.graph, fun t => ?_⟩
  cases t
  have e2 : ((unionAt () D E).legs ()).map (Equiv.sumComm D.L E.L)
      = (D.legs ()).map Sum.inr ++ (E.legs ()).map Sum.inl :=
    (congrArg (List.map (Equiv.sumComm D.L E.L)) (unionAt_legs_self () D E)).trans
      (legs_sumComm _ _)
  exact SameLegs.congr (unionAt_legs_self () E D) e2 (SameLegs.append_comm hc _ _)

/-- The product is associative up to identification. -/
theorem iso_unionAt_assoc (D E : TangleDiagram Unit) (F : TangleDiagram S) :
    Iso κ (unionAt s (unionAt () D E) F) (unionAt s D (unionAt s E F)) := by
  refine ⟨Equiv.sumAssoc D.V E.V F.V, Equiv.sumAssoc D.L E.L F.L,
    sum_assoc D.graph E.graph F.graph, fun t => ?_⟩
  exact SiteKind.SameLegs.of_eq _ (legs_sumAssoc (t = s) (D.legs ()) (E.legs ()) _
    (unionAt_legs_self () D E) (F.legs t))

end TangleDiagram

namespace TangleSpace

open TangleDiagram

theorem of_mem_degreePart (k : Type*) [CommRing k] {S : Type} (κ : S → SiteKind)
    (D : TangleDiagram S) : of k κ D ∈ degreePart k κ D.degree :=
  Submodule.subset_span ⟨D, rfl, rfl⟩

theorem of_empty_mem_degreePart (k : Type*) [CommRing k] {S : Type} (κ : S → SiteKind) :
    of k κ (empty S) ∈ degreePart k κ 0 := by
  have h := of_mem_degreePart k κ (empty S)
  rwa [degree_empty] at h

variable (k : Type*) [CommRing k] [Invertible (2 : k)] {S : Type} [DecidableEq S]
  (κ : S → SiteKind) (s : S)

@[simp]
theorem unionAtRight_of (D : TangleDiagram Unit) (E : TangleDiagram S) :
    unionAtRight k κ s D (of k κ E) = of k κ (unionAt s D E) := by
  rw [unionAtRight, lift_of]

@[simp]
theorem union_of (hs : κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk)
    (D : TangleDiagram Unit) : union k κ s hs (of k _ D) = unionAtRight k κ s D := by
  rw [union, lift_of]

@[simp]
theorem connSum_of (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle) (D : TangleDiagram Unit) :
    connSum k κ s hs (of k _ D) = unionAtRight k κ s D := by
  rw [connSum, lift_of]

/-- The disjoint union of the classes of two diagrams. -/
theorem union_of_of (hs : κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk)
    (D : TangleDiagram Unit) (E : TangleDiagram S) :
    union k κ s hs (of k _ D) (of k κ E) = of k κ (unionAt s D E) := by
  rw [union_of, unionAtRight_of]

/-- The connected sum of the classes of two diagrams. -/
theorem connSum_of_of (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle)
    (D : TangleDiagram Unit) (E : TangleDiagram S) :
    connSum k κ s hs (of k _ D) (of k κ E) = of k κ (unionAt s D E) := by
  rw [connSum_of, unionAtRight_of]

theorem unionAtRight_empty : unionAtRight k κ s (empty Unit) = LinearMap.id :=
  hom_ext fun E => by
    rw [unionAtRight_of, LinearMap.id_apply]
    exact (of_iso (iso_empty_unionAt s E)).symm

theorem unionAtRight_unionAt (D E : TangleDiagram Unit) :
    unionAtRight k κ s (unionAt () D E) = (unionAtRight k κ s D).comp (unionAtRight k κ s E) :=
  hom_ext fun F => by
    rw [LinearMap.comp_apply, unionAtRight_of, unionAtRight_of, unionAtRight_of]
    exact (of_iso (iso_unionAt_assoc s D E F)).symm

theorem unionAtRight_comm {κ' : Unit → SiteKind} (hc : κ' () ≠ SiteKind.interval)
    (D E : TangleDiagram Unit) :
    unionAtRight k κ' () D (of k κ' E) = unionAtRight k κ' () E (of k κ' D) := by
  rw [unionAtRight_of, unionAtRight_of]
  exact of_iso (iso_unionAt_comm hc E D)

theorem unionAtRight_mem_degreePart (D : TangleDiagram Unit) {j : ℕ} {x : TangleSpace k κ}
    (hx : x ∈ degreePart k κ j) : unionAtRight k κ s D x ∈ degreePart k κ (D.degree + j) := by
  refine Submodule.span_induction
    (p := fun x _ => unionAtRight k κ s D x ∈ degreePart k κ (D.degree + j)) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨E, rfl, rfl⟩
    rw [unionAtRight_of, ← degree_unionAt]
    exact of_mem_degreePart k κ _
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro r x _ hx
    rw [map_smul]
    exact Submodule.smul_mem _ r hx

/-- The empty diagram acts trivially by disjoint union. -/
theorem union_empty_left (hs : κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk)
    (x : TangleSpace k κ) : union k κ s hs (of k _ (empty Unit)) x = x := by
  rw [union_of, unionAtRight_empty, LinearMap.id_apply]

/-- The empty diagram acts trivially by connected sum. -/
theorem connSum_empty_left (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle)
    (x : TangleSpace k κ) : connSum k κ s hs (of k _ (empty Unit)) x = x := by
  rw [connSum_of, unionAtRight_empty, LinearMap.id_apply]

/-- Acting by a disjoint union of two open diagrams is acting by one after the other. -/
theorem union_union (hs : κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk)
    (a b : OpenSpace k) (x : TangleSpace k κ) :
    union k κ s hs (union k (fun _ : Unit => SiteKind.asterisk) () (Or.inl rfl) a b) x
      = union k κ s hs a (union k κ s hs b x) := by
  induction a using induction_on with
  | h0 => simp
  | hof D =>
    induction b using induction_on with
    | h0 => simp
    | hof E =>
      rw [union_of_of, union_of, union_of, union_of, unionAtRight_unionAt]
      rfl
    | hadd b b' hb hb' => simp only [map_add, LinearMap.add_apply, hb, hb']
    | hsmul r b hb => simp only [map_smul, LinearMap.smul_apply, hb]
  | hadd a a' ha ha' => simp only [map_add, LinearMap.add_apply, ha, ha']
  | hsmul r a ha => simp only [map_smul, LinearMap.smul_apply, ha]

/-- Acting by a connected sum of two closed diagrams is acting by one after the other. -/
theorem connSum_connSum (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle) (a b : ClosedSpace k)
    (x : TangleSpace k κ) :
    connSum k κ s hs (connSum k (fun _ : Unit => SiteKind.circle) () (Or.inr rfl) a b) x
      = connSum k κ s hs a (connSum k κ s hs b x) := by
  induction a using induction_on with
  | h0 => simp
  | hof D =>
    induction b using induction_on with
    | h0 => simp
    | hof E =>
      rw [connSum_of_of, connSum_of, connSum_of, connSum_of, unionAtRight_unionAt]
      rfl
    | hadd b b' hb hb' => simp only [map_add, LinearMap.add_apply, hb, hb']
    | hsmul r b hb => simp only [map_smul, LinearMap.smul_apply, hb]
  | hadd a a' ha ha' => simp only [map_add, LinearMap.add_apply, ha, ha']
  | hsmul r a ha => simp only [map_smul, LinearMap.smul_apply, ha]

/-- The disjoint union of open diagrams is commutative. -/
theorem union_comm (a b : OpenSpace k) :
    union k (fun _ : Unit => SiteKind.asterisk) () (Or.inl rfl) a b
      = union k (fun _ : Unit => SiteKind.asterisk) () (Or.inl rfl) b a := by
  induction a using induction_on with
  | h0 => simp
  | hof D =>
    induction b using induction_on with
    | h0 => simp
    | hof E =>
      rw [union_of, union_of]
      exact unionAtRight_comm k (by decide) D E
    | hadd b b' hb hb' => simp only [map_add, LinearMap.add_apply, hb, hb']
    | hsmul r b hb => simp only [map_smul, LinearMap.smul_apply, hb]
  | hadd a a' ha ha' => simp only [map_add, LinearMap.add_apply, ha, ha']
  | hsmul r a ha => simp only [map_smul, LinearMap.smul_apply, ha]

/-- The connected sum of closed diagrams is commutative. -/
theorem connSum_comm (a b : ClosedSpace k) :
    connSum k (fun _ : Unit => SiteKind.circle) () (Or.inr rfl) a b
      = connSum k (fun _ : Unit => SiteKind.circle) () (Or.inr rfl) b a := by
  induction a using induction_on with
  | h0 => simp
  | hof D =>
    induction b using induction_on with
    | h0 => simp
    | hof E =>
      rw [connSum_of, connSum_of]
      exact unionAtRight_comm k (by decide) D E
    | hadd b b' hb hb' => simp only [map_add, LinearMap.add_apply, hb, hb']
    | hsmul r b hb => simp only [map_smul, LinearMap.smul_apply, hb]
  | hadd a a' ha ha' => simp only [map_add, LinearMap.add_apply, ha, ha']
  | hsmul r a ha => simp only [map_smul, LinearMap.smul_apply, ha]

/-- The empty diagram is a right unit for the disjoint union of open diagrams. -/
theorem union_empty_right (a : OpenSpace k) :
    union k (fun _ : Unit => SiteKind.asterisk) () (Or.inl rfl) a (of k _ (empty Unit)) = a := by
  rw [union_comm, union_empty_left]

/-- The empty diagram is a right unit for the connected sum of closed diagrams. -/
theorem connSum_empty_right (a : ClosedSpace k) :
    connSum k (fun _ : Unit => SiteKind.circle) () (Or.inr rfl) a (of k _ (empty Unit)) = a := by
  rw [connSum_comm, connSum_empty_left]

/-- Degrees add under the action by disjoint union. -/
theorem union_mem_degreePart (hs : κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk)
    {i j : ℕ} {a : OpenSpace k} {x : TangleSpace k κ}
    (ha : a ∈ degreePart k (fun _ : Unit => SiteKind.asterisk) i) (hx : x ∈ degreePart k κ j) :
    union k κ s hs a x ∈ degreePart k κ (i + j) := by
  refine Submodule.span_induction
    (p := fun a _ => union k κ s hs a x ∈ degreePart k κ (i + j)) ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨D, rfl, rfl⟩
    rw [union_of]
    exact unionAtRight_mem_degreePart k κ s D hx
  · rw [map_zero, LinearMap.zero_apply]
    exact Submodule.zero_mem _
  · intro a b _ _ ha hb
    rw [map_add, LinearMap.add_apply]
    exact Submodule.add_mem _ ha hb
  · intro r a _ ha
    rw [map_smul, LinearMap.smul_apply]
    exact Submodule.smul_mem _ r ha

/-- Degrees add under the action by connected sum. -/
theorem connSum_mem_degreePart (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle) {i j : ℕ}
    {a : ClosedSpace k} {x : TangleSpace k κ}
    (ha : a ∈ degreePart k (fun _ : Unit => SiteKind.circle) i)
    (hx : x ∈ degreePart k κ j) : connSum k κ s hs a x ∈ degreePart k κ (i + j) := by
  refine Submodule.span_induction
    (p := fun a _ => connSum k κ s hs a x ∈ degreePart k κ (i + j)) ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨D, rfl, rfl⟩
    rw [connSum_of]
    exact unionAtRight_mem_degreePart k κ s D hx
  · rw [map_zero, LinearMap.zero_apply]
    exact Submodule.zero_mem _
  · intro a b _ _ ha hb
    rw [map_add, LinearMap.add_apply]
    exact Submodule.add_mem _ ha hb
  · intro r a _ ha
    rw [map_smul, LinearMap.smul_apply]
    exact Submodule.smul_mem _ r ha

end TangleSpace

end Jacobi
