import Canon.Lemmas.Jacobi.Wheeling.FuseSum
import Canon.Lemmas.Jacobi.GlueInto

/-!
# Adding a root colour to the sites of a space of Jacobi diagrams

For sites `S` of kinds `κ`, the sites `Option S` have one more plain free colour `none`, the
*root colour*. A diagram on `S` is a diagram on `Option S` without legs at the root colour
(`addRoot`), and the diagrams on `Option S` without legs at the root colour are the diagrams on
`S` (`dropRoot`). On the spaces of diagrams these give an injection of algebras and a
projection onto its image that is linear over it on both sides.
-/

noncomputable section

namespace Jacobi

/-- The kinds of the sites `Option S`: the new site `none` is a plain free colour, the root
colour, and the sites of `S` keep their kinds. -/
def rootKinds {S : Type} (κ : S → SiteKind) : Option S → SiteKind :=
  fun o => o.elim SiteKind.asterisk κ

/-- When all sites are strands and plain colours, they still are after a root colour is
added. -/
instance rootKinds.fact {S : Type} (κ : S → SiteKind)
    [hκ : Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)] :
    Fact (∀ o, rootKinds κ o = SiteKind.interval ∨ rootKinds κ o = SiteKind.asterisk) :=
  ⟨fun o => by
    cases o with
    | none => exact Or.inr rfl
    | some s => exact hκ.out s⟩

/-- Adding a root colour does not change the kind of an original site. -/
theorem rootKinds_some {S : Type} (κ : S → SiteKind) (s : S) : rootKinds κ (some s) = κ s :=
  rfl

/-- The root colour is a plain colour. -/
theorem rootKinds_none {S : Type} (κ : S → SiteKind) : rootKinds κ none = SiteKind.asterisk :=
  rfl

namespace TangleDiagram

variable {S : Type}

/-- A diagram on the sites `S` as a diagram on the sites `Option S`, without legs at the root
colour. -/
def addRoot (D : TangleDiagram S) : TangleDiagram (Option S) where
  V := D.V
  L := D.L
  graph := D.graph
  legs := fun o => o.elim [] D.legs
  legs_nodup := fun o => by
    cases o with
    | none => exact List.nodup_nil
    | some s => exact D.legs_nodup s
  legs_disjoint := fun o o' h => by
    cases o with
    | none => exact List.disjoint_nil_left _
    | some s =>
      cases o' with
      | none => exact List.disjoint_nil_right _
      | some t => exact D.legs_disjoint s t fun e => h (congrArg some e)
  legs_cover := fun l => by
    obtain ⟨s, hs⟩ := D.legs_cover l
    exact ⟨some s, hs⟩
  linked_leg := D.linked_leg

/-- A diagram on the sites `Option S` without legs at the root colour, as a diagram on the sites
`S`. -/
def dropRoot (D : TangleDiagram (Option S)) (h : D.numLegs none = 0) : TangleDiagram S where
  V := D.V
  L := D.L
  graph := D.graph
  legs := fun s => D.legs (some s)
  legs_nodup := fun s => D.legs_nodup (some s)
  legs_disjoint := fun s t hst => D.legs_disjoint (some s) (some t) fun e =>
    hst (Option.some_injective _ e)
  legs_cover := fun l => by
    obtain ⟨o, ho⟩ := D.legs_cover l
    cases o with
    | none => rw [List.length_eq_zero_iff.mp h] at ho; cases ho
    | some s => exact ⟨s, ho⟩
  linked_leg := D.linked_leg

/-- Merging two legs commutes with adding the root colour. -/
theorem iso_addRoot_fuse (κ' : Option S → SiteKind) (D : TangleDiagram S) {p q : D.L}
    (hpq : p ≠ q) : Iso κ' (D.addRoot.fuse p q hpq) (D.fuse p q hpq).addRoot :=
  Iso.of_same (V := Option D.V) (L := {l : D.L // l ≠ q}) rfl (fun o => by cases o <;> rfl) ..

/-- Renaming the legs commutes with adding the root colour. -/
theorem iso_addRoot_permLegs (κ' : Option S → SiteKind) (D : TangleDiagram S)
    (σ : Equiv.Perm D.L) : Iso κ' (D.addRoot.permLegs σ) (D.permLegs σ).addRoot :=
  Iso.of_same rfl (fun o => by cases o <;> rfl) ..

/-- The number of legs at the root colour of a diagram on the original sites is zero. -/
theorem addRoot_numLegs_none (D : TangleDiagram S) : D.addRoot.numLegs none = 0 := rfl

/-- Identified diagrams without legs at the root colour are identified on the original sites. -/
theorem iso_dropRoot {κ : S → SiteKind} {D E : TangleDiagram (Option S)}
    (h : Iso (rootKinds κ) D E) (hD : D.numLegs none = 0) (hE : E.numLegs none = 0) :
    Iso κ (D.dropRoot hD) (E.dropRoot hE) := by
  obtain ⟨f, g, hg, hl⟩ := h
  exact ⟨f, g, hg, fun s => hl (some s)⟩

/-- A list without repetitions has one entry more than it has entries other than a given one
of its entries. -/
theorem _root_.List.countP_ne_add_one {α : Type*} [DecidableEq α] {q : α} :
    ∀ {l : List α}, l.Nodup → q ∈ l → l.countP (fun a => decide (a ≠ q)) + 1 = l.length
  | [], _, h => absurd h List.not_mem_nil
  | a :: l, hl, h => by
    rw [List.nodup_cons] at hl
    by_cases ha : a = q
    · subst ha
      rw [List.countP_cons_of_neg (by simp), List.length_cons, List.countP_eq_length.mpr]
      intro b hb
      simpa using fun e : b = a => hl.1 (e ▸ hb)
    · have hq : q ∈ l := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm ha
        · exact h
      rw [List.countP_cons_of_pos (by simpa using ha), List.length_cons,
        List.countP_ne_add_one hl.2 hq]

/-- Merging a leg into another one removes one leg from the site that holds the merged leg. -/
theorem numLegs_fuse_of_mem (D : TangleDiagram S) {p q : D.L} (hpq : p ≠ q) {t : S}
    (hq : q ∈ D.legs t) : (D.fuse p q hpq).numLegs t + 1 = D.numLegs t := by
  change ((D.legs t).filterMap fun l => if h : l ≠ q then some (⟨l, h⟩ : {l : D.L // l ≠ q})
    else none).length + 1 = (D.legs t).length
  rw [List.length_filterMap_dite]
  exact List.countP_ne_add_one (D.legs_nodup t) hq

/-- The diagram on the original sites in which the only leg `q` at the root colour has been
moved to the colour `s`. -/
def rootTo [DecidableEq S] (D : TangleDiagram (Option S)) (s : S) (q : D.L)
    (hq : D.legs none = [q]) : TangleDiagram S where
  V := D.V
  L := D.L
  graph := D.graph
  legs := fun t => (if t = s then [q] else []) ++ D.legs (some t)
  legs_nodup := fun t => by
    have h1 : q ∉ D.legs (some t) := fun h =>
      D.legs_disjoint none (some t) (by simp) (by rw [hq]; simp) h
    by_cases ht : t = s
    · simpa [ht] using ⟨by simpa [ht] using h1, D.legs_nodup (some s)⟩
    · simpa [ht] using D.legs_nodup (some t)
  legs_disjoint := fun t u htu a ha hb => by
    have h1 : ∀ r, q ∉ D.legs (some r) := fun r h =>
      D.legs_disjoint none (some r) (by simp) (by rw [hq]; simp) h
    rcases List.mem_append.mp ha with ha | ha <;> rcases List.mem_append.mp hb with hb | hb
    · by_cases ht : t = s <;> by_cases hu : u = s <;> simp_all
    · by_cases ht : t = s
      · simp only [ht, if_true, List.mem_singleton] at ha
        exact h1 u (ha ▸ hb)
      · simp [ht] at ha
    · by_cases hu : u = s
      · simp only [hu, if_true, List.mem_singleton] at hb
        exact h1 t (hb ▸ ha)
      · simp [hu] at hb
    · exact D.legs_disjoint (some t) (some u) (fun e => htu (Option.some_injective _ e)) ha hb
  legs_cover := fun l => by
    obtain ⟨o, ho⟩ := D.legs_cover l
    cases o with
    | none =>
      rw [hq, List.mem_singleton] at ho
      exact ⟨s, by simp [ho]⟩
    | some t => exact ⟨t, List.mem_append_right _ ho⟩
  linked_leg := D.linked_leg

end TangleDiagram

namespace TangleSpace

open TangleDiagram

variable (k : Type*) [CommRing k] {S : Type} (κ : S → SiteKind)
  [hκ : Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)]

/-- The space of diagrams on the sites `S` as a part of the space of diagrams with one more
colour, the root colour: the class of a diagram goes to the class of the same diagram, which has
no legs at the root colour. -/
def addRoot : TangleSpace k κ →ₗ[k] TangleSpace k (rootKinds κ) :=
  lift (fun D => of k (rootKinds κ) D.addRoot)
    (fun D E h => by
      obtain ⟨f, g, hg, hl⟩ := h
      refine of_iso ⟨f, g, hg, fun o => ?_⟩
      cases o with
      | none => exact List.Perm.refl _
      | some s => exact hl s)
    (fun D v _ _ hij => of_swapSlots D.addRoot v hij)
    (fun D _ _ hD hvw => of_ihx D.addRoot hD hvw)
    (fun D t l₁ l₂ p q hpq ht hl => by
      rw [of_iso (iso_addRoot_fuse (rootKinds κ) D hpq),
        of_iso (iso_addRoot_permLegs (rootKinds κ) D (Equiv.swap p q))]
      exact of_stu D.addRoot hpq (s := some t) ht hl)
    (fun _ t _ ht _ => absurd ht (by rcases hκ.out t with h | h <;> simp [h]))

/-- The inclusion into the space of diagrams with a root colour sends the class of a diagram
to the class of the same diagram, read with a root colour that carries no legs. -/
@[simp]
theorem addRoot_of (D : TangleDiagram S) :
    addRoot k κ (of k κ D) = of k (rootKinds κ) D.addRoot :=
  lift_of _ _ _ _ _ _ D

/-- The projection of the space of diagrams with a root colour onto the space of diagrams on the
original sites: the class of a diagram without legs at the root colour goes to the class of the
same diagram, the class of a diagram with a leg at the root colour to zero. -/
def dropRoot : TangleSpace k (rootKinds κ) →ₗ[k] TangleSpace k κ :=
  lift (fun D => if h : D.numLegs none = 0 then of k κ (D.dropRoot h) else 0)
    (fun D E h => by
      have hn := numLegs_eq_of_iso h none
      by_cases hD : D.numLegs none = 0
      · rw [dif_pos hD, dif_pos (hn.trans hD)]
        exact of_iso (iso_dropRoot h hD (hn.trans hD))
      · rw [dif_neg hD, dif_neg (fun hE => hD (hn.symm.trans hE))])
    (fun D v i j hij => by
      by_cases hD : D.numLegs none = 0
      · have e : (if h : (D.swapSlots v i j).numLegs none = 0 then
            of k κ ((D.swapSlots v i j).dropRoot h) else 0)
            = of k κ ((D.dropRoot hD).swapSlots v i j) := dif_pos hD
        rw [e, dif_pos hD]
        exact of_swapSlots (D.dropRoot hD) v hij
      · have e : (if h : (D.swapSlots v i j).numLegs none = 0 then
            of k κ ((D.swapSlots v i j).dropRoot h) else 0) = 0 := dif_neg hD
        rw [e, dif_neg hD, neg_zero])
    (fun D v w hD hvw => by
      by_cases h0 : D.numLegs none = 0
      · have e1 : (if h : (D.ihxSwap v w 1 hD (by decide)).numLegs none = 0 then
            of k κ ((D.ihxSwap v w 1 hD (by decide)).dropRoot h) else 0)
            = of k κ ((D.dropRoot h0).ihxSwap v w 1 hD (by decide)) := dif_pos h0
        have e2 : (if h : (D.ihxSwap v w 2 hD (by decide)).numLegs none = 0 then
            of k κ ((D.ihxSwap v w 2 hD (by decide)).dropRoot h) else 0)
            = of k κ ((D.dropRoot h0).ihxSwap v w 2 hD (by decide)) := dif_pos h0
        rw [e1, e2, dif_pos h0]
        exact of_ihx (D.dropRoot h0) hD hvw
      · have e1 : (if h : (D.ihxSwap v w 1 hD (by decide)).numLegs none = 0 then
            of k κ ((D.ihxSwap v w 1 hD (by decide)).dropRoot h) else 0) = 0 := dif_neg h0
        have e2 : (if h : (D.ihxSwap v w 2 hD (by decide)).numLegs none = 0 then
            of k κ ((D.ihxSwap v w 2 hD (by decide)).dropRoot h) else 0) = 0 := dif_neg h0
        rw [e1, e2, dif_neg h0, add_zero])
    (fun D t l₁ l₂ p q hpq ht hl => by
      obtain ⟨t, rfl⟩ : ∃ t' : S, t = some t' := by
        cases t with
        | none => rcases ht with ht | ht <;> cases ht
        | some t' => exact ⟨t', rfl⟩
      have hq : q ∉ D.legs none := fun h =>
        D.legs_disjoint (some t) none (by simp) (by rw [hl]; simp) h
      have h1 : (D.fuse p q hpq).numLegs none = D.numLegs none :=
        TangleDiagram.numLegs_fuse_of_notMem D p q hpq none hq
      have h2 : (D.permLegs (Equiv.swap p q)).numLegs none = D.numLegs none :=
        List.length_map _
      by_cases h0 : D.numLegs none = 0
      · rw [dif_pos (h1.trans h0), dif_pos (h2.trans h0), dif_pos h0]
        exact of_stu (D.dropRoot h0) hpq (s := t) ht hl
      · rw [dif_neg (fun h => h0 (h1.symm.trans h)), dif_neg (fun h => h0 (h2.symm.trans h)),
          dif_neg h0, sub_zero])
    (fun _ t _ ht _ => absurd ht (by
      rcases (rootKinds.fact κ).out t with h | h <;> simp [h]))

/-- The projection sends the class of a diagram without legs at the root colour to the class
of the same diagram on the original sites, and the class of a diagram with a leg at the root
colour to zero. -/
@[simp]
theorem dropRoot_of (D : TangleDiagram (Option S)) :
    dropRoot k κ (of k (rootKinds κ) D)
      = if h : D.numLegs none = 0 then of k κ (D.dropRoot h) else 0 :=
  lift_of _ _ _ _ _ _ D

/-- The projection is a left inverse of the inclusion. -/
@[simp]
theorem dropRoot_addRoot (x : TangleSpace k κ) : dropRoot k κ (addRoot k κ x) = x := by
  induction x using induction_on with
  | h0 => simp
  | hof D =>
    rw [addRoot_of, dropRoot_of, dif_pos D.addRoot_numLegs_none]
    rfl
  | hadd x y hx hy => rw [map_add, map_add, hx, hy]
  | hsmul r x hx => rw [map_smul, map_smul, hx]

/-- The inclusion is multiplicative. -/
theorem addRoot_mul (x y : TangleSpace k κ) :
    addRoot k κ (x * y) = addRoot k κ x * addRoot k κ y := by
  induction x using induction_on with
  | h0 => simp
  | hof D =>
    induction y using induction_on with
    | h0 => simp
    | hof E =>
      rw [of_mul_of, addRoot_of, addRoot_of, addRoot_of, of_mul_of]
      have i : Iso (rootKinds κ) (D.addRoot.stack E.addRoot) (D.stack E).addRoot :=
        Iso.of_same (V := D.V ⊕ E.V) (L := D.L ⊕ E.L) rfl (fun o => by cases o <;> rfl) ..
      exact of_iso i
    | hadd y y' hy hy' => rw [mul_add, map_add, map_add, mul_add, hy, hy']
    | hsmul r y hy => rw [mul_smul_comm, map_smul, map_smul, mul_smul_comm, hy]
  | hadd x x' hx hx' => rw [add_mul, map_add, map_add, add_mul, hx, hx']
  | hsmul r x hx => rw [smul_mul_assoc, map_smul, map_smul, smul_mul_assoc, hx]

/-- The projection is multiplicative. -/
theorem dropRoot_mul (x y : TangleSpace k (rootKinds κ)) :
    dropRoot k κ (x * y) = dropRoot k κ x * dropRoot k κ y := by
  induction x using induction_on with
  | h0 => simp
  | hof D =>
    induction y using induction_on with
    | h0 => simp
    | hof E =>
      rw [of_mul_of, dropRoot_of, dropRoot_of, dropRoot_of]
      have hn : (D.stack E).numLegs none = D.numLegs none + E.numLegs none := by
        change ((D.legs none).map Sum.inl ++ (E.legs none).map Sum.inr).length = _
        rw [List.length_append, List.length_map, List.length_map]
        rfl
      by_cases hD : D.numLegs none = 0
      · by_cases hE : E.numLegs none = 0
        · rw [dif_pos (by rw [hn, hD, hE]), dif_pos hD, dif_pos hE, of_mul_of]
          rfl
        · rw [dif_neg (by rw [hn, hD, zero_add]; exact hE), dif_neg hE, mul_zero]
      · rw [dif_neg (by rw [hn]; omega), dif_neg hD, zero_mul]
    | hadd y y' hy hy' => rw [mul_add, map_add, map_add, mul_add, hy, hy']
    | hsmul r y hy => rw [mul_smul_comm, map_smul, map_smul, mul_smul_comm, hy]
  | hadd x x' hx hx' => rw [add_mul, map_add, map_add, add_mul, hx, hx']
  | hsmul r x hx => rw [smul_mul_assoc, map_smul, map_smul, smul_mul_assoc, hx]

/-- The projection is linear over the original space, on the right. -/
theorem dropRoot_mul_addRoot (x : TangleSpace k (rootKinds κ)) (h : TangleSpace k κ) :
    dropRoot k κ (x * addRoot k κ h) = dropRoot k κ x * h := by
  rw [dropRoot_mul, dropRoot_addRoot]

/-- The projection is linear over the original space, on the left. -/
theorem dropRoot_addRoot_mul (h : TangleSpace k κ) (x : TangleSpace k (rootKinds κ)) :
    dropRoot k κ (addRoot k κ h * x) = h * dropRoot k κ x := by
  rw [dropRoot_mul, dropRoot_addRoot]

variable {k κ}

/-- The projection of the link relator of a root at the colour `some s`: when the diagram has
more than one leg at the root colour it vanishes, and when the root is the only one it is the
link relator, at `s`, of the root moved to the colour `s`. -/
theorem dropRoot_linkRelator_mem [DecidableEq S] (s : S) (hs : κ s = SiteKind.asterisk)
    (D : TangleDiagram (Option S)) {q : D.L} (hq : q ∈ D.legs none) :
    dropRoot k κ (linkRelator (rootKinds κ) (some s) D q) ∈ linkRelators (k := k) κ s := by
  have hnum : ∀ v : {v : D.L // v ≠ q}, (D.fuse v.1 q v.2).numLegs none + 1 = D.numLegs none :=
    fun v => numLegs_fuse_of_mem D v.2 hq
  unfold linkRelator
  rw [map_sum]
  by_cases h1 : D.numLegs none = 1
  · -- the root is the only leg at the root colour
    have hq' : D.legs none = [q] := by
      obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp h1
      rw [ha, List.mem_singleton] at hq
      rw [ha, hq]
    have hmem : ∀ v : {v : D.L // v ≠ q}, v.1 ∈ (if s = s then [q] else []) ++ D.legs (some s) ↔
        v.1 ∈ D.legs (some s) := by
      intro v
      simp [v.2]
    have hterm : ∀ v : {v : D.L // v ≠ q},
        (dropRoot k κ (if v.1 ∈ D.legs (some s) then
          of k (rootKinds κ) (D.fuse v.1 q v.2) else 0))
        = if v.1 ∈ (if s = s then [q] else []) ++ D.legs (some s) then
            of k κ ((D.rootTo s q hq').fuse v.1 q v.2) else 0 := by
      intro v
      have h0 : (D.fuse v.1 q v.2).numLegs none = 0 := by
        have := hnum v
        omega
      by_cases hv : v.1 ∈ D.legs (some s)
      · rw [if_pos hv, if_pos ((hmem v).mpr hv), dropRoot_of, dif_pos h0]
        have i : Iso κ ((D.rootTo s q hq').fuse v.1 q v.2) ((D.fuse v.1 q v.2).dropRoot h0) := by
          refine Iso.of_same (V := Option D.V) (L := {l : D.L // l ≠ q}) rfl (fun t => ?_) ..
          change (D.legs (some t)).filterMap
              (fun l : D.L => if h : l ≠ q then some (⟨l, h⟩ : {l : D.L // l ≠ q}) else none)
            = (((if t = s then [q] else []) ++ D.legs (some t)).filterMap
              (fun l : D.L => if h : l ≠ q then some (⟨l, h⟩ : {l : D.L // l ≠ q}) else none))
          rw [List.filterMap_append]
          by_cases ht : t = s <;> simp [ht]
        exact of_iso i
      · rw [if_neg hv, if_neg (fun h => hv ((hmem v).mp h)), map_zero]
    rw [Finset.sum_congr rfl fun v _ => hterm v]
    refine Submodule.subset_span ⟨D.rootTo s q hq', s, q, Or.inl hs, ?_, rfl⟩
    change q ∈ (if s = s then [q] else []) ++ D.legs (some s)
    simp
  · -- every term keeps a leg at the root colour
    refine Submodule.sum_mem _ fun v _ => ?_
    have h0 : (D.fuse v.1 q v.2).numLegs none ≠ 0 := by
      have := hnum v
      omega
    split_ifs
    · rw [dropRoot_of, dif_neg h0]
      exact Submodule.zero_mem _
    · rw [map_zero]
      exact Submodule.zero_mem _

/-- Integration by parts: the sum of all mergings of the roots into the legs of the colour `s`,
projected to the diagrams without root, lies in the span of the link relators at `s`. -/
theorem dropRoot_fuseSum_mem_linkRelators [DecidableEq S] (s : S) (hs : κ s = SiteKind.asterisk)
    (x : TangleSpace k (rootKinds κ)) :
    dropRoot k κ (fuseSum (rootKinds κ) (some s) none ((rootKinds_some κ s).trans hs)
      (rootKinds_none κ) x) ∈ linkRelators (k := k) κ s := by
  induction x using induction_on with
  | h0 => rw [map_zero, map_zero]; exact Submodule.zero_mem _
  | hof D =>
    rw [fuseSum_of, fuseSum_eq_sum_linkRelator, map_sum]
    refine Submodule.sum_mem _ fun q _ => ?_
    split_ifs with hq
    · exact dropRoot_linkRelator_mem s hs D hq
    · rw [map_zero]
      exact Submodule.zero_mem _
  | hadd x y hx hy => rw [map_add, map_add]; exact Submodule.add_mem _ hx hy
  | hsmul c x hx => rw [map_smul, map_smul]; exact Submodule.smul_mem _ c hx

end TangleSpace

end Jacobi

end
