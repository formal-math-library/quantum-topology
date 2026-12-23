import Canon.Lemmas.Jacobi.Wheeling.RootSite

/-!
# Grafting a rooted diagram at the legs of a colour

Let `F` be a space of Jacobi diagrams on strands and plain colours, and let `G` be a diagram with
one more leg, its root, of a colour of its own. The graft of `G` into a diagram `h` of `F` at a
colour `s` is the sum, over the legs `v` of `h` of colour `s`, of the diagrams in which the root
of `G` is merged into `v`; the divergence of `G` is the same sum over the legs of `G` itself.
The graft is a derivation of the stacking product of `F` when `G` has no legs on the strands, and
graft plus multiplication by the divergence takes its values in the span of the link relators at
`s`: this is the integration by parts of the diagrammatic Kashiwara–Vergne argument.
-/

noncomputable section

namespace Jacobi

namespace TangleDiagram

open Diagram

variable {S : Type} {k : Type*} [CommRing k] {κ : S → SiteKind} {s r : S}

/-- The terms of the sum of all mergings correspond under an identification of diagrams. -/
theorem fuseTerm_iso {D E : TangleDiagram S} (f : D.V ≃ E.V) (g : D.L ≃ E.L)
    (hg : E.graph = D.graph.map (halfEdgeEquiv f g))
    (hl : ∀ t, (κ t).SameLegs (E.legs t) ((D.legs t).map g)) (v q : D.L) :
    fuseTerm k κ s r E (g v) (g q) = fuseTerm k κ s r D v q := by
  have hmem : ∀ (t : S) (l : D.L), g l ∈ E.legs t ↔ l ∈ D.legs t := fun t l => by
    rw [(SiteKind.SameLegs.perm (hl t)).mem_iff, List.mem_map_of_injective g.injective]
  by_cases hvq : v = q
  · subst hvq
    rw [fuseTerm, fuseTerm, dif_neg (not_not.mpr rfl), dif_neg (not_not.mpr rfl)]
  · by_cases hv : v ∈ D.legs s
    · by_cases hq : q ∈ D.legs r
      · rw [fuseTerm_of_ne D hvq hv hq,
          fuseTerm_of_ne E (fun h => hvq (g.injective h)) ((hmem s v).mpr hv) ((hmem r q).mpr hq)]
        exact TangleSpace.of_iso (iso_fuse_of_iso f g hg hl hvq)
      · rw [fuseTerm_of_notMem_right D hq,
          fuseTerm_of_notMem_right E fun h => hq ((hmem r q).mp h)]
    · rw [fuseTerm_of_notMem_left D hv, fuseTerm_of_notMem_left E fun h => hv ((hmem s v).mp h)]

/-- Merging two legs at a new trivalent vertex keeps the degree. -/
theorem fuse_degree (D : TangleDiagram S) {p q : D.L} (hpq : p ≠ q) :
    (D.fuse p q hpq).degree = D.degree := by
  have h : Fintype.card D.L = Fintype.card {l : D.L // l ≠ q} + 1 := by
    rw [← Fintype.card_option, Fintype.card_congr (Equiv.optionSubtypeNe q)]
  change (Fintype.card (Option D.V) + Fintype.card {l : D.L // l ≠ q}) / 2
    = (Fintype.card D.V + Fintype.card D.L) / 2
  rw [Fintype.card_option, h, Nat.add_right_comm, Nat.add_assoc]

variable [hκ : Fact (∀ t, κ t = SiteKind.interval ∨ κ t = SiteKind.asterisk)]

/-- An element of the first summand lies in the list of the elements of a first list, read in
a sum of two types, followed by those of a second list exactly when it lies in the first list. -/
theorem _root_.List.inl_mem_map_append_map {A B : Type*} (P : List A) (Q : List B) (a : A) :
    (Sum.inl a : A ⊕ B) ∈ P.map Sum.inl ++ Q.map Sum.inr ↔ a ∈ P := by
  simp

/-- An element of the second summand lies in the list of the elements of a first list, read in
a sum of two types, followed by those of a second list exactly when it lies in the second list. -/
theorem _root_.List.inr_mem_map_append_map {A B : Type*} (P : List A) (Q : List B) (b : B) :
    (Sum.inr b : A ⊕ B) ∈ P.map Sum.inl ++ Q.map Sum.inr ↔ b ∈ Q := by
  simp

/-- A leg of the first of two stacked diagrams lies at a site of the stacked diagram exactly
when it lies at this site of the first diagram. -/
theorem inl_mem_stack_legs (X Y : TangleDiagram S) (t : S) (l : X.L) :
    (Sum.inl l : X.L ⊕ Y.L) ∈ (X.stack Y).legs t ↔ l ∈ X.legs t :=
  List.inl_mem_map_append_map (X.legs t) (Y.legs t) l

/-- A leg of the second of two stacked diagrams lies at a site of the stacked diagram exactly
when it lies at this site of the second diagram. -/
theorem inr_mem_stack_legs (X Y : TangleDiagram S) (t : S) (l : Y.L) :
    (Sum.inr l : X.L ⊕ Y.L) ∈ (X.stack Y).legs t ↔ l ∈ Y.legs t :=
  List.inr_mem_map_append_map (X.legs t) (Y.legs t) l

/-- Merging two legs of the first factor of a product. -/
theorem fuseTerm_stack_inl_inl (X Y : TangleDiagram S) (v q : X.L) :
    fuseTerm k κ s r (X.stack Y) (Sum.inl v) (Sum.inl q)
      = fuseTerm k κ s r X v q * TangleSpace.of k κ Y := by
  by_cases hvq : v = q
  · subst hvq
    have e0 : fuseTerm k κ s r X v v = 0 := dif_neg (not_not.mpr rfl)
    have e1 : fuseTerm k κ s r (X.stack Y) (Sum.inl v) (Sum.inl v) = 0 :=
      dif_neg (not_not.mpr rfl)
    rw [e0, zero_mul]
    exact e1
  · have hvq' : (Sum.inl v : X.L ⊕ Y.L) ≠ Sum.inl q := fun h => hvq (Sum.inl_injective h)
    by_cases hv : v ∈ X.legs s
    · by_cases hq : q ∈ X.legs r
      · have e1 : fuseTerm k κ s r (X.stack Y) (Sum.inl v) (Sum.inl q)
            = TangleSpace.of k κ ((X.stack Y).fuse (Sum.inl v) (Sum.inl q) hvq') :=
          fuseTerm_of_ne (X.stack Y) hvq' ((inl_mem_stack_legs X Y s v).mpr hv)
            ((inl_mem_stack_legs X Y r q).mpr hq)
        rw [fuseTerm_of_ne X hvq hv hq, TangleSpace.of_mul_of]
        exact e1.trans (TangleSpace.of_iso (iso_stack_fuse_left X Y hvq hvq')).symm
      · have e1 : fuseTerm k κ s r (X.stack Y) (Sum.inl v) (Sum.inl q) = 0 :=
          fuseTerm_of_notMem_right (X.stack Y)
            (fun h => hq ((inl_mem_stack_legs X Y r q).mp h))
        rw [fuseTerm_of_notMem_right X hq, zero_mul]
        exact e1
    · have e1 : fuseTerm k κ s r (X.stack Y) (Sum.inl v) (Sum.inl q) = 0 :=
        fuseTerm_of_notMem_left (X.stack Y) (fun h => hv ((inl_mem_stack_legs X Y s v).mp h))
      rw [fuseTerm_of_notMem_left X hv, zero_mul]
      exact e1

/-- Merging two legs of the second factor of a product. -/
theorem fuseTerm_stack_inr_inr (X Y : TangleDiagram S) (v q : Y.L) :
    fuseTerm k κ s r (X.stack Y) (Sum.inr v) (Sum.inr q)
      = TangleSpace.of k κ X * fuseTerm k κ s r Y v q := by
  by_cases hvq : v = q
  · subst hvq
    have e0 : fuseTerm k κ s r Y v v = 0 := dif_neg (not_not.mpr rfl)
    have e1 : fuseTerm k κ s r (X.stack Y) (Sum.inr v) (Sum.inr v) = 0 :=
      dif_neg (not_not.mpr rfl)
    rw [e0, mul_zero]
    exact e1
  · have hvq' : (Sum.inr v : X.L ⊕ Y.L) ≠ Sum.inr q := fun h => hvq (Sum.inr_injective h)
    by_cases hv : v ∈ Y.legs s
    · by_cases hq : q ∈ Y.legs r
      · have e1 : fuseTerm k κ s r (X.stack Y) (Sum.inr v) (Sum.inr q)
            = TangleSpace.of k κ ((X.stack Y).fuse (Sum.inr v) (Sum.inr q) hvq') :=
          fuseTerm_of_ne (X.stack Y) hvq' ((inr_mem_stack_legs X Y s v).mpr hv)
            ((inr_mem_stack_legs X Y r q).mpr hq)
        rw [fuseTerm_of_ne Y hvq hv hq, TangleSpace.of_mul_of]
        exact e1.trans (TangleSpace.of_iso (iso_stack_fuse_right X Y hvq hvq')).symm
      · have e1 : fuseTerm k κ s r (X.stack Y) (Sum.inr v) (Sum.inr q) = 0 :=
          fuseTerm_of_notMem_right (X.stack Y)
            (fun h => hq ((inr_mem_stack_legs X Y r q).mp h))
        rw [fuseTerm_of_notMem_right Y hq, mul_zero]
        exact e1
    · have e1 : fuseTerm k κ s r (X.stack Y) (Sum.inr v) (Sum.inr q) = 0 :=
        fuseTerm_of_notMem_left (X.stack Y) (fun h => hv ((inr_mem_stack_legs X Y s v).mp h))
      rw [fuseTerm_of_notMem_left Y hv, mul_zero]
      exact e1

variable (k κ s r) in
/-- The cross term of the sum of all mergings on a product: the legs of colour `r` of the first
factor are merged into the legs of colour `s` of the second. -/
def crossFuse (X Y : TangleDiagram S) : TangleSpace k κ :=
  ∑ q : X.L, ∑ v : Y.L, fuseTerm k κ s r (X.stack Y) (Sum.inr v) (Sum.inl q)

/-- The sum of all mergings on a product whose second factor has no legs of colour `r`. -/
theorem fuseSum_stack_of_right (X Y : TangleDiagram S) (hY : Y.legs r = []) :
    fuseSum k κ s r (X.stack Y)
      = fuseSum k κ s r X * TangleSpace.of k κ Y + crossFuse k κ s r X Y := by
  have h0 : ∀ (q : Y.L) (v : X.L ⊕ Y.L), fuseTerm k κ s r (X.stack Y) v (Sum.inr q) = 0 := by
    intro q v
    refine fuseTerm_of_notMem_right (X.stack Y) fun h => ?_
    have := (inr_mem_stack_legs X Y r q).mp h
    rw [hY] at this
    exact List.not_mem_nil this
  change (∑ q : X.L ⊕ Y.L, ∑ v : X.L ⊕ Y.L, fuseTerm k κ s r (X.stack Y) v q) = _
  rw [Fintype.sum_sum_type, Finset.sum_eq_zero (s := Finset.univ) (f := fun q : Y.L =>
    ∑ v : X.L ⊕ Y.L, fuseTerm k κ s r (X.stack Y) v (Sum.inr q))
    (fun q _ => Finset.sum_eq_zero fun v _ => h0 q v), add_zero]
  unfold fuseSum crossFuse
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Fintype.sum_sum_type, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun v _ => fuseTerm_stack_inl_inl X Y v q

/-- A factor without legs of colour `r`, placed before the first factor, comes out of the cross
term. -/
theorem crossFuse_stack_left (Y X Z : TangleDiagram S) (hY : Y.legs r = []) :
    crossFuse k κ s r (Y.stack X) Z = TangleSpace.of k κ Y * crossFuse k κ s r X Z := by
  have h0 : ∀ (q : Y.L) (v : Z.L),
      fuseTerm k κ s r ((Y.stack X).stack Z) (Sum.inr v) (Sum.inl (Sum.inl q)) = 0 := by
    intro q v
    refine fuseTerm_of_notMem_right ((Y.stack X).stack Z) fun h => ?_
    have := (inl_mem_stack_legs Y X r q).mp ((inl_mem_stack_legs (Y.stack X) Z r _).mp h)
    rw [hY] at this
    exact List.not_mem_nil this
  have h1 : ∀ (q : X.L) (v : Z.L),
      fuseTerm k κ s r ((Y.stack X).stack Z) (Sum.inr v) (Sum.inl (Sum.inr q))
        = TangleSpace.of k κ Y * fuseTerm k κ s r (X.stack Z) (Sum.inr v) (Sum.inl q) := by
    intro q v
    have e1 := fuseTerm_stack_inr_inr (k := k) (κ := κ) (s := s) (r := r) Y (X.stack Z)
      (Sum.inr v) (Sum.inl q)
    have e2 := fuseTerm_iso (k := k) (κ := κ) (s := s) (r := r)
      (D := (Y.stack X).stack Z) (E := Y.stack (X.stack Z))
      (Equiv.sumAssoc Y.V X.V Z.V) (Equiv.sumAssoc Y.L X.L Z.L)
      (sum_assoc Y.graph X.graph Z.graph)
      (fun t => SiteKind.SameLegs.of_eq _ (stack_legs_sumAssoc (Y.legs t) (X.legs t) (Z.legs t)))
      (Sum.inr v) (Sum.inl (Sum.inr q))
    exact e2.symm.trans e1
  change (∑ q : Y.L ⊕ X.L, ∑ v : Z.L,
    fuseTerm k κ s r ((Y.stack X).stack Z) (Sum.inr v) (Sum.inl q)) = _
  rw [Fintype.sum_sum_type, Finset.sum_eq_zero (s := Finset.univ) (f := fun q : Y.L =>
    ∑ v : Z.L, fuseTerm k κ s r ((Y.stack X).stack Z) (Sum.inr v) (Sum.inl (Sum.inl q)))
    (fun q _ => Finset.sum_eq_zero fun v _ => h0 q v), zero_add]
  unfold crossFuse
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => h1 q v

/-- Two diagrams of which one has no legs on the strands can be stacked in either order. -/
theorem iso_stack_comm_of_free (D E : TangleDiagram S)
    (h : ∀ t, κ t = SiteKind.interval → D.legs t = []) : Iso κ (stack D E) (stack E D) := by
  refine ⟨Equiv.sumComm D.V E.V, Equiv.sumComm D.L E.L, sum_comm D.graph E.graph, fun t => ?_⟩
  have e : ((D.legs t).map Sum.inl ++ (E.legs t).map Sum.inr).map (Equiv.sumComm D.L E.L)
      = (D.legs t).map Sum.inr ++ (E.legs t).map Sum.inl := legs_sumComm _ _
  rcases hκ.out t with ht | ht
  · refine SiteKind.SameLegs.of_eq _ ?_
    refine Eq.trans ?_ e.symm
    exact stack_legs_comm_of_nil (D.legs t) (E.legs t) (Or.inl (h t ht))
  · have hp : ((E.legs t).map (Sum.inl : E.L → E.L ⊕ D.L) ++ (D.legs t).map Sum.inr).Perm
        (((D.legs t).map Sum.inl ++ (E.legs t).map Sum.inr).map (Equiv.sumComm D.L E.L)) := by
      rw [e]
      exact List.perm_append_comm
    have hgoal : (κ t).SameLegs ((stack E D).legs t) (((stack D E).legs t).map
        (Equiv.sumComm D.L E.L)) := by
      rw [ht]
      exact hp
    exact hgoal

end TangleDiagram

namespace TangleSpace

open TangleDiagram

variable {k : Type*} [CommRing k] {S : Type} (κ : S → SiteKind)
  [hκ : Fact (∀ t, κ t = SiteKind.interval ∨ κ t = SiteKind.asterisk)]

/-- The span of the classes of the diagrams without legs on the strands. -/
def freeLegged : Submodule k (TangleSpace k κ) :=
  Submodule.span k {x | ∃ D : TangleDiagram S,
    (∀ t, κ t = SiteKind.interval → D.legs t = []) ∧ x = of k κ D}

variable {κ}

/-- The combinations of diagrams without legs on the strands are central in the stacking
algebra. -/
theorem mul_comm_of_mem_freeLegged {G : TangleSpace k κ} (hG : G ∈ freeLegged (k := k) κ)
    (x : TangleSpace k κ) : G * x = x * G := by
  refine Submodule.span_induction (p := fun G _ => ∀ x : TangleSpace k κ, G * x = x * G)
    ?_ ?_ ?_ ?_ hG x
  · rintro _ ⟨D, hD, rfl⟩ x
    induction x using induction_on with
    | h0 => rw [mul_zero, zero_mul]
    | hof E =>
      rw [of_mul_of, of_mul_of]
      exact (of_iso (iso_stack_comm_of_free D E hD)).symm
    | hadd x y hx hy => rw [mul_add, add_mul, hx, hy]
    | hsmul c x hx => rw [mul_smul_comm, smul_mul_assoc, hx]
  · intro x
    rw [mul_zero, zero_mul]
  · intro a b _ _ ha hb x
    rw [add_mul, mul_add, ha, hb]
  · intro c a _ ha x
    rw [smul_mul_assoc, mul_smul_comm, ha]

variable (κ)

/-- The sum of all mergings on a triple product whose outer factors have no legs of colour `r`:
the mergings into the legs of the last factor are those of the product of the last two factors,
multiplied by the first. -/
theorem fuseSum_of_mul_of_mul_of (s r : S) (hs : κ s = SiteKind.asterisk)
    (hr : κ r = SiteKind.asterisk) (Y X Z : TangleDiagram S) (hY : Y.legs r = [])
    (hZ : Z.legs r = []) :
    fuseSum κ s r hs hr (of k κ Y * of k κ X * of k κ Z)
        - fuseSum κ s r hs hr (of k κ Y * of k κ X) * of k κ Z
      = of k κ Y * (fuseSum κ s r hs hr (of k κ X * of k κ Z)
        - fuseSum κ s r hs hr (of k κ X) * of k κ Z) := by
  rw [of_mul_of, of_mul_of, of_mul_of, fuseSum_of, fuseSum_of, fuseSum_of, fuseSum_of,
    fuseSum_stack_of_right (Y.stack X) Z hZ, fuseSum_stack_of_right X Z hZ, add_sub_cancel_left,
    add_sub_cancel_left, crossFuse_stack_left Y X Z hY]

/-- The sum of all mergings of the roots into the legs of the colour `s`, followed by the
projection onto the diagrams without root. -/
def rootFuse (s : S) (hs : κ s = SiteKind.asterisk) :
    TangleSpace k (rootKinds κ) →ₗ[k] TangleSpace k κ :=
  dropRoot k κ ∘ₗ
    fuseSum (rootKinds κ) (some s) none ((rootKinds_some κ s).trans hs) (rootKinds_none κ)

/-- The value of `rootFuse` lies in the span of the link relators at `s`. -/
theorem rootFuse_mem_linkRelators [DecidableEq S] (s : S) (hs : κ s = SiteKind.asterisk)
    (x : TangleSpace k (rootKinds κ)) : rootFuse κ s hs x ∈ linkRelators (k := k) κ s :=
  dropRoot_fuseSum_mem_linkRelators s hs x

/-- `rootFuse` on a triple product whose outer factors have no root. -/
theorem rootFuse_addRoot_mul_mul (s : S) (hs : κ s = SiteKind.asterisk) (h₁ h₂ : TangleSpace k κ)
    (x : TangleSpace k (rootKinds κ)) :
    rootFuse κ s hs (addRoot k κ h₁ * x * addRoot k κ h₂)
      = rootFuse κ s hs (addRoot k κ h₁ * x) * h₂
        + h₁ * (rootFuse κ s hs (x * addRoot k κ h₂) - rootFuse κ s hs x * h₂) := by
  have key : ∀ (h₁ h₂ : TangleSpace k κ) (x : TangleSpace k (rootKinds κ)),
      fuseSum (rootKinds κ) (some s) none ((rootKinds_some κ s).trans hs) (rootKinds_none κ)
          (addRoot k κ h₁ * x * addRoot k κ h₂)
        - fuseSum (rootKinds κ) (some s) none ((rootKinds_some κ s).trans hs) (rootKinds_none κ)
          (addRoot k κ h₁ * x) * addRoot k κ h₂
      = addRoot k κ h₁ * (fuseSum (rootKinds κ) (some s) none ((rootKinds_some κ s).trans hs)
          (rootKinds_none κ) (x * addRoot k κ h₂)
        - fuseSum (rootKinds κ) (some s) none ((rootKinds_some κ s).trans hs) (rootKinds_none κ)
          x * addRoot k κ h₂) := by
    intro h₁ h₂ x
    induction h₁ using induction_on with
    | h0 => simp
    | hof Y =>
      induction h₂ using induction_on with
      | h0 => simp
      | hof Z =>
        induction x using induction_on with
        | h0 => simp
        | hof X =>
          rw [addRoot_of, addRoot_of]
          exact fuseSum_of_mul_of_mul_of (rootKinds κ) (some s) none _ _ Y.addRoot X Z.addRoot
            rfl rfl
        | hadd x x' hx hx' =>
          simp only [mul_add, add_mul, map_add] at hx hx' ⊢
          rw [add_sub_add_comm, hx, hx', ← mul_add, add_sub_add_comm]
        | hsmul c x hx =>
          simp only [mul_smul_comm, smul_mul_assoc, map_smul] at hx ⊢
          rw [← smul_sub, hx, ← smul_sub, mul_smul_comm]
      | hadd y y' hy hy' =>
        simp only [mul_add, map_add] at hy hy' ⊢
        rw [add_sub_add_comm, hy, hy', ← mul_add, add_sub_add_comm]
      | hsmul c y hy =>
        simp only [mul_smul_comm, map_smul] at hy ⊢
        rw [← smul_sub, hy, ← smul_sub, mul_smul_comm]
    | hadd y y' hy hy' =>
      simp only [add_mul, map_add] at hy hy' ⊢
      rw [add_sub_add_comm, hy, hy']
    | hsmul c y hy =>
      simp only [smul_mul_assoc, map_smul] at hy ⊢
      rw [← smul_sub, hy]
  have h := congrArg (dropRoot k κ) (key h₁ h₂ x)
  rw [map_sub, dropRoot_mul_addRoot, dropRoot_addRoot_mul, map_sub, dropRoot_mul_addRoot] at h
  unfold rootFuse
  simp only [LinearMap.comp_apply]
  rw [← h]
  abel

/-- The graft of a combination `G` of rooted diagrams into `h` at the colour `s`: the sum of the
diagrams in which a root of `G` is merged into a leg of `h` of colour `s`, and no root is left.
It is the sum of all such mergings on the product of `G` and `h`, less those into the legs of
`G` itself. -/
def graft (s : S) (hs : κ s = SiteKind.asterisk) :
    TangleSpace k (rootKinds κ) →ₗ[k] TangleSpace k κ →ₗ[k] TangleSpace k κ :=
  LinearMap.mk₂ k
    (fun G h => rootFuse κ s hs (G * addRoot k κ h) - rootFuse κ s hs G * h)
    (fun G G' h => by rw [add_mul, map_add, map_add, add_mul, add_sub_add_comm])
    (fun c G h => by rw [smul_mul_assoc, map_smul, map_smul, smul_mul_assoc, smul_sub])
    (fun G h h' => by rw [map_add, mul_add, map_add, mul_add, add_sub_add_comm])
    (fun c G h => by rw [map_smul, mul_smul_comm, map_smul, mul_smul_comm, smul_sub])

/-- The graft of `G` into `h` is the sum of all mergings of a root into a leg of colour `s` on
the product of `G` and `h`, less the product with `h` of the mergings into the legs of `G`. -/
theorem graft_apply (s : S) (hs : κ s = SiteKind.asterisk) (G : TangleSpace k (rootKinds κ))
    (h : TangleSpace k κ) :
    graft κ s hs G h = rootFuse κ s hs (G * addRoot k κ h) - rootFuse κ s hs G * h :=
  rfl

/-- Integration by parts: the graft of `G` into `h`, plus `h` multiplied by the mergings of the
roots of `G` into its own legs, is a combination of link relators at `s`. -/
theorem graft_add_rootFuse_mul_mem_linkRelators [DecidableEq S] (s : S)
    (hs : κ s = SiteKind.asterisk) (G : TangleSpace k (rootKinds κ)) (h : TangleSpace k κ) :
    graft κ s hs G h + rootFuse κ s hs G * h ∈ linkRelators (k := k) κ s := by
  rw [graft_apply, sub_add_cancel]
  exact rootFuse_mem_linkRelators κ s hs _

/-- The graft of rooted diagrams without legs on the strands is a derivation of the stacking
product. -/
theorem graft_mul (s : S) (hs : κ s = SiteKind.asterisk) {G : TangleSpace k (rootKinds κ)}
    (hG : G ∈ freeLegged (k := k) (rootKinds κ)) (h₁ h₂ : TangleSpace k κ) :
    graft κ s hs G (h₁ * h₂) = graft κ s hs G h₁ * h₂ + h₁ * graft κ s hs G h₂ := by
  have h := rootFuse_addRoot_mul_mul κ s hs h₁ h₂ G
  rw [← mul_comm_of_mem_freeLegged hG (addRoot k κ h₁)] at h
  rw [graft_apply, graft_apply, graft_apply, addRoot_mul, ← mul_assoc, h, sub_mul, mul_assoc]
  abel

/-- The graft of a rooted diagram into a diagram is the cross term of the sum of all mergings on
their product. -/
theorem graft_of_of (s : S) (hs : κ s = SiteKind.asterisk) (G : TangleDiagram (Option S))
    (D : TangleDiagram S) :
    graft κ s hs (of k (rootKinds κ) G) (of k κ D)
      = dropRoot k κ (TangleDiagram.crossFuse k (rootKinds κ) (some s) none G D.addRoot) := by
  rw [graft_apply, addRoot_of, of_mul_of]
  unfold rootFuse
  simp only [LinearMap.comp_apply]
  rw [fuseSum_of, fuseSum_of, fuseSum_stack_of_right G D.addRoot rfl, map_add, ← addRoot_of,
    dropRoot_mul_addRoot, add_sub_cancel_left]

/-! ### Degrees -/

/-- The inclusion of the diagrams without root keeps the degree. -/
theorem addRoot_mem_degreePart {n : ℕ} {x : TangleSpace k κ} (hx : x ∈ degreePart k κ n) :
    addRoot k κ x ∈ degreePart k (rootKinds κ) n := by
  have h : degreePart k κ n ≤ (degreePart k (rootKinds κ) n).comap (addRoot k κ) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨D, hD, rfl⟩
    change addRoot k κ (of k κ D) ∈ degreePart k (rootKinds κ) n
    rw [addRoot_of]
    exact Submodule.subset_span ⟨D.addRoot, hD, rfl⟩
  exact h hx

/-- The projection onto the diagrams without root keeps the degree. -/
theorem dropRoot_mem_degreePart {n : ℕ} {x : TangleSpace k (rootKinds κ)}
    (hx : x ∈ degreePart k (rootKinds κ) n) : dropRoot k κ x ∈ degreePart k κ n := by
  have h : degreePart k (rootKinds κ) n ≤ (degreePart k κ n).comap (dropRoot k κ) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨D, hD, rfl⟩
    change dropRoot k κ (of k (rootKinds κ) D) ∈ degreePart k κ n
    rw [dropRoot_of]
    split_ifs with h0
    · exact Submodule.subset_span ⟨D.dropRoot h0, hD, rfl⟩
    · exact Submodule.zero_mem _
  exact h hx

/-- The sum of all mergings keeps the degree. -/
theorem fuseSum_mem_degreePart (s r : S) (hs : κ s = SiteKind.asterisk)
    (hr : κ r = SiteKind.asterisk) {n : ℕ} {x : TangleSpace k κ} (hx : x ∈ degreePart k κ n) :
    fuseSum κ s r hs hr x ∈ degreePart k κ n := by
  have h : degreePart k κ n ≤ (degreePart k κ n).comap (fuseSum κ s r hs hr) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨D, hD, rfl⟩
    change fuseSum κ s r hs hr (of k κ D) ∈ degreePart k κ n
    rw [fuseSum_of]
    refine Submodule.sum_mem _ fun q _ => Submodule.sum_mem _ fun v _ => ?_
    unfold fuseTerm
    split_ifs with h1 h2
    · exact Submodule.subset_span ⟨_, (fuse_degree D h1).trans hD, rfl⟩
    · exact Submodule.zero_mem _
    · exact Submodule.zero_mem _
  exact h hx

/-- Merging the roots into the legs of a colour keeps the degree. -/
theorem rootFuse_mem_degreePart (s : S) (hs : κ s = SiteKind.asterisk) {n : ℕ}
    {x : TangleSpace k (rootKinds κ)} (hx : x ∈ degreePart k (rootKinds κ) n) :
    rootFuse κ s hs x ∈ degreePart k κ n :=
  dropRoot_mem_degreePart κ (fuseSum_mem_degreePart (rootKinds κ) (some s) none _ _ hx)

/-- The graft adds the degrees. -/
theorem graft_mem_degreePart (s : S) (hs : κ s = SiteKind.asterisk) {d e : ℕ}
    {G : TangleSpace k (rootKinds κ)} (hG : G ∈ degreePart k (rootKinds κ) d)
    {h : TangleSpace k κ} (hh : h ∈ degreePart k κ e) :
    graft κ s hs G h ∈ degreePart k κ (d + e) := by
  rw [graft_apply]
  exact Submodule.sub_mem _
    (rootFuse_mem_degreePart κ s hs (SetLike.mul_mem_graded hG (addRoot_mem_degreePart κ hh)))
    (SetLike.mul_mem_graded (rootFuse_mem_degreePart κ s hs hG) hh)

end TangleSpace

end Jacobi

end
