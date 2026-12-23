import Canon.Lemmas.Jacobi.Forest.FuseForest
import Canon.Lemmas.Jacobi.Forest.FreePart
import Canon.Lemmas.Jacobi.Forest.WordRelations
import Canon.Lemmas.Jacobi.Forest.StarDefs
import Canon.Lemmas.Algebra.Lie.FreeGraded
import Canon.Lemmas.Jacobi.TangleSpace

/-!
# The star functional on the diagrams with free legs and one strand

Let `D` be a Jacobi diagram with free legs of `m` colours and legs on one strand `*`, without
cycles. A connected component of `D` with exactly one leg `l` on `*` is a tree rooted at `l`;
read from the root it is a Lie word `T_l` in the colours of its other legs, and so a
noncommutative polynomial in `m` variables, the brackets being read as commutators. The star
functional sends `D` to the product of these polynomials, in the order of the legs along `*`,
tensor the class, modulo the diagrams with a cycle, of the diagram made of the components of `D`
without a leg on `*`. A diagram with a cycle, or with two legs on `*` in one component, is sent
to zero. This respects the relations AS and IHX, and the relation STU on the strand `*`, which
becomes `[T_p, T_q] = T_p T_q - T_q T_p`: the star functional is a linear map on the space of
these diagrams.

## Main definitions

* `Jacobi.Forest.starLie k m`: the map of free Lie algebras that kills the letter `*`.
* `Jacobi.TangleDiagram.starFactor k D l`: the polynomial of the leg `l`.
* `Jacobi.TangleDiagram.starProduct k D`: the product of the polynomials of the legs on `*`.
* `Jacobi.TangleDiagram.freeClass k D`: the class of the components without a leg on `*`.
* `Jacobi.TangleDiagram.starValue k D`: the value of the star functional on the diagram `D`.
* `Jacobi.Forest.Phi k m`: the star functional.

## Main results

* `Jacobi.Forest.Phi_of`: the value of the star functional on the class of a diagram.
* `Jacobi.Forest.Phi_eq_zero_of_mem_starPart`: the star functional kills the span of the
  diagrams with a cycle or with two legs on `*` in one component.
-/

noncomputable section

open TensorProduct

namespace Jacobi

open TangleSpace TangleDiagram Diagram

namespace Forest

variable (k : Type*) [CommRing k] (m : ℕ)

/-- The map of Lie algebras from the free Lie algebra on the `m` colours and the letter `*` to
the free Lie algebra on the colours that kills the letter `*`. -/
def starLie : FreeLieAlgebra k (Fin m ⊕ Unit) →ₗ⁅k⁆ FreeLieAlgebra k (Fin m) :=
  FreeLieAlgebra.lift k (Sum.elim (FreeLieAlgebra.of k) fun _ => 0)

/-- The map that kills the letter `*` sends the letter of a colour to itself. -/
@[simp]
theorem starLie_of_inl (i : Fin m) :
    starLie k m (FreeLieAlgebra.of k (Sum.inl i)) = FreeLieAlgebra.of k i :=
  FreeLieAlgebra.lift_of_apply _ _

/-- The map that kills the letter `*` sends this letter to zero. -/
@[simp]
theorem starLie_of_inr (u : Unit) : starLie k m (FreeLieAlgebra.of k (Sum.inr u)) = 0 :=
  FreeLieAlgebra.lift_of_apply _ _

/-- The product of the values of a function over a list in which one entry is singled out, when
the function agrees with another one at the other entries. -/
theorem prod_map_append_cons {α A : Type*} [Monoid A] {L₁ L₂ : List α} {a : α} (f g : α → A)
    (h : ∀ x ∈ L₁ ++ L₂, g x = f x) :
    ((L₁ ++ a :: L₂).map g).prod = (L₁.map f).prod * g a * (L₂.map f).prod := by
  rw [List.map_append, List.map_cons, List.prod_append, List.prod_cons, mul_assoc,
    List.map_congr_left fun x hx => h x (List.mem_append_left _ hx),
    List.map_congr_left fun x hx => h x (List.mem_append_right _ hx)]

/-- The values of a function on the entries other than `q` of a list without `q`, taken as
elements of the subtype. -/
theorem map_filterMap_ne_of_eq {α β : Type*} [DecidableEq α] (q : α) (L : List α)
    (f : {l : α // l ≠ q} → β) (g : α → β) (hq : q ∉ L)
    (h : ∀ l : {l : α // l ≠ q}, l.1 ∈ L → f l = g l.1) :
    (L.filterMap fun l =>
      if h : l ≠ q then some (⟨l, h⟩ : {l : α // l ≠ q}) else none).map f = L.map g := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    have ha : a ≠ q := fun e => hq (e ▸ List.mem_cons_self ..)
    rw [List.filterMap_cons_some (dif_pos ha), List.map_cons, List.map_cons,
      h ⟨a, ha⟩ (List.mem_cons_self ..), ih (fun hh => hq (List.mem_cons_of_mem _ hh))
        fun l hl => h l (List.mem_cons_of_mem _ hl)]

end Forest

namespace TangleDiagram

/-- The product, over the legs at a site of a diagram in which two consecutive legs `p`, `q` of
that site are merged, of a function that agrees with a function of the legs of the diagram
except at the merged leg. -/
theorem prod_map_fuse_legs {S : Type} (D : TangleDiagram S) {p q : D.L} (hpq : p ≠ q) {s : S}
    {l₁ l₂ : List D.L} (hl : D.legs s = l₁ ++ p :: q :: l₂) {A : Type*} [Monoid A]
    (f : {l : D.L // l ≠ q} → A) (g : D.L → A)
    (h : ∀ l : {l : D.L // l ≠ q}, l.1 ∈ l₁ ++ l₂ → f l = g l.1) :
    (((D.fuse p q hpq).legs s).map f).prod = (l₁.map g).prod * f ⟨p, hpq⟩ * (l₂.map g).prod := by
  have hnd := D.legs_nodup s
  rw [hl] at hnd
  have hq₁ : q ∉ l₁ := fun hq =>
    List.disjoint_of_nodup_append hnd hq (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hq₂ : q ∉ l₂ := fun hq =>
    (List.nodup_cons.mp (List.nodup_cons.mp hnd.of_append_right).2).1 hq
  change (((D.legs s).filterMap fun l =>
    if h : l ≠ q then some (⟨l, h⟩ : {l : D.L // l ≠ q}) else none).map f).prod = _
  rw [hl, List.filterMap_append, List.filterMap_cons_some (dif_pos hpq),
    List.filterMap_cons_none (dif_neg (not_not.mpr rfl)), List.map_append, List.map_cons,
    Forest.map_filterMap_ne_of_eq q l₁ f g hq₁ fun l hl => h l (List.mem_append_left _ hl),
    Forest.map_filterMap_ne_of_eq q l₂ f g hq₂ fun l hl => h l (List.mem_append_right _ hl),
    List.prod_append, List.prod_cons, mul_assoc]

variable {S : Type}

/-- Exchanging two slots of a trivalent vertex keeps two legs on `*` in one component. -/
theorem HasDoubleStar.swapSlots {D : TangleDiagram (S ⊕ Unit)} (h : D.HasDoubleStar) (v : D.V)
    (i j : Fin 3) : (D.swapSlots v i j).HasDoubleStar := by
  obtain ⟨l, l', hne, hl, hl', hlink⟩ := h
  exact ⟨l, l', hne, hl, hl', hlink.conj_swap_slots v i j⟩

/-- The exchanges of an IHX relation keep two legs on `*` in one component. -/
theorem HasDoubleStar.ihxSwap {D : TangleDiagram (S ⊕ Unit)} (h : D.HasDoubleStar) (v w : D.V)
    (j : Fin 3) (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hj : j ≠ 0) :
    (D.ihxSwap v w j hD hj).HasDoubleStar := by
  obtain ⟨l, l', hne, hl, hl', hlink⟩ := h
  exact ⟨l, l', hne, hl, hl', hlink.conj_swap_ihx hD (by decide) hj⟩

/-- A leg of a site is still a leg of that site after two legs of the site are exchanged. -/
theorem mem_legs_permLegs_swap {D : TangleDiagram S} {p q : D.L} {s : S} (hp : p ∈ D.legs s)
    (hq : q ∈ D.legs s) {l : D.L} (hl : l ∈ D.legs s) :
    l ∈ (D.permLegs (Equiv.swap p q)).legs s := by
  refine List.mem_map.mpr ⟨Equiv.swap p q l, ?_, Equiv.swap_apply_self p q l⟩
  by_cases h1 : l = p
  · subst h1
    rwa [Equiv.swap_apply_left]
  · by_cases h2 : l = q
    · subst h2
      rwa [Equiv.swap_apply_right]
    · rwa [Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- Exchanging two legs on `*` keeps two legs on `*` in one component. -/
theorem HasDoubleStar.permLegs_swap {D : TangleDiagram (S ⊕ Unit)} (h : D.HasDoubleStar)
    {p q : D.L} (hp : p ∈ D.legs (Sum.inr ())) (hq : q ∈ D.legs (Sum.inr ())) :
    (D.permLegs (Equiv.swap p q)).HasDoubleStar := by
  obtain ⟨l, l', hne, hl, hl', hlink⟩ := h
  exact ⟨l, l', hne, mem_legs_permLegs_swap hp hq hl, mem_legs_permLegs_swap hp hq hl', hlink⟩

/-- If a diagram has two legs on `*` in one component, the diagram in which a leg is merged into
a leg on `*` has a cycle or again two legs on `*` in one component. -/
theorem HasDoubleStar.hasCycle_or_hasDoubleStar_fuse {D : TangleDiagram (S ⊕ Unit)}
    (h : D.HasDoubleStar) {p q : D.L} (hpq : p ≠ q) (hp : p ∈ D.legs (Sum.inr ())) :
    (D.fuse p q hpq).graph.HasCycle ∨ (D.fuse p q hpq).HasDoubleStar := by
  obtain ⟨a, b, hne, ha, hb, hlink⟩ := h
  have hmem : ∀ l : {l : D.L // l ≠ q}, l.1 ∈ D.legs (Sum.inr ()) →
      l ∈ (D.fuse p q hpq).legs (Sum.inr ()) := fun l hl =>
    List.mem_filterMap.mpr ⟨l.1, hl, dif_pos l.2⟩
  have key : ∀ b : D.L, b ∈ D.legs (Sum.inr ()) → b ≠ q →
      D.graph.Linked (Sum.inr b) (Sum.inr q) →
      (D.fuse p q hpq).graph.HasCycle ∨ (D.fuse p q hpq).HasDoubleStar := by
    intro b hb hbq hlink
    by_cases hbp : b = p
    · subst hbp
      exact Or.inl (hasCycle_fuse_of_linked D hpq hlink)
    · refine Or.inr ⟨⟨b, hbq⟩, ⟨p, hpq⟩, fun e => hbp (congrArg Subtype.val e), hmem _ hb,
        hmem _ hp, ?_⟩
      have h1 := linked_fuse D hpq hlink
      have h2 := linked_fuseVertex_inr D hpq
      rw [fuseVertex_inr_of_ne D hbq] at h1
      rw [fuseVertex_inr_of_ne D hpq] at h2
      exact h1.trans h2.symm
  by_cases haq : a = q
  · subst haq
    exact key b hb (Ne.symm hne) hlink.symm
  · by_cases hbq : b = q
    · subst hbq
      exact key a ha haq hlink
    · refine Or.inr ⟨⟨a, haq⟩, ⟨b, hbq⟩, fun e => hne (congrArg Subtype.val e), hmem _ ha,
        hmem _ hb, ?_⟩
      have h1 := linked_fuse D hpq hlink
      rwa [fuseVertex_inr_of_ne D haq, fuseVertex_inr_of_ne D hbq] at h1

variable (k : Type*) [CommRing k] {m : ℕ}

/-- The noncommutative polynomial of the leg `l` of a diagram with free legs of `m` colours and
legs on the strand `*`: the Lie word read from `l`, in which a leg on `*` counts for zero and a
free leg for its colour, with the brackets read as commutators. -/
def starFactor (D : TangleDiagram (Fin m ⊕ Unit)) (l : D.L) : FreeAlgebra k (Fin m) :=
  FreeLieAlgebra.toFreeAlgebra k (Fin m)
    (Forest.starLie k m (D.graph.word k D.site (Sum.inr l)))

/-- The product of the polynomials of the legs on `*`, in the order of the legs along `*`. -/
def starProduct (D : TangleDiagram (Fin m ⊕ Unit)) : FreeAlgebra k (Fin m) :=
  ((D.legs (Sum.inr ())).map (D.starFactor k)).prod

/-- The class, modulo the diagrams with a cycle, of the diagram with free legs made of the
connected components without a leg on `*`. -/
def freeClass (D : TangleDiagram (Fin m ⊕ Unit)) :
    TangleSpace k (fun _ : Fin m => SiteKind.asterisk) ⧸
      cyclePart k (fun _ : Fin m => SiteKind.asterisk) :=
  Submodule.mkQ _ (of k (fun _ : Fin m => SiteKind.asterisk) D.freePart)

/-- Identified diagrams have the same components without a leg on `*`. -/
theorem freeClass_iso {D E : TangleDiagram (Fin m ⊕ Unit)}
    (h : Iso (Forest.starMixedKinds m) D E) : E.freeClass k = D.freeClass k :=
  have h1 : of k (fun _ : Fin m => SiteKind.asterisk) E.freePart =
      of k (fun _ : Fin m => SiteKind.asterisk) D.freePart :=
    of_freePart_iso (Forest.starMixedKinds m) h
  congrArg (Submodule.mkQ (cyclePart k fun _ : Fin m => SiteKind.asterisk)) h1

/-- Exchanging two slots of a trivalent vertex joined to `*` does not change the class of the
components without a leg on `*`. -/
theorem freeClass_swapSlots_of_touches (D : TangleDiagram (Fin m ⊕ Unit)) (v : D.V)
    (i j : Fin 3) (h : D.Touches D.OnStar (Sum.inl v)) :
    (D.swapSlots v i j).freeClass k = D.freeClass k :=
  have h1 : of k (fun _ : Fin m => SiteKind.asterisk) (D.swapSlots v i j).freePart =
      of k (fun _ : Fin m => SiteKind.asterisk) D.freePart :=
    of_freePart_swapSlots_of_touches (Forest.starMixedKinds m) D v i j h
  congrArg (Submodule.mkQ (cyclePart k fun _ : Fin m => SiteKind.asterisk)) h1

/-- Exchanging two slots of a trivalent vertex not joined to `*` changes the sign of the class
of the components without a leg on `*`. -/
theorem freeClass_swapSlots_of_not_touches (D : TangleDiagram (Fin m ⊕ Unit)) (v : D.V)
    {i j : Fin 3} (hij : i ≠ j) (h : ¬ D.Touches D.OnStar (Sum.inl v)) :
    (D.swapSlots v i j).freeClass k = - D.freeClass k :=
  have h1 : of k (fun _ : Fin m => SiteKind.asterisk) (D.swapSlots v i j).freePart =
      - of k (fun _ : Fin m => SiteKind.asterisk) D.freePart :=
    of_freePart_swapSlots_of_not_touches (Forest.starMixedKinds m) D v hij h
  (congrArg (Submodule.mkQ (cyclePart k fun _ : Fin m => SiteKind.asterisk)) h1).trans
    (map_neg _ _)

/-- The exchanges of an IHX relation at a vertex joined to `*` do not change the class of the
components without a leg on `*`. -/
theorem freeClass_ihxSwap_of_touches (D : TangleDiagram (Fin m ⊕ Unit)) (v w : D.V) (j : Fin 3)
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hj : j ≠ 0)
    (h : D.Touches D.OnStar (Sum.inl v)) :
    (D.ihxSwap v w j hD hj).freeClass k = D.freeClass k :=
  have h1 : of k (fun _ : Fin m => SiteKind.asterisk) (D.ihxSwap v w j hD hj).freePart =
      of k (fun _ : Fin m => SiteKind.asterisk) D.freePart :=
    of_freePart_ihxSwap_of_touches (Forest.starMixedKinds m) D v w j hD hj h
  congrArg (Submodule.mkQ (cyclePart k fun _ : Fin m => SiteKind.asterisk)) h1

/-- The classes of the components without a leg on `*` of the three diagrams of an IHX relation
at a vertex not joined to `*` satisfy the relation. -/
theorem freeClass_ihx_of_not_touches (D : TangleDiagram (Fin m ⊕ Unit)) (v w : D.V)
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hvw : v ≠ w)
    (h : ¬ D.Touches D.OnStar (Sum.inl v)) :
    D.freeClass k = (D.ihxSwap v w 1 hD (by decide)).freeClass k +
      (D.ihxSwap v w 2 hD (by decide)).freeClass k :=
  have h1 : of k (fun _ : Fin m => SiteKind.asterisk) D.freePart =
      of k (fun _ : Fin m => SiteKind.asterisk) (D.ihxSwap v w 1 hD (by decide)).freePart +
        of k (fun _ : Fin m => SiteKind.asterisk) (D.ihxSwap v w 2 hD (by decide)).freePart :=
    of_freePart_ihx_of_not_touches (Forest.starMixedKinds m) D v w hD hvw h
  (congrArg (Submodule.mkQ (cyclePart k fun _ : Fin m => SiteKind.asterisk)) h1).trans
    (map_add _ _ _)

/-- Merging two legs on `*` does not change the class of the components without a leg on
`*`. -/
theorem freeClass_fuse (D : TangleDiagram (Fin m ⊕ Unit)) {p q : D.L} (hpq : p ≠ q)
    (hp : p ∈ D.legs (Sum.inr ())) (hq : q ∈ D.legs (Sum.inr ())) :
    (D.fuse p q hpq).freeClass k = D.freeClass k :=
  have h1 : of k (fun _ : Fin m => SiteKind.asterisk) (D.fuse p q hpq).freePart =
      of k (fun _ : Fin m => SiteKind.asterisk) D.freePart :=
    of_freePart_fuse (Forest.starMixedKinds m) D hpq hp hq
  congrArg (Submodule.mkQ (cyclePart k fun _ : Fin m => SiteKind.asterisk)) h1

/-- Exchanging two consecutive legs on `*` does not change the class of the components without
a leg on `*`. -/
theorem freeClass_permLegs (D : TangleDiagram (Fin m ⊕ Unit)) {l₁ l₂ : List D.L} {p q : D.L}
    (hl : D.legs (Sum.inr ()) = l₁ ++ p :: q :: l₂) :
    (D.permLegs (Equiv.swap p q)).freeClass k = D.freeClass k :=
  have h1 : of k (fun _ : Fin m => SiteKind.asterisk) (D.permLegs (Equiv.swap p q)).freePart =
      of k (fun _ : Fin m => SiteKind.asterisk) D.freePart :=
    of_freePart_permLegs (Forest.starMixedKinds m) D hl
  congrArg (Submodule.mkQ (cyclePart k fun _ : Fin m => SiteKind.asterisk)) h1

open Classical in
/-- The value of the star functional on a diagram with free legs of `m` colours and legs on the
strand `*`: zero if the diagram has a cycle, and otherwise the product of the polynomials of the
legs on `*` tensor the class of the components without a leg on `*`. -/
def starValue (D : TangleDiagram (Fin m ⊕ Unit)) :
    FreeAlgebra k (Fin m) ⊗[k] (TangleSpace k (fun _ : Fin m => SiteKind.asterisk) ⧸
      cyclePart k (fun _ : Fin m => SiteKind.asterisk)) :=
  if D.graph.HasCycle then 0 else D.starProduct k ⊗ₜ[k] D.freeClass k

variable {k}

/-- In a diagram without cycles, the polynomial of a leg whose component has another leg on `*`
vanishes. -/
theorem starFactor_eq_zero {D : TangleDiagram (Fin m ⊕ Unit)} (hD : ¬ D.graph.HasCycle)
    {l l' : D.L} (hne : l' ≠ l) (hl' : l' ∈ D.legs (Sum.inr ()))
    (h : D.graph.Linked (Sum.inr l) (Sum.inr l')) : D.starFactor k l = 0 := by
  have h0 : Forest.starLie k m (FreeLieAlgebra.of k (D.site l')) = 0 := by
    rw [D.site_eq_of_mem hl']
    exact Forest.starLie_of_inr k m ()
  have key := lieHom_lieWord_eq_zero_of_mem_leaves D.graph D.site (Forest.starLie k m)
    (mem_leaves_inr_of_linked hD h hne) h0
  unfold starFactor Diagram.word
  rw [key, map_zero]

/-- In a diagram without cycles that has two legs on `*` in one component, the product of the
polynomials of the legs on `*` vanishes. -/
theorem starProduct_eq_zero {D : TangleDiagram (Fin m ⊕ Unit)} (hD : ¬ D.graph.HasCycle)
    (h : D.HasDoubleStar) : D.starProduct k = 0 := by
  obtain ⟨l, l', hne, hl, hl', hlink⟩ := h
  exact List.prod_eq_zero
    (List.mem_map.mpr ⟨l, hl, starFactor_eq_zero hD (Ne.symm hne) hl' hlink⟩)

variable (k)

/-- The star functional vanishes on a diagram with a cycle or with two legs on `*` in one
component. -/
theorem starValue_eq_zero {D : TangleDiagram (Fin m ⊕ Unit)}
    (h : D.graph.HasCycle ∨ D.HasDoubleStar) : D.starValue k = 0 := by
  unfold starValue
  split_ifs with hc
  · rfl
  · rw [starProduct_eq_zero hc (h.resolve_left hc), zero_tmul]

/-- On a diagram without cycles, the value of the star functional is the product of the polynomials
of the legs on `*` tensor the class of the components without a leg on `*`. -/
theorem starValue_of_not_hasCycle {D : TangleDiagram (Fin m ⊕ Unit)} (h : ¬ D.graph.HasCycle) :
    D.starValue k = D.starProduct k ⊗ₜ[k] D.freeClass k :=
  if_neg h

/-! ### Identified diagrams -/

/-- Identified diagrams have the same value. -/
theorem starValue_iso {D E : TangleDiagram (Fin m ⊕ Unit)}
    (h : Iso (Forest.starMixedKinds m) D E) : E.starValue k = D.starValue k := by
  have hfree : E.freeClass k = D.freeClass k := freeClass_iso k h
  obtain ⟨f, g, hg, hl⟩ := h
  have hcyc : E.graph.HasCycle ↔ D.graph.HasCycle := by
    rw [hg]
    exact D.graph.hasCycle_map_isoEquiv_iff f g
  by_cases hD : D.graph.HasCycle
  · rw [starValue_eq_zero k (Or.inl hD), starValue_eq_zero k (Or.inl (hcyc.mpr hD))]
  · rw [starValue_of_not_hasCycle k hD, starValue_of_not_hasCycle k fun h => hD (hcyc.mp h),
      hfree]
    have hfac : ∀ l, E.starFactor k (g l) = D.starFactor k l := by
      intro l
      have hcard : Fintype.card (HalfEdge E.V E.L) = Fintype.card (HalfEdge D.V D.L) :=
        Fintype.card_congr (Diagram.isoEquiv f g).symm
      unfold starFactor Diagram.word
      rw [hcard, hg]
      exact congrArg _ (congrArg _ (D.graph.lieWord_map_isoEquiv k f g D.site E.site
        (site_of_iso g hl) _ (Sum.inr l)))
    have hlegs : E.legs (Sum.inr ()) = (D.legs (Sum.inr ())).map g := hl (Sum.inr ())
    have hprod : E.starProduct k = D.starProduct k := by
      unfold starProduct
      rw [hlegs, List.map_map]
      exact congrArg List.prod (List.map_congr_left fun l _ => hfac l)
    rw [hprod]

/-! ### The relation AS -/

/-- The star functional respects the relation AS. -/
theorem starValue_swapSlots (D : TangleDiagram (Fin m ⊕ Unit)) (v : D.V) {i j : Fin 3}
    (hij : i ≠ j) : (D.swapSlots v i j).starValue k = - D.starValue k := by
  by_cases hbad : D.graph.HasCycle ∨ D.HasDoubleStar
  · have hbad' : (D.swapSlots v i j).graph.HasCycle ∨ (D.swapSlots v i j).HasDoubleStar :=
      hbad.imp (hasCycle_conj_swap_slots_iff D.graph v i j).mpr fun h => h.swapSlots v i j
    rw [starValue_eq_zero k hbad, starValue_eq_zero k hbad', neg_zero]
  · obtain ⟨hD, hds⟩ := not_or.mp hbad
    have hE : ¬ (D.swapSlots v i j).graph.HasCycle := fun h =>
      hD ((hasCycle_conj_swap_slots_iff D.graph v i j).mp h)
    rw [starValue_of_not_hasCycle k hD, starValue_of_not_hasCycle k hE]
    have hfac : ∀ l : D.L, ¬ D.graph.Linked (Sum.inl v) (Sum.inr l) →
        (D.swapSlots v i j).starFactor k l = D.starFactor k l := fun l hl =>
      congrArg (fun u => FreeLieAlgebra.toFreeAlgebra k (Fin m) (Forest.starLie k m u))
        (word_conj_swap_slots_of_not_linked D.graph D.site v i j hl)
    by_cases ht : D.Touches D.OnStar (Sum.inl v)
    · have hfree : (D.swapSlots v i j).freeClass k = D.freeClass k :=
        freeClass_swapSlots_of_touches k D v i j ht
      obtain ⟨l₀, hl₀, hlink⟩ := ht
      have hl₀' : l₀ ∈ D.legs (Sum.inr ()) := hl₀
      have hfac₀ : (D.swapSlots v i j).starFactor k l₀ = - D.starFactor k l₀ :=
        (congrArg (fun u => FreeLieAlgebra.toFreeAlgebra k (Fin m) (Forest.starLie k m u))
          (word_conj_swap_slots_of_linked hD D.site v hij hlink)).trans
          (by rw [map_neg, map_neg]; rfl)
      obtain ⟨L₁, L₂, hsplit⟩ := List.append_of_mem hl₀'
      have hnd := D.legs_nodup (Sum.inr ())
      rw [hsplit] at hnd
      have hother : ∀ l ∈ L₁ ++ L₂,
          (D.swapSlots v i j).starFactor k l = D.starFactor k l := by
        intro l hl
        have hne : l₀ ≠ l := by
          rintro rfl
          rcases List.mem_append.mp hl with h1 | h2
          · exact List.disjoint_of_nodup_append hnd h1 (List.mem_cons_self ..)
          · exact (List.nodup_cons.mp hnd.of_append_right).1 h2
        have hmem : l ∈ D.legs (Sum.inr ()) := by
          rw [hsplit]
          rcases List.mem_append.mp hl with h1 | h2
          · exact List.mem_append_left _ h1
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
        exact hfac l fun hvl => hds ⟨l₀, l, hne, hl₀', hmem, hlink.symm.trans hvl⟩
      have hprodE : (D.swapSlots v i j).starProduct k =
          (L₁.map (D.starFactor k)).prod * (D.swapSlots v i j).starFactor k l₀ *
            (L₂.map (D.starFactor k)).prod := by
        change ((D.legs (Sum.inr ())).map ((D.swapSlots v i j).starFactor k)).prod = _
        rw [hsplit]
        exact Forest.prod_map_append_cons _ _ hother
      have hprodD : D.starProduct k =
          (L₁.map (D.starFactor k)).prod * D.starFactor k l₀ *
            (L₂.map (D.starFactor k)).prod := by
        unfold starProduct
        rw [hsplit]
        exact Forest.prod_map_append_cons _ _ fun _ _ => rfl
      rw [hprodE, hprodD, hfac₀, hfree, mul_neg, neg_mul, neg_tmul]
    · have hfree : (D.swapSlots v i j).freeClass k = - D.freeClass k :=
        freeClass_swapSlots_of_not_touches k D v hij ht
      have hprod : (D.swapSlots v i j).starProduct k = D.starProduct k :=
        congrArg List.prod
          (List.map_congr_left fun l hl => hfac l fun hvl => ht ⟨l, hl, hvl⟩)
      rw [hprod, hfree, tmul_neg]

/-! ### The relation IHX -/

/-- The star functional respects the relation IHX. -/
theorem starValue_ihx (D : TangleDiagram (Fin m ⊕ Unit)) (v w : D.V)
    (hp : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hvw : v ≠ w) :
    D.starValue k = (D.ihxSwap v w 1 hp (by decide)).starValue k +
      (D.ihxSwap v w 2 hp (by decide)).starValue k := by
  by_cases hbad : D.graph.HasCycle ∨ D.HasDoubleStar
  · have hbad' : ∀ (j : Fin 3) (hj : j ≠ 0), (D.ihxSwap v w j hp hj).graph.HasCycle ∨
        (D.ihxSwap v w j hp hj).HasDoubleStar := fun j hj =>
      hbad.imp (hasCycle_conj_swap_ihx_iff D.graph hvw hp hj).mpr fun h => h.ihxSwap v w j hp hj
    rw [starValue_eq_zero k hbad, starValue_eq_zero k (hbad' 1 (by decide)),
      starValue_eq_zero k (hbad' 2 (by decide)), add_zero]
  · obtain ⟨hD, hds⟩ := not_or.mp hbad
    have hE : ∀ (j : Fin 3) (hj : j ≠ 0), ¬ (D.ihxSwap v w j hp hj).graph.HasCycle :=
      fun j hj h => hD ((hasCycle_conj_swap_ihx_iff D.graph hvw hp hj).mp h)
    rw [starValue_of_not_hasCycle k hD, starValue_of_not_hasCycle k (hE 1 (by decide)),
      starValue_of_not_hasCycle k (hE 2 (by decide))]
    have hfac : ∀ (j : Fin 3) (hj : j ≠ 0) (l : D.L), ¬ D.graph.Linked (Sum.inl v) (Sum.inr l) →
        (D.ihxSwap v w j hp hj).starFactor k l = D.starFactor k l := fun j _ l hl =>
      congrArg (fun u => FreeLieAlgebra.toFreeAlgebra k (Fin m) (Forest.starLie k m u))
        (word_conj_swap_ihx_of_not_linked D.graph D.site hp j hl)
    by_cases ht : D.Touches D.OnStar (Sum.inl v)
    · have hfree : ∀ (j : Fin 3) (hj : j ≠ 0),
          (D.ihxSwap v w j hp hj).freeClass k = D.freeClass k := fun j hj =>
        freeClass_ihxSwap_of_touches k D v w j hp hj ht
      obtain ⟨l₀, hl₀, hlink⟩ := ht
      have hl₀' : l₀ ∈ D.legs (Sum.inr ()) := hl₀
      have hfac₀ : D.starFactor k l₀ = (D.ihxSwap v w 1 hp (by decide)).starFactor k l₀ +
          (D.ihxSwap v w 2 hp (by decide)).starFactor k l₀ :=
        (congrArg (fun u => FreeLieAlgebra.toFreeAlgebra k (Fin m) (Forest.starLie k m u))
          (word_conj_swap_ihx_of_linked hD D.site hvw hp hlink)).trans
          (by rw [map_add, map_add]; rfl)
      obtain ⟨L₁, L₂, hsplit⟩ := List.append_of_mem hl₀'
      have hnd := D.legs_nodup (Sum.inr ())
      rw [hsplit] at hnd
      have hother : ∀ (j : Fin 3) (hj : j ≠ 0), ∀ l ∈ L₁ ++ L₂,
          (D.ihxSwap v w j hp hj).starFactor k l = D.starFactor k l := by
        intro j hj l hl
        have hne : l₀ ≠ l := by
          rintro rfl
          rcases List.mem_append.mp hl with h1 | h2
          · exact List.disjoint_of_nodup_append hnd h1 (List.mem_cons_self ..)
          · exact (List.nodup_cons.mp hnd.of_append_right).1 h2
        have hmem : l ∈ D.legs (Sum.inr ()) := by
          rw [hsplit]
          rcases List.mem_append.mp hl with h1 | h2
          · exact List.mem_append_left _ h1
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
        exact hfac j hj l fun hvl => hds ⟨l₀, l, hne, hl₀', hmem, hlink.symm.trans hvl⟩
      have hprodE : ∀ (j : Fin 3) (hj : j ≠ 0), (D.ihxSwap v w j hp hj).starProduct k =
          (L₁.map (D.starFactor k)).prod * (D.ihxSwap v w j hp hj).starFactor k l₀ *
            (L₂.map (D.starFactor k)).prod := by
        intro j hj
        change ((D.legs (Sum.inr ())).map ((D.ihxSwap v w j hp hj).starFactor k)).prod = _
        rw [hsplit]
        exact Forest.prod_map_append_cons _ _ (hother j hj)
      have hprodD : D.starProduct k =
          (L₁.map (D.starFactor k)).prod * D.starFactor k l₀ *
            (L₂.map (D.starFactor k)).prod := by
        unfold starProduct
        rw [hsplit]
        exact Forest.prod_map_append_cons _ _ fun _ _ => rfl
      rw [hprodE 1 (by decide), hprodE 2 (by decide), hprodD, hfac₀, hfree 1 (by decide),
        hfree 2 (by decide), mul_add, add_mul, add_tmul]
    · have hprod : ∀ (j : Fin 3) (hj : j ≠ 0),
          (D.ihxSwap v w j hp hj).starProduct k = D.starProduct k := fun j hj =>
        congrArg List.prod
          (List.map_congr_left fun l hl => hfac j hj l fun hvl => ht ⟨l, hl, hvl⟩)
      rw [hprod 1 (by decide), hprod 2 (by decide), freeClass_ihx_of_not_touches k D v w hp hvw ht,
        tmul_add]

/-! ### The relation STU on the strand `*` -/

/-- The star functional respects the relation STU for two consecutive legs on `*`. -/
theorem starValue_stu (D : TangleDiagram (Fin m ⊕ Unit)) {l₁ l₂ : List D.L} {p q : D.L}
    (hpq : p ≠ q) (hl : D.legs (Sum.inr ()) = l₁ ++ p :: q :: l₂) :
    (D.fuse p q hpq).starValue k =
      D.starValue k - (D.permLegs (Equiv.swap p q)).starValue k := by
  have hp : p ∈ D.legs (Sum.inr ()) := by
    rw [hl]
    exact List.mem_append_right _ (List.mem_cons_self ..)
  have hq : q ∈ D.legs (Sum.inr ()) := by
    rw [hl]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  by_cases hbad : D.graph.HasCycle ∨ D.HasDoubleStar
  · have hF : (D.fuse p q hpq).graph.HasCycle ∨ (D.fuse p q hpq).HasDoubleStar := by
      rcases hbad with h | h
      · exact Or.inl (hasCycle_fuse D hpq h)
      · exact h.hasCycle_or_hasDoubleStar_fuse hpq hp
    have hP : (D.permLegs (Equiv.swap p q)).graph.HasCycle ∨
        (D.permLegs (Equiv.swap p q)).HasDoubleStar :=
      hbad.imp id fun h => h.permLegs_swap hp hq
    rw [starValue_eq_zero k hbad, starValue_eq_zero k hF, starValue_eq_zero k hP, sub_zero]
  · obtain ⟨hD, hds⟩ := not_or.mp hbad
    have hpq' : ¬ D.graph.Linked (Sum.inr p) (Sum.inr q) := fun h =>
      hds ⟨p, q, hpq, hp, hq, h⟩
    have hF := not_hasCycle_fuse D hpq hD hpq'
    have hP : ¬ (D.permLegs (Equiv.swap p q)).graph.HasCycle := hD
    rw [starValue_of_not_hasCycle k hF, starValue_of_not_hasCycle k hD,
      starValue_of_not_hasCycle k hP, freeClass_fuse k D hpq hp hq, freeClass_permLegs k D hl,
      ← sub_tmul]
    have hnd := D.legs_nodup (Sum.inr ())
    rw [hl] at hnd
    have hp₁ : p ∉ l₁ := fun h =>
      List.disjoint_of_nodup_append hnd h (List.mem_cons_self ..)
    have hq₁ : q ∉ l₁ := fun h =>
      List.disjoint_of_nodup_append hnd h (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hp₂ : p ∉ l₂ := fun h =>
      (List.nodup_cons.mp hnd.of_append_right).1 (List.mem_cons_of_mem _ h)
    have hq₂ : q ∉ l₂ := fun h =>
      (List.nodup_cons.mp (List.nodup_cons.mp hnd.of_append_right).2).1 h
    have hsite : D.site p = D.site q :=
      (D.site_eq_of_mem hp).trans (D.site_eq_of_mem hq).symm
    have hfacP : ∀ l, (D.permLegs (Equiv.swap p q)).starFactor k l = D.starFactor k l :=
      fun l => congrArg (fun c : D.L → Fin m ⊕ Unit => FreeLieAlgebra.toFreeAlgebra k (Fin m)
        (Forest.starLie k m (D.graph.word k c (Sum.inr l))))
        (funext (permLegs_swap_site D hsite))
    have hfix : ∀ L : List D.L, p ∉ L → q ∉ L → L.map (Equiv.swap p q) = L := fun L h1 h2 =>
      (List.map_congr_left fun x hx => Equiv.swap_apply_of_ne_of_ne
        (ne_of_mem_of_not_mem hx h1) (ne_of_mem_of_not_mem hx h2)).trans (List.map_id L)
    have hprodP : (D.permLegs (Equiv.swap p q)).starProduct k =
        (l₁.map (D.starFactor k)).prod * (D.starFactor k q * D.starFactor k p) *
          (l₂.map (D.starFactor k)).prod := by
      have e : (D.permLegs (Equiv.swap p q)).starProduct k =
          (((D.legs (Sum.inr ())).map (Equiv.swap p q)).map (D.starFactor k)).prod :=
        congrArg (fun f => (((D.legs (Sum.inr ())).map (Equiv.swap p q)).map f).prod)
          (funext hfacP)
      rw [e, hl, List.map_append, List.map_cons, List.map_cons, Equiv.swap_apply_left,
        Equiv.swap_apply_right, hfix l₁ hp₁ hq₁, hfix l₂ hp₂ hq₂, List.map_append,
        List.map_cons, List.map_cons, List.prod_append, List.prod_cons, List.prod_cons]
      simp only [mul_assoc]
    have hprodD : D.starProduct k =
        (l₁.map (D.starFactor k)).prod * (D.starFactor k p * D.starFactor k q) *
          (l₂.map (D.starFactor k)).prod := by
      unfold starProduct
      rw [hl, List.map_append, List.map_cons, List.map_cons, List.prod_append, List.prod_cons,
        List.prod_cons]
      simp only [mul_assoc]
    have hother : ∀ l : {l : D.L // l ≠ q}, l.1 ∈ l₁ ++ l₂ →
        (D.fuse p q hpq).starFactor k l = D.starFactor k l.1 := by
      intro l hmem
      have hstar : l.1 ∈ D.legs (Sum.inr ()) := by
        rw [hl]
        rcases List.mem_append.mp hmem with h1 | h2
        · exact List.mem_append_left _ h1
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h2))
      have hlp : l.1 ≠ p := by
        intro e
        rcases List.mem_append.mp hmem with h1 | h2
        · exact hp₁ (e ▸ h1)
        · exact hp₂ (e ▸ h2)
      exact congrArg (fun u => FreeLieAlgebra.toFreeAlgebra k (Fin m) (Forest.starLie k m u))
        (word_fuse_inr D hpq k hD hpq' D.site (D.fuse p q hpq).site (fuse_site D hpq) l
          (fun h => hds ⟨l.1, p, hlp, hstar, hp, h⟩) (fun h => hds ⟨l.1, q, l.2, hstar, hq, h⟩))
    have hfac₀ : (D.fuse p q hpq).starFactor k ⟨p, hpq⟩ =
        D.starFactor k p * D.starFactor k q - D.starFactor k q * D.starFactor k p :=
      (congrArg (fun u => FreeLieAlgebra.toFreeAlgebra k (Fin m) (Forest.starLie k m u))
        (word_fuse_leg D hpq k hD hpq' D.site (D.fuse p q hpq).site (fuse_site D hpq))).trans
        (by rw [LieHom.map_lie, FreeLieAlgebra.toFreeAlgebra_lie]; rfl)
    have hprodF : (D.fuse p q hpq).starProduct k =
        (l₁.map (D.starFactor k)).prod * (D.fuse p q hpq).starFactor k ⟨p, hpq⟩ *
          (l₂.map (D.starFactor k)).prod :=
      prod_map_fuse_legs D hpq hl _ _ hother
    rw [hprodF, hprodD, hprodP, hfac₀, mul_sub, sub_mul]

end TangleDiagram

namespace Forest

variable (k : Type*) [CommRing k] (m : ℕ)

/-- **The star functional** on the space of Jacobi diagrams with free legs of `m` colours and
legs on one strand `*`: a diagram without cycles is sent to the product, along `*`, of the
noncommutative polynomials of the Lie words read from its legs on `*`, tensor the class, modulo
the diagrams with a cycle, of its components without a leg on `*`; a diagram with a cycle is
sent to zero, and so is a diagram with two legs on `*` in one component. -/
def Phi : TangleSpace k (starMixedKinds m) →ₗ[k]
    FreeAlgebra k (Fin m) ⊗[k] (TangleSpace k (fun _ : Fin m => SiteKind.asterisk) ⧸
      cyclePart k (fun _ : Fin m => SiteKind.asterisk)) :=
  TangleSpace.lift (k := k) (κ := starMixedKinds m) (TangleDiagram.starValue k)
    (fun _ _ h => starValue_iso k h)
    (fun D v _ _ hij => starValue_swapSlots k D v hij)
    (fun D v w hD hvw => starValue_ihx k D v w hD hvw)
    (fun D s _ _ _ _ hpq hs hl => by
      rcases s with i | ⟨⟩
      · rcases hs with h | h
        · exact absurd h (show SiteKind.asterisk ≠ SiteKind.interval by decide)
        · exact absurd h (show SiteKind.asterisk ≠ SiteKind.circle by decide)
      · exact starValue_stu k D hpq hl)
    (fun _ s _ hs _ => by
      rcases s with i | u
      · exact absurd hs (show SiteKind.asterisk ≠ SiteKind.circledAsterisk by decide)
      · exact absurd hs (show SiteKind.interval ≠ SiteKind.circledAsterisk by decide))

/-- The value of the star functional on the class of a diagram. -/
@[simp]
theorem Phi_of (D : TangleDiagram (Fin m ⊕ Unit)) :
    Phi k m (of k (starMixedKinds m) D) = D.starValue k :=
  TangleSpace.lift_of ..

variable {m}

/-- The star functional kills the diagrams with a cycle. -/
theorem Phi_of_hasCycle {D : TangleDiagram (Fin m ⊕ Unit)} (h : D.graph.HasCycle) :
    Phi k m (of k (starMixedKinds m) D) = 0 := by
  rw [Phi_of, starValue_eq_zero k (Or.inl h)]

/-- The star functional kills the diagrams with two legs on `*` in one component. -/
theorem Phi_of_hasDoubleStar {D : TangleDiagram (Fin m ⊕ Unit)} (h : D.HasDoubleStar) :
    Phi k m (of k (starMixedKinds m) D) = 0 := by
  rw [Phi_of, starValue_eq_zero k (Or.inr h)]

/-- The value of the star functional on the class of a diagram without cycles. -/
theorem Phi_of_not_hasCycle {D : TangleDiagram (Fin m ⊕ Unit)} (h : ¬ D.graph.HasCycle) :
    Phi k m (of k (starMixedKinds m) D) = D.starProduct k ⊗ₜ[k] D.freeClass k := by
  rw [Phi_of, starValue_of_not_hasCycle k h]

/-- The star functional kills the span of the diagrams with a cycle or with two legs on `*` in
one component. -/
theorem Phi_eq_zero_of_mem_starPart {x : TangleSpace k (starMixedKinds m)}
    (hx : x ∈ starPart k (starMixedKinds m)) : Phi k m x = 0 := by
  refine Submodule.span_induction (p := fun x _ => Phi k m x = 0) ?_ (map_zero _)
    (fun x y _ _ hx hy => by rw [map_add, hx, hy, add_zero])
    (fun r x _ hx => by rw [map_smul, hx, smul_zero]) hx
  rintro _ ⟨D, hD, rfl⟩
  rw [Phi_of, starValue_eq_zero k hD]

/-- The span of the diagrams with a cycle or with two legs on `*` in one component lies in the
kernel of the star functional. -/
theorem starPart_le_ker_Phi : starPart k (starMixedKinds m) ≤ LinearMap.ker (Phi k m) :=
  fun _ hx => LinearMap.mem_ker.mpr (Phi_eq_zero_of_mem_starPart k hx)

end Forest

end Jacobi

end
