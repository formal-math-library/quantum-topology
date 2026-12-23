import Canon.Lemmas.Diagram.ComponentEquiv
import Canon.Lemmas.Diagram.Raw.Relabel
import Canon.Lemmas.Diagram.SaddleLabels
import Canon.Lemmas.LinkPoly.KauffmanIso
import Canon.Lemmas.Links.Proofs.Diagram.LabelledChain
import Canon.Lemmas.Links.Proofs.Diagram.SaddleCode
import Canon.Published.LinkMovie.LabelledStep

/-!
# Saddles between labelled link diagrams

`Published.LinkMovie.IsMerge` merges two components of an oriented link diagram with labelled
components: an arc of each of them is cut and the ends are joined crosswise, or a component without
crossings disappears in the other one. The saddles of `Diagram.PD.IsLabelledStep` replace one
smoothing of a crossing by the other one. This file shows that these are the same saddles, up to
relabellings of the codes.

## Main results

* `Published.Links.LabelledSaddle.exists_merges_of_isMerge`: up to relabellings, the two sides of a
  merge are the two smoothings of a crossing, in either order.
* `Published.Links.LabelledSaddle.IsSaddle.isMerge`: if one smoothing of a crossing is replaced by
  the other one and two labelled components merge, then this is a merge.
-/

open Diagram Diagram.PD

namespace Published.Links.LabelledSaddle

open LinkDiagram LinkMovie LabelledDiagram

variable {ι : Type*}

/-- The label of a component with crossings is not the label of a component without crossings. -/
theorem label_notMem_circleLabels (X : Labelled ι) (d : X.code.Dart) :
    X.label (X.code.componentOf d) ∉ circleLabels X := by
  rintro ⟨l, h⟩
  exact X.code.componentOf_ne_loopComponent d l (X.label_injective h.symm)

/-- The labels of the components without crossings are as many as these components. -/
theorem card_circleLabels (X : Labelled ι) : Nat.card (circleLabels X) = X.code.loops := by
  refine (Nat.card_congr (Equiv.ofInjective _
    (X.label_injective.comp X.code.loopComponent_injective)).symm).trans ?_
  exact Nat.card_fin _

/-- The labelled diagram `X` on a relabelling of its code, where the components without crossings
are numbered by `ℓ`. -/
noncomputable def rename (X : Labelled ι) {D : PD} {e : D.Crossing ≃ X.code.Crossing}
    {r : D.Crossing → ZMod 4} (h : D.IsIsoVia X.code e r) (ℓ : Fin D.loops ≃ circleLabels X) :
    LabelledCode ι where
  code := D
  orient :=
    { out := fun d => X.orientation.out (h.dartEquiv d)
      out_edge := fun d => by rw [← h.edge_dartEquiv, X.orientation.out_edge]
      out_opp := fun d => by rw [← h.opp_dartEquiv, X.orientation.out_opp]
      loopDir := fun _ => true }
  label := Sum.elim (Quotient.lift (fun d => X.label (X.code.componentOf (h.dartEquiv d)))
    fun d d' hd => congrArg X.label ((h.componentOf_dartEquiv_eq_iff d d').2
      ((D.componentOf_eq_iff_rel d d').2 hd))) fun l => (ℓ l).1
  label_injective C C' hC := by
    obtain ⟨d, rfl⟩ | ⟨l, rfl⟩ := D.exists_eq_componentOf_or_loopComponent C <;>
      obtain ⟨d', rfl⟩ | ⟨l', rfl⟩ := D.exists_eq_componentOf_or_loopComponent C'
    · exact (h.componentOf_dartEquiv_eq_iff d d').1 (X.label_injective hC)
    · exact absurd (Set.mem_of_eq_of_mem hC (ℓ l').2) (label_notMem_circleLabels X _)
    · exact absurd (Set.mem_of_eq_of_mem hC.symm (ℓ l).2) (label_notMem_circleLabels X _)
    · exact congrArg D.loopComponent (ℓ.injective (Subtype.ext hC))

/-- The labelled diagram on the relabelled code is a relabelling of the labelled diagram. -/
theorem iso_rename (X : Labelled ι) {D : PD} {e : D.Crossing ≃ X.code.Crossing}
    {r : D.Crossing → ZMod 4} (h : D.IsIsoVia X.code e r) (ℓ : Fin D.loops ≃ circleLabels X) :
    (equiv (rename X h ℓ)).Iso X := by
  refine ⟨h.1, e, r, h.2.1, h.2.2, Set.Subset.antisymm ?_ ?_, fun _ _ => rfl, fun _ _ => rfl⟩
  · rintro _ ⟨C, rfl⟩
    obtain ⟨d, rfl⟩ | ⟨l, rfl⟩ := D.exists_eq_componentOf_or_loopComponent C
    · exact ⟨_, rfl⟩
    · obtain ⟨k, hk⟩ := (ℓ l).2
      exact ⟨_, hk⟩
  · rintro _ ⟨C, rfl⟩
    obtain ⟨d, rfl⟩ | ⟨l, rfl⟩ := X.code.exists_eq_componentOf_or_loopComponent C
    · refine ⟨D.componentOf (h.dartEquiv.symm d), ?_⟩
      change X.label (X.code.componentOf (h.dartEquiv (h.dartEquiv.symm d))) = _
      rw [Equiv.apply_symm_apply]
    · refine ⟨D.loopComponent (ℓ.symm ⟨_, l, rfl⟩), ?_⟩
      change (ℓ (ℓ.symm ⟨_, l, rfl⟩)).1 = _
      rw [Equiv.apply_symm_apply]

/-- A numbering of a subset of a finite set extends to the set, where the elements of the subset
come first. -/
theorem exists_numbering {S C : Set ι} (hS : S.Finite) (hC : C ⊆ S) {a n : ℕ} (γ : Fin a ≃ C)
    (h : a + n = Nat.card S) : ∃ g : Fin (a + n) ≃ S,
      (∀ l : Fin a, (g (Fin.castAdd n l) : ι) = γ l) ∧ ∀ l, a ≤ l.1 → (g l : ι) ∉ C := by
  have := hS.to_subtype
  obtain ⟨g, h₁, h₂⟩ := exists_equiv_castAdd (X := S) (P := fun x => x.1 ∈ C)
    (Q := fun _ => True) (b := n) (fun _ _ => trivial)
    (γ.trans (Equiv.subtypeSubtypeEquivSubtype fun {x} => @hC x).symm)
    (h.trans (Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial)).symm)
  exact ⟨g.trans (Equiv.subtypeUnivEquiv fun _ => trivial),
    fun l => congrArg Subtype.val (h₁ l), h₂⟩

/-- The labelled smoothings of the crossing `c` of `Q` differ by a saddle that merges the
components `i` and `j` of the smoothing `!b` into the component `i` of the smoothing `b`. -/
structure IsSaddle (Q : PD) (c : Q.Crossing) (b : Bool) (i j : ι)
    (o : (Q.resolve c !b).Orientation) (o' : (Q.resolve c b).Orientation)
    (lab : (Q.resolve c !b).Component → ι) (lab' : (Q.resolve c b).Component → ι) : Prop where
  out : o'.out = o.out
  ne : i ≠ j
  dart (u : (Q.resolve c b).Dart) : lab ((Q.resolve c !b).componentOf u) =
      lab' ((Q.resolve c b).componentOf u) ∨ lab ((Q.resolve c !b).componentOf u) = j ∧
        lab' ((Q.resolve c b).componentOf u) = i
  loop (l : Fin Q.loops) : lab ((Q.resolve c !b).loopComponent (Fin.castAdd _ l)) =
      lab' ((Q.resolve c b).loopComponent (Fin.castAdd _ l)) ∨
        lab ((Q.resolve c !b).loopComponent (Fin.castAdd _ l)) = j ∧
          lab' ((Q.resolve c b).loopComponent (Fin.castAdd _ l)) = i
  gone (C : (Q.resolve c b).Component) : lab' C ≠ j
  touch (C : (Q.resolve c !b).Component) : TouchesSaddle Q c (!b) C → lab C = i ∨ lab C = j
  left : ∃ C, TouchesSaddle Q c (!b) C ∧ lab C = i
  right : ∃ C, TouchesSaddle Q c (!b) C ∧ lab C = j
  touch' (C : (Q.resolve c b).Component) : TouchesSaddle Q c b C → lab' C = i

/-- Let the smoothings of a crossing be relabellings of the codes of two labelled diagrams, where
the components with crossings have the labels that a merge of `i` and `j` gives them. Then the
components without crossings can be numbered in such a way that the diagrams differ by a saddle. -/
theorem exists_isSaddle {X Y : Labelled ι} {i j : ι} (hij : i ≠ j) {Q : PD} {c : Q.Crossing}
    {b : Bool} {e : (Q.resolve c b).Crossing ≃ X.code.Crossing}
    {r : (Q.resolve c b).Crossing → ZMod 4} (hX : (Q.resolve c !b).IsIsoVia X.code e r)
    {e' : (Q.resolve c b).Crossing ≃ Y.code.Crossing} {r' : (Q.resolve c b).Crossing → ZMod 4}
    (hY : (Q.resolve c b).IsIsoVia Y.code e' r')
    (hout : ∀ u : (Q.resolve c b).Dart,
      Y.orientation.out (hY.dartEquiv u) = X.orientation.out (hX.dartEquiv u))
    (hlab : ∀ u : (Q.resolve c b).Dart, X.label (X.code.componentOf (hX.dartEquiv u)) = j ∧
        Y.label (Y.code.componentOf (hY.dartEquiv u)) = i ∨
      X.label (X.code.componentOf (hX.dartEquiv u)) ≠ j ∧
        Y.label (Y.code.componentOf (hY.dartEquiv u)) =
          X.label (X.code.componentOf (hX.dartEquiv u)))
    (hT : ∀ u : (Q.resolve c b).Dart, (Q.edge (Q.resolveDart c b u)).1 = c →
      X.label (X.code.componentOf (hX.dartEquiv u)) = i ∨
        X.label (X.code.componentOf (hX.dartEquiv u)) = j)
    (hL : ∀ t, t = i ∨ t = j → t ∈ circleLabels X ∨ ∃ u : (Q.resolve c b).Dart,
      (Q.edge (Q.resolveDart c b u)).1 = c ∧ X.label (X.code.componentOf (hX.dartEquiv u)) = t)
    (hl : Q.loops = Nat.card (circleLabels X \ {i, j} : Set ι))
    (hS : circleLabels Y \ {i} = circleLabels X \ {i, j}) :
    ∃ ℓ ℓ', IsSaddle Q c b i j (rename X hX ℓ).orient (rename Y hY ℓ').orient
      (rename X hX ℓ).label (rename Y hY ℓ').label := by
  classical
  have hfX : (circleLabels X).Finite := Set.finite_range _
  have hfY : (circleLabels Y).Finite := Set.finite_range _
  set C : Set ι := circleLabels X \ {i, j} with hC
  have : Finite C := (hfX.subset Set.sdiff_subset).to_subtype
  let γ : Fin Q.loops ≃ C := (Finite.equivFinOfCardEq hl.symm).symm
  obtain ⟨ℓ, h₁, h₂⟩ := exists_numbering hfX Set.sdiff_subset γ
    (hX.1.trans (card_circleLabels X).symm)
  obtain ⟨ℓ', h₁', h₂'⟩ := exists_numbering hfY (hS ▸ Set.sdiff_subset) γ
    (hY.1.trans (card_circleLabels Y).symm)
  have hmem : ∀ t, t = i ∨ t = j → t ∉ C := fun t ht h => h.2 ht
  have hX' : ∀ l, Q.loops ≤ l.1 → (ℓ l : ι) = i ∨ (ℓ l : ι) = j := fun l hl => by
    by_contra h
    exact h₂ l hl ⟨(ℓ l).2, h⟩
  have hY' : ∀ l, Q.loops ≤ l.1 → (ℓ' l : ι) = i := fun l hl => by
    by_contra h
    exact h₂' l hl (hS ▸ ⟨(ℓ' l).2, h⟩)
  have key : ∀ t, t = i ∨ t = j → ∃ C, TouchesSaddle Q c (!b) C ∧ (rename X hX ℓ).label C = t := by
    intro t ht
    obtain h | ⟨u, hu, h⟩ := hL t ht
    · refine ⟨_, .inr ⟨ℓ.symm ⟨t, h⟩, ?_, rfl⟩, congrArg Subtype.val (ℓ.apply_symm_apply ⟨t, h⟩)⟩
      by_contra! hlt
      have h' := (congrArg Subtype.val (ℓ.apply_symm_apply ⟨t, h⟩)).symm.trans (h₁ ⟨_, hlt⟩)
      exact hmem t ht (Set.mem_of_eq_of_mem h' (γ _).2)
    · exact ⟨_, .inl ⟨u, hu, rfl⟩, h⟩
  refine ⟨ℓ, ℓ', ⟨funext hout, hij, fun u => ?_, fun l => ?_, fun C => ?_, fun C => ?_,
    key i (.inl rfl), key j (.inr rfl), fun C => ?_⟩⟩
  · obtain ⟨h, h'⟩ | ⟨-, h⟩ := hlab u
    · exact .inr ⟨h, h'⟩
    · exact .inl h.symm
  · exact .inl ((h₁ l).trans (h₁' l).symm)
  · obtain ⟨u, rfl⟩ | ⟨l, rfl⟩ := (Q.resolve c b).exists_eq_componentOf_or_loopComponent C
    · obtain ⟨-, h⟩ | ⟨h', h⟩ := hlab u
      · exact h.trans_ne hij
      · exact h.trans_ne h'
    · exact fun h => hmem j (.inr rfl) (hS ▸ ⟨Set.mem_of_eq_of_mem h.symm (ℓ' l).2, hij.symm⟩)
  · rintro (⟨u, hu, rfl⟩ | ⟨l, hl, rfl⟩)
    · exact hT u hu
    · exact hX' l hl
  · rintro (⟨u, hu, rfl⟩ | ⟨l, hl, rfl⟩)
    · obtain ⟨-, h⟩ | ⟨h', h⟩ := hlab u
      · exact h
      · exact h.trans ((hT u hu).resolve_right h')
    · exact hY' l hl

/-- A saddle merges the components `i` and `j` of `X` into the component `i` of `Y`, when it is
read forwards for `b = true` and backwards for `b = false`. -/
def Merges : Bool → ι → ι → LabelledCode ι → LabelledCode ι → Prop
  | true, i, j, X, Y => IsLabelledStep (.merge i j) X Y
  | false, i, j, X, Y => IsLabelledStep (.split i j) Y X

/-- Two smoothings of a crossing that differ by a saddle are related by a merge or a split. -/
theorem IsSaddle.merges {Q : PD} {c : Q.Crossing} {b : Bool} {i j : ι}
    {o : (Q.resolve c !b).Orientation} {o' : (Q.resolve c b).Orientation}
    {lab : (Q.resolve c !b).Component → ι} {lab' : (Q.resolve c b).Component → ι}
    (h : IsSaddle Q c b i j o o' lab lab') (hlab : Function.Injective lab)
    (hlab' : Function.Injective lab') : Merges b i j ⟨_, o, lab, hlab⟩ ⟨_, o', lab', hlab'⟩ := by
  have hQ := KhovanovB.isMergeSplit_of_isPlanar Q.isPlanar
  cases b
  · exact .split Q hQ c o' o h.out.symm lab' hlab' lab hlab i j h.ne
      (fun u => (h.dart u).imp Eq.symm And.symm) (fun l => (h.loop l).imp Eq.symm And.symm) h.gone
      h.touch h.left h.right h.touch'
  · exact .merge Q hQ c o o' h.out lab hlab lab' hlab' i j h.ne h.dart h.loop h.gone h.touch h.left
      h.right h.touch'

/-- The merges and splits are the saddles between the two smoothings of a crossing. -/
theorem merges_iff {b : Bool} {i j : ι} {X Y : LabelledCode ι} : Merges b i j X Y ↔
    ∃ (Q : PD) (c : Q.Crossing) (o : (Q.resolve c !b).Orientation)
      (o' : (Q.resolve c b).Orientation) (lab : (Q.resolve c !b).Component → ι)
      (lab' : (Q.resolve c b).Component → ι) (hlab : Function.Injective lab)
      (hlab' : Function.Injective lab'), IsSaddle Q c b i j o o' lab lab' ∧
        X = ⟨_, o, lab, hlab⟩ ∧ Y = ⟨_, o', lab', hlab'⟩ := by
  constructor
  · intro h
    cases b
    · obtain _ | _ | _ | _ | ⟨Q, hQ, c, o', o, ho, lab', hlab', lab, hlab, _, _, hij, hd, hl, h₁,
        h₂, h₃, h₄, h₅⟩ := h
      exact ⟨Q, c, o, o', lab, lab', hlab, hlab', ⟨ho.symm, hij,
        fun u => (hd u).imp Eq.symm And.symm, fun l => (hl l).imp Eq.symm And.symm, h₁, h₂, h₃, h₄,
        h₅⟩, rfl, rfl⟩
    · obtain _ | _ | _ | ⟨Q, hQ, c, o, o', ho, lab, hlab, lab', hlab', _, _, hij, hd, hl, h₁, h₂,
        h₃, h₄, h₅⟩ := h
      exact ⟨Q, c, o, o', lab, lab', hlab, hlab', ⟨ho, hij, hd, hl, h₁, h₂, h₃, h₄, h₅⟩, rfl, rfl⟩
  · rintro ⟨Q, c, o, o', lab, lab', hlab, hlab', h, rfl, rfl⟩
    exact h.merges hlab hlab'

/-- The arcs of a code form a planar diagram if those of a relabelling do. -/
theorem isPlanarPairing_of_relabel {n m : ℕ} {E : Fin n × ZMod 4 → Fin n × ZMod 4}
    {E' : Fin m × ZMod 4 → Fin m × ZMod 4} (hE : ∀ d, E (E d) = d) (hE' : IsPlanarPairing E')
    (e : Fin n ≃ Fin m) (r : Fin n → ZMod 4)
    (h : ∀ c i, E' (e c, i + r c) = (e (E (c, i)).1, (E (c, i)).2 + r (E (c, i)).1)) :
    IsPlanarPairing E := by
  obtain ⟨h₁, h₂⟩ := hE'
  have h' : ∀ c i, E (e.symm c, i + -r (e.symm c)) =
      (e.symm (E' (c, i)).1, (E' (c, i)).2 + -r (e.symm (E' (c, i)).1)) := by
    intro c i
    have := h (e.symm c) (i + -r (e.symm c))
    rw [neg_add_cancel_right, Equiv.apply_symm_apply] at this
    rw [this, Equiv.symm_apply_apply, add_neg_cancel_right]
  exact ⟨hE, planar_of_relabel h₁ hE e.symm _ h' h₂⟩

/-- If `Y` is `X` with other arcs and other labels, then the code of `Y` is a relabelling of the
code of `X` with these arcs. -/
theorem exists_isIsoVia {X Y : Labelled ι} {E : X.code.Dart → X.code.Dart} {f : ι → ι}
    {S : Set ι} (h : Redraws X Y E f S) (h₁ : ∀ d, E (E d) = d) (h₂ : ∀ d, E d ≠ d) :
    ∃ (hp : IsPlanarPairing E) (e : X.code.Crossing ≃ Y.code.Crossing)
      (r : X.code.Crossing → ZMod 4)
      (hD : (SaddleCode.redraw X.code h₁ h₂ hp Y.code.loops).IsIsoVia Y.code e r),
      (∀ d, Y.orientation.out (hD.dartEquiv d) = X.orientation.out d) ∧
        ∀ d, Y.label (Y.code.componentOf (hD.dartEquiv d)) =
          f (X.label (X.code.componentOf d)) := by
  obtain ⟨-, e, r, h⟩ := h
  exact ⟨isPlanarPairing_of_relabel h₁ Y.code.planar.out e r fun c i => (h c i).1, e, r,
    ⟨rfl, fun c i => (h c i).1, fun c i => (h c i).2.1⟩, fun d => (h d.1 d.2).2.2.1,
    fun d => (h d.1 d.2).2.2.2⟩

open Classical in
/-- Let `Y` be `X` with other arcs, where `i` and `j` are merged, and let the codes be relabellings
of the smoothings of a crossing. If the darts with the property `P`, which are those joined to the
crossing, and the components that the smoothings close up have the labels `i` and `j`, then `Y`
arises from `X` by a saddle. -/
theorem exists_merges {X Y : Labelled ι} {i j : ι} (hij : i ≠ j)
    {E : X.code.Dart → X.code.Dart} {h₁ : ∀ d, E (E d) = d} {h₂ : ∀ d, E d ≠ d}
    {hp : IsPlanarPairing E} {e : X.code.Crossing ≃ Y.code.Crossing} {r : X.code.Crossing → ZMod 4}
    (hD : (SaddleCode.redraw X.code h₁ h₂ hp Y.code.loops).IsIsoVia Y.code e r)
    (hout : ∀ d, Y.orientation.out (hD.dartEquiv d) = X.orientation.out d)
    (hlab : ∀ d, Y.label (Y.code.componentOf (hD.dartEquiv d)) =
      Function.update id j i (X.label (X.code.componentOf d))) {Q : PD} {c : Q.Crossing} {b : Bool}
    {ε : (Q.resolve c b).Crossing ≃ X.code.Crossing}
    (hX : (Q.resolve c !b).IsIsoVia X.code ε (fun _ => 0))
    (hY : (Q.resolve c b).IsIsoVia (SaddleCode.redraw X.code h₁ h₂ hp Y.code.loops) ε (fun _ => 0))
    {P : X.code.Dart → Prop}
    (hc : ∀ u : (Q.resolve c b).Dart, (Q.edge (Q.resolveDart c b u)).1 = c ↔ P (ε u.1, u.2))
    (hT : ∀ z, P z → X.label (X.code.componentOf z) = i ∨ X.label (X.code.componentOf z) = j)
    (hL : ∀ t, t = i ∨ t = j →
      t ∈ circleLabels X ∨ ∃ z, P z ∧ X.label (X.code.componentOf z) = t)
    (hl : Q.loops = Nat.card (circleLabels X \ {i, j} : Set ι))
    (hS : circleLabels Y \ {i} = circleLabels X \ {i, j}) :
    ∃ X₁ Y₁, (equiv X₁).Iso X ∧ Merges b i j X₁ Y₁ ∧ (equiv Y₁).Iso Y := by
  have hYD : ∀ u, (hY.trans hD).dartEquiv u = hD.dartEquiv (hX.dartEquiv u) := fun u =>
    Prod.ext rfl (add_assoc _ _ _).symm
  have hc' : ∀ u, (Q.edge (Q.resolveDart c b u)).1 = c ↔ P (hX.dartEquiv u) := fun u => by
    rw [hc, show hX.dartEquiv u = (ε u.1, u.2) from Prod.ext rfl (add_zero _)]
  obtain ⟨ℓ, ℓ', h'⟩ := exists_isSaddle hij hX (hY.trans hD) (b := b) (fun u => by rw [hYD, hout])
    (fun u => by
      rw [hYD, hlab]
      by_cases h' : X.label (X.code.componentOf (hX.dartEquiv u)) = j
      · exact .inl ⟨h', by rw [h', Function.update_self]⟩
      · exact .inr ⟨h', Function.update_of_ne h' _ _⟩) (fun u hu => hT _ ((hc' u).1 hu))
    (fun t ht => (hL t ht).imp id fun ⟨z, hz, hzt⟩ =>
      ⟨hX.dartEquiv.symm z, (hc' _).2 (by rwa [Equiv.apply_symm_apply]),
        by rwa [Equiv.apply_symm_apply]⟩) hl hS
  exact ⟨rename X hX ℓ, rename Y (hY.trans hD) ℓ', iso_rename _ _ _, h'.merges _ _,
    iso_rename _ _ _⟩

open Classical in
/-- Let `Y` be a labelled diagram with the arcs `E`, and let `X` be `Y` with the arcs at `x` and `y`
cut and joined crosswise, where the component `i` of `Y` is split into `i` and `j`. If the two arcs
lie on a common face of `Y`, then `X` and `Y` differ by a saddle. -/
theorem exists_merges_insert {X Y : Labelled ι} {i j : ι} (hij : i ≠ j)
    {E : X.code.Dart → X.code.Dart} {h₁ : ∀ d, E (E d) = d} {h₂ : ∀ d, E d ≠ d}
    {hp : IsPlanarPairing E} {e : X.code.Crossing ≃ Y.code.Crossing} {r : X.code.Crossing → ZMod 4}
    (hD : (SaddleCode.redraw X.code h₁ h₂ hp Y.code.loops).IsIsoVia Y.code e r)
    (hout : ∀ d, Y.orientation.out (hD.dartEquiv d) = X.orientation.out d)
    (hlab : ∀ d, Y.label (Y.code.componentOf (hD.dartEquiv d)) =
      Function.update id j i (X.label (X.code.componentOf d)))
    {x y : X.code.Dart} (hxy : x ≠ y) (hE : X.code.edge = detach E x y)
    (hface : ∀ g : X.code.Dart → ℚ, (∀ d, g (X.code.rot (E d)) = g d) → g x = g (E y))
    (hT : ∀ z, z = x ∨ z = y ∨ z = E x ∨ z = E y →
      X.label (X.code.componentOf z) = i ∨ X.label (X.code.componentOf z) = j)
    (hL : ∀ t, t = i ∨ t = j → t ∈ circleLabels X ∨ ∃ z, (z = x ∨ z = y ∨ z = E x ∨ z = E y) ∧
      X.label (X.code.componentOf z) = t)
    (hl : X.code.loops = Y.code.loops + if E x = y then 1 else 0)
    (hS : circleLabels Y \ {i} = circleLabels X \ {i, j}) (b : Bool) :
    ∃ X₁ Y₁, (equiv X₁).Iso X ∧ Merges b i j X₁ Y₁ ∧ (equiv Y₁).Iso Y := by
  obtain ⟨Q, c, ε, hQ, hX, hY, hc⟩ := SaddleCode.exists_insert X.code h₁ h₂ hp hxy hE hl hface b
  have hi : i ∉ circleLabels Y := by
    have h' := label_notMem_circleLabels Y (hD.dartEquiv x)
    rw [hlab] at h'
    obtain h'' | h'' := hT x (.inl rfl) <;> rw [h''] at h'
    · rwa [Function.update_of_ne hij] at h'
    · rwa [Function.update_self] at h'
  exact exists_merges hij hD hout hlab hX hY hc hT hL
    (by rw [hQ, ← hS, Set.sdiff_singleton_eq_self hi, card_circleLabels]) hS

/-- Two arcs that were cut and joined crosswise can be restored. -/
theorem detach_detach_self {α : Type*} [DecidableEq α] {e : α → α} (h₁ : ∀ x, e (e x) = x)
    (h₂ : ∀ x, e x ≠ x) {a b : α} (hab : a ≠ b) : detach (detach e a b) a (e a) = e := by
  funext d
  change Equiv.swap a (detach e a b (e a))
    (detach e a b (Equiv.swap a (detach e a b (e a)) d)) = e d
  rw [detach_partner h₁ h₂ hab]
  simp only [detach, Equiv.swap_apply_self]

open Classical in
/-- Let arcs of the components `i` and `j` of `X` be cut and joined crosswise, so that the new arcs
lie on a common face. Then the result `Y` arises from `X` by a saddle. -/
theorem exists_merges_of_face {X Y : Labelled ι} {i j : ι} (hij : i ≠ j)
    {E : X.code.Dart → X.code.Dart} {h₁ : ∀ d, E (E d) = d} {h₂ : ∀ d, E d ≠ d}
    {hp : IsPlanarPairing E} {e : X.code.Crossing ≃ Y.code.Crossing} {r : X.code.Crossing → ZMod 4}
    (hD : (SaddleCode.redraw X.code h₁ h₂ hp Y.code.loops).IsIsoVia Y.code e r)
    (hout : ∀ d, Y.orientation.out (hD.dartEquiv d) = X.orientation.out d)
    (hlab : ∀ d, Y.label (Y.code.componentOf (hD.dartEquiv d)) =
      Function.update id j i (X.label (X.code.componentOf d)))
    (hS : circleLabels Y = circleLabels X) {x y : X.code.Dart} (hE : E = detach X.code.edge x y)
    (hx : X.label (X.code.componentOf x) = i ∨ X.label (X.code.componentOf x) = j)
    (hy : X.label (X.code.componentOf y) = i ∨ X.label (X.code.componentOf y) = j)
    (hne : X.label (X.code.componentOf x) ≠ X.label (X.code.componentOf y))
    (hface : ∀ g : X.code.Dart → ℚ, (∀ d, g (X.code.rot (E d)) = g d) →
      g x = g (E (X.code.edge x))) (b : Bool) :
    ∃ X₁ Y₁, (equiv X₁).Iso X ∧ Merges b i j X₁ Y₁ ∧ (equiv Y₁).Iso Y := by
  have hxy : x ≠ y := fun h => hne (by rw [h])
  have e₁ : E x = y := by rw [hE, detach_left X.code.edge_edge X.code.edge_ne hxy]
  have e₂ : E (X.code.edge x) = X.code.edge y := by
    rw [hE, detach_partner X.code.edge_edge X.code.edge_ne hxy]
  have he : ∀ z, X.label (X.code.componentOf (X.code.edge z)) = X.label (X.code.componentOf z) :=
    fun z => congrArg X.label (X.code.componentOf_edge z)
  have hL : ∀ t, t = i ∨ t = j →
      X.label (X.code.componentOf x) = t ∨ X.label (X.code.componentOf y) = t := by
    grind
  have hC : ∀ t ∈ circleLabels X, ¬ (t = i ∨ t = j) := fun t ht h => by
    obtain rfl | rfl := hL t h
    exacts [label_notMem_circleLabels X x ht, label_notMem_circleLabels X y ht]
  refine exists_merges_insert hij hD hout hlab (X.code.edge_ne x).symm ?_ hface ?_ ?_ ?_ ?_ b
  · rw [hE, detach_detach_self X.code.edge_edge X.code.edge_ne hxy]
  · rw [e₁, e₂]
    rintro z (rfl | rfl | rfl | rfl)
    exacts [hx, he x ▸ hx, hy, he y ▸ hy]
  · intro t ht
    refine .inr ((hL t ht).elim (fun h => ⟨x, .inl rfl, h⟩) fun h => ⟨y, ?_, h⟩)
    exact .inr (.inr (.inl e₁.symm))
  · rw [e₁, if_neg fun h => hne (by rw [h, he]), add_zero, ← card_circleLabels X,
      ← card_circleLabels Y, hS]
  · rw [hS]
    exact Set.ext fun t => ⟨fun h => ⟨h.1, hC t h.1⟩, fun h => ⟨h.1, fun h' => h.2 (.inl h')⟩⟩

/-- **A merge is a saddle between the smoothings of a crossing**: if `Y` is `X` with the components
`i` and `j` merged, then `X` and `Y` are, up to relabellings, the two smoothings of a crossing and
differ by a step `Diagram.PD.IsLabelledStep`, which can be chosen as a merge from `X` to `Y` or as a
split from `Y` to `X`. -/
theorem exists_merges_of_isMerge {X Y : Labelled ι} {i j : ι} (h : IsMerge i j X Y) (b : Bool) :
    ∃ X₁ Y₁, (equiv X₁).Iso X ∧ Merges b i j X₁ Y₁ ∧ (equiv Y₁).Iso Y := by
  classical
  obtain ⟨hij, hi, hj, ⟨x, y, hx, hy, h⟩ | ⟨k, hk, hkij, h⟩⟩ := h
  · have hne : X.label (X.code.componentOf x) ≠ X.label (X.code.componentOf y) := by
      rwa [hx, hy]
    have hxy : x ≠ y := fun h => hne (by rw [h])
    obtain ⟨hp, e, r, hD, hout, hlab⟩ := exists_isIsoVia h (detach_detach X.code.edge_edge x y)
      (detach_ne X.code.edge_ne x y)
    let o : (SaddleCode.redraw X.code (detach_detach X.code.edge_edge x y)
        (detach_ne X.code.edge_ne x y) hp Y.code.loops).Orientation :=
      { out := X.orientation.out
        out_edge := fun d => by rw [← hout, ← hout, ← hD.edge_dartEquiv, Y.orientation.out_edge]
        out_opp := X.orientation.out_opp
        loopDir := fun _ => true }
    have hout' : o.out x ≠ o.out (X.code.edge x) := by
      change X.orientation.out x ≠ X.orientation.out (X.code.edge x)
      rw [X.orientation.out_edge]
      exact (Bool.not_ne_self _).symm
    have hc : (SaddleCode.redraw X.code (detach_detach X.code.edge_edge x y)
        (detach_ne X.code.edge_ne x y) hp Y.code.loops).componentOf x =
      (SaddleCode.redraw X.code (detach_detach X.code.edge_edge x y)
        (detach_ne X.code.edge_ne x y) hp Y.code.loops).componentOf (X.code.edge x) := by
      refine (hD.componentOf_dartEquiv_eq_iff _ _).1 (Y.label_injective ?_)
      rw [hlab, hlab, X.code.componentOf_edge]
    obtain hf | hf := SaddleCode.face_or_face _ o hout' hc (by
      rw [detach_detach_self X.code.edge_edge X.code.edge_ne hxy]
      exact X.code.planar.out)
    · exact exists_merges_of_face hij hD hout hlab h.1 rfl (.inl hx) (.inr hy) hne hf b
    · refine exists_merges_of_face hij hD hout hlab h.1
        (detach_comm X.code.edge_edge X.code.edge_ne hxy) (.inr hy) (.inl hx) hne.symm
        (fun g hg => ?_) b
      have h' : g (detach X.code.edge x y x) = g (X.code.edge x) := hf g hg
      have h'' := detach_detach X.code.edge_edge x y (X.code.edge x)
      rw [detach_partner X.code.edge_edge X.code.edge_ne hxy] at h''
      rwa [h'', ← detach_left X.code.edge_edge X.code.edge_ne hxy]
  · have hf : ∀ t, t ≠ j → Function.update id j i t = t := fun t ht => Function.update_of_ne ht _ _
    have hS : circleLabels Y \ {i} = circleLabels X \ {i, j} := by
      rw [h.1]
      refine Set.ext fun t => ⟨?_, fun ⟨ht, ht'⟩ => ⟨⟨t, ⟨ht, ?_⟩, hf t fun h => ht' (.inr h)⟩,
        fun h => ht' (.inl h)⟩⟩
      · rintro ⟨⟨s, ⟨hs, -⟩, rfl⟩, ht⟩
        by_cases hsj : s = j
        · exact absurd (by rw [hsj, Function.update_self]; rfl) ht
        · rw [hf s hsj] at ht ⊢
          exact ⟨hs, fun h => h.elim ht hsj⟩
      · rintro rfl
        exact ht' hkij
    have hl : X.code.loops = Y.code.loops + 1 := by
      rw [← card_circleLabels X, ← card_circleLabels Y, h.1, Nat.card_coe_set_eq,
        Nat.card_coe_set_eq, Set.InjOn.ncard_image,
        Set.ncard_sdiff_singleton_add_one hk (Set.finite_range _)]
      rintro s ⟨-, hs⟩ t ⟨-, ht⟩ hst
      rw [Set.mem_singleton_iff] at hs ht
      simp only [Function.update_apply, id] at hst
      grind
    obtain ⟨hp, e, r, hD, hout, hlab⟩ := exists_isIsoVia h X.code.edge_edge X.code.edge_ne
    obtain ⟨k', ⟨C, hC⟩, hk'⟩ : ∃ k' ∈ Set.range X.label, ∀ t, t = i ∨ t = j ↔ t = k ∨ t = k' := by
      obtain rfl | rfl := hkij
      exacts [⟨j, hj, fun t => Iff.rfl⟩, ⟨i, hi, fun t => or_comm⟩]
    obtain ⟨d, rfl⟩ | ⟨l, rfl⟩ := X.code.exists_eq_componentOf_or_loopComponent C
    · have hd : X.label (X.code.componentOf d) = i ∨ X.label (X.code.componentOf d) = j :=
        (hk' _).2 (.inr hC)
      refine exists_merges_insert hij hD hout hlab (X.code.edge_ne d).symm
        (detach_of_eq X.code.edge_edge rfl).symm (fun g _ => by rw [X.code.edge_edge]) ?_ ?_
        (by rw [if_pos rfl, hl]) hS b
      · rintro z (rfl | rfl | rfl | rfl) <;> simpa only [X.code.componentOf_edge] using hd
      · exact fun t ht => ((hk' t).1 ht).imp (fun h : t = k => h ▸ hk)
          fun h => ⟨d, .inl rfl, hC.trans h.symm⟩
    · have hij' : {i, j} ⊆ circleLabels X := fun t ht =>
        ((hk' t).1 ht).elim (fun h => h ▸ hk) fun h => ⟨l, hC.trans h.symm⟩
      have hl' : X.code.loops = (circleLabels X \ {i, j}).ncard + 2 := by
        rw [← card_circleLabels X, Nat.card_coe_set_eq, ← Set.ncard_pair hij,
          Set.ncard_sdiff_add_ncard_of_subset hij' (Set.finite_range _)]
      obtain ⟨Q, c, ε, hQ, hX, hY, hc⟩ := SaddleCode.exists_eight X.code hl'
        (Nat.succ_injective (hl.symm.trans hl')) b
      exact exists_merges hij hD hout hlab hX hY (P := fun _ => False)
        (fun u => iff_of_false (hc u) id) (fun _ h => h.elim) (fun t ht => .inl (hij' ht)) hQ hS

section Smoothings

variable {Q : PD} {c : Q.Crossing} {b : Bool} {i j : ι} {o : (Q.resolve c !b).Orientation}
  {o' : (Q.resolve c b).Orientation} {lab : (Q.resolve c !b).Component → ι}
  {lab' : (Q.resolve c b).Component → ι}

open Classical in
/-- The label `t` is the label `s` with `j` replaced by `i`. -/
theorem eq_update {i j s t : ι} (hst : s = t ∨ s = j ∧ t = i) (ht : t ≠ j) :
    t = Function.update id j i s := by
  obtain rfl | ⟨rfl, rfl⟩ := hst
  · rw [Function.update_of_ne ht, id]
  · rw [Function.update_self]

open Classical in
/-- The one smoothing in a saddle is the other one with other arcs and other labels. -/
theorem IsSaddle.redraws (h : IsSaddle Q c b i j o o' lab lab') (hlab : Function.Injective lab)
    (hlab' : Function.Injective lab') {E : (Q.resolve c b).Dart → (Q.resolve c b).Dart}
    (hE : (Q.resolve c b).edge = E) {S : Set ι}
    (hS : circleLabels (⟨_, o', lab', hlab'⟩ : Labelled ι) = S) :
    Redraws (⟨_, o, lab, hlab⟩ : Labelled ι) ⟨_, o', lab', hlab'⟩ E (Function.update id j i) S := by
  refine ⟨hS, Equiv.refl _, 0, fun x k => ?_⟩
  rw [Pi.zero_apply, add_zero, Pi.zero_apply, add_zero]
  exact ⟨congrFun hE (x, k), rfl, congrFun h.out (x, k), eq_update (h.dart (x, k)) (h.gone _)⟩

/-- **A saddle between the smoothings of a crossing is a merge**: it merges the components `i` and
`j` of one smoothing into the component `i` of the other one. -/
theorem IsSaddle.isMerge (h : IsSaddle Q c b i j o o' lab lab') (hlab : Function.Injective lab)
    (hlab' : Function.Injective lab') :
    IsMerge i j (⟨_, o, lab, hlab⟩ : Labelled ι) ⟨_, o', lab', hlab'⟩ := by
  classical
  refine ⟨h.ne, h.left.imp fun _ => And.right, h.right.imp fun _ => And.right, ?_⟩
  have hdl : ∀ d l, lab ((Q.resolve c !b).componentOf d) ≠ lab ((Q.resolve c !b).loopComponent l) :=
    fun d l h => (Q.resolve c !b).componentOf_ne_loopComponent d l (hlab h)
  have hdl' : ∀ d l, lab' ((Q.resolve c b).componentOf d) ≠
      lab' ((Q.resolve c b).loopComponent l) :=
    fun d l h => (Q.resolve c b).componentOf_ne_loopComponent d l (hlab' h)
  have hl : ∀ l : Fin Q.loops, lab' ((Q.resolve c b).loopComponent (Fin.castAdd _ l)) =
      Function.update id j i (lab ((Q.resolve c !b).loopComponent (Fin.castAdd _ l))) :=
    fun l => eq_update (h.loop l) (h.gone _)
  have he : ∀ d, lab ((Q.resolve c !b).componentOf ((Q.resolve c !b).edge d)) =
      lab ((Q.resolve c !b).componentOf d) :=
    fun d => congrArg lab ((Q.resolve c !b).componentOf_edge d)
  by_cases hc : ∀ d : Q.Dart, d.1 = c → (Q.edge d).1 ≠ c
  · obtain ⟨u, v, hE, hT⟩ := SaddleCode.exists_edge_eq_detach hc b
    have hQ : ∀ b', Q.resolveLoops c b' = 0 := fun b' => by
      have h : ∀ k d, d.1 = c → Q.edge (c, k) ≠ d := fun k d hd h => hc (c, k) rfl (h ▸ hd)
      unfold PD.resolveLoops
      rw [if_neg (h 0 _ (Q.smooth_fst _ _)), if_neg (h 2 _ (Q.smooth_fst _ _)),
        if_neg fun h => hc (c, 0) rfl h.1]
    have hlt : ∀ (b' : Bool) (l : Fin (Q.resolve c b').loops), l.1 < Q.loops := fun b' l => by
      have h' : l.1 < Q.loops + Q.resolveLoops c b' := l.2
      rwa [hQ b', add_zero] at h'
    have huv : ∀ t, t = i ∨ t = j → lab ((Q.resolve c !b).componentOf u) = t ∨
        lab ((Q.resolve c !b).componentOf v) = t := by
      intro t ht
      obtain ⟨C, ⟨w, hw, rfl⟩ | ⟨l, hl, -⟩, h⟩ :
          ∃ C, TouchesSaddle Q c (!b) C ∧ lab C = t := by
        obtain rfl | rfl := ht
        exacts [h.left, h.right]
      · obtain rfl | rfl | rfl | rfl := (hT w).1 hw
        · exact .inl h
        · exact .inr h
        · exact .inl ((he u).symm.trans h)
        · exact .inr ((he v).symm.trans h)
      · exact absurd (hlt _ l) hl.not_gt
    have hj : ∀ l, lab ((Q.resolve c !b).loopComponent l) ≠ j := fun l h =>
      (huv j (.inr rfl)).elim (fun h' => hdl _ l (h'.trans h.symm)) fun h' =>
        hdl _ l (h'.trans h.symm)
    have hll := fun l => (hl l).trans (Function.update_of_ne (hj _) _ _)
    have hS : circleLabels (⟨_, o', lab', hlab'⟩ : Labelled ι) =
        circleLabels (⟨_, o, lab, hlab⟩ : Labelled ι) := by
      refine Set.ext fun t => ⟨?_, ?_⟩
      · rintro ⟨l, rfl⟩
        exact ⟨Fin.castAdd _ ⟨l.1, hlt _ l⟩, (hll ⟨l.1, hlt _ l⟩).symm⟩
      · rintro ⟨l, rfl⟩
        exact ⟨Fin.castAdd _ ⟨l.1, hlt _ l⟩, hll ⟨l.1, hlt _ l⟩⟩
    obtain hu | hu := h.touch _ (.inl ⟨u, (hT u).2 (.inl rfl), rfl⟩)
    · exact .inl ⟨u, v, hu, (huv j (.inr rfl)).resolve_left fun h' => h.ne (hu.symm.trans h'),
        h.redraws hlab hlab' hE hS⟩
    · have hv := (huv i (.inl rfl)).resolve_left fun h' => h.ne (h'.symm.trans hu)
      refine .inl ⟨v, u, hv, hu, h.redraws hlab hlab' (hE.trans (detach_comm
        (Q.resolve c !b).edge_edge (Q.resolve c !b).edge_ne ?_)) hS⟩
      rintro rfl
      exact h.ne (hv.symm.trans hu)
  · obtain ⟨k₀, hk₀⟩ : ∃ k, (Q.edge (c, k)).1 = c := by
      push Not at hc
      obtain ⟨⟨_, k⟩, rfl, h⟩ := hc
      exact ⟨k, h⟩
    have key : ∀ k, k = i ∨ k = j →
        (∃ l, Q.loops ≤ l.1 ∧ lab ((Q.resolve c !b).loopComponent l) = k) →
        (∀ l : Fin (Q.resolve c b).loops, Q.loops ≤ l.1 →
          i ≠ k ∧ i ∈ circleLabels (⟨_, o, lab, hlab⟩ : Labelled ι)) →
        (∀ l : Fin (Q.resolve c !b).loops, Q.loops ≤ l.1 →
          lab ((Q.resolve c !b).loopComponent l) ≠ k →
          lab ((Q.resolve c !b).loopComponent l) = i ∧
            i ∈ circleLabels (⟨_, o', lab', hlab'⟩ : Labelled ι)) →
        circleLabels (⟨_, o', lab', hlab'⟩ : Labelled ι) = Function.update id j i ''
          (circleLabels (⟨_, o, lab, hlab⟩ : Labelled ι) \ {k}) := by
      rintro k hk ⟨m, hm, hmk⟩ h₁ h₂
      refine Set.Subset.antisymm ?_ ?_
      · rintro _ ⟨l, rfl⟩
        by_cases hlt : l.1 < Q.loops
        · refine ⟨_, ⟨⟨Fin.castAdd _ ⟨l.1, hlt⟩, rfl⟩, fun h => ?_⟩, (hl ⟨l.1, hlt⟩).symm⟩
          have h' := (Q.resolve c !b).loopComponent_injective (hlab (h.trans hmk.symm))
          exact hm.not_gt (h' ▸ hlt)
        · obtain ⟨hi, hi'⟩ := h₁ l (not_lt.1 hlt)
          exact ⟨i, ⟨hi', hi⟩, (Function.update_of_ne h.ne _ _).trans
            (h.touch' _ (.inr ⟨l, not_lt.1 hlt, rfl⟩)).symm⟩
      · rintro _ ⟨_, ⟨⟨l, rfl⟩, hlk⟩, rfl⟩
        by_cases hlt : l.1 < Q.loops
        · exact ⟨Fin.castAdd _ ⟨l.1, hlt⟩, hl ⟨l.1, hlt⟩⟩
        · obtain ⟨hi, hi'⟩ := h₂ l (not_lt.1 hlt) hlk
          refine Set.mem_of_eq_of_mem ?_ hi'
          change Function.update id j i (lab ((Q.resolve c !b).loopComponent l)) = i
          rw [hi, Function.update_of_ne h.ne, id]
    have hE := SaddleCode.resolve_edge_eq ⟨k₀, hk₀⟩ b (!b)
    by_cases hP : ∃ u, (Q.edge (Q.resolveDart c b u)).1 = c
    · obtain ⟨u, hu⟩ := hP
      have hu' := h.touch _ (.inl ⟨u, hu, rfl⟩)
      obtain ⟨k, hk, hku, hk'⟩ : ∃ k, (k = i ∨ k = j) ∧ k ≠ lab ((Q.resolve c !b).componentOf u) ∧
          ∀ t, t = i ∨ t = j → t = k ∨ t = lab ((Q.resolve c !b).componentOf u) := by
        obtain h' | h' := hu' <;> rw [h']
        exacts [⟨j, .inr rfl, h.ne.symm, fun t => Or.symm⟩, ⟨i, .inl rfl, h.ne, fun t => id⟩]
      obtain ⟨C, hC, hCk⟩ : ∃ C, TouchesSaddle Q c (!b) C ∧ lab C = k := by
        obtain rfl | rfl := hk
        exacts [h.left, h.right]
      obtain ⟨w, hw, rfl⟩ | ⟨m, hm, rfl⟩ := hC
      · refine absurd ?_ hku
        by_cases hwu : u = w
        · rw [← hCk, hwu]
        · have h' := SaddleCode.eq_of_joined ⟨k₀, hk₀⟩ (Q.resolveDart_fst_ne c b u)
            (Q.resolveDart_fst_ne c b w) (Q.resolveDart_fst_ne c (!b) ((Q.resolve c !b).edge u)) hu
            hw (edge_resolveDart_edge_fst (!b) u hu) (fun h => hwu (Q.resolveDart_injective c b h))
            fun h => (Q.resolve c !b).edge_ne u (Q.resolveDart_injective c (!b) h).symm
          have h'' : w = (Q.resolve c !b).edge u := Q.resolveDart_injective c (!b) h'
          exact hCk.symm.trans ((congrArg (fun d => lab ((Q.resolve c !b).componentOf d)) h'').trans
            (he u))
      · exact .inr ⟨k, ⟨m, hCk⟩, hk, h.redraws hlab hlab' hE (key k hk ⟨m, hm, hCk⟩
          (fun l hl => (hdl' u l ((h.touch' _ (.inl ⟨u, hu, rfl⟩)).trans
            (h.touch' _ (.inr ⟨l, hl, rfl⟩)).symm)).elim) fun l hl hne =>
          (hdl u l ((hk' _ (h.touch _ (.inr ⟨l, hl, rfl⟩))).resolve_left hne).symm).elim)⟩
    · have hloop : ∀ (b' : Bool) (C : (Q.resolve c b').Component), TouchesSaddle Q c b' C →
          ∃ l, Q.loops ≤ l.1 ∧ C = (Q.resolve c b').loopComponent l := fun b' C hC =>
        hC.resolve_left fun ⟨u, hu, _⟩ => hP ⟨u, hu⟩
      obtain ⟨C, hC, hCi⟩ := h.left
      obtain ⟨l, hl, rfl⟩ := hloop _ C hC
      obtain ⟨C, hC, hCj⟩ := h.right
      obtain ⟨m, hm, rfl⟩ := hloop _ C hC
      obtain ⟨K, -, hK, -⟩ := exists_touchesSaddle_eq_or (c := c) b (Q.resolve c b).isPlanar
      obtain ⟨n, hn, rfl⟩ := hloop _ K hK
      exact .inr ⟨j, ⟨m, hCj⟩, .inr rfl, h.redraws hlab hlab' hE (key j (.inr rfl) ⟨m, hm, hCj⟩
        (fun _ _ => ⟨h.ne, l, hCi⟩) fun l' hl' hne =>
          ⟨(h.touch _ (.inr ⟨l', hl', rfl⟩)).resolve_right hne, n, h.touch' _ hK⟩)⟩

end Smoothings

end Published.Links.LabelledSaddle
