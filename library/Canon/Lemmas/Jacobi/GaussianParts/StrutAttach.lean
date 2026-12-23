import Canon.Lemmas.Jacobi.GaussianParts.OpenClass
import Canon.Lemmas.Jacobi.GaussianParts.StrutHits
import Canon.Lemmas.Jacobi.GaussianParts.StrutPower

/-!
# Gluing onto a graph and struts

Gluing the legs of a graph along an attachment to a second graph and to struts gives the two
graphs glued along the pairing of the attachment, next to the struts that are not hit: a free leg
of the first graph continues to the far end of its strut.

## Main definitions and results

* `Jacobi.GaussianParts.freeEnds`: the free ends.
* `Jacobi.GaussianParts.openClass_glue_attach`: the glued graph.
-/

noncomputable section

namespace Jacobi

namespace GaussianParts

open Diagram TangleSpace TangleDiagram

variable {L M J : Type} [Fintype L] [DecidableEq L] [Fintype M] [DecidableEq M] [Fintype J]
  [DecidableEq J] (m : LegPairs (L ⊕ M)) (ι : Items m ↪ J) (o : Items m → Bool)

/-- The struts that are not hit. -/
abbrev Untouched : Type := {j : J // ∀ i, ι i ≠ j}

instance fintype_untouched : Fintype (Untouched m ι) :=
  Fintype.ofFinite _

omit [DecidableEq L] [DecidableEq M] [Fintype M] [Fintype J] [DecidableEq J] in
/-- A leg left free by the pairing is an item. -/
theorem isItem_of_fixed {l : L} (h : m.1 (Sum.inl l) = Sum.inl l) : IsItem m l :=
  ⟨l, h, le_rfl⟩

/-- The end that stays free for a free leg or an untouched strut. -/
def freeEnd : {x : L ⊕ M // m.1 x = x} ⊕ Untouched m ι × Bool → L ⊕ (M ⊕ J × Bool)
  | Sum.inl ⟨Sum.inl l, h⟩ =>
    Sum.inr (Sum.inr (ι ⟨l, isItem_of_fixed m h⟩, !o ⟨l, isItem_of_fixed m h⟩))
  | Sum.inl ⟨Sum.inr e, _⟩ => Sum.inr (Sum.inl e)
  | Sum.inr (u, b) => Sum.inr (Sum.inr (u.1, b))

omit [Fintype M] [Fintype J] [DecidableEq L] [DecidableEq M] [DecidableEq J] in
/-- An attached end is no free end. -/
theorem attach_ne_freeEnd (a : {x : L ⊕ M // m.1 x = x} ⊕ Untouched m ι × Bool) (l : L) :
    (Sum.inr (attach m ι o l) : L ⊕ (M ⊕ J × Bool)) ≠ freeEnd m ι o a := by
  intro h
  rcases attachEnd_cases m ι o l with ⟨x, hx, hl⟩ | ⟨x, hne, hxl, hl⟩ | ⟨e, he, hl⟩ <;>
    rw [attach_apply, hl] at h <;> rcases a with ⟨l' | e', hf⟩ | ⟨u, b⟩ <;>
    simp only [freeEnd, Sum.inr.injEq, Prod.mk.injEq, Sum.inl.injEq, reduceCtorEq] at h
  · obtain rfl := ι.injective h.1
    simp at h
  · exact u.2 x h.1
  · obtain rfl := ι.injective h.1
    refine hne ?_
    exact (Sum.inl_injective (Function.LeftInverse.injective m.2 (hxl.trans hf.symm))).symm
  · exact u.2 x h.1
  · subst h
    exact Sum.inl_ne_inr ((m.2 (Sum.inl l)).symm.trans ((congrArg m.1 he).trans hf))

omit [Fintype M] [Fintype J] [DecidableEq L] in
/-- The matching of an attachment fixes the free ends. -/
theorem matching_freeEnd (a : {x : L ⊕ M // m.1 x = x} ⊕ Untouched m ι × Bool) :
    matching (attach m ι o) (freeEnd m ι o a) = freeEnd m ι o a := by
  obtain ⟨y, hy⟩ : ∃ y, freeEnd m ι o a = Sum.inr y := by
    rcases a with ⟨l | e, hf⟩ | ⟨u, b⟩ <;> exact ⟨_, rfl⟩
  rw [hy]
  exact matching_inr_of_not_exists _ fun ⟨l, hl⟩ =>
    attach_ne_freeEnd m ι o a l ((congrArg Sum.inr hl).trans hy.symm)

/-- The free ends are the legs that stay after gluing along the attachment. -/
def freeEnds (hm : CrossValid m) : {x : L ⊕ M // m.1 x = x} ⊕ Untouched m ι × Bool ≃
    {x : L ⊕ (M ⊕ J × Bool) // matching (attach m ι o) x = x} :=
  Equiv.ofBijective (fun a => ⟨freeEnd m ι o a, matching_freeEnd m ι o a⟩) (by
    constructor
    · intro a b h
      have h := congrArg Subtype.val h
      rcases a with ⟨l | e, hf⟩ | ⟨u, c⟩ <;> rcases b with ⟨l' | e', hf'⟩ | ⟨u', c'⟩ <;>
        simp only [freeEnd, Sum.inr.injEq, Prod.mk.injEq, Sum.inl.injEq, reduceCtorEq] at h
      · obtain rfl := congrArg Subtype.val (ι.injective h.1)
        rfl
      · exact absurd h.1 (u'.2 _)
      · subst h
        rfl
      · exact absurd h.1.symm (u.2 _)
      · exact congrArg Sum.inr (Prod.ext (Subtype.ext h.1) h.2)
    · rintro ⟨l | e | ⟨j, b⟩, hx⟩
      · exact absurd hx (by simp [matching])
      · have hne : ∀ l, attach m ι o l ≠ Sum.inl e := fun l hl => by
          have h := matching_inr_apply (attach m ι o) l
          rw [hl, hx] at h
          exact Sum.inr_ne_inl h
        have hfix : m.1 (Sum.inr e) = Sum.inr e := by
          rcases he : m.1 (Sum.inr e) with l | e'
          · refine absurd ?_ (hne l)
            rw [attach_apply, attachEnd_cross m ι o]
            rw [← he, m.2]
          · rw [hm e e' he]
        exact ⟨Sum.inl ⟨Sum.inr e, hfix⟩, Subtype.ext rfl⟩
      · have hne : ∀ l, attach m ι o l ≠ Sum.inr (j, b) := fun l hl => by
          have h := matching_inr_apply (attach m ι o) l
          rw [hl, hx] at h
          exact Sum.inr_ne_inl h
        by_cases hj : ∃ i, ι i = j
        · obtain ⟨i, rfl⟩ := hj
          have hb : b = !o i := by
            by_contra hb
            refine hne i.1 ?_
            have hb' : b = o i := by
              revert hb
              cases b <;> cases o i <;> simp
            rw [attach_apply, attachEnd_item m ι o i.2, hb']
          obtain ⟨l', hl', -⟩ := i.2
          by_cases hl : l' = i.1
          · subst hl
            exact ⟨Sum.inl ⟨Sum.inl i.1, hl'⟩, Subtype.ext (by subst hb; rfl)⟩
          · refine absurd ?_ (hne l')
            rw [attach_apply, attachEnd_partner m ι o
              (fun h => hl (eq_of_isItem_of_isItem m hl' i.2 h).symm) i (by rw [← hl', m.2]), hb]
        · exact ⟨Sum.inr (⟨j, fun i hi => hj ⟨i, hi⟩⟩, b), Subtype.ext rfl⟩)

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] (G₁ : Diagram V L)
  (G₂ : Diagram W M)

/-- A half-edge of the two graphs among the half-edges of them and the struts. -/
def fromBase : HalfEdge (V ⊕ W) (L ⊕ M) → HalfEdge (V ⊕ (W ⊕ Empty)) (L ⊕ (M ⊕ J × Bool)) :=
  Sum.map (Prod.map (Sum.map id Sum.inl) id) (Sum.map id Sum.inl)

omit [DecidableEq V] [DecidableEq W] [Fintype V] [Fintype W] [Fintype L] [DecidableEq L]
  [Fintype M] [DecidableEq M] [DecidableEq J] in
/-- The half-edges of the base graphs pair as before. -/
theorem pair_fromBase (x : HalfEdge (V ⊕ W) (L ⊕ M)) :
    (G₁.sum (G₂.sum (strutsGraph J))).pair (fromBase x) = fromBase ((G₁.sum G₂).pair x) := by
  obtain ⟨a | b, rfl⟩ := (sumEquiv V W L M).surjective x
  · have e : ∀ a, fromBase (J := J) (sumEquiv V W L M (Sum.inl a)) =
        sumEquiv V (W ⊕ Empty) L (M ⊕ J × Bool) (Sum.inl a) := by
      rintro (⟨v, i⟩ | l) <;> rfl
    rw [sum_pair_inl, e, e, sum_pair_inl]
  · have e : ∀ b, fromBase (J := J) (sumEquiv V W L M (Sum.inr b)) =
        sumEquiv V (W ⊕ Empty) L (M ⊕ J × Bool)
          (Sum.inr (sumEquiv W Empty M (J × Bool) (Sum.inl b))) := by
      rintro (⟨w, i⟩ | l) <;> rfl
    rw [sum_pair_inr, e, e, sum_pair_inr, sum_pair_inl]

omit [DecidableEq V] [DecidableEq W] [Fintype V] [Fintype W] [Fintype L] [DecidableEq L]
  [Fintype M] [DecidableEq M] [DecidableEq J] in
/-- The two ends of a strut are paired. -/
theorem pair_strutEnd (x : J × Bool) :
    (G₁.sum (G₂.sum (strutsGraph J))).pair (Sum.inr (Sum.inr (Sum.inr x))) =
      Sum.inr (Sum.inr (Sum.inr (x.1, !x.2))) := by
  have e : ∀ y : J × Bool, (Sum.inr (Sum.inr (Sum.inr y)) :
      HalfEdge (V ⊕ (W ⊕ Empty)) (L ⊕ (M ⊕ J × Bool))) =
        sumEquiv V (W ⊕ Empty) L (M ⊕ J × Bool)
          (Sum.inr (sumEquiv W Empty M (J × Bool) (Sum.inr (Sum.inr y)))) := fun y => rfl
  rw [e, sum_pair_inr, sum_pair_inr, e]
  rfl

omit [DecidableEq V] [DecidableEq W] [Fintype V] [Fintype W] [Fintype M] in
/-- In the glued graph a base leg reaches its partner. -/
theorem reach_legMap_fromBase (hm : CrossValid m) (x : L ⊕ M) :
    (G₁.sum (G₂.sum (strutsGraph J))).Reach (matching (attach m ι o))
      (fromBase (Sum.inr x)) (fromBase (Sum.inr (m.1 x))) := by
  set φ := attach m ι o with hφ
  set B := G₁.sum (G₂.sum (strutsGraph J))
  have hitem : ∀ (i : Items m) (b : L), b ≠ i.1 → m.1 (Sum.inl b) = Sum.inl i.1 →
      B.Reach (matching φ) (Sum.inr (Sum.inl b)) (Sum.inr (Sum.inl i.1)) := by
    intro i b hb hbi
    have h1 : φ b = Sum.inr (ι i, !o i) :=
      attachEnd_partner m ι o (fun h => hb (eq_of_isItem_of_isItem m hbi h i.2)) i hbi
    have h2 : φ i.1 = Sum.inr (ι i, o i) := attachEnd_item m ι o i.2
    refine (reach_legMap B (matching φ) _).trans ?_
    rw [legMap_inr, show matching φ (Sum.inl b) = Sum.inr (φ b) from rfl, h1]
    refine (reach_pair B (matching φ) _).trans ?_
    rw [pair_strutEnd, Bool.not_not, ← h2]
    refine (reach_legMap B (matching φ) _).trans ?_
    rw [legMap_inr, matching_inr_apply]
    exact Reach.refl _ _ _
  rcases hx : m.1 x with l' | e'
  · rcases x with l | e
    · by_cases hl : l' = l
      · subst hl
        exact Reach.refl _ _ _
      · rcases isItem_or m hx with h | h
        · refine ((hitem ⟨l, h⟩ l' hl (by rw [← hx, m.2])).symm (matching_matching φ))
        · exact hitem ⟨l', h⟩ l (Ne.symm hl) hx
    · refine Reach.symm (matching_matching φ) ?_
      refine (reach_legMap B (matching φ) _).trans ?_
      change B.Reach _ (Sum.inr (matching φ (Sum.inl l'))) _
      rw [show matching φ (Sum.inl l') = Sum.inr (φ l') from rfl, hφ, attach_apply,
        attachEnd_cross m ι o (show m.1 (Sum.inl l') = Sum.inr e by rw [← hx, m.2])]
      exact Reach.refl _ _ _
  · rcases x with l | e
    · refine (reach_legMap B (matching φ) _).trans ?_
      change B.Reach _ (Sum.inr (matching φ (Sum.inl l))) _
      rw [show matching φ (Sum.inl l) = Sum.inr (φ l) from rfl, hφ, attach_apply,
        attachEnd_cross m ι o hx]
      exact Reach.refl _ _ _
    · rw [hm e e' hx]
      exact Reach.refl _ _ _

omit [DecidableEq V] [DecidableEq W] [Fintype V] [Fintype W] [Fintype M] in
/-- Reaching in the base graphs gives reaching in the glued graph. -/
theorem reach_fromBase (hm : CrossValid m) {a b : HalfEdge (V ⊕ W) (L ⊕ M)}
    (h : (G₁.sum G₂).Reach m.1 a b) :
    (G₁.sum (G₂.sum (strutsGraph J))).Reach (matching (attach m ι o)) (fromBase a)
      (fromBase b) := by
  induction h with
  | refl => exact Reach.refl _ _ _
  | @tail c d _ hcd ih =>
    refine ih.trans ?_
    rcases hcd with rfl | rfl
    · rw [← pair_fromBase]
      exact reach_pair _ _ _
    · rcases c with x | x
      · exact Reach.refl _ _ _
      · exact reach_legMap_fromBase m ι o G₁ G₂ hm x

/-- The half-edges of the glued graphs and the untouched struts among those that stay after
gluing along the attachment. -/
def attachHalfEdges (hm : CrossValid m) :
    HalfEdge ((V ⊕ W) ⊕ Empty) ({x : L ⊕ M // m.1 x = x} ⊕ Untouched m ι × Bool) ≃
      HalfEdge (V ⊕ (W ⊕ Empty))
        {x : L ⊕ (M ⊕ J × Bool) // matching (attach m ι o) x = x} :=
  halfEdgeEquiv (Equiv.sumAssoc V W Empty) (freeEnds m ι o hm)

/-- **The glued graph of an attachment**: the two graphs glued along the pairing, next to the
untouched struts. -/
theorem glue_attach (hm : CrossValid m) (h : (G₁.sum G₂).GlueValid m.1)
    (h' : (G₁.sum (G₂.sum (strutsGraph J))).GlueValid (matching (attach m ι o))) :
    (G₁.sum (G₂.sum (strutsGraph J))).glue (matching (attach m ι o)) h' =
      (((G₁.sum G₂).glue m.1 h).sum (strutsGraph (Untouched m ι))).map
        (attachHalfEdges m ι o hm) := by
  set B := G₁.sum (G₂.sum (strutsGraph J)) with hB
  refine glue_eq_map_of_reach B (matching_matching _) h' _ _ fun a => ?_
  have hbase : ∀ z : HalfEdge (V ⊕ W) {x : L ⊕ M // m.1 x = x},
      B.Reach (matching (attach m ι o))
        (glueIncl _ (attachHalfEdges m ι o hm (sumEquiv _ _ _ _ (Sum.inl z))))
        (fromBase (glueIncl m.1 z)) := by
    rintro (⟨v | w, i⟩ | ⟨l | e, hfix⟩)
    · exact Reach.refl _ _ _
    · exact Reach.refl _ _ _
    · change B.Reach _ (Sum.inr (Sum.inr (Sum.inr (ι ⟨l, isItem_of_fixed m hfix⟩,
        !o ⟨l, isItem_of_fixed m hfix⟩)))) (Sum.inr (Sum.inl l))
      refine (reach_pair B _ _).trans ?_
      rw [hB, pair_strutEnd, Bool.not_not, ← attachEnd_item m ι o (isItem_of_fixed m hfix),
        ← attach_apply]
      refine (reach_legMap _ _ _).trans ?_
      rw [legMap_inr, matching_inr_apply]
      exact Reach.refl _ _ _
    · exact Reach.refl _ _ _
  obtain ⟨z | z, rfl⟩ := (sumEquiv (V ⊕ W) Empty {x : L ⊕ M // m.1 x = x}
    (Untouched m ι × Bool)).surjective a
  · rw [sum_pair_inl]
    refine (hbase z).trans (Reach.trans ?_ ((hbase _).symm (matching_matching _)))
    rw [glueIncl_glue_pair]
    exact reach_fromBase m ι o G₁ G₂ hm (reach_glueEnd _ _ _)
  · rcases z with ⟨v, _⟩ | ⟨u, b⟩
    · exact v.elim
    · rw [sum_pair_inr]
      change B.Reach _ (Sum.inr (Sum.inr (Sum.inr (u.1, b))))
        (Sum.inr (Sum.inr (Sum.inr (u.1, !b))))
      have h1 := reach_pair B (matching (attach m ι o))
        (Sum.inr (Sum.inr (Sum.inr (u.1, b))))
      rwa [hB, pair_strutEnd] at h1

/-- The class of the glued graph of an attachment. -/
theorem openClass_glue_attach {k : Type*} [CommRing k] {p : ℕ} (hm : CrossValid m)
    (h : (G₁.sum G₂).GlueValid m.1)
    (h' : (G₁.sum (G₂.sum (strutsGraph J))).GlueValid (matching (attach m ι o)))
    (col : L ⊕ (M ⊕ J × Bool) → Colour p) :
    openClass k (fun x : {x : L ⊕ (M ⊕ J × Bool) // matching (attach m ι o) x = x} => col x.1)
        (((G₁.sum (G₂.sum (strutsGraph J))).glue (matching (attach m ι o)) h').cls k) =
      openClass k (fun x => col (freeEnd m ι o (Sum.inl x))) (((G₁.sum G₂).glue m.1 h).cls k) *
        openClass k (fun x => col (freeEnd m ι o (Sum.inr x)))
          ((strutsGraph (Untouched m ι)).cls k) := by
  rw [glue_attach m ι o G₁ G₂ hm h h', openClass_cls, attachHalfEdges,
    openValue_map _ _ _ (Sum.elim (fun x => col (freeEnd m ι o (Sum.inl x)))
      fun x => col (freeEnd m ι o (Sum.inr x))) _ (by rintro (x | x) <;> rfl),
    ← openClass_cls, ← Space.union_cls_cls, openClass_union]

end GaussianParts

end Jacobi

end
