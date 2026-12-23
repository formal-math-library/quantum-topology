/-
The cells of the two triangulations of a bubble H-move.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.PillowVertices
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.Steps.PillowCells

/-!
# The cells across a bubble

The vertices after a bubble move are those before it and the new one. The faces after it are the
faces before it other than the opened one, two outer faces of the pillow and its three inner
ones; the edges are those before it and the three edges at the new vertex.

## Main results

* `SpineCalculus.BubbleHMove.exists_vertexEquiv`, `SpineCalculus.BubbleHMove.exists_faceEquiv`,
  `SpineCalculus.BubbleHMove.exists_edgeEquiv`, `SpineCalculus.BubbleHMove.exists_tetEquiv`.
-/

open Equiv TuraevViro TuraevViro.GluedTetrahedra

noncomputable section

namespace SpineCalculus

variable {M : Type} [TopologicalSpace M] {L L' : Set M} {H : HTriangulation M L}
  {H' : HTriangulation M L'}

namespace BubbleHMove

variable (m : BubbleHMove H H')

/-- The new vertex of a bubble. -/
def newVertex : cornerSet H' :=
  cornerVertex H' (m.pillow 0) (m.label 0 3)

/-- The vertices after a bubble move are those before it and the new one. -/
theorem exists_vertexEquiv : ∃ e : cornerSet H ⊕ Unit ≃ cornerSet H',
    (∀ t a, e (.inl (cornerVertex H t a)) = cornerVertex H' (m.keep t).1 a) ∧
      e (.inr ()) = m.newVertex := by
  obtain ⟨e, he⟩ := exists_vertexEmbedding_of_crushesTo m.crushes fun t u a b h =>
    corner_keep_of_bubble H.quasiRegular.1 H'.quasiRegular.1 m.toBubbleMove h
  refine ⟨Equiv.ofBijective (Sum.elim e fun _ => m.newVertex) ⟨?_, ?_⟩, he, rfl⟩
  · refine e.injective.sumElim (fun _ _ _ => rfl) fun x _ => ?_
    obtain ⟨_, ⟨t, a⟩, rfl⟩ := x
    rw [show (⟨_, ⟨(t, a), rfl⟩⟩ : cornerSet H) = cornerVertex H t a from rfl, he]
    exact fun h => corner_keep_ne_of_bubble H'.quasiRegular.1 m.toBubbleMove t a
      (congrArg Subtype.val h)
  · rintro ⟨_, ⟨t', c⟩, rfl⟩
    rcases exists_corner_eq_of_bubble H'.quasiRegular.1 m.toBubbleMove t' c with
      h | ⟨t, a, h⟩
    · exact ⟨.inr (), Subtype.ext h.symm⟩
    · exact ⟨.inl (cornerVertex H t a), (he t a).trans (Subtype.ext h.symm)⟩

/-- The tetrahedra after a bubble move are those before it and the two new ones. -/
theorem exists_tetEquiv : ∃ E : H.tri.Tet ⊕ Fin 2 ≃ H'.tri.Tet,
    (∀ t, E (.inl t) = (m.keep t).1) ∧ ∀ p, E (.inr p) = m.pillow p := by
  refine ⟨Equiv.ofBijective (Sum.elim (fun t => (m.keep t).1) m.pillow) ⟨?_, ?_⟩,
    fun _ => rfl, fun _ => rfl⟩
  · exact (Subtype.val_injective.comp m.keep.injective).sumElim m.pillow_injective
      fun t p h => (m.keep t).2 ⟨p, h.symm⟩
  · intro t'
    by_cases h : t' ∈ Set.range m.pillow
    · obtain ⟨p, rfl⟩ := h
      exact ⟨.inr p, rfl⟩
    · exact ⟨.inl (m.keep.symm ⟨t', h⟩), by simp⟩

/-- The face that is opened. -/
def openedFace : H.tri.Face :=
  faceAt H.tri m.outerSide

/-- Either side of the opened face has that face. -/
theorem faceAt_bubbleSide (p : Fin 2) :
    faceAt H.tri (bubbleSide m.toBubbleMove p) = m.openedFace := by
  fin_cases p
  · rfl
  · exact faceAt_neighbourSide m.outerSide

/-- A side of the opened face is one of its two sides. -/
theorem exists_bubbleSide_eq {x : H.tri.Tet × Fin 4} (h : faceAt H.tri x = m.openedFace) :
    ∃ p, x = bubbleSide m.toBubbleMove p := by
  rcases eq_or_eq_neighbourSide_of_faceAt_eq h with e | e
  exacts [⟨0, e⟩, ⟨1, e⟩]

/-- The two sides of the opened face are different. -/
theorem bubbleSide_injective : Function.Injective (bubbleSide m.toBubbleMove) := by
  intro p q h
  have hp := (glue_bubbleSide m.toBubbleMove p).1
  rw [h, (glue_bubbleSide m.toBubbleMove q).1, Prod.mk.injEq] at hp
  exact (m.pillow_injective hp.1).symm

/-- The faces after a bubble move: the kept ones, the two outer faces of the pillow and its three
inner ones, with the sides that they have at kept and at named corners. -/
theorem exists_faceEquiv :
    ∃ E : {f // f ≠ m.openedFace} ⊕ (Fin 2 ⊕ Fin 3) ≃ H'.tri.Face,
      (∀ t a (h : faceAt H.tri (t, a) ≠ m.openedFace),
        faceAt H'.tri ((m.keep t).1, a) = E (.inl ⟨_, h⟩)) ∧
      (∀ p, faceAt H'.tri ((m.keep (bubbleSide m.toBubbleMove p).1).1,
        (bubbleSide m.toBubbleMove p).2) = E (.inr (.inl p))) ∧
      (∀ p, faceAt H'.tri (m.pillow p, m.label p 3) = E (.inr (.inl p))) ∧
      ∀ p (q : Fin 3), faceAt H'.tri (m.pillow p, m.label p q.castSucc) = E (.inr (.inr q)) := by
  classical
  obtain ⟨ET, hk, hp⟩ := m.exists_tetEquiv
  let ι := {f // f ≠ m.openedFace} ⊕ (Fin 2 ⊕ Fin 3)
  -- the sides that represent the names
  have hrep : ∀ f : {f // f ≠ m.openedFace}, ∃ x, faceAt H.tri x = f.1 :=
    fun f => exists_faceAt_eq f.1
  choose rep hrep using hrep
  let r : ι → H'.tri.Tet × Fin 4 := Sum.elim (fun f => ((m.keep (rep f).1).1, (rep f).2))
    (Sum.elim (fun p => (m.pillow p, m.label p 3))
      fun q => (m.pillow 0, m.label 0 q.castSucc))
  -- the names of the sides
  let nm : Fin 2 → Fin 4 → Fin 2 ⊕ Fin 3 := fun p o =>
    if h : o = 3 then .inl p else .inr (o.castPred (by simpa [Fin.ext_iff] using h))
  have hnm : ∀ p, nm p 3 = .inl p := fun p => dif_pos rfl
  have hnm' : ∀ p q, nm p (Fin.castSucc q) = .inr q := by decide
  let nk : H.tri.Tet → Fin 4 → ι := fun t a =>
    if h : faceAt H.tri (t, a) = m.openedFace then
      .inr (.inl (m.exists_bubbleSide_eq h).choose)
    else .inl ⟨faceAt H.tri (t, a), h⟩
  have hnk : ∀ p, nk (bubbleSide m.toBubbleMove p).1 (bubbleSide m.toBubbleMove p).2 =
      .inr (.inl p) := fun p => by
    have h : faceAt H.tri ((bubbleSide m.toBubbleMove p).1, (bubbleSide m.toBubbleMove p).2) =
        m.openedFace := m.faceAt_bubbleSide p
    simp only [nk, dif_pos h]
    exact congrArg (Sum.inr ∘ Sum.inl)
      (m.bubbleSide_injective (m.exists_bubbleSide_eq h).choose_spec.symm)
  have hnk' : ∀ t a (h : faceAt H.tri (t, a) ≠ m.openedFace), nk t a = .inl ⟨_, h⟩ :=
    fun t a h => dif_neg h
  let name : H'.tri.Tet × Fin 4 → ι := fun x =>
    Sum.elim (fun t => nk t x.2) (fun p => .inr (nm p ((m.label p).symm x.2))) (ET.symm x.1)
  have hname_keep : ∀ t a, name ((m.keep t).1, a) = nk t a := fun t a => by
    simp [name, ← hk]
  have hname_pillow : ∀ p o, name (m.pillow p, m.label p o) = .inr (nm p o) := fun p o => by
    simp [name, ← hp]
  have hside : ∀ x : H'.tri.Tet × Fin 4, (∃ t a, x = ((m.keep t).1, a) ∧
        faceAt H.tri (t, a) ≠ m.openedFace) ∨
      (∃ p, x = ((m.keep (bubbleSide m.toBubbleMove p).1).1, (bubbleSide m.toBubbleMove p).2)) ∨
      (∃ p, x = (m.pillow p, m.label p 3)) ∨
      ∃ p, ∃ q : Fin 3, x = (m.pillow p, m.label p q.castSucc) := by
    rintro ⟨t', a⟩
    by_cases ht : t' ∈ Set.range m.pillow
    · obtain ⟨p, rfl⟩ := ht
      obtain ⟨o, rfl⟩ := (m.label p).surjective a
      rcases Fin.eq_castSucc_or_eq_last o with ⟨q, rfl⟩ | rfl
      exacts [.inr (.inr (.inr ⟨p, q, rfl⟩)), .inr (.inr (.inl ⟨p, rfl⟩))]
    · obtain ⟨t, rfl⟩ : ∃ t, (m.keep t).1 = t' := ⟨m.keep.symm ⟨t', ht⟩, by simp⟩
      by_cases h : faceAt H.tri (t, a) = m.openedFace
      · obtain ⟨p, e⟩ := m.exists_bubbleSide_eq h
        exact .inr (.inl ⟨p, by rw [← e]⟩)
      · exact .inl ⟨t, a, rfl, h⟩
  have hinner : ∀ p (q : Fin 3), H'.tri.neighbourSide (m.pillow p) (m.label p q.castSucc) =
      (m.pillow (p + 1), m.label (p + 1) q.castSucc) := fun p q =>
    (glue_bubble_inner m.toBubbleMove p (Fin.castSucc_lt_last q).ne).1
  -- gluings between kept sides away from the opened face are the old ones
  have hold : ∀ t a, faceAt H.tri (t, a) ≠ m.openedFace →
      H'.tri.neighbourSide (m.keep t).1 a =
        ((m.keep (H.tri.neighbourSide t a).1).1, (H.tri.neighbourSide t a).2) := fun t a h => by
    rcases bubbleSide_or_glue_keep m.toBubbleMove t a with ⟨p, e⟩ | e
    · exact absurd (by rw [e, m.faceAt_bubbleSide]) h
    · exact e.1
  have houter : ∀ p, H'.tri.neighbourSide (m.pillow p) (m.label p 3) =
      ((m.keep (bubbleSide m.toBubbleMove p).1).1, (bubbleSide m.toBubbleMove p).2) := fun p => by
    have e := H'.tri.neighbourSide_neighbourSide
      (m.keep (bubbleSide m.toBubbleMove p).1).1 (bubbleSide m.toBubbleMove p).2
    rwa [(glue_bubbleSide m.toBubbleMove p).1] at e
  refine (exists_equiv_face r name ?_ ?_ ?_).elim fun E ⟨_, hE'⟩ =>
    ⟨E, fun t a h => ?_, fun p => ?_, fun p => ?_, fun p q => ?_⟩
  · rintro x
    rcases hside x with ⟨t, a, rfl, h⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨p, q, rfl⟩
    · have h' : faceAt H.tri ((H.tri.neighbourSide t a).1, (H.tri.neighbourSide t a).2) ≠
          m.openedFace := by
        rw [Prod.mk.eta, faceAt_neighbourSide (t, a)]
        exact h
      rw [hold t a h, hname_keep, hname_keep, hnk' t a h, hnk' _ _ h']
      exact congrArg Sum.inl (Subtype.ext (faceAt_neighbourSide (t, a)))
    · rw [(glue_bubbleSide m.toBubbleMove p).1, hname_pillow, hname_keep, hnk, hnm]
    · rw [houter, hname_keep, hname_pillow, hnk, hnm]
    · rw [hinner, hname_pillow, hname_pillow, hnm', hnm']
  · rintro (f | p | q)
    · have h : faceAt H.tri ((rep f).1, (rep f).2) ≠ m.openedFace := by
        rw [Prod.mk.eta, hrep]
        exact f.2
      change name (_, _) = _
      rw [hname_keep, hnk' _ _ h]
      exact congrArg Sum.inl (Subtype.ext (hrep f))
    · exact (hname_pillow _ _).trans (congrArg Sum.inr (hnm p))
    · exact (hname_pillow _ _).trans (congrArg Sum.inr (hnm' 0 q))
  · rintro x
    rcases hside x with ⟨t, a, rfl, h⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨p, q, rfl⟩
    · rw [hname_keep, hnk' t a h]
      rcases eq_or_eq_neighbourSide_of_faceAt_eq (hrep ⟨_, h⟩) with e | e
      · simp [r, e]
      · simp only [r, Sum.elim_inl]
        rw [e, ← hold t a h]
        exact faceAt_neighbourSide ((m.keep t).1, a)
    · rw [hname_keep, hnk]
      simp only [r, Sum.elim_inr, Sum.elim_inl]
      rw [← (glue_bubbleSide m.toBubbleMove p).1]
      exact faceAt_neighbourSide
        ((m.keep (bubbleSide m.toBubbleMove p).1).1, (bubbleSide m.toBubbleMove p).2)
    · rw [hname_pillow, hnm]
      rfl
    · rw [hname_pillow, hnm']
      simp only [r, Sum.elim_inr]
      fin_cases p
      · rfl
      · exact (faceAt_neighbourSide (m.pillow 0, m.label 0 q.castSucc)).symm.trans
          (congrArg (faceAt H'.tri) (hinner 0 q))
  · rw [← hE', hname_keep, hnk' t a h]
  · rw [← hE', hname_keep, hnk p]
  · rw [← hE', hname_pillow, hnm]
  · rw [← hE', hname_pillow, hnm']

/-- An edge of a new tetrahedron between named corners of the face is the edge of the side
glued to it. -/
theorem edgeOf_pillow_outer (p : Fin 2) {v w : Fin 4} (h : v ≠ w) (hv : v ≠ 3) (hw : w ≠ 3) :
    edgeOf H'.tri (m.keep (bubbleSide m.toBubbleMove p).1).1
        (bubbleMap m.toBubbleMove p v) (bubbleMap m.toBubbleMove p w) =
      edgeOf H'.tri (m.pillow p) (m.label p v) (m.label p w) := by
  obtain ⟨hn, hg⟩ := glue_bubbleSide m.toBubbleMove p
  have hne : ∀ {u : Fin 4}, u ≠ 3 →
      bubbleMap m.toBubbleMove p u ≠ (bubbleSide m.toBubbleMove p).2 := fun hu => by
    rw [← bubbleMap_apex m.toBubbleMove p]
    exact (bubbleMap m.toBubbleMove p).injective.ne hu
  rw [edgeOf_eq_joinEdge ((bubbleMap m.toBubbleMove p).injective.ne h),
    edgeOf_eq_joinEdge ((m.label p).injective.ne h),
    ← H'.tri.joinEdge_neighbourSide ((bubbleMap m.toBubbleMove p).injective.ne h) (hne hv)
      (hne hw), hn, hg]
  simp

/-- The two new tetrahedra of a bubble have like named edges in common. -/
theorem edgeOf_pillow_succ (p : Fin 2) {v w : Fin 4} (h : v ≠ w) :
    edgeOf H'.tri (m.pillow (p + 1)) (m.label (p + 1) v) (m.label (p + 1) w) =
      edgeOf H'.tri (m.pillow p) (m.label p v) (m.label p w) := by
  have key : ∀ v w : Fin 4, v ≠ w → ∃ o, o ≠ 3 ∧ v ≠ o ∧ w ≠ o := by decide
  obtain ⟨o, ho, hv, hw⟩ := key v w h
  obtain ⟨hn, hg⟩ := glue_bubble_inner m.toBubbleMove p ho
  rw [edgeOf_eq_joinEdge ((m.label _).injective.ne h),
    edgeOf_eq_joinEdge ((m.label p).injective.ne h),
    ← H'.tri.joinEdge_neighbourSide ((m.label p).injective.ne h) ((m.label p).injective.ne hv)
    ((m.label p).injective.ne hw), hn, hg]
  simp

/-- The edge before the move between two named corners of the opened face is read on either of
its sides. -/
theorem edgeOf_bubbleSide (p : Fin 2) {v w : Fin 4} (h : v ≠ w) (hv : v ≠ 3) (hw : w ≠ 3) :
    edgeOf H.tri (bubbleSide m.toBubbleMove p).1 (bubbleMap m.toBubbleMove p v)
        (bubbleMap m.toBubbleMove p w) =
      edgeOf H.tri m.outerSide.1 (m.outerMap v) (m.outerMap w) := by
  fin_cases p
  · rfl
  · rw [edgeOf_eq_joinEdge ((bubbleMap m.toBubbleMove _).injective.ne h),
      edgeOf_eq_joinEdge (m.outerMap.injective.ne h)]
    exact H.tri.joinEdge_neighbourSide (m.outerMap.injective.ne h)
      (m.outerMap_apex ▸ m.outerMap.injective.ne hv) (m.outerMap_apex ▸ m.outerMap.injective.ne hw)

open Classical in
/-- The edges after a bubble move: those before it and the three edges at the new vertex, with
their places at kept and at named corners. -/
theorem exists_edgeEquiv :
    ∃ E : H.tri.Edge ⊕ Fin 3 ≃ H'.tri.Edge,
      (∀ t a b, a ≠ b → edgeOf H'.tri (m.keep t).1 a b = E (.inl (edgeOf H.tri t a b))) ∧
      (∀ p v w, v ≠ w → v ≠ 3 → w ≠ 3 → edgeOf H'.tri (m.pillow p) (m.label p v) (m.label p w) =
        E (.inl (edgeOf H.tri m.outerSide.1 (m.outerMap v) (m.outerMap w)))) ∧
      ∀ p (u : Fin 3), edgeOf H'.tri (m.pillow p) (m.label p 3) (m.label p u.castSucc) =
        E (.inr u) := by
  obtain ⟨ET, hk, hp⟩ := m.exists_tetEquiv
  -- an old gluing of two edges holds after the move
  have hkept : ∀ f a c, a ≠ c → a ≠ (H.tri.side (f, false)).2 → c ≠ (H.tri.side (f, false)).2 →
      edgeOf H'.tri (m.keep (H.tri.side (f, true)).1).1 (H.tri.perm f a) (H.tri.perm f c) =
        edgeOf H'.tri (m.keep (H.tri.side (f, false)).1).1 a c := by
    intro f a c hac ha hc
    rw [← gluingPerm_side_false H.tri f, ← neighbourSide_side_false H.tri f]
    rcases bubbleSide_or_glue_keep m.toBubbleMove (H.tri.side (f, false)).1
      (H.tri.side (f, false)).2 with ⟨p, e⟩ | ⟨hn, hg⟩
    · obtain ⟨e1, e2⟩ : (H.tri.side (f, false)).1 = (bubbleSide m.toBubbleMove p).1 ∧
          (H.tri.side (f, false)).2 = (bubbleSide m.toBubbleMove p).2 := by simp [← e]
      obtain ⟨v, rfl⟩ := (bubbleMap m.toBubbleMove p).surjective a
      obtain ⟨w, rfl⟩ := (bubbleMap m.toBubbleMove p).surjective c
      have hvw : v ≠ w := fun h => hac (by rw [h])
      have hv : v ≠ 3 := fun h => ha (by rw [h, bubbleMap_apex, e2])
      have hw : w ≠ 3 := fun h => hc (by rw [h, bubbleMap_apex, e2])
      rw [e1, e2, neighbourSide_bubbleSide, ← Perm.mul_apply, ← Perm.mul_apply,
        gluingPerm_bubbleSide, m.edgeOf_pillow_outer (p + 1) hvw hv hw,
        m.edgeOf_pillow_outer p hvw hv hw, m.edgeOf_pillow_succ p hvw]
    · rw [edgeOf_eq_joinEdge ((H.tri.gluingPerm _ _).injective.ne hac), edgeOf_eq_joinEdge hac,
        ← H'.tri.joinEdge_neighbourSide (t := (m.keep (H.tri.side (f, false)).1).1) hac ha hc,
        hn, hg]
  obtain ⟨ψ, hψ⟩ := H.tri.exists_edgeLift (fun t a c => edgeOf H'.tri (m.keep t).1 a c)
    (fun t a c _ => edgeOf_swap (m.keep t).1 c a) hkept
  have hψ' : ∀ t a c, a ≠ c → ψ (edgeOf H.tri t a c) = edgeOf H'.tri (m.keep t).1 a c :=
    fun t a c h => by rw [edgeOf_eq_joinEdge h, hψ t a c h]
  let Φ : H.tri.Edge ⊕ Fin 3 → H'.tri.Edge := Sum.elim ψ
    fun u => edgeOf H'.tri (m.pillow 0) (m.label 0 3) (m.label 0 u.castSucc)
  -- the names of the edges of the pillow
  let nm : Fin 4 → Fin 4 → H.tri.Edge ⊕ Fin 3 := fun v w =>
    if hv : v = 3 then .inr (if hw : w = 3 then 0 else w.castPred (by simpa [Fin.ext_iff] using hw))
    else if w = 3 then .inr (v.castPred (by simpa [Fin.ext_iff] using hv))
      else .inl (edgeOf H.tri m.outerSide.1 (m.outerMap v) (m.outerMap w))
  let F : H'.tri.Tet → Fin 4 → Fin 4 → H.tri.Edge ⊕ Fin 3 := fun t' a c =>
    Sum.elim (fun t => .inl (edgeOf H.tri t a c))
      (fun p => nm ((m.label p).symm a) ((m.label p).symm c)) (ET.symm t')
  have hF_keep : ∀ t a c, F (m.keep t).1 a c = .inl (edgeOf H.tri t a c) := fun t a c => by
    simp [F, ← hk]
  have hF_pillow : ∀ p v w, F (m.pillow p) (m.label p v) (m.label p w) = nm v w :=
    fun p v w => by simp [F, ← hp]
  have hnm_old : ∀ v w, v ≠ 3 → w ≠ 3 →
      nm v w = .inl (edgeOf H.tri m.outerSide.1 (m.outerMap v) (m.outerMap w)) :=
    fun v w hv hw => by simp [nm, hv, hw]
  have hnm_new : ∀ u : Fin 3, nm 3 u.castSucc = .inr u := fun u => by
    fin_cases u <;> rfl
  have hnm_symm : ∀ v w, v ≠ w → nm v w = nm w v := fun v w h => by
    by_cases hv : v = 3
    · have hw : w ≠ 3 := fun hw => h (hv.trans hw.symm)
      simp [nm, hv, hw]
    · by_cases hw : w = 3
      · simp [nm, hv, hw]
      · rw [hnm_old v w hv hw, hnm_old w v hw hv, edgeOf_swap]
  obtain ⟨g, hg⟩ := H'.tri.exists_edgeLift F (fun t' a c h => by
      by_cases ht : t' ∈ Set.range m.pillow
      · obtain ⟨p, rfl⟩ := ht
        obtain ⟨v, rfl⟩ := (m.label p).surjective a
        obtain ⟨w, rfl⟩ := (m.label p).surjective c
        rw [hF_pillow, hF_pillow, hnm_symm v w fun e => h (by rw [e])]
      · obtain ⟨t, rfl⟩ : ∃ t, (m.keep t).1 = t' := ⟨m.keep.symm ⟨t', ht⟩, by simp⟩
        rw [hF_keep, hF_keep, edgeOf_swap]) fun f a c hac ha hc => by
    rw [← gluingPerm_side_false H'.tri f, ← neighbourSide_side_false H'.tri f]
    generalize H'.tri.side (f, false) = x at ha hc ⊢
    obtain ⟨t', b⟩ := x
    by_cases ht : t' ∈ Set.range m.pillow
    · obtain ⟨p, rfl⟩ := ht
      obtain ⟨o, rfl⟩ := (m.label p).surjective b
      obtain ⟨v, rfl⟩ := (m.label p).surjective a
      obtain ⟨w, rfl⟩ := (m.label p).surjective c
      rw [hF_pillow]
      by_cases ho : o = 3
      · subst ho
        have hvw : v ≠ w := fun e => hac (by rw [e])
        have hv : v ≠ 3 := fun e => ha (by rw [e])
        have hw : w ≠ 3 := fun e => hc (by rw [e])
        obtain ⟨h1, h2⟩ := glue_bubbleSide m.toBubbleMove p
        have e1 := H'.tri.neighbourSide_neighbourSide
          (m.keep (bubbleSide m.toBubbleMove p).1).1 (bubbleSide m.toBubbleMove p).2
        have e2 := H'.tri.gluingPerm_neighbourSide
          (m.keep (bubbleSide m.toBubbleMove p).1).1 (bubbleSide m.toBubbleMove p).2
        rw [h1, h2, ← Perm.inv_def, mul_inv_rev, inv_inv] at e2
        rw [h1] at e1
        simp only [e1, e2, Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply]
        rw [hF_keep, hnm_old v w hv hw, m.edgeOf_bubbleSide p hvw hv hw]
      · obtain ⟨h1, h2⟩ := glue_bubble_inner m.toBubbleMove p ho
        simp only [h1, h2, Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply, hF_pillow]
    · obtain ⟨t, rfl⟩ : ∃ t, (m.keep t).1 = t' := ⟨m.keep.symm ⟨t', ht⟩, by simp⟩
      rw [hF_keep]
      rcases bubbleSide_or_glue_keep m.toBubbleMove t b with ⟨p, e⟩ | ⟨hn, hg'⟩
      · obtain rfl : t = (bubbleSide m.toBubbleMove p).1 := congrArg Prod.fst e
        obtain rfl : b = (bubbleSide m.toBubbleMove p).2 := congrArg Prod.snd e
        obtain ⟨v, rfl⟩ := (bubbleMap m.toBubbleMove p).surjective a
        obtain ⟨w, rfl⟩ := (bubbleMap m.toBubbleMove p).surjective c
        have hvw : v ≠ w := fun e => hac (by rw [e])
        have hv : v ≠ 3 := fun e => ha (by rw [e, bubbleMap_apex])
        have hw : w ≠ 3 := fun e => hc (by rw [e, bubbleMap_apex])
        obtain ⟨h1, h2⟩ := glue_bubbleSide m.toBubbleMove p
        simp only [h1, h2, Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply, hF_pillow]
        rw [hnm_old v w hv hw, m.edgeOf_bubbleSide p hvw hv hw]
      · simp only [hn, hg', hF_keep, edgeOf_eq_joinEdge ((H.tri.gluingPerm t b).injective.ne hac),
          edgeOf_eq_joinEdge hac, H.tri.joinEdge_neighbourSide hac ha hc]
  have hg' : ∀ t' a c, a ≠ c → g (edgeOf H'.tri t' a c) = F t' a c := fun t' a c h => by
    rw [edgeOf_eq_joinEdge h, hg t' a c h]
  have hold : ∀ p v w, v ≠ w → v ≠ 3 → w ≠ 3 →
      edgeOf H'.tri (m.pillow p) (m.label p v) (m.label p w) =
        Φ (.inl (edgeOf H.tri m.outerSide.1 (m.outerMap v) (m.outerMap w))) := by
    intro p v w h hv hw
    rw [← m.edgeOf_bubbleSide p h hv hw, ← m.edgeOf_pillow_outer p h hv hw]
    exact (hψ' _ _ _ ((bubbleMap m.toBubbleMove p).injective.ne h)).symm
  have hnew : ∀ p (u : Fin 3), edgeOf H'.tri (m.pillow p) (m.label p 3) (m.label p u.castSucc) =
      Φ (.inr u) := fun p u => by
    fin_cases p
    · rfl
    · exact m.edgeOf_pillow_succ 0 (Fin.castSucc_lt_last u).ne'
  have hleft : ∀ x, g (Φ x) = x := by
    rintro (e | u)
    · obtain ⟨t, a, c, hac, rfl⟩ := exists_edgeOf_eq e
      simp only [Φ, Sum.elim_inl]
      rw [hψ' t a c hac, hg' _ _ _ hac, hF_keep]
    · simp only [Φ, Sum.elim_inr]
      have h3 : (3 : Fin 4) ≠ u.castSucc := (Fin.castSucc_lt_last u).ne'
      rw [hg' _ _ _ ((m.label 0).injective.ne h3), hF_pillow, hnm_new]
  have hsurj : Function.Surjective Φ := by
    intro e'
    obtain ⟨t', a, c, hac, rfl⟩ := exists_edgeOf_eq e'
    by_cases ht : t' ∈ Set.range m.pillow
    · obtain ⟨p, rfl⟩ := ht
      obtain ⟨v, rfl⟩ := (m.label p).surjective a
      obtain ⟨w, rfl⟩ := (m.label p).surjective c
      have hvw : v ≠ w := fun e => hac (by rw [e])
      rcases Fin.eq_castSucc_or_eq_last v with ⟨v, rfl⟩ | rfl
      · rcases Fin.eq_castSucc_or_eq_last w with ⟨w, rfl⟩ | rfl
        · exact ⟨_, (hold p _ _ hvw (Fin.castSucc_lt_last v).ne
            (Fin.castSucc_lt_last w).ne).symm⟩
        · exact ⟨.inr v, ((edgeOf_swap _ _ _).trans (hnew p v)).symm⟩
      · rcases Fin.eq_castSucc_or_eq_last w with ⟨w, rfl⟩ | rfl
        · exact ⟨.inr w, (hnew p w).symm⟩
        · exact absurd rfl hvw
    · obtain ⟨t, rfl⟩ : ∃ t, (m.keep t).1 = t' := ⟨m.keep.symm ⟨t', ht⟩, by simp⟩
      exact ⟨.inl (edgeOf H.tri t a c), hψ' t a c hac⟩
  exact ⟨Equiv.ofBijective Φ ⟨Function.LeftInverse.injective hleft, hsurj⟩,
    fun t a b h => (hψ' t a b h).symm, hold, hnew⟩

end BubbleHMove

end SpineCalculus

end
