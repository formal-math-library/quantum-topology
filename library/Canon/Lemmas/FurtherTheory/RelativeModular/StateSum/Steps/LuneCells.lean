/-
The cells of the two triangulations of a lune H-move.
-/
import Canon.Lemmas.ThreeDIndex.Moves.ZeroTwo.Edges
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.PillowVertices
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.Steps.PillowCells

/-!
# The cells across a lune

The vertices before a lune move are those after it. The faces after it are the faces before it
other than the two cut ones, four outer faces of the pillow and its two inner ones; the edges
are those before it other than the common edge, the two halves of that and the new edge.

## Main results

* `SpineCalculus.LuneHMove.exists_vertexEquiv`, `SpineCalculus.LuneHMove.exists_faceEquiv`,
  `SpineCalculus.LuneHMove.exists_edgeEquiv`, `SpineCalculus.LuneHMove.exists_tetEquiv`.
-/

open Equiv TuraevViro TuraevViro.GluedTetrahedra

noncomputable section

namespace SpineCalculus

variable {M : Type} [TopologicalSpace M] {L L' : Set M} {H : HTriangulation M L}
  {H' : HTriangulation M L'}

namespace LuneHMove

variable (m : LuneHMove H H')

/-- The vertices before a lune move are those after it. -/
theorem exists_vertexEquiv : ∃ e : cornerSet H ≃ cornerSet H',
    ∀ t a, e (cornerVertex H t a) = cornerVertex H' (m.keep t).1 a := by
  obtain ⟨e, he⟩ := exists_vertexEmbedding_of_crushesTo m.crushes fun t u a b h =>
    corner_keep_of_lune H.quasiRegular.1 H'.quasiRegular.1 m.toZeroTwoMove h
  refine ⟨Equiv.ofBijective e ⟨e.injective, ?_⟩, he⟩
  rintro ⟨_, ⟨t', c⟩, rfl⟩
  obtain ⟨t, a, h⟩ := exists_corner_eq_of_lune H'.quasiRegular.1 m.toZeroTwoMove t' c
  exact ⟨cornerVertex H t a, (he t a).trans (Subtype.ext h.symm)⟩

/-- The tetrahedra after a lune move are those before it and the two new ones. -/
theorem exists_tetEquiv : ∃ E : H.tri.Tet ⊕ Fin 2 ≃ H'.tri.Tet,
    (∀ t, E (.inl t) = (m.keep t).1) ∧ ∀ p, E (.inr p) = m.pillow p := by
  refine ⟨Equiv.ofBijective (Sum.elim (fun t => (m.keep t).1) m.pillow) ⟨?_, ?_⟩,
    fun _ => rfl, fun _ => rfl⟩
  · exact (Subtype.val_injective.comp m.keep.injective).sumElim m.pillow_injective
      fun t p h => (m.keep t).2 ⟨p, h.symm⟩
  · intro t'
    rcases m.toZeroTwoMove.tet_cases t' with ⟨p, rfl⟩ | ⟨t, rfl⟩
    exacts [⟨.inr p, rfl⟩, ⟨.inl t, rfl⟩]

/-- One of the two faces that are cut. -/
def cutFace (i : Fin 2) : H.tri.Face :=
  faceAt H.tri (m.outerSide i)

/-- Either side of a cut face has that face. -/
theorem faceAt_cutSide (p i : Fin 2) :
    faceAt H.tri (m.toZeroTwoMove.cutSide p i) = m.cutFace i := by
  fin_cases p
  · rfl
  · exact faceAt_neighbourSide (m.outerSide i)

/-- The two cut faces differ. -/
theorem cutFace_injective : Function.Injective m.cutFace := by
  have h : m.cutFace 1 ≠ m.cutFace 0 := fun e => by
    rcases eq_or_eq_neighbourSide_of_faceAt_eq e with e | e
    exacts [m.faces_ne.1 e, m.faces_ne.2 e]
  intro i j e
  fin_cases i <;> fin_cases j <;> simp_all [eq_comm]

/-- A side of a cut face is one of the cut sides. -/
theorem exists_cutSide_eq {x : H.tri.Tet × Fin 4} {i : Fin 2}
    (h : faceAt H.tri x = m.cutFace i) : ∃ p, x = m.toZeroTwoMove.cutSide p i := by
  rcases eq_or_eq_neighbourSide_of_faceAt_eq h with e | e
  exacts [⟨0, e⟩, ⟨1, e⟩]

/-- The faces after a lune move: the kept ones, the four outer faces of the pillow and its two
inner ones, with the sides that they have at kept and at named corners. -/
theorem exists_faceEquiv :
    ∃ E : {f // f ∉ Set.range m.cutFace} ⊕ (Fin 2 × Fin 2 ⊕ Fin 2) ≃ H'.tri.Face,
      (∀ t a (h : faceAt H.tri (t, a) ∉ Set.range m.cutFace),
        faceAt H'.tri ((m.keep t).1, a) = E (.inl ⟨_, h⟩)) ∧
      (∀ p i, faceAt H'.tri ((m.keep (m.toZeroTwoMove.cutSide p i).1).1,
        (m.toZeroTwoMove.cutSide p i).2) = E (.inr (.inl (p, i)))) ∧
      (∀ p i, faceAt H'.tri (m.pillow p, m.label p (cavityApex i)) = E (.inr (.inl (p, i)))) ∧
      ∀ p q, faceAt H'.tri (m.pillow p, m.label p (![0, 1] q)) = E (.inr (.inr q)) := by
  classical
  obtain ⟨ET, hk, hp⟩ := m.exists_tetEquiv
  let ι := {f // f ∉ Set.range m.cutFace} ⊕ (Fin 2 × Fin 2 ⊕ Fin 2)
  -- the sides that represent the names
  have hrep : ∀ f : {f // f ∉ Set.range m.cutFace}, ∃ x, faceAt H.tri x = f.1 :=
    fun f => exists_faceAt_eq f.1
  choose rep hrep using hrep
  let r : ι → H'.tri.Tet × Fin 4 := Sum.elim (fun f => ((m.keep (rep f).1).1, (rep f).2))
    (Sum.elim (fun pi => (m.pillow pi.1, m.label pi.1 (cavityApex pi.2)))
      fun q => (m.pillow 0, m.label 0 (![0, 1] q)))
  -- the names of the sides
  let nm : Fin 2 → Fin 4 → Fin 2 × Fin 2 ⊕ Fin 2 := fun p o =>
    if o = 0 then .inr 0 else if o = 1 then .inr 1 else if o = cavityApex 0 then .inl (p, 0)
      else .inl (p, 1)
  have hnm : ∀ p i, nm p (cavityApex i) = .inl (p, i) := by decide
  have hnm' : ∀ p q, nm p (![0, 1] q) = .inr q := by decide
  let nk : H.tri.Tet → Fin 4 → ι := fun t a =>
    if h : ∃ pi : Fin 2 × Fin 2, (t, a) = m.toZeroTwoMove.cutSide pi.1 pi.2 then
      .inr (.inl h.choose)
    else .inl ⟨faceAt H.tri (t, a), fun ⟨i, hi⟩ => h
      ((m.exists_cutSide_eq hi.symm).elim fun p e => ⟨(p, i), e⟩)⟩
  have hnk : ∀ p i, nk (m.toZeroTwoMove.cutSide p i).1 (m.toZeroTwoMove.cutSide p i).2 =
      .inr (.inl (p, i)) := fun p i => by
    have h : ∃ pi : Fin 2 × Fin 2, ((m.toZeroTwoMove.cutSide p i).1,
        (m.toZeroTwoMove.cutSide p i).2) = m.toZeroTwoMove.cutSide pi.1 pi.2 := ⟨(p, i), rfl⟩
    obtain ⟨e1, e2⟩ := m.toZeroTwoMove.cutSide_injective h.choose_spec
    simp only [nk, dif_pos h]
    exact congrArg (Sum.inr ∘ Sum.inl) (Prod.ext e1.symm e2.symm)
  have hnk' : ∀ t a (h : faceAt H.tri (t, a) ∉ Set.range m.cutFace),
      nk t a = .inl ⟨_, h⟩ := fun t a h => by
    have h' : ¬∃ pi : Fin 2 × Fin 2, (t, a) = m.toZeroTwoMove.cutSide pi.1 pi.2 := fun ⟨pi, e⟩ =>
      h ⟨pi.2, by rw [e, m.faceAt_cutSide]⟩
    simp only [nk, dif_neg h']
  let name : H'.tri.Tet × Fin 4 → ι := fun x =>
    Sum.elim (fun t => nk t x.2) (fun p => .inr (nm p ((m.label p).symm x.2))) (ET.symm x.1)
  have hname_keep : ∀ t a, name ((m.keep t).1, a) = nk t a := fun t a => by
    simp [name, ← hk]
  have hname_pillow : ∀ p o, name (m.pillow p, m.label p o) = .inr (nm p o) := fun p o => by
    simp [name, ← hp]
  have hside : ∀ x : H'.tri.Tet × Fin 4, (∃ t a, x = ((m.keep t).1, a) ∧
        faceAt H.tri (t, a) ∉ Set.range m.cutFace) ∨
      (∃ p i, x = ((m.keep (m.toZeroTwoMove.cutSide p i).1).1, (m.toZeroTwoMove.cutSide p i).2)) ∨
      (∃ p i, x = (m.pillow p, m.label p (cavityApex i))) ∨
      ∃ p q, x = (m.pillow p, m.label p (![0, 1] q)) := by
    rintro ⟨t', a⟩
    rcases m.toZeroTwoMove.tet_cases t' with ⟨p, rfl⟩ | ⟨t, rfl⟩
    · obtain ⟨o, rfl⟩ := (m.label p).surjective a
      rcases ZeroTwoMove.apex_cases o with (rfl | rfl) | ⟨i, rfl⟩
      exacts [.inr (.inr (.inr ⟨p, 0, rfl⟩)), .inr (.inr (.inr ⟨p, 1, rfl⟩)),
        .inr (.inr (.inl ⟨p, i, rfl⟩))]
    · by_cases h : faceAt H.tri (t, a) ∈ Set.range m.cutFace
      · obtain ⟨i, hi⟩ := h
        obtain ⟨p, e⟩ := m.exists_cutSide_eq hi.symm
        exact .inr (.inl ⟨p, i, by rw [← e]⟩)
      · exact .inl ⟨t, a, rfl, h⟩
  have hinner : ∀ p q, H'.tri.neighbourSide (m.pillow p) (m.label p (![0, 1] q)) =
      (m.pillow (p + 1), m.label (p + 1) (![0, 1] q)) := fun p q =>
    (m.toZeroTwoMove.glue_pillow_inner p _ (by fin_cases q <;> simp)).1
  -- gluings between kept sides away from the cut faces are the old ones
  have hold : ∀ t a, faceAt H.tri (t, a) ∉ Set.range m.cutFace →
      H'.tri.neighbourSide (m.keep t).1 a =
        ((m.keep (H.tri.neighbourSide t a).1).1, (H.tri.neighbourSide t a).2) := fun t a h => by
    rcases m.toZeroTwoMove.cut_or_glue_keep t a with ⟨p, i, e⟩ | e
    · exact absurd ⟨i, by rw [e, m.faceAt_cutSide]⟩ h
    · exact e.1
  refine (exists_equiv_face r name ?_ ?_ ?_).elim fun E ⟨_, hE'⟩ =>
    ⟨E, fun t a h => ?_, fun p i => ?_, fun p i => ?_, fun p q => ?_⟩
  · rintro x
    rcases hside x with ⟨t, a, rfl, h⟩ | ⟨p, i, rfl⟩ | ⟨p, i, rfl⟩ | ⟨p, q, rfl⟩
    · have h' : faceAt H.tri ((H.tri.neighbourSide t a).1, (H.tri.neighbourSide t a).2) ∉
          Set.range m.cutFace := by
        rw [Prod.mk.eta, faceAt_neighbourSide (t, a)]
        exact h
      rw [hold t a h, hname_keep, hname_keep, hnk' t a h, hnk' _ _ h']
      exact congrArg Sum.inl (Subtype.ext (faceAt_neighbourSide (t, a)))
    · rw [(m.toZeroTwoMove.glue_cutSide p i).1, hname_pillow, hname_keep, hnk, hnm]
    · rw [(m.toZeroTwoMove.glue_pillow_outer p i).1, hname_keep, hname_pillow, hnk, hnm]
    · rw [hinner, hname_pillow, hname_pillow, hnm', hnm']
  · rintro (f | ⟨p, i⟩ | q)
    · have h : faceAt H.tri ((rep f).1, (rep f).2) ∉ Set.range m.cutFace := by
        rw [Prod.mk.eta, hrep]
        exact f.2
      change name (_, _) = _
      rw [hname_keep, hnk' _ _ h]
      exact congrArg Sum.inl (Subtype.ext (hrep f))
    · exact (hname_pillow _ _).trans (congrArg Sum.inr (hnm p i))
    · exact (hname_pillow _ _).trans (congrArg Sum.inr (hnm' 0 q))
  · rintro x
    rcases hside x with ⟨t, a, rfl, h⟩ | ⟨p, i, rfl⟩ | ⟨p, i, rfl⟩ | ⟨p, q, rfl⟩
    · rw [hname_keep, hnk' t a h]
      rcases eq_or_eq_neighbourSide_of_faceAt_eq (hrep ⟨_, h⟩) with e | e
      · simp [r, e]
      · simp only [r, Sum.elim_inl]
        rw [e, ← hold t a h]
        exact faceAt_neighbourSide ((m.keep t).1, a)
    · rw [hname_keep, hnk]
      simp only [r, Sum.elim_inr, Sum.elim_inl]
      rw [← (m.toZeroTwoMove.glue_cutSide p i).1]
      exact faceAt_neighbourSide
        ((m.keep (m.toZeroTwoMove.cutSide p i).1).1, (m.toZeroTwoMove.cutSide p i).2)
    · rw [hname_pillow, hnm]
      rfl
    · rw [hname_pillow, hnm']
      simp only [r, Sum.elim_inr]
      fin_cases p
      · rfl
      · exact (faceAt_neighbourSide (m.pillow 0, m.label 0 (![0, 1] q))).symm.trans
          (congrArg (faceAt H'.tri) (hinner 0 q))
  · rw [← hE', hname_keep, hnk' t a h]
  · rw [← hE', hname_keep, hnk p i]
  · rw [← hE', hname_pillow, hnm]
  · rw [← hE', hname_pillow, hnm']

/-- The edge between the two named ends of the common edge. -/
def oldEdge : H.tri.Edge :=
  edgeOf H.tri (m.outerSide 0).1 (m.outerMap 0 0) (m.outerMap 0 1)

/-- The edges after a lune move: those before it other than the common edge, its two halves and
the new edge, with their places at kept and at named corners. -/
theorem exists_edgeEquiv :
    ∃ E : {e // e ≠ m.oldEdge} ⊕ (Fin 2 ⊕ Unit) ≃ H'.tri.Edge,
      (∀ p, edgeOf H'.tri (m.pillow p) (m.label p 0) (m.label p 1) = E (.inr (.inl p))) ∧
      (∀ p, edgeOf H'.tri (m.pillow p) (m.label p 2) (m.label p 3) = E (.inr (.inr ()))) ∧
      (∀ t a b, a ≠ b → ∀ h : edgeOf H.tri t a b ≠ m.oldEdge,
        edgeOf H'.tri (m.keep t).1 a b = E (.inl ⟨_, h⟩)) ∧
      ∀ t a b, a ≠ b → edgeOf H.tri t a b = m.oldEdge →
        ∃ p, edgeOf H'.tri (m.keep t).1 a b = E (.inr (.inl p)) := by
  obtain ⟨E, hmid, hhalf, hkeep⟩ := m.toZeroTwoMove.exists_edgeEquiv
  have h01 : ∀ p, m.label p 0 ≠ m.label p 1 := fun p => (m.label p).injective.ne (by decide)
  have h23 : ∀ p, m.label p 2 ≠ m.label p 3 := fun p => (m.label p).injective.ne (by decide)
  have hs : m.toZeroTwoMove.splitEdge = m.oldEdge :=
    (edgeOf_eq_joinEdge ((m.outerMap 0).injective.ne (by decide))).symm
  let R : {e // e ≠ m.oldEdge} ⊕ (Fin 2 ⊕ Unit) ≃
      Option ({e // e ≠ m.toZeroTwoMove.splitEdge} ⊕ Fin 2) :=
    ((Equiv.sumAssoc _ _ _).symm.trans ((Equiv.sumCongr (Equiv.sumCongr
      (Equiv.subtypeEquivRight fun e => by rw [hs]) (Equiv.refl _))
        (Equiv.refl Unit)).trans (Equiv.optionEquivSumPUnit.{0} _).symm))
  refine ⟨R.trans E, fun p => ?_, fun p => ?_, fun t a b hab h => ?_, fun t a b hab h => ?_⟩
  · rw [edgeOf_eq_joinEdge (h01 p)]
    exact (hhalf p).symm
  · rw [edgeOf_eq_joinEdge (h23 p)]
    refine Eq.trans ?_ hmid.symm
    fin_cases p
    · rfl
    · exact m.toZeroTwoMove.joinEdge_pillow_succ 0 (by decide) (by decide)
  · rw [edgeOf_eq_joinEdge hab]
    have h' : H.tri.joinEdge t a b ≠ m.toZeroTwoMove.splitEdge := by
      rwa [hs, ← edgeOf_eq_joinEdge hab]
    rw [hkeep t a b hab h']
    exact congrArg (fun e => E (some (Sum.inl e))) (Subtype.ext (edgeOf_eq_joinEdge hab).symm)
  · obtain ⟨p, hp⟩ := m.toZeroTwoMove.exists_halfEdge t hab
      (by rw [← edgeOf_eq_joinEdge hab, h, hs])
    exact ⟨p, ((edgeOf_eq_joinEdge hab).trans hp).trans (hhalf p).symm⟩

end LuneHMove

end SpineCalculus

end
