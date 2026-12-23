/-
The colours of free faces and of marked points.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.Legs
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Torus.Colourings
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.PlacementRelation

/-!
# The free faces and the marked points of a coloured system

In a coloured system with smooth ends the free faces and the marked points of the ends have the same
colours.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.obj_eq_of_mate_eq_none`: the ends determine the colours.
* `FurtherTheorems.GeneralisedOrbifolds.perm_outMarks`,
  `FurtherTheorems.GeneralisedOrbifolds.perm_inMarks`: the lists of the objects at the free faces and
  at the marked points agree up to their order.
-/

open CategoryTheory MonoidalCategory DGGPR Function Set
open DefectTQFT DefectTQFT.TetraSystem FieldTheoryResults.Orbifold
open RibbonDiagramB (signedObj)
open scoped Manifold ContDiff

universe v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {S S' : DecoratedSurface C}
  {V : BordismB S.surface S'.surface}
  {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)} {d d' : T.DualData C}

/-- Smooth ends depend only on the colours of the free faces. -/
theorem hasSmoothEnds_congr (hd : HasSmoothEnds (S := S) (S' := S') (V := V) d)
    (h : ∀ a, T.mate a = none → d'.obj a = d.obj a) :
    HasSmoothEnds (S := S) (S' := S') (V := V) d' :=
  ⟨hd.free_smooth, ⟨fun a ha => by rw [h a ha]; exact hd.marksMatch.free a ha,
    hd.marksMatch.bottom, hd.marksMatch.top⟩⟩

/-- The colours of the free faces are those of the marked points. -/
theorem obj_eq_of_mate_eq_none (hd : HasSmoothEnds (S := S) (S' := S') (V := V) d)
    (hd' : HasSmoothEnds (S := S) (S' := S') (V := V) d') {a : Fin T.card × Fin 4}
    (ha : T.mate a = none) : d'.obj a = d.obj a := by
  have hin {p q : MarkedPoint C S.surface} (hp : p ∈ S.marks) (hq : q ∈ S.marks)
      (h : T.legFrame a 1 = CGP.collarFlow V.inCollar p.pt p.vec 0)
      (h' : T.legFrame a 1 = CGP.collarFlow V.inCollar q.pt q.vec 0) : p = q :=
    S.injOn_pt hp hq (congrArg Prod.snd (V.injective_inCollar
      (congrArg Bundle.TotalSpace.proj (h.symm.trans h'))))
  have hout {p q : MarkedPoint C S'.surface} (hp : p ∈ S'.marks) (hq : q ∈ S'.marks)
      (h : T.legFrame a 1 = CGP.collarFlow V.outCollar p.pt p.vec 0)
      (h' : T.legFrame a 1 = CGP.collarFlow V.outCollar q.pt q.vec 0) : p = q :=
    S'.injOn_pt hp hq (congrArg Prod.snd (V.injective_outCollar
      (congrArg Bundle.TotalSpace.proj (h.symm.trans h'))))
  rcases hd.marksMatch.free a ha with ⟨p, hp, h₁, -, h₂⟩ | ⟨p, hp, h₁, -, h₂⟩ <;>
    rcases hd'.marksMatch.free a ha with ⟨q, hq, h₁', -, h₂'⟩ | ⟨q, hq, h₁', -, h₂'⟩
  · rw [← h₁, ← h₁', hin hp hq h₂ h₂']
  · exact absurd (congrArg Bundle.TotalSpace.proj (h₂.symm.trans h₂')) (V.inCollar_ne_outCollar _ _)
  · exact absurd (congrArg Bundle.TotalSpace.proj (h₂'.symm.trans h₂)) (V.inCollar_ne_outCollar _ _)
  · rw [← h₁, ← h₁', hout hp hq h₂ h₂']

/-- Two lists in bijection have permuted images. -/
theorem perm_of_relation {α β γ : Type*} {F : List α} (hF : F.Nodup) {n : ℕ} (e : Fin n ↪ β)
    {R : α → β → Prop} {φ : β → γ} {ψ : α → γ} (h₁ : ∀ a ∈ F, ∃ i, R a (e i) ∧ ψ a = φ (e i))
    (h₂ : ∀ i, ∃ a ∈ F, R a (e i)) (hl : ∀ a b i, R a (e i) → R b (e i) → a = b)
    (hr : ∀ a i j, R a (e i) → R a (e j) → i = j) :
    (F.map ψ).Perm (List.ofFn fun i => φ (e i)) := by
  choose m hm hψ using fun a : {a // a ∈ F} => h₁ a.1 a.2
  have hinj : Function.Injective m := fun a b h => Subtype.ext (hl _ _ (m b) (h ▸ hm a) (hm b))
  have h : (F.attach.map m).Perm (List.finRange n) := by
    refine (List.perm_ext_iff_of_nodup ((List.nodup_attach.2 hF).map hinj)
      (List.nodup_finRange n)).2 fun i => ?_
    obtain ⟨a, ha, hi⟩ := h₂ i
    simpa using ⟨a, ha, hr _ _ _ (hm ⟨a, ha⟩) hi⟩
  have h' := h.map fun i => φ (e i)
  rw [List.map_map, ← List.ofFn_eq_map] at h'
  have hmap : F.attach.map (ψ ∘ Subtype.val) = F.attach.map ((fun i => φ (e i)) ∘ m) :=
    List.map_congr_left fun a _ => hψ a
  rwa [← List.attach_map_subtype_val F, List.map_map, hmap]

variable [RightRigidCategory C]

/-- **The objects at the free faces are those at the marked points** of an end that has all free
faces. -/
theorem perm_marks {P : DecoratedSurface C}
    {c : EuclideanHalfSpace 1 × P.surface.carrier → V.carrier} (hc : Function.Injective c)
    {s : Fin T.card × Fin 4 → Bool}
    (hfree : ∀ a, T.mate a = none → ∃ p ∈ P.marks, p.colour = d.obj a ∧ p.positive = s a ∧
      T.legFrame a 1 = CGP.collarFlow c p.pt p.vec 0)
    (hmark : ∀ p ∈ P.marks, ∃ a, T.mate a = none ∧ T.legPoint a 1 = c (Manifold.halfLineMk 0, p.pt))
    {F : List (Fin T.card × Fin 4)} (hF : F.Nodup) (hmem : ∀ a, a ∈ F ↔ T.mate a = none) {n : ℕ}
    (e : Fin n ↪ MarkedPoint C P.surface) (he : range e = P.marks) :
    (F.map fun a => signedObj (d.obj a, s a)).Perm
      (List.ofFn fun i => signedObj ((e i).colour, (e i).positive)) := by
  have hmem' (i : Fin n) : e i ∈ P.marks := he ▸ mem_range_self i
  have hleg {a b : Fin T.card × Fin 4} (ha : T.mate a = none)
      (h : T.legPoint a 1 = T.legPoint b 1) : a = b := by
    rcases T.legPoint_eq (right_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) h with h | h
    · exact h.1
    · simp [ha] at h
  refine perm_of_relation hF e
    (R := fun a p => T.mate a = none ∧ T.legPoint a 1 = c (Manifold.halfLineMk 0, p.pt))
    (φ := fun p => signedObj (p.colour, p.positive)) (fun a ha => ?_) (fun i => ?_)
    (fun a b i h h' => hleg h.1 (h.2.trans h'.2.symm)) fun a i j h h' => e.injective
      (P.injOn_pt (hmem' i) (hmem' j) (congrArg Prod.snd (hc (h.2.symm.trans h'.2))))
  · obtain ⟨p, hp, h₁, h₂, h₃⟩ := hfree a ((hmem a).1 ha)
    obtain ⟨i, rfl⟩ := he ▸ hp
    exact ⟨i, ⟨(hmem a).1 ha, congrArg Bundle.TotalSpace.proj h₃⟩, by rw [h₁, h₂]⟩
  · obtain ⟨a, ha, h⟩ := hmark (e i) (hmem' i)
    exact ⟨a, (hmem a).2 ha, ha, h⟩

/-- **The objects at the free faces are those at the marked points** of the outgoing end, when there
are none at the incoming end. -/
theorem perm_outMarks (hS : S.marks = ∅) (hd : HasSmoothEnds (S := S) (S' := S') (V := V) d)
    {F : List (Fin T.card × Fin 4)} (hF : F.Nodup) (hmem : ∀ a, a ∈ F ↔ T.mate a = none) {n : ℕ}
    (e : Fin n ↪ MarkedPoint C S'.surface) (he : range e = S'.marks) :
    (F.map fun a => signedObj (d.obj a, T.outgoing a)).Perm
      (List.ofFn fun i => signedObj ((e i).colour, (e i).positive)) :=
  perm_marks V.injective_outCollar (fun a ha => (hd.marksMatch.free a ha).resolve_left
    fun ⟨p, hp, _⟩ => by simp [hS] at hp) hd.marksMatch.top hF hmem e he

/-- **The objects at the free faces are dual to those at the marked points** of the incoming end,
when there are none at the outgoing end. -/
theorem perm_inMarks (hS' : S'.marks = ∅) (hd : HasSmoothEnds (S := S) (S' := S') (V := V) d)
    {F : List (Fin T.card × Fin 4)} (hF : F.Nodup) (hmem : ∀ a, a ∈ F ↔ T.mate a = none) {n : ℕ}
    (e : Fin n ↪ MarkedPoint C S.surface) (he : range e = S.marks) :
    (F.map fun a => signedObj (d.obj a, !T.outgoing a)).Perm
      (List.ofFn fun i => signedObj ((e i).colour, (e i).positive)) :=
  perm_marks V.injective_inCollar (fun a ha => (hd.marksMatch.free a ha).resolve_right
    fun ⟨p, hp, _⟩ => by simp [hS'] at hp) hd.marksMatch.bottom hF hmem e he

end FurtherTheorems.GeneralisedOrbifolds

end
