/-
The vertices of a triangulation before and after a lune or bubble move.
-/
import Canon.Lemmas.SpineCalculus.PathCocycle
import Canon.Lemmas.ThreeDIndex.Moves.ZeroTwo.Pillow
import Canon.SpineCalculus.BubbleMove

/-!
# The vertices across a pillow

Opening one face or two adjacent faces does not separate the corners of the old tetrahedra that
were at one point: such corners are still at one point afterwards. Every corner of the two new
tetrahedra of a lune is at the point of an old corner; in a bubble this holds but for the new
vertex, which is at the point of no old corner.

## Main results

* `SpineCalculus.corner_keep_of_lune`, `SpineCalculus.exists_corner_eq_of_lune`.
* `SpineCalculus.corner_keep_of_bubble`, `SpineCalculus.exists_corner_eq_of_bubble`,
  `SpineCalculus.corner_keep_ne_of_bubble`.
-/

open QuantumHyperbolic (corner edgePath)
open Equiv TuraevViro TuraevViro.GluedTetrahedra

namespace SpineCalculus

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']

section General

variable (T : GluedTetrahedra M) (hT : ∀ t a, ¬T.ideal t a)

/-- The corners glued across a side are one point. -/
theorem corner_gluingPerm (t : T.Tet) {a b : Fin 4} (h : b ≠ a) :
    corner T hT (T.neighbourSide t a).1 (T.gluingPerm t a b) = corner T hT t b := by
  have key : ∀ (f : T.Face) {c : Fin 4}, c ≠ (T.side (f, false)).2 →
      corner T hT (T.side (f, true)).1 (T.perm f c) = corner T hT (T.side (f, false)).1 c :=
    fun f c hc => by simpa [Path.source] using edgePath_perm hT f hc hc 0
  obtain ⟨f, s, hf⟩ := T.exists_side_eq (t, a)
  obtain ⟨rfl, rfl⟩ : (T.side (f, s)).1 = t ∧ (T.side (f, s)).2 = a := by simp [hf]
  cases s
  · rw [neighbourSide_side_false, gluingPerm_side_false]
    exact key f h
  · rw [neighbourSide_side_true, gluingPerm_side_true]
    have h' : (T.perm f).symm b ≠ (T.side (f, false)).2 := fun e => h <| by
      rw [← T.perm_apex f, ← e, Equiv.apply_symm_apply]
    simpa using (key f h').symm

/-- A property of corners that passes through the gluings is the same for corners at one point. -/
theorem iff_of_corner_eq (P : T.Tet → Fin 4 → Prop)
    (hP : ∀ t a b, b ≠ a → (P (T.neighbourSide t a).1 (T.gluingPerm t a b) ↔ P t b))
    {t u : T.Tet} {a b : Fin 4} (h : corner T hT t a = corner T hT u b) :
    P t a ↔ P u b := by
  have hinj : ∀ {c c' : Fin 4}, (Pi.single c 1 : Fin 4 → ℝ) = Pi.single c' 1 → c = c' :=
    fun {c c'} e => by
      by_contra hne
      simpa [hne] using congrFun e c
  have key := QuotInvariant.iff_of_mk_eq
    (S := fun p : Σ t, TuraevViro.truncatedTetrahedron (T.ideal t) =>
      ∃ c, (p.2 : Fin 4 → ℝ) = Pi.single c 1 ∧ P p.1 c)
    (r := GlueStep T.side T.perm T.ideal) (by
    rintro p q ⟨f, hp1, hp0, hq1, hq⟩
    simp only [hp1, hq1, hq]
    have step : ∀ c, c ≠ (T.side (f, false)).2 →
        (P (T.side (f, true)).1 (T.perm f c) ↔ P (T.side (f, false)).1 c) := fun c hc => by
      simpa [neighbourSide_side_false, gluingPerm_side_false] using hP (T.side (f, false)).1 _ c hc
    have hcomp : ∀ c, (Pi.single c 1 : Fin 4 → ℝ) ∘ (T.perm f).symm = Pi.single (T.perm f c) 1 :=
      fun c => funext fun i => by simp [Pi.single_apply, Equiv.symm_apply_eq]
    refine ⟨fun ⟨c, hc, hPc⟩ => ⟨T.perm f c, by rw [hc, hcomp], (step c fun e => ?_).2 hPc⟩,
      fun ⟨c, hc, hPc⟩ => ?_⟩
    · simp [hc, e] at hp0
    · have hc' : (p.2 : Fin 4 → ℝ) = Pi.single ((T.perm f).symm c) 1 := by
        funext i
        have := congrFun hc (T.perm f i)
        simpa [Pi.single_apply, Equiv.eq_symm_apply] using this
      refine ⟨_, hc', (step _ fun e => ?_).1 (by simpa using hPc)⟩
      simp [hc', e] at hp0)
    (T.homeo.injective h)
  refine ⟨fun ha => ?_, fun hb => ?_⟩
  · obtain ⟨c, hc, hPc⟩ := key.1 ⟨a, rfl, ha⟩
    exact hinj hc ▸ hPc
  · obtain ⟨c, hc, hPc⟩ := key.2 ⟨b, rfl, hb⟩
    exact hinj hc ▸ hPc

/-- A map of tetrahedra that keeps glued corners at one point keeps corners at one point. -/
theorem corner_map_eq (T' : GluedTetrahedra M') (hT' : ∀ t a, ¬T'.ideal t a)
    (g : T.Tet → T'.Tet)
    (hg : ∀ t a b, b ≠ a → corner T' hT' (g (T.neighbourSide t a).1) (T.gluingPerm t a b) =
      corner T' hT' (g t) b)
    {t u : T.Tet} {a b : Fin 4} (h : corner T hT t a = corner T hT u b) :
    corner T' hT' (g t) a = corner T' hT' (g u) b :=
  ((iff_of_corner_eq T hT
    (fun v c => corner T' hT' (g v) c = corner T' hT' (g t) a)
    (fun v c e he => by rw [hg v c e he]) h).1 rfl).symm

end General

variable {T : GluedTetrahedra M} {T' : GluedTetrahedra M'} (hT : ∀ t a, ¬T.ideal t a)
  (hT' : ∀ t a, ¬T'.ideal t a)

section Lune

variable (m : ZeroTwoMove T T')

/-- A corner of a cut side is at the point of the like named corner of its new tetrahedron. -/
theorem corner_cutSide (p i : Fin 2) {v : Fin 4} (hv : v ≠ cavityApex i) :
    corner T' hT' (m.pillow p) (m.label p v) =
      corner T' hT' (m.keep (m.cutSide p i).1).1 (m.cutMap p i v) := by
  obtain ⟨h1, h2⟩ := m.glue_cutSide p i
  have hne : m.cutMap p i v ≠ (m.cutSide p i).2 := by
    rw [← m.cutMap_apex p i]
    exact (m.cutMap p i).injective.ne hv
  have h := corner_gluingPerm T' hT' (m.keep (m.cutSide p i).1).1 hne
  rw [h1, h2] at h
  simpa [Equiv.Perm.mul_apply] using h

/-- The two new tetrahedra of a lune have like named corners at one point. -/
theorem corner_pillow_swap (p : Fin 2) (v : Fin 4) :
    corner T' hT' (m.pillow (p + 1)) (m.label (p + 1) v) =
      corner T' hT' (m.pillow p) (m.label p v) := by
  obtain ⟨o, ho, hvo⟩ : ∃ o : Fin 4, (o = 0 ∨ o = 1) ∧ v ≠ o := by revert v; decide
  obtain ⟨h1, h2⟩ := m.glue_pillow_inner p o ho
  have h := corner_gluingPerm T' hT' (m.pillow p) ((m.label p).injective.ne hvo)
  rw [h1, h2] at h
  simpa [Equiv.Perm.mul_apply] using h

/-- Corners at one point before a lune move are at one point after it. -/
theorem corner_keep_of_lune {t u : T.Tet} {a b : Fin 4}
    (h : corner T hT t a = corner T hT u b) :
    corner T' hT' (m.keep t).1 a = corner T' hT' (m.keep u).1 b := by
  refine corner_map_eq T hT T' hT' (fun t => (m.keep t).1) (fun t a b hb => ?_) h
  rcases m.cut_or_glue_keep t a with ⟨p, i, hs⟩ | ⟨h1, h2⟩
  · obtain ⟨rfl, rfl⟩ : t = (m.cutSide p i).1 ∧ a = (m.cutSide p i).2 := by simp [← hs]
    obtain ⟨v, rfl⟩ := (m.cutMap p i).surjective b
    rw [← m.cutMap_apex p i] at hb
    have hv : v ≠ cavityApex i := fun e => hb (by rw [e])
    rw [← corner_cutSide hT' m p i hv, ← corner_pillow_swap hT' m p v,
      corner_cutSide hT' m (p + 1) i hv, ← m.neighbourSide_cutSide p i,
      ← m.gluingPerm_cutSide p i, Perm.mul_apply]
  · have h := corner_gluingPerm T' hT' (m.keep t).1 hb
    rwa [h1, h2] at h

/-- Every corner after a lune move is at the point of an old corner. -/
theorem exists_corner_eq_of_lune (t' : T'.Tet) (c : Fin 4) :
    ∃ t a, corner T' hT' t' c = corner T' hT' (m.keep t).1 a := by
  rcases m.tet_cases t' with ⟨p, rfl⟩ | ⟨t, rfl⟩
  · obtain ⟨v, rfl⟩ := (m.label p).surjective c
    obtain ⟨i, hv⟩ : ∃ i : Fin 2, v ≠ cavityApex i := by revert v; decide
    exact ⟨_, _, corner_cutSide hT' m p i hv⟩
  · exact ⟨t, c, rfl⟩

end Lune

section Bubble

variable (m : BubbleMove T T')

/-- The two sides of the opened face. -/
def bubbleSide (p : Fin 2) : T.Tet × Fin 4 :=
  if p = 0 then m.outerSide else T.neighbourSide m.outerSide.1 m.outerSide.2

/-- The vertices of the opened face in the tetrahedra of its two sides, by their names. -/
def bubbleMap (p : Fin 2) : Perm (Fin 4) :=
  if p = 0 then m.outerMap else T.gluingPerm m.outerSide.1 m.outerSide.2 * m.outerMap

/-- The name off the face goes to the apex of the side. -/
theorem bubbleMap_apex (p : Fin 2) : bubbleMap m p 3 = (bubbleSide m p).2 := by
  unfold bubbleMap bubbleSide
  split_ifs
  · exact m.outerMap_apex
  · rw [Perm.mul_apply, m.outerMap_apex, gluingPerm_apply_self]

/-- The two sides are glued to each other. -/
theorem neighbourSide_bubbleSide (p : Fin 2) :
    T.neighbourSide (bubbleSide m p).1 (bubbleSide m p).2 = bubbleSide m (p + 1) := by
  fin_cases p <;> simp [bubbleSide, neighbourSide_neighbourSide]

/-- The maps of the two sides differ by the gluing. -/
theorem gluingPerm_bubbleSide (p : Fin 2) :
    T.gluingPerm (bubbleSide m p).1 (bubbleSide m p).2 * bubbleMap m p = bubbleMap m (p + 1) := by
  fin_cases p <;> simp [bubbleSide, bubbleMap, gluingPerm_neighbourSide, ← Perm.inv_def]

/-- The two sides are glued to the new tetrahedra. -/
theorem glue_bubbleSide (p : Fin 2) :
    T'.neighbourSide (m.keep (bubbleSide m p).1).1 (bubbleSide m p).2 =
        (m.pillow p, m.label p 3) ∧
      T'.gluingPerm (m.keep (bubbleSide m p).1).1 (bubbleSide m p).2 =
        m.label p * (bubbleMap m p)⁻¹ := by
  fin_cases p
  · simpa [bubbleSide, bubbleMap] using m.glue_first
  · simpa [bubbleSide, bubbleMap, mul_inv_rev, mul_assoc] using m.glue_second

/-- The new tetrahedra are glued to each other along the sides at the new vertex. -/
theorem glue_bubble_inner (p : Fin 2) {o : Fin 4} (ho : o ≠ 3) :
    T'.neighbourSide (m.pillow p) (m.label p o) = (m.pillow (p + 1), m.label (p + 1) o) ∧
      T'.gluingPerm (m.pillow p) (m.label p o) = m.label (p + 1) * (m.label p)⁻¹ := by
  obtain ⟨h1, h2⟩ := m.glue_inner o ho
  fin_cases p
  · exact ⟨h1, h2⟩
  · have e1 := T'.neighbourSide_neighbourSide (m.pillow 0) (m.label 0 o)
    have e2 := T'.gluingPerm_neighbourSide (m.pillow 0) (m.label 0 o)
    rw [h1] at e1 e2
    refine ⟨e1, e2.trans ?_⟩
    rw [h2, ← Perm.inv_def, mul_inv_rev, inv_inv]
    rfl

/-- A side is one of the two opened sides or is glued as before. -/
theorem bubbleSide_or_glue_keep (t : T.Tet) (a : Fin 4) :
    (∃ p, (t, a) = bubbleSide m p) ∨
      (T'.neighbourSide (m.keep t).1 a =
          ((m.keep (T.neighbourSide t a).1).1, (T.neighbourSide t a).2) ∧
        T'.gluingPerm (m.keep t).1 a = T.gluingPerm t a) := by
  by_cases h : ∃ p, (t, a) = bubbleSide m p
  · exact Or.inl h
  · refine Or.inr (m.glue_keep t a (fun e => h ⟨0, ?_⟩) fun e => h ⟨1, ?_⟩) <;>
      simpa [bubbleSide] using e

/-- A corner of an opened side is at the point of the like named corner of its new tetrahedron. -/
theorem corner_bubbleSide (p : Fin 2) {v : Fin 4} (hv : v ≠ 3) :
    corner T' hT' (m.pillow p) (m.label p v) =
      corner T' hT' (m.keep (bubbleSide m p).1).1 (bubbleMap m p v) := by
  obtain ⟨h1, h2⟩ := glue_bubbleSide m p
  have hne : bubbleMap m p v ≠ (bubbleSide m p).2 := by
    rw [← bubbleMap_apex m p]
    exact (bubbleMap m p).injective.ne hv
  have h := corner_gluingPerm T' hT' (m.keep (bubbleSide m p).1).1 hne
  rw [h1, h2] at h
  simpa [Equiv.Perm.mul_apply] using h

/-- The two new tetrahedra of a bubble have like named corners at one point. -/
theorem corner_bubble_swap (p : Fin 2) (v : Fin 4) :
    corner T' hT' (m.pillow (p + 1)) (m.label (p + 1) v) =
      corner T' hT' (m.pillow p) (m.label p v) := by
  obtain ⟨o, ho, hvo⟩ : ∃ o : Fin 4, o ≠ 3 ∧ v ≠ o := by revert v; decide
  obtain ⟨h1, h2⟩ := glue_bubble_inner m p ho
  have h := corner_gluingPerm T' hT' (m.pillow p) ((m.label p).injective.ne hvo)
  rw [h1, h2] at h
  simpa [Equiv.Perm.mul_apply] using h

/-- Corners at one point before a bubble move are at one point after it. -/
theorem corner_keep_of_bubble {t u : T.Tet} {a b : Fin 4}
    (h : corner T hT t a = corner T hT u b) :
    corner T' hT' (m.keep t).1 a = corner T' hT' (m.keep u).1 b := by
  refine corner_map_eq T hT T' hT' (fun t => (m.keep t).1) (fun t a b hb => ?_) h
  rcases bubbleSide_or_glue_keep m t a with ⟨p, hs⟩ | ⟨h1, h2⟩
  · obtain ⟨rfl, rfl⟩ : t = (bubbleSide m p).1 ∧ a = (bubbleSide m p).2 := by simp [← hs]
    obtain ⟨v, rfl⟩ := (bubbleMap m p).surjective b
    rw [← bubbleMap_apex m p] at hb
    have hv : v ≠ 3 := fun e => hb (by rw [e])
    rw [← corner_bubbleSide hT' m p hv, ← corner_bubble_swap hT' m p v,
      corner_bubbleSide hT' m (p + 1) hv, ← neighbourSide_bubbleSide m p,
      ← gluingPerm_bubbleSide m p, Perm.mul_apply]
  · have h := corner_gluingPerm T' hT' (m.keep t).1 hb
    rwa [h1, h2] at h

/-- Every corner after a bubble move is at the new vertex or at the point of an old corner. -/
theorem exists_corner_eq_of_bubble (t' : T'.Tet) (c : Fin 4) :
    corner T' hT' t' c = corner T' hT' (m.pillow 0) (m.label 0 3) ∨
      ∃ t a, corner T' hT' t' c = corner T' hT' (m.keep t).1 a := by
  by_cases h : t' ∈ Set.range m.pillow
  · obtain ⟨p, rfl⟩ := h
    obtain ⟨v, rfl⟩ := (m.label p).surjective c
    by_cases hv : v = 3
    · subst hv
      left
      fin_cases p
      · rfl
      · exact corner_bubble_swap hT' m 0 3
    · exact Or.inr ⟨_, _, corner_bubbleSide hT' m p hv⟩
  · exact Or.inr ⟨m.keep.symm ⟨t', h⟩, c, by simp⟩

/-- The new vertex of a bubble is at the point of no old corner. -/
theorem corner_keep_ne_of_bubble (t : T.Tet) (a : Fin 4) :
    corner T' hT' (m.keep t).1 a ≠ corner T' hT' (m.pillow 0) (m.label 0 3) := by
  intro h
  -- the corners named `3` of the new tetrahedra are glued only among themselves
  let P : T'.Tet → Fin 4 → Prop := fun t' c => ∃ p, m.pillow p = t' ∧ m.label p 3 = c
  have hfwd : ∀ t a b, b ≠ a → P t b →
      P (T'.neighbourSide t a).1 (T'.gluingPerm t a b) := by
    rintro t a b hb ⟨p, rfl, rfl⟩
    obtain ⟨o, rfl⟩ := (m.label p).surjective a
    have ho : o ≠ 3 := fun e => hb (by rw [e])
    obtain ⟨h1, h2⟩ := glue_bubble_inner m p ho
    exact ⟨p + 1, by rw [h1], by simp [h2, Perm.mul_apply]⟩
  have hP : ∀ t a b, b ≠ a → (P (T'.neighbourSide t a).1 (T'.gluingPerm t a b) ↔ P t b) := by
    refine fun t a b hb => ⟨fun hn => ?_, hfwd t a b hb⟩
    have hne : T'.gluingPerm t a b ≠ (T'.neighbourSide t a).2 := by
      rw [← gluingPerm_apply_self]
      exact (T'.gluingPerm t a).injective.ne hb
    have := hfwd _ _ _ hne hn
    rwa [neighbourSide_neighbourSide, gluingPerm_neighbourSide, Equiv.symm_apply_apply] at this
  obtain ⟨p, hp, -⟩ := (iff_of_corner_eq T' hT' P hP h).2 ⟨0, rfl, rfl⟩
  exact (m.keep t).2 ⟨p, hp⟩

end Bubble

end SpineCalculus
