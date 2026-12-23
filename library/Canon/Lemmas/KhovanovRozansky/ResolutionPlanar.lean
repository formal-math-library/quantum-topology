import Canon.KhovanovRozansky.ClosedGraph
import Canon.Diagram.Circle
import Canon.Lemmas.CombinatorialMap.QuotientCount
import Canon.Lemmas.CombinatorialMap.OrbitCount
import Canon.Lemmas.CombinatorialMap.EdgeSurgery
import Canon.Lemmas.Diagram.Checkerboard

/-!
# The resolutions of a link diagram are planar graphs

A resolution of an oriented link diagram puts a wide edge at some crossings and the two arcs of
the oriented smoothing at the others.  This file shows that the wide edges and arcs so obtained
are those of a planar graph (`KhovanovRozansky.IsPlanar`): the faces seen by the marks are as many
as the wide edges plus twice the connected pieces.

The proof works on the ends of the strands at the crossings of the diagram.  The ends about each
piece of the resolution are permuted by `KhovanovRozansky.splitRot`: a quarter turn at a crossing
with a wide edge, and the exchange of the two ends of each arc of the smoothing at the others.
With the pairing of the ends by the arcs of the diagram this is a combinatorial map.  Every
one-cycle of this map is a one-cycle of the diagram, and its face potential on the diagram, which
exists because the diagram is planar, is a face potential on the map; so the map has genus zero.
Its vertices, faces and connected components are then counted by the pieces, the sides of the
marks and the marks of the resolution.

## Main statements

* `KhovanovRozansky.hasFacePotentials_splitRot`: the map of a resolution has genus zero.
* `KhovanovRozansky.isPlanar_of_code`: the wide edges and arcs of a resolution of a link diagram
  are those of a planar graph.
-/

namespace KhovanovRozansky

open CombinatorialMapB

variable (D : Diagram.PD) (r : D.Crossing → ZMod 4) (s : D.Crossing → Bool)

/-- The rotation of the ends of the strands about the pieces of a resolution of a diagram: at a
crossing `c` with `s c` true, where the resolution has a wide edge, the quarter turn; at a
crossing with `s c` false the exchange of the ends `r c + 1` and `r c + 2`, and of the ends `r c`
and `r c + 3`, which are joined by the two arcs of the smoothing when the strands leave the
crossing at the ends `r c` and `r c + 1`. -/
def splitRot : Equiv.Perm D.Dart where
  toFun d := if s d.1 = true then (d.1, d.2 + 1) else (d.1, 2 * r d.1 + 3 - d.2)
  invFun d := if s d.1 = true then (d.1, d.2 - 1) else (d.1, 2 * r d.1 + 3 - d.2)
  left_inv d := by
    by_cases h : s d.1 = true <;> simp [h]
  right_inv d := by
    by_cases h : s d.1 = true <;> simp [h]

variable {D s}

/-- At a crossing with a wide edge the rotation is the quarter turn. -/
theorem splitRot_apply_of_true {c : D.Crossing} (h : s c = true) (i : ZMod 4) :
    splitRot D r s (c, i) = (c, i + 1) := by
  show (if s c = true then (c, i + 1) else (c, 2 * r c + 3 - i)) = _
  rw [if_pos h]

/-- At a smoothed crossing the rotation exchanges the two ends of each arc of the smoothing. -/
theorem splitRot_apply_of_false {c : D.Crossing} (h : s c = false) (i : ZMod 4) :
    splitRot D r s (c, i) = (c, 2 * r c + 3 - i) := by
  show (if s c = true then (c, i + 1) else (c, 2 * r c + 3 - i)) = _
  rw [if_neg (by simp [h])]

variable (D s)

/-- The rotation about the pieces of a resolution keeps every end at its crossing. -/
theorem splitRot_fst (d : D.Dart) : (splitRot D r s d).1 = d.1 := by
  obtain ⟨c, i⟩ := d
  cases h : s c
  · rw [splitRot_apply_of_false r h]
  · rw [splitRot_apply_of_true r h]

/-- Every rational one-cycle of a link diagram has a face potential, the diagram being planar. -/
theorem hasFacePotentials_rotPerm : HasFacePotentials (⇑D.rotPerm) (⇑D.edgePerm) := by
  rw [hasFacePotentials_iff_euler D.rotPerm D.edgePerm D.edge_edge D.edge_ne,
    D.numOrbits_rotPerm, D.numOrbits_edgePerm, D.numOrbits_rotPerm_edgePerm,
    ← Diagram.numCycles_eq_numOrbits]
  have h : D.numFaces = D.numCrossings + 2 * D.numPieces := D.isPlanar
  unfold Diagram.PD.numFaces at h
  omega

/-- **The map of a resolution has genus zero.**  Every rational one-cycle of the map with the
rotation `splitRot` about the pieces of a resolution and the pairing of the ends by the arcs of
the diagram has a face potential: the one-cycle is a one-cycle of the diagram, and its face
potential there is constant around the faces of the resolution, because the one-cycle adds up to
zero on the two ends of each arc of a smoothing. -/
theorem hasFacePotentials_splitRot :
    HasFacePotentials (⇑(splitRot D r s)) (⇑D.edgePerm) := by
  classical
  intro z hz
  obtain ⟨hz1, hz2⟩ := hz
  have hcyc : IsOneCycle (⇑D.rotPerm) (⇑D.edgePerm) z := by
    refine ⟨hz1, fun u hu => hz2 u fun d => ?_⟩
    have key : ∀ (c : D.Crossing) (i : ZMod 4), u (c, i) = u (c, 0) := fun c i =>
      (eq_of_sameCycle (θ := D.rotPerm) (o := u) hu (D.sameCycle_rotPerm c i)).symm
    obtain ⟨c, i⟩ := d
    have h1 : splitRot D r s (c, i) = (c, (splitRot D r s (c, i)).2) :=
      Prod.ext (splitRot_fst D r s (c, i)) rfl
    rw [h1, key, key c i]
  obtain ⟨g, hg1, hg2⟩ := hasFacePotentials_rotPerm D z hcyc
  have hg1' : ∀ e : D.Dart, g (D.rot e) = g (D.edge e) := by
    intro e
    have h := hg1 (D.edge e)
    change g (D.rot (D.edge (D.edge e))) = g (D.edge e) at h
    rwa [D.edge_edge] at h
  -- at a smoothed crossing the potential agrees across the arcs of the smoothing
  have hkey : ∀ c, s c = false → g (c, r c + 1) = g (c, r c + 3) := by
    intro c hc
    have hab : ((c, r c + 1) : D.Dart) ≠ (c, r c + 2) := by
      intro h
      have h' : r c + 1 = r c + 2 := congrArg Prod.snd h
      revert h'
      generalize r c = j
      revert j
      decide
    have hσa : splitRot D r s (c, r c + 1) = (c, r c + 2) := by
      rw [splitRot_apply_of_false r hc]
      congr 1
      ring
    have hσb : splitRot D r s (c, r c + 2) = (c, r c + 1) := by
      rw [splitRot_apply_of_false r hc]
      congr 1
      ring
    have e1 : ∀ d, splitRot D r s d = (c, r c + 1) ↔ d = (c, r c + 2) := fun d => by
      rw [← hσb]
      exact (splitRot D r s).injective.eq_iff
    have e2 : ∀ d, splitRot D r s d = (c, r c + 2) ↔ d = (c, r c + 1) := fun d => by
      rw [← hσa]
      exact (splitRot D r s).injective.eq_iff
    have h1 := hz2 (fun d => (if d = (c, r c + 1) then 1 else 0) +
      (if d = (c, r c + 2) then 1 else 0)) (fun d => by
        simp only [e1, e2]
        exact add_comm _ _)
    simp only [add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, if_true] at h1
    have ha := hg2 (c, r c + 1)
    have hb := hg2 (c, r c + 2)
    have ha' := hg1' (c, r c + 1)
    have hb' := hg1' (c, r c + 2)
    have e3 : D.rot (c, r c + 1) = (c, r c + 2) := by
      show ((c, r c + 1 + 1) : D.Dart) = _
      congr 1
      ring
    have e4 : D.rot (c, r c + 2) = (c, r c + 3) := by
      show ((c, r c + 2 + 1) : D.Dart) = _
      congr 1
      ring
    rw [e3] at ha'
    rw [e4] at hb'
    change z (c, r c + 1) = g (c, r c + 1) - g (D.edge (c, r c + 1)) at ha
    change z (c, r c + 2) = g (c, r c + 2) - g (D.edge (c, r c + 2)) at hb
    rw [← ha'] at ha
    rw [← hb'] at hb
    linarith
  refine ⟨g, fun d => ?_, hg2⟩
  have hd := hg1 d
  change g (D.rot (D.edge d)) = g d at hd
  change g (splitRot D r s (D.edge d)) = g d
  generalize D.edge d = e at hd ⊢
  obtain ⟨c, i⟩ := e
  cases hc : s c
  · have hi : i = r c ∨ i = r c + 1 ∨ i = r c + 2 ∨ i = r c + 3 :=
      (by decide : ∀ i j : ZMod 4, i = j ∨ i = j + 1 ∨ i = j + 2 ∨ i = j + 3) i (r c)
    rw [splitRot_apply_of_false r hc]
    rcases hi with rfl | rfl | rfl | rfl
    · have e : (2 * r c + 3 - r c : ZMod 4) = r c + 3 := by ring
      rw [e, ← hd]
      exact (hkey c hc).symm
    · have e : (2 * r c + 3 - (r c + 1) : ZMod 4) = r c + 1 + 1 := by ring
      rw [e]
      exact hd
    · have e : (2 * r c + 3 - (r c + 2) : ZMod 4) = r c + 1 := by ring
      have e' : D.rot (c, r c + 2) = (c, r c + 3) := by
        show ((c, r c + 2 + 1) : D.Dart) = _
        congr 1
        ring
      rw [e, ← hd, e']
      exact hkey c hc
    · have e : (2 * r c + 3 - (r c + 3) : ZMod 4) = r c + 3 + 1 := by
        generalize r c = j
        revert j
        decide
      rw [e]
      exact hd
  · rw [splitRot_apply_of_true r hc]
    exact hd

variable {D s}

/-- At a crossing with a wide edge the powers of the rotation are the turns about the
crossing. -/
theorem splitRot_pow_apply_of_true {c : D.Crossing} (h : s c = true) (i : ZMod 4) (k : ℕ) :
    (splitRot D r s ^ k) (c, i) = (c, i + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, splitRot_apply_of_true r h, Nat.cast_succ, add_assoc]

/-- The ends at a crossing with a wide edge lie on one cycle of the rotation. -/
theorem sameCycle_splitRot_of_true {c : D.Crossing} (h : s c = true) (i j : ZMod 4) :
    (splitRot D r s).SameCycle (c, i) (c, j) := by
  refine ⟨((j - i).val : ℕ), ?_⟩
  rw [zpow_natCast, splitRot_pow_apply_of_true r h, ZMod.natCast_zmod_val, add_sub_cancel]

variable (D s)

/-- The rotation about the pieces of a resolution has one cycle at each crossing with a wide
edge and two at each smoothed crossing. -/
theorem numOrbits_splitRot_add_card :
    numOrbits ({splitRot D r s} : Set (Equiv.Perm D.Dart)) +
      (Finset.univ.filter fun c => s c = true).card = 2 * D.numCrossings := by
  classical
  let κ : D.Dart → {c : D.Crossing // s c = true} ⊕ ({c : D.Crossing // s c = false} × Bool) :=
    fun d => if h : s d.1 = true then Sum.inl ⟨d.1, h⟩
      else Sum.inr (⟨d.1, by simpa using h⟩, decide (d.2 = r d.1 + 1 ∨ d.2 = r d.1 + 2))
  have hκt : ∀ (c : D.Crossing) (h : s c = true) (i : ZMod 4), κ (c, i) = Sum.inl ⟨c, h⟩ :=
    fun c h i => dif_pos h
  have hκf : ∀ (c : D.Crossing) (h : s c = false) (i : ZMod 4),
      κ (c, i) = Sum.inr (⟨c, h⟩, decide (i = r c + 1 ∨ i = r c + 2)) :=
    fun c h i => dif_neg (by simp [h])
  have key := numOrbits_singleton_eq_card_of_classifier (splitRot D r s) κ ?_ ?_ ?_
  · rw [key, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_subtype, Fintype.card_subtype]
    have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset D.Crossing))
      (fun c => s c = true)
    have h3 : (Finset.univ.filter fun c : D.Crossing => ¬ s c = true)
        = Finset.univ.filter fun c => s c = false :=
      Finset.filter_congr fun c _ => by simp
    rw [h3, Finset.card_univ, Fintype.card_fin] at h2
    omega
  · rintro ⟨c, i⟩
    cases h : s c
    · rw [splitRot_apply_of_false r h, hκf c h, hκf c h]
      congr 2
      generalize r c = j
      revert i j
      decide
    · rw [splitRot_apply_of_true r h, hκt c h, hκt c h]
  · rintro (⟨c, h⟩ | ⟨⟨c, h⟩, b⟩)
    · exact ⟨(c, 0), hκt c h 0⟩
    · cases b
      · refine ⟨(c, r c), ?_⟩
        rw [hκf c h]
        congr 2
        generalize r c = j
        revert j
        decide
      · refine ⟨(c, r c + 1), ?_⟩
        rw [hκf c h]
        congr 2
        simp
  · rintro ⟨c, i⟩ ⟨c', i'⟩ hκ
    cases h : s c
    · cases h' : s c'
      · rw [hκf c h, hκf c' h'] at hκ
        obtain ⟨h1, h2⟩ := Prod.mk.inj (Sum.inr.inj hκ)
        obtain rfl : c = c' := congrArg Subtype.val h1
        have hi : i' = i ∨ i' = 2 * r c + 3 - i := by
          generalize r c = j at h2
          clear hκ h1
          revert i i' j
          decide
        rcases hi with rfl | rfl
        · exact Equiv.Perm.SameCycle.refl _ _
        · refine ⟨1, ?_⟩
          rw [zpow_one, splitRot_apply_of_false r h]
      · rw [hκf c h, hκt c' h'] at hκ
        exact absurd hκ (by simp)
    · cases h' : s c'
      · rw [hκt c h, hκf c' h'] at hκ
        exact absurd hκ (by simp)
      · rw [hκt c h, hκt c' h'] at hκ
        obtain rfl : c = c' := congrArg Subtype.val (Sum.inl.inj hκ)
        exact sameCycle_splitRot_of_true r h i i'

variable {D s}

/-- The rotation at the four ends of a crossing with a wide edge. -/
theorem splitRot_apply_add_of_true {c : D.Crossing} (h : s c = true) :
    splitRot D r s (c, r c) = (c, r c + 1) ∧ splitRot D r s (c, r c + 1) = (c, r c + 2) ∧
      splitRot D r s (c, r c + 2) = (c, r c + 3) ∧ splitRot D r s (c, r c + 3) = (c, r c) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [splitRot_apply_of_true r h] <;> congr 1 <;>
    generalize r c = j <;> revert j <;> decide

/-- The rotation at the four ends of a smoothed crossing. -/
theorem splitRot_apply_add_of_false {c : D.Crossing} (h : s c = false) :
    splitRot D r s (c, r c) = (c, r c + 3) ∧ splitRot D r s (c, r c + 1) = (c, r c + 2) ∧
      splitRot D r s (c, r c + 2) = (c, r c + 1) ∧ splitRot D r s (c, r c + 3) = (c, r c) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [splitRot_apply_of_false r h] <;> congr 1 <;>
    generalize r c = j <;> revert j <;> decide

variable {r}

/-- The strands leave a crossing at the ends `r c` and `r c + 1` and arrive at the two others. -/
theorem out_add_of_out_iff {o : D.Orientation}
    (hr : ∀ c i, o.out (c, i) = true ↔ i = r c + 1 ∨ i = r c) (c : D.Crossing) :
    o.out (c, r c) = true ∧ o.out (c, r c + 1) = true ∧ o.out (c, r c + 2) = false ∧
      o.out (c, r c + 3) = false := by
  refine ⟨(hr c _).2 (Or.inr rfl), (hr c _).2 (Or.inl rfl), ?_, ?_⟩
  · refine Bool.eq_false_iff.2 fun h => ?_
    have h' := (hr c _).1 h
    generalize r c = j at h'
    revert j
    decide
  · refine Bool.eq_false_iff.2 fun h => ?_
    have h' := (hr c _).1 h
    generalize r c = j at h'
    revert j
    decide

/-- Every end at a crossing is one of the four ends counted from `j`. -/
theorem eq_add_cases_zmod_four (i j : ZMod 4) : i = j ∨ i = j + 1 ∨ i = j + 2 ∨ i = j + 3 := by
  revert i j
  decide

/-- The two sides of marks met by a face of the map of a resolution at an end of a strand lie
along one face of the resolution. -/
theorem alongFace_or_alongFace_splitRot {o : D.Orientation}
    (hr : ∀ c i, o.out (c, i) = true ↔ i = r c + 1 ∨ i = r c)
    {wide : List (Fin 4 → D.Edge)} {arcs : List (D.Edge × D.Edge)}
    (hw : ∀ c, s c = true → ![D.edgeOf (c, r c + 1), D.edgeOf (c, r c), D.edgeOf (c, r c + 3),
      D.edgeOf (c, r c + 2)] ∈ wide)
    (ha : ∀ c, s c = false → (D.edgeOf (c, r c + 1), D.edgeOf (c, r c + 2)) ∈ arcs ∧
      (D.edgeOf (c, r c), D.edgeOf (c, r c + 3)) ∈ arcs)
    (e : D.Dart) :
    AlongFace wide arcs (D.edgeOf e, o.out e)
        (D.edgeOf (splitRot D r s e), !o.out (splitRot D r s e)) ∨
      AlongFace wide arcs (D.edgeOf (splitRot D r s e), !o.out (splitRot D r s e))
        (D.edgeOf e, o.out e) := by
  obtain ⟨c, i⟩ := e
  obtain ⟨o0, o1, o2, o3⟩ := out_add_of_out_iff hr c
  cases hc : s c
  · obtain ⟨σ0, σ1, σ2, σ3⟩ := splitRot_apply_add_of_false r hc
    obtain ⟨a1, a2⟩ := ha c hc
    rcases eq_add_cases_zmod_four i (r c) with rfl | rfl | rfl | rfl
    · rw [σ0, o0, o3]
      exact Or.inr (Or.inl ⟨rfl, a2⟩)
    · rw [σ1, o1, o2]
      exact Or.inr (Or.inl ⟨rfl, a1⟩)
    · rw [σ2, o2, o1]
      exact Or.inl (Or.inl ⟨rfl, a1⟩)
    · rw [σ3, o3, o0]
      exact Or.inl (Or.inl ⟨rfl, a2⟩)
  · obtain ⟨σ0, σ1, σ2, σ3⟩ := splitRot_apply_add_of_true r hc
    have ht := hw c hc
    rcases eq_add_cases_zmod_four i (r c) with rfl | rfl | rfl | rfl
    · rw [σ0, o0, o1]
      exact Or.inr (Or.inr ⟨_, ht, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩)
    · rw [σ1, o1, o2]
      exact Or.inr (Or.inr ⟨_, ht, Or.inl ⟨rfl, rfl⟩⟩)
    · rw [σ2, o2, o3]
      exact Or.inl (Or.inr ⟨_, ht, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩)
    · rw [σ3, o3, o0]
      exact Or.inl (Or.inr ⟨_, ht, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)

/-- Two sides of marks that lie along one face of a resolution, next to each other, are the two
sides met by a face of the map of the resolution at an end of a strand, or the two sides of the
mark of a component without crossings. -/
theorem eq_or_exists_of_alongFace {o : D.Orientation}
    (hr : ∀ c i, o.out (c, i) = true ↔ i = r c + 1 ∨ i = r c)
    {wide : List (Fin 4 → D.Edge)} {arcs : List (D.Edge × D.Edge)}
    (hw : ∀ t ∈ wide, ∃ c, s c = true ∧ t = ![D.edgeOf (c, r c + 1), D.edgeOf (c, r c),
      D.edgeOf (c, r c + 3), D.edgeOf (c, r c + 2)])
    (ha : ∀ p ∈ arcs, (∃ c, s c = false ∧ (p = (D.edgeOf (c, r c + 1), D.edgeOf (c, r c + 2)) ∨
      p = (D.edgeOf (c, r c), D.edgeOf (c, r c + 3)))) ∨
        ∃ l : Fin D.loops, p = (Sum.inr l, Sum.inr l))
    {a b : D.Edge × Bool} (h : AlongFace wide arcs a b) :
    a = b ∨ ∃ e : D.Dart,
      (a = (D.edgeOf e, o.out e) ∧
        b = (D.edgeOf (splitRot D r s e), !o.out (splitRot D r s e))) ∨
      (a = (D.edgeOf (splitRot D r s e), !o.out (splitRot D r s e)) ∧
        b = (D.edgeOf e, o.out e)) := by
  rcases h with ⟨h2, hmem⟩ | ⟨t, ht, h⟩
  · obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := b
    obtain rfl : a2 = b2 := h2
    rcases ha _ hmem with ⟨c, hc, hp | hp⟩ | ⟨l, hp⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
      obtain ⟨o0, o1, o2, o3⟩ := out_add_of_out_iff hr c
      obtain ⟨σ0, σ1, σ2, σ3⟩ := splitRot_apply_add_of_false r hc
      cases a2
      · exact Or.inr ⟨(c, r c + 2), Or.inl ⟨by rw [o2], by rw [σ2, o1]; rfl⟩⟩
      · exact Or.inr ⟨(c, r c + 1), Or.inr ⟨by rw [σ1, o2]; rfl, by rw [o1]⟩⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
      obtain ⟨o0, o1, o2, o3⟩ := out_add_of_out_iff hr c
      obtain ⟨σ0, σ1, σ2, σ3⟩ := splitRot_apply_add_of_false r hc
      cases a2
      · exact Or.inr ⟨(c, r c + 3), Or.inl ⟨by rw [o3], by rw [σ3, o0]; rfl⟩⟩
      · exact Or.inr ⟨(c, r c), Or.inr ⟨by rw [σ0, o3]; rfl, by rw [o0]⟩⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
      exact Or.inl rfl
  · obtain ⟨c, hc, rfl⟩ := hw t ht
    obtain ⟨o0, o1, o2, o3⟩ := out_add_of_out_iff hr c
    obtain ⟨σ0, σ1, σ2, σ3⟩ := splitRot_apply_add_of_true r hc
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr ⟨(c, r c + 1), Or.inr ⟨by rw [σ1, o2]; rfl, by rw [o1]; rfl⟩⟩
    · exact Or.inr ⟨(c, r c + 3), Or.inl ⟨by rw [o3]; rfl, by rw [σ3, o0]; rfl⟩⟩
    · exact Or.inr ⟨(c, r c), Or.inr ⟨by rw [σ0, o1]; rfl, by rw [o0]; rfl⟩⟩
    · exact Or.inr ⟨(c, r c + 2), Or.inl ⟨by rw [o2]; rfl, by rw [σ2, o3]; rfl⟩⟩

variable (D r s)

/-- The faces that the marks of a resolution see are the faces of its map, and two more for each
component without crossings of the diagram. -/
theorem natCard_quot_alongFace (o : D.Orientation)
    (hr : ∀ c i, o.out (c, i) = true ↔ i = r c + 1 ∨ i = r c)
    {wide : List (Fin 4 → D.Edge)} {arcs : List (D.Edge × D.Edge)}
    (hw : ∀ t, t ∈ wide ↔ ∃ c, s c = true ∧ t = ![D.edgeOf (c, r c + 1), D.edgeOf (c, r c),
      D.edgeOf (c, r c + 3), D.edgeOf (c, r c + 2)])
    (ha : ∀ c, s c = false → (D.edgeOf (c, r c + 1), D.edgeOf (c, r c + 2)) ∈ arcs ∧
      (D.edgeOf (c, r c), D.edgeOf (c, r c + 3)) ∈ arcs)
    (ha' : ∀ p ∈ arcs,
      (∃ c, s c = false ∧ (p = (D.edgeOf (c, r c + 1), D.edgeOf (c, r c + 2)) ∨
        p = (D.edgeOf (c, r c), D.edgeOf (c, r c + 3)))) ∨
          ∃ l : Fin D.loops, p = (Sum.inr l, Sum.inr l)) :
    Nat.card (Quot (AlongFace wide arcs)) =
      numOrbits ({splitRot D r s * D.edgePerm} : Set (Equiv.Perm D.Dart)) + 2 * D.loops := by
  classical
  have hE : ∀ d : D.Dart, D.edgeOf (D.edge d) = D.edgeOf d := fun d =>
    congrArg Sum.inl (Quotient.sound ((D.edgeSetoid_iff _ _).2 (Or.inr (D.edge_edge d).symm)))
  have hT1 := alongFace_or_alongFace_splitRot (o := o) hr (wide := wide) (arcs := arcs)
    (fun c hc => (hw _).2 ⟨c, hc, rfl⟩) ha
  have hT2 := fun a b => eq_or_exists_of_alongFace (o := o) hr (wide := wide) (arcs := arcs)
    (fun t ht => (hw t).1 ht) ha' (a := a) (b := b)
  let ψ : D.Dart ⊕ (Fin D.loops × Bool) → D.Edge × Bool :=
    Sum.elim (fun d => (D.edgeOf d, !o.out d)) fun p => (Sum.inr p.1, p.2)
  have hψe : ∀ e : D.Dart, ψ (Sum.inl (D.edge e)) = (D.edgeOf e, o.out e) := fun e => by
    show (D.edgeOf (D.edge e), !o.out (D.edge e)) = _
    rw [hE, o.out_edge, Bool.not_not]
  have key := natCard_quot_eq_numOrbits_add ({splitRot D r s * D.edgePerm})
    (AlongFace wide arcs) ψ ?_ ?_ ?_ ?_
  · rw [key, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      mul_comm]
  · rintro ⟨q | l, b⟩
    · induction q using Quotient.inductionOn with
      | _ d =>
        by_cases h : o.out d = b
        · exact ⟨Sum.inl (D.edge d), by rw [hψe, h]; rfl⟩
        · refine ⟨Sum.inl d, ?_⟩
          show (D.edgeOf d, !o.out d) = _
          have : (!o.out d) = b := by
            revert h
            cases o.out d <;> cases b <;> simp
          rw [this]
          rfl
    · exact ⟨Sum.inr (l, b), rfl⟩
  · rintro (d | ⟨l, b⟩) (d' | ⟨l', b'⟩) h
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      rcases Quotient.exact (Sum.inl.inj h1) with rfl | rfl
      · exact Or.inl rfl
      · rw [o.out_edge] at h2
        revert h2
        cases o.out d <;> simp
    · exact absurd (congrArg Prod.fst h) Sum.inl_ne_inr
    · exact absurd (congrArg Prod.fst h) Sum.inr_ne_inl
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      obtain rfl : l = l' := Sum.inr.inj h1
      obtain rfl : b = b' := h2
      exact Or.inl rfl
  · intro g hg x
    obtain rfl : g = splitRot D r s * D.edgePerm := hg
    have hx : ψ (Sum.inl x) = (D.edgeOf (D.edge x), o.out (D.edge x)) := by
      rw [← hψe, D.edge_edge]
    rw [hx]
    rcases hT1 (D.edge x) with h | h
    · exact Relation.EqvGen.rel _ _ h
    · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ h)
  · intro a b hab
    have horb : ∀ e : D.Dart, MulAction.orbitRel
        (Subgroup.closure ({splitRot D r s * D.edgePerm} : Set (Equiv.Perm D.Dart))) D.Dart
        (splitRot D r s e) (D.edge e) := fun e => by
      have h := orbitRel_closure_of_mem (S := {splitRot D r s * D.edgePerm})
        (Set.mem_singleton _) (D.edge e)
      rwa [Equiv.Perm.mul_apply, show D.edgePerm (D.edge e) = e from D.edge_edge e] at h
    rcases hT2 a b hab with h | ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl h
    · exact Or.inr ⟨D.edge e, splitRot D r s e, (hψe e).symm, rfl, Setoid.symm' _ (horb e)⟩
    · exact Or.inr ⟨splitRot D r s e, D.edge e, rfl, (hψe e).symm, horb e⟩

/-- The connected pieces of a resolution that carry marks are the connected components of its
map, and one more for each component without crossings of the diagram. -/
theorem natCard_quot_onPiece {wide : List (Fin 4 → D.Edge)} {arcs : List (D.Edge × D.Edge)}
    (hw : ∀ t, t ∈ wide ↔ ∃ c, s c = true ∧ t = ![D.edgeOf (c, r c + 1), D.edgeOf (c, r c),
      D.edgeOf (c, r c + 3), D.edgeOf (c, r c + 2)])
    (ha : ∀ c, s c = false → (D.edgeOf (c, r c + 1), D.edgeOf (c, r c + 2)) ∈ arcs ∧
      (D.edgeOf (c, r c), D.edgeOf (c, r c + 3)) ∈ arcs)
    (ha' : ∀ p ∈ arcs,
      (∃ c, s c = false ∧ (p = (D.edgeOf (c, r c + 1), D.edgeOf (c, r c + 2)) ∨
        p = (D.edgeOf (c, r c), D.edgeOf (c, r c + 3)))) ∨
          ∃ l : Fin D.loops, p = (Sum.inr l, Sum.inr l)) :
    Nat.card (Quot (OnPiece wide arcs)) =
      numOrbits ({splitRot D r s, D.edgePerm} : Set (Equiv.Perm D.Dart)) + D.loops := by
  classical
  have hE : ∀ d : D.Dart, D.edgeOf (D.edge d) = D.edgeOf d := fun d =>
    congrArg Sum.inl (Quotient.sound ((D.edgeSetoid_iff _ _).2 (Or.inr (D.edge_edge d).symm)))
  have hσ : splitRot D r s ∈ ({splitRot D r s, D.edgePerm} : Set (Equiv.Perm D.Dart)) :=
    Set.mem_insert _ _
  have hα : D.edgePerm ∈ ({splitRot D r s, D.edgePerm} : Set (Equiv.Perm D.Dart)) :=
    Set.mem_insert_of_mem _ rfl
  -- the four marks about a wide edge are the marks at the four ends of its crossing
  have hmark : ∀ (c : D.Crossing) (k : Fin 4), ∃ i : ZMod 4,
      ![D.edgeOf (c, r c + 1), D.edgeOf (c, r c), D.edgeOf (c, r c + 3), D.edgeOf (c, r c + 2)] k
        = D.edgeOf (c, i) := by
    intro c k
    fin_cases k
    exacts [⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩]
  have hmark' : ∀ (c : D.Crossing) (i : ZMod 4), ∃ k : Fin 4,
      ![D.edgeOf (c, r c + 1), D.edgeOf (c, r c), D.edgeOf (c, r c + 3), D.edgeOf (c, r c + 2)] k
        = D.edgeOf (c, i) := by
    intro c i
    rcases eq_add_cases_zmod_four i (r c) with rfl | rfl | rfl | rfl
    exacts [⟨1, rfl⟩, ⟨0, rfl⟩, ⟨3, rfl⟩, ⟨2, rfl⟩]
  let ψ : D.Dart ⊕ Fin D.loops → D.Edge := Sum.elim D.edgeOf Sum.inr
  have key := natCard_quot_eq_numOrbits_add ({splitRot D r s, D.edgePerm})
    (OnPiece wide arcs) ψ ?_ ?_ ?_ ?_
  · rw [key, Nat.card_eq_fintype_card, Fintype.card_fin]
  · rintro (q | l)
    · induction q using Quotient.inductionOn with
      | _ d => exact ⟨Sum.inl d, rfl⟩
    · exact ⟨Sum.inr l, rfl⟩
  · rintro (d | l) (d' | l') h
    · refine Or.inr ⟨d, d', rfl, rfl, ?_⟩
      rcases Quotient.exact (Sum.inl.inj h) with rfl | rfl
      · exact Setoid.refl' _ _
      · exact Setoid.symm' _ (orbitRel_closure_of_mem hα d)
    · exact absurd h Sum.inl_ne_inr
    · exact absurd h Sum.inr_ne_inl
    · obtain rfl : l = l' := Sum.inr.inj h
      exact Or.inl rfl
  · intro g hg x
    rcases hg with rfl | hg
    · obtain ⟨c, i⟩ := x
      show Relation.EqvGen (OnPiece wide arcs) (D.edgeOf (c, i))
        (D.edgeOf (splitRot D r s (c, i)))
      cases hc : s c
      · obtain ⟨σ0, σ1, σ2, σ3⟩ := splitRot_apply_add_of_false r hc
        obtain ⟨a1, a2⟩ := ha c hc
        rcases eq_add_cases_zmod_four i (r c) with rfl | rfl | rfl | rfl
        · rw [σ0]
          exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl a2))
        · rw [σ1]
          exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl a1))
        · rw [σ2]
          exact Relation.EqvGen.rel _ _ (Or.inl a1)
        · rw [σ3]
          exact Relation.EqvGen.rel _ _ (Or.inl a2)
      · rw [splitRot_apply_of_true r hc]
        obtain ⟨k, hk⟩ := hmark' c i
        obtain ⟨k', hk'⟩ := hmark' c (i + 1)
        exact Relation.EqvGen.rel _ _ (Or.inr ⟨_, (hw _).2 ⟨c, hc, rfl⟩, k, k', hk, hk'⟩)
    · obtain rfl : g = D.edgePerm := hg
      show Relation.EqvGen (OnPiece wide arcs) (D.edgeOf x) (D.edgeOf (D.edge x))
      rw [hE]
      exact Relation.EqvGen.refl _
  · intro a b hab
    rcases hab with hmem | ⟨t, ht, k, k', rfl, rfl⟩
    · rcases ha' _ hmem with ⟨c, hc, hp | hp⟩ | ⟨l, hp⟩
      · obtain ⟨σ0, σ1, σ2, σ3⟩ := splitRot_apply_add_of_false r hc
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
        refine Or.inr ⟨(c, r c + 2), (c, r c + 1), rfl, rfl, ?_⟩
        have h := orbitRel_closure_of_mem hσ ((c, r c + 1) : D.Dart)
        rwa [σ1] at h
      · obtain ⟨σ0, σ1, σ2, σ3⟩ := splitRot_apply_add_of_false r hc
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
        refine Or.inr ⟨(c, r c + 3), (c, r c), rfl, rfl, ?_⟩
        have h := orbitRel_closure_of_mem hσ ((c, r c) : D.Dart)
        rwa [σ0] at h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
        exact Or.inl rfl
    · obtain ⟨c, hc, rfl⟩ := (hw t).1 ht
      obtain ⟨i, hi⟩ := hmark c k
      obtain ⟨i', hi'⟩ := hmark c k'
      refine Or.inr ⟨(c, i), (c, i'), hi, hi', Setoid.symm' _ ?_⟩
      obtain ⟨n, hn⟩ := sameCycle_splitRot_of_true r hc i i'
      rw [MulAction.orbitRel_apply]
      exact ⟨⟨splitRot D r s ^ n, zpow_mem (Subgroup.subset_closure hσ) n⟩, hn⟩

variable {D r s}

/-- **The resolutions of a link diagram are planar graphs.**  Let the strands of an oriented link
diagram leave each crossing `c` at the ends `r c` and `r c + 1`, and let the arcs of the diagram
be the marks.  Put a wide edge at the crossings `c` with `s c` true, bounded by the marks on the
four arcs at `c`, and the two arcs of the oriented smoothing at the others; a component without
crossings of the diagram may carry an arc from its mark to itself.  These wide edges and arcs
are those of a planar graph. -/
theorem isPlanar_of_code (o : D.Orientation)
    (hr : ∀ c i, o.out (c, i) = true ↔ i = r c + 1 ∨ i = r c)
    {wide : List (Fin 4 → D.Edge)} {arcs : List (D.Edge × D.Edge)}
    (hw : ∀ t, t ∈ wide ↔ ∃ c, s c = true ∧ t = ![D.edgeOf (c, r c + 1), D.edgeOf (c, r c),
      D.edgeOf (c, r c + 3), D.edgeOf (c, r c + 2)])
    (ha : ∀ c, s c = false → (D.edgeOf (c, r c + 1), D.edgeOf (c, r c + 2)) ∈ arcs ∧
      (D.edgeOf (c, r c), D.edgeOf (c, r c + 3)) ∈ arcs)
    (ha' : ∀ p ∈ arcs,
      (∃ c, s c = false ∧ (p = (D.edgeOf (c, r c + 1), D.edgeOf (c, r c + 2)) ∨
        p = (D.edgeOf (c, r c), D.edgeOf (c, r c + 3)))) ∨
          ∃ l : Fin D.loops, p = (Sum.inr l, Sum.inr l))
    (hlen : wide.length = (Finset.univ.filter fun c => s c = true).card) :
    IsPlanar wide arcs := by
  classical
  unfold IsPlanar
  rw [natCard_quot_alongFace D r s o hr hw ha ha', natCard_quot_onPiece D r s hw ha ha', hlen]
  have hE := (hasFacePotentials_iff_euler (splitRot D r s) D.edgePerm D.edge_edge D.edge_ne).1
    (hasFacePotentials_splitRot D r s)
  rw [D.numOrbits_edgePerm] at hE
  have hV := numOrbits_splitRot_add_card D r s
  omega

end KhovanovRozansky
