/-
Enhanced states along a face of the cube.
-/
import Canon.Khovanov.Reduced
import Canon.Lemmas.Diagram.FaceExtension.Basic

/-!
# Enhanced states along a face

When a diagram is a face of another one, its enhanced states are those of the larger diagram at
the extended states, with the same edge maps, and the reduced states of a marked arc are those of
an arc on the corresponding circle.

## Main definitions

* `KhovanovB.faceEnhanced f x`: the enhanced state of the larger diagram.
* `KhovanovB.faceReducedEquiv`: the reduced states at a state and at its extension correspond.

## Main results

* `KhovanovB.edgeIncidence_faceEnhanced`: the edge maps are the same.
-/

namespace KhovanovB

open Diagram Diagram.PD Function

variable {D E F : PD}

/-- The circles away from a crossing do not change with its smoothing. -/
theorem circleAt_update_eq (s : D.State) (c : D.Crossing) (v : Bool) {a b : D.Point}
    (h : D.circleAt s a = D.circleAt s b)
    (h₀ : D.circleAt s a ≠ D.dartCircle s (c, 0)) (h₂ : D.circleAt s a ≠ D.dartCircle s (c, 2)) :
    D.circleAt (update s c v) a = D.circleAt (update s c v) b := by
  classical
  let f : D.Point → Option (D.Circle (update s c v)) := fun q =>
    if D.circleAt s q = D.dartCircle s (c, 0) ∨ D.circleAt s q = D.dartCircle s (c, 2) then none
    else some (D.circleAt (update s c v) q)
  have hf : f a = f b := by
    refine D.eq_of_circleAt_eq s f (fun d => ?_) (fun d => ?_) h
    · show ite _ _ _ = ite _ _ _
      exact if_congr (by simp only [circleAt_inl, dartCircle_edge]) rfl
        (by simp only [circleAt_inl, dartCircle_edge])
    · by_cases hd : d.1 = c
      · obtain ⟨c', i⟩ := d
        obtain rfl : c' = c := hd
        have hi : D.dartCircle s (c', i) = D.dartCircle s (c', 0) ∨
            D.dartCircle s (c', i) = D.dartCircle s (c', 2) := by
          obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 :=
            (by decide : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
          · exact Or.inl rfl
          · rw [← D.dartCircle_smooth s (c', 1)]
            unfold smooth
            split
            exacts [Or.inr rfl, Or.inl rfl]
          · exact Or.inr rfl
          · rw [← D.dartCircle_smooth s (c', 3)]
            unfold smooth
            split
            exacts [Or.inl rfl, Or.inr rfl]
        show ite _ _ _ = ite _ _ _
        rw [if_pos (by simpa only [circleAt_inl, dartCircle_smooth] using hi)]
        exact (if_pos hi).symm
      · have hs : D.smooth (update s c v) d = D.smooth s d := by
          unfold smooth
          rw [update_of_ne hd]
        have hc : D.dartCircle (update s c v) (D.smooth s d) = D.dartCircle (update s c v) d := by
          rw [← hs, dartCircle_smooth]
        show ite _ _ _ = ite _ _ _
        exact if_congr (by simp only [circleAt_inl, dartCircle_smooth]) rfl
          (congrArg some hc)
  have ha : ¬ (D.circleAt s a = D.dartCircle s (c, 0) ∨ D.circleAt s a = D.dartCircle s (c, 2)) :=
    not_or.2 ⟨h₀, h₂⟩
  have hb : ¬ (D.circleAt s b = D.dartCircle s (c, 0) ∨ D.circleAt s b = D.dartCircle s (c, 2)) :=
    h ▸ ha
  simpa only [f, if_neg ha, if_neg hb, Option.some.injEq] using hf

/-- The condition on labels away from a crossing, on points. -/
theorem labels_away_iff {s t : D.State} (c : D.Crossing) (l : D.Circle s → Bool)
    (l' : D.Circle t → Bool) :
    ((∀ d : D.Dart, D.dartCircle s d ≠ D.dartCircle s (c, 0) →
        D.dartCircle s d ≠ D.dartCircle s (c, 2) → l' (D.dartCircle t d) = l (D.dartCircle s d)) ∧
      ∀ k : Fin D.loops, l' (D.loopCircle t k) = l (D.loopCircle s k)) ↔
    ∀ a : D.Point, D.circleAt s a ≠ D.dartCircle s (c, 0) →
      D.circleAt s a ≠ D.dartCircle s (c, 2) → l' (D.circleAt t a) = l (D.circleAt s a) := by
  refine ⟨fun h a h₀ h₂ => ?_, fun h => ⟨fun d => h (Sum.inl d), fun k => ?_⟩⟩
  · rcases a with d | k
    exacts [h.1 d h₀ h₂, h.2 k]
  · exact h (Sum.inr k) (D.dartCircle_ne_loopCircle s _ k).symm
      (D.dartCircle_ne_loopCircle s _ k).symm

/-- The enhanced state of the larger diagram with the labels of one of the face. -/
noncomputable def faceEnhanced (f : FaceMap D E) (x : EnhancedState D) : EnhancedState E where
  state := f.ext x.state
  label C := x.label ((f.circEquiv x.state).symm C)

/-- The label of a point of the face. -/
theorem faceEnhanced_label (f : FaceMap D E) (s : D.State) (l : D.Circle s → Bool) (a : D.Point) :
    (faceEnhanced f ⟨s, l⟩).label (E.circleAt (f.ext s) (f.pt a)) = l (D.circleAt s a) := by
  show l ((f.circEquiv s).symm (E.circleAt (f.ext s) (f.pt a))) = _
  rw [← f.circMap_circleAt]
  exact congrArg l ((f.circEquiv s).symm_apply_apply _)

/-- The label of a dart of the face. -/
theorem faceEnhanced_label_dart (f : FaceMap D E) (s : D.State) (l : D.Circle s → Bool)
    (c : D.Crossing) (i : ZMod 4) :
    (faceEnhanced f ⟨s, l⟩).label (E.dartCircle (f.ext s) (f.cr c, i)) =
      l (D.dartCircle s (c, i)) :=
  faceEnhanced_label f s l (Sum.inl (c, i))

/-- **The edge maps of a face are those of the larger diagram.** -/
theorem edgeIncidence_faceEnhanced (m Δ : Bool → Bool → Bool → ℤ) (f : FaceMap D E)
    (c : D.Crossing) (x y : EnhancedState D) :
    edgeIncidence m Δ E (f.cr c) (faceEnhanced f x) (faceEnhanced f y) =
      edgeIncidence m Δ D c x y := by
  obtain ⟨s, l⟩ := x
  obtain ⟨t, l'⟩ := y
  have hstate : f.ext t = update (f.ext s) (f.cr c) true ↔ t = update s c true := by
    refine ⟨fun h => funext fun k => ?_, fun h => by rw [h, f.ext_update]⟩
    have := congrFun h (f.cr k)
    rwa [f.ext_cr, ← f.ext_update, f.ext_cr] at this
  have hcirc : ∀ (u : D.State) (i j : ZMod 4),
      E.dartCircle (f.ext u) (f.cr c, i) = E.dartCircle (f.ext u) (f.cr c, j) ↔
        D.dartCircle u (c, i) = D.dartCircle u (c, j) := fun u i j =>
    f.sep u (Sum.inl (c, i)) (Sum.inl (c, j))
  by_cases ht : s c = false ∧ t = update s c true
  swap
  · unfold edgeIncidence
    rw [if_neg, if_neg]
    · exact fun h => ht ⟨h.1, h.2.1⟩
    · exact fun h => ht ⟨(f.ext_cr s c).symm.trans h.1, hstate.1 h.2.1⟩
  obtain ⟨hc, rfl⟩ := ht
  have hlab : (∀ a : E.Point, E.circleAt (f.ext s) a ≠ E.dartCircle (f.ext s) (f.cr c, 0) →
      E.circleAt (f.ext s) a ≠ E.dartCircle (f.ext s) (f.cr c, 2) →
      (faceEnhanced f ⟨update s c true, l'⟩).label (E.circleAt (f.ext (update s c true)) a) =
        (faceEnhanced f ⟨s, l⟩).label (E.circleAt (f.ext s) a)) ↔
      ∀ a : D.Point, D.circleAt s a ≠ D.dartCircle s (c, 0) →
        D.circleAt s a ≠ D.dartCircle s (c, 2) →
        l' (D.circleAt (update s c true) a) = l (D.circleAt s a) := by
    refine ⟨fun h a h₀ h₂ => ?_, fun h e h₀ h₂ => ?_⟩
    · rw [← faceEnhanced_label f _ l', ← faceEnhanced_label f _ l]
      exact h _ (fun e => h₀ ((f.sep s a (Sum.inl (c, 0))).1 e))
        (fun e => h₂ ((f.sep s a (Sum.inl (c, 2))).1 e))
    · obtain ⟨a, ha⟩ := f.surj s (E.circleAt (f.ext s) e)
      have ha' : E.circleAt (f.ext s) (f.pt a) = E.circleAt (f.ext s) e := ha
      have hst : E.circleAt (f.ext (update s c true)) (f.pt a) =
          E.circleAt (f.ext (update s c true)) e := by
        rw [f.ext_update]
        exact circleAt_update_eq _ _ _ ha' (ha' ▸ h₀) (ha' ▸ h₂)
      rw [← ha', ← hst, faceEnhanced_label, faceEnhanced_label]
      refine h a (fun h' => h₀ ?_) fun h' => h₂ ?_
      · exact ha'.symm.trans ((f.sep s a (Sum.inl (c, 0))).2 h')
      · exact ha'.symm.trans ((f.sep s a (Sum.inl (c, 2))).2 h')
  have hcond : ((faceEnhanced f ⟨s, l⟩).state (f.cr c) = false ∧
      (faceEnhanced f ⟨update s c true, l'⟩).state =
        update (faceEnhanced f ⟨s, l⟩).state (f.cr c) true ∧
      (∀ d : E.Dart, E.dartCircle (f.ext s) d ≠ E.dartCircle (f.ext s) (f.cr c, 0) →
        E.dartCircle (f.ext s) d ≠ E.dartCircle (f.ext s) (f.cr c, 2) →
        (faceEnhanced f ⟨update s c true, l'⟩).label
            (E.dartCircle (f.ext (update s c true)) d) =
          (faceEnhanced f ⟨s, l⟩).label (E.dartCircle (f.ext s) d)) ∧
      ∀ k : Fin E.loops, (faceEnhanced f ⟨update s c true, l'⟩).label
          (E.loopCircle (f.ext (update s c true)) k) =
        (faceEnhanced f ⟨s, l⟩).label (E.loopCircle (f.ext s) k)) ↔
    (s c = false ∧ update s c true = update s c true ∧
      (∀ d : D.Dart, D.dartCircle s d ≠ D.dartCircle s (c, 0) →
        D.dartCircle s d ≠ D.dartCircle s (c, 2) →
        l' (D.dartCircle (update s c true) d) = l (D.dartCircle s d)) ∧
      ∀ k : Fin D.loops, l' (D.loopCircle (update s c true) k) = l (D.loopCircle s k)) :=
    and_congr (iff_of_true ((f.ext_cr s c).trans hc) hc)
      (and_congr (iff_of_true (hstate.2 rfl) rfl)
        (((labels_away_iff (D := E) (f.cr c) _ _).trans hlab).trans
          (labels_away_iff c l l').symm))
  unfold edgeIncidence
  refine if_congr hcond ?_ rfl
  refine (if_congr (and_congr (not_congr (hcirc s 0 2)) (hcirc _ 0 2)) ?_ ?_)
  · exact congr (congr (congrArg m (faceEnhanced_label_dart f s l c 0))
      (faceEnhanced_label_dart f s l c 2)) (faceEnhanced_label_dart f _ l' c 0)
  · refine if_congr (and_congr (hcirc s 0 2) (not_congr (hcirc _ 0 2))) ?_ rfl
    exact congr (congr (congrArg Δ (faceEnhanced_label_dart f s l c 0))
      (faceEnhanced_label_dart f _ l' c 0)) (faceEnhanced_label_dart f _ l' c 2)

/-- A dart on the marked circle of a face is on that of a face of the face. -/
theorem dartCircle_trans_eq (f : FaceMap D E) (g : FaceMap E F) {p : D.Edge} {q : E.Dart}
    (hq : ∀ s, E.dartCircle (f.ext s) q = f.circMap s (D.circleOf s p)) (s : D.State) :
    F.dartCircle ((f.trans g).ext s) (g.cr q.1, q.2) =
      (f.trans g).circMap s (D.circleOf s p) := by
  obtain ⟨a, ha⟩ : ∃ a, D.circleAt s a = D.circleOf s p := D.circleAt_surjective s _
  have h := hq s
  rw [← ha, f.circMap_circleAt] at h
  rw [← ha, FaceMap.circMap_circleAt, FaceMap.trans_pt, FaceMap.trans_ext]
  exact (g.sep _ (Sum.inl q) (f.pt a)).2 h

/-- **The reduced states of a state and of its extension correspond.** -/
noncomputable def faceReducedEquiv (f : FaceMap D E) {p : D.Edge} {q : E.Dart}
    (hq : ∀ s, E.dartCircle (f.ext s) q = f.circMap s (D.circleOf s p)) (s : D.State) :
    {x : ReducedState D p // x.1.state = s} ≃
      {y : ReducedState E (E.edgeOf q) // y.1.state = f.ext s} where
  toFun x := ⟨⟨faceEnhanced f x.1.1, by
    show x.1.1.label ((f.circEquiv x.1.1.state).symm (E.dartCircle (f.ext x.1.1.state) q)) = false
    rw [hq, show f.circMap x.1.1.state _ = f.circEquiv x.1.1.state _ from rfl,
      Equiv.symm_apply_apply]
    exact x.1.2⟩, congrArg f.ext x.2⟩
  invFun y := ⟨⟨⟨s, fun C => y.1.1.label
      (cast (congrArg E.Circle y.2.symm) (f.circEquiv s C))⟩, by
    obtain ⟨⟨⟨t, l⟩, hl⟩, ht⟩ := y
    dsimp at ht
    subst ht
    show l (f.circEquiv s (D.circleOf s p)) = false
    rw [show f.circEquiv s (D.circleOf s p) = E.dartCircle (f.ext s) q from (hq s).symm]
    exact hl⟩, rfl⟩
  left_inv := by
    rintro ⟨⟨⟨t, l⟩, hl⟩, ht⟩
    obtain rfl : t = s := ht
    refine Subtype.ext (Subtype.ext ?_)
    show EnhancedState.mk t _ = EnhancedState.mk t l
    congr 1
    funext C
    exact congrArg l ((f.circEquiv t).symm_apply_apply C)
  right_inv := by
    rintro ⟨⟨⟨t, l⟩, hl⟩, ht⟩
    dsimp at ht
    subst ht
    refine Subtype.ext (Subtype.ext ?_)
    show EnhancedState.mk (f.ext s) _ = EnhancedState.mk (f.ext s) l
    congr 1
    funext C
    exact congrArg l ((f.circEquiv s).apply_symm_apply C)

end KhovanovB
