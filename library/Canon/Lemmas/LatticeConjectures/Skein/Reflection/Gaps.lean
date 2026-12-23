import Canon.Lemmas.LatticeConjectures.Skein.Reflection.Curves

/-!
# Reflection keeps cellulations

Reflection carries the gaps between the points on the sides of the hexagons to gaps and adjacent
gaps to adjacent gaps, possibly in the other order, so it keeps the number of pieces of the cut
surface and with it the criterion for a cellulation.

## Main definitions

* `LatticeConjectures.Reflection.gap`: the bijection of the gaps.

## Main results

* `LatticeConjectures.Reflection.isCellulation_curves_iff`: the curves cellulate a manifold
  exactly when the reflected curves do.
-/

namespace LatticeConjectures.Reflection

open CombinatorialMapB

universe u

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D]
  {Γ : CombinatorialMapB D V E F} (σ : V → Bool) {P : Type*} (L : PlaquetteCurves Γ P)
  (hσ : ∀ d, σ (Γ.vert (Γ.flip d)) = σ (Γ.vert d))

/-- Gaps are equal when dart, side, sheet and number agree. -/
theorem gap_ext {G : CombinatorialMapB D V E F} {K : PlaquetteCurves G P} {x y : K.Gap}
    (h₁ : x.1 = y.1) (h₂ : x.2.1 = y.2.1) (h₃ : x.2.2.1 = y.2.2.1)
    (h₄ : (x.2.2.2 : ℕ) = y.2.2.2) : x = y := by
  obtain ⟨d, c, t, i⟩ := x
  obtain ⟨d', c', t', i'⟩ := y
  dsimp only at h₁ h₂ h₃ h₄
  subst h₁ h₂ h₃
  rw [Fin.ext h₄]

/-- The dart of a reflected gap. -/
def gapDart (a : L.Gap) : D :=
  bif a.2.1 then cornerTarget Γ σ a.1 else a.1

/-- The count on the side of a reflected gap is that on the side of the gap. -/
theorem sidePoints_gapDart (a : L.Gap) :
    (map Γ σ).sidePoints L.mid (corner Γ σ L.corner) (gapDart σ L a) a.2.1 a.2.2.1 =
      Γ.sidePoints L.mid L.corner a.1 a.2.1 a.2.2.1 := by
  obtain ⟨d, c, t, i⟩ := a
  cases c
  · rfl
  · exact congrArg L.corner (cornerSource_cornerTarget Γ σ d)

/-- The reflected gap. -/
def gapFun (a : L.Gap) : (curves σ L hσ).Gap :=
  ⟨gapDart σ L a, a.2.1, a.2.2.1,
    ⟨flipNum (σ (Γ.vert a.1)) (Γ.sidePoints L.mid L.corner a.1 a.2.1 a.2.2.1 + 1) a.2.2.2,
      by rw [sidePoints_gapDart]; exact flipNum_lt a.2.2.2.isLt⟩⟩

/-- The dart of the gap that reflects to a gap. -/
def gapInvDart (a : (curves σ L hσ).Gap) : D :=
  bif a.2.1 then cornerSource Γ σ a.1 else a.1

/-- The count on the side from which a gap is reflected. -/
theorem sidePoints_gapInvDart (a : (curves σ L hσ).Gap) :
    Γ.sidePoints L.mid L.corner (gapInvDart σ L hσ a) a.2.1 a.2.2.1 =
      (map Γ σ).sidePoints L.mid (corner Γ σ L.corner) a.1 a.2.1 a.2.2.1 := by
  obtain ⟨d, c, t, i⟩ := a
  cases c <;> rfl

/-- The bijection between the gaps of curves and of the reflected curves. -/
def gap : L.Gap ≃ (curves σ L hσ).Gap where
  toFun := gapFun σ L hσ
  invFun a := ⟨gapInvDart σ L hσ a, a.2.1, a.2.2.1,
    ⟨flipNum (σ (Γ.vert a.1))
      ((map Γ σ).sidePoints L.mid (corner Γ σ L.corner) a.1 a.2.1 a.2.2.1 + 1) a.2.2.2,
      by rw [sidePoints_gapInvDart]; exact flipNum_lt a.2.2.2.isLt⟩⟩
  left_inv a := by
    obtain ⟨d, c, t, i⟩ := a
    refine gap_ext ?_ rfl rfl ?_
    · cases c
      · rfl
      · exact cornerSource_cornerTarget Γ σ d
    · cases c
      · exact flipNum_flipNum i.isLt
      · simp only [gapFun, gapDart, cond_true, vert_cornerTarget, sidePoints, corner,
          cornerSource_cornerTarget]
        exact flipNum_flipNum i.isLt
  right_inv a := by
    obtain ⟨d, c, t, i⟩ := a
    refine gap_ext ?_ rfl rfl ?_
    · cases c
      · rfl
      · exact cornerTarget_cornerSource Γ σ d
    · cases c
      · exact flipNum_flipNum i.isLt
      · simp only [gapFun, gapInvDart, cond_true, sidePoints, corner, vert_cornerSource]
        exact flipNum_flipNum i.isLt

/-- Reflection commutes with passing to the gap on the other side. -/
theorem gap_joinGap (a : L.Gap) :
    gap σ L hσ (L.joinGap a) = (curves σ L hσ).joinGap (gap σ L hσ a) := by
  obtain ⟨d, c, t, i⟩ := a
  cases c
  · refine gap_ext rfl rfl rfl ?_
    have e : L.mid (Γ.edge (Γ.flip d)) t = L.mid (Γ.edge d) t := by rw [Γ.edge_flip_apply]
    have hi : (i : ℕ) < L.mid (Γ.edge d) t + 1 := i.isLt
    change flipNum (σ (Γ.vert (Γ.flip d))) (L.mid (Γ.edge (Γ.flip d)) t + 1)
        (L.mid (Γ.edge d) t + 1 - (i + 1)) =
      L.mid (Γ.edge d) t + 1 - (flipNum (σ (Γ.vert d)) (L.mid (Γ.edge d) t + 1) i + 1)
    rw [hσ, e]
    unfold flipNum
    split_ifs <;> omega
  · exact gap_ext rfl rfl rfl rfl

/-- A point's reflection, as the ends of two gaps. -/
theorem gap_succ (x : Γ.SidePoint L.mid L.corner) :
    gap σ L hσ ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.succ⟩ =
      if σ (Γ.vert x.1) then
        ⟨(point Γ σ L.mid L.corner x).1, x.2.1, x.2.2.1,
          (point Γ σ L.mid L.corner x).2.2.2.castSucc⟩
      else ⟨(point Γ σ L.mid L.corner x).1, x.2.1, x.2.2.1,
          (point Γ σ L.mid L.corner x).2.2.2.succ⟩ := by
  obtain ⟨d, c, t, i⟩ := x
  have hi := i.isLt
  cases h : σ (Γ.vert d) <;> (simp only [Bool.false_eq_true, if_false, if_true]) <;>
    refine gap_ext rfl rfl rfl ?_
  · change flipNum (σ (Γ.vert d)) _ _ = flipNum (σ (Γ.vert d)) _ _ + 1
    simp [h, flipNum]
  · change flipNum (σ (Γ.vert d)) _ _ = flipNum (σ (Γ.vert d)) _ _
    simp only [h, flipNum, if_true, Fin.val_succ]
    omega

/-- A point's reflection, as the ends of two gaps: the gap before the point. -/
theorem gap_castSucc (x : Γ.SidePoint L.mid L.corner) :
    gap σ L hσ ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.castSucc⟩ =
      if σ (Γ.vert x.1) then
        ⟨(point Γ σ L.mid L.corner x).1, x.2.1, x.2.2.1,
          (point Γ σ L.mid L.corner x).2.2.2.succ⟩
      else ⟨(point Γ σ L.mid L.corner x).1, x.2.1, x.2.2.1,
          (point Γ σ L.mid L.corner x).2.2.2.castSucc⟩ := by
  obtain ⟨d, c, t, i⟩ := x
  have hi := i.isLt
  cases h : σ (Γ.vert d) <;> (simp only [Bool.false_eq_true, if_false, if_true]) <;>
    refine gap_ext rfl rfl rfl ?_
  · change flipNum (σ (Γ.vert d)) _ _ = flipNum (σ (Γ.vert d)) _ _
    simp [h, flipNum]
  · change flipNum (σ (Γ.vert d)) _ _ = flipNum (σ (Γ.vert d)) _ _ + 1
    simp only [h, flipNum, if_true, Fin.val_castSucc]
    omega

/-- Where `σ` holds the gap after the last point of a middle becomes the one before the first. -/
theorem gap_middle_last {d : D} (h : σ (Γ.vert d) = true) (t : Bool) :
    gap σ L hσ ⟨d, false, t, Fin.last _⟩ = ⟨d, false, t, 0⟩ :=
  gap_ext rfl rfl rfl (by
    change flipNum (σ (Γ.vert d)) _ _ = 0
    simp [h, flipNum])

/-- Where `σ` holds the gap before the first point of a middle becomes the one after the last. -/
theorem gap_middle_zero {d : D} (h : σ (Γ.vert d) = true) (t : Bool) :
    gap σ L hσ ⟨d, false, t, 0⟩ = ⟨d, false, t, Fin.last _⟩ :=
  gap_ext rfl rfl rfl (by
    change flipNum (σ (Γ.vert d)) _ _ = L.mid (Γ.edge d) t
    simp [h, flipNum, sidePoints])

/-- Where `σ` holds the gap after the last point of a corner becomes the first of the next one. -/
theorem gap_corner_last {d : D} (h : σ (Γ.vert d) = true) (t : Bool) :
    gap σ L hσ ⟨d, true, t, Fin.last _⟩ = ⟨Γ.rot d, true, t, 0⟩ :=
  gap_ext (by change cornerTarget Γ σ d = _; simp [cornerTarget, h]) rfl rfl (by
    change flipNum (σ (Γ.vert d)) _ _ = 0
    simp [h, flipNum])

/-- Where `σ` holds the gap before the first point of a corner becomes the last of the next one. -/
theorem gap_corner_zero {d : D} (h : σ (Γ.vert d) = true) (t : Bool) :
    gap σ L hσ ⟨d, true, t, 0⟩ = ⟨Γ.rot d, true, t, Fin.last _⟩ :=
  gap_ext (by change cornerTarget Γ σ d = _; simp [cornerTarget, h]) rfl rfl (by
    change flipNum (σ (Γ.vert d)) _ _ = corner Γ σ L.corner (Γ.rot d)
    simp [h, flipNum, sidePoints, corner, cornerSource, Γ.vert_rot_apply])

/-- Elsewhere a reflected gap has the dart and the number of the gap. -/
theorem gap_val_of_false {a : L.Gap} (h : σ (Γ.vert a.1) = false) :
    (gap σ L hσ a).1 = a.1 ∧ ((gap σ L hσ a).2.2.2 : ℕ) = a.2.2.2 := by
  refine ⟨?_, by change flipNum _ _ _ = _; simp [h, flipNum]⟩
  change gapDart σ L a = a.1
  cases hc : a.2.1 <;> simp [gapDart, cornerTarget, h, hc]

/-- Elsewhere the ends of the sides are kept. -/
theorem gap_ends_of_false {d : D} (h : σ (Γ.vert d) = false) (c t : Bool) :
    gap σ L hσ ⟨d, c, t, 0⟩ = ⟨d, c, t, 0⟩ ∧
      gap σ L hσ ⟨d, c, t, Fin.last _⟩ = ⟨d, c, t, Fin.last _⟩ := by
  constructor <;>
    refine gap_ext (gap_val_of_false σ L hσ h).1 rfl rfl
      ((gap_val_of_false σ L hσ h).2.trans ?_)
  · rfl
  · cases c
    · rfl
    · simp [sidePoints, corner, cornerSource, h]

/-- Reflection carries adjacent gaps to adjacent gaps, in this or the other order. -/
theorem areAdjacent_gap {a b : L.Gap} (h : L.AreAdjacent a b) :
    (curves σ L hσ).AreAdjacent (gap σ L hσ a) (gap σ L hσ b) ∨
      (curves σ L hσ).AreAdjacent (gap σ L hσ b) (gap σ L hσ a) := by
  rcases h with rfl | ⟨d, t, rfl, rfl⟩ | ⟨d, t, rfl, rfl⟩ | ⟨x, rfl, rfl⟩
  · exact Or.inl (Or.inl (gap_joinGap σ L hσ a))
  · cases h : σ (Γ.vert d)
    · exact Or.inl (Or.inr (Or.inl ⟨d, t, (gap_ends_of_false σ L hσ h _ t).2,
        (gap_ends_of_false σ L hσ h _ t).1⟩))
    · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨Γ.rot d, t, gap_corner_zero σ L hσ h t, ?_⟩)))
      rw [gap_middle_last σ L hσ h]
      exact gap_ext (by
        change d = rot Γ σ (Γ.rot d)
        simp [rot_of_true, h, Γ.vert_rot_apply]) rfl rfl rfl
  · cases h : σ (Γ.vert d)
    · refine Or.inl (Or.inr (Or.inr (Or.inl ⟨d, t, (gap_ends_of_false σ L hσ h _ t).2, ?_⟩)))
      rw [(gap_ends_of_false σ L hσ (d := Γ.rot d) (by rwa [Γ.vert_rot_apply]) _ t).1]
      exact gap_ext (rot_of_false Γ σ h).symm rfl rfl rfl
    · exact Or.inr (Or.inr (Or.inl ⟨Γ.rot d, t,
        gap_middle_zero σ L hσ (by rwa [Γ.vert_rot_apply]) t, gap_corner_last σ L hσ h t⟩))
  · have hv := L.chord_vert x
    rw [gap_succ, gap_castSucc, hv]
    cases h : σ (Γ.vert x.1)
    · refine Or.inl (Or.inr (Or.inr (Or.inr ⟨point Γ σ L.mid L.corner x, rfl, ?_⟩)))
      rw [curves_chord]; rfl
    · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨point Γ σ L.mid L.corner (L.chord x), rfl, ?_⟩)))
      rw [curves_chord, L.chord_chord]; rfl

/-- Adjacent gaps of the reflected curves come from adjacent gaps, in this or the other order. -/
theorem exists_areAdjacent_gap {a' b' : (curves σ L hσ).Gap}
    (h : (curves σ L hσ).AreAdjacent a' b') :
    ∃ a b, gap σ L hσ a = a' ∧ gap σ L hσ b = b' ∧ (L.AreAdjacent a b ∨ L.AreAdjacent b a) := by
  rcases h with rfl | ⟨d, t, rfl, rfl⟩ | ⟨d, t, rfl, rfl⟩ | ⟨y, rfl, rfl⟩
  · obtain ⟨a, rfl⟩ := (gap σ L hσ).surjective a'
    exact ⟨a, L.joinGap a, rfl, gap_joinGap σ L hσ a, Or.inl (Or.inl rfl)⟩
  · cases h : σ (Γ.vert d)
    · exact ⟨_, _, (gap_ends_of_false σ L hσ h _ t).2, (gap_ends_of_false σ L hσ h _ t).1,
        Or.inl (Or.inr (Or.inl ⟨d, t, rfl, rfl⟩))⟩
    · have h' : σ (Γ.vert (Γ.rot.symm d)) = true := by rwa [vert_rot_symm]
      refine ⟨⟨d, false, t, 0⟩, ⟨Γ.rot.symm d, true, t, Fin.last _⟩, gap_middle_zero σ L hσ h t, ?_,
        Or.inr (Or.inr (Or.inr (Or.inl ⟨Γ.rot.symm d, t, rfl, ?_⟩)))⟩
      · rw [gap_corner_last σ L hσ h']
        exact gap_ext (Γ.rot.apply_symm_apply d) rfl rfl rfl
      · exact gap_ext (Γ.rot.apply_symm_apply d).symm rfl rfl rfl
  · cases h : σ (Γ.vert d)
    · refine ⟨_, ⟨Γ.rot d, false, t, 0⟩, (gap_ends_of_false σ L hσ h _ t).2, ?_,
        Or.inl (Or.inr (Or.inr (Or.inl ⟨d, t, rfl, rfl⟩)))⟩
      rw [(gap_ends_of_false σ L hσ (d := Γ.rot d) (by rwa [Γ.vert_rot_apply]) _ t).1]
      exact gap_ext (rot_of_false Γ σ h).symm rfl rfl rfl
    · have h' : σ (Γ.vert (Γ.rot.symm d)) = true := by rwa [vert_rot_symm]
      refine ⟨⟨Γ.rot.symm d, true, t, 0⟩, ⟨Γ.rot.symm d, false, t, Fin.last _⟩, ?_, ?_,
        Or.inr (Or.inr (Or.inl ⟨Γ.rot.symm d, t, rfl, rfl⟩))⟩
      · rw [gap_corner_zero σ L hσ h']
        exact gap_ext (Γ.rot.apply_symm_apply d) rfl rfl (by simp [sidePoints])
      · rw [gap_middle_last σ L hσ h']
        exact gap_ext (rot_of_true Γ σ h).symm rfl rfl rfl
  · obtain ⟨x, rfl⟩ := (point Γ σ L.mid L.corner).surjective y
    have hv := L.chord_vert x
    cases h : σ (Γ.vert x.1)
    · refine ⟨_, _, ?_, ?_, Or.inl (Or.inr (Or.inr (Or.inr ⟨x, rfl, rfl⟩)))⟩
      · rw [gap_succ, h]; rfl
      · rw [gap_castSucc, hv, h, curves_chord]; rfl
    · refine ⟨_, _, ?_, ?_, Or.inr (Or.inr (Or.inr (Or.inr ⟨L.chord x, rfl, rfl⟩)))⟩
      · rw [L.chord_chord, gap_castSucc, h]; rfl
      · rw [gap_succ, hv, h, curves_chord]; rfl

/-- The pieces of the two cut surfaces are in bijection. -/
def pieces : Quot L.AreAdjacent ≃ Quot (curves σ L hσ).AreAdjacent where
  toFun := Quot.lift (fun a => Quot.mk _ (gap σ L hσ a)) fun _ _ h =>
    (areAdjacent_gap σ L hσ h).elim Quot.sound fun h' => (Quot.sound h').symm
  invFun := Quot.lift (fun a => Quot.mk _ ((gap σ L hσ).symm a)) fun _ _ h => by
    obtain ⟨a, b, rfl, rfl, h'⟩ := exists_areAdjacent_gap σ L hσ h
    simp only [Equiv.symm_apply_apply]
    exact h'.elim Quot.sound fun h' => (Quot.sound h').symm
  left_inv := Quot.ind fun a => congrArg (Quot.mk _) ((gap σ L hσ).symm_apply_apply a)
  right_inv := Quot.ind fun a => congrArg (Quot.mk _) ((gap σ L hσ).apply_symm_apply a)

/-- A leg has a passage to another leg exactly when it has one for the reflected curves. -/
theorem hasPassage_curves_iff (d : D) : (curves σ L hσ).HasPassage d ↔ L.HasPassage d := by
  have hn : ∀ n x, (curves σ L hσ).next^[n] (point Γ σ L.mid L.corner x) =
      point Γ σ L.mid L.corner (L.next^[n] x) := fun n x =>
    ((Function.Semiconj.iterate_right (fun z => (curves_next σ L hσ z).symm) n).eq x).symm
  have hdart : ∀ y : Γ.SidePoint L.mid L.corner, y.2.1 = false →
      (point Γ σ L.mid L.corner y).1 = y.1 := by
    rintro ⟨e, c, t, i⟩ (rfl : c = false)
    rfl
  have key : ∀ n x, (curves σ L hσ).chord ((curves σ L hσ).next^[n] (point Γ σ L.mid L.corner x)) =
      point Γ σ L.mid L.corner (L.chord (L.next^[n] x)) := fun n x =>
    (congrArg (curves σ L hσ).chord (hn n x)).trans (curves_chord σ L hσ _)
  refine ⟨fun ⟨y, n, hy, hd, hk, he, hne⟩ => ?_, fun ⟨x, n, hx, hd, hk, he, hne⟩ => ?_⟩
  · obtain ⟨x, rfl⟩ := (point Γ σ L.mid L.corner).surjective y
    have he' : (L.chord (L.next^[n] x)).2.1 = false :=
      (congrArg (fun z => z.2.1) (key n x)).symm.trans he
    exact ⟨x, n, hy, (hdart x hy).symm.trans hd,
      fun k h => (congrArg (fun z => z.2.1) (key k x)).symm.trans (hk k h), he',
      fun e => hne ((congrArg Sigma.fst (key n x)).trans ((hdart _ he').trans e))⟩
  · exact ⟨point Γ σ L.mid L.corner x, n, hx, (hdart x hx).trans hd,
      fun k h => (congrArg (fun z => z.2.1) (key k x)).trans (hk k h),
      (congrArg (fun z => z.2.1) (key n x)).trans he,
      fun e => hne (((congrArg Sigma.fst (key n x)).trans (hdart _ he)).symm.trans e)⟩

/-- The curves cellulate a manifold exactly when the reflected curves do. -/
theorem isCellulation_curves_iff :
    (curves σ L hσ).IsCellulation ↔ L.IsCellulation := by
  change (_ ∧ _) ↔ (_ ∧ _)
  rw [forall_congr' (hasPassage_curves_iff σ L hσ), Nat.card_congr (pieces σ L hσ)]

end LatticeConjectures.Reflection
