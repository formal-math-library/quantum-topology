/-
The code of a drawn diagram, marked on the link.
-/
import Canon.Diagram.Presents
import Canon.Lemmas.FloerLinks.Picture.CrossingSign
import Canon.LinkPoly.FoamEvaluation.Coded

/-!
# The code of a drawn diagram, marked on the link

If a code is read off a diagram that is drawn on a link, then the darts of the code sit on the
projection of the link, at the strand points of their crossings.  So the code is a diagram of
the link and its darts know the numbers of their components.

## Main results

* `FloerLinks.Picture.isMarking_of_isTracing`: the marking.
-/

open Set Filter Topology GlFoam FoamCat FoamCat.DrawingCode

open Diagram (planeDet SameParam)

open scoped Manifold

noncomputable section

namespace FloerLinks.Picture

/-- Whether a dart of a code lies on the strand from the lower left, the dart `k c` being the
lower left end of the crossing `c`. -/
def dartSide {P : Diagram.PD} (k : P.Crossing → ZMod 4) (d : P.Dart) : Bool :=
  decide (d.2 - k d.1 = 0 ∨ d.2 - k d.1 = 2)

/-- The darts `k c + 2` and `k c + 3` go out when those opposite come in. -/
theorem out_upper {P : Diagram.PD} {o : P.Orientation} {k : P.Crossing → ZMod 4}
    (hin : ∀ c, o.out (c, k c) = false ∧ o.out (c, k c + 1) = false) (c : P.Crossing) :
    o.out (c, k c + 2) = true ∧ o.out (c, k c + 3) = true := by
  have h2 := o.out_opp (c, k c)
  have h3 := o.out_opp (c, k c + 1)
  rw [(hin c).1, Diagram.PD.opp] at h2
  rw [(hin c).2, Diagram.PD.opp] at h3
  exact ⟨h2, by rw [show k c + 3 = k c + 1 + 2 by ring]; exact h3⟩

variable {n : ℕ} {D : DrawnDiagram} {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {comp : Fin D.numEdges → Fin n} {u : Fin D.numEdges → ℝ → ℝ}

/-- A crossing of the projection lies under a double point of the link. -/
theorem isDouble_of_mem_crossings {P : Diagram.PlaneDiagram n} (hP : P.IsProjectionOf L)
    {i : Fin n} {t : ℝ} (h : P i t ∈ P.crossings) : IsDouble L (L i t) := by
  obtain ⟨a, b, s, r, ha, hb, hne⟩ := h
  have hproj : ∀ {j : Fin n} {q : ℝ}, P j q = P i t → planeProj (L j q) = planeProj (L i t) :=
    fun {j q} e => by
      rw [hP.1, hP.1] at e
      have e0 := congrArg (fun v => v 0) e
      have e1 := congrArg (fun v => v 1) e
      simp only [Diagram.vertProj, Matrix.cons_val_zero, Matrix.cons_val_one] at e0 e1
      exact Prod.ext e0 e1
  refine ⟨mem_iUnion.2 ⟨_, _, rfl⟩, ?_⟩
  by_cases h1 : L a s = L i t
  · refine ⟨L b r, mem_iUnion.2 ⟨_, _, rfl⟩, fun h2 => hne ?_, hproj hb⟩
    exact L.injective (h1.trans h2.symm)
  · exact ⟨L a s, mem_iUnion.2 ⟨_, _, rfl⟩, h1, hproj ha⟩

/-- A double point of the link lies over a crossing of the projection. -/
theorem mem_crossings_of_isDouble {P : Diagram.PlaneDiagram n} (hP : P.IsProjectionOf L)
    {i : Fin n} {t : ℝ} (h : IsDouble L (L i t)) : P i t ∈ P.crossings := by
  obtain ⟨-, y, hy, hne, e⟩ := h
  obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hy
  refine ⟨i, j, t, s, rfl, ?_, ?_⟩
  · simp only [planeProj, Prod.mk.injEq] at e
    rw [hP.1, hP.1]
    ext a
    fin_cases a
    · simpa [Diagram.vertProj] using e.1
    · simpa [Diagram.vertProj] using e.2
  · rintro ⟨rfl, z, hz⟩
    refine hne ?_
    rw [show t = s + z * (2 * Real.pi) by linarith]
    exact ((L.periodic i).int_mul z s).symm

/-- **The code of a drawn diagram is marked on the link.** -/
theorem isMarking_of_isTracing (H : IsTracing D L h comp u) {Pl : Diagram.PlaneDiagram n}
    (hP : Pl.IsProjectionOf L) {P : Diagram.PD} {o : P.Orientation}
    (σ : P.Crossing ≃ Fin D.numCrossings) (k : P.Crossing → ZMod 4)
    (hin : ∀ c, o.out (c, k c) = false ∧ o.out (c, k c + 1) = false)
    (hpos : ∀ c, P.isOver (c, k c) = true ↔ D.IsPositive (σ c))
    (hedge : ∀ c c' (l l' : Bool),
      D.ArcTo (bif l then D.leftStrand (σ c) else D.rightStrand (σ c))
          (bif l' then D.leftStrand (σ c') else D.rightStrand (σ c')) →
        P.edge (c, k c + bif l then 2 else 3) = (c', k c' + bif l' then 0 else 1))
    (hloops : P.loops = D.plainComponents.ncard) :
    P.IsMarking o Pl (fun d => comp (D.strand (σ d.1, dartSide k d)))
      (fun d => u (D.strand (σ d.1, dartSide k d)) (H.crossParam (σ d.1, dartSide k d))) := by
  have hflip : ∀ (c : P.Crossing) (i : ZMod 4),
      dartSide k (c, i + 1) = !dartSide k (c, i) := by
    intro c i
    have key : ∀ a b : ZMod 4, decide (a + 1 - b = 0 ∨ a + 1 - b = 2) =
        !decide (a - b = 0 ∨ a - b = 2) := by decide
    exact key i (k c)
  -- the point of the link at a dart
  have hpt : ∀ x : Fin D.numCrossings × Bool, ∀ y : Fin D.numCrossings × Bool, x.1 = y.1 →
      Pl (comp (D.strand x)) (u (D.strand x) (H.crossParam x)) =
        Pl (comp (D.strand y)) (u (D.strand y) (H.crossParam y)) := by
    intro x y hxy
    obtain ⟨p, hp, -⟩ := Placement.exists_crossPoint x.1
    have e : planeProj (H.strandPoint x) = planeProj (H.strandPoint y) :=
      (H.planeProj_strandPoint x hp).trans (H.planeProj_strandPoint y (hxy ▸ hp)).symm
    simp only [IsTracing.strandPoint, planeProj, Prod.mk.injEq] at e
    rw [hP.1, hP.1]
    ext a
    fin_cases a
    · simpa [Diagram.vertProj] using e.1
    · simpa [Diagram.vertProj] using e.2
  have hns : ∀ (c : Fin D.numCrossings) (l : Bool), ¬ SameParam (comp (D.strand (c, l)))
      (comp (D.strand (c, !l))) (u (D.strand (c, l)) (H.crossParam (c, l)))
      (u (D.strand (c, !l)) (H.crossParam (c, !l))) := by
    rintro c l ⟨hc, z, hz⟩
    have e : H.strandPoint (c, l) = H.strandPoint (c, !l) := by
      simp only [IsTracing.strandPoint]
      rw [hc, show u (D.strand (c, l)) (H.crossParam (c, l)) =
        u (D.strand (c, !l)) (H.crossParam (c, !l)) + z * (2 * Real.pi) by linarith]
      exact (L.periodic _).int_mul z _
    simpa using congrArg Prod.snd (H.strandPoint_injective e)
  have hone : ∀ c : P.Crossing, dartSide k (c, 1) = !dartSide k (c, 0) := fun c => by
    rw [← hflip c 0, zero_add]
  refine ⟨fun d => ?_, fun c => ?_, fun c => ?_, fun c => ?_, ?_, fun d hd => ?_, ?_⟩
  · have hside : dartSide k (P.opp d) = dartSide k d := by
      have key : ∀ a b : ZMod 4, decide (a + 2 - b = 0 ∨ a + 2 - b = 2) =
          decide (a - b = 0 ∨ a - b = 2) := by decide
      exact key d.2 (k d.1)
    simp only [hside, show (P.opp d).1 = d.1 from rfl, and_self]
  · simp only [hone]
    exact ⟨hpt _ _ rfl, hns _ _⟩
  · -- over and under
    have hover : ∀ l, (D.strand (σ c, l) = D.overEdge (σ c) ∧
        D.strand (σ c, !l) = D.underEdge (σ c)) → Pl.IsOver (comp (D.strand (σ c, l)))
          (u (D.strand (σ c, l)) (H.crossParam (σ c, l))) := fun l hl =>
      (hP.2 _ _ _ _ (hpt (σ c, l) (σ c, !l) rfl) (hns (σ c) l)).2
        (H.strandPoint_lt (σ c) hl.1 hl.2)
    have hunder : ∀ l, (D.strand (σ c, l) = D.underEdge (σ c) ∧
        D.strand (σ c, !l) = D.overEdge (σ c)) → ¬ Pl.IsOver (comp (D.strand (σ c, l)))
          (u (D.strand (σ c, l)) (H.crossParam (σ c, l))) := fun l hl ho =>
      (lt_asymm ((hP.2 _ _ _ _ (hpt (σ c, l) (σ c, !l) rfl) (hns (σ c) l)).1 ho))
        (H.strandPoint_lt (σ c) hl.2 hl.1)
    have hbit : ∀ (f : ZMod 4 → Bool), (∀ i, f (i + 1) = !f i) → ∀ b,
        (f 1 = true ↔ (f b = true ↔ decide (1 - b = 0 ∨ 1 - b = 2) = true)) := by decide
    simp only [Diagram.PD.oddOver]
    rw [hbit (fun i => P.isOver (c, i)) (P.isOver_rot c) (k c), hpos c]
    show (D.IsPositive (σ c) ↔ dartSide k (c, 1) = true) ↔ _
    rcases D.strands (σ c) with ⟨hp, hl, hr⟩ | ⟨hp, hl, hr⟩ <;>
      cases hs : dartSide k (c, 1) <;>
      simp only [hp, Bool.false_eq_true, iff_false, not_true_eq_false, iff_true,
        true_iff, false_iff]
    · exact hunder false ⟨by simp [DrawnDiagram.strand, hr], by simp [DrawnDiagram.strand, hl]⟩
    · exact hover true ⟨by simp [DrawnDiagram.strand, hl], by simp [DrawnDiagram.strand, hr]⟩
    · exact hover false ⟨by simp [DrawnDiagram.strand, hr], by simp [DrawnDiagram.strand, hl]⟩
    · exact hunder true ⟨by simp [DrawnDiagram.strand, hl], by simp [DrawnDiagram.strand, hr]⟩
  · -- signs
    simp only [hone]
    rw [← det2_pos_iff_planeDet H hP (σ c) (dartSide k (c, 0))]
    obtain ⟨hi0, hi1⟩ := hin c
    obtain ⟨ho2, ho3⟩ := out_upper hin c
    have hbit : ∀ (g : ZMod 4 → Bool) (b : ZMod 4), g b = false → g (b + 1) = false →
        g (b + 2) = true → g (b + 3) = true →
        (g 0 = g 1 ↔ decide (0 - b = 0 ∨ 0 - b = 2) = true) := by decide
    rw [hbit (fun i => o.out (c, i)) (k c) hi0 hi1 ho2 ho3]
    show dartSide k (c, 0) = true ↔ _
    have hdet : 0 < det2 (D.head (D.leftStrand (σ c)) - D.tail (D.leftStrand (σ c)))
        (D.head (D.rightStrand (σ c)) - D.tail (D.rightStrand (σ c))) := by
      have hne := (D.crosses (σ c)).1
      rcases D.strands (σ c) with ⟨hp, hl, hr⟩ | ⟨hp, hl, hr⟩
      · rw [hl, hr]
        exact hp
      · rw [hl, hr]
        have h0 := lt_of_le_of_ne (not_lt.1 hp) hne
        simp only [det2] at h0 ⊢
        linarith
    cases dartSide k (c, 0) <;>
      simp only [DrawnDiagram.strand, Bool.not_true, Bool.not_false, cond_true, cond_false,
        Bool.false_eq_true, false_iff, true_iff, not_lt]
    · simp only [det2] at hdet ⊢
      linarith
    · exact hdet
  · -- the crossings
    refine ⟨fun c _ => mem_crossings_of_isDouble hP (H.isDouble_strandPoint _),
      fun c _ c' _ e => σ.injective ?_, ?_⟩
    · obtain ⟨p, hp, -⟩ := Placement.exists_crossPoint (σ c)
      obtain ⟨q, hq, -⟩ := Placement.exists_crossPoint (σ c')
      have e' : planeProj (H.strandPoint (σ c, dartSide k (c, 0))) =
          planeProj (H.strandPoint (σ c', dartSide k (c', 0))) := by
        simp only [hP.1] at e
        have e0 := congrArg (fun v => v 0) e
        have e1 := congrArg (fun v => v 1) e
        simp only [Diagram.vertProj, Matrix.cons_val_zero, Matrix.cons_val_one] at e0 e1
        exact Prod.ext e0 e1
      rw [H.planeProj_strandPoint _ hp, H.planeProj_strandPoint _ hq] at e'
      exact Placement.crossPoint_injective hp ((h.injective e') ▸ hq)
    · rintro x hx
      obtain ⟨a, b, s, r, ha, hb, hne⟩ := hx
      have hd := isDouble_of_mem_crossings hP (i := a) (t := s) ⟨a, b, s, r, rfl,
        hb.trans ha.symm, hne⟩
      obtain ⟨⟨c₀, l⟩, hx⟩ := H.exists_eq_strandPoint hd
      refine ⟨σ.symm c₀, mem_univ _, ?_⟩
      simp only [Equiv.apply_symm_apply]
      refine (hpt (c₀, dartSide k (σ.symm c₀, 0)) (c₀, l) rfl).trans ?_
      rw [← ha, hP.1, hP.1]
      exact congrArg Diagram.vertProj hx
  · -- the next crossing
    obtain ⟨c, i⟩ := d
    obtain ⟨hi0, hi1⟩ := hin c
    have hup : i = k c + 2 ∨ i = k c + 3 := by
      have key : ∀ (g : ZMod 4 → Bool) (b a : ZMod 4), g b = false → g (b + 1) = false →
          g a = true → a = b + 2 ∨ a = b + 3 := by decide
      exact key (fun j => o.out (c, j)) (k c) i hi0 hi1 hd
    obtain ⟨l, hl, hi⟩ : ∃ l : Bool, dartSide k (c, i) = l ∧
        i = k c + bif l then 2 else 3 := by
      rcases hup with rfl | rfl
      · exact ⟨true, by simp [dartSide], rfl⟩
      · refine ⟨false, ?_, rfl⟩
        simp only [dartSide, add_sub_cancel_left]
        decide
    obtain ⟨y, hy⟩ : ∃ y, D.arcEnd (σ c, l) = y := ⟨_, rfl⟩
    have hto : P.edge (c, i) = (σ.symm y.1, k (σ.symm y.1) + bif y.2 then 0 else 1) := by
      rw [hi]
      refine hedge c (σ.symm y.1) l y.2 ?_
      rw [Equiv.apply_symm_apply]
      exact (D.arcTo_iff (σ c, l) (D.strand y)).2 (by rw [hy])
    have hy' : dartSide k (P.edge (c, i)) = y.2 := by
      rw [hto]
      cases y.2 <;> simp [dartSide]
      decide
    obtain ⟨j, t, T, hT, hjt, hend, -, hno⟩ := H.isNextDouble_arcEnd (σ c, l)
    obtain ⟨hj, z, hz⟩ := L.injective hjt
    have hshift : ∀ r : ℝ, L (comp (D.strand (σ c, l)))
        (u (D.strand (σ c, l)) (H.crossParam (σ c, l)) + r) = L j (t + r) := fun r => by
      rw [hj, show t + r = u (D.strand (σ c, l)) (H.crossParam (σ c, l)) + r + z * (2 * Real.pi) by
        linarith]
      exact ((L.periodic _).int_mul z _).symm
    refine ⟨T, hT, ?_, fun θ hθ hx => ?_⟩
    · have hy1 : σ (P.edge (c, i)).1 = y.1 := by rw [hto, Equiv.apply_symm_apply]
      simp only [hl, hy', hy1]
      rw [← hshift, hy] at hend
      exact L.injective hend.symm
    · simp only [hl] at hx
      refine hno (t + θ) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩ ?_
      rw [← hshift]
      exact isDouble_of_mem_crossings hP hx
  · -- the components without crossings
    obtain ⟨e⟩ := H.nonempty_plainLoop_equiv
    rw [hloops, ← Nat.card_coe_set_eq]
    refine (Nat.card_congr e).trans (Nat.card_congr (Equiv.subtypeEquivRight fun i => ?_))
    exact forall_congr' fun t => not_congr
      ⟨mem_crossings_of_isDouble hP, isDouble_of_mem_crossings hP⟩

end FloerLinks.Picture
