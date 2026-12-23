/-
The saddles outside the hole of a third move, at its small circle.
-/
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.CircleCaps
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.HoleDiscs

/-!
# Saddles away from a circle

A circle of a diagram that no crossing of a saddle touches runs along an annulus of the saddle.  So
do the circles in the hole of a third move at the saddles outside the hole.

## Main results

* `FurtherTheory.exists_apply_saddleSurface`: functions of the points that a saddle keeps.
* `FurtherTheory.hasAnnulusAt_saddleSurface`: the annulus at the small circle of a third move.
-/

noncomputable section

open BarNatan CategoryTheory ClarkMorrisonWalker Diagram Diagram.PD DisorientedSurface Function Sum
  Triangle

namespace FurtherTheory

/-- In a surface of Euler characteristic at least `-1` that connects its ends, two circles that are
alone on their component bound an annulus. -/
theorem _root_.ClarkMorrisonWalker.DisorientedSurface.Connects.hasAnnulusAt
    {S T : DisorientedSmoothing} {Y : DisorientedSurface S T} (hY : Y.Connects)
    (hS : PairCancel.HasPotential S) (hT : PairCancel.HasPotential T) (hd : ∀ r, Y.dots r = 0)
    (hχ : -1 ≤ Y.eulerChar) {c : S.EndCycle} {c' : T.EndCycle}
    (hj : Y.upperComp c' = Y.lowerComp c) (hl : ∀ e, Y.lowerComp e = Y.lowerComp c → e = c)
    (hu : ∀ e, Y.upperComp e = Y.lowerComp c → e = c') : Y.HasAnnulusAt c c' where
  joined := hj
  euler := by
    classical
    let _ : Fintype Y.Component := Fintype.ofFinite _
    have h₁ : ∀ k, Y.componentEuler k ≤ 0 := fun k => by
      obtain ⟨e, he⟩ := hY.lower k
      obtain ⟨e', he'⟩ := hY.upper k
      have h₂ : 1 < Nat.card {c // Y.endComp c = k} := Finite.one_lt_card_iff_nontrivial.2
        ⟨⟨.inl e, he⟩, ⟨.inr e', he'⟩, fun h => Sum.inl_ne_inr (congrArg Subtype.val h)⟩
      have := Y.componentEuler_add_le (k := k)
      omega
    have h₂ : Nat.card {e // Y.endComp e = Y.lowerComp c} = 2 := by
      refine Nat.card_eq_two_iff.2 ⟨⟨inl c, rfl⟩, ⟨inr c', hj⟩,
        fun h => Sum.inl_ne_inr (congrArg Subtype.val h), Set.eq_univ_of_forall ?_⟩
      rintro ⟨e | e, he⟩
      exacts [.inl (Subtype.ext (congrArg inl (hl e he))),
        .inr (Subtype.ext (congrArg inr (hu e he)))]
    obtain ⟨n, hn⟩ := Y.even_componentEuler_add (k := Y.lowerComp c) hS hT
    have h₃ := Y.sum_componentEuler
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Y.lowerComp c))] at h₃
    have h₄ := Finset.sum_nonpos fun k (_ : k ∈ Finset.univ.erase (Y.lowerComp c)) => h₁ k
    have h₅ := h₁ (Y.lowerComp c)
    rw [h₂] at hn
    push_cast at hn
    omega
  dots := dotsOn_eq_zero hd _
  lower := hl
  upper := hu

section Saddle

variable {P : PD} {o : P.Orientation} {s t : P.State}

/-- The seams of a saddle keep a function of the darts that both smoothings keep. -/
theorem apply_pointSeam_saddleMate {β : Type*} {F : P.Dart ⊕ Fin P.loops → β}
    (hs : ∀ x, F (inl (P.smooth s x)) = F (inl x)) (ht : ∀ x, F (inl (P.smooth t x)) = F (inl x))
    (p : TwoPoint P P) :
    Sum.elim F F (pointSeam (P.saddleMate o s t) p) = Sum.elim F F p := by
  have flip : ∀ {u : P.State}, (∀ x, F (inl (P.smooth u x)) = F (inl x)) → ∀ {c},
      ¬ P.IsDisorientedAt o u c → ∀ k b,
        F (inl (P.sideDart o c (!k) b)) = F (inl (P.sideDart o c k b)) :=
    fun {u} hu {c} hc k b => by
      rw [← hu, P.smooth_eq_of_not_isDisorientedAt o _ hc, P.smooth_sideDart, Bool.not_not]
  rcases p with (x | l) | (x | l)
  · by_cases hx : P.IsDisorientedAt o s x.1
    · obtain ⟨k, b, e⟩ := P.exists_sideDart o x
      generalize x.1 = c at e hx
      subst e
      have hx' : P.IsDisorientedAt o s (P.sideDart o c k b).1 := hx
      have hm : P.markSide o s ⟨_, hx'⟩ = ((⟨c, hx⟩, k), b) := by
        obtain ⟨h₁, h₂⟩ := P.out_sideDart o c k b
        simp [markSide, h₁, h₂]
      by_cases hc : P.IsDisorientedAt o t c
      · simp [pointSeam, hx, hm, saddleMate, hc, markPoint, markDart_eq_sideDart]
      · simp [pointSeam, hx, hm, saddleMate, hc, markPoint, markDart_eq_sideDart, flip ht hc]
    · simp [pointSeam, hx]
  · rfl
  · by_cases hx : P.IsDisorientedAt o t x.1
    · obtain ⟨k, b, e⟩ := P.exists_sideDart o x
      generalize x.1 = c at e hx
      subst e
      have hx' : P.IsDisorientedAt o t (P.sideDart o c k b).1 := hx
      have hm : P.markSide o t ⟨_, hx'⟩ = ((⟨c, hx⟩, k), b) := by
        obtain ⟨h₁, h₂⟩ := P.out_sideDart o c k b
        simp [markSide, h₁, h₂]
      by_cases hc : P.IsDisorientedAt o s c
      · simp [pointSeam, hx, hm, saddleMate, hc, markPoint, markDart_eq_sideDart]
      · simp [pointSeam, hx, hm, saddleMate, hc, markPoint, markDart_eq_sideDart, flip hs hc]
    · simp [pointSeam, hx]
  · rfl

/-- **A function of the points that the edges and both smoothings keep is one of the components of a
saddle.** -/
theorem exists_apply_saddleSurface {β : Type*} {F : P.Dart ⊕ Fin P.loops → β}
    (he : ∀ x, F (inl (P.edge x)) = F (inl x))
    (hs : ∀ x, F (inl (P.smooth s x)) = F (inl x)) (ht : ∀ x, F (inl (P.smooth t x)) = F (inl x)) :
    ∃ G : (P.saddleSurface o s t).Component → β, ∀ p,
      G ((P.saddleSurface o s t).endComp (Sum.map (cycleAt P o s) (cycleAt P o t) p)) =
        Sum.elim F F p := by
  have stop : ∀ {u : P.State}, (∀ x, F (inl (P.smooth u x)) = F (inl x)) → ∀ x,
      F (inl x) = F (inl (P.markStop o u x)) := fun hu x => by
    unfold markStop
    split_ifs
    exacts [rfl, (hu x).symm]
  obtain ⟨G, hG⟩ := exists_apply_pointComponent (join := fun p q => ∃ x, p = inl x ∧ q = inr x)
    (P.isSeamPairing_saddleMate o s t) (Sum.elim F F) (by
      rintro p q (rfl | rfl | rfl | ⟨x, rfl, rfl⟩)
      · rcases p with (x | l) | (x | l)
        exacts [(he x).symm, rfl, (he x).symm, rfl]
      · rcases p with (x | l) | (x | l)
        exacts [stop hs x, rfl, stop ht x, rfl]
      · exact (apply_pointSeam_saddleMate hs ht p).symm
      · rfl) (by
      rintro ((x | l) | (x | l))
      exacts [hs x, rfl, ht x, rfl])
  exact ⟨G, fun p => (congrArg G (endComp_cycleAt _ p)).trans (hG p)⟩

end Saddle

section Hole

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) []}
  {L : OrientedTangleDiagram s₀} {T : ∀ j, OrientedTangleDiagram (ss j)}
  {m : ℕ} {J : D.PieceRegion (withActive L T) → Fin m}
  {ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T)}
  {hJ : D.IsRegionGluing (withActive L T) J}
  {v w : Fin (D.composite (withActive L T) J ν hJ).numCrossings → Bool}

/-- **A saddle outside the hole has an annulus at the circle of the inner arcs.** -/
theorem hasAnnulusAt_saddleSurface (hv : IsInnerCircle L (holeState L T v))
    (hw : IsInnerCircle L (holeState L T w)) {c} (hc : v c = false) (ht : update v c true = w)
    {u : Fin L.numCrossings × ZMod 4} (hu : IsInnerDart L u) :
    ((D.composite (withActive L T) J ν hJ).toCode.1.saddleSurface _ v w).HasAnnulusAt
      (holeCycle D T J ν hJ v u) (holeCycle D T J ν hJ w u) := by
  let X := (D.composite (withActive L T) J ν hJ).toCode
  obtain ⟨hY, hχ⟩ := connects_saddleSurface (o := X.2) hc ht
  have hr := fun {s} (hs : IsInnerCircle L (holeState L T s)) {x y} h =>
    propext (isRingDart_of_circleSetoid D T J ν hJ hs.1 (x := x) (y := y) h)
  obtain ⟨G, hG⟩ := exists_apply_saddleSurface (P := X.1) (o := X.2) (s := v) (t := w)
    (F := Sum.elim (IsRingDart D T J ν hJ) fun _ => False)
    (fun x => (hr hv (.rel x (X.1.edge x) (.inl rfl))).symm)
    (fun x => (hr hv (.rel x (X.1.smooth v x) (.inr rfl))).symm)
    fun x => (hr hw (.rel x (X.1.smooth w x) (.inr rfl))).symm
  have key : ∀ p : TwoPoint X.1 X.1, (X.1.saddleSurface X.2 v w).endComp
      (Sum.map (cycleAt X.1 X.2 v) (cycleAt X.1 X.2 w) p) =
        (X.1.saddleSurface X.2 v w).lowerComp (holeCycle D T J ν hJ v u) →
      ∃ u', IsInnerDart L u' ∧ (p = inl (inl (holeDart D T J ν hJ u')) ∨
        p = inr (inl (holeDart D T J ν hJ u'))) := fun p hp => by
    have h := (hG p).symm.trans ((congrArg G hp).trans (hG (inl (inl (holeDart D T J ν hJ u)))))
    rcases p with (x | l) | (x | l)
    · obtain ⟨u', hu', rfl⟩ := h.mpr ⟨u, hu, rfl⟩
      exact ⟨u', hu', .inl rfl⟩
    · exact (h.mpr ⟨u, hu, rfl⟩).elim
    · obtain ⟨u', hu', rfl⟩ := h.mpr ⟨u, hu, rfl⟩
      exact ⟨u', hu', .inr rfl⟩
    · exact (h.mpr ⟨u, hu, rfl⟩).elim
  refine hY.hasAnnulusAt (exists_markPotential _ _ _) (exists_markPotential _ _ _) (fun _ => rfl)
    hχ.ge ?_ (fun e he => ?_) fun e he => ?_
  · refine (endComp_cycleAt _ (inr (inl _))).trans (Eq.trans ?_ (endComp_cycleAt _ (inl _)).symm)
    exact (pointComponent_saddleSurface _).symm
  · obtain ⟨p, rfl⟩ := surjective_cycleAt e
    obtain ⟨u', hu', e | e⟩ := key (inl p) he
    · rw [inl_injective e]
      exact holeCycle_eq hv hu' hu
    · exact absurd e inl_ne_inr
  · obtain ⟨p, rfl⟩ := surjective_cycleAt e
    obtain ⟨u', hu', e | e⟩ := key (inr p) he
    · exact absurd e inr_ne_inl
    · rw [inr_injective e]
      exact holeCycle_eq hw hu' hu

end Hole

end FurtherTheory
