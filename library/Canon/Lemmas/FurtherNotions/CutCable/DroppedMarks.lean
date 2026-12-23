/-
Marked points with identity tangles may be left out of a cut cable.
-/
import Canon.Lemmas.FurtherNotions.CutCable.CableCross
import Canon.Lemmas.FurtherNotions.CutCable.DropBoxes
import Canon.Lemmas.FurtherNotions.CutCable.Stops

/-!
# Leaving out marked points

A collection of marked points that is part of a larger one gives the same complex, when there are
identity tangles in the boxes at the other marked points.

## Main results

* `FurtherNotions.CutCable.joined_moreBoxes`, `FurtherNotions.CutCable.exists_joined_moreBoxes`: the arcs of
  the two cut cables.
* `FurtherNotions.CutCable.nonempty_iso_markedComplex`: the two complexes.
-/

namespace FurtherNotions.CutCable

open BarNatan BarNatan.ArcDiagram CategoryTheory Diagram Diagram.PD

variable {P : PD} {o : P.Orientation} {k r r' : ℕ} {l : Fin r → ℕ} {l' : Fin r' → ℕ}
  {e : P.Component ≃ Fin k} {n : Fin k → ℕ} (Ω : MarkedPoints o (colourMult e n) l)

/-- The point at which the strand `p` arrives at a stop. -/
def entering : ∀ (x : Stop o (colourMult e n) r) (p : ℕ),
    p < colourMult e n (bandComponent (stopBand Ω.1 x)) →
      ArcEnd (Fin (P.cable (colourMult e n)).numCrossings ⊕ₗ Fin r) (cutSizes (fun _ => 4) l) 0
  | Sum.inl d, p, hp => cutOld l ((ofPD (P.cable (colourMult e n))).pair (start d p hp))
  | Sum.inr j, p, hp => cutBox l (fun _ => 4) 0 j (boxBottom ⟨p, hp.trans_eq (Ω.2.1 j)⟩)

/-- **From stop to stop.** -/
theorem pair_leaving (x : Stop o (colourMult e n) r)
    (p : Fin (colourMult e n (bandComponent (stopBand Ω.1 x)))) :
    ∀ (y) (_ : next Ω.1 x = y) (hp : (p : ℕ) < colourMult e n (bandComponent (stopBand Ω.1 y))),
      ((cutCable e n).1 Ω).pair (leaving Ω ⟨x, p⟩) = entering Ω y p hp
  | Sum.inl _, h, hp => pair_leaving_of_inl Ω h p hp
  | Sum.inr j, h, hp => pair_leaving_of_inr Ω h p (hp.trans_eq (Ω.2.1 j))

/-- Every arc is one that a strand leaves or one inside the cable. -/
theorem arc_cases (x) : (∃ z, x = leaving Ω z) ∨ (∃ z, ((cutCable e n).1 Ω).pair x = leaving Ω z) ∨
    ∃ u, x = cutOld l u ∧ (∀ d p hp, u ≠ start (o := o) (m := colourMult e n) d p hp) ∧
      ∀ d p hp, (ofPD (P.cable (colourMult e n))).pair u ≠
        start (o := o) (m := colourMult e n) d p hp := by
  by_cases hx : ∃ z, x = leaving Ω z
  · exact Or.inl hx
  by_cases hx' : ∃ z, ((cutCable e n).1 Ω).pair x = leaving Ω z
  · exact Or.inr (Or.inl hx')
  have hback : ∀ (y : Stop o (colourMult e n) r) (p : ℕ) (hp), x ≠ entering Ω y p hp := by
    rintro y p hp rfl
    have h : next Ω.1 ((next Ω.1).symm y) = y := Equiv.apply_symm_apply _ _
    have h₁ := stopBand_next Ω.1 ((next Ω.1).symm y)
    rw [h] at h₁
    refine hx' ⟨⟨_, ⟨p, by rwa [← h₁]⟩⟩, ?_⟩
    rw [← pair_leaving Ω _ ⟨p, by rwa [← h₁]⟩ y h hp, ArcDiagram.pair_pair]
  refine Or.inr (Or.inr ?_)
  induction x using cut_cases with
  | old u =>
    refine ⟨u, rfl, ?_, fun d p hp h => hback (Sum.inl d) p hp ?_⟩
    · rintro d p hp rfl
      exact hx ⟨⟨Sum.inl d, ⟨p, hp⟩⟩, rfl⟩
    · exact congrArg (cutOld l) (((ofPD (P.cable (colourMult e n))).pair_pair u).symm.trans
        (congrArg _ h))
  | box j q =>
    exfalso
    rcases boxBottom_or_boxTop q with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · exact hback (Sum.inr j) p (p.isLt.trans_eq (Ω.2.1 j).symm) rfl
    · exact hx ⟨⟨Sum.inr j, Fin.cast (Ω.2.1 j).symm p⟩, rfl⟩

section Fewer

variable {Ω} (Ω' : MarkedPoints o (colourMult e n) l') {f : Fin r' → Fin r} (hf : StrictMono f)
  (hΩ : Ω.1 ∘ f = Ω'.1)

include hΩ in
/-- The boxes that are left have the same sizes. -/
theorem size_comp (j : Fin r') : l' j = l (f j) := by
  rw [← Ω.2.1, ← Ω'.2.1, ← hΩ]
  rfl

include hΩ in
/-- The stops that are left lie on the same bands. -/
theorem stopBand_liftStop (x : Stop o (colourMult e n) r') :
    stopBand Ω.1 (liftStop o _ f x) = stopBand Ω'.1 x := by
  rcases x with d | j
  · rfl
  · exact congrFun hΩ j

/-- Where the strands leave them. -/
theorem moreBoxes_leaving (x : Stop o (colourMult e n) r') (p : ℕ) (hp) (hp') :
    moreBoxes (size_comp Ω' hΩ) (leaving Ω' ⟨x, ⟨p, hp⟩⟩) =
      leaving Ω ⟨liftStop o _ f x, ⟨p, hp'⟩⟩ := by
  rcases x with d | j
  · rfl
  · exact cutBox_congr rfl (congrArg (· + p) (size_comp Ω' hΩ j))

/-- Where the strands arrive at them. -/
theorem moreBoxes_entering (x : Stop o (colourMult e n) r') (p : ℕ) (hp) (hp') :
    moreBoxes (size_comp Ω' hΩ) (entering Ω' x p hp) = entering Ω (liftStop o _ f x) p hp' := by
  rcases x with d | j
  · exact moreBoxes_cutOld (size_comp Ω' hΩ)
      ((ofPD (P.cable (colourMult e n))).pair (start d p hp))
  · refine cutBox_congr rfl ?_
    have := size_comp Ω' hΩ j
    simp [boxBottom, Fin.val_rev, this]

variable (Ω) in
/-- Going straight through a box that is left out. -/
theorem joined_through {D : ArcDiagram (Fin (P.cable (colourMult e n)).numCrossings ⊕ₗ Fin r)
    (cutSizes (fun _ => 4) l) 0} {j : Fin r} (hj : j ∉ Set.range f) (p : ℕ) (hp) :
    Joined f D (entering Ω (Sum.inr j) p hp) (leaving Ω ⟨Sum.inr j, ⟨p, hp⟩⟩) := by
  intro β W _ hW
  refine Eq.trans ?_ (hW j hj (boxTop ⟨p, hp.trans_eq (Ω.2.1 j)⟩))
  rw [rev_boxTop]
  rfl

include hf hΩ in
/-- **The strands that are left** run like those of the larger collection. -/
theorem joined_leaving (x : Stop o (colourMult e n) r') (p : ℕ) (hp) (hp') :
    Joined f ((cutCable e n).1 Ω) (leaving Ω ⟨liftStop o _ f x, ⟨p, hp⟩⟩)
      (entering Ω (liftStop o _ f (next Ω'.1 x)) p hp') := by
  intro β W hW hW'
  let V : Stop o (colourMult e n) r → Option β := fun z =>
    if hz : p < colourMult e n (bandComponent (stopBand Ω.1 z)) then some (W (entering Ω z p hz))
    else none
  have hpos : ∀ z hz, V z = some (W (entering Ω z p hz)) := fun z hz => dif_pos hz
  have hneg : ∀ z, ¬ p < colourMult e n (bandComponent (stopBand Ω.1 z)) → V z = none :=
    fun z hz => dif_neg hz
  have hV : V (next Ω.1 (liftStop o _ f x)) = V (liftStop o _ f (next (Ω.1 ∘ f) x)) := by
    refine apply_next Ω.1 hf V (fun j hj => ?_) x
    have hsize := congrArg (fun t => colourMult e n (bandComponent t))
      (stopBand_next Ω.1 (Sum.inr j))
    by_cases hp : p < colourMult e n (bandComponent (stopBand Ω.1 (Sum.inr j)))
    · have hp₁ : p < colourMult e n (bandComponent (stopBand Ω.1 (next Ω.1 (Sum.inr j)))) :=
        hp.trans_eq hsize.symm
      rw [hpos _ hp₁, hpos _ hp, joined_through Ω hj p hp β W hW hW',
        ← pair_leaving Ω _ ⟨p, hp⟩ _ rfl hp₁, hW]
    · rw [hneg _ hp, hneg _ fun h => hp (h.trans_eq hsize)]
  have hp₁ : p < colourMult e n (bandComponent (stopBand Ω.1 (next Ω.1 (liftStop o _ f x)))) := by
    rwa [stopBand_next]
  rw [hΩ, hpos _ hp₁, hpos _ hp'] at hV
  rw [← hW, pair_leaving Ω _ ⟨p, hp⟩ _ rfl hp₁]
  exact Option.some_inj.1 hV

include hf in
/-- **The arcs that are left** when boxes are taken away. -/
theorem joined_moreBoxes (v) :
    Joined f ((cutCable e n).1 Ω) (moreBoxes (size_comp Ω' hΩ) v)
      (moreBoxes (size_comp Ω' hΩ) (((cutCable e n).1 Ω').pair v)) := by
  have key : ∀ z, Joined f ((cutCable e n).1 Ω) (moreBoxes (size_comp Ω' hΩ) (leaving Ω' z))
      (moreBoxes (size_comp Ω' hΩ) (((cutCable e n).1 Ω').pair (leaving Ω' z))) := by
    rintro ⟨x, p, hp⟩
    have hp₁ : p < colourMult e n (bandComponent (stopBand Ω.1 (liftStop o _ f x))) := by
      rwa [stopBand_liftStop Ω' hΩ]
    have hp₂ : p < colourMult e n (bandComponent (stopBand Ω'.1 (next Ω'.1 x))) := by
      rwa [stopBand_next]
    have hp₃ : p < colourMult e n
        (bandComponent (stopBand Ω.1 (liftStop o _ f (next Ω'.1 x)))) := by
      rwa [stopBand_liftStop Ω' hΩ]
    rw [moreBoxes_leaving Ω' hΩ x p hp hp₁, pair_leaving Ω' x ⟨p, hp⟩ _ rfl hp₂,
      moreBoxes_entering Ω' hΩ _ p hp₂ hp₃]
    exact joined_leaving Ω' hf hΩ x p hp₁ hp₃
  rcases arc_cases Ω' v with ⟨z, rfl⟩ | ⟨z, hz⟩ | ⟨u, rfl, hu, hu'⟩
  · exact key z
  · have := key z
    rw [← hz, ArcDiagram.pair_pair] at this
    exact this.symm
  · rw [pair_cutOld Ω' hu hu', moreBoxes_cutOld, moreBoxes_cutOld, ← pair_cutOld Ω hu hu']
    exact joined_pair f _ _

/-- **No strand is lost**: from each box that is taken away one comes to points that stay. -/
theorem exists_joined_moreBoxes (hn : ∀ i, 0 < n i) {j : Fin r} (hj : j ∉ Set.range f)
    (q : Fin (l j + l j)) :
    ∃ v, Joined f ((cutCable e n).1 Ω) (cutBox l (fun _ => 4) 0 j q)
      (moreBoxes (size_comp Ω' hΩ) v) := by
  have hm : ∀ i, 0 < colourMult e n i := fun i => hn _
  have key : ∀ (N : ℕ) (z : Stop o (colourMult e n) r) (y : Stop o (colourMult e n) r'),
      (travel hm Ω.1)^[N] z = liftStop o _ f y → ∀ p hp,
        ∃ v, Joined f ((cutCable e n).1 Ω) (entering Ω z p hp) (moreBoxes (size_comp Ω' hΩ) v) := by
    have hrange : ∀ (y : Stop o (colourMult e n) r') p hp, ∃ v, Joined f ((cutCable e n).1 Ω)
        (entering Ω (liftStop o _ f y) p hp) (moreBoxes (size_comp Ω' hΩ) v) := fun y p hp => by
      have hp' := hp
      rw [stopBand_liftStop Ω' hΩ] at hp'
      rw [← moreBoxes_entering Ω' hΩ y p hp' hp]
      exact ⟨_, fun _ _ _ _ => rfl⟩
    intro N
    induction N with
    | zero => exact fun z y h p hp => by subst h; exact hrange y p hp
    | succ N ih =>
      rintro (d | j) y h p hp
      · exact hrange (Sum.inl d) p hp
      · by_cases hj : j ∈ Set.range f
        · obtain ⟨j, rfl⟩ := hj
          exact hrange (Sum.inr j) p hp
        · have hp₁ : p < colourMult e n (bandComponent (stopBand Ω.1 (next Ω.1 (Sum.inr j)))) := by
            rwa [stopBand_next]
          have hstep : Joined f ((cutCable e n).1 Ω) (entering Ω (Sum.inr j) p hp)
              (entering Ω (next Ω.1 (Sum.inr j)) p hp₁) := by
            rw [← pair_leaving Ω _ ⟨p, hp⟩ _ rfl hp₁]
            exact (joined_through Ω hj p hp).trans (joined_pair f _ _)
          have hnext : ∀ x, next Ω.1 (Sum.inr j) = x → ∀ hp, ∃ v, Joined f ((cutCable e n).1 Ω)
              (entering Ω x p hp) (moreBoxes (size_comp Ω' hΩ) v) := by
            rw [Function.iterate_succ_apply] at h
            rintro (d | j') hx hp
            · exact hrange (Sum.inl d) p hp
            · rw [travel_of_inr hm Ω.1 hx] at h
              exact ih _ y h p hp
          obtain ⟨v, hv⟩ := hnext _ rfl hp₁
          exact ⟨v, hstep.trans hv⟩
  obtain ⟨j', hj'⟩ := Ω'.2.2 (bandComponent (Ω.1 j))
  obtain ⟨N, hN⟩ := (sameCycle_travel hm Ω.1 (x := Sum.inr j) (y := Sum.inr (f j'))
    (hj'.symm.trans (congrArg bandComponent (congrFun hΩ j').symm))).exists_nat_pow_eq
  rw [← Equiv.Perm.iterate_eq_pow] at hN
  rcases boxBottom_or_boxTop q with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · exact key N _ (Sum.inr j') hN p (p.isLt.trans_eq (Ω.2.1 j).symm)
  · obtain ⟨v, hv⟩ := key N _ (Sum.inr j') hN p (p.isLt.trans_eq (Ω.2.1 j).symm)
    exact ⟨v, (joined_through Ω hj p _).symm.trans hv⟩

include hf hΩ in
/-- **Fewer marked points**: those with identity tangles in their boxes may be left out. -/
theorem nonempty_iso_markedComplex {R : Type} [CommRing R] (hn : ∀ i, 0 < n i)
    (ov : P.Crossing → Bool) (C : ∀ w, BddTangleComplex R w) {S : Finset (Fin r)}
    (hS : ∀ j, j ∈ S ↔ j ∈ Set.range f) :
    Nonempty (markedComplex Ω ov (keptBoxes C l S) ≅ markedComplex Ω' ov fun j => C (l' j)) := by
  refine nonempty_aboveComplexOp_dropBoxes (size_comp Ω' hΩ) hf.injective (isDrawable Ω)
    (isDrawable Ω') (joined_moreBoxes Ω' hf hΩ)
    (fun j hj q => exists_joined_moreBoxes Ω' hΩ hn hj q) rfl _ _ (fun _ => rfl) (fun j => ?_)
    fun j hj => ?_
  · have h : keptBoxes C l S (f j) = C (l (f j)) := if_pos ((hS _).2 ⟨j, rfl⟩)
    change HEq (C (l' j)).1 (keptBoxes C l S (f j)).1
    rw [h, size_comp Ω' hΩ j]
  · exact congrArg Subtype.val (if_neg fun h => hj ((hS j).1 h))

end Fewer

end FurtherNotions.CutCable
