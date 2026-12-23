/-
The component of a surface on a circle of smoothed arcs inside the hole of an interaction.
-/
import Canon.Lemmas.BarNatan.SubstAssoc
import Canon.Lemmas.ClarkMorrisonWalker.LiesOn
import Canon.Lemmas.ClarkMorrisonWalker.MoveThreeNormal
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.ComponentEuler
import Canon.Lemmas.ClarkMorrisonWalker.AloneCircle

/-!
# A circle in the hole bounds a disc

Of a surface given by seams and joins, a circle without marks that is joined to nothing bounds a
disc, and so does a circle with one seam from its source to its sink whose intervals are joined to
nothing.  In an interaction the joins do not reach the arcs that stay inside the hole, and in a
third move a circle in the hole is made of such arcs and has at most one seam.

## Main results

* `ClarkMorrisonWalker.DisorientedSurface.hasDiscOnCircle_ofJoins_circle`
* `ClarkMorrisonWalker.DisorientedSurface.hasDiscOnCircle_ofJoins_left`,
  `ClarkMorrisonWalker.DisorientedSurface.hasDiscOnCircle_ofJoins_right`
* `ClarkMorrisonWalker.isDiscSurface_of_circle`,
  `ClarkMorrisonWalker.Triangle.isSimpleRing_moveSide`
-/

open Function Sum

namespace ClarkMorrisonWalker

namespace DisorientedSurface

variable {S T : DisorientedSmoothing} {mate : EndMark S T → EndMark S T}
  (h : IsSeamPairing mate) {join : Piece S ⊕ Piece T → Piece S ⊕ Piece T → Prop}

omit h in
/-- The component at a piece of the lower end. -/
theorem lowerPoint_piece (Y : DisorientedSurface S T) (p : Piece S) :
    Y.lowerPoint (p.map id (inl ·.1)) = Y.compOf (Y.regionOf (endPiece Y.seamOf (inl p))) := by
  rcases p with c | x
  exacts [rfl, (Y.compOf_side _ _).symm]

omit h in
/-- The component at a piece of the upper end. -/
theorem upperPoint_piece (Y : DisorientedSurface S T) (p : Piece T) :
    Y.upperPoint (p.map id (inl ·.1)) = Y.compOf (Y.regionOf (endPiece Y.seamOf (inr p))) := by
  rcases p with c | x
  exacts [rfl, (Y.compOf_side _ _).symm]

omit h in
/-- A component of Euler characteristic one with a circle of an end on it is a disc on that
circle. -/
theorem hasDiscOnCircle_of_componentEuler {Y : DisorientedSurface S T}
    {c : S.EndCycle ⊕ T.EndCycle} (hc : Y.componentEuler (Y.endComp c) = 1) :
    HasDiscOnCircle Y := by
  refine ⟨_, hc, c, rfl, fun c' hc' => ?_⟩
  have hle := Y.componentEuler_add_le (k := Y.endComp c)
  have : Subsingleton {c' // Y.endComp c' = Y.endComp c} :=
    Finite.card_le_one_iff_subsingleton.1 (by omega)
  exact congrArg Subtype.val (Subsingleton.elim (⟨c', hc'⟩ : {c' // Y.endComp c' = Y.endComp c})
    ⟨c, rfl⟩)

/-- A circle without marks that no step leaves bounds a disc. -/
theorem hasDiscOnCircle_ofJoins_circle (c : S.Circle ⊕ T.Circle)
    (hc : ∀ a b, join a b →
      a ≠ Sum.map inl inl c ∧ b ≠ Sum.map inl inl c) :
    HasDiscOnCircle (ofJoins h join) :=
  hasDiscOnCircle_of_componentEuler (componentEuler_ofJoins_circle h c hc)

/-- A seam whose two sides are each left by no step bounds, with them, a disc on the circle through
its ends. -/
theorem hasDiscOnCircle_of_alone_sides (z : PairingSeam S T)
    (hz : ∀ b p q, JoinStep h.seamOf join p q →
      (p = inr (inr (z, b)) ↔ q = inr (inr (z, b)))) :
    HasDiscOnCircle (ofJoins h join) := by
  let ρ : Bool → (ofJoins h join).Region := fun b => (ofJoins h join).regionOf (inr (inr (z, b)))
  have hρ : ∀ p b, (ofJoins h join).regionOf p = ρ b ↔ p = inr (inr (z, b)) :=
    fun p b => regionOf_eq_iff_of_alone h (hz b) p
  have hside : ∀ z' b, ((ofJoins h join).regionOf (inr (inr (z', b))) = ρ true ∨
      (ofJoins h join).regionOf (inr (inr (z', b))) = ρ false) ↔ z' = z := fun z' b => by
    rw [hρ, hρ]
    refine ⟨fun e => e.elim (fun e => congrArg Prod.fst (inr_injective (inr_injective e)))
      fun e => congrArg Prod.fst (inr_injective (inr_injective e)), ?_⟩
    rintro rfl
    cases b
    exacts [.inr rfl, .inl rfl]
  have hK : ∀ r, (ofJoins h join).compOf r = (ofJoins h join).seamComp z ↔
      r = ρ true ∨ r = ρ false := by
    refine fun r => ⟨fun hr => ?_, ?_⟩
    · have key : ∀ u v, Relation.EqvGen (ofJoins h join).Adjacent u v →
          ((u = ρ true ∨ u = ρ false) ↔ (v = ρ true ∨ v = ρ false)) := by
        intro u v huv
        induction huv with
        | rel u v huv =>
          obtain ⟨z', rfl, rfl⟩ := huv
          exact (hside z' true).trans (hside z' false).symm
        | refl u => rfl
        | symm u v _ ih => exact ih.symm
        | trans u v w _ _ ih ih' => exact ih.trans ih'
      exact (key _ _ (Quot.eqvGen_exact hr)).2 (.inl rfl)
    · rintro (rfl | rfl)
      exacts [rfl, (ofJoins h join).compOf_side z false]
  have hseam : ∀ m, (ofJoins h join).seamComp ((ofJoins h join).seamOf m) =
      (ofJoins h join).seamComp z ↔ h.seamOf m = z := fun m => (hK _).trans (hside _ true)
  have hz₁ : h.seamOf z.1 = z := (h.seamOf_eq_iff _ _).2 (.inl rfl)
  have hχ : (ofJoins h join).componentEuler ((ofJoins h join).seamComp z) = 1 := by
    let _ : Unique {m : EndMark S T // m.isEntry = true ∧ (ofJoins h join).seamComp
        ((ofJoins h join).seamOf m) = (ofJoins h join).seamComp z} :=
      ⟨⟨⟨z.1, z.2, (hseam _).2 hz₁⟩⟩, fun x => Subtype.ext
        (((h.seamOf_eq_iff _ _).1 ((hseam _).1 x.2.2)).resolve_right fun e => by
          have := x.2.1
          rw [e, h.2, z.2] at this
          exact Bool.false_ne_true this)⟩
    have hne : ρ true ≠ ρ false := fun e =>
      Bool.noConfusion (congrArg Prod.snd (inr_injective (inr_injective ((hρ _ _).1 e))))
    have hset : (∑ᶠ (r) (_ : (ofJoins h join).compOf r = (ofJoins h join).seamComp z),
        (ofJoins h join).euler r) =
          ∑ᶠ r ∈ ({ρ true, ρ false} : Set (ofJoins h join).Region), (ofJoins h join).euler r :=
      finsum_congr fun r => finsum_congr_Prop (propext (hK r)) fun _ => rfl
    rw [componentEuler, Nat.card_unique,
      finsum_subtype_eq_finsum_cond (f := (ofJoins h join).euler), hset, finsum_mem_pair hne,
      show (ofJoins h join).euler (ρ true) = 1 from euler_of_alone h (hz true),
      show (ofJoins h join).euler (ρ false) = 1 from euler_of_alone h (hz false)]
    rfl
  refine hasDiscOnCircle_of_componentEuler
    (c := Sum.map (fun m => Quot.mk _ (inr m)) (fun m => Quot.mk _ (inr m)) z.1) ?_
  have hc : (ofJoins h join).endComp (Sum.map (fun m => Quot.mk _ (inr m))
      (fun m => Quot.mk _ (inr m)) z.1) = (ofJoins h join).seamComp z := by
    refine Eq.trans ?_ (congrArg (ofJoins h join).seamComp hz₁)
    rcases z.1 with m | m <;> rfl
  rw [hc, hχ]

/-- A circle of the first end with one seam from its source to its sink bounds a disc if no join
touches its intervals. -/
theorem hasDiscOnCircle_ofJoins_left (s : S.Source) (t : S.Sink)
    (hmate : mate (inl (inr t)) = inl (inl s)) (hint : ∀ b, S.interval (s, b) = (t, b))
    (hjoin : ∀ a a', join a a' → ∀ b, a ≠ inl (inr (s, b)) ∧ a' ≠ inl (inr (s, b))) :
    HasDiscOnCircle (ofJoins h join) := by
  let z : PairingSeam S T := ⟨inl (inr t), rfl⟩
  refine hasDiscOnCircle_of_alone_sides h z ?_
  have hseam : ∀ m, h.seamOf m = z ↔ m = inl (inr t) ∨ m = inl (inl s) := fun m => by
    rw [h.seamOf_eq_iff, hmate]
  have hsrc : ∀ m b b', sidePiece h.seamOf m b = inr (inr (z, b')) ↔
      (m = inl (inr t) ∨ m = inl (inl s)) ∧ b = b' := fun m b b' =>
    ⟨fun e => ⟨(hseam m).1 (congrArg Prod.fst (inr_injective (inr_injective e))),
      congrArg Prod.snd (inr_injective (inr_injective e))⟩, fun ⟨e, e'⟩ => by
      subst e'; exact congrArg (fun u => inr (inr (u, b))) ((hseam m).2 e)⟩
  have hend : ∀ a b, endPiece h.seamOf a = inr (inr (z, b)) → a = inl (inr (s, b)) := by
    rintro ((c | x) | (c | x)) b e
    · exact absurd e inl_ne_inr
    · obtain ⟨e', rfl⟩ := (hsrc _ _ _).1 e
      obtain rfl : x.1 = s := inl_injective (inl_injective (e'.resolve_left fun e =>
        inl_ne_inr (inl_injective e)))
      rfl
    · exact absurd (inr_injective e) inl_ne_inr
    · exact (((hsrc _ _ _).1 e).1.elim (fun e => inr_ne_inl e) fun e => inr_ne_inl e).elim
  rintro b p q (hs | ⟨a, a', ha, rfl, rfl⟩)
  · rcases hs with ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩
    · rw [hsrc, hsrc]
      refine ⟨fun ⟨e, e'⟩ => ?_, fun ⟨e, e'⟩ => ?_⟩
      · have hx : x = (s, b) := Prod.ext (inl_injective (inl_injective
          (e.resolve_left fun e => inl_ne_inr (inl_injective e)))) e'
        rw [hx, hint]
        exact ⟨.inl rfl, rfl⟩
      · have hx : S.interval x = S.interval (s, b) := (hint b).symm ▸ Prod.ext
          (inr_injective (inl_injective (e.resolve_right fun e => inr_ne_inl (inl_injective e)))) e'
        rw [S.interval.injective hx]
        exact ⟨.inr rfl, rfl⟩
    · rw [hsrc, hsrc]
      simp
  · exact ⟨fun e => absurd (hend a b e) (hjoin a a' ha b).1,
      fun e => absurd (hend a' b e) (hjoin a a' ha b).2⟩

/-- A circle of the second end with one seam from its source to its sink bounds a disc if no join
touches its intervals. -/
theorem hasDiscOnCircle_ofJoins_right (s : T.Source) (t : T.Sink)
    (hmate : mate (inr (inl s)) = inr (inr t)) (hint : ∀ b, T.interval (s, b) = (t, b))
    (hjoin : ∀ a a', join a a' → ∀ b, a ≠ inr (inr (s, b)) ∧ a' ≠ inr (inr (s, b))) :
    HasDiscOnCircle (ofJoins h join) := by
  let z : PairingSeam S T := ⟨inr (inl s), rfl⟩
  refine hasDiscOnCircle_of_alone_sides h z ?_
  have hseam : ∀ m, h.seamOf m = z ↔ m = inr (inl s) ∨ m = inr (inr t) := fun m => by
    rw [h.seamOf_eq_iff, hmate]
  have hsrc : ∀ m b b', sidePiece h.seamOf m b = inr (inr (z, b')) ↔
      (m = inr (inl s) ∨ m = inr (inr t)) ∧ b = b' := fun m b b' =>
    ⟨fun e => ⟨(hseam m).1 (congrArg Prod.fst (inr_injective (inr_injective e))),
      congrArg Prod.snd (inr_injective (inr_injective e))⟩, fun ⟨e, e'⟩ => by
      subst e'; exact congrArg (fun u => inr (inr (u, b))) ((hseam m).2 e)⟩
  have hend : ∀ a b, endPiece h.seamOf a = inr (inr (z, b)) → a = inr (inr (s, b)) := by
    rintro ((c | x) | (c | x)) b e
    · exact absurd e inl_ne_inr
    · exact (((hsrc _ _ _).1 e).1.elim (fun e => inl_ne_inr e) fun e => inl_ne_inr e).elim
    · exact absurd (inr_injective e) inl_ne_inr
    · obtain ⟨e', rfl⟩ := (hsrc _ _ _).1 e
      obtain rfl : x.1 = s := inl_injective (inr_injective (e'.resolve_right fun e =>
        inl_ne_inr (inr_injective e)))
      rfl
  rintro b p q (hs | ⟨a, a', ha, rfl, rfl⟩)
  · rcases hs with ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩
    · rw [hsrc, hsrc]
      simp
    · rw [hsrc, hsrc]
      refine ⟨fun ⟨e, e'⟩ => ?_, fun ⟨e, e'⟩ => ?_⟩
      · have hx : x = (s, b) := Prod.ext (inl_injective (inr_injective
          (e.resolve_right fun e => inl_ne_inr (inr_injective e)))) e'
        rw [hx, hint]
        exact ⟨.inr rfl, rfl⟩
      · have hx : T.interval x = T.interval (s, b) := (hint b).symm ▸ Prod.ext
          (inr_injective (inr_injective (e.resolve_left fun e => inr_ne_inl (inr_injective e)))) e'
        rw [T.interval.injective hx]
        exact ⟨.inl rfl, rfl⟩
  · exact ⟨fun e => absurd (hend a b e) (hjoin a a' ha b).1,
      fun e => absurd (hend a' b e) (hjoin a a' ha b).2⟩

end DisorientedSurface

open BarNatan

section Hole

variable {k : List Bool} (L : OrientedTangleDiagram k)

/-- The arc at the dart stays inside the disk: it leads to a dart. -/
def IsInnerDart (u : Fin L.numCrossings × ZMod 4) : Prop :=
  (L.arcs.pair (inr ⟨u.1, u.2⟩)).isRight = true

instance : DecidablePred (IsInnerDart L) := fun _ => inferInstanceAs (Decidable (_ = _))

/-- The dart at the other end of an inner arc. -/
def innerMate (u : Fin L.numCrossings × ZMod 4) : Fin L.numCrossings × ZMod 4 :=
  Sum.elim (fun _ => u) (fun y => (y.1, y.2)) (L.arcs.pair (inr ⟨u.1, u.2⟩))

/-- The other dart of an arc of the smoothing of a crossing. -/
def smoothMate (v : L.State) (u : Fin L.numCrossings × ZMod 4) : Fin L.numCrossings × ZMod 4 :=
  (u.1, (crossingSmoothing (L.oddOver u.1) (v u.1)).pair u.2)

/-- An inner arc leads to the dart at its other end. -/
theorem pair_innerMate {u : Fin L.numCrossings × ZMod 4} (hu : IsInnerDart L u) :
    L.arcs.pair (inr ⟨u.1, u.2⟩) = inr ⟨(innerMate L u).1, (innerMate L u).2⟩ := by
  obtain ⟨y, hy⟩ := isRight_iff.1 hu
  simp only [innerMate, hy, Sum.elim_inr]

/-- The other end of an inner arc is on an inner arc. -/
theorem isInnerDart_innerMate {u : Fin L.numCrossings × ZMod 4} (hu : IsInnerDart L u) :
    IsInnerDart L (innerMate L u) := by
  unfold IsInnerDart
  rw [← pair_innerMate L hu, L.arcs.pair_pair]
  rfl

/-- The dart at which one arrives from a dart by `k + 1` inner arcs. -/
def ringEnd (v : L.State) (u : Fin L.numCrossings × ZMod 4) (k : ℕ) :
    Fin L.numCrossings × ZMod 4 :=
  innerMate L ((smoothMate L v ∘ innerMate L)^[k] u)

/-- The smoothed picture has one circle of inner arcs, with no mark or with one source, at `c₁`,
and one sink, at `c₂`, and each side of the source leads to the same side of the sink. -/
def IsSimpleRing (v : L.State) : Prop :=
  (∀ u, IsInnerDart L u → IsInnerDart L (smoothMate L v u)) ∧ (∃ u, IsInnerDart L u) ∧
    ((∀ u, IsInnerDart L u → ¬IsDisorientedIn L v u.1) ∨
      ∃ c₁ c₂, IsDisorientedIn L v c₁ ∧ IsDisorientedIn L v c₂ ∧
        (∀ u, IsInnerDart L u → IsDisorientedIn L v u.1 →
          (u.1, L.start (inr ⟨u.1, u.2⟩)) = (c₁, true) ∨
            (u.1, L.start (inr ⟨u.1, u.2⟩)) = (c₂, false)) ∧
        ∀ b, ∃ u, IsInnerDart L u ∧ u.1 = c₁ ∧ L.start (inr ⟨u.1, u.2⟩) = true ∧
          L.start (inr ⟨u.1, (u.2 + 1 : ZMod 4)⟩) = b ∧ ∃ k : Fin 3,
            (ringEnd L v u k).1 = c₂ ∧
              L.start (inr ⟨(ringEnd L v u k).1, (ringEnd L v u k).2⟩) = false ∧
              L.start (inr ⟨(ringEnd L v u k).1, ((ringEnd L v u k).2 + 1 : ZMod 4)⟩) = b ∧
              ∀ j < k, ¬IsDisorientedIn L v (ringEnd L v u j).1)

set_option synthInstance.maxSize 1024 in
instance instDecidableIsSimpleRing (v : L.State) : Decidable (IsSimpleRing L v) := by
  unfold IsSimpleRing IsDisorientedIn
  infer_instance

variable {L} in
/-- Which strands are over matters to a ring only through which smoothings are chosen. -/
theorem IsSimpleRing.of_oddOver {w : L.State} (hw : IsSimpleRing L w)
    {o v : Fin L.numCrossings → Bool} (hv : ∀ c, (v c == o c) = (w c == L.oddOver c)) :
    IsSimpleRing { L with oddOver := o } v := by
  have hm : smoothMate { L with oddOver := o } v = smoothMate L w := funext fun u => by
    simp only [smoothMate, crossingSmoothing_eq_true (o _), crossingSmoothing_eq_true (L.oddOver _),
      hv]
  have key : ∀ x o y o' d : Bool, (x == o) = (y == o') →
      (x = decide ((if (d != o) = true then (1 : ℤ) else -1) = 1) ↔
        y = decide ((if (d != o') = true then (1 : ℤ) else -1) = 1)) := by decide
  have hd : IsDisorientedIn { L with oddOver := o } v = IsDisorientedIn L w :=
    funext fun c => propext (key _ _ _ _ _ (hv c))
  unfold IsSimpleRing ringEnd at hw ⊢
  rw [hm, hd]
  exact hw

end Hole

/-- The only mark of the other kind joined to a mark along the strands is at the far side. -/
theorem farSide_markSide {P : Diagram.PD} {o : P.Orientation} {s : P.State}
    {x y : {x : P.Dart // P.IsDisorientedAt o s x.1}}
    (h : Relation.EqvGen (P.StrandStep o s) x.1 y.1)
    (hne : (P.markSide o s x).1.2 ≠ (P.markSide o s y).1.2) :
    P.farSide o s (P.markSide o s x) = P.markSide o s y := by
  rcases PathEnd.eq_or_eq_otherEnd P.edge_edge (P.markStop_involutive o s)
    (fun _ h => if_pos h) (P.isDisorientedAt_markStop o s) h with rfl | rfl
  · exact absurd rfl hne
  · rw [Diagram.PD.farSide, P.markDart_markSide]
    rfl

section Composite

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
  {L : OrientedTangleDiagram s₀} (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
  (hJ : D.IsRegionGluing (withActive L T) J)
  {a : Fin (D.composite (withActive L T) J ν hJ).numCrossings → Bool}

/-- A dart in the hole as a dart of the composite. -/
abbrev holeDart (u : Fin L.numCrossings × ZMod 4) :
    (D.composite (withActive L T) J ν hJ).toCode.1.Dart :=
  ((holeCrossing L T).symm (inl u.1), u.2)

/-- Neither a strand through a marked point of `D` nor a point outside the hole. -/
def AvoidsOutside (q : CodePoint (D.composite (withActive L T) J ν hJ).toCode) : Prop :=
  (∀ z, ¬IsAtMarkedPoint D T J ν hJ q z) ∧ ∀ x, outsidePoint D T J ν hJ x ≠ q

/-- A crossing in the hole is one of the first diagram. -/
theorem symm_holeCrossing_inl (c : Fin L.numCrossings) :
    finSigmaFinEquiv.symm ((holeCrossing L T).symm (inl c)) =
      (⟨0, c⟩ : Σ i, Fin (withActive L T i).numCrossings) :=
  Equiv.symm_apply_apply _ _

/-- The dart of the composite has the direction of the dart in the hole. -/
theorem out_holeDart (u : Fin L.numCrossings × ZMod 4) :
    (D.composite (withActive L T) J ν hJ).toCode.2.out (holeDart D T J ν hJ u) =
      L.start (inr ⟨u.1, u.2⟩) :=
  congrArg (fun y : Σ i, Fin (withActive L T i).numCrossings =>
    (withActive L T y.1).start (inr ⟨y.2, u.2⟩)) (symm_holeCrossing_inl T u.1)

/-- The composite keeps the over strands in the hole. -/
theorem oddOver_holeCrossing (c : Fin L.numCrossings) :
    (D.composite (withActive L T) J ν hJ).oddOver ((holeCrossing L T).symm (inl c)) =
      L.oddOver c :=
  congrArg (fun y : Σ i, Fin (withActive L T i).numCrossings =>
    (withActive L T y.1).oddOver y.2) (symm_holeCrossing_inl T c)

/-- A dart in the hole as a marked point of the pieces. -/
abbrev holeSubstEnd (u : Fin L.numCrossings × ZMod 4) :
    ArcDiagram.SubstEnd (Fin (d + 1)) (fun j => (withActiveString s₀ ss j).length) 0
      (fun i => Fin (withActive L T i).numCrossings) (fun _ _ => 4) :=
  inr ⟨0, inr ⟨u.1, u.2⟩⟩

/-- The arc of the pieces at an inner dart. -/
theorem substArc_holeSubstEnd {u : Fin L.numCrossings × ZMod 4} (hu : IsInnerDart L u) :
    ArcDiagram.substArc D.toPlanarArcCode.toArcDiagram (fun i => (withActive L T i).arcs)
        (holeSubstEnd T u) = holeSubstEnd T (innerMate L u) := by
  refine congrArg (fun y => (inr ⟨0, y⟩ : ArcDiagram.SubstEnd (Fin (d + 1))
    (fun j => (withActiveString s₀ ss j).length) 0 (fun i => Fin (withActive L T i).numCrossings)
    (fun _ _ => 4))) ?_
  exact pair_innerMate L hu

/-- An inner arc is an arc of the composite. -/
theorem edge_holeDart {u : Fin L.numCrossings × ZMod 4} (hu : IsInnerDart L u) :
    (D.composite (withActive L T) J ν hJ).toCode.1.edge (holeDart D T J ν hJ u) =
      holeDart D T J ν hJ (innerMate L u) := by
  let x₀ : Fin L.numCrossings × ZMod 4 →
      ArcEnd (Σ i, Fin (withActive L T i).numCrossings) (fun _ => 4) 0 :=
    fun w => inr ⟨⟨0, w.1⟩, w.2⟩
  have e : ArcDiagram.substIncl
      ((D.toPlanarArcCode.toArcDiagram.subst fun i => (withActive L T i).arcs).pair (x₀ u)) =
        holeSubstEnd T (innerMate L u) := by
    rw [ArcDiagram.substIncl_subst_pair]
    have ha := substArc_holeSubstEnd D T hu
    refine (through_eq_of_apply_eq ?_).trans ha
    show ArcDiagram.substSeam (ArcDiagram.substArc _ _ (holeSubstEnd T u)) = _
    rw [ha]
    exact ha.symm
  have e' : (D.toPlanarArcCode.toArcDiagram.subst fun i => (withActive L T i).arcs).pair (x₀ u) =
      x₀ (innerMate L u) := by
    have := congrArg (ArcDiagram.substProj (x₀ u)) e
    rw [ArcDiagram.substProj_substIncl] at this
    exact this
  have hs : ArcDiagram.reindexEndSymm finSigmaFinEquiv
      ((inr ⟨(holeDart D T J ν hJ u).1, (holeDart D T J ν hJ u).2⟩ :
        ArcEnd _ (fun _ => 4) 0)) =
      x₀ u :=
    congrArg inr (Sigma.ext (symm_holeCrossing_inl T u.1) HEq.rfl)
  show OrientedTangleDiagram.dartOf (ArcDiagram.reindexEnd finSigmaFinEquiv
    ((D.toPlanarArcCode.toArcDiagram.subst fun i => (withActive L T i).arcs).pair
      (ArcDiagram.reindexEndSymm finSigmaFinEquiv _))) = _
  erw [hs, e']
  rfl

/-- The composite smooths a crossing in the hole as the diagram there. -/
theorem smooth_holeDart (u : Fin L.numCrossings × ZMod 4) :
    (D.composite (withActive L T) J ν hJ).toCode.1.smooth a (holeDart D T J ν hJ u) =
      holeDart D T J ν hJ (smoothMate L (holeState L T a) u) := by
  have e : (D.composite (withActive L T) J ν hJ).toCode.1.isOver (holeDart D T J ν hJ u) =
      (decide (u.2 = 1 ∨ u.2 = 3) == L.oddOver u.1) :=
    congrArg (decide (u.2 = 1 ∨ u.2 = 3) == ·) (oddOver_holeCrossing D T J ν hJ u.1)
  unfold Diagram.PD.smooth
  rw [e]
  by_cases hc : (decide (u.2 = 1 ∨ u.2 = 3) == L.oddOver u.1) = holeState L T a u.1
  · refine (if_pos hc).trans (Prod.ext rfl ?_)
    exact (if_pos hc).symm
  · refine (if_neg hc).trans (Prod.ext rfl ?_)
    exact (if_neg hc).symm

/-- The disoriented crossings of the composite in the hole. -/
theorem isDisorientedAt_holeCrossing (c : Fin L.numCrossings) :
    (D.composite (withActive L T) J ν hJ).toCode.1.IsDisorientedAt
        (D.composite (withActive L T) J ν hJ).toCode.2 a ((holeCrossing L T).symm (inl c)) ↔
      IsDisorientedIn L (holeState L T a) c := by
  have ho : (D.composite (withActive L T) J ν hJ).toCode.1.oddOver
      ((holeCrossing L T).symm (inl c)) = L.oddOver c := by
    rw [← oddOver_holeCrossing D T J ν hJ c]
    simp [OrientedTangleDiagram.toCode, OrientedTangleDiagram.toPD, Diagram.PD.oddOver,
      Diagram.PD.overOfOdd]
  have hor : (D.composite (withActive L T) J ν hJ).toCode.1.orientedState
      (D.composite (withActive L T) J ν hJ).toCode.2 ((holeCrossing L T).symm (inl c)) =
      ((L.start (inr ⟨c, (0 : Fin 4)⟩) == L.start (inr ⟨c, (1 : Fin 4)⟩)) == L.oddOver c) :=
    (Diagram.PD.orientedState_apply _ _ _).trans (congrArg₂ (· == ·)
      (congrArg₂ (· == ·) (out_holeDart D T J ν hJ (c, 0)) (out_holeDart D T J ν hJ (c, 1))) ho)
  unfold Diagram.PD.IsDisorientedAt IsDisorientedIn
  refine (iff_of_eq (congrArg (holeState L T a c ≠ ·) hor)).trans ?_
  unfold OrientedTangleDiagram.sign
  rcases L.start (inr ⟨c, (0 : Fin 4)⟩) <;> rcases L.start (inr ⟨c, (1 : Fin 4)⟩) <;>
    rcases L.oddOver c <;> cases holeState L T a c <;> simp

/-- A dart of an inner arc avoids the outside. -/
theorem avoidsOutside_holeDart {u : Fin L.numCrossings × ZMod 4} (hu : IsInnerDart L u) :
    AvoidsOutside D T J ν hJ (inl (holeDart D T J ν hJ u)) := by
  constructor
  · intro z hz
    let E := fun i => (withActive L T i).arcs
    let A := ArcDiagram.substArc D.toPlanarArcCode.toArcDiagram E
    let B := ArcDiagram.strandSeam (pieces L T) false
    let z₁ := holeSubstEnd T u
    let z₂ := holeSubstEnd T (innerMate L u)
    have hdp : ArcDiagram.dartPoint (pieces L T) (holeDart D T J ν hJ u) = z₁ :=
      congrArg (fun y : Σ i, Fin (withActive L T i).numCrossings =>
        (inr ⟨y.1, inr ⟨y.2, u.2⟩⟩ : ArcDiagram.SubstEnd (Fin (d + 1))
          (fun j => (withActiveString s₀ ss j).length) 0
          (fun i => Fin (withActive L T i).numCrossings) (fun _ _ => 4)))
        (symm_holeCrossing_inl T u.1)
    have h12 : A z₁ = z₂ := substArc_holeSubstEnd D T hu
    have h21 : A z₂ = z₁ := h12 ▸ ArcDiagram.substArc_involutive _ _ z₁
    have hB : ∀ w, w = z₁ ∨ w = z₂ → B w = w := by rintro w (rfl | rfl) <;> rfl
    have hA : ∀ w, w = z₁ ∨ w = z₂ → A w = z₁ ∨ A w = z₂ := by
      rintro w (rfl | rfl)
      exacts [.inr h12, .inl h21]
    have step : ∀ x, (A (B x) = z₁ ∨ A (B x) = z₂) ↔ (x = z₁ ∨ x = z₂) := by
      refine fun x => ⟨fun h => ?_, fun h => by rw [hB x h]; exact hA x h⟩
      have h' : B x = z₁ ∨ B x = z₂ :=
        (ArcDiagram.substArc_involutive D.toPlanarArcCode.toArcDiagram E (B x)) ▸ hA _ h
      have h'' : x = B x :=
        (ArcDiagram.strandSeam_involutive (pieces L T) false x).symm.trans (hB _ h')
      exact h''.symm ▸ h'
    have hcycle : ∀ {x y}, (throughPerm (ArcDiagram.substArc_involutive
          D.toPlanarArcCode.toArcDiagram E)
        (ArcDiagram.strandSeam_involutive (pieces L T) false)).SameCycle x y →
        (x = z₁ ∨ x = z₂) → (y = z₁ ∨ y = z₂) := by
      intro x y hxy hx
      obtain ⟨i, -, -, rfl⟩ := hxy.exists_pow_eq''
      clear hxy
      induction i with
      | zero => simpa using hx
      | succ i ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact (step _).2 ih
    have hr := (curveSetoid (ArcDiagram.substArc_involutive D.toPlanarArcCode.toArcDiagram E)
      (ArcDiagram.strandSeam_involutive (pieces L T) false)).symm hz
    rw [hdp] at hr
    have : (inl z : ArcDiagram.SubstEnd _ _ _ _ _) = z₁ ∨ (inl z : _) = z₂ := hr.elim
      (fun h => hcycle h (.inl rfl)) fun h => hcycle h (.inl (hB _ (.inl rfl)))
    exact this.elim inl_ne_inr inl_ne_inr
  · rintro (⟨j, c, p⟩ | x) e
    · have := congrArg Prod.fst (inl_injective e)
      exact inr_ne_inl ((holeCrossing L T).symm.injective this)
    · rcases x with l | y <;> exact inr_ne_inl e

/-- The darts of inner arcs of the hole, in the composite. -/
def IsRingDart (x : (D.composite (withActive L T) J ν hJ).toCode.1.Dart) : Prop :=
  ∃ u, IsInnerDart L u ∧ holeDart D T J ν hJ u = x

variable (hsm : ∀ u, IsInnerDart L u → IsInnerDart L (smoothMate L (holeState L T a) u))

include hsm in
/-- The circles of the state respect the darts of inner arcs. -/
theorem isRingDart_of_circleSetoid {x y : (D.composite (withActive L T) J ν hJ).toCode.1.Dart}
    (h : StateCircles.circleSetoid (D.composite (withActive L T) J ν hJ).toCode.1.edge
      ((D.composite (withActive L T) J ν hJ).toCode.1.smooth a) x y) :
    IsRingDart D T J ν hJ x ↔ IsRingDart D T J ν hJ y := by
  have he : ∀ x, IsRingDart D T J ν hJ x →
      IsRingDart D T J ν hJ ((D.composite (withActive L T) J ν hJ).toCode.1.edge x) := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨_, isInnerDart_innerMate L hu, (edge_holeDart D T J ν hJ hu).symm⟩
  have hs : ∀ x, IsRingDart D T J ν hJ x →
      IsRingDart D T J ν hJ ((D.composite (withActive L T) J ν hJ).toCode.1.smooth a x) := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨_, hsm u hu, (smooth_holeDart D T J ν hJ u).symm⟩
  induction h with
  | rel x y h =>
    rcases h with rfl | rfl
    · exact ⟨he x, fun h => Diagram.PD.edge_edge _ x ▸ he _ h⟩
    · exact ⟨hs x, fun h => Diagram.PD.smooth_involutive _ a x ▸ hs _ h⟩
  | refl x => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

include hsm in
/-- A circle of inner arcs without marks avoids the outside. -/
theorem exists_circle_avoidsOutside {u₀ : Fin L.numCrossings × ZMod 4} (hu₀ : IsInnerDart L u₀)
    (hnone : ∀ u, IsInnerDart L u → ¬IsDisorientedIn L (holeState L T a) u.1) :
    ∃ C : ((D.composite (withActive L T) J ν hJ).toCode.1.disorientedSmoothing
        (D.composite (withActive L T) J ν hJ).toCode.2 a).Circle,
      ∀ q, (D.composite (withActive L T) J ν hJ).toCode.1.LiesOnPiece
        (D.composite (withActive L T) J ν hJ).toCode.2 a q (inl C) →
        AvoidsOutside D T J ν hJ q := by
  have hR : ∀ x, (D.composite (withActive L T) J ν hJ).toCode.1.dartCircle a x =
      (D.composite (withActive L T) J ν hJ).toCode.1.dartCircle a (holeDart D T J ν hJ u₀) →
      IsRingDart D T J ν hJ x := fun x h =>
    (isRingDart_of_circleSetoid D T J ν hJ hsm
      (((D.composite (withActive L T) J ν hJ).toCode.1.dartCircle_eq_iff_circleSetoid a x
        (holeDart D T J ν hJ u₀)).1 h)).2 ⟨u₀, hu₀, rfl⟩
  refine ⟨⟨(D.composite (withActive L T) J ν hJ).toCode.1.dartCircle a
    (holeDart D T J ν hJ u₀), fun x hx h => ?_⟩, ?_⟩
  · obtain ⟨u, hu, rfl⟩ := hR x h
    exact hnone u hu ((isDisorientedAt_holeCrossing D T J ν hJ u.1).1 hx)
  · rintro (x | l) h
    · obtain ⟨u, hu, rfl⟩ := hR x h
      exact avoidsOutside_holeDart D T J ν hJ hu
    · exact (Diagram.PD.dartCircle_ne_loopCircle _ a _ l h.symm).elim

include hsm in
/-- A circle of inner arcs with one source and one sink: the two intervals avoid the outside. -/
theorem exists_intervals_avoidOutside {c₁ c₂ : Fin L.numCrossings}
    (h₁ : IsDisorientedIn L (holeState L T a) c₁) (h₂ : IsDisorientedIn L (holeState L T a) c₂)
    (hu : ∀ b, ∃ u, IsInnerDart L u ∧ u.1 = c₁ ∧ L.start (inr ⟨u.1, u.2⟩) = true ∧
      L.start (inr ⟨u.1, (u.2 + 1 : ZMod 4)⟩) = b ∧ ∃ k : Fin 3,
        (ringEnd L (holeState L T a) u k).1 = c₂ ∧
          L.start (inr ⟨(ringEnd L (holeState L T a) u k).1,
            (ringEnd L (holeState L T a) u k).2⟩) = false ∧
          L.start (inr ⟨(ringEnd L (holeState L T a) u k).1,
            ((ringEnd L (holeState L T a) u k).2 + 1 : ZMod 4)⟩) = b ∧
          ∀ j < k, ¬IsDisorientedIn L (holeState L T a) (ringEnd L (holeState L T a) u j).1)
    (b : Bool) :
    ((D.composite (withActive L T) J ν hJ).toCode.1.disorientedSmoothing
          (D.composite (withActive L T) J ν hJ).toCode.2 a).interval
        (⟨_, (isDisorientedAt_holeCrossing D T J ν hJ c₁).2 h₁⟩, b) =
      (⟨_, (isDisorientedAt_holeCrossing D T J ν hJ c₂).2 h₂⟩, b) ∧
    ∀ q, (D.composite (withActive L T) J ν hJ).toCode.1.LiesOnPiece
      (D.composite (withActive L T) J ν hJ).toCode.2 a q
        (inr (⟨_, (isDisorientedAt_holeCrossing D T J ν hJ c₁).2 h₁⟩, b)) →
      AvoidsOutside D T J ν hJ q := by
  set P := (D.composite (withActive L T) J ν hJ).toCode.1 with hP
  set o := (D.composite (withActive L T) J ν hJ).toCode.2
  set next := smoothMate L (holeState L T a) ∘ innerMate L with hnext
  obtain ⟨u, hu, hu₁, hus, hub, k, hw₁, hws, hwb, hmid⟩ := hu b
  simp only [ringEnd] at hw₁ hws hwb hmid
  set w := innerMate L (next^[k] u) with hw
  have hin : ∀ j : ℕ, IsInnerDart L (next^[j] u) := by
    intro j
    induction j with
    | zero => exact hu
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact hsm _ (isInnerDart_innerMate L ih)
  have hwalk : ∀ j : ℕ, j ≤ k → Relation.EqvGen (P.StrandStep o a)
      (holeDart D T J ν hJ u) (holeDart D T J ν hJ (next^[j] u)) := by
    intro j hj
    induction j with
    | zero => exact .refl _
    | succ j ih =>
      refine (ih (Nat.le_of_succ_le hj)).trans _ _ _ ?_
      refine .trans _ _ _ (.rel _ _ (.inl (edge_holeDart D T J ν hJ (hin j)))) ?_
      refine .rel _ _ (.inr ?_)
      rw [Function.iterate_succ_apply']
      exact (if_neg fun hd => hmid ⟨j, by omega⟩ hj
        ((isDisorientedAt_holeCrossing D T J ν hJ _).1 hd)).trans (smooth_holeDart D T J ν hJ _)
  have hend : Relation.EqvGen (P.StrandStep o a) (holeDart D T J ν hJ u) (holeDart D T J ν hJ w) :=
    (hwalk k le_rfl).trans _ _ _ (.rel _ _ (.inl (edge_holeDart D T J ν hJ (hin k))))
  have du : P.IsDisorientedAt o a (holeDart D T J ν hJ u).1 :=
    (isDisorientedAt_holeCrossing D T J ν hJ u.1).2 (hu₁ ▸ h₁)
  have dw : P.IsDisorientedAt o a (holeDart D T J ν hJ w).1 :=
    (isDisorientedAt_holeCrossing D T J ν hJ w.1).2 (hw₁ ▸ h₂)
  have eu : P.markSide o a ⟨_, du⟩ =
      ((⟨_, (isDisorientedAt_holeCrossing D T J ν hJ c₁).2 h₁⟩, false), b) :=
    Prod.ext (Prod.ext (Subtype.ext (congrArg (fun c => (holeCrossing L T).symm (inl c)) hu₁))
      ((congrArg Bool.not ((out_holeDart D T J ν hJ u).trans hus)).trans rfl))
      ((out_holeDart D T J ν hJ (u.1, u.2 + 1)).trans hub)
  have ew : P.markSide o a ⟨_, dw⟩ =
      ((⟨_, (isDisorientedAt_holeCrossing D T J ν hJ c₂).2 h₂⟩, true), b) :=
    Prod.ext (Prod.ext (Subtype.ext (congrArg (fun c => (holeCrossing L T).symm (inl c)) hw₁))
      ((congrArg Bool.not ((out_holeDart D T J ν hJ w).trans hws)).trans rfl))
      ((out_holeDart D T J ν hJ (w.1, w.2 + 1)).trans hwb)
  have emark : P.markDart o a
      ((⟨_, (isDisorientedAt_holeCrossing D T J ν hJ c₁).2 h₁⟩, false), b) =
      ⟨_, du⟩ := by
    rw [← eu]
    exact P.markDart_markSide o a _
  refine ⟨?_, ?_⟩
  · have hfar : P.farSide o a
        ((⟨_, (isDisorientedAt_holeCrossing D T J ν hJ c₁).2 h₁⟩, false), b) =
        ((⟨_, (isDisorientedAt_holeCrossing D T J ν hJ c₂).2 h₂⟩, true), b) := by
      rw [← eu, ← ew]
      exact farSide_markSide hend (by rw [eu, ew]; simp)
    exact congrArg (fun m => (m.1.1, m.2)) hfar
  · rintro (x | l) h
    · have h' : Relation.EqvGen (P.StrandStep o a) (holeDart D T J ν hJ u) x := by
        have h'' : Relation.EqvGen (P.StrandStep o a) (P.markDart o a
            ((⟨_, (isDisorientedAt_holeCrossing D T J ν hJ c₁).2 h₁⟩, false), b)).1 x := h
        rwa [emark] at h''
      obtain ⟨u', hu', rfl⟩ := (isRingDart_of_circleSetoid D T J ν hJ hsm
        ((P.dartCircle_eq_iff_circleSetoid a _ x).1 (Diagram.PD.dartCircle_eq_of_eqvGen h'))).1
          ⟨u, hu, rfl⟩
      exact avoidsOutside_holeDart D T J ν hJ hu'
    · exact False.elim h

end Composite

section Spanned

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) []}
  {L L' : OrientedTangleDiagram s₀} {T : ∀ j, OrientedTangleDiagram (ss j)}
  {m : ℕ} {J : D.PieceRegion (withActive L T) → Fin m}
  {ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T)}
  {hJ : D.IsRegionGluing (withActive L T) J}
  {m' : ℕ} {J' : D.PieceRegion (withActive L' T) → Fin m'}
  {ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T)}
  {hJ' : D.IsRegionGluing (withActive L' T) J'}
  {a : Fin (D.composite (withActive L T) J ν hJ).numCrossings → Bool}
  {a' : Fin (D.composite (withActive L' T) J' ν' hJ').numCrossings → Bool}

/-- No join reaches a point of the first end that avoids the outside. -/
theorem not_actJoin_inl {q} (hq : AvoidsOutside D T J ν hJ q)
    (r : CodePoint (D.composite (withActive L T) J ν hJ).toCode ⊕
      CodePoint (D.composite (withActive L' T) J' ν' hJ').toCode) :
    ¬ActJoin D T J ν hJ J' ν' hJ' (fun _ _ => False) (inl q) r ∧
      ¬ActJoin D T J ν hJ J' ν' hJ' (fun _ _ => False) r (inl q) := by
  constructor
  · rintro (⟨u, v, z, e, -, hu, -⟩ | ⟨x, e, -⟩ | ⟨x, y, h, -⟩)
    · exact hq.1 z (inl_injective e ▸ hu)
    · exact hq.2 x (inl_injective e).symm
    · exact h
  · rintro (⟨u, v, z, -, e, -⟩ | ⟨x, -, e⟩ | ⟨x, y, h, -⟩)
    · exact inl_ne_inr e
    · exact inl_ne_inr e
    · exact h

/-- No join reaches a point of the second end that avoids the outside. -/
theorem not_actJoin_inr {q} (hq : AvoidsOutside D T J' ν' hJ' q)
    (r : CodePoint (D.composite (withActive L T) J ν hJ).toCode ⊕
      CodePoint (D.composite (withActive L' T) J' ν' hJ').toCode) :
    ¬ActJoin D T J ν hJ J' ν' hJ' (fun _ _ => False) (inr q) r ∧
      ¬ActJoin D T J ν hJ J' ν' hJ' (fun _ _ => False) r (inr q) := by
  constructor
  · rintro (⟨u, v, z, e, -⟩ | ⟨x, e, -⟩ | ⟨x, y, h, -⟩)
    · exact inr_ne_inl e
    · exact inr_ne_inl e
    · exact h
  · rintro (⟨u, v, z, -, e, -, hv⟩ | ⟨x, -, e⟩ | ⟨x, y, h, -⟩)
    · exact hq.1 z (inr_injective e ▸ hv)
    · exact hq.2 x (inr_injective e).symm
    · exact h

variable {mate : HoleMark L L' → HoleMark L L'}

/-- A seam between two marks in the hole of the first end. -/
theorem stateMate_actMate_inl {c c' : Fin L.numCrossings} {t t' : Bool}
    (e : mate (inl (c, t)) = inl (c', t')) (hc : IsDisorientedIn L (holeState L T a) c)
    (hc' : IsDisorientedIn L (holeState L T a) c') :
    Diagram.PD.stateMate (actMate D T J ν hJ J' ν' hJ' mate (a := a) (a' := a'))
        (inl (Diagram.PD.markEquiv _ _ a
          (⟨_, (isDisorientedAt_holeCrossing D T J ν hJ c).2 hc⟩, t))) =
      inl (Diagram.PD.markEquiv _ _ a
        (⟨_, (isDisorientedAt_holeCrossing D T J ν hJ c').2 hc'⟩, t')) := by
  have hd : IsDisoriented (D.composite (withActive L T) J ν hJ) a
      ((holeCrossing L T).symm (inl c')) := (isDisorientedAt_holeCrossing D T J ν hJ c').2 hc'
  simp only [Diagram.PD.stateMate, Sum.map_inl, Equiv.symm_apply_apply]
  have hx : holeCrossing L T ((holeCrossing L T).symm (inl c)) = inl c :=
    Equiv.apply_symm_apply _ _
  simp only [actMate]
  erw [hx]
  simp only [Sum.elim_inl, e, holeMarkOr, markAt, dif_pos hd, Option.map_some, Option.getD_some]
  rfl

/-- A seam between two marks in the hole of the second end. -/
theorem stateMate_actMate_inr {c c' : Fin L'.numCrossings} {t t' : Bool}
    (e : mate (inr (c, t)) = inr (c', t')) (hc : IsDisorientedIn L' (holeState L' T a') c)
    (hc' : IsDisorientedIn L' (holeState L' T a') c') :
    Diagram.PD.stateMate (actMate D T J ν hJ J' ν' hJ' mate (a := a) (a' := a'))
        (inr (Diagram.PD.markEquiv _ _ a'
          (⟨_, (isDisorientedAt_holeCrossing D T J' ν' hJ' c).2 hc⟩, t))) =
      inr (Diagram.PD.markEquiv _ _ a'
        (⟨_, (isDisorientedAt_holeCrossing D T J' ν' hJ' c').2 hc'⟩, t')) := by
  have hd : IsDisoriented (D.composite (withActive L' T) J' ν' hJ') a'
      ((holeCrossing L' T).symm (inl c')) := (isDisorientedAt_holeCrossing D T J' ν' hJ' c').2 hc'
  simp only [Diagram.PD.stateMate, Sum.map_inr, Equiv.symm_apply_apply]
  have hx : holeCrossing L' T ((holeCrossing L' T).symm (inl c)) = inl c :=
    Equiv.apply_symm_apply _ _
  simp only [actMate]
  erw [hx]
  simp only [Sum.elim_inl, e, holeMarkOr, markAt, dif_pos hd, Option.map_some, Option.getD_some]
  rfl

/-- A seam from a mark on a circle of inner arcs ends on that circle. -/
theorem exists_mate_inl {v : L.State} {w : L'.State} (hs : StaysOnStrands L L' v w mate)
    (hsm : ∀ u, IsInnerDart L u → IsInnerDart L (smoothMate L v u))
    {u : Fin L.numCrossings × ZMod 4} (hu : IsInnerDart L u) (hd : IsDisorientedIn L v u.1) :
    ∃ u' t, IsInnerDart L u' ∧ IsDisorientedIn L v u'.1 ∧ L.start (inr ⟨u'.1, u'.2⟩) = !t ∧
      mate (inl (u.1, !L.start (inr ⟨u.1, u.2⟩))) = inl (u'.1, t) := by
  let Q : DiskPoint L L' → Prop := fun z => ∃ u, IsInnerDart L u ∧ z = inl (inr ⟨u.1, u.2⟩)
  obtain ⟨y, hy, hxy⟩ := hs (inl (u.1, !L.start (inr ⟨u.1, u.2⟩))) (inl (inr ⟨u.1, u.2⟩))
    ⟨hd, u.2, rfl, (Bool.not_not _).symm⟩
  have key : ∀ x y, Relation.EqvGen (StrandStep L L' v w) x y → (Q x ↔ Q y) := by
    intro x y h
    induction h with
    | rel x y h =>
      rcases h with ⟨z, rfl, rfl⟩ | ⟨z, rfl, rfl⟩ | ⟨c, i, rfl, rfl⟩ | ⟨c, i, rfl, rfl⟩ |
        ⟨e, rfl, rfl⟩
      · constructor <;> rintro ⟨u, hu, e⟩
        · exact ⟨_, isInnerDart_innerMate L hu,
            congrArg inl ((congrArg L.arcs.pair (inl_injective e)).trans (pair_innerMate L hu))⟩
        · exact ⟨_, isInnerDart_innerMate L hu, congrArg inl
            ((L.arcs.pair_pair z).symm.trans ((congrArg L.arcs.pair (inl_injective e)).trans
              (pair_innerMate L hu)))⟩
      · constructor <;> rintro ⟨u, hu, e⟩ <;> exact absurd e inr_ne_inl
      · constructor <;> rintro ⟨u, hu, e⟩
        · obtain ⟨rfl, e⟩ := Sigma.mk.inj (inr_injective (inl_injective e))
          obtain rfl := eq_of_heq e
          exact ⟨_, hsm _ hu, rfl⟩
        · obtain ⟨rfl, e⟩ := Sigma.mk.inj (inr_injective (inl_injective e))
          obtain e := eq_of_heq e
          refine ⟨_, hsm _ hu, congrArg (fun p => (inl (inr ⟨u.1, p⟩) : DiskPoint L L')) ?_⟩
          show i = (crossingSmoothing (L.oddOver u.1) (v u.1)).pair u.2
          rw [← e, Smoothing.pair_pair]
      · constructor <;> rintro ⟨u, hu, e⟩ <;> exact absurd e inr_ne_inl
      · constructor
        · rintro ⟨u, hu, e⟩; exact absurd (inl_injective e) inl_ne_inr
        · rintro ⟨u, hu, e⟩; exact absurd e inr_ne_inl
    | refl x => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  obtain ⟨u', hu', rfl⟩ := (key _ _ hxy).1 ⟨u, hu, rfl⟩
  rcases hm : mate (inl (u.1, !L.start (inr ⟨u.1, u.2⟩))) with ⟨c, t⟩ | ⟨c, t⟩ <;> rw [hm] at hy
  · obtain ⟨hc, p, e, hp⟩ := hy
    obtain ⟨rfl, e⟩ := Sigma.mk.inj (inr_injective (inl_injective e))
    obtain rfl := eq_of_heq e
    exact ⟨u', t, hu', hc, hp, rfl⟩
  · obtain ⟨-, p, e, -⟩ := hy
    exact absurd e inl_ne_inr

/-- The same seen from the second end. -/
theorem exists_mate_inr {v : L.State} {w : L'.State} (hs : StaysOnStrands L L' v w mate)
    (hsm : ∀ u, IsInnerDart L' u → IsInnerDart L' (smoothMate L' w u))
    {u : Fin L'.numCrossings × ZMod 4} (hu : IsInnerDart L' u) (hd : IsDisorientedIn L' w u.1) :
    ∃ u' t, IsInnerDart L' u' ∧ IsDisorientedIn L' w u'.1 ∧
      L'.start (inr ⟨u'.1, u'.2⟩) = !t ∧
      mate (inr (u.1, !L'.start (inr ⟨u.1, u.2⟩))) = inr (u'.1, t) := by
  let Q : DiskPoint L L' → Prop := fun z => ∃ u, IsInnerDart L' u ∧ z = inr (inr ⟨u.1, u.2⟩)
  obtain ⟨y, hy, hxy⟩ := hs (inr (u.1, !L'.start (inr ⟨u.1, u.2⟩))) (inr (inr ⟨u.1, u.2⟩))
    ⟨hd, u.2, rfl, (Bool.not_not _).symm⟩
  have key : ∀ x y, Relation.EqvGen (StrandStep L L' v w) x y → (Q x ↔ Q y) := by
    intro x y h
    induction h with
    | rel x y h =>
      rcases h with ⟨z, rfl, rfl⟩ | ⟨z, rfl, rfl⟩ | ⟨c, i, rfl, rfl⟩ | ⟨c, i, rfl, rfl⟩ |
        ⟨e, rfl, rfl⟩
      · constructor <;> rintro ⟨u, hu, e⟩ <;> exact absurd e inl_ne_inr
      · constructor <;> rintro ⟨u, hu, e⟩
        · exact ⟨_, isInnerDart_innerMate L' hu,
            congrArg inr ((congrArg L'.arcs.pair (inr_injective e)).trans (pair_innerMate L' hu))⟩
        · exact ⟨_, isInnerDart_innerMate L' hu, congrArg inr
            ((L'.arcs.pair_pair z).symm.trans ((congrArg L'.arcs.pair (inr_injective e)).trans
              (pair_innerMate L' hu)))⟩
      · constructor <;> rintro ⟨u, hu, e⟩ <;> exact absurd e inl_ne_inr
      · constructor <;> rintro ⟨u, hu, e⟩
        · obtain ⟨rfl, e⟩ := Sigma.mk.inj (inr_injective (inr_injective e))
          obtain rfl := eq_of_heq e
          exact ⟨_, hsm _ hu, rfl⟩
        · obtain ⟨rfl, e⟩ := Sigma.mk.inj (inr_injective (inr_injective e))
          obtain e := eq_of_heq e
          refine ⟨_, hsm _ hu, congrArg (fun p => (inr (inr ⟨u.1, p⟩) : DiskPoint L L')) ?_⟩
          show i = (crossingSmoothing (L'.oddOver u.1) (w u.1)).pair u.2
          rw [← e, Smoothing.pair_pair]
      · constructor
        · rintro ⟨u, hu, e⟩; exact absurd e inl_ne_inr
        · rintro ⟨u, hu, e⟩; exact absurd (inr_injective e) inl_ne_inr
    | refl x => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  obtain ⟨u', hu', rfl⟩ := (key _ _ hxy).1 ⟨u, hu, rfl⟩
  rcases hm : mate (inr (u.1, !L'.start (inr ⟨u.1, u.2⟩))) with ⟨c, t⟩ | ⟨c, t⟩ <;> rw [hm] at hy
  · obtain ⟨-, p, e, -⟩ := hy
    exact absurd e inr_ne_inl
  · obtain ⟨hc, p, e, hp⟩ := hy
    obtain ⟨rfl, e⟩ := Sigma.mk.inj (inr_injective (inr_injective e))
    obtain rfl := eq_of_heq e
    exact ⟨u', t, hu', hc, hp, rfl⟩

variable (D T J ν hJ J' ν' hJ') in
/-- Seams forgotten, the surface leads outside the hole from every point to its copy. -/
def JoinsCopies (Y : DisorientedSurface
    (Diagram.PD.disorientedSmoothing _ (D.composite (withActive L T) J ν hJ).toCode.2 a)
    (Diagram.PD.disorientedSmoothing _ (D.composite (withActive L' T) J' ν' hJ').toCode.2 a')) :
    Prop :=
  ∀ u v p q, ActJoin D T J ν hJ J' ν' hJ' (fun _ _ => False) (inl u) (inr v) →
    Diagram.PD.LiesOnPiece _ _ a u p → Diagram.PD.LiesOnPiece _ _ a' v q →
      Y.lowerPoint (p.map id (inl ·.1)) = Y.upperPoint (q.map id (inl ·.1))

/-- The surface of an interaction joins copies. -/
theorem joinsCopies_actSurface
    (hm : IsSeamPairing (Diagram.PD.stateMate (actMate D T J ν hJ J' ν' hJ' mate
      (a := a) (a' := a')))) : JoinsCopies D T J ν hJ J' ν' hJ'
        (Diagram.PD.stateSurface hm (ActJoin D T J ν hJ J' ν' hJ' fun _ _ => False)) := by
  intro u v p q huv hp hq
  rw [DisorientedSurface.lowerPoint_piece, DisorientedSurface.upperPoint_piece]
  exact congrArg (DisorientedSurface.compOf _) (Quot.sound
    (.inr ⟨inl p, inr q, ⟨inl u, inr v, huv, .inl hp, .inr hq⟩, rfl, rfl⟩))

/-- **A circle of inner arcs in either state makes the spanned surface one with a disc on a
circle.** -/
theorem isDiscSurface_of_circle {R : Type} [CommRing R] {ω : Rˣ}
    {y : stateObject R ω (D.composite (withActive L T) J ν hJ) a ⟶
      stateObject R ω (D.composite (withActive L' T) J' ν' hJ') a'}
    (hring : IsSimpleRing L (holeState L T a) ∨ IsSimpleRing L' (holeState L' T a'))
    (hy : IsSpannedWithMinimalSeams D T J ν hJ J' ν' hJ' a a' y) :
    IsDiscSurface D T J ν hJ J' ν' hJ' a a' y := by
  obtain ⟨ho, mate, ⟨hs, hm, hχ⟩, _, hy⟩ := hy
  refine ⟨ho, _, fun _ => rfl, joinsCopies_actSurface hm, ?_, hy⟩
  rcases hring with ⟨hsm, ⟨u₀, hu₀⟩, hr⟩ | ⟨hsm, ⟨u₀, hu₀⟩, hr⟩
  · rcases hr with hnone | ⟨c₁, c₂, h₁, h₂, hcls, hint⟩
    · obtain ⟨C, hC⟩ := exists_circle_avoidsOutside D T J ν hJ hsm hu₀ hnone
      refine DisorientedSurface.hasDiscOnCircle_ofJoins_circle hm (inl C) ?_
      rintro x x' ⟨p, q, hpq, hp, hq⟩
      refine ⟨fun e => ?_, fun e => ?_⟩ <;> subst e
      · cases hp with | inl h => exact (not_actJoin_inl (hC _ h) _).1 hpq
      · cases hq with | inl h => exact (not_actJoin_inl (hC _ h) _).2 hpq
    · obtain ⟨u, hu, hu₁, hus, -⟩ := hint true
      obtain ⟨u', t, hu', hd', ht, hmate⟩ := exists_mate_inl hs hsm hu (hu₁ ▸ h₁)
      rw [hus, hu₁] at hmate
      replace hmate : mate (inl (c₁, false)) = inl (u'.1, t) := hmate
      have he := hm.2 (inl (Diagram.PD.markEquiv _ _ a
        (⟨_, (isDisorientedAt_holeCrossing D T J ν hJ c₁).2 h₁⟩, false)))
      rw [stateMate_actMate_inl hmate h₁ hd'] at he
      cases t
      · exact Bool.noConfusion he
      rcases hcls u' hu' hd' with e | e
      · rw [ht] at e; exact Bool.noConfusion (congrArg Prod.snd e)
      obtain rfl : u'.1 = c₂ := congrArg Prod.fst e
      refine DisorientedSurface.hasDiscOnCircle_ofJoins_left hm
        ⟨_, (isDisorientedAt_holeCrossing D T J ν hJ c₁).2 h₁⟩
        ⟨_, (isDisorientedAt_holeCrossing D T J ν hJ u'.1).2 h₂⟩ ?_
        (fun b => (exists_intervals_avoidOutside D T J ν hJ hsm h₁ h₂ hint b).1) ?_
      · exact (congrArg _ (stateMate_actMate_inl hmate h₁ hd')).symm.trans (hm.1 _)
      · rintro x x' ⟨p, q, hpq, hp, hq⟩ b
        have hav := (exists_intervals_avoidOutside D T J ν hJ hsm h₁ h₂ hint b).2
        refine ⟨fun e => ?_, fun e => ?_⟩ <;> subst e
        · cases hp with | inl h => exact (not_actJoin_inl (hav _ h) _).1 hpq
        · cases hq with | inl h => exact (not_actJoin_inl (hav _ h) _).2 hpq
  · rcases hr with hnone | ⟨c₁, c₂, h₁, h₂, hcls, hint⟩
    · obtain ⟨C, hC⟩ := exists_circle_avoidsOutside D T J' ν' hJ' hsm hu₀ hnone
      refine DisorientedSurface.hasDiscOnCircle_ofJoins_circle hm (inr C) ?_
      rintro x x' ⟨p, q, hpq, hp, hq⟩
      refine ⟨fun e => ?_, fun e => ?_⟩ <;> subst e
      · cases hp with | inr h => exact (not_actJoin_inr (hC _ h) _).1 hpq
      · cases hq with | inr h => exact (not_actJoin_inr (hC _ h) _).2 hpq
    · obtain ⟨u, hu, hu₁, hus, -⟩ := hint true
      obtain ⟨u', t, hu', hd', ht, hmate⟩ := exists_mate_inr hs hsm hu (hu₁ ▸ h₁)
      rw [hus, hu₁] at hmate
      replace hmate : mate (inr (c₁, false)) = inr (u'.1, t) := hmate
      have he := hm.2 (inr (Diagram.PD.markEquiv _ _ a'
        (⟨_, (isDisorientedAt_holeCrossing D T J' ν' hJ' c₁).2 h₁⟩, false)))
      rw [stateMate_actMate_inr hmate h₁ hd'] at he
      cases t
      · exact Bool.noConfusion he
      rcases hcls u' hu' hd' with e | e
      · rw [ht] at e; exact Bool.noConfusion (congrArg Prod.snd e)
      obtain rfl : u'.1 = c₂ := congrArg Prod.fst e
      refine DisorientedSurface.hasDiscOnCircle_ofJoins_right hm
        ⟨_, (isDisorientedAt_holeCrossing D T J' ν' hJ' c₁).2 h₁⟩
        ⟨_, (isDisorientedAt_holeCrossing D T J' ν' hJ' u'.1).2 h₂⟩
        (stateMate_actMate_inr hmate h₁ hd')
        (fun b => (exists_intervals_avoidOutside D T J' ν' hJ' hsm h₁ h₂ hint b).1) ?_
      rintro x x' ⟨p, q, hpq, hp, hq⟩ b
      have hav := (exists_intervals_avoidOutside D T J' ν' hJ' hsm h₁ h₂ hint b).2
      refine ⟨fun e => ?_, fun e => ?_⟩ <;> subst e
      · cases hp with | inr h => exact (not_actJoin_inr (hav _ h) _).1 hpq
      · cases hq with | inr h => exact (not_actJoin_inr (hav _ h) _).2 hpq

end Spanned

namespace Triangle

open BarNatan.OrientedTangleDiagram (triangle triangle')

variable (h : Equiv.Perm (Fin 3)) (a b c : Bool)

/-- The state with a circle chooses the same smoothings whatever the heights of the strands. -/
theorem triangleCircle_beq (o o' : Fin 3 → Bool) (k : Fin 3) :
    (triangleCircle o k == o k) = (triangleCircle o' k == o' k) := by
  fin_cases k <;> simp [triangleCircle]

/-- A circle inside the first triangle is one ring with at most one seam. -/
theorem isSimpleRing_of_loop {v : (triangle h a b c).State}
    (hl : Nonempty ((triangle h a b c).smoothing v).Loop) : IsSimpleRing (triangle h a b c) v := by
  have key : ∀ h : Equiv.Perm (Fin 3), ∀ v : Fin 3 → Bool,
      Fintype.card (triModelL ((TangleDiagram.triangle h).overState v)).Loop ≠ 0 →
        v = triangleCircle (heights h) := by
    decide +kernel
  have e : Fintype.card ((TangleDiagram.triangle h).smoothing v).Loop =
      Fintype.card (triModelL ((TangleDiagram.triangle h).overState v)).Loop := by
    rw [(TangleDiagram.triangle h).smoothing_eq_overState v]
    exact (triModelL_isTriModel _).2
  obtain rfl : v = triangleCircle (heights h) :=
    key h v fun h0 => (Fintype.card_eq_zero_iff.1 (e.trans h0)).false hl.some
  have h1 : IsSimpleRing (triangle 1 a b c) (triangleCircle (heights 1)) := by
    clear hl e key
    refine @of_decide_eq_true _ (instDecidableIsSimpleRing _ _) ?_
    revert a b c
    decide +kernel
  exact h1.of_oddOver (triangleCircle_beq _ _)

/-- A circle inside the second triangle is one ring with at most one seam. -/
theorem isSimpleRing_of_loop' {v : (triangle' h a b c).State}
    (hl : Nonempty ((triangle' h a b c).smoothing v).Loop) :
    IsSimpleRing (triangle' h a b c) v := by
  have key : ∀ h : Equiv.Perm (Fin 3), ∀ v : Fin 3 → Bool,
      Fintype.card (triModelR ((TangleDiagram.triangle' h).overState v)).Loop ≠ 0 →
        v = triangleCircle (heights h) := by
    decide +kernel
  have e : Fintype.card ((TangleDiagram.triangle' h).smoothing v).Loop =
      Fintype.card (triModelR ((TangleDiagram.triangle' h).overState v)).Loop := by
    rw [(TangleDiagram.triangle' h).smoothing_eq_overState v]
    exact (triModelR_isTriModel _).2
  obtain rfl : v = triangleCircle (heights h) :=
    key h v fun h0 => (Fintype.card_eq_zero_iff.1 (e.trans h0)).false hl.some
  have h1 : IsSimpleRing (triangle' 1 a b c) (triangleCircle (heights 1)) := by
    clear hl e key
    refine @of_decide_eq_true _ (instDecidableIsSimpleRing _ _) ?_
    revert a b c
    decide +kernel
  exact h1.of_oddOver (triangleCircle_beq _ _)

/-- A circle inside either side of a move is one ring with at most one seam. -/
theorem isSimpleRing_moveSide (side : Bool) {v : (moveSide h a b c side).1.State}
    (hl : Nonempty ((moveSide h a b c side).1.smoothing v).Loop) :
    IsSimpleRing (moveSide h a b c side).1 v := by
  cases side
  exacts [isSimpleRing_of_loop h a b c hl, isSimpleRing_of_loop' h a b c hl]

end Triangle

end ClarkMorrisonWalker
