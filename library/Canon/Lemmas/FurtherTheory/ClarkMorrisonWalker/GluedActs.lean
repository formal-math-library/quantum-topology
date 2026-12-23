/-
Glued surfaces of interactions inside diagrams.
-/
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.ActMarks
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.GluedPairings
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.IdentityCylinder

/-!
# Glued surfaces of interactions

Glue the surface of an interaction inside a diagram to that of a further one in the same hole.  If
the seams in the hole are vertical and lead back to their crossings, the result is the identity.  If
they turn back between two crossings, it is the surface whose seams do so from the first state to
the last, up to the factor of the two seams that close up at the middle state.

## Main results

* `FurtherTheory.comp_eq_id_of_vertical`.
* `FurtherTheory.comp_eq_smul_of_turned`.
-/

noncomputable section

namespace FurtherTheory

open BarNatan BarNatan.ArcDiagram CategoryTheory Diagram Diagram.PD _root_.ClarkMorrisonWalker
  Function Sum

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) []}
  {T : ∀ j, OrientedTangleDiagram (ss j)}

section Two

variable {L L' : OrientedTangleDiagram s₀}
  {m : ℕ} {J : D.PieceRegion (withActive L T) → Fin m}
  {ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T)}
  {hJ : D.IsRegionGluing (withActive L T) J}
  {m' : ℕ} {J' : D.PieceRegion (withActive L' T) → Fin m'}
  {ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T)}
  {hJ' : D.IsRegionGluing (withActive L' T) J'}
  {a : Fin (D.composite (withActive L T) J ν hJ).numCrossings → Bool}
  {a' : Fin (D.composite (withActive L' T) J' ν' hJ').numCrossings → Bool}
  {mate : HoleMark L L' → HoleMark L L'}

variable (D T J ν hJ a) in
/-- The mark of a crossing in the hole that is smoothed against the directions. -/
abbrev holeMark {c : Fin L.numCrossings} (hc : IsDisorientedIn L (holeState L T a) c) (t : Bool) :
    RecordMark (D.composite (withActive L T) J ν hJ) a :=
  (⟨(holeCrossing L T).symm (inl c), (isDisorientedAt_holeCrossing D T J ν hJ c).2 hc⟩, t)

/-- The seam at a mark in the hole. -/
theorem actMate_eq {n₀ n₁ : HoleMark L L'}
    (hn₀ : IsPresentMark L L' (holeState L T a) (holeState L' T a') n₀) (h : mate n₀ = n₁)
    (hn₁ : IsPresentMark L L' (holeState L T a) (holeState L' T a') n₁) {n n'}
    (e : ∀ w, holeMarkOr D T J ν hJ J' ν' hJ' (a := a) (a' := a') w n₀ = n)
    (e' : ∀ w, holeMarkOr D T J ν hJ J' ν' hJ' (a := a) (a' := a') w n₁ = n') :
    actMate D T J ν hJ J' ν' hJ' mate n = n' := by
  subst h
  exact (holeMarkOr_mate hn₀ hn₁ e n).symm.trans (e' n)

end Two

section Three

variable {L₁ L₂ L₃ : OrientedTangleDiagram s₀}
  {m₁ : ℕ} {J₁ : D.PieceRegion (withActive L₁ T) → Fin m₁}
  {ν₁ : Fin (Fintype.card (D.SeamLoop (withActive L₁ T))) ≃ D.SeamLoop (withActive L₁ T)}
  {hJ₁ : D.IsRegionGluing (withActive L₁ T) J₁}
  {m₂ : ℕ} {J₂ : D.PieceRegion (withActive L₂ T) → Fin m₂}
  {ν₂ : Fin (Fintype.card (D.SeamLoop (withActive L₂ T))) ≃ D.SeamLoop (withActive L₂ T)}
  {hJ₂ : D.IsRegionGluing (withActive L₂ T) J₂}
  {m₃ : ℕ} {J₃ : D.PieceRegion (withActive L₃ T) → Fin m₃}
  {ν₃ : Fin (Fintype.card (D.SeamLoop (withActive L₃ T))) ≃ D.SeamLoop (withActive L₃ T)}
  {hJ₃ : D.IsRegionGluing (withActive L₃ T) J₃}
  {a₁ : Fin (D.composite (withActive L₁ T) J₁ ν₁ hJ₁).numCrossings → Bool}
  {a₂ : Fin (D.composite (withActive L₂ T) J₂ ν₂ hJ₂).numCrossings → Bool}
  {a₃ : Fin (D.composite (withActive L₃ T) J₃ ν₃ hJ₃).numCrossings → Bool}
  {mate₁₂ : HoleMark L₁ L₂ → HoleMark L₁ L₂} {mate₂₃ : HoleMark L₂ L₃ → HoleMark L₂ L₃}
  {mate₁₃ : HoleMark L₁ L₃ → HoleMark L₁ L₃}

/-- The joins of an interaction pass through every diagram in the hole. -/
theorem joinsFactor_actJoin : JoinsFactor (ActJoin D T J₁ ν₁ hJ₁ J₂ ν₂ hJ₂ fun _ _ => False)
    (ActJoin D T J₂ ν₂ hJ₂ J₃ ν₃ hJ₃ fun _ _ => False)
    (ActJoin D T J₁ ν₁ hJ₁ J₃ ν₃ hJ₃ fun _ _ => False) := by
  rintro p q (⟨u, w, z, rfl, rfl, hu, hw⟩ | ⟨x, rfl, rfl⟩ | ⟨_, _, h, -⟩)
  · obtain ⟨v, hv⟩ := exists_isAtPlace D (withActive L₂ T) J₂ ν₂ hJ₂ (inl z)
    have hv := (isAtMarkedPoint_iff v z).2 hv
    exact ⟨u, v, w, rfl, rfl, .inl ⟨u, v, z, rfl, rfl, hu, hv⟩, .inl ⟨v, w, z, rfl, rfl, hv, hw⟩⟩
  · exact ⟨_, outsidePoint D T J₂ ν₂ hJ₂ x, _, rfl, rfl, .inr (.inl ⟨x, rfl, rfl⟩),
      .inr (.inl ⟨x, rfl, rfl⟩)⟩
  · exact h.elim

/-- Outside the hole the seams of an interaction are followed. -/
theorem follows_actMate (h₁₂ : AgreesOutside L₁ L₂ T a₁ a₂) (h₂₃ : AgreesOutside L₂ L₃ T a₂ a₃)
    (hlow : ∀ {c} (hc : IsDisorientedIn L₁ (holeState L₁ T a₁) c) t,
      FollowsFrom (actMate D T J₁ ν₁ hJ₁ J₂ ν₂ hJ₂ mate₁₂ (a' := a₂))
        (actMate D T J₂ ν₂ hJ₂ J₃ ν₃ hJ₃ mate₂₃) (actMate D T J₁ ν₁ hJ₁ J₃ ν₃ hJ₃ mate₁₃ (a' := a₃))
        (holeMark D T J₁ ν₁ hJ₁ a₁ hc t))
    (hup : ∀ {c} (hc : IsDisorientedIn L₃ (holeState L₃ T a₃) c) t,
      FollowsTo (actMate D T J₁ ν₁ hJ₁ J₂ ν₂ hJ₂ mate₁₂)
        (actMate D T J₂ ν₂ hJ₂ J₃ ν₃ hJ₃ mate₂₃ (a := a₂))
        (actMate D T J₁ ν₁ hJ₁ J₃ ν₃ hJ₃ mate₁₃ (a := a₁)) (holeMark D T J₃ ν₃ hJ₃ a₃ hc t)) :
    Follows (actMate D T J₁ ν₁ hJ₁ J₂ ν₂ hJ₂ mate₁₂ (a := a₁) (a' := a₂))
      (actMate D T J₂ ν₂ hJ₂ J₃ ν₃ hJ₃ mate₂₃ (a := a₂) (a' := a₃))
      (actMate D T J₁ ν₁ hJ₁ J₃ ν₃ hJ₃ mate₁₃ (a := a₁) (a' := a₃)) where
  lower := by
    rintro ⟨⟨k, hk⟩, t⟩
    obtain ⟨c | y, rfl⟩ := (holeCrossing L₁ T).symm.surjective k
    · exact hlow ((isDisorientedAt_holeCrossing D T J₁ ν₁ hJ₁ c).1 hk) t
    · obtain ⟨hy, e⟩ := actMate_outside_left (J' := J₂) (ν' := ν₂) (hJ' := hJ₂) (mate := mate₁₂)
        h₁₂ y hk t
      obtain ⟨_, e'⟩ := actMate_outside_left (J' := J₃) (ν' := ν₃) (hJ' := hJ₃) (mate := mate₂₃)
        h₂₃ y hy t
      obtain ⟨_, e''⟩ := actMate_outside_left (J' := J₃) (ν' := ν₃) (hJ' := hJ₃) (mate := mate₁₃)
        (fun y => (h₁₂ y).trans (h₂₃ y)) y hk t
      exact ⟨_, .up e (.upper e'), e''⟩
  upper := by
    rintro ⟨⟨k, hk⟩, t⟩
    obtain ⟨c | y, rfl⟩ := (holeCrossing L₃ T).symm.surjective k
    · exact hup ((isDisorientedAt_holeCrossing D T J₃ ν₃ hJ₃ c).1 hk) t
    · obtain ⟨hy, e⟩ := actMate_outside_right (J := J₂) (ν := ν₂) (hJ := hJ₂) (mate := mate₂₃)
        h₂₃ y hk t
      obtain ⟨_, e'⟩ := actMate_outside_right (J := J₁) (ν := ν₁) (hJ := hJ₁) (mate := mate₁₂)
        h₁₂ y hy t
      obtain ⟨_, e''⟩ := actMate_outside_right (J := J₁) (ν := ν₁) (hJ := hJ₁) (mate := mate₁₃)
        (fun y => (h₁₂ y).trans (h₂₃ y)) y hk t
      exact ⟨_, .down e (.lower e'), e''⟩

end Three

section Vertical

variable {R : Type} [CommRing R] {ω : Rˣ} {L L' : OrientedTangleDiagram s₀}
  {m : ℕ} {J : D.PieceRegion (withActive L T) → Fin m}
  {ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T)}
  {hJ : D.IsRegionGluing (withActive L T) J}
  {m' : ℕ} {J' : D.PieceRegion (withActive L' T) → Fin m'}
  {ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T)}
  {hJ' : D.IsRegionGluing (withActive L' T) J'}
  {a : Fin (D.composite (withActive L T) J ν hJ).numCrossings → Bool}
  {a' : Fin (D.composite (withActive L' T) J' ν' hJ').numCrossings → Bool}
  {mate : HoleMark L L' → HoleMark L L'} {mate' : HoleMark L' L → HoleMark L' L}

/-- **Vertical seams forth and back** give the identity. -/
theorem comp_eq_id_of_vertical (hout : AgreesOutside L L' T a a')
    (hL : IsEmpty (L.smoothing (holeState L T a)).Loop)
    (hL' : IsEmpty (L'.smoothing (holeState L' T a')).Loop)
    (κ : Fin L.numCrossings ≃ Fin L'.numCrossings)
    (hκ : ∀ c, IsDisorientedIn L' (holeState L' T a') (κ c) ↔ IsDisorientedIn L (holeState L T a) c)
    (h : ∀ c t, IsDisorientedIn L (holeState L T a) c → mate (inl (c, t)) = inr (κ c, t) ∧
      mate (inr (κ c, t)) = inl (c, t) ∧ mate' (inl (κ c, t)) = inr (c, t) ∧
      mate' (inr (c, t)) = inl (κ c, t))
    (hm : IsSeamPairing (stateMate (actMate D T J ν hJ J' ν' hJ' mate (a := a) (a' := a'))))
    (hm' : IsSeamPairing (stateMate (actMate D T J' ν' hJ' J ν hJ mate' (a := a') (a' := a))))
    (hχ : (stateSurface hm (ActJoin D T J ν hJ J' ν' hJ' fun _ _ => False)).eulerChar = 0)
    (hχ' : (stateSurface hm' (ActJoin D T J' ν' hJ' J ν hJ fun _ _ => False)).eulerChar = 0) :
    (DisCob.ofSurface (stateSurface hm (ActJoin D T J ν hJ J' ν' hJ' fun _ _ => False)) :
        stateObject R ω (D.composite (withActive L T) J ν hJ) a ⟶
          stateObject R ω (D.composite (withActive L' T) J' ν' hJ') a') ≫
        DisCob.ofSurface (stateSurface hm' (ActJoin D T J' ν' hJ' J ν hJ fun _ _ => False)) =
      𝟙 _ := by
  have h₁₃ : IsSeamPairing (stateMate (actMate D T J ν hJ J ν hJ (Sum.elim inr inl)
      (a := a) (a' := a))) := by
    rw [actMate_vertical]
    exact (D.composite (withActive L T) J ν hJ).toCode.1.isSeamPairing_saddleMate _ a a
  have e := isHomeomorphic_product_actSurface hL h₁₃
  have key := isHomeomorphic_comp (h₁₂ := hm) (h₂₃ := hm') (h₁₃ := h₁₃)
    (follows_actMate hout (fun y => (hout y).symm) (fun {c} hc t => ?_) fun {c} hc t => ?_)
    joinsFactor_actJoin ?_
    ((connects_actSurface hm hL hL').comp (connects_actSurface hm' hL' hL)) ?_
  · rw [SplitSlide.ofSurface_comp (DisorientedSurface.IsHomeomorphic.rfl' _)]
    exact (congrArg DisCob.ofCobordism (Quotient.sound (key.symm.trans e))).trans
      DisCob.ofSurface_product
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := h c t hc
    have hc' := (hκ c).2 hc
    exact ⟨inr (holeMark D T J ν hJ a hc t), .up (y := holeMark D T J' ν' hJ' a' hc' t)
      (actMate_eq (n₀ := inl (c, t)) (n₁ := inr (κ c, t)) hc h₁ hc'
        (fun w => holeMarkOr_left w hc t) fun w => holeMarkOr_right w hc' t)
      (.upper (actMate_eq (n₀ := inl (κ c, t)) (n₁ := inr (c, t)) hc' h₃ hc
        (fun w => holeMarkOr_left w hc' t) fun w => holeMarkOr_right w hc t)),
      actMate_eq (n₀ := inl (c, t)) (n₁ := inr (c, t)) hc rfl hc (fun w => holeMarkOr_left w hc t)
        fun w => holeMarkOr_right w hc t⟩
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := h c t hc
    have hc' := (hκ c).2 hc
    exact ⟨inl (holeMark D T J ν hJ a hc t), .down (y := holeMark D T J' ν' hJ' a' hc' t)
      (actMate_eq (n₀ := inr (c, t)) (n₁ := inl (κ c, t)) hc h₄ hc'
        (fun w => holeMarkOr_right w hc t) fun w => holeMarkOr_left w hc' t)
      (.lower (actMate_eq (n₀ := inr (κ c, t)) (n₁ := inl (c, t)) hc' h₂ hc
        (fun w => holeMarkOr_right w hc' t) fun w => holeMarkOr_left w hc t)),
      actMate_eq (n₀ := inr (c, t)) (n₁ := inl (c, t)) hc rfl hc (fun w => holeMarkOr_right w hc t)
        fun w => holeMarkOr_left w hc t⟩
  · rintro ⟨⟨k, hk⟩, t⟩
    obtain ⟨c | y, rfl⟩ := (holeCrossing L' T).symm.surjective k
    · obtain ⟨c, rfl⟩ := κ.surjective c
      have hc' := (isDisorientedAt_holeCrossing D T J' ν' hJ' _).1 hk
      have hc := (hκ c).1 hc'
      exact .inl ⟨holeMark D T J ν hJ a hc t, actMate_eq (n₀ := inr (κ c, t)) (n₁ := inl (c, t)) hc'
        (h c t hc).2.1 hc (fun w => holeMarkOr_right w hc' t) fun w => holeMarkOr_left w hc t⟩
    · obtain ⟨_, e⟩ := actMate_outside_right (J := J) (ν := ν) (hJ := hJ) (mate := mate) hout y hk t
      exact .inl ⟨_, e⟩
  · rw [DisorientedSurface.eulerChar_comp, hχ, hχ', add_zero]
    exact (e.eulerChar_eq.trans (DisorientedSurface.eulerChar_product _)).le

end Vertical

section Turned

/-- A strand of a smoothed picture leads from a marked point to an end of the disk without passing a
mark. -/
inductive LeadsOut {s : List Bool} (L : OrientedTangleDiagram s) (v : L.State) :
    ArcEnd (Fin L.numCrossings) (fun _ => 4) s.length → Prop
  /-- By one arc. -/
  | arc {x q} (h : L.arcs.pair x = inl q) : LeadsOut L v x
  /-- On along the arc of a crossing that is smoothed along the directions. -/
  | pass {x c p} (h : L.arcs.pair x = inr ⟨c, p⟩) (hc : ¬IsDisorientedIn L v c)
    (h' : LeadsOut L v (inr ⟨c, (crossingSmoothing (L.oddOver c) (v c)).pair p⟩)) : LeadsOut L v x

variable {L L' : OrientedTangleDiagram s₀}
  {m : ℕ} {J : D.PieceRegion (withActive L T) → Fin m}
  {ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T)}
  {hJ : D.IsRegionGluing (withActive L T) J}
  {m' : ℕ} {J' : D.PieceRegion (withActive L' T) → Fin m'}
  {ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T)}
  {hJ' : D.IsRegionGluing (withActive L' T) J'}
  {a : Fin (D.composite (withActive L T) J ν hJ).numCrossings → Bool}
  {a' : Fin (D.composite (withActive L' T) J' ν' hJ').numCrossings → Bool}
  {mate : HoleMark L L' → HoleMark L L'}

/-- A function of the points of the composite that is constant between the marks takes at a point
from which a strand leads out of the hole the value of an end. -/
theorem exists_placeValue_of_leadsOut {β : Type*}
    {F : CodePoint (D.composite (withActive L T) J ν hJ).toCode → β}
    (hF : ∀ y, F (inl ((D.composite (withActive L T) J ν hJ).toCode.1.edge y)) = F (inl y))
    (hs : ∀ y, F (inl ((D.composite (withActive L T) J ν hJ).toCode.1.markStop
      (D.composite (withActive L T) J ν hJ).toCode.2 a y)) = F (inl y)) {x}
    (hx : LeadsOut L (holeState L T a) x) :
    ∃ q, placeValue F (inr ⟨0, inl q⟩) = placeValue F (inr ⟨0, x⟩) := by
  have arc : ∀ {x y}, L.arcs.pair x = y → placeValue F (inr ⟨0, y⟩) = placeValue F (inr ⟨0, x⟩) :=
    fun {x y} h => (congrArg (fun x => placeValue F (inr ⟨0, x⟩)) h).symm.trans
      (placeValue_pair hF x)
  induction hx with
  | arc h => exact ⟨_, arc h⟩
  | @pass x c p h hc _ ih =>
    obtain ⟨q, hq⟩ := ih
    have hd := mt (isDisorientedAt_holeCrossing D T J ν hJ c).1 hc
    exact ⟨q, hq.trans (((placeValue_holeDart hF c _).trans
      ((congrArg (fun y => F (inl y)) ((smooth_holeCrossing (a := a) c p).symm.trans
        (if_neg hd).symm)).trans ((hs _).trans (placeValue_holeDart hF c p).symm))).trans (arc h))⟩

/-- A point from which a strand leads out of the hole lies on one region with a point of the other
end. -/
theorem exists_mk_eq_of_leadsOut {c : Fin L'.numCrossings} {p : Fin 4}
    (h : LeadsOut L' (holeState L' T a') (inr ⟨c, p⟩)) :
    ∃ u, Quot.mk (PointStep (actMate D T J ν hJ J' ν' hJ' mate (a := a) (a' := a'))
      (ActJoin D T J ν hJ J' ν' hJ' fun _ _ => False))
        (inr (inl ((holeCrossing L' T).symm (inl c), p))) = Quot.mk _ (inl u) := by
  let F := fun v : CodePoint (D.composite (withActive L' T) J' ν' hJ').toCode =>
    Quot.mk (PointStep (actMate D T J ν hJ J' ν' hJ' mate (a := a) (a' := a'))
      (ActJoin D T J ν hJ J' ν' hJ' fun _ _ => False)) (inr v)
  have hF : ∀ y, F (inl ((D.composite (withActive L' T) J' ν' hJ').toCode.1.edge y)) = F (inl y) :=
    fun y => (Quot.sound (.inl rfl)).symm
  obtain ⟨q, hq⟩ := exists_placeValue_of_leadsOut hF (a := a')
    (fun y => (Quot.sound (.inr (.inl rfl))).symm) h
  let z := (inr ⟨0, q⟩ : ArcEnd (Fin (d + 1)) (fun j => (withActiveString s₀ ss j).length) 0)
  obtain ⟨u, hu⟩ := exists_isAtPlace D (withActive L T) J ν hJ (inl z)
  obtain ⟨v, hv⟩ := exists_isAtPlace D (withActive L' T) J' ν' hJ' (inl z)
  refine ⟨u, ?_⟩
  have e : F v = F (inl ((holeCrossing L' T).symm (inl c), p)) :=
    (placeValue_eq hF hv).symm.trans ((placeValue_congr hF (curveSetoid_seam _ _ _)).trans
      (hq.trans (placeValue_holeDart hF c p)))
  exact e.symm.trans (Quot.sound (.inr (.inr (.inr (.inl ⟨u, v, z, rfl, rfl,
    (isAtMarkedPoint_iff u z).2 hu, (isAtMarkedPoint_iff v z).2 hv⟩))))).symm

/-- The seams in the hole turn back between two crossings of either diagram. -/
structure TurnsBack (x : Bool → Fin L.numCrossings) (x' : Bool → Fin L'.numCrossings)
    (mate : HoleMark L L' → HoleMark L L') : Prop where
  /-- At the lower end. -/
  lower e t : mate (inl (x e, t)) = inl (x !e, !t)
  /-- At the upper end. -/
  upper e t : mate (inr (x' e, t)) = inr (x' !e, !t)

variable {x : Bool → Fin L.numCrossings} {x' : Bool → Fin L'.numCrossings}
  (hx : ∀ c, IsDisorientedIn L (holeState L T a) c ↔ ∃ e, x e = c)
  (hx' : ∀ c, IsDisorientedIn L' (holeState L' T a') c ↔ ∃ e, x' e = c)

include hx in
theorem TurnsBack.actMate_lower (h : TurnsBack x x' mate) (e t) :
    actMate D T J ν hJ J' ν' hJ' mate (a' := a')
      (inl (holeMark D T J ν hJ a ((hx (x e)).2 ⟨e, rfl⟩) t)) =
        inl (holeMark D T J ν hJ a ((hx (x !e)).2 ⟨!e, rfl⟩) !t) :=
  actMate_eq (n₀ := inl (x e, t)) (n₁ := inl (x !e, !t)) ((hx _).2 ⟨_, rfl⟩) (h.lower e t)
    ((hx _).2 ⟨_, rfl⟩) (fun w => holeMarkOr_left w ((hx _).2 ⟨_, rfl⟩) t)
    fun w => holeMarkOr_left w ((hx _).2 ⟨_, rfl⟩) _

include hx' in
theorem TurnsBack.actMate_upper (h : TurnsBack x x' mate) (e t) :
    actMate D T J ν hJ J' ν' hJ' mate (a := a)
      (inr (holeMark D T J' ν' hJ' a' ((hx' (x' e)).2 ⟨e, rfl⟩) t)) =
        inr (holeMark D T J' ν' hJ' a' ((hx' (x' !e)).2 ⟨!e, rfl⟩) !t) :=
  actMate_eq (n₀ := inr (x' e, t)) (n₁ := inr (x' !e, !t)) ((hx' _).2 ⟨_, rfl⟩) (h.upper e t)
    ((hx' _).2 ⟨_, rfl⟩) (fun w => holeMarkOr_right w ((hx' _).2 ⟨_, rfl⟩) t)
    fun w => holeMarkOr_right w ((hx' _).2 ⟨_, rfl⟩) _

/-- Labels by which seams that turn back are told apart: the marks in the hole have two, the others
have none. -/
def markLabel (x : Bool → Fin L.numCrossings)
    (y : RecordMark (D.composite (withActive L T) J ν hJ) a) : Option Bool :=
  Sum.elim (fun c => some (decide (c = x true) ^^ y.2)) (fun _ => none) (holeCrossing L T y.1.1)

theorem markLabel_holeMark (hne : x false ≠ x true) (e t : Bool) (hc) :
    markLabel x (holeMark D T J ν hJ a (c := x e) hc t) = some (e ^^ t) := by
  simp only [markLabel, Equiv.apply_symm_apply, Sum.elim_inl]
  cases e <;> simp [hne]

theorem markLabel_outside (y hy t) :
    markLabel (J := J) (ν := ν) (hJ := hJ) (a := a) x (⟨(holeCrossing L T).symm (inr y), hy⟩, t) =
      none := by
  simp [markLabel]

include hx hx' in
/-- Seams that turn back in the hole keep the labels. -/
theorem TurnsBack.apply_actMate (h : TurnsBack x x' mate) (hout : AgreesOutside L L' T a a')
    (hne : x false ≠ x true) (hne' : x' false ≠ x' true) {g g' : Option Bool → Option Bool}
    (hg : g none = g' none) (n) :
    Sum.elim (fun y => g (markLabel x y)) (fun y => g' (markLabel x' y))
        (actMate D T J ν hJ J' ν' hJ' mate (a := a) (a' := a') n) =
      Sum.elim (fun y => g (markLabel x y)) (fun y => g' (markLabel x' y)) n := by
  have hxor : ∀ e t : Bool, ((!e) ^^ !t) = (e ^^ t) := by decide
  rcases n with ⟨⟨k, hk⟩, t⟩ | ⟨⟨k, hk⟩, t⟩
  · obtain ⟨c | y, rfl⟩ := (holeCrossing L T).symm.surjective k
    · obtain ⟨e, rfl⟩ := (hx c).1 ((isDisorientedAt_holeCrossing D T J ν hJ c).1 hk)
      refine (congrArg (Sum.elim _ _) (h.actMate_lower hx e t)).trans (congrArg g ?_)
      rw [markLabel_holeMark hne, markLabel_holeMark hne _ _ ((hx _).2 ⟨e, rfl⟩), hxor]
    · obtain ⟨hy, e⟩ := actMate_outside_left (J' := J') (ν' := ν') (hJ' := hJ') (mate := mate)
        hout y hk t
      exact (congrArg (Sum.elim _ _) e).trans (((congrArg g' (markLabel_outside y hy t)).trans
        hg.symm).trans (congrArg g (markLabel_outside y hk t)).symm)
  · obtain ⟨c | y, rfl⟩ := (holeCrossing L' T).symm.surjective k
    · obtain ⟨e, rfl⟩ := (hx' c).1 ((isDisorientedAt_holeCrossing D T J' ν' hJ' c).1 hk)
      refine (congrArg (Sum.elim _ _) (h.actMate_upper hx' e t)).trans (congrArg g' ?_)
      rw [markLabel_holeMark hne', markLabel_holeMark hne' _ _ ((hx' _).2 ⟨e, rfl⟩), hxor]
    · obtain ⟨hy, e⟩ := actMate_outside_right (J := J) (ν := ν) (hJ := hJ) (mate := mate)
        hout y hk t
      exact (congrArg (Sum.elim _ _) e).trans (((congrArg g (markLabel_outside y hy t)).trans
        hg).trans (congrArg g' (markLabel_outside y hk t)).symm)

include hx hx' in
/-- Seams that turn back in the hole pair all marks. -/
theorem TurnsBack.isSeamPairing (h : TurnsBack x x' mate) (hout : AgreesOutside L L' T a a') :
    IsSeamPairing (stateMate (actMate D T J ν hJ J' ν' hJ' mate (a := a) (a' := a'))) := by
  refine isSeamPairing_stateMate ?_
  rintro (⟨⟨k, hk⟩, t⟩ | ⟨⟨k, hk⟩, t⟩)
  · obtain ⟨c | y, rfl⟩ := (holeCrossing L T).symm.surjective k
    · obtain ⟨e, rfl⟩ := (hx c).1 ((isDisorientedAt_holeCrossing D T J ν hJ c).1 hk)
      have h₁ := h.actMate_lower (J := J) (ν := ν) (hJ := hJ) (J' := J') (ν' := ν') (hJ' := hJ')
        (a' := a') hx e t
      have h₂ := h.actMate_lower (J := J) (ν := ν) (hJ := hJ) (J' := J') (ν' := ν') (hJ' := hJ')
        (a' := a') hx (!e) (!t)
      simp only [Bool.not_not] at h₂
      exact ⟨(congrArg _ h₁).trans h₂, congrArg (Sum.elim _ _) h₁⟩
    · obtain ⟨hy, e⟩ := actMate_outside_left (J' := J') (ν' := ν') (hJ' := hJ') (mate := mate)
        hout y hk t
      obtain ⟨_, e'⟩ := actMate_outside_right (J := J) (ν := ν) (hJ := hJ) (mate := mate)
        hout y hy t
      exact ⟨(congrArg _ e).trans e', congrArg (Sum.elim _ _) e⟩
  · obtain ⟨c | y, rfl⟩ := (holeCrossing L' T).symm.surjective k
    · obtain ⟨e, rfl⟩ := (hx' c).1 ((isDisorientedAt_holeCrossing D T J' ν' hJ' c).1 hk)
      have h₁ := h.actMate_upper (J := J) (ν := ν) (hJ := hJ) (J' := J') (ν' := ν') (hJ' := hJ')
        (a := a) hx' e t
      have h₂ := h.actMate_upper (J := J) (ν := ν) (hJ := hJ) (J' := J') (ν' := ν') (hJ' := hJ')
        (a := a) hx' (!e) (!t)
      simp only [Bool.not_not] at h₂
      exact ⟨(congrArg _ h₁).trans h₂, congrArg (Sum.elim _ _) h₁⟩
    · obtain ⟨hy, e⟩ := actMate_outside_right (J := J) (ν := ν) (hJ := hJ) (mate := mate)
        hout y hk t
      obtain ⟨_, e'⟩ := actMate_outside_left (J' := J') (ν' := ν') (hJ' := hJ') (mate := mate)
        hout y hy t
      exact ⟨(congrArg _ e).trans e', (congrArg (Sum.elim _ _) e).trans (Bool.not_not t).symm⟩

end Turned

section TurnedTwice

variable {R : Type} [CommRing R] {ω : Rˣ}
  {L₁ L₂ L₃ : OrientedTangleDiagram s₀}
  {m₁ : ℕ} {J₁ : D.PieceRegion (withActive L₁ T) → Fin m₁}
  {ν₁ : Fin (Fintype.card (D.SeamLoop (withActive L₁ T))) ≃ D.SeamLoop (withActive L₁ T)}
  {hJ₁ : D.IsRegionGluing (withActive L₁ T) J₁}
  {m₂ : ℕ} {J₂ : D.PieceRegion (withActive L₂ T) → Fin m₂}
  {ν₂ : Fin (Fintype.card (D.SeamLoop (withActive L₂ T))) ≃ D.SeamLoop (withActive L₂ T)}
  {hJ₂ : D.IsRegionGluing (withActive L₂ T) J₂}
  {m₃ : ℕ} {J₃ : D.PieceRegion (withActive L₃ T) → Fin m₃}
  {ν₃ : Fin (Fintype.card (D.SeamLoop (withActive L₃ T))) ≃ D.SeamLoop (withActive L₃ T)}
  {hJ₃ : D.IsRegionGluing (withActive L₃ T) J₃}
  {a₁ : Fin (D.composite (withActive L₁ T) J₁ ν₁ hJ₁).numCrossings → Bool}
  {a₂ : Fin (D.composite (withActive L₂ T) J₂ ν₂ hJ₂).numCrossings → Bool}
  {a₃ : Fin (D.composite (withActive L₃ T) J₃ ν₃ hJ₃).numCrossings → Bool}
  {mate₁₂ : HoleMark L₁ L₂ → HoleMark L₁ L₂} {mate₂₃ : HoleMark L₂ L₃ → HoleMark L₂ L₃}
  {mate₁₃ : HoleMark L₁ L₃ → HoleMark L₁ L₃}

/-- **Seams that turn back twice** give the surface whose seams turn back, up to the factor of the
two seams that close up at the middle state, around discs on the sides `b`. -/
theorem comp_eq_smul_of_turned (hout₁₂ : AgreesOutside L₁ L₂ T a₁ a₂)
    (hout₂₃ : AgreesOutside L₂ L₃ T a₂ a₃) (hL₁ : IsEmpty (L₁.smoothing (holeState L₁ T a₁)).Loop)
    (hL₂ : IsEmpty (L₂.smoothing (holeState L₂ T a₂)).Loop)
    (hL₃ : IsEmpty (L₃.smoothing (holeState L₃ T a₃)).Loop)
    {x₁ : Bool → Fin L₁.numCrossings} {x₂ : Bool → Fin L₂.numCrossings}
    {x₃ : Bool → Fin L₃.numCrossings}
    (hx₁ : ∀ c, IsDisorientedIn L₁ (holeState L₁ T a₁) c ↔ ∃ e, x₁ e = c)
    (hx₂ : ∀ c, IsDisorientedIn L₂ (holeState L₂ T a₂) c ↔ ∃ e, x₂ e = c)
    (hx₃ : ∀ c, IsDisorientedIn L₃ (holeState L₃ T a₃) c ↔ ∃ e, x₃ e = c)
    (hne₁ : x₁ false ≠ x₁ true) (hne₂ : x₂ false ≠ x₂ true) (hne₃ : x₃ false ≠ x₃ true)
    (t₁₂ : TurnsBack x₁ x₂ mate₁₂) (t₂₃ : TurnsBack x₂ x₃ mate₂₃)
    (t₁₃ : TurnsBack x₁ x₃ mate₁₃) {b : Bool}
    (hb : ∀ e p, L₂.start (inr ⟨x₂ e, p + 1⟩) = !b →
      LeadsOut L₂ (holeState L₂ T a₂) (inr ⟨x₂ e, p⟩))
    (h₁₂ : IsSeamPairing (stateMate (actMate D T J₁ ν₁ hJ₁ J₂ ν₂ hJ₂ mate₁₂ (a := a₁) (a' := a₂))))
    (h₂₃ : IsSeamPairing (stateMate (actMate D T J₂ ν₂ hJ₂ J₃ ν₃ hJ₃ mate₂₃ (a := a₂) (a' := a₃))))
    (h₁₃ : IsSeamPairing (stateMate (actMate D T J₁ ν₁ hJ₁ J₃ ν₃ hJ₃ mate₁₃ (a := a₁) (a' := a₃))))
    (hχ₁₂ : (stateSurface h₁₂ (ActJoin D T J₁ ν₁ hJ₁ J₂ ν₂ hJ₂ fun _ _ => False)).eulerChar = 0)
    (hχ₂₃ : (stateSurface h₂₃ (ActJoin D T J₂ ν₂ hJ₂ J₃ ν₃ hJ₃ fun _ _ => False)).eulerChar = 0) :
    (stateSurface h₁₃ (ActJoin D T J₁ ν₁ hJ₁ J₃ ν₃ hJ₃ fun _ _ => False)).eulerChar = 0 ∧
      (DisCob.ofSurface (stateSurface h₁₂ (ActJoin D T J₁ ν₁ hJ₁ J₂ ν₂ hJ₂ fun _ _ => False)) :
        stateObject R ω (D.composite (withActive L₁ T) J₁ ν₁ hJ₁) a₁ ⟶
          stateObject R ω (D.composite (withActive L₂ T) J₂ ν₂ hJ₂) a₂) ≫
        DisCob.ofSurface (stateSurface h₂₃ (ActJoin D T J₂ ν₂ hJ₂ J₃ ν₃ hJ₃ fun _ _ => False)) =
      (((if b then ω else ω⁻¹ : Rˣ) ^ 2 : Rˣ) : R) •
        DisCob.ofSurface (stateSurface h₁₃ (ActJoin D T J₁ ν₁ hJ₁ J₃ ν₃ hJ₃ fun _ _ => False)) := by
  have hχ : ((stateSurface h₁₂ (ActJoin D T J₁ ν₁ hJ₁ J₂ ν₂ hJ₂ fun _ _ => False)).comp
      (stateSurface h₂₃ (ActJoin D T J₂ ν₂ hJ₂ J₃ ν₃ hJ₃ fun _ _ => False))).eulerChar = 0 := by
    rw [DisorientedSurface.eulerChar_comp, hχ₁₂, hχ₂₃, add_zero]
  have key := ofSurface_comp_eq_smul (R := R) (ω := ω) (h₁₂ := h₁₂) (h₂₃ := h₂₃) (h₁₃ := h₁₃)
    (follows_actMate hout₁₂ hout₂₃ (fun {c} hc t => ?_) fun {c} hc t => ?_) joinsFactor_actJoin
    (markLabel x₂) (t₁₂.apply_actMate hx₁ hx₂ hout₁₂ hne₁ hne₂ (g := fun _ => none) (g' := id) rfl)
    (t₂₃.apply_actMate hx₂ hx₃ hout₂₃ hne₂ hne₃ (g := id) (g' := fun _ => none) rfl)
    (fun t => holeMark D T J₂ ν₂ hJ₂ a₂ ((hx₂ (x₂ false)).2 ⟨false, rfl⟩) t)
    (fun t => (markLabel_holeMark hne₂ _ t _).trans (congrArg some (Bool.false_xor t))) ?_ b
    (fun t => ?_) ((connects_actSurface h₁₂ hL₁ hL₂).comp (connects_actSurface h₂₃ hL₂ hL₃)) ?_
  · exact ⟨key.1.trans hχ,
      (SplitSlide.ofSurface_comp (DisorientedSurface.IsHomeomorphic.rfl' _)).trans key.2⟩
  · obtain ⟨e, rfl⟩ := (hx₁ c).1 hc
    exact ⟨_, .lower (t₁₂.actMate_lower hx₁ e t), t₁₃.actMate_lower hx₁ e t⟩
  · obtain ⟨e, rfl⟩ := (hx₃ c).1 hc
    exact ⟨_, .upper (t₂₃.actMate_upper hx₃ e t), t₁₃.actMate_upper hx₃ e t⟩
  · rintro ⟨⟨k, hk⟩, t⟩
    obtain ⟨c | y, rfl⟩ := (holeCrossing L₂ T).symm.surjective k
    · obtain ⟨e, rfl⟩ := (hx₂ c).1 ((isDisorientedAt_holeCrossing D T J₂ ν₂ hJ₂ c).1 hk)
      cases e
      · exact .inr ⟨t, .inl rfl⟩
      · exact .inr ⟨!t, .inr (t₁₂.actMate_upper hx₂ true t)⟩
    · obtain ⟨_, e⟩ := actMate_outside_right (J := J₁) (ν := ν₁) (hJ := hJ₁) (mate := mate₁₂)
        hout₁₂ y hk t
      exact .inl (.inl ⟨_, e⟩)
  · obtain ⟨p, ht, hp⟩ := exists_dart_start L₂ (x₂ false) (!t) (!b)
    obtain ⟨u, hu⟩ := exists_mk_eq_of_leadsOut (J := J₁) (ν := ν₁) (hJ := hJ₁) (a := a₁)
      (J' := J₂) (ν' := ν₂) (hJ' := hJ₂) (mate := mate₁₂) (hb false p hp)
    refine ⟨u, (congrArg (Quot.mk _) ?_).trans hu⟩
    exact markPoint_right_eq ((out_holeDart D T J₂ ν₂ hJ₂ (x₂ false, p)).trans ht)
      ((out_holeDart D T J₂ ν₂ hJ₂ (x₂ false, (show ZMod 4 from p) + 1)).trans hp)
  · rw [hχ]
    exact (connects_actSurface h₁₃ hL₁ hL₃).eulerChar_le.trans (neg_nonpos.2 (abs_nonneg _))

end TurnedTwice

section TurnedBack

variable {R : Type} [CommRing R] {ω : Rˣ} {L L' : OrientedTangleDiagram s₀}
  {m : ℕ} {J : D.PieceRegion (withActive L T) → Fin m}
  {ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T)}
  {hJ : D.IsRegionGluing (withActive L T) J}
  {m' : ℕ} {J' : D.PieceRegion (withActive L' T) → Fin m'}
  {ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T)}
  {hJ' : D.IsRegionGluing (withActive L' T) J'}
  {a : Fin (D.composite (withActive L T) J ν hJ).numCrossings → Bool}
  {a' : Fin (D.composite (withActive L' T) J' ν' hJ').numCrossings → Bool}
  {mate : HoleMark L L' → HoleMark L L'} {mate' : HoleMark L' L → HoleMark L' L}

/-- **Seams that turn back forth and back** give the identity if the fringes of the two states are
on different sides of the arcs along which the seams turn. -/
theorem comp_eq_id_of_turned (hout : AgreesOutside L L' T a a')
    (hL : IsEmpty (L.smoothing (holeState L T a)).Loop)
    (hL' : IsEmpty (L'.smoothing (holeState L' T a')).Loop)
    {x : Bool → Fin L.numCrossings} {x' : Bool → Fin L'.numCrossings}
    (hx : ∀ c, IsDisorientedIn L (holeState L T a) c ↔ ∃ e, x e = c)
    (hx' : ∀ c, IsDisorientedIn L' (holeState L' T a') c ↔ ∃ e, x' e = c)
    (hne : x false ≠ x true) (hne' : x' false ≠ x' true)
    (t : TurnsBack x x' mate) (t' : TurnsBack x' x mate') {b : Bool}
    (hb : ∀ e p, L.start (inr ⟨x e, p + 1⟩) = b → LeadsOut L (holeState L T a) (inr ⟨x e, p⟩))
    (hb' : ∀ e p, L'.start (inr ⟨x' e, p + 1⟩) = !b →
      LeadsOut L' (holeState L' T a') (inr ⟨x' e, p⟩))
    (hm : IsSeamPairing (stateMate (actMate D T J ν hJ J' ν' hJ' mate (a := a) (a' := a'))))
    (hm' : IsSeamPairing (stateMate (actMate D T J' ν' hJ' J ν hJ mate' (a := a') (a' := a))))
    (hχ : (stateSurface hm (ActJoin D T J ν hJ J' ν' hJ' fun _ _ => False)).eulerChar = 0)
    (hχ' : (stateSurface hm' (ActJoin D T J' ν' hJ' J ν hJ fun _ _ => False)).eulerChar = 0) :
    (DisCob.ofSurface (stateSurface hm (ActJoin D T J ν hJ J' ν' hJ' fun _ _ => False)) :
        stateObject R ω (D.composite (withActive L T) J ν hJ) a ⟶
          stateObject R ω (D.composite (withActive L' T) J' ν' hJ') a') ≫
        DisCob.ofSurface (stateSurface hm' (ActJoin D T J' ν' hJ' J ν hJ fun _ _ => False)) =
      𝟙 _ := by
  let f := fun y : Fin L.numCrossings × Bool => (if y.1 = x true then x false else x true, !y.2)
  have hf : ∀ e t, f (x e, t) = (x !e, !t) := by
    rintro (_ | _) t
    exacts [Prod.ext (if_neg hne) rfl, Prod.ext (if_pos rfl) rfl]
  have tf : TurnsBack x x (Sum.map f f) :=
    ⟨fun e t => congrArg inl (hf e t), fun e t => congrArg inr (hf e t)⟩
  have hp := tf.isSeamPairing (J := J) (ν := ν) (hJ := hJ) (J' := J) (ν' := ν) (hJ' := hJ) hx hx
    fun _ => rfl
  obtain ⟨hχp, e⟩ := comp_eq_smul_of_turned (R := R) (ω := ω) hout (fun y => (hout y).symm)
    hL hL' hL hx hx' hx hne hne' hne t t' tf hb' hm hm' hp hχ hχ'
  obtain ⟨-, e'⟩ := comp_eq_smul_of_turned (R := R) (ω := ω) (b := !b) (fun _ => rfl) (fun _ => rfl)
    hL hL hL hx hx hx hne hne hne tf tf tf (by simpa using hb) hp hp hp hχp hχp
  have := (isCylinders_actSurface hp hL hL hχp).isIso (R := R) (ω := ω)
    (exists_markPotential _ (D.composite (withActive L T) J ν hJ).toCode.2 a)
    (exists_markPotential _ (D.composite (withActive L T) J ν hJ).toCode.2 a)
  have e₁ := (cancel_epi _).1 (e'.trans ((Linear.comp_smul _ _ _ _ _ (𝟙 _)).trans
    (congrArg _ (Category.comp_id _))).symm)
  rw [e, e₁, smul_smul, ← Units.val_mul, ← mul_pow]
  cases b <;> simp

end TurnedBack

end FurtherTheory

end
