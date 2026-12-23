/-
The surface with minimal seams from a state to itself.
-/
import Canon.Lemmas.ClarkMorrisonWalker.SaddleSelf
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.ActSeams
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.SlideIso

/-!
# The identity as a surface with minimal seams

From a state to itself, the surface with vertical seams is the identity cylinder if the state has no
circle in the hole: every strand in the hole leads to its boundary or to a mark, so that each point
lies on one region with its copy.

## Main results

* `ClarkMorrisonWalker.stateSurface_isHomeomorphic_of_join`: surfaces with the same regions.
* `FurtherTheory.isSeamSurface_id`.
-/

noncomputable section

namespace ClarkMorrisonWalker

open Diagram Diagram.PD Sum

/-- Two surfaces with the same seams are homeomorphic if the joins of each lie on its regions in
the other. -/
theorem ofJoins_isHomeomorphic_of_join {S T : DisorientedSmoothing}
    {mate : EndMark S T → EndMark S T} (h : IsSeamPairing mate)
    {j j' : Piece S ⊕ Piece T → Piece S ⊕ Piece T → Prop}
    (hj : ∀ a b, j a b → (DisorientedSurface.ofJoins h j').regionOf (endPiece h.seamOf a) =
      (DisorientedSurface.ofJoins h j').regionOf (endPiece h.seamOf b))
    (hj' : ∀ a b, j' a b → (DisorientedSurface.ofJoins h j).regionOf (endPiece h.seamOf a) =
      (DisorientedSurface.ofJoins h j).regionOf (endPiece h.seamOf b)) :
    (DisorientedSurface.ofJoins h j).IsHomeomorphic (DisorientedSurface.ofJoins h j') := by
  let e : Quot (JoinStep h.seamOf j) ≃ Quot (JoinStep h.seamOf j') :=
    { toFun := Quot.lift (Quot.mk _) (by
        rintro _ _ (hp | ⟨a, b, hab, rfl, rfl⟩)
        exacts [Quot.sound (.inl hp), hj a b hab])
      invFun := Quot.lift (Quot.mk _) (by
        rintro _ _ (hp | ⟨a, b, hab, rfl, rfl⟩)
        exacts [Quot.sound (.inl hp), hj' a b hab])
      left_inv := Quot.ind fun _ => rfl
      right_inv := Quot.ind fun _ => rfl }
  refine ⟨Equiv.refl _, e, fun _ => rfl, fun p => by rcases p with c | c | ⟨z, b⟩ <;> rfl,
    fun r => ?_, fun _ => rfl⟩
  refine congrArg (fun n : ℕ => (2 : ℤ) - n) (Nat.card_congr (Quot.congr
    (Equiv.subtypeEquivRight fun p => ?_) fun _ _ => Iff.rfl))
  exact ⟨fun h => e.injective h, fun h => congrArg e h⟩

variable {D D' : PD} {o : D.Orientation} {o' : D'.Orientation} {s : D.State} {s' : D'.State}
  {mate : D.StateMark o s ⊕ D'.StateMark o' s' → D.StateMark o s ⊕ D'.StateMark o' s'}

/-- Two surfaces between states with the same seams are homeomorphic if the joins of each lie on
one region in the other. -/
theorem stateSurface_isHomeomorphic_of_join (h : IsSeamPairing (stateMate mate))
    {j j' : TwoPoint D D' → TwoPoint D D' → Prop}
    (hj : ∀ p q, j p q → Quot.mk (PointStep mate j') p = Quot.mk _ q)
    (hj' : ∀ p q, j' p q → Quot.mk (PointStep mate j) p = Quot.mk _ q) :
    (stateSurface h j).IsHomeomorphic (stateSurface h j') := by
  have key : ∀ {j : TwoPoint D D' → TwoPoint D D' → Prop} {p q a b},
      Quot.mk (PointStep mate j) p = Quot.mk _ q →
      LiftRel (D.LiesOnPiece o s) (D'.LiesOnPiece o' s') p a →
      LiftRel (D.LiesOnPiece o s) (D'.LiesOnPiece o' s') q b →
      (stateSurface h j).regionOf (endPiece h.seamOf a) =
        (stateSurface h j).regionOf (endPiece h.seamOf b) := fun {j p q a b} hpq ha hb =>
    (congrArg (stateSurface h j).regionOf (pointPiece_eq h ha)).symm.trans
      ((congrArg (Quot.lift (fun p => (stateSurface h j).regionOf (pointPiece h p)) fun _ _ =>
        mk_pointPiece_step h j _ fun p q _ _ hj ha hb => ⟨p, q, hj, ha, hb⟩) hpq).trans
          (congrArg (stateSurface h j).regionOf (pointPiece_eq h hb)))
  exact ofJoins_isHomeomorphic_of_join h (fun a b ⟨p, q, hpq, ha, hb⟩ => key (hj p q hpq) ha hb)
    fun a b ⟨p, q, hpq, ha, hb⟩ => key (hj' p q hpq) ha hb

end ClarkMorrisonWalker

namespace FurtherTheory

open BarNatan BarNatan.ArcDiagram Diagram Diagram.PD _root_.ClarkMorrisonWalker CategoryTheory Sum
open Relation (EqvGen)

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) []}
  {L : OrientedTangleDiagram s₀} {T : ∀ j, OrientedTangleDiagram (ss j)}
  {m : ℕ} {J : D.PieceRegion (withActive L T) → Fin m}
  {ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T)}
  {hJ : D.IsRegionGluing (withActive L T) J}
  {a : Fin (D.composite (withActive L T) J ν hJ).numCrossings → Bool}

/-- Vertical seams in the hole stay on the strands of a picture without circles. -/
theorem staysOnStrands_vertical {v : L.State} (hv : IsEmpty (L.smoothing v).Loop) :
    StaysOnStrands L L v v (Sum.elim inr inl) := by
  let r := _root_.ClarkMorrisonWalker.StrandStep L L v v
  have key : ∀ x, EqvGen r (inl x) (inr x) := by
    obtain ⟨f, -, h⟩ := exists_loopValue L v
      (fun x => (Quot.mk r (inl x), Quot.mk r (inr x))) (fun l => (hv.false (inl l)).elim)
      (fun x => Prod.ext (Quot.sound (.arc x)).symm (Quot.sound (.arc' x)).symm)
      fun c p => Prod.ext (Quot.sound (.smooth c p)).symm (Quot.sound (.smooth' c p)).symm
    intro x
    obtain ⟨q, hq⟩ := (h x).resolve_right fun ⟨γ, _⟩ => hv.false γ
    refine Quot.eqvGen_exact ?_
    exact (congrArg Prod.fst hq).symm.trans ((Quot.sound (.glue q)).trans (congrArg Prod.snd hq))
  rintro (⟨c, t⟩ | ⟨c, t⟩) _ ⟨hc, p, rfl, hp⟩
  · exact ⟨inr (inr ⟨c, p⟩), ⟨hc, p, rfl, hp⟩, key _⟩
  · exact ⟨inl (inr ⟨c, p⟩), ⟨hc, p, rfl, hp⟩, .symm _ _ (key _)⟩

/-- With vertical seams in the hole all seams from a state to itself are vertical. -/
theorem actMate_vertical :
    actMate D T J ν hJ J ν hJ (Sum.elim inr inl) (a := a) (a' := a) =
      (D.composite (withActive L T) J ν hJ).toCode.1.saddleMate _ a a := by
  funext n
  rcases n with ⟨⟨c, hc⟩, t⟩ | ⟨⟨c, hc⟩, t⟩ <;>
    obtain ⟨x, rfl⟩ := (holeCrossing L T).symm.surjective c <;>
    rcases x with c | y <;>
    simp [actMate, holeMarkOr, saddleMate, markAt_eq_some hc, hc]

/-- **With vertical seams the surface from a state to itself is the product** if the state has no
circle in the hole. -/
theorem isHomeomorphic_product_actSurface (hL : IsEmpty (L.smoothing (holeState L T a)).Loop)
    (hm : IsSeamPairing (stateMate (actMate D T J ν hJ J ν hJ (Sum.elim inr inl)
      (a := a) (a' := a)))) :
    (stateSurface hm (ActJoin D T J ν hJ J ν hJ fun _ _ => False)).IsHomeomorphic
      (DisorientedSurface.product _) := by
  let C := (D.composite (withActive L T) J ν hJ).toCode
  suffices key : ∀ f (_ : f = C.1.saddleMate C.2 a a) (h : IsSeamPairing (stateMate f)),
      (stateSurface h (ActJoin D T J ν hJ J ν hJ fun _ _ => False)).IsHomeomorphic
        (DisorientedSurface.product _) from key _ actMate_vertical hm
  rintro f rfl h
  refine .trans ?_ (SaddleSelf.saddleSurface_self C.1 C.2 a)
  refine stateSurface_isHomeomorphic_of_join h ?_ ?_
  · rintro p q (⟨u, v, z, rfl, rfl, hu, hv⟩ | ⟨x, rfl, rfl⟩ | ⟨_, _, h, -⟩)
    · refine Eq.trans ?_ (Quot.sound (.inr (.inr (.inr ⟨v, rfl, rfl⟩))))
      exact apply_eq_of_isAtPlace (fun w => Quot.mk (PointStep _ _) (inl w))
        (fun y => (Quot.sound (.inl rfl)).symm) ((isAtMarkedPoint_iff u z).1 hu)
        ((isAtMarkedPoint_iff v z).1 hv)
    · exact Quot.sound (.inr (.inr (.inr ⟨_, rfl, rfl⟩)))
    · exact h.elim
  · rintro _ _ ⟨u, rfl, rfl⟩
    let r := PointStep (C.1.saddleMate C.2 a a) (ActJoin D T J ν hJ J ν hJ fun _ _ => False)
    let E : CodePoint C → Prop := fun u => Quot.mk r (inl u) = Quot.mk r (inr u)
    have mark : ∀ y : C.1.Dart, C.1.IsDisorientedAt C.2 a y.1 → E (inl y) := fun y hy => by
      let x := C.1.markSide C.2 a ⟨y, hy⟩
      have e := mk_markPoint_mate (mate := C.1.saddleMate C.2 a a)
        (ActJoin D T J ν hJ J ν hJ fun _ _ => False) (inl x.1) x.2
      have hx : C.1.saddleMate C.2 a a (inl x.1) = inr x.1 := dif_pos hy
      rw [hx] at e
      have hd : (C.1.markDart C.2 a x).1 = y :=
        congrArg Subtype.val (C.1.markDart_markSide C.2 a ⟨y, hy⟩)
      exact (congrArg (fun d => E (inl d)) hd).mp e.symm
    obtain ⟨f, hf⟩ := exists_holeLoopValue (a := a) E
      (fun y => congrArg₂ (· = ·) (Quot.sound (.inl rfl)).symm (Quot.sound (.inl rfl)).symm)
      fun y => by
        have h₁ : (C.1.smooth a y).1 = y.1 := by unfold PD.smooth; split_ifs <;> rfl
        by_cases hy : C.1.IsDisorientedAt C.2 a y.1
        · exact propext (iff_of_true (mark _ (h₁ ▸ hy)) (mark y hy))
        · have e : C.1.markStop C.2 a y = C.1.smooth a y := if_neg hy
          rw [← e]
          exact congrArg₂ (· = ·) (Quot.sound (.inr (.inl rfl))).symm
            (Quot.sound (.inr (.inl rfl))).symm
    rcases hf u with ⟨x, rfl⟩ | ⟨z, u', hu', e⟩ | ⟨γ, -⟩
    · exact Quot.sound (.inr (.inr (.inr (.inr (.inl ⟨x, rfl, rfl⟩)))))
    · exact e.mp (Quot.sound (.inr (.inr (.inr (.inl ⟨u', u', z, rfl, rfl, hu', hu'⟩)))))
    · exact (hL.false γ).elim

/-- **From a state to itself the identity is the cylinder with minimal seams** if the state has no
circle in the hole. -/
theorem isSeamSurface_id {R : Type} [CommRing R] {ω : Rˣ}
    (hL : IsEmpty (L.smoothing (holeState L T a)).Loop) :
    IsSeamSurface D T J ν hJ J ν hJ a a
      (𝟙 (stateObject R ω (D.composite (withActive L T) J ν hJ) a)) := by
  have hm : IsSeamPairing (stateMate (actMate D T J ν hJ J ν hJ (Sum.elim inr inl)
      (a := a) (a' := a))) := by
    rw [actMate_vertical]
    exact (D.composite (withActive L T) J ν hJ).toCode.1.isSeamPairing_saddleMate _ a a
  have e := isHomeomorphic_product_actSurface hL hm
  exact isSeamSurface_iff.2 ⟨⟨rfl, hL, hL⟩, fun _ => rfl, _, ⟨staysOnStrands_vertical hL, hm,
    e.eulerChar_eq.trans (DisorientedSurface.eulerChar_product _)⟩, hm,
    ((congrArg DisCob.ofCobordism (Quotient.sound e)).trans DisCob.ofSurface_product).symm⟩

end FurtherTheory
