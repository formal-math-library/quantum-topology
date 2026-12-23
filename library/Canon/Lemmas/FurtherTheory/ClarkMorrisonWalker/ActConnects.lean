/-
The surfaces of interactions whose pictures have no circles connect their ends.
-/
import Canon.ClarkMorrisonWalker.StepSurface
import Canon.Lemmas.BarNatan.PlanarGenus
import Canon.Lemmas.BarNatan.ThroughClass
import Canon.Lemmas.ClarkMorrisonWalker.StateSurfaceColours
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.TightSaddle

/-!
# Surfaces of interactions that connect their ends

An interaction inside a diagram has, between two states, a surface that is a product outside its
hole.  If no state has a circle inside the hole, then every component of the surface meets both
ends: a strand in the hole leads to the boundary of the hole, where the two ends agree.

## Main results

* `FurtherTheory.connects_actSurface`: the surface of an interaction connects its ends.
* `FurtherTheory.exists_mem_range_upperComp_or`, `FurtherTheory.exists_mem_range_lowerComp_or`: the
  components that do not are those on circles in the hole.
-/

noncomputable section

namespace FurtherTheory

open BarNatan BarNatan.ArcDiagram Diagram Diagram.PD ClarkMorrisonWalker Function Sum

section Smoothing

variable {D D' : PD} {o : D.Orientation} {o' : D'.Orientation} {s : D.State} {s' : D'.State}
  {mate : D.StateMark o s ⊕ D'.StateMark o' s' → D.StateMark o s ⊕ D'.StateMark o' s'}
  {join : TwoPoint D D' → TwoPoint D D' → Prop} (h : IsSeamPairing (stateMate mate))

/-- The arc of a disoriented resolution leads to the other side of a mark. -/
theorem smooth_eq_markDart (d : {d : D.Dart // D.IsDisorientedAt o s d.1}) :
    D.smooth s d.1 = (D.markDart o s ((D.markSide o s d).1, !(D.markSide o s d).2)).1 := by
  conv_lhs => rw [← D.markDart_markSide o s d, markDart_eq_sideDart]
  rw [smooth_sideDart_of_isDisorientedAt (D.markSide o s d).1.1.2, markDart_eq_sideDart]

/-- The two ends of an arc of a smoothing are in one component. -/
theorem pointComponent_smooth (p : TwoPoint D D') :
    pointComponent (join := join) h
        (Sum.map (Sum.map (D.smooth s) id) (Sum.map (D'.smooth s') id) p) =
      pointComponent h p := by
  rcases p with (d | l) | (d | l)
  · by_cases hd : D.IsDisorientedAt o s d.1
    · refine Eq.trans (congrArg _ ?_) (pointComponent_flip h (inl (inl d)))
      simp [pointFlip, hd, markPoint, smooth_eq_markDart ⟨d, hd⟩]
    · refine (pointComponent_step h (.inr (.inl ?_))).symm
      simp [pointStop, markStop, hd]
  · rfl
  · by_cases hd : D'.IsDisorientedAt o' s' d.1
    · refine Eq.trans (congrArg _ ?_) (pointComponent_flip h (inr (inl d)))
      simp [pointFlip, hd, markPoint, smooth_eq_markDart ⟨d, hd⟩]
    · refine (pointComponent_step h (.inr (.inl ?_))).symm
      simp [pointStop, markStop, hd]
  · rfl

end Smoothing

section Composite

variable {d : ℕ} {ss : Fin d → List Bool} (D : OrientedPlanarArcCode (Fin d) ss [])
  (P : ∀ i, OrientedTangleDiagram (ss i)) {m : ℕ} (J : D.PieceRegion P → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop P)) ≃ D.SeamLoop P) (hJ : D.IsRegionGluing P J)

/-- The marked points of `D` and of the pieces in its holes. -/
abbrev PiecePoint : Type :=
  SubstEnd (Fin d) (fun i => (ss i).length) ([] : List Bool).length
    (fun i => Fin (P i).numCrossings) (fun _ _ => 4)

/-- Two marked points lie on one strand between crossings. -/
abbrev pieceSetoid : Setoid (PiecePoint P) :=
  curveSetoid (substArc_involutive D.toPlanarArcCode.toArcDiagram fun i => (P i).arcs)
    substSeam_involutive

/-- A point of the composite diagram lies on the strand through a marked point. -/
def IsAtPlace : CodePoint (D.composite P J ν hJ).toCode → PiecePoint P → Prop
  | inl y, w => (pieceSetoid D P).r w (dartPoint (fun i => (P i).toTangleDiagram) y)
  | inr n, w => ∃ δ, D.loopKind P ν n = inr δ ∧ Quotient.mk (pieceSetoid D P) w = δ.1

variable {P} in
/-- The place of a dart of a piece. -/
theorem dartPoint_piece (i : Fin d) (c : Fin (P i).numCrossings) (p : ZMod 4) :
    dartPoint (fun i => (P i).toTangleDiagram) (finSigmaFinEquiv ⟨i, c⟩, p) =
      inr ⟨i, inr ⟨c, p⟩⟩ :=
  congrArg (fun z : Σ i, Fin (P i).numCrossings => (inr ⟨z.1, inr ⟨z.2, p⟩⟩ : PiecePoint P))
    (finSigmaFinEquiv.symm_apply_apply (⟨i, c⟩ : Σ i, Fin (P i).numCrossings))

/-- There is a point of the composite diagram on every strand. -/
theorem exists_isAtPlace (w : PiecePoint P) : ∃ u, IsAtPlace D P J ν hJ u w := by
  by_cases h : ∃ x, (pieceSetoid D P).r x w ∧ substSeam x = x
  · obtain ⟨x, hx, hs⟩ := h
    obtain ⟨y, rfl⟩ : ∃ y, dartPoint (fun i => (P i).toTangleDiagram) y = x := by
      rcases x with (q | ⟨i, p⟩) | ⟨i, (p | ⟨c, p⟩)⟩
      · exact q.elim0
      · exact absurd hs inr_ne_inl
      · exact absurd hs inl_ne_inr
      · exact ⟨_, dartPoint_piece i c p⟩
    exact ⟨inl y, (pieceSetoid D P).symm hx⟩
  · push Not at h
    exact ⟨inr ((D.loopKind P ν).symm (inr ⟨Quotient.mk _ w, fun x hx => h x (Quotient.exact hx)⟩)),
      _, Equiv.apply_symm_apply _ _, rfl⟩

variable {D P J ν hJ}

/-- The dart at the other end of an arc of the composite diagram. -/
theorem dartPoint_edge (y : (D.composite P J ν hJ).toCode.1.Dart) :
    dartPoint (fun i => (P i).toTangleDiagram) ((D.composite P J ν hJ).toCode.1.edge y) =
      through (substArc D.toPlanarArcCode.toArcDiagram fun i => (P i).arcs) substSeam
        (dartPoint (fun i => (P i).toTangleDiagram) y) := by
  have h0 : ∀ w : ArcEnd (Fin (∑ i, (P i).numCrossings)) (fun _ => 4) 0,
      dartPoint (fun i => (P i).toTangleDiagram) (OrientedTangleDiagram.dartOf w) =
        substIncl (reindexEndSymm finSigmaFinEquiv w) := by
    rintro (q | ⟨c, p⟩)
    · exact q.elim0
    · rfl
  show dartPoint _ (OrientedTangleDiagram.dartOf
      (((D.toPlanarArcCode.toArcDiagram.subst fun i => (P i).arcs).reindex finSigmaFinEquiv).pair
        (inr ⟨y.1, y.2⟩))) = _
  rw [h0, ArcDiagram.reindex]
  dsimp only
  rw [reindexEndSymm_reindexEnd, substIncl_subst_pair]
  rfl

/-- A dart is told by its place. -/
theorem dartPoint_injective : Injective (dartPoint fun i => (P i).toTangleDiagram) := by
  intro y y' h
  let g : PiecePoint P → Fin (∑ i, (P i).numCrossings) × ZMod 4 := Sum.elim (fun _ => y) fun z =>
    Sum.elim (fun _ => y) (fun x => (finSigmaFinEquiv ⟨z.1, x.1⟩, x.2)) z.2
  have hg : ∀ y, g (dartPoint (fun i => (P i).toTangleDiagram) y) = y := fun y =>
    Prod.ext (finSigmaFinEquiv.apply_symm_apply y.1) rfl
  rw [← hg y, h, hg]

/-- A function of the points of the composite diagram that has one value at both ends of each arc
has one value on each strand. -/
theorem apply_eq_of_isAtPlace {β : Type*} (F : CodePoint (D.composite P J ν hJ).toCode → β)
    (hF : ∀ y, F (inl ((D.composite P J ν hJ).toCode.1.edge y)) = F (inl y))
    {u v w} (hu : IsAtPlace D P J ν hJ u w) (hv : IsAtPlace D P J ν hJ v w) : F u = F v := by
  have closed : ∀ y n, IsAtPlace D P J ν hJ (inl y) w → ¬ IsAtPlace D P J ν hJ (inr n) w := by
    rintro y n hy ⟨δ, -, hδ⟩
    exact δ.2 _ ((Quotient.sound ((pieceSetoid D P).symm hy)).trans hδ) rfl
  rcases u with y | n <;> rcases v with y' | n'
  · rcases eq_or_eq_through_of_curveSetoid _ _ rfl rfl
      ((pieceSetoid D P).trans ((pieceSetoid D P).symm hu) hv) with e | e
    · rw [dartPoint_injective e]
    · rw [← dartPoint_edge] at e
      rw [dartPoint_injective e, hF]
  · exact absurd hv (closed _ _ hu)
  · exact absurd hu (closed _ _ hv)
  · obtain ⟨δ, hδ, h⟩ := hu
    obtain ⟨δ', hδ', h'⟩ := hv
    obtain rfl : δ = δ' := Subtype.ext (h.symm.trans h')
    rw [(D.loopKind P ν).injective (hδ.trans hδ'.symm)]

/-- Points on one strand are on the strand of one point of the composite diagram. -/
theorem IsAtPlace.congr {u w w'} (hu : IsAtPlace D P J ν hJ u w) (h : (pieceSetoid D P).r w w') :
    IsAtPlace D P J ν hJ u w' := by
  rcases u with y | n
  · exact (pieceSetoid D P).trans ((pieceSetoid D P).symm h) hu
  · obtain ⟨δ, hδ, hw⟩ := hu
    exact ⟨δ, hδ, (Quotient.sound ((pieceSetoid D P).symm h)).trans hw⟩

variable {β : Type*} {F : CodePoint (D.composite P J ν hJ).toCode → β}

/-- The value of a function of the points of the composite diagram on the strand through a marked
point. -/
def placeValue (F : CodePoint (D.composite P J ν hJ).toCode → β) (w : PiecePoint P) : β :=
  F (exists_isAtPlace D P J ν hJ w).choose

variable (hF : ∀ y, F (inl ((D.composite P J ν hJ).toCode.1.edge y)) = F (inl y))

include hF in
theorem placeValue_eq {u w} (hu : IsAtPlace D P J ν hJ u w) : placeValue F w = F u :=
  apply_eq_of_isAtPlace F hF (exists_isAtPlace D P J ν hJ _).choose_spec hu

include hF in
theorem placeValue_congr {w w'} (h : (pieceSetoid D P).r w w') : placeValue F w = placeValue F w' :=
  placeValue_eq hF ((exists_isAtPlace D P J ν hJ _).choose_spec.congr ((pieceSetoid D P).symm h))

end Composite

/-- **A strand of a picture leads to an end of the disk or is part of a circle**: a function of the
marked points that has one value at both ends of each arc and of each arc of a smoothing takes at
each point the value of an end or of a circle. -/
theorem exists_loopValue {s : List Bool} (T : OrientedTangleDiagram s) (v : T.State) {β : Type*}
    (Φ : ArcEnd (Fin T.numCrossings) (fun _ => 4) s.length → β) (φ : Fin T.arcs.loops → β)
    (ha : ∀ x, Φ (T.arcs.pair x) = Φ x)
    (hs : ∀ c p, Φ (inr ⟨c, (crossingSmoothing (T.oddOver c) (v c)).pair p⟩) = Φ (inr ⟨c, p⟩)) :
    ∃ f : (T.smoothing v).Loop → β, (∀ l, f (inl l) = φ l) ∧
      ∀ x, (∃ q, Φ (inl q) = Φ x) ∨ ∃ γ, f γ = Φ x := by
  let O := fun c => crossingSmoothing (T.oddOver c) (v c)
  let G : SubstEnd (Fin T.numCrossings) (fun _ => 4) s.length (fun _ => Fin 0)
      (fun _ i => i.elim0) → β := Sum.elim Φ fun y => Sum.elim (fun p => Φ (inr ⟨y.1, p⟩))
        (fun z => z.1.elim0) y.2
  let S := curveSetoid (substArc_involutive T.arcs fun i => (O i).toArcDiagram) substSeam_involutive
  have hG : ∀ {w w'}, S.r w w' → G w = G w' := apply_eq_of_curveSetoid _ _ G
    (by
      rintro (x | ⟨c, p | z⟩)
      exacts [ha x, hs c p, z.1.elim0])
    (by
      rintro ((q | ⟨c, p⟩) | ⟨c, p | z⟩)
      exacts [rfl, rfl, rfl, z.1.elim0])
  refine ⟨Sum.elim φ (Sum.elim (fun z => z.2.elim0)
    fun δ => Quotient.lift G (fun _ _ h => hG h) δ.1), fun _ => rfl, fun x => ?_⟩
  by_cases h : ∃ w, S.r w (inl x) ∧ substSeam w = w
  · obtain ⟨w, hw, hs⟩ := h
    rcases w with (q | ⟨c, p⟩) | ⟨c, p | z⟩
    · exact .inl ⟨q, hG hw⟩
    · exact absurd hs inr_ne_inl
    · exact absurd hs inl_ne_inr
    · exact z.1.elim0
  · push Not at h
    exact .inr ⟨inr (inr ⟨Quotient.mk _ (inl x), fun w hw => h w (Quotient.exact hw)⟩), rfl⟩

section Act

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

/-- A point of the diagram on the strand through a marked point of `D`. -/
theorem isAtMarkedPoint_iff (u : CodePoint (D.composite (withActive L T) J ν hJ).toCode) (z) :
    IsAtMarkedPoint D T J ν hJ u z ↔ IsAtPlace D (withActive L T) J ν hJ u (inl z) := by
  rcases u with y | n
  · have e : strandSeam (pieces L T) false = substSeam := by
      funext w
      rcases w with (q | ⟨i, p⟩) | ⟨i, (p | ⟨c, p⟩)⟩ <;> rfl
    have key : ∀ {Z : Type} {f b b' : Z → Z} (hf : Involutive f) (hb : Involutive b)
        (hb' : Involutive b') (_ : b = b') (x y), (curveSetoid hf hb).r x y ↔
          (curveSetoid hf hb').r x y := by
      rintro Z f b _ hf hb hb' rfl x y
      rfl
    exact key _ _ _ e _ _
  · rfl

/-- The smoothing of a crossing in the hole. -/
theorem smooth_holeCrossing (c : Fin L.numCrossings) (p : ZMod 4) :
    (D.composite (withActive L T) J ν hJ).toCode.1.smooth a ((holeCrossing L T).symm (inl c), p) =
      ((holeCrossing L T).symm (inl c),
        (crossingSmoothing (L.oddOver c) (holeState L T a c)).pair p) := by
  have e : (D.composite (withActive L T) J ν hJ).oddOver ((holeCrossing L T).symm (inl c)) =
      L.oddOver c :=
    congrArg (fun z : Σ i, Fin (withActive L T i).numCrossings => (withActive L T z.1).oddOver z.2)
      (finSigmaFinEquiv.symm_apply_apply
        (⟨0, c⟩ : Σ i, Fin (withActive L T i).numCrossings))
  rw [← e]
  exact (apply_ite (Prod.mk _) _ _ _).symm

section value

variable {β : Type*} {F : CodePoint (D.composite (withActive L T) J ν hJ).toCode → β}
  (hF : ∀ y, F (inl ((D.composite (withActive L T) J ν hJ).toCode.1.edge y)) = F (inl y))

include hF

/-- The value at a dart in the hole. -/
theorem placeValue_holeDart (c : Fin L.numCrossings) (p : Fin 4) :
    placeValue F (inr ⟨0, inr ⟨c, p⟩⟩) = F (inl ((holeCrossing L T).symm (inl c), p)) :=
  placeValue_eq hF (u := inl _)
    ((dartPoint_piece (P := withActive L T) 0 c p).symm ▸ (pieceSetoid D (withActive L T)).refl _)

/-- The arcs of the diagram in the hole keep the value. -/
theorem placeValue_pair (x : ArcEnd (Fin L.numCrossings) (fun _ => 4) s₀.length) :
    placeValue F (inr ⟨0, L.arcs.pair x⟩) = placeValue F (inr ⟨0, x⟩) :=
  placeValue_congr hF (curveSetoid_arc _ _ (inr ⟨0, x⟩ : PiecePoint (withActive L T)))

/-- The arcs of the smoothings in the hole keep the value. -/
theorem placeValue_smoothing
    (hs : ∀ y, F (inl ((D.composite (withActive L T) J ν hJ).toCode.1.smooth a y)) = F (inl y))
    (c : Fin L.numCrossings) (p : Fin 4) :
    placeValue F (inr ⟨0, inr ⟨c, (crossingSmoothing (L.oddOver c) (holeState L T a c)).pair p⟩⟩) =
      placeValue F (inr ⟨0, inr ⟨c, p⟩⟩) := by
  rw [placeValue_holeDart hF, placeValue_holeDart hF]
  exact (congrArg (fun y => F (inl y)) (smooth_holeCrossing c p).symm).trans (hs _)

end value

/-- **A strand leads out of the hole or is part of a circle there**: a point is outside, or a
function with one value on each circle has the same value at a point on the boundary, or it is the
value of a circle in the hole. -/
theorem exists_holeLoopValue {β : Type*}
    (F : CodePoint (D.composite (withActive L T) J ν hJ).toCode → β)
    (hF : ∀ y, F (inl ((D.composite (withActive L T) J ν hJ).toCode.1.edge y)) = F (inl y))
    (hs : ∀ y, F (inl ((D.composite (withActive L T) J ν hJ).toCode.1.smooth a y)) = F (inl y)) :
    ∃ f : (L.smoothing (holeState L T a)).Loop → β, ∀ u, (∃ x, outsidePoint D T J ν hJ x = u) ∨
      (∃ z u', IsAtMarkedPoint D T J ν hJ u' z ∧ F u' = F u) ∨ ∃ γ, f γ = F u := by
  let P := withActive L T
  let S := pieceSetoid D P
  obtain ⟨f, hf, h⟩ := exists_loopValue L (holeState L T a) (fun x => placeValue F (inr ⟨0, x⟩))
    (fun l => F (inr ((D.loopKind _ ν).symm (inl (inr ⟨0, l⟩))))) (placeValue_pair hF)
    (placeValue_smoothing hF hs)
  refine ⟨f, fun u => ?_⟩
  rcases u with ⟨k, p⟩ | n
  · obtain ⟨x, rfl⟩ := (holeCrossing L T).symm.surjective k
    rcases x with c | ⟨j, c⟩
    · refine .inr ((h (inr ⟨c, p⟩)).imp ?_ ?_)
      · rintro ⟨q, hq⟩
        refine ⟨inr ⟨0, q⟩, (exists_isAtPlace D P J ν hJ (inl (inr ⟨0, q⟩))).choose,
          (isAtMarkedPoint_iff _ _).2 (exists_isAtPlace D P J ν hJ _).choose_spec, ?_⟩
        exact (placeValue_congr hF (curveSetoid_seam _ _ _)).trans
          (hq.trans (placeValue_holeDart hF c p))
      · exact fun ⟨γ, hγ⟩ => ⟨γ, hγ.trans (placeValue_holeDart hF c p)⟩
    · exact .inl ⟨inl ⟨j, c, p⟩, rfl⟩
  · obtain ⟨k, rfl⟩ := (D.loopKind _ ν).symm.surjective n
    rcases k with (l | ⟨i, l⟩) | δ
    · exact .inl ⟨inr (inl l), rfl⟩
    · cases i using Fin.cases
      · exact .inr (.inr ⟨inl l, hf l⟩)
      · exact .inl ⟨inr (inr ⟨_, l⟩), rfl⟩
    · obtain ⟨z, hz⟩ : ∃ z, Quotient.mk S (inl z) = δ.1 := by
        obtain ⟨w, hw⟩ := Quotient.exists_rep δ.1
        rcases w with z | ⟨i, (p | y)⟩
        · exact ⟨z, hw⟩
        · exact ⟨inr ⟨i, p⟩, (Quotient.sound (curveSetoid_seam _ _ _)).symm.trans hw⟩
        · exact absurd rfl (δ.2 _ hw)
      exact .inr (.inl ⟨z, inr _, ⟨δ, Equiv.apply_symm_apply _ _, hz⟩, rfl⟩)

variable {mate : HoleMark L L' → HoleMark L L'}
  (hm : IsSeamPairing (stateMate (actMate D T J ν hJ J' ν' hJ' mate (a := a) (a' := a'))))

/-- **The components of the surface of an interaction meet the upper end**, apart from those on
circles in the hole at the lower end. -/
theorem exists_mem_range_upperComp_or :
    ∃ f : (L.smoothing (holeState L T a)).Loop →
        (stateSurface hm (ActJoin D T J ν hJ J' ν' hJ' fun _ _ => False)).Component,
      ∀ k, k ∈ Set.range (stateSurface hm _).upperComp ∨ k ∈ Set.range f := by
  let pc := pointComponent (join := ActJoin D T J ν hJ J' ν' hJ' fun _ _ => False) hm
  have step : ∀ {p q}, PointStep _ _ p q → pc p = pc q := pointComponent_step hm
  obtain ⟨f, hf⟩ := exists_holeLoopValue (a := a) (fun u => pc (inl u))
    (fun y => (step (p := inl (inl y)) (.inl rfl)).symm)
    fun y => pointComponent_smooth hm (inl (inl y))
  refine ⟨f, fun k => ?_⟩
  obtain ⟨u | v, rfl⟩ := surjective_pointComponent hm k
  · rcases hf u with ⟨x, rfl⟩ | ⟨z, u', hu, e⟩ | h
    · exact .inl ((exists_upperComp_eq hm _).imp fun _ h =>
        h.trans (step (.inr (.inr (.inr (.inr (.inl ⟨x, rfl, rfl⟩)))))).symm)
    · obtain ⟨v, hv⟩ := exists_isAtPlace D (withActive L' T) J' ν' hJ' (inl z)
      exact .inl ((exists_upperComp_eq hm v).imp fun _ h => h.trans ((step (.inr (.inr (.inr
        (.inl ⟨u', v, z, rfl, rfl, hu, (isAtMarkedPoint_iff v z).2 hv⟩))))).symm.trans e))
    · exact .inr h
  · exact .inl (exists_upperComp_eq hm v)

/-- **The components of the surface of an interaction meet the lower end**, apart from those on
circles in the hole at the upper end. -/
theorem exists_mem_range_lowerComp_or :
    ∃ f : (L'.smoothing (holeState L' T a')).Loop →
        (stateSurface hm (ActJoin D T J ν hJ J' ν' hJ' fun _ _ => False)).Component,
      ∀ k, k ∈ Set.range (stateSurface hm _).lowerComp ∨ k ∈ Set.range f := by
  let pc := pointComponent (join := ActJoin D T J ν hJ J' ν' hJ' fun _ _ => False) hm
  have step : ∀ {p q}, PointStep _ _ p q → pc p = pc q := pointComponent_step hm
  obtain ⟨f, hf⟩ := exists_holeLoopValue (a := a') (fun v => pc (inr v))
    (fun y => (step (p := inr (inl y)) (.inl rfl)).symm)
    fun y => pointComponent_smooth hm (inr (inl y))
  refine ⟨f, fun k => ?_⟩
  obtain ⟨u | v, rfl⟩ := surjective_pointComponent hm k
  · exact .inl (exists_lowerComp_eq hm u)
  · rcases hf v with ⟨x, rfl⟩ | ⟨z, v', hv, e⟩ | h
    · exact .inl ((exists_lowerComp_eq hm _).imp fun _ h =>
        h.trans (step (.inr (.inr (.inr (.inr (.inl ⟨x, rfl, rfl⟩)))))))
    · obtain ⟨u, hu⟩ := exists_isAtPlace D (withActive L T) J ν hJ (inl z)
      exact .inl ((exists_lowerComp_eq hm u).imp fun _ h => h.trans ((step (.inr (.inr (.inr
        (.inl ⟨u, v', z, rfl, rfl, (isAtMarkedPoint_iff u z).2 hu, hv⟩))))).trans e))
    · exact .inr h

/-- **The surface of an interaction connects its ends** if no state has a circle in the hole. -/
theorem connects_actSurface (hL : IsEmpty (L.smoothing (holeState L T a)).Loop)
    (hL' : IsEmpty (L'.smoothing (holeState L' T a')).Loop) :
    (stateSurface hm (ActJoin D T J ν hJ J' ν' hJ' fun _ _ => False)).Connects := by
  obtain ⟨f, hf⟩ := exists_mem_range_upperComp_or hm
  obtain ⟨f', hf'⟩ := exists_mem_range_lowerComp_or hm
  exact ⟨fun k => (hf' k).resolve_right fun ⟨γ, _⟩ => hL'.elim γ,
    fun k => (hf k).resolve_right fun ⟨γ, _⟩ => hL.elim γ⟩

end Act

end FurtherTheory
