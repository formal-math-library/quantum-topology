/-
Saddles at a small circle followed by cylinders with minimal seams.
-/
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.ActColour
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.CircleDiscs
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.CylinderInverse
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.CylinderIso
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.EndColours
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.SaddleSeams
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.SlideIso

/-!
# Two ways past a small circle

Let two saddles merge the small circle of a state with other circles, and let cylinders with minimal
seams lead from both results to one state of the diagram after an interaction.  With a disc at the
small circle the two composites are cylinders along the same circles with the same colours, so over
the Gaussian integers they differ by a power of `i`; likewise for saddles that split off the small
circle after the interaction.

## Main results

* `FurtherTheory.exists_pow_smul_cup_comp`, `FurtherTheory.exists_pow_smul_comp_cap`
-/

noncomputable section

open BarNatan CategoryTheory ClarkMorrisonWalker Diagram Diagram.PD DisorientedSurface Function Sum

namespace FurtherTheory

/-- A saddle leads the circle through a point to the one through this point. -/
theorem lowerComp_saddleSurface_cycleAt {P : PD} {o : P.Orientation} {s t : P.State}
    (p : P.Dart ⊕ Fin P.loops) : (P.saddleSurface o s t).lowerComp (cycleAt P o s p) =
      (P.saddleSurface o s t).upperComp (cycleAt P o t p) :=
  (endComp_cycleAt _ (inl p)).trans
    ((pointComponent_step _ (.inr (.inr (.inr ⟨p, rfl, rfl⟩)))).trans
      (endComp_cycleAt _ (inr p)).symm)

/-- Colours of an end that differ across marks and agree along intervals. -/
private def IsAlternating (S : DisorientedSmoothing) (a : S.Circle ⊕ S.Mark × Bool → Bool) : Prop :=
  (∀ m, a (inr (m, true)) = !a (inr (m, false))) ∧
    ∀ y : S.Source × Bool,
      a (inr (inl y.1, y.2)) = a (inr (inr (S.interval y).1, (S.interval y).2))

/-- The colours of the ends of a surface alternate. -/
private theorem isAlternating_of_isColouredBy {S T : DisorientedSmoothing}
    {Y : DisorientedSurface S T} {a b} (h : Y.IsColouredBy a b) :
    IsAlternating S a ∧ IsAlternating T b := by
  obtain ⟨col, ⟨-, ha⟩, -, hb⟩ := h
  have hcol : ∀ m, col.1 (Y.regionOf (sidePiece Y.seamOf m true)) =
      !col.1 (Y.regionOf (sidePiece Y.seamOf m false)) := fun m => by
    have h : col.1 (Y.regionOf (sidePiece Y.seamOf m false)) =
      !col.1 (Y.regionOf (sidePiece Y.seamOf m true)) := col.2 (Y.seamOf m)
    rw [h, Bool.not_not]
  have hS : ∀ y : S.Source × Bool, Y.regionOf (sidePiece Y.seamOf (inl (inl y.1)) y.2) =
      Y.regionOf (sidePiece Y.seamOf (inl (inr (S.interval y).1)) (S.interval y).2) :=
    fun y => Y.regionOf_step _ _ (by
      first
        | exact Or.inl ⟨y, rfl, rfl⟩
        | (constructor; done)
        | (unfold IntervalStep; simp; done))
  have hT : ∀ y : T.Source × Bool, Y.regionOf (sidePiece Y.seamOf (inr (inl y.1)) y.2) =
      Y.regionOf (sidePiece Y.seamOf (inr (inr (T.interval y).1)) (T.interval y).2) :=
    fun y => Y.regionOf_step _ _ (by
      first
        | exact Or.inr ⟨y, rfl, rfl⟩
        | (constructor; done)
        | (unfold IntervalStep; simp; done))
  refine ⟨⟨fun m => ?_, fun y => ?_⟩, fun m => ?_, fun y => ?_⟩
  · rw [← ha, ← ha]
    exact hcol _
  · rw [← ha, ← ha]
    exact congrArg col.1 (hS y)
  · rw [← hb, ← hb]
    exact hcol _
  · rw [← hb, ← hb]
    exact congrArg col.1 (hT y)

/-- One side of each point of an end. -/
private abbrev firstSide {S : DisorientedSmoothing} : S.Point → S.Circle ⊕ S.Mark × Bool :=
  Sum.map id fun m => (m, true)

/-- Two alternating colours agree along a whole circle or nowhere on it. -/
private theorem agree_of_markStep {S : DisorientedSmoothing}
    {a b : S.Circle ⊕ S.Mark × Bool → Bool} (ha : IsAlternating S a) (hb : IsAlternating S b)
    (x y : S.Point) (h : S.MarkStep x y) :
    a (firstSide x) = b (firstSide x) ↔ a (firstSide y) = b (firstSide y) := by
  obtain ⟨ha, ha'⟩ := ha
  obtain ⟨hb, hb'⟩ := hb
  have key : ∀ (m : S.Mark) (i : Bool), a (inr (m, i)) = b (inr (m, i)) ↔
      a (inr (m, true)) = b (inr (m, true)) := by
    rintro m (_ | _)
    · rw [ha m, hb m]
      simp
    · exact Iff.rfl
  obtain ⟨z, rfl, rfl⟩ := h
  have h := key (inl z.1) z.2
  rw [ha' z, hb' z] at h
  exact h.symm.trans (key (inr (S.interval z).1) (S.interval z).2)

/-- Alternating colours that agree on one side of each point are equal. -/
private theorem eq_of_firstSide {S : DisorientedSmoothing}
    {a b : S.Circle ⊕ S.Mark × Bool → Bool} (ha : IsAlternating S a) (hb : IsAlternating S b)
    (h : ∀ x : S.Point, a (firstSide x) = b (firstSide x)) (x) : a x = b x := by
  rcases x with c | ⟨m, _ | _⟩
  · exact h (inl c)
  · have e : (!a (inr (m, false))) = !b (inr (m, false)) :=
      (ha.1 m).symm.trans ((h (inr m)).trans (hb.1 m))
    simpa using e
  · exact h (inr m)

/-- A colouring can be changed on components to one with given colours. -/
private theorem exists_colouring {S T : DisorientedSmoothing} {Y : DisorientedSurface S T}
    (col : Y.Colouring) {ι : Type} {s : ι → ι → Prop} (r : ι → Y.Region) (b : ι → Bool)
    (q : Quot s → Y.Component) (hi : Injective q)
    (hq : ∀ x, q (Quot.mk s x) = Quot.mk Y.Adjacent (r x))
    (hs : ∀ x y, s x y → (col.1 (r x) = b x ↔ col.1 (r y) = b y)) :
    ∃ col' : Y.Colouring, ∀ x, col'.1 (r x) = b x := by
  classical
  have h : ∀ x y, Quot.mk Y.Adjacent (r x) = Quot.mk Y.Adjacent (r y) →
      (col.1 (r x) = b x ↔ col.1 (r y) = b y) := fun x y hxy => by
    have e := congrArg (Quot.lift (fun x => col.1 (r x) = b x)
      fun x y h => propext (hs x y h)) (hi ((hq x).trans (hxy.trans (hq y).symm)))
    exact iff_of_eq e
  obtain ⟨F, hF⟩ : ∃ F : Quot Y.Adjacent → Prop,
      ∀ k, F k ↔ ∃ x, Quot.mk Y.Adjacent (r x) = k ∧ col.1 (r x) ≠ b x := ⟨_, fun _ => Iff.rfl⟩
  have key : ∀ p p', Y.Adjacent p p' → col.1 p' = (!col.1 p) →
      (if F (Quot.mk Y.Adjacent p') then !col.1 p' else col.1 p') =
        !(if F (Quot.mk Y.Adjacent p) then !col.1 p else col.1 p) := fun p p' hp hc => by
    have e : F (Quot.mk Y.Adjacent p) = F (Quot.mk Y.Adjacent p') := congrArg F (Quot.sound hp)
    rw [e, hc]
    split_ifs <;> rfl
  have hc : Y.IsColouring fun p => if F (Quot.mk Y.Adjacent p) then !col.1 p else col.1 p :=
    fun z => key _ _ ⟨z, rfl, rfl⟩ (col.2 z)
  refine ⟨⟨_, hc⟩, fun x => ?_⟩
  show (if F (Quot.mk Y.Adjacent (r x)) then !col.1 (r x) else col.1 (r x)) = b x
  by_cases hx : col.1 (r x) = b x
  · have hk : ¬F (Quot.mk Y.Adjacent (r x)) := fun hk => by
      obtain ⟨y, e, hy⟩ := (hF _).1 hk
      exact hy ((h y x e).2 hx)
    exact (if_neg hk).trans hx
  · have hk : F (Quot.mk Y.Adjacent (r x)) := (hF _).2 ⟨x, rfl, hx⟩
    rw [if_pos hk]
    revert hx
    cases col.1 (r x) <;> cases b x <;> simp

/-- The regions at the lower end. -/
private abbrev lowerRegion {S T : DisorientedSmoothing} (Y : DisorientedSurface S T) :
    S.Circle ⊕ S.Mark × Bool → Y.Region :=
  Sum.elim (fun c => Y.regionOf (inl c)) fun x => Y.regionOf (sidePiece Y.seamOf (inl x.1) x.2)

/-- The regions at the upper end. -/
private abbrev upperRegion {S T : DisorientedSmoothing} (Y : DisorientedSurface S T) :
    T.Circle ⊕ T.Mark × Bool → Y.Region :=
  Sum.elim (fun c => Y.regionOf (inr (inl c)))
    fun x => Y.regionOf (sidePiece Y.seamOf (inr x.1) x.2)

/-- A colouring gives colours of the ends. -/
private theorem isColouredBy_regions {S T : DisorientedSmoothing} {Y : DisorientedSurface S T}
    (col : Y.Colouring) :
    Y.IsColouredBy (fun x => col.1 (lowerRegion Y x)) fun x => col.1 (upperRegion Y x) :=
  ⟨col, ⟨fun _ => rfl, fun _ _ => rfl⟩, fun _ => rfl, fun _ _ => rfl⟩

/-- Colours of the upper end extend to a surface whose upper circles are on different
components. -/
private theorem exists_isColouredBy_of_upper {S T U : DisorientedSmoothing}
    {Y : DisorientedSurface S T} {Z : DisorientedSurface T U} (hY : Nonempty Y.Colouring)
    (hi : Injective Y.upperComp) {b c} (hb : Z.IsColouredBy b c) : ∃ a, Y.IsColouredBy a b := by
  obtain ⟨col⟩ := hY
  obtain ⟨col', h⟩ := exists_colouring (s := T.MarkStep) col
    (fun x => upperRegion Y (firstSide x)) (fun x => b (firstSide x)) Y.upperComp hi
    (by
      rintro (_ | _) <;>
        first
          | rfl
          | exact Quot.sound ⟨_, rfl, rfl⟩
          | exact (Quot.sound ⟨_, rfl, rfl⟩).symm)
    (agree_of_markStep (isAlternating_of_isColouredBy (isColouredBy_regions col)).2
      (isAlternating_of_isColouredBy hb).1)
  have h' := eq_of_firstSide (isAlternating_of_isColouredBy (isColouredBy_regions col')).2
    (isAlternating_of_isColouredBy hb).1 h
  exact ⟨fun x => col'.1 (lowerRegion Y x), col', ⟨fun _ => rfl, fun _ _ => rfl⟩,
    fun c => h' (inl c), fun m i => h' (inr (m, i))⟩

/-- Colours of the lower end extend to a surface whose lower circles are on different
components. -/
private theorem exists_isColouredBy_of_lower {S T U : DisorientedSmoothing}
    {Y : DisorientedSurface S T} {Z : DisorientedSurface U S} (hY : Nonempty Y.Colouring)
    (hi : Injective Y.lowerComp) {a c} (ha : Z.IsColouredBy c a) : ∃ b, Y.IsColouredBy a b := by
  obtain ⟨col⟩ := hY
  obtain ⟨col', h⟩ := exists_colouring (s := S.MarkStep) col
    (fun x => lowerRegion Y (firstSide x)) (fun x => a (firstSide x)) Y.lowerComp hi
    (by
      rintro (_ | _) <;>
        first
          | rfl
          | exact Quot.sound ⟨_, rfl, rfl⟩
          | exact (Quot.sound ⟨_, rfl, rfl⟩).symm)
    (agree_of_markStep (isAlternating_of_isColouredBy (isColouredBy_regions col)).1
      (isAlternating_of_isColouredBy ha).2)
  have h' := eq_of_firstSide (isAlternating_of_isColouredBy (isColouredBy_regions col')).1
    (isAlternating_of_isColouredBy ha).2 h
  exact ⟨fun x => col'.1 (upperRegion Y x), col',
    ⟨fun c => h' (inl c), fun m i => h' (inr (m, i))⟩, fun _ => rfl, fun _ _ => rfl⟩

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) []}
  {L L' : OrientedTangleDiagram s₀} {T : ∀ j, OrientedTangleDiagram (ss j)}
  {m : ℕ} {J : D.PieceRegion (withActive L T) → Fin m}
  {ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T)}
  {hJ : D.IsRegionGluing (withActive L T) J}
  {m' : ℕ} {J' : D.PieceRegion (withActive L' T) → Fin m'}
  {ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T)}
  {hJ' : D.IsRegionGluing (withActive L' T) J'}

variable (D T J ν hJ) in
/-- The circle of a state through a point of the diagram. -/
abbrev stateCycle (v : Fin (D.composite (withActive L T) J ν hJ).numCrossings → Bool)
    (p : CodePoint (D.composite (withActive L T) J ν hJ).toCode) :=
  cycleAt (D.composite (withActive L T) J ν hJ).toCode.1
    (D.composite (withActive L T) J ν hJ).toCode.2 v p

variable (D T J ν hJ) in
/-- The saddles between two states of the diagram. -/
abbrev stateSaddle (v w : Fin (D.composite (withActive L T) J ν hJ).numCrossings → Bool) :=
  (D.composite (withActive L T) J ν hJ).toCode.1.saddleSurface
    (D.composite (withActive L T) J ν hJ).toCode.2 v w

variable (D T J ν hJ) in
/-- A circle of a state that stays in the hole. -/
def IsHoleCycle (v : Fin (D.composite (withActive L T) J ν hJ).numCrossings → Bool) (c) :=
  ∀ p, stateCycle D T J ν hJ v p = c → AvoidsOutside D T J ν hJ p

/-- A circle that leaves the hole passes through a point that the interaction joins to one after
it. -/
theorem exists_actJoin_inl {v : Fin (D.composite (withActive L T) J ν hJ).numCrossings → Bool} {c}
    (hc : ¬IsHoleCycle D T J ν hJ v c) : ∃ p q, stateCycle D T J ν hJ v p = c ∧
      ActJoin D T J ν hJ J' ν' hJ' (fun _ _ => False) (inl p) (inr q) := by
  simp only [IsHoleCycle, AvoidsOutside, not_forall, not_and_or, not_not] at hc
  obtain ⟨p, rfl, ⟨z, hz⟩ | ⟨x, rfl⟩⟩ := hc
  · obtain ⟨q, hq⟩ := exists_isAtPlace D (withActive L' T) J' ν' hJ' (inl z)
    exact ⟨p, q, rfl, .inl ⟨p, q, z, rfl, rfl, hz, (isAtMarkedPoint_iff _ _).2 hq⟩⟩
  · exact ⟨_, _, rfl, .inr (.inl ⟨x, rfl, rfl⟩)⟩

/-- A circle that leaves the hole passes through a point that the interaction joins to one before
it. -/
theorem exists_actJoin_inr {v : Fin (D.composite (withActive L' T) J' ν' hJ').numCrossings → Bool}
    {c} (hc : ¬IsHoleCycle D T J' ν' hJ' v c) : ∃ p q, stateCycle D T J' ν' hJ' v q = c ∧
      ActJoin D T J ν hJ J' ν' hJ' (fun _ _ => False) (inl p) (inr q) := by
  simp only [IsHoleCycle, AvoidsOutside, not_forall, not_and_or, not_not] at hc
  obtain ⟨q, rfl, ⟨z, hz⟩ | ⟨x, rfl⟩⟩ := hc
  · obtain ⟨p, hp⟩ := exists_isAtPlace D (withActive L T) J ν hJ (inl z)
    exact ⟨p, q, rfl, .inl ⟨p, q, z, rfl, rfl, (isAtMarkedPoint_iff _ _).2 hp, hz⟩⟩
  · exact ⟨_, _, rfl, .inr (.inl ⟨x, rfl, rfl⟩)⟩

variable (D T J ν hJ) in
/-- The colours of the circles of a state that a colour of the points of the diagram gives. -/
abbrev stateColour (v : Fin (D.composite (withActive L T) J ν hJ).numCrossings → Bool)
    (g : CodePoint (D.composite (withActive L T) J ν hJ).toCode → Bool) :=
  endColour (D.composite (withActive L T) J ν hJ).toCode.1
    (D.composite (withActive L T) J ν hJ).toCode.2 v g

variable (D T J ν hJ J' ν' hJ') in
/-- Colours of the points before and after an interaction that alternate and that its joins keep. -/
def AreJoinedColours (g : CodePoint (D.composite (withActive L T) J ν hJ).toCode → Bool)
    (g' : CodePoint (D.composite (withActive L' T) J' ν' hJ').toCode → Bool) : Prop :=
  (∃ γ, IsAlternate (D.composite (withActive L T) J ν hJ).toCode.1
    (D.composite (withActive L T) J ν hJ).toCode.2 γ g) ∧
  (∃ γ', IsAlternate (D.composite (withActive L' T) J' ν' hJ').toCode.1
    (D.composite (withActive L' T) J' ν' hJ').toCode.2 γ' g') ∧
  ∀ p q, ActJoin D T J ν hJ J' ν' hJ' (fun _ _ => False) p q → Sum.elim g g' p = Sum.elim g g' q

/-- The cylinders with minimal seams between two states that show one picture: they lead circles
along the joins of the interaction and take all colours that these keep. -/
theorem exists_isCylinders_of_isSeamSurface {R : Type} [CommRing R] {ω : Rˣ}
    {a : Fin (D.composite (withActive L T) J ν hJ).numCrossings → Bool}
    {a' : Fin (D.composite (withActive L' T) J' ν' hJ').numCrossings → Bool}
    {y : stateObject R ω (D.composite (withActive L T) J ν hJ) a ⟶
      stateObject R ω (D.composite (withActive L' T) J' ν' hJ') a'}
    (hy : IsSeamSurface D T J ν hJ J' ν' hJ' a a' y) :
    ∃ M : DisorientedSurface
        ((D.composite (withActive L T) J ν hJ).toCode.1.disorientedSmoothing
          (D.composite (withActive L T) J ν hJ).toCode.2 a)
        ((D.composite (withActive L' T) J' ν' hJ').toCode.1.disorientedSmoothing
          (D.composite (withActive L' T) J' ν' hJ').toCode.2 a'),
      M.IsCylinders ∧ y = DisCob.ofSurface M ∧
      (∀ p q, ActJoin D T J ν hJ J' ν' hJ' (fun _ _ => False) (inl p) (inr q) →
        M.lowerComp (stateCycle D T J ν hJ a p) = M.upperComp (stateCycle D T J' ν' hJ' a' q)) ∧
      ∀ g g', AreJoinedColours D T J ν hJ J' ν' hJ' g g' →
        M.IsColouredBy (stateColour D T J ν hJ a g) (stateColour D T J' ν' hJ' a' g') := by
  obtain ⟨⟨-, hL, hL'⟩, -, mate, ⟨hs, hm, hχ⟩, -, rfl⟩ := isSeamSurface_iff.1 hy
  have hM := isCylinders_actSurface hm hL hL' hχ
  refine ⟨_, hM, rfl, fun p q h => ?_, fun g g' ⟨⟨γ, hg⟩, ⟨γ', hg'⟩, h⟩ => ?_⟩
  · exact (endComp_cycleAt hm (inl p)).trans ((pointComponent_step hm (.inr (.inr (.inr h)))).trans
      (endComp_cycleAt hm (inr q)).symm)
  · exact isColouredBy_of_staysOnPictures hm (staysOnPictures_actMate hs) hg hg' h
      (hM.isSpherical.nonempty_colouring (exists_markPotential _ _ _) (exists_markPotential _ _ _))

variable (D T J ν hJ J' ν' hJ') in
/-- There are such colours. -/
theorem exists_areJoinedColours : ∃ g g', AreJoinedColours D T J ν hJ J' ν' hJ' g g' := by
  obtain ⟨χ, χ', τ, g, g', -, -, -, hg, hg', h⟩ :=
    exists_isAlternate_act D (L := L) (L' := L') T J ν hJ J' ν' hJ'
  exact ⟨g, g', ⟨_, hg⟩, ⟨_, hg'⟩, h⟩

section Below

variable {v w₁ w₂ : Fin (D.composite (withActive L T) J ν hJ).numCrossings → Bool}
  {t : Fin (D.composite (withActive L' T) J' ν' hJ').numCrossings → Bool}

/-- **Two ways past a small circle before an interaction** differ by a power of `i`. -/
theorem exists_pow_smul_cup_comp {e} {S : DisorientedSmoothing}
    {cup : DisorientedSurface S
      ((D.composite (withActive L T) J ν hJ).toCode.1.disorientedSmoothing
        (D.composite (withActive L T) J ν hJ).toCode.2 v)}
    (hS : PairCancel.HasPotential S) (hcup : cup.IsSpherical) (hi : Injective cup.upperComp)
    (hex : ∀ c, ∃ m, cup.upperComp m = cup.lowerComp c)
    (halone : ∀ c, cup.endComp c = cup.upperComp e → c = inr e)
    (he : ∀ c, IsHoleCycle D T J ν hJ v c → c = e)
    (h₁ : (cup.comp (stateSaddle D T J ν hJ v w₁)).IsCylinders)
    (h₂ : (cup.comp (stateSaddle D T J ν hJ v w₂)).IsCylinders)
    {y₁ : stateObject GaussianInt gaussianI (D.composite (withActive L T) J ν hJ) w₁ ⟶
      stateObject GaussianInt gaussianI (D.composite (withActive L' T) J' ν' hJ') t}
    {y₂ : stateObject GaussianInt gaussianI (D.composite (withActive L T) J ν hJ) w₂ ⟶
      stateObject GaussianInt gaussianI (D.composite (withActive L' T) J' ν' hJ') t}
    (hy₁ : IsSeamSurface D T J ν hJ J' ν' hJ' w₁ t y₁)
    (hy₂ : IsSeamSurface D T J ν hJ J' ν' hJ' w₂ t y₂) :
    ∃ k : ℕ, (DisCob.ofSurface cup ≫ DisCob.ofSurface (stateSaddle D T J ν hJ v w₁)) ≫ y₁ =
      (gaussianI : GaussianInt) ^ k •
        (DisCob.ofSurface cup ≫ DisCob.ofSurface (stateSaddle D T J ν hJ v w₂)) ≫ y₂ := by
  obtain ⟨M₁, hM₁, rfl, hj₁, hc₁⟩ := exists_isCylinders_of_isSeamSurface hy₁
  obtain ⟨M₂, hM₂, rfl, hj₂, hc₂⟩ := exists_isCylinders_of_isSeamSurface hy₂
  obtain ⟨g, g', hg⟩ := exists_areJoinedColours D T J ν hJ J' ν' hJ'
  obtain ⟨γ, hγ⟩ := hg.1
  have hs₁' := isColouredBy_saddleSurface hγ v w₁
  have hs₂' := isColouredBy_saddleSurface hγ v w₂
  obtain ⟨b, hb⟩ := exists_isColouredBy_of_upper
    (hcup.nonempty_colouring hS (exists_markPotential _ _ _)) hi hs₁'
  rw [SplitSlide.ofSurface_comp (IsHomeomorphic.rfl' _),
    SplitSlide.ofSurface_comp (IsHomeomorphic.rfl' _),
    SplitSlide.ofSurface_comp (IsHomeomorphic.rfl' _),
    SplitSlide.ofSurface_comp (IsHomeomorphic.rfl' _)]
  refine DisCob.exists_pow_smul_of_isSpherical hS (exists_markPotential _ _ _)
    (h₁.comp hM₁).isSpherical (h₂.comp hM₂).isSpherical
    ((h₁.comp hM₁).endComp_eq_iff (h₂.comp hM₂) fun c => ?_)
    ((hb.comp hs₁').comp (hc₁ g g' hg)) ((hb.comp hs₂').comp (hc₂ g g' hg))
  obtain ⟨m, hm⟩ := hex c
  obtain ⟨p, q, rfl, hpq⟩ := exists_actJoin_inl (D := D) (T := T) (J := J) (ν := ν) (hJ := hJ)
    (J' := J') (ν' := ν') (hJ' := hJ') (v := v) (c := m) fun h => by
      obtain rfl := he m h
      exact inl_ne_inr (halone (inl c) hm.symm)
  exact ⟨stateCycle D T J' ν' hJ' t q, lowerComp_comp_eq _ _
      (lowerComp_comp_eq _ _ hm.symm (lowerComp_saddleSurface_cycleAt p)) (hj₁ p q hpq),
    lowerComp_comp_eq _ _
      (lowerComp_comp_eq _ _ hm.symm (lowerComp_saddleSurface_cycleAt p)) (hj₂ p q hpq)⟩

end Below

section Above

variable {v : Fin (D.composite (withActive L T) J ν hJ).numCrossings → Bool}
  {w₁ w₂ t : Fin (D.composite (withActive L' T) J' ν' hJ').numCrossings → Bool}

/-- **Two ways past a small circle after an interaction** differ by a power of `i`. -/
theorem exists_pow_smul_comp_cap {e} {S : DisorientedSmoothing}
    {cap : DisorientedSurface
      ((D.composite (withActive L' T) J' ν' hJ').toCode.1.disorientedSmoothing
        (D.composite (withActive L' T) J' ν' hJ').toCode.2 t) S}
    (hS : PairCancel.HasPotential S) (hcap : cap.IsSpherical) (hi : Injective cap.lowerComp)
    (hex : ∀ c, ∃ m, cap.lowerComp m = cap.upperComp c)
    (halone : ∀ c, cap.endComp c = cap.lowerComp e → c = inl e)
    (he : ∀ c, IsHoleCycle D T J' ν' hJ' t c → c = e)
    (h₁ : ((stateSaddle D T J' ν' hJ' w₁ t).comp cap).IsCylinders)
    (h₂ : ((stateSaddle D T J' ν' hJ' w₂ t).comp cap).IsCylinders)
    {y₁ : stateObject GaussianInt gaussianI (D.composite (withActive L T) J ν hJ) v ⟶
      stateObject GaussianInt gaussianI (D.composite (withActive L' T) J' ν' hJ') w₁}
    {y₂ : stateObject GaussianInt gaussianI (D.composite (withActive L T) J ν hJ) v ⟶
      stateObject GaussianInt gaussianI (D.composite (withActive L' T) J' ν' hJ') w₂}
    (hy₁ : IsSeamSurface D T J ν hJ J' ν' hJ' v w₁ y₁)
    (hy₂ : IsSeamSurface D T J ν hJ J' ν' hJ' v w₂ y₂) :
    ∃ k : ℕ, y₁ ≫ DisCob.ofSurface (stateSaddle D T J' ν' hJ' w₁ t) ≫ DisCob.ofSurface cap =
      (gaussianI : GaussianInt) ^ k •
        y₂ ≫ DisCob.ofSurface (stateSaddle D T J' ν' hJ' w₂ t) ≫ DisCob.ofSurface cap := by
  obtain ⟨M₁, hM₁, rfl, hj₁, hc₁⟩ := exists_isCylinders_of_isSeamSurface hy₁
  obtain ⟨M₂, hM₂, rfl, hj₂, hc₂⟩ := exists_isCylinders_of_isSeamSurface hy₂
  obtain ⟨g, g', hg⟩ := exists_areJoinedColours D T J ν hJ J' ν' hJ'
  obtain ⟨γ, hγ⟩ := hg.2.1
  have hs₁' := isColouredBy_saddleSurface hγ w₁ t
  have hs₂' := isColouredBy_saddleSurface hγ w₂ t
  obtain ⟨b, hb⟩ := exists_isColouredBy_of_lower
    (hcap.nonempty_colouring (exists_markPotential _ _ _) hS) hi hs₁'
  rw [SplitSlide.ofSurface_comp (IsHomeomorphic.rfl' _),
    SplitSlide.ofSurface_comp (IsHomeomorphic.rfl' _),
    SplitSlide.ofSurface_comp (IsHomeomorphic.rfl' _),
    SplitSlide.ofSurface_comp (IsHomeomorphic.rfl' _)]
  refine DisCob.exists_pow_smul_of_isSpherical (exists_markPotential _ _ _) hS
    (hM₁.comp h₁).isSpherical (hM₂.comp h₂).isSpherical
    ((hM₁.comp h₁).endComp_eq_iff' (hM₂.comp h₂) fun c => ?_)
    ((hc₁ g g' hg).comp (hs₁'.comp hb)) ((hc₂ g g' hg).comp (hs₂'.comp hb))
  obtain ⟨m, hm⟩ := hex c
  obtain ⟨p, q, rfl, hpq⟩ := exists_actJoin_inr (D := D) (T := T) (J := J) (ν := ν) (hJ := hJ)
    (J' := J') (ν' := ν') (hJ' := hJ') (v := t) (c := m) fun h => by
      obtain rfl := he m h
      exact inr_ne_inl (halone (inr c) hm.symm)
  exact ⟨stateCycle D T J ν hJ v p, lowerComp_comp_eq _ _ (hj₁ p q hpq)
      (lowerComp_comp_eq _ _ (lowerComp_saddleSurface_cycleAt q) hm),
    lowerComp_comp_eq _ _ (hj₂ p q hpq)
      (lowerComp_comp_eq _ _ (lowerComp_saddleSurface_cycleAt q) hm)⟩

end Above

end FurtherTheory
