/-
Surfaces between states of diagrams that differ in a hole, which lead every point to its copy.
-/
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.CopyCircles
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.CylinderBack
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.HoleTriples

/-!
# Surfaces that join copies

A saddle joins each point to itself, and surfaces that join copies can be glued.

## Main definitions and results

* `FurtherTheory.IsCopySurface`, `FurtherTheory.isCopySurface_saddleSurface`
-/

noncomputable section

open BarNatan CategoryTheory ClarkMorrisonWalker Diagram Diagram.PD DisorientedSurface Function Sum

namespace FurtherTheory

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) []}
  {L L' L'' : OrientedTangleDiagram s₀} {T : ∀ j, OrientedTangleDiagram (ss j)}
  {m : ℕ} {J : D.PieceRegion (withActive L T) → Fin m}
  {ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T)}
  {hJ : D.IsRegionGluing (withActive L T) J}
  {m' : ℕ} {J' : D.PieceRegion (withActive L' T) → Fin m'}
  {ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T)}
  {hJ' : D.IsRegionGluing (withActive L' T) J'}
  {m'' : ℕ} {J'' : D.PieceRegion (withActive L'' T) → Fin m''}
  {ν'' : Fin (Fintype.card (D.SeamLoop (withActive L'' T))) ≃ D.SeamLoop (withActive L'' T)}
  {hJ'' : D.IsRegionGluing (withActive L'' T) J''}
  {a : Fin (D.composite (withActive L T) J ν hJ).numCrossings → Bool}
  {a' : Fin (D.composite (withActive L' T) J' ν' hJ').numCrossings → Bool}
  {a'' : Fin (D.composite (withActive L'' T) J'' ν'' hJ'').numCrossings → Bool}

/-- What is constant on edges takes one value at copies in one diagram. -/
theorem IsCopy.apply_eq {u v} (h : IsCopy D T J ν hJ J ν hJ u v) {β : Type*}
    (F : CodePoint (D.composite (withActive L T) J ν hJ).toCode → β)
    (hF : ∀ y, F (inl ((D.composite (withActive L T) J ν hJ).toCode.1.edge y)) = F (inl y)) :
    F u = F v := by
  rcases h with ⟨z, hu, hv⟩ | ⟨x, rfl, rfl⟩
  · exact apply_eq_of_isAtPlace F hF ((isAtMarkedPoint_iff u z).1 hu)
      ((isAtMarkedPoint_iff v z).1 hv)
  · rfl

/-- Copies are copies of one point of a third diagram. -/
theorem IsCopy.exists_between {u v} (h : IsCopy D T J ν hJ J'' ν'' hJ'' u v) :
    ∃ w, IsCopy D T J ν hJ J' ν' hJ' u w ∧ IsCopy D T J' ν' hJ' J'' ν'' hJ'' w v := by
  rcases h with ⟨z, hu, hv⟩ | ⟨x, rfl, rfl⟩
  · obtain ⟨w, hw⟩ := exists_isAtPlace D (withActive L' T) J' ν' hJ' (inl z)
    have hw := (isAtMarkedPoint_iff w z).2 hw
    exact ⟨w, .inl ⟨z, hu, hw⟩, .inl ⟨z, hw, hv⟩⟩
  · exact ⟨_, .inr ⟨x, rfl, rfl⟩, .inr ⟨x, rfl, rfl⟩⟩

/-- **Surfaces that join copies can be glued.** -/
theorem joinsCopies_comp {Y : DisorientedSurface
      (disorientedSmoothing _ (D.composite (withActive L T) J ν hJ).toCode.2 a)
      (disorientedSmoothing _ (D.composite (withActive L' T) J' ν' hJ').toCode.2 a')}
    {Y' : DisorientedSurface _
      (disorientedSmoothing _ (D.composite (withActive L'' T) J'' ν'' hJ'').toCode.2 a'')}
    (h : JoinsCopies D T J ν hJ J' ν' hJ' Y) (h' : JoinsCopies D T J' ν' hJ' J'' ν'' hJ'' Y') :
    JoinsCopies D T J ν hJ J'' ν'' hJ'' (Y.comp Y') :=
  joinsCopies_iff.2 fun u v huv => by
    obtain ⟨w, hw, hw'⟩ := huv.exists_between (J' := J') (ν' := ν') (hJ' := hJ')
    exact lowerComp_comp_eq _ _ (joinsCopies_iff.1 h u w hw) (joinsCopies_iff.1 h' w v hw')

/-- The surface has no dots, joins copies and has on its regions the colours `g` of the points of
its lower end and `g'` of those of its upper end. -/
structure IsCopySurface (g : CodePoint (D.composite (withActive L T) J ν hJ).toCode → Bool)
    (g' : CodePoint (D.composite (withActive L' T) J' ν' hJ').toCode → Bool)
    (Y : DisorientedSurface
      (disorientedSmoothing _ (D.composite (withActive L T) J ν hJ).toCode.2 a)
      (disorientedSmoothing _ (D.composite (withActive L' T) J' ν' hJ').toCode.2 a')) : Prop where
  dots : ∀ r, Y.dots r = 0
  joinsCopies : JoinsCopies D T J ν hJ J' ν' hJ' Y
  isColouredBy : Y.IsColouredBy (endColour _ _ a g) (endColour _ _ a' g')

variable {g : CodePoint (D.composite (withActive L T) J ν hJ).toCode → Bool}
  {g' : CodePoint (D.composite (withActive L' T) J' ν' hJ').toCode → Bool}
  {g'' : CodePoint (D.composite (withActive L'' T) J'' ν'' hJ'').toCode → Bool}

theorem IsCopySurface.comp {Y : DisorientedSurface
      (disorientedSmoothing _ (D.composite (withActive L T) J ν hJ).toCode.2 a)
      (disorientedSmoothing _ (D.composite (withActive L' T) J' ν' hJ').toCode.2 a')}
    {Y' : DisorientedSurface _
      (disorientedSmoothing _ (D.composite (withActive L'' T) J'' ν'' hJ'').toCode.2 a'')}
    (h : IsCopySurface g g' Y) (h' : IsCopySurface g' g'' Y') : IsCopySurface g g'' (Y.comp Y') :=
  ⟨dots_comp h.dots h'.dots, joinsCopies_comp h.joinsCopies h'.joinsCopies,
    h.isColouredBy.comp h'.isColouredBy⟩

variable {b : Fin (D.composite (withActive L T) J ν hJ).numCrossings → Bool}

/-- A surface between states of one diagram joins copies if it joins each point that does not avoid
the outside to itself. -/
theorem joinsCopies_of_cycleAt {Y : DisorientedSurface
      (disorientedSmoothing _ (D.composite (withActive L T) J ν hJ).toCode.2 a)
      (disorientedSmoothing _ (D.composite (withActive L T) J ν hJ).toCode.2 b)}
    (h : ∀ u, ¬AvoidsOutside D T J ν hJ u →
      Y.lowerComp (cycleAt _ (D.composite (withActive L T) J ν hJ).toCode.2 a u) =
        Y.upperComp (cycleAt _ (D.composite (withActive L T) J ν hJ).toCode.2 b u)) :
    JoinsCopies D T J ν hJ J ν hJ Y :=
  joinsCopies_iff.2 fun u v huv => by
    rw [← huv.apply_eq (cycleAt _ (D.composite (withActive L T) J ν hJ).toCode.2 b) cycleAt_edge]
    refine h u fun hu => ?_
    rcases huv with ⟨z, hz, -⟩ | ⟨x, rfl, -⟩
    exacts [hu.1 z hz, hu.2 x rfl]

/-- A saddle joins each point to itself. -/
theorem lowerComp_saddleSurface {P : PD} {o : P.Orientation} {s t : P.State}
    (u : P.Dart ⊕ Fin P.loops) : (P.saddleSurface o s t).lowerComp (cycleAt P o s u) =
      (P.saddleSurface o s t).upperComp (cycleAt P o t u) := by
  refine (endComp_cycleAt _ (inl u)).trans (Eq.trans ?_ (endComp_cycleAt _ (inr u)).symm)
  exact pointComponent_step _ (.inr (.inr (.inr ⟨u, rfl, rfl⟩)))

variable {γ : (D.composite (withActive L T) J ν hJ).toCode.1.Crossing → Bool}

/-- Saddles join copies and have all alternate colours. -/
theorem isCopySurface_saddleSurface
    (hg : IsAlternate _ (D.composite (withActive L T) J ν hJ).toCode.2 γ g) : IsCopySurface g g
      ((D.composite (withActive L T) J ν hJ).toCode.1.saddleSurface
        (D.composite (withActive L T) J ν hJ).toCode.2 a b) :=
  ⟨fun _ => rfl, joinsCopies_of_cycleAt fun u _ => lowerComp_saddleSurface u,
    isColouredBy_saddleSurface hg a b⟩

/-- The differential along an edge is a unit times the saddle. -/
theorem exists_unit_statesDiff {R : Type} [CommRing R] {ω : Rˣ} {X : OrientedTangleDiagram []}
    {s t : Fin X.numCrossings → Bool} {k} (hk : s k = false) (ht : update s k true = t) :
    ∃ z : Rˣ, statesDiff R ω X s t =
      (z : R) • DisCob.ofSurface (X.toCode.1.saddleSurface X.toCode.2 s t) :=
  ⟨(-1) ^ X.toCode.1.laterDisoriented X.toCode.2 s k,
    (edgeMap_edge hk ht.symm).trans (by push_cast; rfl)⟩

/-- Inverses up to units are unique up to units. -/
theorem eq_smul_of_comp_eq {R C : Type*} [CommRing R] [Category C] [Preadditive C] [Linear R C]
    {A B : C} {f : A ⟶ B} (hf : IsIso f) {g k : B ⟶ A} {z w : Rˣ} (hk : f ≫ k = (w : R) • 𝟙 A) :
    ((z : R) • f ≫ g = 𝟙 A → g = ((z⁻¹ * w⁻¹ : Rˣ) : R) • k) ∧
      ((z : R) • g ≫ f = 𝟙 B → g = ((z⁻¹ * w⁻¹ : Rˣ) : R) • k) := by
  obtain rfl : k = (w : R) • inv f :=
    (cancel_epi f).1 (by rw [hk, Linear.comp_smul, IsIso.hom_inv_id])
  have e : ((z⁻¹ * w⁻¹ : Rˣ) : R) • (w : R) • inv f = ((z⁻¹ : Rˣ) : R) • inv f := by
    rw [smul_smul, ← Units.val_mul, inv_mul_cancel_right]
  rw [e]
  constructor <;> intro h
  · rw [← cancel_epi f, Linear.comp_smul, IsIso.hom_inv_id, ← h, smul_smul, Units.inv_mul,
      one_smul]
  · rw [← cancel_mono f, Linear.smul_comp, IsIso.inv_hom_id, ← h, smul_smul, Units.inv_mul,
      one_smul]

section Discs

variable {R : Type} [CommRing R] {ω : Rˣ} {s : Fin 3 → L.State} {u : Fin L.numCrossings × ZMod 4}
  {t : Triples (statesDiff R ω (D.composite (withActive L T) J ν hJ)) (tripleJoin s)}

/-- **A cap closes the circle, joins copies elsewhere and has all alternate colours.** -/
theorem HasDiscs.exists_cap (ht : HasDiscs t u) (hω : (ω : R) ^ 2 = -1) (hs : IsCircleTriple L s)
    (hg : IsAlternate _ (D.composite (withActive L T) J ν hJ).toCode.2 γ g) (o) :
    ∃ (k : R) (Y : _), Y.ClosesBelow (holeCycle D T J ν hJ (tripleJoin s (1, o)) u) ∧
      IsCopySurface g g Y ∧ t.cap o = k • DisCob.ofSurface Y := by
  let X := (D.composite (withActive L T) J ν hJ).toCode
  obtain ⟨U, P, _, hU, hP, e⟩ := ht.cap o
  obtain ⟨c, hc, hc'⟩ := (hs.exists_edge o).1
  have hZ := isCylinders_saddle_comp (hs.isInnerCircle o) ht.inner hP hc hc'
  obtain ⟨K, hK, hb, n, hn⟩ := hZ.exists_back hω (exists_markPotential X.1 X.2 _) hU
  obtain ⟨z, hz⟩ := exists_unit_statesDiff (R := R) (ω := ω)
    (X := D.composite (withActive L T) J ν hJ) hc hc'
  have h := t.edge_cap o
  rw [e, hz, Linear.smul_comp, ← Category.assoc, SplitSlide.ofSurface_comp (IsHomeomorphic.rfl' _)]
    at h
  have hY := isColouredBy_saddleSurface hg (tripleJoin s (0, o)) (tripleJoin s (1, o))
  obtain ⟨_, hY'⟩ := hP.colours (PairCancel.isColouring_upper hY)
  have hPK := hP.comp hU (exists_markPotential X.1 X.2 _) hK
  refine ⟨((z⁻¹ * (ω ^ n)⁻¹ : Rˣ) : R), P.comp K, hPK, ⟨hPK.dots,
    joinsCopies_of_cycleAt fun v hv => ?_, hY'.comp (hb.isColouredBy (hY.comp hY'))⟩, ?_⟩
  · obtain ⟨e, he⟩ := hP.others (cycleAt _ _ _ v) fun e =>
      hv (avoidsOutside_of_cycleAt_eq (hs.isInnerCircle o) ht.inner e)
    exact lowerComp_comp_eq P K he.symm ((hb.comp_eq_iff _ e).2
      (lowerComp_comp_eq _ P (lowerComp_saddleSurface v) he.symm)).symm
  · rw [e, (eq_smul_of_comp_eq (w := ω ^ n) (hZ.isIso (exists_markPotential X.1 X.2 _) hU)
      (hn.trans (by push_cast; rfl))).1 h, Linear.comp_smul,
      SplitSlide.ofSurface_comp (IsHomeomorphic.rfl' _)]

/-- **A birth opens the circle, joins copies elsewhere and has all alternate colours.** -/
theorem HasDiscs.exists_birth (ht : HasDiscs t u) (hω : (ω : R) ^ 2 = -1) (hs : IsCircleTriple L s)
    (hg : IsAlternate _ (D.composite (withActive L T) J ν hJ).toCode.2 γ g) (o) :
    ∃ (k : R) (Y : _), Y.ClosesAbove (holeCycle D T J ν hJ (tripleJoin s (1, o)) u) ∧
      IsCopySurface g g Y ∧ t.birth o = k • DisCob.ofSurface Y := by
  let X := (D.composite (withActive L T) J ν hJ).toCode
  obtain ⟨U, Q, _, hU, hQ, e⟩ := ht.birth o
  obtain ⟨c, hc, hc'⟩ := (hs.exists_edge o).2
  have hZ := isCylinders_comp_saddle (hs.isInnerCircle o) ht.inner hQ hc hc'
  obtain ⟨K, hK, hb, n, hn⟩ := hZ.exists_back hω hU (exists_markPotential X.1 X.2 _)
  obtain ⟨z, hz⟩ := exists_unit_statesDiff (R := R) (ω := ω)
    (X := D.composite (withActive L T) J ν hJ) hc hc'
  have h := t.birth_edge o
  rw [e, hz, Linear.comp_smul, Category.assoc, SplitSlide.ofSurface_comp (IsHomeomorphic.rfl' _)]
    at h
  have hY := isColouredBy_saddleSurface hg (tripleJoin s (1, o)) (tripleJoin s (2, o))
  obtain ⟨_, hY'⟩ := hQ.colours (PairCancel.isColouring_lower hY)
  have hKQ := hQ.comp_left (exists_markPotential X.1 X.2 _) hU hK
  refine ⟨((z⁻¹ * (ω ^ n)⁻¹ : Rˣ) : R), K.comp Q, hKQ, ⟨hKQ.dots,
    joinsCopies_of_cycleAt fun v hv => ?_, (hb.isColouredBy (hY'.comp hY)).comp hY'⟩, ?_⟩
  · obtain ⟨e, he⟩ := hQ.others (cycleAt _ _ _ v) fun e =>
      hv (avoidsOutside_of_cycleAt_eq (hs.isInnerCircle o) ht.inner e)
    exact lowerComp_comp_eq K Q ((hb.comp_eq_iff e _).2
      (lowerComp_comp_eq Q _ he (lowerComp_saddleSurface v))).symm he
  · rw [e, (eq_smul_of_comp_eq (w := ω ^ n) (hZ.isIso hU (exists_markPotential X.1 X.2 _))
      (hn.trans (by push_cast; rfl))).2 h, Linear.smul_comp,
      SplitSlide.ofSurface_comp (IsHomeomorphic.rfl' _)]

end Discs

end FurtherTheory
