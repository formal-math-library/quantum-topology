/-
Multiples of surfaces that lead every point to its copy.
-/
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.ActColour
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.CopySurfaces
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.IdentityCylinder

/-!
# Multiples of surfaces that join copies

Two states with one picture in the hole are joined by the cylinder with minimal seams.  All other
cylinders that join copies and have the same colours are, up to a power of `ω`, this one, where
`ω ^ 2 = -1`.  Followed by the one back it is the identity, up to a power of `ω`.

## Main definitions and results

* `FurtherTheory.IsCopyMultiple`: multiples of surfaces that join copies.
* `FurtherTheory.IsCopyMultiple.exists_isMinimalMultiple`
* `FurtherTheory.exists_comp_eq_pow_smul_id`
-/

noncomputable section

open BarNatan CategoryTheory ClarkMorrisonWalker Diagram Diagram.PD DisorientedSurface Sum

namespace FurtherTheory

variable {R : Type} [CommRing R] {ω : Rˣ} {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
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
  {g : CodePoint (D.composite (withActive L T) J ν hJ).toCode → Bool}
  {g' : CodePoint (D.composite (withActive L' T) J' ν' hJ').toCode → Bool}
  {g'' : CodePoint (D.composite (withActive L'' T) J'' ν'' hJ'').toCode → Bool}

/-- Colours of the points of two diagrams that alternate at the crossings and agree at copies. -/
structure IsCopyColour (g : CodePoint (D.composite (withActive L T) J ν hJ).toCode → Bool)
    (g' : CodePoint (D.composite (withActive L' T) J' ν' hJ').toCode → Bool) : Prop where
  left : ∃ γ, IsAlternate _ (D.composite (withActive L T) J ν hJ).toCode.2 γ g
  right : ∃ γ, IsAlternate _ (D.composite (withActive L' T) J' ν' hJ').toCode.2 γ g'
  copy {u v} : IsCopy D T J ν hJ J' ν' hJ' u v → g u = g' v

variable (D L L' T J ν hJ J' ν' hJ') in
/-- Two diagrams with one outside have such colours. -/
theorem exists_isCopyColour :
    ∃ (g : CodePoint (D.composite (withActive L T) J ν hJ).toCode → Bool)
      (g' : CodePoint (D.composite (withActive L' T) J' ν' hJ').toCode → Bool),
      IsCopyColour g g' := by
  obtain ⟨_, _, _, g, g', -, -, -, hg, hg', hjoin⟩ :=
    exists_isAlternate_act D (L := L) (L' := L') T J ν hJ J' ν' hJ'
  exact ⟨g, g', ⟨_, hg⟩, ⟨_, hg'⟩, fun h => hjoin _ _ (actJoin_iff.2 ⟨_, _, rfl, rfl, h⟩)⟩

theorem IsCopyColour.symm (h : IsCopyColour g g') : IsCopyColour g' g :=
  ⟨h.right, h.left, fun e => (h.copy e.symm).symm⟩

theorem IsCopyColour.self (h : IsCopyColour g g') : IsCopyColour g g :=
  ⟨h.left, h.left, fun e => e.apply_eq g h.left.choose_spec.1⟩

/-- A disorientation cylinder consists of cylinders and has these colours. -/
theorem exists_isCopySurface (hg : IsCopyColour g g')
    {y : stateObject R ω (D.composite (withActive L T) J ν hJ) a ⟶
      stateObject R ω (D.composite (withActive L' T) J' ν' hJ') a'}
    (hy : IsSeamSurface D T J ν hJ J' ν' hJ' a a' y) :
    ∃ Y, IsCopySurface (a := a) (a' := a') g g' Y ∧ Y.IsCylinders ∧ y = DisCob.ofSurface Y := by
  obtain ⟨-, hp, mate, hs, hm, hY, rfl⟩ := hy
  have c := isCylinders_actSurface hm hp.2.1 hp.2.2 hY.eulerChar_eq_zero
  refine ⟨_, ⟨fun _ => rfl, joinsCopies_actSurface hm, ?_⟩, c, rfl⟩
  refine isColouredBy_of_staysOnPictures hm (staysOnPictures_actMate hs) hg.left.choose_spec
    hg.right.choose_spec (fun p q h => ?_) (c.isSpherical.nonempty_colouring
      (exists_markPotential _ _ _) (exists_markPotential _ _ _))
  obtain ⟨u, v, rfl, rfl, huv⟩ := actJoin_iff.1 h
  exact hg.copy huv

/-- Cylinders that join copies join the same circles. -/
theorem endComp_eq_iff_of_joinsCopies (hl : IsEmpty (L.smoothing (holeState L T a)).Loop)
    {Y Y' : DisorientedSurface
      (disorientedSmoothing _ (D.composite (withActive L T) J ν hJ).toCode.2 a)
      (disorientedSmoothing _ (D.composite (withActive L' T) J' ν' hJ').toCode.2 a')}
    (h : Y.IsCylinders) (h' : Y'.IsCylinders) (hj : JoinsCopies D T J ν hJ J' ν' hJ' Y)
    (hj' : JoinsCopies D T J ν hJ J' ν' hJ' Y') (c c') :
    Y.endComp c = Y.endComp c' ↔ Y'.endComp c = Y'.endComp c' := by
  have e : ∀ c, h.cycleEquiv h.euler c = h'.cycleEquiv h'.euler c := fun c => by
    obtain ⟨f, hf⟩ := exists_loop_cycleAt D T J ν hJ a
    obtain ⟨u, hu, rfl⟩ := (hf c).resolve_right fun ⟨γ, _⟩ => hl.false γ
    obtain ⟨v, hv⟩ := exists_isCopy (J' := J') (ν' := ν') (hJ' := hJ') hu
    exact ((h.bijective h.euler).2.1 ((h.upperComp_cycleEquiv h.euler _).trans
      (joinsCopies_iff.1 hj u v hv))).trans ((h'.bijective h'.euler).2.1
        ((h'.upperComp_cycleEquiv h'.euler _).trans (joinsCopies_iff.1 hj' u v hv))).symm
  have e₁ : ∀ c, Y.endComp c = Y.upperComp (Sum.elim (h.cycleEquiv h.euler) id c) := by
    rintro (c | c)
    exacts [(h.upperComp_cycleEquiv h.euler c).symm, rfl]
  have e₂ : ∀ c, Y'.endComp c = Y'.upperComp (Sum.elim (h.cycleEquiv h.euler) id c) := by
    rintro (c | c)
    exacts [(h'.upperComp_cycleEquiv h'.euler c).symm.trans (congrArg _ (e c).symm), rfl]
  rw [e₁, e₁, e₂, e₂, (h.bijective h.euler).2.1.eq_iff, (h'.bijective h'.euler).2.1.eq_iff]

/-- **Cylinders that join copies and have the same colours differ by a power of `ω`.** -/
theorem IsCopySurface.exists_eq_pow_smul (hω : (ω : R) ^ 2 = -1)
    (hl : IsEmpty (L.smoothing (holeState L T a)).Loop)
    {Y Y' : DisorientedSurface
      (disorientedSmoothing _ (D.composite (withActive L T) J ν hJ).toCode.2 a)
      (disorientedSmoothing _ (D.composite (withActive L' T) J' ν' hJ').toCode.2 a')}
    (hY : IsCopySurface g g' Y) (h : Y.IsCylinders) (hY' : IsCopySurface g g' Y')
    (h' : Y'.IsCylinders) : ∃ k : ℕ, (DisCob.ofSurface Y : stateObject R ω _ a ⟶
      stateObject R ω _ a') = (ω : R) ^ k • DisCob.ofSurface Y' := by
  obtain ⟨k, hk⟩ := DisCob.exists_pow_smul_of_isSpherical
    (exists_markPotential _ (D.composite (withActive L T) J ν hJ).toCode.2 a)
    (exists_markPotential _ (D.composite (withActive L' T) J' ν' hJ').toCode.2 a')
    h.isSpherical h'.isSpherical (endComp_eq_iff_of_joinsCopies hl h h' hY.joinsCopies
      hY'.joinsCopies) hY.isColouredBy hY'.isColouredBy
  exact ⟨k, DisCob.ofSurface_eq_pow_smul hω hk⟩

/-- **The disorientation cylinders forth and back undo each other**, up to a power of `ω`. -/
theorem exists_comp_eq_pow_smul_id (hω : (ω : R) ^ 2 = -1)
    {y : stateObject R ω (D.composite (withActive L T) J ν hJ) a ⟶
      stateObject R ω (D.composite (withActive L' T) J' ν' hJ') a'}
    {y' : stateObject R ω (D.composite (withActive L' T) J' ν' hJ') a' ⟶
      stateObject R ω (D.composite (withActive L T) J ν hJ) a}
    (hy : IsSeamSurface D T J ν hJ J' ν' hJ' a a' y)
    (hy' : IsSeamSurface D T J' ν' hJ' J ν hJ a' a y') : ∃ k : ℕ, y ≫ y' = (ω : R) ^ k • 𝟙 _ := by
  obtain ⟨g, g', hg⟩ := exists_isCopyColour D L L' T J ν hJ J' ν' hJ'
  have hl := hy.2.1.2.1
  obtain ⟨Y, hY, h, rfl⟩ := exists_isCopySurface hg hy
  obtain ⟨Y', hY', h', rfl⟩ := exists_isCopySurface hg.symm hy'
  obtain ⟨Y₀, hY₀, h₀, e₀⟩ := exists_isCopySurface hg.self (isSeamSurface_id (R := R) (ω := ω) hl)
  rw [e₀, SplitSlide.ofSurface_comp (IsHomeomorphic.rfl' _)]
  exact (hY.comp hY').exists_eq_pow_smul hω hl (h.comp h') hY₀ h₀

section Multiple

/-- A multiple of a surface that joins copies, has the colours `g` and `g'` and is as `P` says. -/
def IsCopyMultiple (g : CodePoint (D.composite (withActive L T) J ν hJ).toCode → Bool)
    (g' : CodePoint (D.composite (withActive L' T) J' ν' hJ').toCode → Bool)
    (P : DisorientedSurface
      (disorientedSmoothing _ (D.composite (withActive L T) J ν hJ).toCode.2 a)
      (disorientedSmoothing _ (D.composite (withActive L' T) J' ν' hJ').toCode.2 a') → Prop)
    (x : stateObject R ω (D.composite (withActive L T) J ν hJ) a ⟶
      stateObject R ω (D.composite (withActive L' T) J' ν' hJ') a') : Prop :=
  ∃ (k : R) (Y : _), IsCopySurface g g' Y ∧ P Y ∧ x = k • DisCob.ofSurface Y

variable {P : DisorientedSurface
      (disorientedSmoothing _ (D.composite (withActive L T) J ν hJ).toCode.2 a)
      (disorientedSmoothing _ (D.composite (withActive L' T) J' ν' hJ').toCode.2 a') → Prop}
  {x : stateObject R ω (D.composite (withActive L T) J ν hJ) a ⟶
    stateObject R ω (D.composite (withActive L' T) J' ν' hJ') a'}

theorem IsCopyMultiple.imp (h : IsCopyMultiple g g' P x) {P'} (hP : ∀ Y, P Y → P' Y) :
    IsCopyMultiple g g' P' x := by
  obtain ⟨k, Y, h, hY, e⟩ := h
  exact ⟨k, Y, h, hP Y hY, e⟩

theorem IsCopyMultiple.neg (h : IsCopyMultiple g g' P x) : IsCopyMultiple g g' P (-x) := by
  obtain ⟨k, Y, h, hY, rfl⟩ := h
  exact ⟨-k, Y, h, hY, (neg_smul _ _).symm⟩

theorem IsCopyMultiple.smul (h : IsCopyMultiple g g' P x) (k : R) :
    IsCopyMultiple g g' P (k • x) := by
  obtain ⟨l, Y, h, hY, rfl⟩ := h
  exact ⟨k * l, Y, h, hY, smul_smul k l _⟩

/-- Surfaces that join copies are glued. -/
theorem IsCopyMultiple.comp (h : IsCopyMultiple g g' P x) {P' P''}
    {y : stateObject R ω (D.composite (withActive L' T) J' ν' hJ') a' ⟶
      stateObject R ω (D.composite (withActive L'' T) J'' ν'' hJ'') a''}
    (h' : IsCopyMultiple g' g'' P' y) (hP : ∀ Y Y', P Y → P' Y' → P'' (Y.comp Y')) :
    IsCopyMultiple g g'' P'' (x ≫ y) := by
  obtain ⟨k, Y, h, hY, rfl⟩ := h
  obtain ⟨k', Y', h', hY', rfl⟩ := h'
  refine ⟨k * k', Y.comp Y', h.comp h', hP Y Y' hY hY', ?_⟩
  rw [Linear.smul_comp, Linear.comp_smul, smul_smul,
    SplitSlide.ofSurface_comp (IsHomeomorphic.rfl' _)]

/-- **Between two states with one picture these are multiples of the disorientation cylinder**, if
they consist of cylinders. -/
theorem IsCopyMultiple.exists_isMinimalMultiple (hω : (ω : R) ^ 2 = -1) (hg : IsCopyColour g g')
    (hx : IsCopyMultiple g g' IsCylinders x)
    {y : stateObject R ω (D.composite (withActive L T) J ν hJ) a ⟶
      stateObject R ω (D.composite (withActive L' T) J' ν' hJ') a'}
    (hy : IsSeamSurface D T J ν hJ J' ν' hJ' a a' y) :
    ∃ k, IsMinimalMultiple D T J ν hJ J' ν' hJ' k a a' x := by
  obtain ⟨k, Y, hY, h, rfl⟩ := hx
  obtain ⟨Y', hY', h', e⟩ := exists_isCopySurface hg hy
  obtain ⟨n, hn⟩ := hY.exists_eq_pow_smul hω hy.2.1.2.1 h hY' h'
  exact ⟨k * (ω : R) ^ n, y, hy, by rw [hn, e, smul_smul]⟩

end Multiple

end FurtherTheory
