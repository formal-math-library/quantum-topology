/-
The layers of the complexes of a third move.
-/
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.ActSeams
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.ActSpherical
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.HoleDiscs
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.JoinState

/-!
# The layers of the complexes of a third move

The states of a layer in the hole of a third move, and the edges of the cube between them.

## Main definitions

* `FurtherTheory.IsLayer`: the states of a layer in the hole.
-/

noncomputable section

open BarNatan CategoryTheory ClarkMorrisonWalker Diagram Diagram.PD Function Sum Triangle

namespace FurtherTheory

section Edge

variable {R : Type} [CommRing R] {ω : Rˣ} {P : PD} {o : P.Orientation} {s t : P.State}

/-- An edge of the cube between two surfaces is zero if the saddle is. -/
theorem comp_edgeMap_comp_eq_zero {A B : DisorientedSmoothing}
    {f : DisorientedSurface A (P.disorientedSmoothing o s)}
    {g : DisorientedSurface (P.disorientedSmoothing o t) B}
    (h : ∀ k, s k = false → t = update s k true →
      DisCob.ofSurface (R := R) (ω := ω) ((f.comp (P.saddleSurface o s t)).comp g) = 0) :
    DisCob.ofSurface f ≫ P.edgeMap o R ω s t ≫ DisCob.ofSurface g = 0 := by
  by_cases he : ∃ k, s k = false ∧ t = update s k true
  · obtain ⟨k, hk, ht⟩ := he
    rw [edgeMap_edge hk ht, Linear.smul_comp, Linear.comp_smul, ← Category.assoc,
      SplitSlide.ofSurface_comp (.rfl' _), SplitSlide.ofSurface_comp (.rfl' _), h k hk ht,
      smul_zero]
  · rw [edgeMap_eq_zero he, Limits.zero_comp, Limits.comp_zero]

end Edge

section Join

variable {R : Type} [CommRing R] {ω : Rˣ} {d : ℕ} {ss : Fin d → List Bool} {s₀ : List Bool}
  {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) []}
  {L : OrientedTangleDiagram s₀} {T : ∀ j, OrientedTangleDiagram (ss j)}
  {m : ℕ} {J : D.PieceRegion (withActive L T) → Fin m}
  {ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T)}
  {hJ : D.IsRegionGluing (withActive L T) J}
  {v : L.State} {o : (Σ j, Fin (T j).numCrossings) → Bool}

/-- The edges at a state that lower and raise a crossing in the hole, on the parts of the states. -/
theorem isIso_statesDiff_joinState {s : Fin 3 → L.State}
    (hs : (∃ k, s 1 k = true ∧ s 0 = update (s 1) k false) ∧
      ∃ k, s 1 k = false ∧ s 2 = update (s 1) k true) {Z : DisCob R ω}
    {p : stateObject R ω (D.composite (withActive L T) J ν hJ) (joinState L T (s 1) o) ⟶ Z}
    {q : Z ⟶ stateObject R ω (D.composite (withActive L T) J ν hJ) (joinState L T (s 1) o)}
    (h : ∀ k, joinState L T (s 1) o ((holeCrossing L T).symm (inl k)) = true →
      IsIso (statesDiff R ω (D.composite (withActive L T) J ν hJ)
        (update (joinState L T (s 1) o) ((holeCrossing L T).symm (inl k)) false)
          (joinState L T (s 1) o) ≫ p))
    (h' : ∀ k, joinState L T (s 1) o ((holeCrossing L T).symm (inl k)) = false →
      IsIso (q ≫ statesDiff R ω (D.composite (withActive L T) J ν hJ) (joinState L T (s 1) o)
        (update (joinState L T (s 1) o) ((holeCrossing L T).symm (inl k)) true))) :
    IsIso (statesDiff R ω (D.composite (withActive L T) J ν hJ) (joinState L T (s 0) o)
      (joinState L T (s 1) o) ≫ p) ∧
    IsIso (q ≫ statesDiff R ω (D.composite (withActive L T) J ν hJ) (joinState L T (s 1) o)
      (joinState L T (s 2) o)) := by
  have low : ∀ {X : OrientedTangleDiagram []} {s s' t} {p : stateObject R ω X t ⟶ Z}, s = s' →
    IsIso (statesDiff R ω X s t ≫ p) → IsIso (statesDiff R ω X s' t ≫ p) := fun e h => e ▸ h
  have high : ∀ {X : OrientedTangleDiagram []} {s s' t} {q : Z ⟶ stateObject R ω X t}, s = s' →
    IsIso (q ≫ statesDiff R ω X t s) → IsIso (q ≫ statesDiff R ω X t s') := fun e h => e ▸ h
  obtain ⟨⟨k, hk, hk'⟩, l, hl, hl'⟩ := hs
  exact ⟨low ((update_joinState_inl k false).trans (congrArg (joinState L T · o) hk'.symm))
      (h k ((congrFun holeState_joinState k).trans hk)),
    high ((update_joinState_inl l true).trans (congrArg (joinState L T · o) hl'.symm))
      (h' l ((congrFun holeState_joinState l).trans hl))⟩

/-- A circle of the part of a state in the hole. -/
theorem nonempty_loop_joinState (h : Nonempty (L.smoothing v).Loop) :
    Nonempty (L.smoothing (holeState L T (joinState L T v o))).Loop := by
  rwa [holeState_joinState]

end Join

/-- The states of a layer in the hole: the middle one has the small circle. -/
structure IsLayer {s₀ : List Bool} {L : OrientedTangleDiagram s₀} (s : Fin 3 → L.State) : Prop where
  injective : Function.Injective s
  loop : Nonempty (L.smoothing (s 1)).Loop
  down : ∃ k, s 1 k = true ∧ s 0 = update (s 1) k false
  up : ∃ k, s 1 k = false ∧ s 2 = update (s 1) k true
  skip : ¬∃ k, s 0 k = false ∧ s 2 = update (s 0) k true

/-- The edge of a layer to the state with the circle. -/
theorem IsLayer.edge {s₀ : List Bool} {L : OrientedTangleDiagram s₀} {s : Fin 3 → L.State}
    (hs : IsLayer s) : ∃ k, s 0 k = false ∧ s 1 = update (s 0) k true := by
  obtain ⟨k, hk, e⟩ := hs.down
  exact ⟨k, by rw [e, update_self], by rw [e, update_idem, ← hk, update_eq_self]⟩

end FurtherTheory
