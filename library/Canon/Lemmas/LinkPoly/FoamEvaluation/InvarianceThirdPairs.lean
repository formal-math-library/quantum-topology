/-
The upper pairs and the lower corners of two overlapping cubes of a third move.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComplexAssembly
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComplexCommute

/-!
# Turns between corners

For crossings `a`, `b`, `c` with `b` smoothed, a natural section of the steps at `c` out of the
states with a thick edge at `a` gives the turn from a thick edge at `a` to one at `c`: up by the
section and down by the step at `a`.  Turns commute with the steps at the other crossings, and
followed by the step at `c` they are the step at `a`.  So in the ambient diagram with crossings
`p`, `q`, `r`, `s`, whose two cubes stand on `p`, `q`, `r` and on `q`, `r`, `s`, the turn from `q`
to `s` matches the lower corners and two turns match the upper pairs.

* `GlFoam.DrawnDiagram.NaturalSection`: the sections.
* `GlFoam.DrawnDiagram.NaturalSection.turn`: the turn, with `turn_step` and `step_turn`.
* `GlFoam.DrawnDiagram.NaturalSection.step_pair_first`,
  `GlFoam.DrawnDiagram.NaturalSection.step_pair_second`: the steps out of a turned pair.
* `GlFoam.DrawnDiagram.NaturalSection.TurnBack`: maps back that make the turn an isomorphism.
-/

namespace GlFoam

set_option maxSynthPendingDepth 3

/-- A map with a map back such that both round trips square to one is an isomorphism. -/
def linearEquivOfInvolutions {R A B : Type*} [Semiring R] [AddCommMonoid A] [Module R A]
    [AddCommMonoid B] [Module R B] (f : A →ₗ[R] B) (g : B →ₗ[R] A)
    (hA : ∀ x, g (f (g (f x))) = x) (hB : ∀ y, f (g (f (g y))) = y) : A ≃ₗ[R] B :=
  LinearEquiv.ofLinearMap f (g ∘ₗ f ∘ₗ g) (LinearMap.ext hB) (LinearMap.ext hA)

namespace DrawnDiagram

variable {D : DrawnDiagram} {N : ℕ} {k : Type} [CommRing k]

/-- The state space of a state. -/
abbrev StateModule (D : DrawnDiagram) (N : ℕ) (k : Type) [CommRing k] (z : D.State) : Type :=
  StateSpace N k (D.resolution z)

/-- Natural sections of the steps at `c` out of the states with a thick edge at `a` and the
smoothing at `b`. -/
structure NaturalSection (D : DrawnDiagram) (N : ℕ) (k : Type) [CommRing k]
    (a b c : Fin D.numCrossings) where
  /-- The crossings are different. -/
  ne : a ≠ c
  /-- The section. -/
  G : ∀ {z z' : D.State}, D.IsStepAt c z z' → (z a : ℕ) = 1 → (z b : ℕ) = 0 →
    (StateModule D N k z' →ₗ[SymPoly N k] StateModule D N k z)
  /-- It is a section of the step. -/
  step_G : ∀ {z z' : D.State} (h : D.IsStepAt c z z') (ha : (z a : ℕ) = 1) (hb : (z b : ℕ) = 0)
    (x : StateModule D N k z'), StateSpace.foamMap N k (D.stepFoam h) (G h ha hb x) = x
  /-- It commutes with the steps at the other crossings. -/
  G_step : ∀ {d : Fin D.numCrossings}, d ≠ a → d ≠ b → d ≠ c → ∀ {z z' w w' : D.State}
    (hz : D.IsStepAt c z z') (hw : D.IsStepAt c w w') (ha : (z a : ℕ) = 1) (hb : (z b : ℕ) = 0)
    (ha' : (w a : ℕ) = 1) (hb' : (w b : ℕ) = 0) (h : D.IsStepAt d z w)
    (h' : D.IsStepAt d z' w') (x : StateModule D N k z'),
    G hw ha' hb' (StateSpace.foamMap N k (D.stepFoam h') x) =
      StateSpace.foamMap N k (D.stepFoam h) (G hz ha hb x)
  /-- It keeps the degrees. -/
  G_mem_part : ∀ {z z' : D.State} (h : D.IsStepAt c z z') (ha : (z a : ℕ) = 1)
    (hb : (z b : ℕ) = 0) {j : ℤ} {x : StateModule D N k z'},
    x ∈ StateSpace.part N k (D.resolution z') (j - D.stateShift N z') →
      G h ha hb x ∈ StateSpace.part N k (D.resolution z) (j - D.stateShift N z)

namespace NaturalSection

variable {a b c : Fin D.numCrossings} (S : NaturalSection D N k a b c)
  {z z' z'' : D.State}

/-- The turn from a thick edge at `a` to one at `c`. -/
noncomputable def turn (h : D.IsStepAt c z z') (h' : D.IsStepAt a z z'') (ha : (z a : ℕ) = 1)
    (hb : (z b : ℕ) = 0) : StateModule D N k z' →ₗ[SymPoly N k] StateModule D N k z'' :=
  (StateSpace.foamMap N k (D.stepFoam h')).comp (S.G h ha hb)

/-- Followed by the step at `c` the turn is the step at `a`. -/
theorem step_turn {u : D.State} (h : D.IsStepAt c z z') (h' : D.IsStepAt a z z'')
    (ha : (z a : ℕ) = 1) (hb : (z b : ℕ) = 0) (g : D.IsStepAt c z'' u) (g' : D.IsStepAt a z' u)
    (x : StateModule D N k z') :
    StateSpace.foamMap N k (D.stepFoam g) (S.turn h h' ha hb x) =
      StateSpace.foamMap N k (D.stepFoam g') x := by
  have e := LinearMap.congr_fun (foamMap_stepFoam_comm N k S.ne h' g h g') (S.G h ha hb x)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, S.step_G] at e
  exact e

/-- The turn commutes with the steps at the other crossings. -/
theorem turn_step {d : Fin D.numCrossings} (hda : d ≠ a) (hdb : d ≠ b) (hdc : d ≠ c)
    {w w' w'' : D.State} (hz : D.IsStepAt c z z') (hz' : D.IsStepAt a z z'')
    (hw : D.IsStepAt c w w') (hw' : D.IsStepAt a w w'') (ha : (z a : ℕ) = 1) (hb : (z b : ℕ) = 0)
    (ha' : (w a : ℕ) = 1) (hb' : (w b : ℕ) = 0) (h : D.IsStepAt d z w) (h' : D.IsStepAt d z' w')
    (h'' : D.IsStepAt d z'' w'') (x : StateModule D N k z') :
    S.turn hw hw' ha' hb' (StateSpace.foamMap N k (D.stepFoam h') x) =
      StateSpace.foamMap N k (D.stepFoam h'') (S.turn hz hz' ha hb x) := by
  simp only [turn, LinearMap.comp_apply]
  rw [S.G_step hda hdb hdc hz hw ha hb ha' hb' h h']
  exact LinearMap.congr_fun (foamMap_stepFoam_comm N k hda h hw' hz' h'') (S.G hz ha hb x)

/-- The turn keeps the degrees. -/
theorem turn_mem_part (h : D.IsStepAt c z z') (h' : D.IsStepAt a z z'') (ha : (z a : ℕ) = 1)
    (hb : (z b : ℕ) = 0) {j : ℤ} {x : StateModule D N k z'}
    (hx : x ∈ StateSpace.part N k (D.resolution z') (j - D.stateShift N z')) :
    S.turn h h' ha hb x ∈ StateSpace.part N k (D.resolution z'') (j - D.stateShift N z'') := by
  rw [turn, LinearMap.comp_apply, D.stateShift_step N h',
    show j - (D.stateShift N z - 1) = j - D.stateShift N z + 1 by ring]
  exact D.foamMap_stepFoam_mem_part k N h' (S.G_mem_part h ha hb hx)

variable {p q r s : Fin D.numCrossings} (T : NaturalSection D N k q r s)
  (S' : NaturalSection D N k p q r)

/-- **The pair `r`, `s` down to `s`.**  The two turns followed by the step at `r` are the step at
`p` followed by the turn from `q` to `s`. -/
theorem step_pair_first (hpr : p ≠ r) (hps : p ≠ s) {zPQ zPQS zPS zPRS zRS zQ zQS zS : D.State}
    (h₁ : D.IsStepAt s zPQS zPQ) (h₂ : D.IsStepAt q zPQS zPS) (h₃ : D.IsStepAt r zPRS zPS)
    (h₄ : D.IsStepAt p zPRS zRS) (h₅ : D.IsStepAt r zRS zS) (h₆ : D.IsStepAt p zPQ zQ)
    (h₇ : D.IsStepAt s zQS zQ) (h₈ : D.IsStepAt q zQS zS) (e : D.IsStepAt p zPS zS)
    (e' : D.IsStepAt p zPQS zQS) (ha₁ : (zPQS q : ℕ) = 1) (hb₁ : (zPQS r : ℕ) = 0)
    (ha₂ : (zPRS p : ℕ) = 1) (hb₂ : (zPRS q : ℕ) = 0) (ha₃ : (zQS q : ℕ) = 1)
    (hb₃ : (zQS r : ℕ) = 0) (x : StateModule D N k zPQ) :
    StateSpace.foamMap N k (D.stepFoam h₅)
        (S'.turn h₃ h₄ ha₂ hb₂ (T.turn h₁ h₂ ha₁ hb₁ x)) =
      T.turn h₇ h₈ ha₃ hb₃ (StateSpace.foamMap N k (D.stepFoam h₆) x) := by
  rw [S'.step_turn h₃ h₄ ha₂ hb₂ h₅ e,
    T.turn_step (fun h => absurd (h ▸ ha₂) (by rw [hb₂]; exact zero_ne_one)) hpr hps h₁ h₂ h₇ h₈
      ha₁ hb₁ ha₃ hb₃ e' h₆ e]

/-- **The pair `r`, `s` down to `r`.**  The two turns followed by the step at `s` are the step at
`q` followed by the turn from `p` to `r`. -/
theorem step_pair_second (hsp : s ≠ p) (hsq : s ≠ q) (hsr : s ≠ r)
    {zPQ zPQS zPS zPRS zRS zP zPR zR : D.State}
    (h₁ : D.IsStepAt s zPQS zPQ) (h₂ : D.IsStepAt q zPQS zPS) (h₃ : D.IsStepAt r zPRS zPS)
    (h₄ : D.IsStepAt p zPRS zRS) (h₅ : D.IsStepAt s zRS zR) (h₆ : D.IsStepAt q zPQ zP)
    (h₇ : D.IsStepAt r zPR zP) (h₈ : D.IsStepAt p zPR zR) (e : D.IsStepAt s zPS zP)
    (e' : D.IsStepAt s zPRS zPR) (ha₁ : (zPQS q : ℕ) = 1) (hb₁ : (zPQS r : ℕ) = 0)
    (ha₂ : (zPRS p : ℕ) = 1) (hb₂ : (zPRS q : ℕ) = 0) (ha₃ : (zPR p : ℕ) = 1)
    (hb₃ : (zPR q : ℕ) = 0) (x : StateModule D N k zPQ) :
    StateSpace.foamMap N k (D.stepFoam h₅)
        (S'.turn h₃ h₄ ha₂ hb₂ (T.turn h₁ h₂ ha₁ hb₁ x)) =
      S'.turn h₇ h₈ ha₃ hb₃ (StateSpace.foamMap N k (D.stepFoam h₆) x) := by
  rw [← S'.turn_step hsp hsq hsr h₃ h₄ h₇ h₈ ha₂ hb₂ ha₃ hb₃ e' e h₅,
    T.step_turn h₁ h₂ ha₁ hb₁ e h₆]

/-- Maps back with which both round trips of the turn square to one. -/
structure TurnBack where
  /-- The map back. -/
  back : ∀ {z z' z'' : D.State}, D.IsStepAt c z z' → D.IsStepAt a z z'' → (z a : ℕ) = 1 →
    (z b : ℕ) = 0 → (StateModule D N k z'' →ₗ[SymPoly N k] StateModule D N k z')
  /-- The round trip at the first corner squares to one. -/
  sq : ∀ {z z' z'' : D.State} (h : D.IsStepAt c z z') (h' : D.IsStepAt a z z'')
    (ha : (z a : ℕ) = 1) (hb : (z b : ℕ) = 0) (x : StateModule D N k z'),
    back h h' ha hb (S.turn h h' ha hb (back h h' ha hb (S.turn h h' ha hb x))) = x
  /-- So does that at the second. -/
  sq' : ∀ {z z' z'' : D.State} (h : D.IsStepAt c z z') (h' : D.IsStepAt a z z'')
    (ha : (z a : ℕ) = 1) (hb : (z b : ℕ) = 0) (y : StateModule D N k z''),
    S.turn h h' ha hb (back h h' ha hb (S.turn h h' ha hb (back h h' ha hb y))) = y
  /-- The map back keeps the degrees. -/
  back_mem_part : ∀ {z z' z'' : D.State} (h : D.IsStepAt c z z') (h' : D.IsStepAt a z z'')
    (ha : (z a : ℕ) = 1) (hb : (z b : ℕ) = 0) {j : ℤ} {y : StateModule D N k z''},
    y ∈ StateSpace.part N k (D.resolution z'') (j - D.stateShift N z'') →
      back h h' ha hb y ∈ StateSpace.part N k (D.resolution z') (j - D.stateShift N z')

namespace TurnBack

variable {S} (B : S.TurnBack) (h : D.IsStepAt c z z') (h' : D.IsStepAt a z z'')
  (ha : (z a : ℕ) = 1) (hb : (z b : ℕ) = 0)

/-- The turn as an isomorphism. -/
noncomputable def equiv : StateModule D N k z' ≃ₗ[SymPoly N k] StateModule D N k z'' :=
  linearEquivOfInvolutions (S.turn h h' ha hb) (B.back h h' ha hb) (B.sq h h' ha hb)
    (B.sq' h h' ha hb)

/-- Its inverse keeps the degrees. -/
theorem symm_mem_part {j : ℤ} {y : StateModule D N k z''}
    (hy : y ∈ StateSpace.part N k (D.resolution z'') (j - D.stateShift N z'')) :
    (B.equiv h h' ha hb).symm y ∈
      StateSpace.part N k (D.resolution z') (j - D.stateShift N z') :=
  B.back_mem_part h h' ha hb (S.turn_mem_part h h' ha hb (B.back_mem_part h h' ha hb hy))

end TurnBack

end NaturalSection

end DrawnDiagram

end GlFoam
