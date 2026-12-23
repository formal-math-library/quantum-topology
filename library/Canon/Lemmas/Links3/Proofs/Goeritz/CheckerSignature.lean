import Canon.Lemmas.FloerTheory.AbsoluteGrading.Maslov.MatrixSignature
import Canon.Lemmas.Links3.Goeritz.RegionLaplacian
import Canon.Published3.LinkDiagram.ComplementaryColouring

/-!
# The signature of the Goeritz form of a checkerboard graph

`Goeritz.checkerSig D χ` is the signature of a quadratic form on the circles of the state whose
circles are the regions of colour `true`.  The official signature
`Published3.LinkDiagram.goeritzSignature` is that of a matrix with the white regions as indices,
white being `false`.  The two agree when the colours are exchanged.

## Main result

* `Published3.Links.CheckerSignature.checkerSig_eq_goeritzSignature`
-/

open Diagram Published3.LinkDiagram Published3.LinkDiagram.RegionLaplacian

namespace Published3.Links.CheckerSignature

variable {D : PD} {χ : D.Dart → Bool}

/-- The end of the arc of a dart at which the corner is white. -/
def whiteEnd (χ : D.Dart → Bool) (d : D.Dart) : D.Dart := if χ d = false then d else D.edge d

/-- The corner at the white end is white. -/
theorem whiteEnd_white (hχ : D.IsCheckerboardColouring χ) (d : D.Dart) :
    χ (whiteEnd χ d) = false := by
  unfold whiteEnd
  split_ifs with h
  · exact h
  · rw [hχ.2, eq_true_of_ne_false h, Bool.not_true]

/-- The white region on the boundary of the arc of a dart. -/
def whiteAt (hχ : D.IsCheckerboardColouring χ) (d : D.Dart) : WhiteRegion D χ :=
  ⟨regionAt D (whiteEnd χ d), .inl ⟨whiteEnd χ d, whiteEnd_white hχ d, rfl⟩⟩

/-- The state of the colouring, at any dart of the crossing. -/
theorem checkerState_eq (hχ : D.IsCheckerboardColouring χ) (d : D.Dart) :
    D.checkerState (fun d ↦ !χ d) d.1 = (D.isOver d != !χ d) := by
  have key : ∀ f g : ZMod 4 → Bool, (∀ j, f (j + 1) = !f j) → (∀ j, g (j + 1) = !g j) →
      ∀ j, (f 0 != !g 0) = (f j != !g j) := by decide
  exact key (fun j ↦ D.isOver (d.1, j)) (fun j ↦ χ (d.1, j)) (D.isOver_rot d.1)
    (fun j ↦ D.checkerboard_rot hχ.1 hχ.2 (d.1, j)) d.2

/-- The arcs of the state turn around the white corners. -/
theorem smooth_checkerState (hχ : D.IsCheckerboardColouring χ) {d : D.Dart} (h : χ d = true) :
    D.smooth (D.checkerState fun d ↦ !χ d) d = D.rot d := by
  unfold PD.smooth
  rw [if_pos]
  · rfl
  · rw [checkerState_eq hχ, h, Bool.not_true, Bool.bne_false]

/-- The white regions label the circles of the state of the colouring. -/
theorem isCircleLabel_whiteAt (hχ : D.IsCheckerboardColouring χ) :
    D.IsCircleLabel (D.checkerState fun d ↦ !χ d) (whiteAt hχ) := by
  set t := D.checkerState fun d ↦ !χ d
  have hedge (d : D.Dart) : StateCircles.circleSetoid D.edge (D.smooth t) d (D.edge d) :=
    .rel _ _ (Or.inl rfl)
  have hend (d : D.Dart) : StateCircles.circleSetoid D.edge (D.smooth t) d (whiteEnd χ d) := by
    unfold whiteEnd
    split_ifs
    · exact .refl d
    · exact hedge d
  intro d d'
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hcycle : ∀ (m : ℕ) (e : D.Dart), χ e = false →
        StateCircles.circleSetoid D.edge (D.smooth t) e ((D.nextCorner ^ m) e) := by
      intro m
      induction m with
      | zero => exact fun e _ ↦ .refl e
      | succ m ih =>
        intro e he
        rw [pow_succ, Equiv.Perm.mul_apply]
        refine .trans _ _ _ ?_ (ih _ ((hχ.1 e).trans he))
        refine .trans _ _ _ (hedge e) (.rel _ _ (Or.inr ?_))
        exact (smooth_checkerState hχ ((hχ.2 e).trans (congrArg not he))).symm
    obtain ⟨m, hm⟩ := (regionAt_eq_iff.1 (congrArg Subtype.val h)).exists_nat_pow_eq
    refine .trans _ _ _ (hend d) (.trans _ _ _ ?_ (.symm _ _ (hend d')))
    rw [← hm]
    exact hcycle m _ (whiteEnd_white hχ d)
  · obtain ⟨h1, h2⟩ := Goeritz.not_checkerboard hχ.1 hχ.2
    let f (r : Region D) : ℝ := ((Fintype.equivFin (Region D) r : ℕ) : ℝ)
    have hf : Function.Injective f := fun r s h ↦
      (Fintype.equivFin (Region D)).injective (Fin.ext (Nat.cast_injective h))
    have hx : (fun d ↦ f (regionAt D d)) ∈ Goeritz.faceSpace D := fun d ↦
      congrArg f (regionAt_eq_iff.2 (Equiv.Perm.sameCycle_apply_left.2 (.refl D.nextCorner d)))
    have ht (e : D.Dart) : Goeritz.atTrue (fun d ↦ !χ d) (fun d ↦ f (regionAt D d)) e =
        f (regionAt D (whiteEnd χ e)) := by
      cases h : χ e <;> simp [Goeritz.atTrue, whiteEnd, h]
    exact Subtype.ext (hf ((ht d).symm.trans
      ((Goeritz.atTrue_eq_of_circle h1 h2 hx h).trans (ht d'))))

/-- The white region on the boundary of the arc of a dart has a corner at the crossing of the dart:
the dart itself or the next one. -/
theorem whiteAt_eq (hχ : D.IsCheckerboardColouring χ) (d : D.Dart) :
    (whiteAt hχ d).1 = regionAt D (if χ d = true then D.rot d else d) := by
  cases h : χ d
  · exact congrArg (regionAt D) (if_pos h)
  · have h' : χ (D.rot d) = false := by rw [D.checkerboard_rot hχ.1 hχ.2, h, Bool.not_true]
    rw [← (isCircleLabel_whiteAt hχ).apply_smooth d, smooth_checkerState hχ h]
    exact congrArg (regionAt D) (if_pos h')

/-- The weight of a crossing is its incidence number. -/
theorem stateWeight_checkerState (hχ : D.IsCheckerboardColouring χ) (c : D.Crossing) :
    Goeritz.stateWeight (D.checkerState (fun d ↦ !χ d) c) = (incidenceNumber D ⟨χ, hχ⟩ c : ℝ) := by
  have key : ∀ f g : ZMod 4 → Bool, (∀ j, f (j + 1) = !f j) → (∀ j, g (j + 1) = !g j) →
      ((f 0 != !g 0) = false ↔ ∀ i, g i = true → f i = false) := by decide
  have h : D.checkerState (fun d ↦ !χ d) c = false ↔ IsPositiveEdge D χ c :=
    (key (fun j ↦ D.isOver (c, j)) (fun j ↦ χ (c, j)) (D.isOver_rot c)
      (fun j ↦ D.checkerboard_rot hχ.1 hχ.2 (c, j))).trans (isPositiveEdge_iff c).symm
  unfold incidenceNumber Goeritz.stateWeight
  by_cases hc : IsPositiveEdge D χ c
  · simp [hc, h.2 hc]
  · simp [hc, eq_true_of_ne_false (h.not.2 hc)]

/-- The signature of the checkerboard graph of the white regions. -/
theorem checkerSig_not (hχ : D.IsCheckerboardColouring χ) :
    Goeritz.checkerSig D (fun d ↦ !χ d) = goeritzSignature D ⟨χ, hχ⟩ := by
  have hs : ((unreducedGoeritzMatrix D ⟨χ, hχ⟩).map (Int.cast : ℤ → ℝ)).IsSymm :=
    (isSymm hχ).map _
  have hr := isCircleLabel_whiteAt hχ
  rw [Goeritz.checkerSig_eq hr, goeritzSignature,
    FloerTheory.AbsoluteGrading.signature_eq_sig_toQuadraticForm' hs]
  refine congrArg _ (QuadraticMap.ext fun y ↦ ?_)
  let x (r : Region D) : ℝ := if h : _ then y ⟨r, h⟩ else 0
  have hx (r : WhiteRegion D χ) : x r.1 = y r := dif_pos r.2
  have hQ := dotProduct_mulVec hχ x
  simp only [hx] at hQ
  refine Eq.trans ?_ (hQ.symm.trans ?_)
  · rw [Goeritz.taitForm, Goeritz.edgeForm_apply]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [stateWeight_checkerState hχ, ← hx, ← hx, whiteAt_eq, whiteAt_eq]
    have h2 : χ (c, 2) = χ (c, 0) := D.checkerboard_opp hχ.1 hχ.2 (c, 0)
    unfold whiteDart
    rw [h2]
    cases χ (c, 0) <;> rfl
  · simp [Matrix.toQuadraticForm', Matrix.toLinearMap₂'_apply']

/-- **The signature of the checkerboard graph** of the regions of colour `true` is the official
signature of the Goeritz matrix of the colouring with the colours exchanged. -/
theorem checkerSig_eq_goeritzSignature (hχ : D.IsCheckerboardColouring χ) :
    Goeritz.checkerSig D χ = goeritzSignature D (complementaryColouring ⟨χ, hχ⟩) := by
  have h := checkerSig_not (complementaryColouring ⟨χ, hχ⟩).2
  simpa only [complementaryColouring, Bool.not_not] using h

end Published3.Links.CheckerSignature
