/-
The final framed Kontsevich integral of a tangle without closed components.
-/
import Canon.Kontsevich.FinalFramedTangle

/-!
# The final framed integral of a tangle made of arcs

The final framed Kontsevich integral is defined for tangles whose components are arcs or closed
curves. For a tangle without closed components every ingredient of the definition is the
corresponding ingredient of the Kontsevich integral of a string link, so the two series have the
same terms. The components of such a tangle are intervals, but the family of their kinds is only
propositionally the constant family, so the terms are compared by a heterogeneous equality.

## Main results

* `Kontsevich.finalFramedTangleIntegral.coefficient_eq_of_arcs`: the coefficients of the chord
  diagrams agree.
* `Kontsevich.finalFramedTangleIntegral.term_heq_of_arcs`: the terms agree.
* `Kontsevich.finalFramedTangleIntegral_heq_stringLinkIntegral`: the terms of the two series
  agree.
-/

noncomputable section

namespace Kontsevich

namespace finalFramedTangleIntegral

open Jacobi MeasureTheory Set
open stringLinkIntegral (framingFactor humpPower)

variable {m : ℕ}

/-- The components of a tangle without closed components are intervals. -/
theorem kind_of_arcs (m : ℕ) : kind m 0 = fun _ => SiteKind.interval := by
  funext i
  exact Fin.append_left _ _ i

/-- The components of a tangle without closed components are its arcs. -/
theorem point_of_arcs (T : TangleB m 0) : point T = T.arc := by
  funext i
  exact Fin.append_left T.arc T.circle i

/-- The parameters on a tangle without closed components are those of its arcs. -/
theorem parameters_of_arcs (m : ℕ) : parameters m 0 = fun _ => Icc (0 : ℝ) 1 := by
  funext i
  exact Fin.append_left _ _ i

/-- The inner parameters on a tangle without closed components are those of its arcs. -/
theorem innerParameters_of_arcs (m : ℕ) : innerParameters m 0 = fun _ => Ioo (0 : ℝ) 1 := by
  funext i
  exact Fin.append_left _ _ i

/-- On a tangle without closed components the height is the height along the arcs. -/
theorem height_of_arcs (T : TangleB m 0) : height T = T.arcHeight := by
  funext i s
  unfold height TangleB.arcHeight
  rw [point_of_arcs]

/-- On a tangle without closed components the complex coordinate is that of the integral of a
string link. -/
theorem planar_of_arcs (T : TangleB m 0) : planar T = stringLinkIntegral.planar T := by
  funext i s
  unfold planar stringLinkIntegral.planar
  rw [point_of_arcs]

/-- On a tangle without closed components the horizontal chords are those of the integral of a
string link. -/
theorem isChord_iff_of_arcs (T : TangleB m 0) (τ : ℝ) (q : (Fin m × ℝ) × (Fin m × ℝ)) :
    IsChord T τ q ↔ stringLinkIntegral.IsChord T τ q := by
  unfold IsChord stringLinkIntegral.IsChord
  rw [parameters_of_arcs, height_of_arcs]

/-- On a tangle without closed components the signs of the points are those of the integral of
a string link. -/
theorem sign_of_arcs (T : TangleB m 0) : sign T = stringLinkIntegral.sign T := by
  funext p
  unfold sign stringLinkIntegral.sign
  rw [height_of_arcs]

/-- On a tangle without closed components the forms of the chords are those of the integral of
a string link. -/
theorem chordForm_of_arcs (T : TangleB m 0) : chordForm T = stringLinkIntegral.chordForm T := by
  funext q
  unfold chordForm stringLinkIntegral.chordForm finalFramedTangleIntegral.slope
    stringLinkIntegral.slope
  rw [height_of_arcs, planar_of_arcs]

/-- On a tangle without closed components the regular levels are those of the integral of a
string link. -/
theorem isRegularLevel_iff_of_arcs (T : TangleB m 0) (τ : ℝ) :
    IsRegularLevel T τ ↔ stringLinkIntegral.IsRegularLevel T τ := by
  unfold IsRegularLevel stringLinkIntegral.IsRegularLevel
  rw [parameters_of_arcs, height_of_arcs]
  exact Iff.rfl

/-- On a tangle without closed components the coefficient of a chord diagram is its coefficient
in the integral of a string link. -/
theorem coefficient_eq_of_arcs (T : TangleB m 0) (d : ℕ) (W : Fin m → List (Fin d × Bool)) :
    coefficient T d W = stringLinkIntegral.coefficient T d W := by
  unfold coefficient stringLinkIntegral.coefficient
  simp only [isRegularLevel_iff_of_arcs, isChord_iff_of_arcs, sign_of_arcs, chordForm_of_arcs]
  rfl

/-- On a tangle without closed components the number of maxima on a component is the number of
maxima inside the strand. -/
theorem numMaxima_eq_of_arcs (T : TangleB m 0) (i : Fin m) :
    numMaxima T i = stringLinkIntegral.numMaxima T i := by
  unfold numMaxima stringLinkIntegral.numMaxima
  rw [innerParameters_of_arcs, height_of_arcs]

/-- On a tangle without closed components the integral without framing is that of the string
link. -/
theorem unframedTerm_heq_of_arcs (T : TangleB m 0) :
    HEq (unframedTerm T) (stringLinkIntegral.unframedTerm T) := by
  have key : ∀ κ : Fin m → SiteKind, κ = (fun _ => SiteKind.interval) →
      HEq (fun d => ∑ᶠ W : Fin m → List (Fin d × Bool), coefficient T d W • deframed κ W)
        (stringLinkIntegral.unframedTerm T) := by
    rintro κ rfl
    refine heq_of_eq (funext fun d => ?_)
    unfold stringLinkIntegral.unframedTerm
    simp only [coefficient_eq_of_arcs]
    rfl
  exact key _ (kind_of_arcs m)

/-- Acting along the components of a list by equal series gives equal results, whatever the
name of the kinds of the components. -/
theorem foldr_act_heq_of_eq {n : ℕ} {κ κ' : Fin n → SiteKind} (h : κ = κ')
    (hκ : ∀ i, κ i = SiteKind.interval ∨ κ i = SiteKind.circle)
    (hκ' : ∀ i, κ' i = SiteKind.interval ∨ κ' i = SiteKind.circle)
    {x x' : Fin n → ℕ → ClosedSpace ℂ} (hx : x = x') (l : List (Fin n))
    {y : ℕ → TangleSpace ℂ κ} {y' : ℕ → TangleSpace ℂ κ'} (hy : HEq y y') :
    HEq (l.foldr (fun i y => act κ i (hκ i) (x i) y) y)
      (l.foldr (fun i y => act κ' i (hκ' i) (x' i) y) y') := by
  subst h hx
  cases hy
  rfl

/-- On a tangle without closed components the framed integral is that of the string link. -/
theorem framedTerm_heq_of_arcs (T : TangleB m 0) (w : Fin m → ℤ) :
    HEq (framedTerm T w) (stringLinkIntegral.framedTerm T w) :=
  foldr_act_heq_of_eq (kind_of_arcs m) (kind_eq m 0) (fun _ => Or.inl rfl)
    (x := fun i => framingFactor (w i)) rfl (List.finRange m) (unframedTerm_heq_of_arcs T)

/-- Equal series have equal terms, whatever the name of the kinds of the components. -/
theorem heq_apply_of_eq {n : ℕ} {κ κ' : Fin n → SiteKind} (h : κ = κ')
    {y : ℕ → TangleSpace ℂ κ} {y' : ℕ → TangleSpace ℂ κ'} (hy : HEq y y') (d : ℕ) :
    HEq (y d) (y' d) := by
  subst h
  cases hy
  rfl

/-- On a tangle without closed components the terms of the final framed integral are the terms
of the Kontsevich integral of a string link, in the same space: the components are intervals. -/
theorem term_heq_of_arcs (T : TangleB m 0) (w : Fin m → ℤ) (d : ℕ) :
    HEq (term T w d) (stringLinkIntegral.term T w d) :=
  heq_apply_of_eq (kind_of_arcs m)
    (foldr_act_heq_of_eq (kind_of_arcs m) (kind_eq m 0) (fun _ => Or.inl rfl)
      (x := fun i => humpPower (numMaxima T i))
      (funext fun i => by rw [numMaxima_eq_of_arcs]) (List.finRange m)
      (framedTerm_heq_of_arcs T w)) d

end finalFramedTangleIntegral

/-- The final framed integral of a framed tangle without closed components is the Kontsevich
integral of the string link: the two series have the same terms. -/
theorem finalFramedTangleIntegral_heq_stringLinkIntegral {m : ℕ} (T : TangleB m 0)
    (w : Fin m → ℤ) (d : ℕ) :
    HEq ((finalFramedTangleIntegral T w).1 d)
      (PowerSeries.coeff d (stringLinkIntegral T w :
        PowerSeries (Jacobi.TangleSpace ℂ (fun _ : Fin m => Jacobi.SiteKind.interval)))) := by
  have h : PowerSeries.coeff d (stringLinkIntegral T w :
      PowerSeries (Jacobi.TangleSpace ℂ (fun _ : Fin m => Jacobi.SiteKind.interval))) =
      stringLinkIntegral.term T w d := PowerSeries.coeff_mk d _
  rw [h]
  exact finalFramedTangleIntegral.term_heq_of_arcs T w d

end Kontsevich
