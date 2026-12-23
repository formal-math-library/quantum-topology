/-
The frame of a passage of a signed pair.
-/
import Canon.Lemmas.FloerLinks.Moved.Moves
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Outer.TwinPart
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Passage.SwitchedSide
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Passage.TwinComponents
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Proofs.Twin

/-!
# The frame of a passage

A placed triangle is, in affine coordinates, two switched sides that agree outside the standard
disc.  By the signs at a passage the moving crossing is switched on both or on neither, first on
one side and last on the other, and the two others alike.

* `KhovanovStudies.LasagnaBraid.IsSignedPair.passage`: the pair after a passage is signed.
* `KhovanovStudies.LasagnaBraid.exists_switchedFrame`: the frame.
-/

open GlFoam FoamCat FloerLinks FloerLinks.ThirdMove FurtherProofs.LasagnaBraid

namespace KhovanovStudies.LasagnaBraid

variable {D D' : DrawnDiagram} {U : Set (ℝ × ℝ)} {m : ℕ} {x y : Fin D.numCrossings}
  {x' y' : Fin D'.numCrossings}

/-- **The pair after a passage is signed**, with the signs of the pair before. -/
theorem IsSignedPair.passage (h : IsSignedPair D x y) (hA : AgreeOutside D D' U m)
    (hy : (y : ℕ) < m) (hy' : (y' : ℕ) = y) (hx : m ≤ (x : ℕ)) (hx' : m ≤ (x' : ℕ))
    (hxx' : (x : ℕ) = m ∧ (x' : ℕ) = m + 2 ∨ (x : ℕ) = m + 2 ∧ (x' : ℕ) = m)
    (hsign : ∀ (c : Fin D.numCrossings) (c' : Fin D'.numCrossings), m ≤ (c : ℕ) → m ≤ (c' : ℕ) →
      (c : ℕ) + c' = 2 * m + 2 → D.crossingSign c = D'.crossingSign c') :
    IsSignedPair D' x' y' ∧ D'.crossingSign x' = D.crossingSign x ∧
      D'.crossingSign y' = D.crossingSign y := by
  have ex := (hsign x x' hx hx' (by omega)).symm
  have ey := crossingSign_eq_of_agreeOutside hA hy' hy
  exact ⟨⟨hA.2.2.2.2.1, fun e => by subst e; omega, by rw [ex, ey, h.sign]⟩, ex, ey⟩

/-- Moving commutes with switching. -/
theorem diagram_switchAt (A : OrientedAffine) (E : DrawnDiagram)
    (Q : Finset (Fin E.numCrossings)) :
    A.diagram (switchAt E Q) = switchAt (A.diagram E) Q := rfl

/-- **The frame of a passage**: in affine coordinates the sides are switched at the moving
crossing on both or on neither, and at the two others alike. -/
theorem exists_switchedFrame (hA : AgreeOutside D D' U m) (hP : IsPlacedTriangle U m D D')
    (hxx' : (x : ℕ) = m ∧ (x' : ℕ) = m + 2 ∨ (x : ℕ) = m + 2 ∧ (x' : ℕ) = m)
    (hsign : ∀ (c : Fin D.numCrossings) (c' : Fin D'.numCrossings), m ≤ (c : ℕ) → m ≤ (c' : ℕ) →
      (c : ℕ) + c' = 2 * m + 2 → D.crossingSign c = D'.crossingSign c')
    (hothers : ∀ c₁ c₂ : Fin D.numCrossings, m ≤ (c₁ : ℕ) → m ≤ (c₂ : ℕ) → c₁ ≠ x → c₂ ≠ x →
      D.crossingSign c₁ = D.crossingSign c₂) :
    ∃ (A : OrientedAffine) (E E' : DrawnDiagram) (l s u : Bool), U = A.map '' disc ∧
      A.diagram E = D ∧ A.diagram E' = D' ∧ AgreeOutside E E' disc m ∧
      ((x : ℕ) = m ∧ (x' : ℕ) = m + 2 ∧ IsSwitchedSide l ![s, u, u] E m ∧
          IsSwitchedSide (!l) ![u, u, s] E' m ∨
        (x : ℕ) = m + 2 ∧ (x' : ℕ) = m ∧ IsSwitchedSide l ![u, u, s] E m ∧
          IsSwitchedSide (!l) ![s, u, u] E' m) := by
  obtain ⟨A, l, Q, Q', rfl, hQ, hQ', hs, hs'⟩ := hP
  obtain ⟨E, rfl⟩ : ∃ E, A.diagram E = D := ⟨A.symm.diagram D, A.diagram_diagram_symm D⟩
  obtain ⟨E', rfl⟩ : ∃ E', A.diagram E' = D' := ⟨A.symm.diagram D', A.diagram_diagram_symm D'⟩
  have hdisc : A.symm.map '' (A.map '' disc) = disc := by
    rw [Set.image_image]
    simp only [OrientedAffine.symm, AffineEquiv.symm_apply_apply, Set.image_id']
  have hAE := A.symm.agreeOutside_diagram hA
  have hsE := A.symm.sameInside_diagram hs
  have hsE' := A.symm.sameInside_diagram hs'
  rw [← diagram_switchAt A E Q] at hsE
  rw [← diagram_switchAt A E' Q'] at hsE'
  simp only [hdisc, A.diagram_symm_diagram] at hAE hsE hsE'
  obtain ⟨w, hw⟩ := isSwitchedSide_of_sameInside (E := E) hQ hsE
  obtain ⟨w', hw'⟩ := isSwitchedSide_of_sameInside (E := E') hQ' hsE'
  have hn : (A.diagram E).numCrossings = m + 3 := hw.numCrossings
  have hn' : (A.diagram E').numCrossings = m + 3 := hw'.numCrossings
  have sgn : ∀ b b' : Bool,
      (if b then -1 else 1 : ℤ) = (if b' then -1 else 1) → b = b' := by decide
  have hflip : ∀ i j : Fin 3, (i : ℕ) + j = 2 → w i = w' j := fun i j hij => by
    have e := hsign ⟨m + i, by omega⟩ ⟨m + j, by omega⟩ (Nat.le_add_right _ _)
      (Nat.le_add_right _ _) (by show m + (i : ℕ) + (m + j) = 2 * m + 2; omega)
    rw [crossingSign_diagram A E, crossingSign_diagram A E', hw.crossingSign (i := i) rfl,
      hw'.crossingSign (i := j) rfl] at e
    exact sgn _ _ e
  have hsame : ∀ i j : Fin 3, m + (i : ℕ) ≠ x → m + (j : ℕ) ≠ x → w i = w j := fun i j hi hj => by
    have e := hothers ⟨m + i, by omega⟩ ⟨m + j, by omega⟩ (Nat.le_add_right _ _)
      (Nat.le_add_right _ _) (fun h => hi (congrArg Fin.val h))
      (fun h => hj (congrArg Fin.val h))
    rw [crossingSign_diagram A E, crossingSign_diagram A E, hw.crossingSign (i := i) rfl,
      hw.crossingSign (i := j) rfl] at e
    exact sgn _ _ e
  have h02 := hflip 0 2 rfl
  have h11 := hflip 1 1 rfl
  have h20 := hflip 2 0 rfl
  rcases hxx' with ⟨hx, hx'⟩ | ⟨hx, hx'⟩
  · have h12 := hsame 1 2 (by simp; omega) (by simp; omega)
    refine ⟨A, E, E', l, w 0, w 1, rfl, rfl, rfl, hAE, .inl ⟨hx, hx', ?_, ?_⟩⟩
    · rwa [show (![w 0, w 1, w 1] : Fin 3 → Bool) = w by
        funext i; fin_cases i <;> simp [h12]]
    · rwa [show (![w 1, w 1, w 0] : Fin 3 → Bool) = w' by
        funext i; fin_cases i <;> simp [← h02, ← h11, ← h20, h12]]
  · have h01 := hsame 0 1 (by simp; omega) (by simp; omega)
    refine ⟨A, E, E', l, w 2, w 1, rfl, rfl, rfl, hAE, .inr ⟨hx, hx', ?_, ?_⟩⟩
    · rwa [show (![w 1, w 1, w 2] : Fin 3 → Bool) = w by
        funext i; fin_cases i <;> simp [h01]]
    · rwa [show (![w 2, w 1, w 1] : Fin 3 → Bool) = w' by
        funext i; fin_cases i <;> simp [← h02, ← h11, ← h20, h01]]

end KhovanovStudies.LasagnaBraid
