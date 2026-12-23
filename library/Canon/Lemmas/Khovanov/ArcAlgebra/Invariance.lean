/-
Khovanov's complex of bimodules along Reidemeister moves of tangle diagram codes.
-/
import Canon.Lemmas.Khovanov.ArcAlgebra.FamilyEquiv
import Canon.Lemmas.Khovanov.ArcAlgebra.MoveCounts
import Canon.Lemmas.Khovanov.ArcAlgebra.MoveEquiv
import Canon.Lemmas.Khovanov.ArcAlgebra.ClosedMoves
import Canon.Lemmas.Tangle.CodeChain
import Canon.Lemmas.Tangle.Raw.KauffmanBracket

/-!
# Invariance of the complex of bimodules under moves

A relabelling and each Reidemeister move of oriented planar codes keep the homotopy type of the
complex of bimodules, and so does a chain of moves through planar codes.

## Main results

* `KhovanovArc.nonempty_homotopyEquiv_of_isCodeMove`: one move.
* `KhovanovArc.nonempty_homotopyEquiv_of_eqvGen`: a chain of moves.
-/

open CategoryTheory TangleB RightGradedModuleCat

namespace KhovanovArc

variable {m n : ℕ} {D D' : PD (2 * n) (2 * m)} {o : D.Orientation} {o' : D'.Orientation}

/-- Natural equivalences of closures, with the counts of crossings shifted in the same way. -/
theorem NaturallyEquivalent.nonempty_homotopyEquiv_of_counts {dq dh : ℤ}
    (h : NaturallyEquivalent D' D dq dh) (hx : (D'.toRaw.xCount o'.toRaw : ℤ) =
      D.toRaw.xCount o.toRaw + dh)
    (hy : 2 * dh - dq = (D'.toRaw.yCount o'.toRaw : ℤ) - D.toRaw.yCount o.toRaw) :
    Nonempty (HomotopyEquiv (tangleComplex D o) (tangleComplex D' o')) := by
  rw [PD.xCount_toRaw, PD.xCount_toRaw] at hx
  rw [PD.yCount_toRaw, PD.yCount_toRaw] at hy
  exact (h.nonempty_homotopyEquiv hx (by simp only [shiftDegree]; omega)).map HomotopyEquiv.symm

/-- **One move keeps the homotopy type of the complex of bimodules.** -/
theorem nonempty_homotopyEquiv_of_isCodeMove
    (h : RawPD.IsCodeMove ⟨D.toRaw, o.toRaw⟩ ⟨D'.toRaw, o'.toRaw⟩) :
    Nonempty (HomotopyEquiv (tangleComplex D o) (tangleComplex D' o')) := by
  rcases h with h | ⟨d, hd, f, r, he, hdir⟩ | ⟨p, q, hne, hab, hba, hop, hoq, f, r, he, hdir⟩ |
    ⟨p, q, s, hpq, hqs, hps, h₁, h₂, h₃, hop, hos, hiso⟩
  · obtain ⟨e, r, he, -⟩ := RawPD.IsoCarrying.exists_erasesVia h
    refine (naturallyEquivalent_of_relabel he).nonempty_homotopyEquiv_of_counts ?_ ?_
    · rw [RawPD.xCount_eq_of_isoCarrying h, add_zero]
    · rw [RawPD.yCount_eq_of_isoCarrying h]
      ring
  · refine (naturallyEquivalent_of_curl hd he).nonempty_homotopyEquiv_of_counts ?_ ?_
    · rw [RawPD.xCount_eq_of_curl hd he hdir]
      push_cast
      rfl
    · rw [RawPD.yCount_eq_of_curl hd he hdir]
      split_ifs <;> push_cast <;> ring
  · refine (naturallyEquivalent_of_bigon hne hab hba hop hoq
      he).nonempty_homotopyEquiv_of_counts ?_ ?_
    · rw [RawPD.xCount_eq_of_bigon hab hba hop hoq he hdir]
      push_cast
      rfl
    · rw [RawPD.yCount_eq_of_bigon hab hba hop hoq he hdir]
      push_cast
      ring
  · have hx := RawPD.xCount_eq_of_flipTriangle hiso
    have hy := RawPD.yCount_eq_of_flipTriangle hiso
    obtain ⟨hl, e, r, hedge, hov, -⟩ := hiso
    refine (naturallyEquivalent_of_triangle hpq hqs hps h₁ h₂ h₃ hop hos (e := e) hl hedge
      hov).nonempty_homotopyEquiv_of_counts ?_ ?_
    · rw [hx, add_zero]
    · rw [hy]
      ring

/-- **A chain of moves through planar codes keeps the homotopy type of the complex.** -/
theorem nonempty_homotopyEquiv_of_eqvGen
    {R : (Σ D : RawPD (2 * n) (2 * m), D.Orientation) →
      (Σ D : RawPD (2 * n) (2 * m), D.Orientation) → Prop}
    (hR : ∀ X Y, R X Y → RawPD.IsCodeMove X Y ∧ X.1.IsPlanar ∧ Y.1.IsPlanar)
    (h : Relation.EqvGen R ⟨D.toRaw, o.toRaw⟩ ⟨D'.toRaw, o'.toRaw⟩) :
    Nonempty (HomotopyEquiv (tangleComplex D o) (tangleComplex D' o')) := by
  suffices key : ∀ X Y, Relation.EqvGen R X Y → (X.1.IsPlanar ↔ Y.1.IsPlanar) ∧
      ∀ (hX : X.1.IsPlanar) (hY : Y.1.IsPlanar),
        Nonempty (HomotopyEquiv (tangleComplex (X.1.toPD hX) (PD.Orientation.ofRaw X.2))
          (tangleComplex (Y.1.toPD hY) (PD.Orientation.ofRaw Y.2))) from
    (key _ _ h).2 D.isPlanar_toRaw D'.isPlanar_toRaw
  intro X Y h
  induction h with
  | rel X Y h =>
    obtain ⟨hm, hX, hY⟩ := hR X Y h
    exact ⟨iff_of_true hX hY, fun hX' hY' => nonempty_homotopyEquiv_of_isCodeMove
      (D := X.1.toPD hX') (D' := Y.1.toPD hY') hm⟩
  | refl X => exact ⟨Iff.rfl, fun _ _ => ⟨HomotopyEquiv.refl _⟩⟩
  | symm X Y _ ih =>
    exact ⟨ih.1.symm, fun hY hX => (ih.2 hX hY).map HomotopyEquiv.symm⟩
  | trans X Y Z _ _ ih₁ ih₂ =>
    refine ⟨ih₁.1.trans ih₂.1, fun hX hZ => ?_⟩
    obtain ⟨e₁⟩ := ih₁.2 hX (ih₁.1.1 hX)
    obtain ⟨e₂⟩ := ih₂.2 (ih₁.1.1 hX) hZ
    exact ⟨e₁.trans e₂⟩

end KhovanovArc
