/-
Differentials of a family of thin knots for structures near that of the quadric.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.RegularDifferential
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Density
import Canon.Lemmas.FurtherProofs.KnotContact.Locality.Sums
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.SameCaps
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.ModelSetting

/-!
# Approximations of the model

There are structures that tend to that of the quadric, are regular for all knots of a family of thin
knots, and agree with it to first order along the cylinders over their chords.  So capping operators
for the model serve these structures, and the discs give the parts of the differentials.

## Main results

* `KnotContact.Thin.exists_isRegularStructure`, `KnotContact.Thin.exists_isSumOverClasses`: regular
  structures near the model for finitely many knots, and sums of discs.
* `KnotContact.Thin.KnotFamily.IsCapping.exists_isDifferential`: the parts of the differentials.
-/

open ComplementaryLemmas (lineWord)
open Set

noncomputable section

namespace KnotContact.Thin

open ContactCurves.ConormalDGA (isSame_symm)

/-- The model is the standard structure far away. -/
theorem isAdmissible_modelStructure : IsAdmissible modelStructure :=
  ⟨isCylindrical_modelStructure, 3, fun _ => modelStructure_apply⟩

/-- **Regular structures near the model** for finitely many knots.  Capping operators for the model
serve them. -/
theorem exists_isRegularStructure {ι : Type*} [Finite ι] {K : ι → SpaceKnot} {p : ι → Space}
    (h : ∀ i, HasMorseLinkChords (K i) (p i))
    (hl : ∀ i, HasSimpleLines (unitConormal (K i) ∪ unitFibre (p i)))
    (hR : ∀ i, (∀ s, ‖K i 0 s‖ < 3) ∧ ‖p i‖ < 3) :
    ∃ J : ℕ → Phase → Phase →L[ℝ] Phase, StructureTendsto 3 J modelStructure ∧
      ∀ j i, IsStandardRegular (K i) (J j) ∧
        ∀ {c : ReebChord (K i)} (C : FramedCapping modelStructure c),
          ∃ C' : FramedCapping (J j) c, C'.toEndOperator = C.toEndOperator := by
  obtain ⟨J, hJ, h1⟩ := isAdmissible_modelStructure.exists_isRegularStructure h hl hR
  refine ⟨J, hJ, fun j i => ⟨(h1 j i).1, fun {c} C => ?_⟩⟩
  exact C.exists_toEndOperator_eq (h1 j i).1.admissible.1 ((h1 j i).2.2 (c.toLinkChord (p i)))

/-- **The discs of a chord can be summed**, for a regular structure. -/
theorem exists_isSumOverClasses {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase}
    (hJ : IsStandardRegular K J) (hp : HasMorseLinkChords K p) (S : LinkCoordinates K p)
    (path : ∀ c, FramedPath K S.normal c) (C : ∀ c : ReebChord K, FramedCapping J c)
    (c : ReebChord K) :
    ∃ x, IsSumOverClasses (fun D : ConeDisc K J => D.positive = c ∧ D.IsRigid)
      ConeDisc.IsSame
      (fun D σ m => D.HasFramedSign C σ ∧ D.HasFramedWeight S.isSeifertNormal path m)
      lineWord x := by
  obtain ⟨F⟩ := (isGeneric_torusData (S := S) (path := path) (cap := C) hJ hp).nonempty_count
  exact ⟨_, isSumOverClasses_conormalValue (torusCount F)
    (fun _ _ hD hDE _ hσ => hσ.of_isSame hJ hD hDE) c⟩

variable {n M q : ℕ} {T : KnotFamily n M q} {δ b ε : ℝ}
  {cap : ∀ β, ReebChord (T.knot β) → EndOperator}

namespace KnotFamily

/-- **The discs for a regular structure give the parts of the differentials.** -/
theorem IsCapping.exists_isDifferential {J : Phase → Phase →L[ℝ] Phase} (hcap : T.IsCapping cap J)
    (hT : T.IsThin δ b ε)
    (hp : ∀ β, β.IsClosed M → HasMorseLinkChords (T.knot β) (T.base β))
    (hJ : ∀ β, β.IsClosed M → IsStandardRegular (T.knot β) J) :
    ∃ flat half, T.IsDifferential cap J flat half := by
  have key (β) (α : ℝ) (x) (hβ : β.IsClosed M) :
      ∃ a, T.IsPart cap J β (fun D => D.RotatesBy α) x a := by
    choose C hC using hcap.exists_eq β hβ
    obtain ⟨_, h⟩ := exists_isSumOverClasses (hJ β hβ) (hp β hβ) _ (T.path β) C (T.name β x)
    obtain ⟨y, -, -, hy, -⟩ := h.exists_add (fun D => D.RotatesBy α) fun D E hDE =>
      ⟨.of_isSame hDE, .of_isSame (isSame_symm hDE)⟩
    let e := Equiv.ofBijective _ (hT.isNaming β hβ).bijective
    exact ⟨NgDGA.rename Coefficient e.symm y, C, hC, (NgDGA.rename_symm_rename e.symm y).symm ▸ hy⟩
  choose! f hf using key
  exact ⟨fun β x => f β 0 x, fun β σ x => f β ((σ : ℤ) * Real.pi) x, hJ,
    fun β hβ x => hf β 0 x hβ, fun β hβ σ x => hf β _ x hβ⟩

end KnotFamily

end KnotContact.Thin

end
