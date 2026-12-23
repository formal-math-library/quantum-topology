import Canon.Lemmas.Diagram.MoveForms
import Canon.Lemmas.Links3.Proofs.Diagram.UnorientedMoves
import Canon.Other.Proofs.KnotPolynomial.Kauffman
import Canon.Published3.LinkPoly.RegularIsotopyInvariant

/-!
# Invariants of regular isotopy with a curl factor

`Canon.IsRegularInvariant a Φ` asks that a function `Φ` of the codes `Canon.UnorientedDiagram`,
virtual ones included, be unchanged by the second and third Reidemeister moves and get the factor
`a` or `a⁻¹` from a curl, and that it vanish on the codes that are not planar.  The official notion
`Published3.IsRegularIsotopyInvariant a f` is about functions of the planar codes `Diagram.PD`.  The
functions of the first kind are the official ones, read on planar codes and extended by zero.

## Main results

* `Published3.Links.RegularInvariant.isRegularInvariant_iff`
* `Published3.Links.RegularInvariant.isRegularIsotopyInvariant_iff`
-/

namespace Published3.Links.RegularInvariant

open Diagram Diagram.PD UnorientedMoves

variable {R : Type*} [CommRing R] {a : Rˣ}

/-- A planar code, read as an official code and translated back, is the code itself. -/
theorem toUnoriented_ofUnoriented (D : Canon.UnorientedDiagram) (h : D.IsPlanar) :
    (ofUnoriented D h).toUnoriented = D := by
  rw [← slotCode_slotShift]
  exact slotCode_zero_ofUnoriented D h

/-- A regular invariant of the codes with numbered slots, read on the official codes, is an official
invariant of regular isotopy with the same curl factor. -/
theorem isRegularIsotopyInvariant_comp {Φ : Canon.UnorientedDiagram → R}
    (h : Canon.IsRegularInvariant a Φ) :
    Published3.IsRegularIsotopyInvariant a fun P => Φ P.toUnoriented := by
  have hiso : ∀ {D E : Canon.UnorientedDiagram}, D.IsPlanar → D.IsIso E → Φ D = Φ E :=
    fun hD hE => h.invariant _ _ hD (hE.isPlanar_iff.1 hD) (Or.inl hE)
  have h₂ : ∀ {P P' : PD}, P.AddsBigon P' → Φ P'.toUnoriented = Φ P.toUnoriented := by
    intro P P' hb
    obtain ⟨E, hE, hm⟩ := exists_isReidemeisterTwo_toUnoriented hb
    rw [hiso P.isPlanar_toUnoriented hE]
    exact h.invariant _ _ P'.isPlanar_toUnoriented (hE.isPlanar_iff.1 P.isPlanar_toUnoriented)
      (Or.inr (Or.inl hm))
  have h₃ : ∀ {P P' : PD}, P.FlipsTriangle P' → Φ P.toUnoriented = Φ P'.toUnoriented := by
    intro P P' hb
    obtain ⟨E, hE, hm⟩ := exists_isReidemeisterThree_toUnoriented hb
    rw [hiso P'.isPlanar_toUnoriented hE]
    exact h.invariant _ _ P.isPlanar_toUnoriented (hE.isPlanar_iff.1 P'.isPlanar_toUnoriented)
      (Or.inr (Or.inr hm))
  have h₁ : ∀ {positive : Bool} {P P' : PD}, P.AddsCurl positive P' →
      Φ P'.toUnoriented = (if positive then (a : R) else (↑a⁻¹ : R)) * Φ P.toUnoriented := by
    intro positive P P' hb
    obtain ⟨E, hE, c, s, e, hk, rfl, he⟩ := exists_isKink_toUnoriented hb
    rw [hiso P.isPlanar_toUnoriented hE, h.curl _ _ c s e P'.isPlanar_toUnoriented
      (hE.isPlanar_iff.1 P.isPlanar_toUnoriented) hk he]
    simp
  refine ⟨fun P P' hP => ?_, fun P P' hP => h₁ hP, fun P P' hP => h₁ hP⟩
  rcases hP with hP | ⟨hP | hP, -⟩ | hP | hP
  · exact hiso P.isPlanar_toUnoriented hP.isIso_toUnoriented
  · exact (h₂ hP).symm
  · exact h₂ hP
  · exact h₃ hP
  · exact (h₃ hP).symm

/-- An official invariant of regular isotopy takes one value on an official code and on the code
read back from its translation. -/
theorem apply_ofUnoriented_toUnoriented {f : PD → R}
    (h : Published3.IsRegularIsotopyInvariant a f) (P : PD) :
    f (ofUnoriented P.toUnoriented P.isPlanar_toUnoriented) = f P :=
  h.1 _ _ (Or.inl P.iso_ofUnoriented_toUnoriented)

/-- **Regular invariants agree.** A function `Φ` of all codes with numbered slots is a regular
invariant with the curl factor `a` exactly when it vanishes on the codes that are not planar and is,
on the planar ones, an official invariant `f` of regular isotopy with the curl factor `a`. -/
theorem isRegularInvariant_iff {Φ : Canon.UnorientedDiagram → R} :
    Canon.IsRegularInvariant a Φ ↔ (∀ D, ¬ D.IsPlanar → Φ D = 0) ∧
      ∃ f : PD → R, Published3.IsRegularIsotopyInvariant a f ∧
        ∀ (D : Canon.UnorientedDiagram) (h : D.IsPlanar), Φ D = f (ofUnoriented D h) := by
  constructor
  · intro h
    exact ⟨h.eq_zero_of_not_isPlanar, _, isRegularIsotopyInvariant_comp h, fun D hD => by
      rw [toUnoriented_ofUnoriented]⟩
  · rintro ⟨h0, f, ⟨hf, hp, hn⟩, h⟩
    refine ⟨fun D D' hD hD' hm => ?_, fun D D' c s e hD hD' hk he => ?_, h0⟩
    · rw [h D hD, h D' hD']
      rcases hm with hm | hm | hm
      · exact hf _ _ (Or.inl (hm.iso_ofUnoriented hD hD'))
      · exact hf _ _ (Or.inr (Or.inl ⟨Or.inr (addsBigon_ofUnoriented hD' hD hm), sameGenus _ _⟩))
      · exact hf _ _ (Or.inr (Or.inr (Or.inl (flipsTriangle_ofUnoriented hD hD' hm))))
    · rw [h D hD, h D' hD']
      have hc := addsCurl_ofUnoriented hD' hD hk he
      by_cases hs : Even (s : ℕ)
      · rw [decide_eq_true hs] at hc
        rw [if_pos hs, hp _ _ hc]
      · rw [decide_eq_false hs] at hc
        rw [if_neg hs, hn _ _ hc]

/-- **Regular invariants agree.** A function `f` of the official codes is an invariant of regular
isotopy with the curl factor `a` exactly when some regular invariant `Φ` with this factor takes the
same value as `f` on every official code; the function `Φ` is then determined by `f`. -/
theorem isRegularIsotopyInvariant_iff {f : PD → R} :
    Published3.IsRegularIsotopyInvariant a f ↔
      ∃! Φ : Canon.UnorientedDiagram → R, Canon.IsRegularInvariant a Φ ∧
        ∀ P : PD, f P = Φ P.toUnoriented := by
  classical
  constructor
  · intro h
    refine ⟨fun D => if hD : D.IsPlanar then f (ofUnoriented D hD) else 0,
      ⟨isRegularInvariant_iff.2 ⟨fun D hD => dif_neg hD, f, h, fun D hD => dif_pos hD⟩,
        fun P => ?_⟩, fun Φ ⟨hΦ, hf⟩ => funext fun D => ?_⟩
    · exact ((dif_pos P.isPlanar_toUnoriented).trans
        (apply_ofUnoriented_toUnoriented h P)).symm
    · by_cases hD : D.IsPlanar
      · rw [dif_pos hD, hf, toUnoriented_ofUnoriented]
      · rw [dif_neg hD, hΦ.eq_zero_of_not_isPlanar D hD]
  · rintro ⟨Φ, ⟨hΦ, hf⟩, -⟩
    rw [show f = fun P => Φ P.toUnoriented from funext hf]
    exact isRegularIsotopyInvariant_comp hΦ

end Published3.Links.RegularInvariant
