/-
Intersection Floer homology in all positions without monogons.
-/
import Canon.Lemmas.BorderedFloer.CurveFloer.Monogon
import Canon.Lemmas.FurtherTheory.CurveFloer.Position

/-!
# Positions without monogons

Curves without monogons have embedded lifts, so their classes have the expected homology as soon as
they are in admissible position.  Hence the intersection Floer homology of two collections is the
same in every admissible position without monogons, pulled tight or not.

## Main statements

* `FurtherTheory.CurveFloer.nonempty_bigonHomology_equiv_of_not_isMonogon`: independence of the
  position among all positions without monogons.
-/

open BorderedFloer BorderedFloer.CurveFloer
open CurvePosition CurvePairing PuncturedTorus

noncomputable section

namespace FurtherTheory.CurveFloer

variable {r r' : ℕ}

/-- The Floer homology of essential curves without monogons in admissible position is the homology
of the morphisms from a type D structure of the contragredient of the first collection to one of
the second. -/
theorem finrank_bigonHomology_of_not_isMonogon {D : Fin r → DecoratedCurve}
    {D' : Fin r' → DecoratedCurve}
    (hD : ∀ c (x : ℝ × ℝ), ¬ IsFreelyHomotopic (D c).curve fun _ => x)
    (hD' : ∀ c (x : ℝ × ℝ), ¬ IsFreelyHomotopic (D' c).curve fun _ => x)
    (hm : ∀ c s s', ¬ IsMonogon (D c).curve s s') (hm' : ∀ c s s', ¬ IsMonogon (D' c).curve s s')
    (h : IsAdmissiblePair D D') {G G' : Type*} [Fintype G] [DecidableEq G] [Fintype G']
    [DecidableEq G'] {N : TypeD G} {N' : TypeD G'}
    (hN : IsTypeDOfCurves N (fun a => contragredient (D a)) (Homeomorph.refl (ℝ × ℝ)))
    (hN' : IsTypeDOfCurves N' D' (Homeomorph.refl (ℝ × ℝ))) :
    Module.finrank (ZMod 2) (bigonHomology D D' h) =
      Module.finrank (ZMod 2) (homology (morphismDiff N N')) := by
  have : ∀ i : Fin r × Fin r', Fintype (intersectionParameters (D i.1).curve (D' i.2).curve) :=
    fun i => (finite_intersectionParameters (D i.1).isImmersed (D' i.2).isImmersed
      (h i.1 i.2).1).fintype
  let L : ∀ i : Fin r × Fin r', LiftedPair (D i.1).curve (D' i.2).curve := fun i =>
    (nonempty_liftedPair (D i.1).isImmersed.1 (D' i.2).isImmersed.1).some
  refine finrank_floerHomology_eq_morphismHomology h L (fun i => ?_) hN hN'
  obtain ⟨q, hq⟩ := (L i).exists_proj_lift₁
  obtain ⟨q', hq'⟩ := (L i).exists_proj_lift₂
  have h₁ := (L i).isEquivariantCurve_lift₁
  have h₂ := (L i).isEquivariantCurve_lift₂
  exact hasClassHomology_of_injective (hD i.1) (hD' i.2) (h i.1 i.2).1 (h i.1 i.2).2
    ((injective_lift_iff h₁.1 h₁.2.1 hq).2 (hm i.1)) ((injective_lift_iff h₂.1 h₂.2.1 hq').2 (hm' i.2))

/-- A decorated curve homotopic to an essential one is essential. -/
theorem not_isFreelyHomotopic_const_of_isHomotopic {c c' : DecoratedCurve} (h : IsHomotopic c c')
    (hc : ∀ x : ℝ × ℝ, ¬ IsFreelyHomotopic c.curve fun _ => x) (x : ℝ × ℝ) :
    ¬ IsFreelyHomotopic c'.curve fun _ => x := fun hx => by
  obtain ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩ := h
  · exact hc x (isFreelyHomotopic_trans h hx)
  · exact hc x (isFreelyHomotopic_trans h (isFreelyHomotopic_reverse hx))

/-- Homotopic decorated curves stay homotopic with contragredient local systems. -/
theorem isHomotopic_contragredient {c c' : DecoratedCurve} (h : IsHomotopic c c') :
    IsHomotopic (contragredient c) (contragredient c') := by
  obtain ⟨e, ⟨hh, he⟩ | ⟨hh, he⟩⟩ := h
  · obtain ⟨e', he'⟩ := exists_conj_contragredient e he
    exact ⟨e', Or.inl ⟨hh, he'⟩⟩
  · obtain ⟨e', he'⟩ := exists_conj_contragredient (B := c'.monodromy⁻¹) e he
    refine ⟨e', Or.inr ⟨hh, fun v => ?_⟩⟩
    rw [he' v]
    exact congrArg (fun M => Matrix.mulVec M (e' v)) (by simp [transposeUnit])

/-- **The intersection Floer homology does not depend on the position.**  Let `D` and `E` be
homotopic collections of essential decorated curves, and `D'` and `E'` as well, all without
monogons.  If `D`, `D'` and `E`, `E'` are in admissible position, their intersection Floer
homologies are isomorphic. -/
theorem nonempty_bigonHomology_equiv_of_not_isMonogon {D E : Fin r → DecoratedCurve}
    {D' E' : Fin r' → DecoratedCurve}
    (hD : ∀ c (x : ℝ × ℝ), ¬ IsFreelyHomotopic (D c).curve fun _ => x)
    (hD' : ∀ c (x : ℝ × ℝ), ¬ IsFreelyHomotopic (D' c).curve fun _ => x)
    (hDE : ∀ c, IsHomotopic (D c) (E c)) (hDE' : ∀ c, IsHomotopic (D' c) (E' c))
    (hmD : ∀ c s s', ¬ IsMonogon (D c).curve s s') (hmD' : ∀ c s s', ¬ IsMonogon (D' c).curve s s')
    (hmE : ∀ c s s', ¬ IsMonogon (E c).curve s s') (hmE' : ∀ c s s', ¬ IsMonogon (E' c).curve s s')
    (h : IsAdmissiblePair D D') (h' : IsAdmissiblePair E E') :
    Nonempty (bigonHomology D D' h ≃ₗ[ZMod 2] bigonHomology E E' h') := by
  classical
  obtain ⟨k, N, hN⟩ := exists_isTypeDOfCurves (C := fun a => contragredient (D a)) hD
  obtain ⟨k', N', hN'⟩ := exists_isTypeDOfCurves hD'
  have e := finrank_bigonHomology_of_not_isMonogon hD hD' hmD hmD' h hN hN'
  have e' := finrank_bigonHomology_of_not_isMonogon
    (fun c => not_isFreelyHomotopic_const_of_isHomotopic (hDE c) (hD c))
    (fun c => not_isFreelyHomotopic_const_of_isHomotopic (hDE' c) (hD' c)) hmE hmE' h'
    (isTypeDOfCurves_of_isHomotopic (fun c => isHomotopic_contragredient (hDE c)) hN)
    (isTypeDOfCurves_of_isHomotopic hDE' hN')
  have := finiteDimensional_bigonHomology D D' h
  have := finiteDimensional_bigonHomology E E' h'
  exact ⟨LinearEquiv.ofFinrankEq _ _ (e.trans e'.symm)⟩

end FurtherTheory.CurveFloer
