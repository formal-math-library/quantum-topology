/-
The value of the clasp is absorbed by that of the kinked clasp.
-/
import Canon.Lemmas.FurtherTheory.CylinderValues.CompositeValue
import Canon.Lemmas.FurtherTheory.CylinderValues.RingRemoval
import Canon.Lemmas.FurtherTheory.CylinderValues.SamePicture
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.TwistedCircleValue

/-!
# The kinked clasp absorbs the clasp

The stack of two clasps and a kinked clasp has two circles.  They can be turned round and removed
one after the other, and what remains is the kinked clasp.  So the value of the kinked clasp is not
changed by that of the clasp.

## Main results

* `FurtherTheory.CylinderValues.comp_comp_eq`.
-/

noncomputable section

namespace FurtherTheory.CylinderValues

open FiniteTypeFoundations Jacobi TangleB StrandChord Matrix CategoryTheory
open Autonomous.WordCat (Slab IsPath)

variable {Φ : CompletedChordAlgebra ℚ (Fin 3)}

/-- **The value of the kinked clasp absorbs the normalised value of the clasp.** -/
theorem comp_comp_eq (hA : IsAssociator ℚ Φ) (hG : IsGroupLike Φ)
    {DM DN : QTangleDecomposition (ArcIndex 1 1 ⊕ Fin 0)} (hM : HasStandardPlaces DM)
    (hN : HasStandardPlaces DN) (hMw : DM.slabWord = claspWord false true true)
    (hNw : DN.slabWord = kinkedWord true true)
    (hMt : DM.top = bulletWord (NonAssocWord.of ()))
    (hMb : DM.bottom = bulletWord (NonAssocWord.of ()))
    (hNt : DN.top = bulletWord (NonAssocWord.of ()))
    (hNb : DN.bottom = bulletWord (NonAssocWord.of ()))
    {LM LN : Matrix (ArcIndex 1 1) (ArcIndex 1 1) ℤ} (hLM : LM.IsSymm) (hLN : LN.IsSymm)
    (htM : ∀ i j, LM (.inl i) (.inl j) = 0) (htN : ∀ i j, LN (.inl i) (.inl j) = 0)
    (hWM : ∀ a b, DM.writhe (.inl a) (.inl b) = (if a = b then 1 else 2) * LM a b)
    (hWN : ∀ a b, DN.writhe (.inl a) (.inl b) = (if a = b then 1 else 2) * LN a b)
    {u v t : TsA ℚ 1 1} (hu : IsSurgeryValue Φ DM 0 u.1) (hv : IsSurgeryValue Φ DN 0 v.1)
    (ht : t.1 = tGenus Φ 1) : TsA.comp (TsA.comp u t) v = v := by
  obtain ⟨D, hD, hw, hDt, hDb, Lk, hval⟩ := exists_composite_value hA hG hM hN hMt hNb hLM hLN htM
    htN hWM hWN hu hv ht
  rw [hNt] at hDt
  rw [hMb] at hDb
  rw [hMw, hNw] at hw
  obtain ⟨S, hS, hP⟩ := QTangleDecomposition.exists_presents_standard hD.closed hD.entry hD.exit
  have hadm : AdmitsValue Φ (bulletWord (NonAssocWord.of ())) (bulletWord (NonAssocWord.of ())) S
      (TsA.comp (TsA.comp u t) v).1 :=
    ⟨D, _, hP, funext hD.closed, hDt, hDb, hD.entry, Lk, hval⟩
  -- the circles turned round
  have hpath : IsPath [true, false] (claspWord false false true ++
      (claspWord true false false ++ kinkedWord true false)) [true, false] :=
    (isPath_claspWord _ _ _).append ((isPath_claspWord _ _ _).append (isPath_kinkedWord _ _))
  have hclass : FramedHom.stacking.real (hook false true ≫ mirrorHook false false ≫
      kinkedHook true false) = FramedHom.stacking.wordClass _ hpath := by
    rw [← FramedHom.Stacking.real_ofWord, ← ofWord_claspWord_false, ← ofWord_claspWord_true,
      ← ofWord_kinkedWord]
    rfl
  have key : ∀ {x y : List Bool} (_ : boundarySigns D.bottom = x) (_ : boundarySigns D.top = y)
      (q : IsPath x D.slabWord y), (FramedHom.stacking.wordClass D.slabWord q).IsClassOf S := by
    rintro _ _ rfl rfl q
    exact hP.isClassOf_slabWord
  have hDw : IsPath [true, false] D.slabWord [true, false] := by
    rw [hw]
    exact ((isPath_claspWord _ _ _).append (isPath_claspWord _ _ _)).append (isPath_kinkedWord _ _)
  have hfr := hasSameFraming_wordClass (W := D.slabWord) (by rw [hw]; rfl) rfl hDw hpath
  obtain ⟨r, hr⟩ := hfr.exists_isClassOf_reverse_circles
    (key (congrArg boundarySigns hDb) (congrArg boundarySigns hDt) hDw)
  rw [← hclass] at hr
  have hadm' := hadm.of_fixedEndIsotopic hA hG r (FramedTangleB.FixedEndIsotopic.refl _)
  have hS' : HasStandardEnds (S.reverse (fun _ => false) r) := fun a b => hS a b
  -- the two circles removed
  obtain ⟨S₁, hS₁, hc₁, hv₁⟩ := exists_admitsValue_of_shedsRing hA hG (Or.inr rfl)
    (integratesTwistedCircle hA hG (Or.inr rfl)) (shedsRing_mirrorHook.precomp _) hS' hr hadm'
  obtain ⟨S₀, hS₀, hc₀, hv₀⟩ := exists_admitsValue_of_shedsRing hA hG (Or.inl rfl)
    (integratesTwistedCircle hA hG (Or.inl rfl)) shedsRing_hook hS₁ hc₁ hv₁
  -- what is left
  have hNp : IsPath [true, false] DN.slabWord [true, false] := by
    rw [hNw]
    exact isPath_kinkedWord _ _
  have hNf : RibbonCat.ofWord DN.slabWord hNp = kinkedHook true true :=
    (RibbonCat.ofWord_congr hNw _ _).trans (ofWord_kinkedWord true true)
  obtain ⟨π, hπ⟩ := exists_renamed_presents_of_isClassOf hNf (congrArg boundarySigns hNb)
    (congrArg boundarySigns hNt) hc₀
  obtain ⟨Lk', hLk'⟩ := hv₀.of_presents hA hG hπ (funext hN.closed) hNt hNb hN.entry
  obtain rfl := Subsingleton.elim Lk' 0
  exact Subtype.ext (IsSurgeryValue.eq (funext hN.closed) hLk' hv)

end FurtherTheory.CylinderValues

end
