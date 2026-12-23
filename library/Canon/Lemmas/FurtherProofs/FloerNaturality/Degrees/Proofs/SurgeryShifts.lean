/-
Surgeries with the same second handlebodies shift the absolute degrees alike.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Degrees.Proofs.EdgeShifts
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.SurgeryPairs

/-!
# The degrees of surgeries

The map of a surgery on the second handlebody of a pair shifts the absolute degrees by the degree of
a top generator of the two second handlebodies.  So surgeries between these two handlebodies shift
them alike, whatever the first handlebodies are.

## Main results

* `FurtherProofs.FloerNaturality.hasShift_upperSurgeryHom_of_isTopGenerator`: one surgery.
* `FurtherProofs.FloerNaturality.exists_hasShift_upperSurgeryHom`: two surgeries.
-/

open CategoryTheory Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FloerTheory.AbsoluteGrading FurtherProofs.InvolutiveCobordism
open FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
open FloerAnalysis.FlavourLevels (restrictCoeff)
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped ENNReal Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {Ms : GradingModels} (h : IsGradingFamily Ms) {F : BasedSurface} {E : PointedDiagram}
  {d : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {m : Fin E.k} {P Q : BodyPair F} (hk : E.k = 1)
  (hd : F.IsReadOn (E.w m) d)
include hk hd

/-- The generators of a pair with a torsion class are torsion generators. -/
theorem BodyPair.IsTorsion.isTorsionAt (hP : P.IsTorsion) {a b : CircleFamily E}
    (ha : IsDiagramFamily E a) (hb : IsDiagramFamily E b) (hab : CurveFamily.Crosses a b)
    (ha' : AreEquivalentFamilies (E.w m) (bodyCircles d m P.lower) a)
    (hb' : AreEquivalentFamilies (E.w m) (bodyCircles d m P.upper) b)
    (x : (withCircles ha hb hab).Generator) (hx : x.1 ∈ pairTuples d m P a b) :
    IsTorsionAt (withCircles ha hb hab) x :=
  (isTorsionAt_iff_isTorsionGenerator (E := withCircles ha hb hab) hk m x).2
    ((hP.gens_eq hk hd (areFamilies_pair ha hb hab) zero_ne_one ha' hb').le hx)

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {f : Flavour} (hPQ : P.IsUpperSurgery Q)
include h hPQ

/-- The shift of a surgery is the degree of a top generator. -/
theorem hasShift_upperSurgeryHom_of_isTopGenerator {N : ℕ} {c : Fin N → CircleFamily E}
    (hc : AreFamilies E c) {i j l : Fin N} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (hs : IsSurgeryFamily d m P Q ![c i, c j, c l] ![0, 1, 2]) {Z : MarkedSurface E.Surface}
    {Δ : MultiAnalyticData hc.multi} {W : (markedMulti hc.multi Z).PathOn}
    (hW : (markedMultiData (M := hc.multi) Z Δ).IsRegularPath 3 j l hjl W)
    {θ : (markedMulti hc.multi Z).Generator j l × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    (hθ : IsTopGenerator (range ∘ (markedMulti hc.multi Z).curve j)
      (range ∘ (markedMulti hc.multi Z).curve l) ((markedMulti hc.multi Z).w m) W θ) {g : ℚ}
    (hg : HasTorsionDegree Ms ((markedMulti hc.multi Z).pair j l hjl) g θ)
    (v : PairVertex d m f P) (w : PairVertex d m f Q) :
    (v.degrees Ms).HasShift (w.degrees Ms) (g - E.d / 2) (upperSurgeryHom hk hd hPQ v w) := by
  have hX := isExchangeClass_isSurgeryFamily (f := f) hk hd hPQ
  obtain ⟨U, hU⟩ := exists_regularPath (markedMultiData (M := hc.multi) Z Δ) hij
  obtain ⟨R, hR⟩ := exists_regularPath (markedMultiData (M := hc.multi) Z Δ) hil
  let t : TurnVertex (pairTuples d m P) (pairTuples d m Q) (IsSurgeryFamily d m P Q) :=
    ⟨c i, c j, c l, hc.isDiagramFamily i, hc.isDiagramFamily j, hc.isDiagramFamily l,
      hc.crosses i j hij, hc.crosses i l hil, hs, Z, ⟨Δ.pairData i j hij, lowPathOf _ hU⟩,
      ⟨Δ.pairData i l hil, lowPathOf _ hR⟩⟩
  have e : upperSurgeryHom hk hd hPQ v w =
      (vertexIso hX.isSided_fst hX.references_fst v (t.source hX)).hom ≫
        exchangeHom hX (t.source hX) (t.target hX) ≫
          (vertexIso hX.isSided_snd hX.references_snd (t.target hX)
            (w.rename (congrArg (bodyCircles d m) hPQ.lower_eq))).hom := by
    rw [exchangeHom_comp_vertexIso, vertexIso_comp_exchangeHom]
    rfl
  have ht := fun v : PairVertex d m f P =>
    hPQ.left.isTorsionAt hk hd v.isLower v.isUpper v.crosses v.related_lower v.related_upper
  have ht' := fun v : CircleVertex m f (pairTuples d m Q) (IsPairSetting d m Q)
    (bodyCircles d m P.lower) (bodyCircles d m Q.upper) => hPQ.right.isTorsionAt hk hd v.isLower
      v.isUpper v.crosses (by rw [hPQ.lower_eq]; exact v.related_lower) v.related_upper
  have h₁ : ∀ x ∈ hc.gens (pairTuples d m P) i j, IsTorsionAt (hc.multi.pair i j hij) x :=
    ht (t.source hX)
  have h₃ : ∀ x ∈ hc.gens (pairTuples d m Q) i l, IsTorsionAt (hc.multi.pair i l hil) x :=
    ht' (t.target hX)
  rw [e]
  refine (hasShift_vertexIso h hk ht hX.isSided_fst hX.references_fst v (t.source hX)).conj ?_
    (hasShift_vertexIso h hk ht' hX.isSided_snd hX.references_snd (t.target hX) (w.rename _))
  have hrel : HaveFamilyRelations (D := markedMulti hc.multi Z) hk m i j l :=
    hPQ.isSurgery.hasPairRelations _
      ((Body.isReadBy_of_bodyCircles hk hd P.exists_lower t.isLower (hX.related hs 0)).marked
        (D := hc.multi) Z)
      ((Body.isReadBy_of_bodyCircles hk hd P.exists_upper t.isFst (hX.related hs 1)).marked
        (D := hc.multi) Z)
      ((Body.isReadBy_of_bodyCircles hk hd Q.exists_upper t.isSnd (hX.related hs 2)).marked
        (D := hc.multi) Z)
  obtain ⟨φ, hφ, hφ'⟩ := exists_isTurnRule_shifts (M := hc.multi) (f := f) h hk hij hjl hil hU hW hR
    hrel h₃ h₁ hθ hg
  obtain ⟨h₂, e⟩ := turnHom_eq_homMk (r := t.fstPath) (q := t.sndPath) hc (hX.isExchanged hs) hij
    hjl hil (lowPathOf _ hU).2.1 (lowPathOf _ hR).2.1 hφ
  exact ⟨φ, h₂, hφ', (exchangeHom_eq_hom hX t).trans e⟩

/-- **Surgeries with the same second handlebodies** shift the absolute degrees alike. -/
theorem exists_hasShift_upperSurgeryHom {P' Q' : BodyPair F} (h' : P'.IsUpperSurgery Q')
    (hP : P'.upper = P.upper) (hQ : Q'.upper = Q.upper) : ∃ r,
      (∀ (v : PairVertex d m f P) (w : PairVertex d m f Q),
        (v.degrees Ms).HasShift (w.degrees Ms) r (upperSurgeryHom hk hd hPQ v w)) ∧
      ∀ (v : PairVertex d m f P') (w : PairVertex d m f Q'),
        (v.degrees Ms).HasShift (w.degrees Ms) r (upperSurgeryHom hk hd h' v w) := by
  obtain ⟨a, b, c, c', hg⟩ := exists_isAdmissibleQuadruple (β := ![bodyCircles d m P.lower,
    bodyCircles d m P'.lower, bodyCircles d m P.upper, bodyCircles d m Q.upper]) hk (fun i => by
      fin_cases i
      exacts [(bodyCircles_spec hk hd P.exists_lower).1, (bodyCircles_spec hk hd P'.exists_lower).1,
        (bodyCircles_spec hk hd P.exists_upper).1, (bodyCircles_spec hk hd Q.exists_upper).1])
      (i := 0) (j := 1) (l := 2) (o := 3) (by decide)
  obtain ⟨hc, hadm, hj⟩ := id hg
  have h₂ := Body.isReadBy_of_bodyCircles hk hd P.exists_upper (hc.isDiagramFamily 2) (hj 2)
  have h₃ := Body.isReadBy_of_bodyCircles hk hd Q.exists_upper (hc.isDiagramFamily 3) (hj 3)
  obtain ⟨Δ⟩ := hc.multi.nonempty_multiAnalyticData
  let Z := MarkedSurface.refl E.Surface
  obtain ⟨W, hW⟩ := exists_regularPath (D := hc.multi) (markedMultiData Z Δ)
    (show (2 : Fin 4) ≠ 3 by decide)
  obtain ⟨θ, hθ⟩ := hPQ.isSurgery.haveTops (D := hc.multi) hk hadm hd (T := {2}) (T' := {3})
    (by rintro _ rfl; exact h₂) (by rintro _ rfl; exact h₃) Z Δ 2 rfl 3 rfl (by decide) W hW
  obtain ⟨g, hθ'⟩ := exists_hasTorsionDegree (D := markedMulti hc.multi Z) h hk (by decide) hθ
  refine ⟨g - E.d / 2, hasShift_upperSurgeryHom_of_isTopGenerator h hk hd hPQ hc (i := 0) (j := 2)
    (l := 3) (by decide) (by decide) (by decide) ?_ hW hθ hθ',
      hasShift_upperSurgeryHom_of_isTopGenerator h hk hd h' hc (i := 1) (j := 2) (l := 3)
        (by decide) (by decide) (by decide) ?_ hW hθ hθ'⟩
  · exact hg.triple hk (i := 0) (j := 2) (l := 3) (by decide) (by decide) (by decide)
  · rw [IsSurgeryFamily, exchangeSides, hP, hQ]
    exact hg.triple hk (i := 1) (j := 2) (l := 3) (by decide) (by decide) (by decide)

end FurtherProofs.FloerNaturality
