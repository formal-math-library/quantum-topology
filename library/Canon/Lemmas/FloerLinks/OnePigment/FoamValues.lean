/-
The sign of a thin foam between oriented resolutions, with one pigment.
-/
import Canon.Lemmas.FloerLinks.OnePigment.RankOne
import Canon.Lemmas.FloerLinks.RootValue.Entries
import Canon.Lemmas.FloerLinks.TangleMaps.RootPowers
import Canon.Lemmas.LinkPoly.FoamEvaluation.CycleStepMirror
import Canon.Lemmas.LinkPoly.FoamEvaluation.LevelFitting

/-!
# Thin foams with one pigment

With one pigment a thin foam has one colouring.  So a chain map that is one undecorated thin foam
between the oriented resolutions multiplies the monochrome value by the power of the value of a
sphere whose double is the Euler characteristic of the foam with the growth of circles, an even
number.

## Main results

* `FloerLinks.OnePigment.exists_isRootNormal_of_component`: the power.
-/

noncomputable section

open GlFoam GlFoam.Triangulation GlFoam.FoamBetween FoamCat
open FloerLinks.RootValue FloerLinks.Monochrome

namespace FloerLinks.OnePigment

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- With one pigment the value of a sphere is minus one. -/
theorem sphereRoot_eq (a : Fin 1) : sphereRoot a = -1 := by
  have : (Finset.univ : Finset (Fin 1)).erase a = ∅ := by
    ext j
    simp [Subsingleton.elim j a]
  rw [sphereRoot, this, Finset.prod_empty, inv_one]

variable {Γ Γ' : PlaneWeb}

/-- A thin foam has one colouring by one pigment. -/
theorem eq_singleColouring {W : FoamBetween Γ Γ'} (hW : ∀ f, W.thickness f = 1)
    (y : Colouring 1 W.toFoam) : y = singleColouring hW (0 : Fin 1) := by
  refine Subtype.ext (funext fun f => ?_)
  obtain ⟨b, hb⟩ := Finset.card_eq_one.1 ((y.2.1 f).trans (hW f))
  rw [hb, Subsingleton.elim b 0]
  rfl

/-- The surface of a thin foam and the growth of circles have one parity. -/
theorem even_eulerChar_add (W : FoamBetween Γ Γ') (hW : ∀ f, W.thickness f = 1)
    (hb : IsFillable (monochrome (Γ := Γ) (0 : Fin 1)))
    (ht : IsFillable (monochrome (Γ := Γ') (0 : Fin 1))) :
    Even (eulerChar W.vertex Finset.univ + Γ'.circlesOf Finset.univ -
      Γ.circlesOf Finset.univ) := by
  classical
  have ev := (SlabFoam.hasEvenSurfaces_of_fillable W.toSlab (singleColouring hW (0 : Fin 1))
    (L₀ := rootLevel 0 (Γ.circlesOf Finset.univ : ℤ))
    (L₁ := rootLevel 0 (Γ'.circlesOf Finset.univ : ℤ)) hb ht
    (hasParity_rootLevel (Γ := Γ) 0) (hasParity_rootLevel (Γ := Γ') 0)).mono 0
  have hmono : (singleColouring hW (0 : Fin 1)).monochrome 0 = Finset.univ :=
    Finset.eq_univ_iff_forall.2 fun t => by
      simp [Colouring.monochrome, Colouring.pigments, singleColouring]
  change Even (eulerChar W.vertex ((singleColouring hW (0 : Fin 1)).monochrome 0) + _ - _) at ev
  rw [hmono] at ev
  simpa [rootLevel] using ev

variable {D D' : DrawnDiagram}

open Classical in
/-- **The power of a map that is one thin foam between oriented resolutions.** -/
theorem exists_isRootNormal_of_component (hD : D.IsUncoloured) (hD' : D'.IsUncoloured) {d : ℤ}
    (F : GradedChainMap 1 D D' d)
    (W : FoamBetween (D.resolution (orientedState D)) (D'.resolution (orientedState D')))
    (hthin : ∀ f, W.thickness f = 1) (hdec : ∀ f, W.decoration f = 1)
    (hcomp : F.component (orientedState D) (orientedState D') = StateSpace.foamMap 1 ℤ W) :
    ∃ p, 2 * p = eulerChar W.vertex Finset.univ +
        (D'.resolution (orientedState D')).circlesOf Finset.univ -
          (D.resolution (orientedState D)).circlesOf Finset.univ ∧
      TangleMaps.IsRootNormal p F := by
  have hfill := isFillable_monochrome (N := 1) hD 0
  have hfill' := isFillable_monochrome (N := 1) hD' 0
  obtain ⟨q, hq⟩ := even_eulerChar_add W hthin hfill hfill'
  refine ⟨q, by rw [hq]; ring, TangleMaps.isRootNormal_of_carriesFunctional fun a => ?_⟩
  obtain rfl : a = 0 := Subsingleton.elim a 0
  have n₀ := rootGauge_ne_zero hfill
  have n₁ := rootGauge_ne_zero hfill'
  have hentry : colourMatrix 1 W (monochrome (0 : Fin 1)) (monochrome 0) =
      TangleMaps.rootFactor q D D' 0 := by
    have e : colourMatrix 1 W (monochrome (0 : Fin 1)) (monochrome 0) =
        algebraMap (MvPolynomial (Fin 1) ℤ) _ (W.numerator (singleColouring hthin 0)) *
          transferWeight W (singleColouring hthin 0) := by
      unfold colourMatrix
      exact Finset.sum_eq_single (M := FractionRing (MvPolynomial (Fin 1) ℤ)) _
        (fun y _ hne => absurd (eq_singleColouring hthin y) hne)
        fun h => absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, rfl⟩) h
    have e' := transferWeight_mul_rootGauge W (singleColouring hthin (0 : Fin 1)) (fun _ => rfl)
      hfill hfill'
    have hnum : W.numerator (singleColouring hthin (0 : Fin 1)) = 1 := by
      unfold DecoratedFoam.numerator
      refine Finset.prod_eq_one fun f _ => ?_
      rw [hdec f]
      exact map_one _
    rw [e, hnum, map_one, one_mul, TangleMaps.rootFactor]
    rw [hq, show (q + q) / 2 = q by omega] at e'
    field_simp
    linear_combination e'
  refine carriesFunctional_of_rootValue 0 fun x => ?_
  have e := rootRatio_toFun_of_top (f := F) (w := sphereRoot (0 : Fin 1) ^ q) 0
    (fun r _ hr v => ?_) (fun v => ?_) x
  · rw [rootRatio_apply, rootRatio_apply] at e
    rw [TangleMaps.rootFactor]
    field_simp at e ⊢
    linear_combination e
  · obtain ⟨e, he⟩ := exists_one_lt_thickness hD hr
    rw [(Crossingless.subsingleton_stateSpace 1 ℤ e he).elim v 0, map_zero, map_zero]
    rfl
  · rw [hcomp, stateVector_foamMap, Matrix.vecMul, dotProduct,
      Finset.sum_eq_single (monochrome (0 : Fin 1)) (fun γ _ hne => ?_) (by simp), hentry,
      TangleMaps.rootFactor]
    · field_simp
    · refine mul_eq_zero_of_left (eq_zero_of_mem_colourLattice (stateVector_mem v) ?_) _
      exact fun hc => hne (eq_monochrome hD hc)

end FloerLinks.OnePigment

end
