import Canon.Lemmas.FurtherNotions.EllipticCurve.Deformation
import Canon.Lemmas.FurtherNotions.EllipticCurve.Dimension
import Canon.Lemmas.FurtherNotions.EllipticCurve.VerticalDivisor
import Canon.Lemmas.FurtherNotions.IntegralCurve.CartierDivisor

/-!
# Degrees on the fibres of a Weierstrass curve

A Weierstrass curve over a domain may have smooth, nodal and cuspidal fibres. The ideal sheaf of the
zeros of `x` has degree `-2` on each of them. If `a₃`, `a₄` and `a₆` vanish at a point of the base,
then the fibre is singular at `(0, 0)`, which is the only zero of `x` on it.

## Main results

* `FurtherNotions.WeierstrassScheme.hasLineDegree_verticalDivisor`: a single curve.
* `FurtherNotions.WeierstrassScheme.hasFibreDegree_verticalDivisor`: a family.
-/

open CategoryTheory hiding Projective
open Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open WeierstrassCurve (Projective)
open scoped WeierstrassCurve.Projective

universe u

noncomputable section

namespace FurtherNotions.WeierstrassScheme

section Field

variable {K : Type u} [Field K] (V : Projective K) {Y : Scheme.{u}} {q : Y ⟶ Spec (.of K)}
  (e : scheme V ⟶ Y) [IsIso e] (he : e ≫ q = structureMap V)

include he in
/-- On a Weierstrass curve over a field, which may be singular, the ideal of the zeros of `x` has
degree `-2`. -/
theorem hasLineDegree_verticalDivisor :
    (Scheme.Modules.idealModule (Spec.map (CommRingCat.ofHom (verticalMap V).toRingHom) ≫
      chart V 1 ≫ e)).HasLineDegree q (-2) := by
  have hq : q = inv e ≫ structureMap V := by rw [← he, IsIso.inv_hom_id_assoc]
  have : IsProper q := by rw [hq]; infer_instance
  have : IsIntegral Y :=
    have : Nonempty Y := ⟨e (Classical.arbitrary _)⟩
    isIntegral_of_isOpenImmersion (inv e)
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (verticalMap V).toRingHom) ≫
      chart V 1 ≫ e) := by
    rw [← Category.assoc]
    have := isClosedImmersion_verticalDivisor V
    exact inferInstanceAs (IsClosedImmersion (verticalDivisor V ≫ e))
  have hr (j : Fin 2) : IsAffineOpen (chart V j ≫ e).opensRange := isAffineOpen_opensRange _
  have hcov : (chart V 0 ≫ e).opensRange ⊔ (chart V 1 ≫ e).opensRange = ⊤ := by
    refine top_le_iff.1 fun y _ ↦ ?_
    obtain ⟨y, rfl⟩ := e.surjective y
    obtain ⟨j, z, rfl⟩ := exists_chart_eq V y
    exact match j with
    | 0 => Or.inl ⟨z, rfl⟩
    | 1 => Or.inr ⟨z, rfl⟩
  have : Nonempty ((chart V 0 ≫ e).opensRange ⊓ (chart V 1 ≫ e).opensRange : Y.Opens) := by
    obtain ⟨x, ⟨z, rfl⟩, w, hw⟩ := (TopologicalSpace.Opens.ne_bot_iff_nonempty _).1
      (disjoint_iff.not.1 (not_disjoint_opensRange_chart V 0 1))
    exact ⟨⟨e (chart V 0 z), ⟨z, rfl⟩, w, congrArg e hw⟩⟩
  have hdim (y : Y) : Order.coheight y ≤ 1 := by
    rw [← coheight_eq_of_isOpenImmersion (inv e)]
    exact coheight_le_one V _
  have : IsDomain (ChartRing V (Fin.succ 1)) := isDomain_chartRing_two V
  have hI := IntegralCurve.isInvertible_idealModule_spec (chart V 1 ≫ e) (verticalMap V).toRingHom
    (mem_nonZeroDivisors_of_ne_zero (chartCoord_two_zero_ne_zero V)) (ker_verticalMap V)
  have h := IntegralCurve.hasLineDegree_idealModule (q := q) (B := VerticalRing V)
    (by rw [Category.assoc, Category.assoc, he]; exact verticalDivisor_structureMap V)
    (hr 0) (hr 1) hcov hdim hI
  rwa [finrank_verticalRing] at h

end Field

variable {R : Type u} [CommRing R] (W : Projective R) {K : Type u} [Field K] [Algebra R K]

/-- The fibre of a Weierstrass curve over a point with values in a field. -/
def fibreIso : (curve W ⊗ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R K)))).left ≅
    scheme (W⁄K) :=
  (IsPullback.of_hasPullback (structureMap W)
    (Spec.map (CommRingCat.ofHom (algebraMap R K)))).isoIsPullback _ _
      (isPullback_baseChangeMap W K)

theorem fibreIso_inv_fst : (fibreIso W (K := K)).inv ≫
    (fst (curve W) (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R K))))).left =
      baseChangeMap W K :=
  (Iso.inv_comp_eq _).2 (IsPullback.isoIsPullback_hom_fst ..).symm

theorem fibreIso_inv_snd : (fibreIso W (K := K)).inv ≫
    (snd (curve W) (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R K))))).left =
      structureMap (W⁄K) :=
  (Iso.inv_comp_eq _).2 (IsPullback.isoIsPullback_hom_snd ..).symm

variable (K) in
/-- The ideal of the zeros of `x` on a fibre of a Weierstrass curve. -/
theorem nonempty_pullback_verticalDivisor_iso [IsDomain R] :
    Nonempty ((Scheme.Modules.pullback
        (fst (curve W) (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R K))))).left).obj
          (Scheme.Modules.idealModule (verticalDivisor W)) ≅
      Scheme.Modules.idealModule (Spec.map (CommRingCat.ofHom (verticalMap (W⁄K)).toRingHom) ≫
        chart (W⁄K) 1 ≫ (fibreIso W).inv)) := by
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (verticalMap W).toRingHom) ≫ chart W 1) :=
    isClosedImmersion_verticalDivisor W
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (verticalMap (W⁄K)).toRingHom) ≫
      chart (W⁄K) 1 ≫ (fibreIso W).inv) := by
    rw [← Category.assoc]
    have := isClosedImmersion_verticalDivisor (W⁄K)
    exact inferInstanceAs (IsClosedImmersion (verticalDivisor (W⁄K) ≫ (fibreIso W).inv))
  have : IsDomain (ChartRing (W⁄K) (Fin.succ 1)) := isDomain_chartRing_two (W⁄K)
  have hx := mem_nonZeroDivisors_of_ne_zero (chartCoord_two_zero_ne_zero (W⁄K))
  refine IntegralCurve.nonempty_pullback_idealModule_iso_spec
    (β := (verticalBaseChange W K).toRingHom) (α := (chartBaseChange W K 2).toRingHom)
    (congrArg AlgHom.toRingHom (verticalBaseChange_comp W K)) (ker_verticalMap W) ?_
    (isInvertible_idealModule_verticalDivisor W)
    (IntegralCurve.isInvertible_idealModule_spec (chart (W⁄K) 1 ≫ (fibreIso W).inv)
      (verticalMap (W⁄K)).toRingHom hx (ker_verticalMap (W⁄K))) ?_ ?_
  · exact (ker_verticalMap (W⁄K)).trans (congrArg (fun x ↦ Ideal.span {x})
      (chartBaseChange_chartCoord W K 2 0).symm)
  · rw [Category.assoc, fibreIso_inv_fst]
    exact chart_baseChangeMap W K 1
  · intro z hz hz'
    obtain ⟨z, rfl⟩ := (fibreIso W).inv.surjective z
    rw [← Scheme.Hom.comp_apply, fibreIso_inv_fst] at hz'
    have h : z ∈ baseChangeMap W K ⁻¹ᵁ (chart W 1).opensRange := hz'
    rw [Deuring.preimage_opensRange_chart] at h
    obtain ⟨x, rfl⟩ := h
    exact hz ⟨x, rfl⟩

/-- **Degrees in a family with singular fibres.** On each fibre of a Weierstrass curve, smooth or
singular, the ideal of the zeros of `x` has degree `-2`. -/
theorem hasFibreDegree_verticalDivisor [IsDomain R] (S : Over (Spec (.of R))) :
    HasFibreDegree (X := curve W) (S := S) ((Scheme.Modules.pullback (fst (curve W) S).left).obj
      (Scheme.Modules.idealModule (verticalDivisor W))) (-2) := fun K _ b s ↦ by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective b
  obtain ⟨φ, rfl⟩ : ∃ ψ : R →+* K, CommRingCat.ofHom ψ = φ := ⟨φ.hom, rfl⟩
  let := φ.toAlgebra
  obtain ⟨i⟩ := nonempty_pullback_verticalDivisor_iso W K
  have h : (fst (curve W) (Over.mk (Spec.map (CommRingCat.ofHom φ)))).left =
      (curve W ◁ s).left ≫ (fst (curve W) S).left := by
    rw [← Over.comp_left, whiskerLeft_fst]
  exact (hasLineDegree_verticalDivisor (W⁄K) (fibreIso W).inv (fibreIso_inv_snd W)).of_iso
    (i.symm ≪≫ (Scheme.Modules.pullbackCongr h).app _ ≪≫
      ((Scheme.Modules.pullbackComp _ _).app _).symm)

end FurtherNotions.WeierstrassScheme
