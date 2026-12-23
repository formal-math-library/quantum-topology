/-
The S-moves of the torus with one hole and their matrix.
-/
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.TorusComplex
import Canon.Lemmas.FurtherNotions.SeamMoves
import Canon.Lemmas.FurtherNotions.SeamMovesTests.StandardMarking

/-!
# The matrix of an S-move

Bakalov and Kirillov describe the S-move of the torus with one hole by a mapping class `s` which
acts on the first homology of the closed torus by a matrix of order four.  The matrix leaves open a
power of the twist about the boundary, which `s⁴` determines.

## Main results

* `FurtherNotions.mk_eq_mk_iff_matrix`: the product of three twists, by its matrix and its fourth power.
* `FurtherNotions.isSMove_iff_exists_matrix`: the S-moves of the torus with one hole.
-/

open scoped Manifold ContDiff
open Set Surface Surface.Planar FurtherTheory
open BordismPresentation BordismPresentation.Markings BordismPresentation.OneHoledTorus
open AdditionalLemmas.Lego hiding torusMarking
open FurtherNotions.SeamMoves (torusMarking isOfSeams_ofStandard)
open FurtherTheory.Marking (IsOfSeams isImage_iff_of_seams)
open Published3 (torusTwistA torusTwistB)

noncomputable section

namespace FurtherNotions

variable {a b s : homeoGroup eSurface.orientation (∅ : Set Body)}

/-- The matrices of the mapping classes on the classes of the curve and the seam in the torus. -/
theorem exists_torusMatrix : ∃ ρ : MulAut (FundamentalGroup Body (chart outerPoint)) →*
    Matrix (Fin 2) (Fin 2) ℤ, ∀ s : homeoGroup eSurface.orientation (∅ : Set Body),
      ρ (loopAction s) = .of fun i j => torusClass (((s : Body ≃ₜ Body) : C(Body, Body)).comp
        (![⟨curveLoop, isEmbedding_curveLoop.continuous⟩,
          ⟨seamLoop, isEmbedding_seamLoop.continuous⟩] j)) i.rev := by
  obtain ⟨e, h0, h1⟩ := exists_mulEquiv_freeGroup
  obtain ⟨D, hD⟩ := exists_torusHom
  have hE (i : Fin 2) (x) : (exponents i (e.symm x)).toAdd = (D x).toAdd i.rev := by
    have : exponents i = (AddMonoidHom.toMultiplicative
        (Pi.evalAddMonoidHom (fun _ : Fin 2 => ℤ) i.rev)).comp (D.comp e.toMonoidHom) :=
      FreeGroup.ext_hom _ _ fun j => by
        fin_cases i <;> fin_cases j <;>
          simp [exponents, h0, h1, hD _ _ representsLoop_curveClass,
            hD _ _ representsLoop_seamClass, torusClass_curveLoop, torusClass_seamLoop]
    rw [this]
    simp
  refine ⟨exponentMatrix.comp (MulAut.congr e.symm).toMonoidHom, fun s => ?_⟩
  ext i j
  refine (hE i (loopAction s (e (.of j)))).trans ?_
  fin_cases j
  · rw [show e (.of ⟨0, _⟩) = curveClass from h0, show D (loopAction s curveClass) = _ from
      hD _ _ (representsLoop_curveClass.map_of_eq _ apply_outer)]
    rfl
  · rw [show e (.of ⟨1, _⟩) = seamClass from h1, show D (loopAction s seamClass) = _ from
      hD _ _ (representsLoop_seamClass.map_of_eq _ apply_outer)]
    rfl

/-- **The product of three twists** about the curve and the seam takes the class of the curve to
minus that of the seam and the class of the seam to that of the curve.  Its fourth power is the
left-handed twist about the boundary, and this determines it. -/
theorem mk_eq_mk_iff_matrix
    (ha : IsLeftDehnTwist eSurface.orientation curve (HomeoMod.mk a))
    (hb : IsLeftDehnTwist eSurface.orientation seam (HomeoMod.mk b)) :
    HomeoMod.mk s = HomeoMod.mk (a * b * a) ↔
      torusClass (((s : Body ≃ₜ Body) : C(Body, Body)).comp
        ⟨curveLoop, isEmbedding_curveLoop.continuous⟩) =
          -torusClass ⟨seamLoop, isEmbedding_seamLoop.continuous⟩ ∧
      torusClass (((s : Body ≃ₜ Body) : C(Body, Body)).comp
        ⟨seamLoop, isEmbedding_seamLoop.continuous⟩) =
          torusClass ⟨curveLoop, isEmbedding_curveLoop.continuous⟩ ∧
      ∃ c d : Set Body, IsBoundaryCircle (𝓡∂ 2) d ∧ CoboundAnnulus c d ∧
        IsLeftDehnTwist eSurface.orientation c (HomeoMod.mk (s ^ 4)) := by
  have t1 := (torusClass_twist_triple ha hb ⟨curveLoop, isEmbedding_curveLoop.continuous⟩).trans
    (show _ = -torusClass ⟨seamLoop, isEmbedding_seamLoop.continuous⟩ by
      simp [torusClass_curveLoop, torusClass_seamLoop])
  have t2 := (torusClass_twist_triple ha hb ⟨seamLoop, isEmbedding_seamLoop.continuous⟩).trans
    (show _ = torusClass ⟨curveLoop, isEmbedding_curveLoop.continuous⟩ by
      simp [torusClass_curveLoop, torusClass_seamLoop])
  constructor
  · intro h
    obtain ⟨t, c, d, hd, hc, ht, -⟩ := exists_boundaryTwist
    have e : loopAction (s ^ 4) = loopAction t := by
      rw [loopAction_boundary ha hb hd hc ht, map_pow, map_pow, loopAction_eq_of_mk_eq h]
    exact ⟨(torusClass_eq_of_mk_eq h _).trans t1, (torusClass_eq_of_mk_eq h _).trans t2, c, d, hd,
      hc, by rwa [mk_eq_mk_iff_loopAction.2 e]⟩
  rintro ⟨h1, h2, c, d, hd, hc, ht⟩
  -- up to a power of the twist about the boundary the matrix determines the mapping class
  obtain ⟨m, hm⟩ : ∃ m : ℤ, loopAction s = loopAction (((a * b * a) ^ 4) ^ m * (a * b * a)) := by
    obtain ⟨ρ, hρ⟩ := exists_torusMatrix
    obtain ⟨a1, a2⟩ := loopAction_curve ha
    obtain ⟨b1, b2⟩ := loopAction_seam hb
    have hbraid : loopAction a * loopAction b * loopAction a =
        loopAction b * loopAction a * loopAction b := by
      simp only [← map_mul]
      refine loopAction_ext ?_ ?_ <;>
        simp only [map_mul, MulAut.mul_apply, map_inv, a1, a2, b1, b2] <;> group
    have hca : loopAction a ∈ Subgroup.closure {loopAction a, loopAction b} :=
      Subgroup.subset_closure (.inl rfl)
    have hs : loopAction (a * b * a) ∈ Subgroup.closure {loopAction a, loopAction b} := by
      rw [map_mul, map_mul]
      exact mul_mem (mul_mem hca (Subgroup.subset_closure (.inr rfl))) hca
    have hcl : loopAction s ∈ Subgroup.closure {loopAction a, loopAction b} := by
      obtain ⟨w, hw⟩ := exists_word ha hb (Λ := loopAction) (fun _ _ => Iff.rfl) s
      rw [← hw]
      refine FreeGroup.range_lift_le (s := Subgroup.closure {loopAction a, loopAction b}) ?_
        ⟨w, rfl⟩
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact hca
      · exact (map_inv loopAction (a * b * a)).symm ▸ inv_mem hs
    have hρs : ρ (loopAction s) = ρ (loopAction (a * b * a)) := by
      rw [hρ, hρ]
      ext i j
      fin_cases j
      exacts [congrFun (h1.trans t1.symm) i.rev, congrFun (h2.trans t2.symm) i.rev]
    obtain ⟨m, hm⟩ := exists_zpow_of_matrix_eq_one hbraid
      (g := loopAction s * (loopAction (a * b * a))⁻¹) (ρ := ρ) (mul_mem hcl (inv_mem hs))
      (by
        rw [hρ]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [torusClass_twist_curve ha, torusClass_curveLoop, torusClass_seamLoop])
      (by
        rw [hρ]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [torusClass_twist_seam hb, torusClass_curveLoop, torusClass_seamLoop])
      (by rw [map_mul, hρs, ← map_mul, mul_inv_cancel, map_one])
    exact ⟨m, by rw [mul_inv_eq_iff_eq_mul.1 hm]; simp only [map_mul, map_zpow, map_pow]⟩
  -- the fourth power excludes all powers but one
  obtain ⟨Λ, hΛ, hΛa, hΛb⟩ := exists_torusAction
  have hS : Λ (a * b * a) = torusTwistA * torusTwistB * torusTwistA := by
    rw [map_mul, map_mul, hΛa a ha, hΛb b hb]
  have h1 : Λ s = ((Λ (a * b * a)) ^ 4) ^ m * Λ (a * b * a) := by
    rw [(hΛ _ _).2 hm, map_mul, map_zpow, map_pow]
  have h2 : Λ s ^ 4 = Λ (a * b * a) ^ 4 := by
    rw [← map_pow, (hΛ _ _).2 (loopAction_boundary ha hb hd hc ht), map_pow]
  rw [h1, show (((Λ (a * b * a)) ^ 4) ^ m * Λ (a * b * a)) ^ 4 =
    ((Λ (a * b * a)) ^ 4) ^ (4 * m) * Λ (a * b * a) ^ 4 by group, mul_eq_right, hS,
    torusTwist_pow_four, map_inv, inv_zpow, inv_eq_one] at h2
  obtain rfl : m = 0 := by
    have := eq_zero_of_conj_zpow h2
    omega
  exact mk_eq_mk_iff_loopAction.2 (by rw [hm, zpow_zero, one_mul])

/-- **The S-moves of the torus with one hole**, as Bakalov and Kirillov describe them.  The markings
are the preimages `ψ⁻¹(M₀)` of the standard one, and the S-move leads from `ψ` to `s ∘ ψ`, where `s`
acts on the first homology of the closed torus by the matrix with the rows `(0, 1)` and `(-1, 0)`:
it takes the class of the cut to minus that of the closed seam, and the class of the closed seam to
that of the cut.  The matrix determines `s` up to twists about the boundary, and `s⁴` is the
left-handed one. -/
theorem isSMove_iff_exists_matrix {M M' : FurtherTheory.Marking eSurface IsStraightTriangle} :
    IsSMove M M' ↔ ∃ ψ s : homeoGroup eSurface.orientation (∅ : Set Body),
      Marking.IsImage (ψ : Body ≃ₜ Body) M torusMarking ∧
      Marking.IsImage ((s * ψ : homeoGroup eSurface.orientation (∅ : Set Body)) : Body ≃ₜ Body) M'
        torusMarking ∧
      torusClass (((s : Body ≃ₜ Body) : C(Body, Body)).comp
        ⟨curveLoop, isEmbedding_curveLoop.continuous⟩) =
          -torusClass ⟨seamLoop, isEmbedding_seamLoop.continuous⟩ ∧
      torusClass (((s : Body ≃ₜ Body) : C(Body, Body)).comp
        ⟨seamLoop, isEmbedding_seamLoop.continuous⟩) =
          torusClass ⟨curveLoop, isEmbedding_curveLoop.continuous⟩ ∧
      ∃ c d : Set Body, IsBoundaryCircle (𝓡∂ 2) d ∧ CoboundAnnulus c d ∧
        IsLeftDehnTwist eSurface.orientation c (HomeoMod.mk (s ^ 4)) := by
  obtain ⟨a, b, ha, hb, -⟩ := exists_leftTwists
  obtain ⟨⟨A, hA⟩, rfl⟩ := (Marking.seamTriangleEquiv isOfType_body (by norm_num)).surjective M
  obtain ⟨⟨A', hA'⟩, rfl⟩ := (Marking.seamTriangleEquiv isOfType_body (by norm_num)).surjective M'
  have hM : IsOfSeams A (Marking.seamTriangleEquiv isOfType_body (by norm_num) ⟨A, hA⟩) :=
    ⟨rfl, rfl, rfl, rfl⟩
  have hM' : IsOfSeams A' (Marking.seamTriangleEquiv isOfType_body (by norm_num) ⟨A', hA'⟩) :=
    ⟨rfl, rfl, rfl, rfl⟩
  have hT : IsOfSeams marking torusMarking := isOfSeams_ofStandard _ _
  rw [isSMove_iff, Marking.isSMove_iff_of_seams hM hM']
  simp only [isImage_iff_of_seams hM hT, isImage_iff_of_seams hM' hT, ← mk_eq_mk_iff_matrix ha hb]
  constructor
  · intro h
    obtain ⟨g, rfl⟩ := exists_eq_imageMarking hA
    obtain ⟨k, rfl, hk⟩ := exists_of_isSMove ha hb h
    refine ⟨g⁻¹, k⁻¹, ?_, ?_, mk_eq_mk_iff_loopAction.2 (by rw [map_inv, hk, map_inv, inv_inv])⟩
    · exact (isImage_imageMarking g marking).symm
    · have := (isImage_imageMarking (g * k) marking).symm
      rwa [← mul_inv_rev]
  · rintro ⟨ψ, s, h, h', hs⟩
    have e : A = imageMarking ψ⁻¹ marking := eq_imageMarking ψ⁻¹ h.symm
    have e' : A' = imageMarking ψ⁻¹ (imageMarking s⁻¹ marking) := by
      rw [← imageMarking_mul, ← mul_inv_rev]
      exact eq_imageMarking (s * ψ)⁻¹ h'.symm
    rw [e, e']
    refine isSMove_imageMarking ψ⁻¹ ⟨curve, rfl, chart, isStandardChart_chart, chart_holes, a, b, s,
      ha, ?_, hs, ?_⟩
    · rwa [image_longitude isStandardChart_chart chart_holes]
    · have := isImage_imageMarking s⁻¹ marking
      simpa using this.symm

end FurtherNotions
