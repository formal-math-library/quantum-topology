import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.Proofs.ClosedPointDetects
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.Proofs.DerivedRestriction
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.Proofs.ModelDetects
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.Proofs.PieceDetects
import Canon.Lemmas.LanglandsStatement.RankOne.WeilPairing.Proofs.ForgetClasses

/-!
# Triviality of sheaves on the product of the local systems with the Picard stack

The local systems of rank one on a curve are the product of a stack `J` with constant functions, a
derived point `O` and `pt/𝔾ₘ`.  Consider a class on their product with the Picard stack that is a
quotient of two classes: one comes from a multiplicative bundle on the de Rham prestack, the other
does not depend on `O`.  It is trivial if it is so over the points of `O`.

## Main results

* `LanglandsSpectral.RK1.eq_one_of_const`: over `O`.
* `LanglandsSpectral.RK1.eq_one_of_product`: over `J × O × pt/𝔾ₘ`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry DerivedGeometry InfinityCat InfinityFoundations ClassicalLanglands
open DerivedGeometry.Prestack (QCoh IsLineBundle IsPerfectArtinStack toPoint underlyingPullback)
open SatakeTheory.RankOne.DerivedGeometry.Prestack (SheafClasses sheafClass pullbackClass
  pullbackClass_pullbackClass pullbackClass_map_left pullbackClass_map_id pullbackClass_sheafClass
  pullbackClass_id_map pullbackClass_lift_map prod.comp_lift toPoint_ext)
open SatakeTheory.RankOne.LanglandsSpectral (hoPullback)
open SatakeTheory.RankOne.LanglandsSpectral.RankOne (DerivedPoint)
open ClassicalLanglands.Picard (TwoChartCover)
open SatakeTheory.RankOne.LanglandsStatement (BasePoint.baseSection)
open SatakeTheory.RankOne.LanglandsStatement.RankOne (IsMultiplicativeBundle degreePieceι
  schemePrestackMap)
open SatakeTheory.RankOne.AlgebraicGeometry (jacobianGrpObj)
open ClassicalPrestack (toPrestackMap deRhamMap)
open LanglandsStatement (pullbackClass_toDeRham_comm)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RK1

attribute [local instance] DivisionRing.toRatAlgebra

section Classes

variable {k : Type u} [Field k] [CharZero k] {O V E : Prestack k} {o : Prestack.point k ⟶ O}

/-- Triviality over a point of the first factor, restricted in the second. -/
theorem pullbackClass_lift_point_map_eq_one {c : SheafClasses (Prestack.prod O E)}
    (hc : pullbackClass (Prestack.prod.lift (toPoint E ≫ o) (𝟙 E)) c = 1) (i : V ⟶ E) :
    pullbackClass (Prestack.prod.lift (toPoint V ≫ o) (𝟙 V))
      (pullbackClass (Prestack.prod.map (𝟙 O) i) c) = 1 := by
  have h := congrArg (pullbackClass i) hc
  rw [map_one, pullbackClass_pullbackClass, prod.comp_lift, ← Category.assoc,
    toPoint_ext (i ≫ toPoint _) (toPoint _), Category.comp_id] at h
  rw [pullbackClass_lift_map, Category.comp_id, Category.id_comp, h]

/-- A class that a map of the first factor keeps, restricted in the second. -/
theorem pullbackClass_map_id_eq {t : O ⟶ O} {c : SheafClasses (Prestack.prod O E)}
    (hc : c = pullbackClass (Prestack.prod.map t (𝟙 E)) c) (i : V ⟶ E) :
    pullbackClass (Prestack.prod.map (𝟙 O) i) c = pullbackClass (Prestack.prod.map t (𝟙 V))
      (pullbackClass (Prestack.prod.map (𝟙 O) i) c) :=
  (congrArg _ hc).trans ((pullbackClass_map_id t i c).trans (pullbackClass_map_left t i c).symm)

/-- A class that is trivial over a point of the first factor is trivial, if it is a quotient of
classes that do not depend on this factor. -/
theorem eq_one_of_mul_const {b c : SheafClasses (Prestack.prod O E)} (hb : IsUnit b)
    (hb' : b = pullbackClass (Prestack.prod.map (toPoint O ≫ o) (𝟙 E)) b)
    (hc : pullbackClass (Prestack.prod.lift (toPoint E ≫ o) (𝟙 E)) c = 1)
    (h : c * b = pullbackClass (Prestack.prod.map (toPoint O ≫ o) (𝟙 E)) (c * b)) : c = 1 := by
  have e := congrArg (pullbackClass (Prestack.prod.snd O E)) hc
  rw [map_one, pullbackClass_pullbackClass, prod.comp_lift, ← Category.assoc _ (toPoint E),
    toPoint_ext (_ ≫ toPoint E) (Prestack.prod.fst O E ≫ toPoint O), Category.assoc] at e
  rw [map_mul, ← hb',
    show pullbackClass (Prestack.prod.map (toPoint O ≫ o) (𝟙 E)) c = 1 from e] at h
  exact hb.mul_right_cancel h

end Classes

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] [Quasicategory (DGAlgebra k)]
  {hq : IsCoCartesianFamily (moduleFamilyProj k)} {J O : Prestack k} (D : DerivedPoint hq O)
  [(hoPullback (toPoint J)).Full] [(hoPullback (toPoint J)).Faithful] (u₀ : Prestack.point k ⟶ J)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {f : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  (hf : HasPointValues f)
  {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  (hm : HasTensorValues m) {Z : Prestack k}
  {ζ : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj}
  (hζ : IsClassifyingStack k (AddMonoidAlgebra k ℤ) ζ) (π : Prestack.point k ⟶ Z)

include D u₀ hf hm hζ π in
/-- **Triviality over a derived point** of a class on each degree of the Picard stack. -/
theorem eq_one_of_const {p : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X}
    (C : TwoChartCover X.hom) {A : Over (Spec (CommRingCat.of k))}
    (r : (picardDegreeFunctor p 0).RepresentableBy A) :
    letI := jacobianGrpObj C p r
    ∀ [IsAbelianVariety A] {n : ℕ}, topologicalKrullDim A.left = n →
    ∀ {T : (QCoh (Prestack.prod O (picardPrestack X).deRham) : SSet.{u + 1}) _⦋0⦌},
      IsLineBundle _ T → IsMultiplicativeBundle m T →
      pullbackClass (Prestack.prod.lift (𝟙 O) (toPoint O ≫ (BasePoint.baseSection k ≫
        deRhamMap (schemePrestackMap p)) ≫ deRhamMap f)) (sheafClass T) = 1 →
      ∀ {b c : SheafClasses (Prestack.prod O (picardPrestack X).toPrestack)}, IsUnit b →
      (∀ o : Prestack.point k ⟶ O,
        b = pullbackClass (Prestack.prod.map (toPoint O ≫ o) (𝟙 _)) b) →
      c * b = pullbackClass (Prestack.prod.map (𝟙 O) (picardPrestack X).toDeRham) (sheafClass T) →
      (∀ o : Prestack.point k ⟶ O,
        pullbackClass (Prestack.prod.lift (toPoint _ ≫ o) (𝟙 _)) c = 1) →
      ∀ d : ℤ,
        pullbackClass (Prestack.prod.map (𝟙 O) (toPrestackMap (degreePieceι X d))) c = 1 := by
  let := jacobianGrpObj C p r
  intro _ n hdim T hT hTm hT₁ b c hb hb' hc hc₀ d
  obtain ⟨o', ho'⟩ := exists_point_eq_degreeAtlas D u₀ hf hm C r hdim
  obtain ⟨rd, Ld, hLd, hd⟩ := ho' d
  obtain ⟨o, ho⟩ := D.exists_point_reflects
  have hLd' : _root_.LanglandsSpectral.RK1.IsUniversal rd Ld :=
    ⟨hLd.classOf_eq, hLd.trivial_along, hLd.hasFibreDegree⟩
  refine _root_.LanglandsSpectral.RankOne.eq_one_of_degreeAtlas hζ hLd' π ho ?_ ?_
  · exact pullbackClass_lift_point_map_eq_one (hc₀ o) (toPrestackMap (degreePieceι X d))
  · let i := toPrestackMap (degreePieceι X d)
    let a := toPrestackMap (degreeAtlas Ld hLd.hasFibreDegree)
    refine eq_one_of_mul_const ((hb.map (pullbackClass (Prestack.prod.map (𝟙 O) i))).map
      (pullbackClass (Prestack.prod.map (𝟙 O) a)))
      (pullbackClass_map_id_eq (pullbackClass_map_id_eq (hb' o') i) a)
      (pullbackClass_lift_point_map_eq_one (pullbackClass_lift_point_map_eq_one (hc₀ o') i) a) ?_
    have h := pullbackClass_map_id_eq (hd hT hTm hT₁) (schemePrestack A).toDeRham
    have e : pullbackClass (Prestack.prod.map (𝟙 O) a)
        (pullbackClass (Prestack.prod.map (𝟙 O) i) (c * b)) =
          pullbackClass (Prestack.prod.map (𝟙 O) (schemePrestack A).toDeRham) (pullbackClass
            (Prestack.prod.map (𝟙 O) (deRhamMap (degreeAtlas Ld hLd.hasFibreDegree) ≫
              deRhamMap (degreePieceι X d))) (sheafClass T)) := by
      rw [hc]
      exact (congrArg _ (pullbackClass_toDeRham_comm O (degreePieceι X d) _)).trans
        ((pullbackClass_toDeRham_comm O (degreeAtlas Ld hLd.hasFibreDegree) _).trans
          (congrArg _ (pullbackClass_id_map _ _ _)))
    rw [map_mul, map_mul] at e
    exact e.trans (h.trans (congrArg _ e.symm))

variable (hJ : IsPerfectArtinStack J) {S : Prestack k}

include D u₀ hJ hf hm hζ π in
/-- **Triviality over the models** of a class on each degree of the Picard stack. -/
theorem eq_one_of_product (Ψ : Prestack.prod (Prestack.prod J O) Z ⟶ S)
    {p : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X}
    (C : TwoChartCover X.hom) {A : Over (Spec (CommRingCat.of k))}
    (r : (picardDegreeFunctor p 0).RepresentableBy A) :
    letI := jacobianGrpObj C p r
    ∀ [IsAbelianVariety A] {n : ℕ}, topologicalKrullDim A.left = n →
    ∀ {P : (QCoh (Prestack.prod S (picardPrestack X).deRham) : SSet.{u + 1}) _⦋0⦌},
      IsLineBundle _ P → IsMultiplicativeBundle m P →
      let v := Prestack.prod.lift (Prestack.prod.lift (toPoint O ≫ u₀) (𝟙 O)) (toPoint O ≫ π) ≫ Ψ
      pullbackClass (Prestack.prod.lift v (toPoint O ≫ (BasePoint.baseSection k ≫
        deRhamMap (schemePrestackMap p)) ≫ deRhamMap f)) (sheafClass P) = 1 →
      ∀ {b c : SheafClasses (Prestack.prod S (picardPrestack X).toPrestack)}, IsUnit b →
      (∀ o : Prestack.point k ⟶ O, pullbackClass (Prestack.prod.map v (𝟙 _)) b =
        pullbackClass (Prestack.prod.map (toPoint O ≫ o ≫ v) (𝟙 _)) b) →
      c * b = pullbackClass (Prestack.prod.map (𝟙 S) (picardPrestack X).toDeRham) (sheafClass P) →
      (∀ o : Prestack.point k ⟶ O, pullbackClass (Prestack.prod.map (Prestack.prod.lift
        (Prestack.prod.lift (Prestack.prod.fst J Z) (toPoint _ ≫ o)) (Prestack.prod.snd J Z) ≫ Ψ)
          (𝟙 _)) c = 1) →
      ∀ d : ℤ, pullbackClass (Prestack.prod.map Ψ (toPrestackMap (degreePieceι X d))) c = 1 := by
  let := jacobianGrpObj C p r
  intro _ n hdim P hP hPm v hP₁ b c hb hb' hc hc₀ d
  obtain ⟨o, ho⟩ := D.exists_point_reflects
  have := Comod.splitMonoCategory_monoidAlgebra.{u} k ℤ
  obtain ⟨_, _⟩ := fullyFaithful_pullback_toPoint hζ
  rw [← pullbackClass_map_left]
  refine eq_one_of_models hJ u₀ (isPerfectArtinStack_classifyingStack hζ) π (ho _) Ψ ?_ ?_
  · rw [pullbackClass_map_left, ← pullbackClass_map_id, hc₀ o, map_one]
  · rw [pullbackClass_map_left, ← pullbackClass_map_id]
    have hT : pullbackClass (Prestack.prod.map v (𝟙 _)) (sheafClass P) =
        sheafClass ((underlyingPullback (Prestack.prod.map v (𝟙 _))).app (op ⦋0⦌) P) :=
      pullbackClass_sheafClass _ _
    refine eq_one_of_const D u₀ hf hm hζ π C r hdim (hP.pullback (Prestack.prod.map v (𝟙 _)))
      (hPm.pullback v) ?_ (hb.map (pullbackClass (Prestack.prod.map v (𝟙 _)))) (fun o' => ?_) ?_
      (fun o' => ?_) d
    · rw [← hT, pullbackClass_lift_map, Category.id_comp, Category.comp_id]
      exact hP₁
    · rw [pullbackClass_pullbackClass, Prestack.prod.map_map, Category.comp_id, Category.assoc]
      exact hb' o'
    · rw [← hT, ← map_mul, hc, pullbackClass_map_left, pullbackClass_map_id]
    · have e := congrArg (pullbackClass (Prestack.prod.lift (toPoint (picardPrestack X).toPrestack ≫
        Prestack.prod.lift u₀ π) (𝟙 _))) (hc₀ o')
      rw [map_one, pullbackClass_lift_map] at e
      rw [pullbackClass_lift_map]
      refine Eq.trans (congrArg (fun h => pullbackClass h c) ?_) e
      simp [prod.comp_lift, comp_lift_comp, comp_toPoint_comp,
        Prestack.prod.lift_fst, Prestack.prod.lift_snd]

end SatakeTheory.RankOne.LanglandsSpectral.RK1

end
