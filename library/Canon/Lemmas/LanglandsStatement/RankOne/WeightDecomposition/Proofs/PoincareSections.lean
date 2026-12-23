import Canon.Lemmas.DerivedGeometry.CoherentSheavesIso
import Canon.Lemmas.LanglandsStatement.RankOne.DegreeWeight
import Canon.Lemmas.LanglandsStatement.RankOne.WeightDecomposition.Proofs.GeneratorOrder
import Canon.Lemmas.LanglandsStatement.RankOne.WeightDecomposition.Proofs.LineBundleSections

/-!
# A Poincaré bundle in degree `d ≠ 0` has no sections along the trivial local systems

On the trivial local systems, a classifying stack of `𝔾ₘ`, the value of a Poincaré bundle at a
line bundle of degree `d` is the `d`-th power of a generating line bundle.  For `d ≠ 0` it is not
trivial, so it receives no non-zero map from a sheaf pulled back from the point: the sheaves on
the trivial local systems see the component of degree zero alone in weight zero.

## Main results

* `LanglandsStatement.HasPoincareLaws.subsingleton_hom_familyValue_constantFamily`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open AlgebraicGeometry DerivedGeometry InfinityCat InfinityCat.Operators

noncomputable section

namespace LanglandsStatement

open ClassicalLanglands RankOne

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Z : Prestack k} {η : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj}
  {L : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌}
  {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  {P : (Prestack.QCoh (Prestack.prod (localSystems X Z) (picardPrestack X).deRham) :
    SSet.{u + 1}) _⦋0⦌}

/-- **No sections in degree `d ≠ 0`.**  The value of a Poincaré bundle on the trivial local
systems at a line bundle of degree `d ≠ 0` has no non-zero map from a sheaf pulled back from the
point. -/
theorem HasPoincareLaws.subsingleton_hom_familyValue_constantFamily
    (hP : HasPoincareLaws L a m P) (ha : HasPointValues a) (hm : HasTensorValues m)
    (hη : IsClassifyingStack k (AddMonoidAlgebra k ℤ) η)
    (hL : Prestack.IsGeneratingLineBundle Z L) {c : Z ⟶ localSystems X Z}
    (hc : ∀ {W : Prestack k} (g : W ⟶ Z) (x : W ⟶ schemeDeRham X),
      Prestack.prod.lift (g ≫ c) x ≫ (ObjectProperty.homMk (universalLocalSystem X Z) :
        Prestack.prod (localSystems X Z) (schemeDeRham X) ⟶ Z) = g)
    (F : (schemePrestack (Over.mk (𝟙 (Spec (CommRingCat.of k))))).toBasedCategory ⥤ᵇ
      (picardPrestack X).toBasedCategory)
    {M : (X ⊗ (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k))).left.Modules}
    (hM : M.IsInvertible)
    (hF : pointBundleClass (F.obj (groundObject k)) (F.w_obj _) = Scheme.LineClass.mk M hM) {d : ℤ}
    (hd : HasFibreDegree M d) (hd₀ : d ≠ 0)
    (s : (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) _⦋0⦌) :
    Subsingleton (hoObj ((Prestack.underlyingPullback (Prestack.toPoint Z)).app (op ⦋0⦌) s) ⟶
      hoObj (familyValue c P (constantMap Z F))) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have hZ : IsSymmetricMonoidal (Prestack.qcohProj Z) :=
    Prestack.isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) Z
  let CZ : SymmetricMonoidalInfinityCategory.{u + 1} :=
    ⟨(Prestack.QCohTensor Z : SSet.{u + 1}), Prestack.qcohProj Z, hZ⟩
  have hl : Prestack.IsLineBundle
      (Prestack.prod (localSystems X Z) (picardPrestack X).deRham) P := hP.1
  obtain ⟨q, hq, e⟩ := hP.exists_units_familyClass_constantFamily ha hm hZ hc (𝟙 Z) F hM hF hd
  rw [Category.id_comp] at e
  refine subsingleton_hom_pullback_toPoint_of_isLineBundle hη
    (hl.pullback (Prestack.prod.lift c (constantMap Z F))) (fun ⟨i⟩ => hd₀ ?_) s
  refine eq_zero_of_toSkeleton_zpow_eq_one hη hZ hL (g := q) ?_ (e.symm.trans ?_)
  · refine hq.trans (congrArg (fun M => toSkeleton (underlyingColour (C := CZ) M)) ?_)
    exact congrArg (fun φ => φ.app (op ⦋0⦌) L) (Prestack.underlyingPullback_refl Z)
  · refine (toSkeleton_eq_toSkeleton_iff.2 ⟨(underlyingToColours CZ).mapIso i⟩).trans ?_
    exact Quotient.sound (nonempty_iso_unit_of_isTensorOf (C := CZ)
      (BasePoint.isTensorOf_structureSheaf Z ![] fun i => i.elim0)
      (underlyingColour (C := CZ) (Prestack.structureSheaf Z)).2)

end LanglandsStatement

end
