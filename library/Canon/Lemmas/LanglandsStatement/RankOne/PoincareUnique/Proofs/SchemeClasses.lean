import Canon.ClassicalLanglands.Picard.Maps
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ToPrestack
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Connective
import Canon.Lemmas.DerivedGeometry.CoherentSheavesIso
import Canon.Lemmas.DerivedGeometry.IndCoherent.CoherentRetract
import Canon.Lemmas.DerivedGeometry.SchemeStacks.Existence
import Canon.Lemmas.LanglandsSpectral.RK1.Laumon.Proofs.SchemeStackClasses
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.Proofs.LocalClasses

/-!
# Line bundles on the prestack of a scheme

The points of a scheme over ordinary algebras have a left Kan extension to animated algebras. It
maps to the stack of the scheme, and derived stacks do not see the difference. So the classes of
line bundles on it are those of the invertible sheaves on the scheme, naturally in the scheme.

## Main results

* `DerivedGeometry.Prestack.isConnectiveSheaf_of_pullback`: connectivity descends;
* `LanglandsSpectral.RankOne.exists_lineClasses_toPrestack`: the classes of line bundles.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

namespace Prestack

variable [Algebra ℚ k] {Y W : Prestack k}

/-- **A sheaf on a derived stack is connective** if its pullback to a prestack is, when the
universal map to the stack factors through the prestack. -/
theorem isConnectiveSheaf_of_pullback {T : Over (animatedAlgebras k)} {η : T ⟶ Y.obj}
    (hη : IsUniversalMapTo IsDerivedStack η) {ν : T ⟶ W.obj} {μ : W ⟶ Y} (h : ν ≫ μ.hom = η)
    {N : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (hN : IsConnectiveSheaf W ((underlyingPullback μ).app _ N)) : IsConnectiveSheaf Y N := by
  have hT := SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k
  refine mem_connectiveSheaves_of_isUniversalMapTo hT hη fun t w ⟨i⟩ => ?_
  obtain ⟨w', ⟨j⟩⟩ := exists_lift_dgPoint hT (ν.left.app _ t)
  have hc : IsConnectiveValue N ((dgPointsMap μ).app _ w') := by
    rw [IsConnectiveValue, ← valueTuple_pullback]
    exact hN w'
  obtain rfl : ν ≫ μ.hom = η := h
  obtain ⟨e, -⟩ := exists_dgPointsEdge_of_hom hT (w := (dgPointsMap μ).app _ w') (w' := w)
    (((hoFunctor.map (Hom.points μ)).toFunctor.mapIso j).hom ≫ i.inv)
  exact hc.of_edge e

end Prestack

end DerivedGeometry

namespace LanglandsSpectral.RankOne

attribute [local instance] DivisionRing.toRatAlgebra

open ClassicalLanglands (schemePrestack)
open ClassicalPrestack (ofFunctorMap toPrestackMap)

/-- **Classes of line bundles on the prestack of a scheme** are the line classes of the scheme,
naturally. -/
theorem exists_lineClasses_toPrestack (k : Type u) [Field k] [CharZero k] :
    ∃ e : ∀ V : (qcsSchemes k).FullSubcategory,
        V.obj.left.LineClass →* SheafClasses (schemePrestack V.obj).toPrestack,
      (∀ V, Function.Injective (e V)) ∧
      (∀ (V : (qcsSchemes k).FullSubcategory)
        (M : (QCoh (schemePrestack V.obj).toPrestack : SSet.{u + 1}) _⦋0⦌),
        IsLineBundle (schemePrestack V.obj).toPrestack M →
          ∃ a : V.obj.left.LineClass, e V a = sheafClass M) ∧
      ∀ (V V' : (qcsSchemes k).FullSubcategory) (f : V' ⟶ V) (a : V.obj.left.LineClass),
        e V' (Scheme.LineClass.along f.hom a) =
          pullbackClass (toPrestackMap (Y := schemePrestack V'.obj)
            (W := schemePrestack V.obj)
            (ofFunctorMap ((Scheme.schemePoints (CommRingCat.of k)).map f.hom))) (e V a) := by
  have := quasicategory_dgAlgebra k
  have hM := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨D⟩ := DiscreteHomotopy.nonempty (k := k)
  obtain ⟨F, θ, hθ⟩ : ∃ (F : Over (Spec (CommRingCat.of k)) ⥤ Prestack k)
      (θ : schemeOrdinaryPoints k ⟶ F ⋙ ObjectProperty.ι _),
      ∀ X, IsUniversalMapTo IsDerivedStack (θ.app X) :=
    exists_schemeStacks k (𝟭 (Over (Spec (CommRingCat.of k))))
  obtain ⟨E', L, q, h, u, Φ, ⟨hΦ, hn, huc⟩, -⟩ := exists_schemeStackEquivalences_single hM F θ hθ D
  obtain ⟨ψ, hψ, hψs, hψn, -⟩ := exists_lineClasses_schemeStack hM F θ hθ h hΦ hn huc
  choose μ hμ using fun V : (qcsSchemes k).FullSubcategory =>
    (schemePrestack V.obj).exists_toPrestackUnit_comp_eq (U := F.obj V.obj) (θ.app V.obj)
  have hb (V : (qcsSchemes k).FullSubcategory) : Function.Bijective (pullbackClass (μ V)) :=
    bijective_pullbackClass_of_isLocalAlong fun W hW => IsLocalAlong.of_comp_left
      (ClassicalPrestack.isLocalAlong_toPrestackUnit _ hW.1) (hμ V ▸ (hθ V.obj).2.2 W hW.1 hW)
  have hc (V : (qcsSchemes k).FullSubcategory) {N : (QCoh (F.obj V.obj) : SSet.{u + 1}) _⦋0⦌}
      {M : (QCoh (schemePrestack V.obj).toPrestack : SSet.{u + 1}) _⦋0⦌}
      (hM : IsConnectiveSheaf (schemePrestack V.obj).toPrestack M)
      (h : pullbackClass (μ V) (sheafClass N) = sheafClass M) :
      IsConnectiveSheaf (F.obj V.obj) N := by
    rw [pullbackClass_sheafClass, sheafClass_eq_iff] at h
    exact isConnectiveSheaf_of_pullback (hθ V.obj) (hμ V) (mem_connectiveSheaves_of_iso h.some hM)
  refine ⟨fun V => (pullbackClass (μ V)).comp (ψ V), fun V => (hb V).1.comp (hψ V),
    fun V M hM => ?_, fun V V' f a => ?_⟩
  · obtain ⟨hMc, M', hMc', hMM'⟩ := isLineBundle_iff_sheafClass.1 hM
    obtain ⟨c, hcM⟩ := (hb V).2 (sheafClass M)
    obtain ⟨c', hcM'⟩ := (hb V).2 (sheafClass M')
    obtain ⟨N, rfl⟩ := exists_sheafClass_eq c
    obtain ⟨N', rfl⟩ := exists_sheafClass_eq c'
    obtain ⟨a, ha⟩ := hψs V N (isLineBundle_iff_sheafClass.2 ⟨hc V hMc hcM, N', hc V hMc' hcM',
      (hb V).1 (by rw [map_mul, hcM, hcM', hMM', map_one])⟩)
    exact ⟨a, (congrArg (pullbackClass (μ V)) ha).trans hcM⟩
  · let G := ofFunctorMap ((Scheme.schemePoints (CommRingCat.of k)).map f.hom)
    have e : (schemePrestack V'.obj).toPrestackUnit ≫ (μ V' ≫ F.map f.hom).hom =
        (schemePrestack V'.obj).toPrestackUnit ≫ (toPrestackMap G ≫ μ V).hom := by
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (F.map f.hom).hom) (hμ V')).trans
        ((θ.naturality f.hom).symm.trans ?_))
      refine Eq.trans (congrArg (_ ≫ ·) (hμ V).symm) ?_
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (μ V).hom)
        (ClassicalPrestack.toPrestackUnit_naturality G).symm).trans (Category.assoc _ _ _))
    have : InnerFibration (F.obj V.obj).obj.hom := (F.obj V.obj).property.innerFibration
    have h := (ClassicalPrestack.isLocalAlong_toPrestackUnit (schemePrestack V'.obj)
      (F.obj V.obj).property).areNaturallyEquivalentOver (F.obj V.obj).property
      (f := (μ V' ≫ F.map f.hom).hom) (f' := (toPrestackMap G ≫ μ V).hom)
      (e ▸ CatTransfer.areNaturallyEquivalentOver_rfl _)
    refine (congrArg (pullbackClass (μ V')) (hψn V V' f a)).trans ?_
    refine (pullbackClass_pullbackClass _ _ _).trans (Eq.trans ?_
      (pullbackClass_pullbackClass _ _ _).symm)
    exact DFunLike.congr_fun (pullbackClass_eq_of_areNaturallyEquivalentOver h) _

end LanglandsSpectral.RankOne

end
