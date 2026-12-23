import Canon.Lemmas.DerivedGeometry.LineBundleInvariance
import Canon.Lemmas.DerivedGeometry.SchemeStacks.Proofs.Product
import Canon.Lemmas.LanglandsStatement.RankOne.BundleStack.Proofs.FieldCover
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.Proofs.SchemeClasses

/-!
# Line bundles after an extension of the ground field

A sheaf is connective if its pullback to the product with a prestack `U` is, when `U` has a point
over an algebra that is faithfully flat over the ground ring.  So let derived stacks be local along
`f × G` for a derived stack `G` with a point over an extension of the ground field.  Then not only
classes of sheaves descend along `f`, but also line bundles.

## Main results

* `DerivedGeometry.Prestack.isConnectiveSheaf_of_prodFst`: connectivity descends.
* `LanglandsSpectral.RankOne.exists_isLineBundle_of_prod_spec`: line bundles descend.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
open InfinityCat DerivedGeometry DerivedGeometry.Frame DerivedGeometry.Prestack
open LanglandsSpectral.LineBundleMaps ClassicalLanglands
open CommDGAlgCat (IsFaithfullyFlatMap tensorRight tensorLeft)

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {D U : Prestack k} {R : (semifreeAlgebras k).Obj}

omit [Algebra ℚ k] in
/-- A dg point of `D` comes from the product with `U` if `U` has a point over its algebra. -/
theorem exists_dgPointsMap_prodFst_eq {w : (dgPoints D : SSet.{u + 1}) _⦋0⦌}
    (h : D.proj.app _ ((dgPoints.point D).app _ w) ∈ imageVertices U.proj) :
    ∃ z, (dgPointsMap (prod.fst D U)).app _ z = w := by
  obtain ⟨v, hv⟩ := h
  obtain ⟨x, hx, -⟩ := Types.exists_of_isPullback ((IsPullback.of_hasPullback D.proj U.proj).map
    ((CategoryTheory.evaluation _ _).obj (op ⦋0⦌))) _ v hv.symm
  obtain ⟨z, -, hz⟩ := Types.exists_of_isPullback ((isPullback_dgPointsMap (prod.fst D U)).map
    ((CategoryTheory.evaluation _ _).obj (op ⦋0⦌))) x w hx
  exact ⟨z, hz⟩

/-- **A sheaf is connective if its pullback to a product is**, when the other factor has a point
over a faithfully flat algebra. -/
theorem isConnectiveSheaf_of_prodFst (η : groundAlgebra k ⟶ R.1) (hη : IsFaithfullyFlatMap η)
    (hR : (toAnimated k).app _ (algebraVertex R) ∈ imageVertices U.proj)
    {N : (QCoh D : SSet.{u + 1}) _⦋0⦌}
    (hN : IsConnectiveSheaf (prod D U) ((underlyingPullback (prod.fst D U)).app _ N)) :
    IsConnectiveSheaf D N := by
  intro w
  obtain ⟨Q, M, hQ, hM, he⟩ := exists_forall_baseChange N w
  let P : (semifreeAlgebras k).Obj := ⟨_, isSemifree_tensor R.2 Q.2⟩
  let φ : Q.1 ⟶ P.1 := tensorRight R.1 Q.1
  have hφ : IsFaithfullyFlatMap φ := isFaithfullyFlatMap_tensorRight η hη Q.2
  have hl : SSet.leftFibrations (dgPoints.algebra D) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) (isPullback_dgPoints D) D.2
  obtain ⟨e, he₁, he₂⟩ := hl.exists_lift_edge w (algebraEdge (S := P) φ).edge
    ((algebraEdge (S := P) φ).src_eq.trans hQ.symm)
  obtain ⟨S, ψ, hψ, hiff⟩ := he (.mk e he₁ rfl)
  have hS := he₂.symm.trans hψ
  obtain rfl : P = S := eq_of_algebraVertex_eq
    ((algebraEdge (S := P) φ).tgt_eq.symm.trans ((congrArg _ hS).trans (algebraEdge ψ).tgt_eq))
  obtain rfl := eq_of_algebraEdge_eq hS
  have hw' : (dgPoints.algebra D).app _ ((dgPoints D : SSet.{u + 1}).δ 0 e) = algebraVertex P :=
    (δ_naturality_apply _ _ _).trans ((congrArg _ he₂).trans (algebraEdge (S := P) φ).tgt_eq)
  obtain ⟨z, hz⟩ := exists_dgPointsMap_prodFst_eq (imageVertices_of_edge U.property
    (((algebraEdge (S := P) (tensorLeft R.1 Q.1)).map (toAnimated k)).ofEq rfl
      ((ConcreteCategory.congr_hom (NatTrans.congr_app (isPullback_dgPoints D).w (op ⦋0⦌)) _).trans
        (congrArg ((toAnimated k).app _) hw')).symm) hR)
  refine hM.2 fun n hn => SemifreeModule.homologyVanishes_of_baseChange (fun _ : Unit => φ)
    (fun _ => ⟨hφ.1.flat, hφ.2⟩) (fun p => ⟨(), ?_⟩) M fun _ => hiff.1 ?_ n hn
  · exact (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.1
      (faithfullyFlat_zeroHomologyMap φ hφ.1)).2 p
  · rw [IsConnectiveValue, ← hz, ← valueTuple_pullback]
    exact hN z

end DerivedGeometry.Prestack

namespace LanglandsSpectral.RankOne

variable {k : Type u} [Field k] [CharZero k]

attribute [local instance] DivisionRing.toRatAlgebra

/-- **Line bundles descend along `f`** if all derived stacks are local along `f × G` for a derived
stack `G` to which the spectrum of an extension of the ground field maps. -/
theorem exists_isLineBundle_of_prod_spec {K : Type u} [Field K] [Algebra k K] {Y Y' G : Prestack k}
    (γ : (schemePrestack (Picard.specOver k K)).toPrestack ⟶ G) (hG : IsDerivedStack G.obj)
    (f : Y ⟶ Y')
    (h : ∀ E : Over (animatedAlgebras k), IsDerivedStack E → IsLocalAlong (prod.map f (𝟙 G)).hom E)
    {M : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (hM : IsLineBundle Y M) :
    ∃ N, IsLineBundle Y' N ∧ pullbackClass f (sheafClass N) = sheafClass M := by
  obtain ⟨D₀, ν₀, hν⟩ := exists_isUniversalMapTo_isDerivedStack Y'.obj
  let D : Prestack k := ⟨D₀, hν.1⟩
  let ν : Y' ⟶ D := ObjectProperty.homMk ν₀
  let g := f ≫ ν
  have e : prod.map f (𝟙 G) ≫ prod.map ν (𝟙 G) = prod.map g (𝟙 G) := by
    refine Prestack.prod.hom_ext ?_ ?_
    · rw [Category.assoc, Prestack.prod.map_fst, Prestack.prod.map_fst, ← Category.assoc,
        Prestack.prod.map_fst, Category.assoc]
    · rw [Category.assoc, Prestack.prod.map_snd, Prestack.prod.map_snd, ← Category.assoc,
        Prestack.prod.map_snd, Category.comp_id, Category.comp_id]
  have hg (E : Over (animatedAlgebras k)) (hE : IsDerivedStack E) :
      IsLocalAlong (prod.map g (𝟙 G)).hom E := by
    rw [← e]
    exact (h E hE).comp (isLocalAlong_map_id G (f := ν) (fun V hV => hν.2.2 V hV.1 hV) hE)
  have hb := bijective_pullbackClass_of_prod_spec γ hg
  have hu : IsUniversalMapTo IsDerivedStack (prod.map g (𝟙 G)).hom :=
    ⟨(prod D G).property, isDerivedStack_prod hν.2.1 hG, fun V _ hV => hg V hV⟩
  have hc {M : (QCoh Y : SSet.{u + 1}) _⦋0⦌} {N : (QCoh D : SSet.{u + 1}) _⦋0⦌}
      (hM : IsConnectiveSheaf Y M) (h : pullbackClass g (sheafClass N) = sheafClass M) :
      IsConnectiveSheaf D N := by
    let v : (schemePrestack (Picard.specOver k K)).obj := ⟨CommAlgCat.of k K, 𝟙 _⟩
    have : Nontrivial ((schemePrestack (Picard.specOver k K)).p.obj v) :=
      inferInstanceAs (Nontrivial K)
    refine isConnectiveSheaf_of_prodFst (groundMap _ _ Function.bijective_id)
      (isFaithfullyFlatMap_resolvedObj _ _) (toAnimated_resolvedObj_mem_imageVertices v γ)
      (isConnectiveSheaf_of_pullback hu (Category.id_comp _) ?_)
    have e : sheafClass ((underlyingPullback (prod.map g (𝟙 G))).app _
        ((underlyingPullback (prod.fst D G)).app _ N)) =
          sheafClass ((underlyingPullback (prod.fst Y G)).app _ M) := by
      rw [← pullbackClass_sheafClass, ← pullbackClass_sheafClass, ← pullbackClass_sheafClass, ← h,
        pullbackClass_pullbackClass, pullbackClass_pullbackClass, Prestack.prod.map_fst]
    refine mem_connectiveSheaves_of_iso (sheafClass_eq_iff.1 e).some fun w => ?_
    rw [valueTuple_pullback]
    exact hM _
  obtain ⟨hMc, M', hMc', hMM'⟩ := isLineBundle_iff_sheafClass.1 hM
  obtain ⟨c, hcM⟩ := hb.2 (sheafClass M)
  obtain ⟨c', hcM'⟩ := hb.2 (sheafClass M')
  obtain ⟨N, rfl⟩ := exists_sheafClass_eq c
  obtain ⟨N', rfl⟩ := exists_sheafClass_eq c'
  have hN : IsLineBundle D N := isLineBundle_iff_sheafClass.2 ⟨hc hMc hcM, N', hc hMc' hcM',
    hb.1 (by rw [map_mul, hcM, hcM', hMM', map_one])⟩
  exact ⟨_, hN.pullback ν, by
    rw [← pullbackClass_sheafClass, pullbackClass_pullbackClass]
    exact hcM⟩

end LanglandsSpectral.RankOne

end
