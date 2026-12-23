import Canon.Lemmas.LanglandsSatake.Exact.TwistedCharts
import Canon.Lemmas.LanglandsSatake.Fibre.PairInvariance

/-!
# Invariance of an external product on graphs and lattices

The jets of the group act on the right on the graphs. Moving the graph `Γ` of a pair `(Γ, V)` by a
jet `j` and acting on `V` is acting with `Γ` on `j V`. So an external product `L ⊠ B`, for modules
`L` on the graphs and `B` on the lattices that are invariant under the jets, has one inverse image
along `(Γ, j, V) ↦ (Γ j, V)` and along `(Γ, j, V) ↦ (Γ, j V)`.

## Main results

* `LanglandsSatake.map_rightJetAction_graphAct`: the two ways of acting agree.
* `LanglandsSatake.isInvariantAlong_externalProduct_shear`: the invariance of an external product.
* `LanglandsSatake.nonempty_transferPullback_shearHom_iso`: an invariant module on the lattices
  moved by the jets of a point.
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace DerivedGeometry DerivedCategory
  ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement
open AlgebraicGeometry (LoopGroup ArcGroup JetAlgebra)

namespace LanglandsSatake

attribute [local instance] zariskiTopologyPoints

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  (a b : ℕ)

/-- Moving a graph by a jet and acting on a lattice is acting on the lattice moved by the jet. -/
theorem map_rightJetAction_graphAct :
    prod.map (rightJetAction ρ a b) (𝟙 (ρ.latticeAmbient a k)) ≫ graphAct ρ a b =
      shearHom (prod.snd : graphAmbient ρ a b ⨯ affineJetScheme k H (2 * a) ⟶ _)
          (fun j => ρ.jetMatrix j a) (fun j => ρ.jetMatrix_rightInverse j a) ≫
        prod.map prod.fst (𝟙 _) ≫ graphAct ρ a b := by
  have h : prod.map (rightJetAction ρ a b) (𝟙 (ρ.latticeAmbient a k)) =
      prod.map (prod.map (𝟙 _) (jetGraph ρ a)) (𝟙 _) ≫
        prod.map (graphComp ρ a a b) (𝟙 (ρ.latticeAmbient a k)) := by
    rw [prod.map_map, Category.comp_id, rightJetAction]
  rw [h, Category.assoc, graphComp_act]
  simp only [← Category.assoc]
  refine congrArg (· ≫ graphAct ρ a b) (Limits.prod.hom_ext ?_ ?_)
  · simp [Limits.prod.associator_hom, prod.lift_fst, prod.map_fst, prod.map_fst_assoc,
      shearHom_jet_fst_assoc]
  · simp [Limits.prod.associator_hom, prod.lift_snd, prod.map_snd, shearHom_jet_snd]

variable [CharZero k]

section General

variable {W X Y : Over (Spec (CommRingCat.of k))} [Smooth W.hom] [Smooth X.hom] [Smooth Y.hom]

/-- An external product is invariant along a map of the first factor and a map over it if the
factors are. -/
theorem isInvariantAlong_externalProduct_shear (a f : W ⟶ X) (g : W ⨯ Y ⟶ X ⨯ Y)
    (hg : g ≫ prod.fst = prod.fst ≫ f) {L : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {B : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    (hLB : isQuasicoherentDModule _ (((externalProduct X Y).obj L).obj B))
    (hL : Nonempty (transferPullback f L ≅ transferPullback a L))
    (hB : Nonempty (transferPullback (g ≫ prod.snd) B ≅
      transferPullback (prod.snd : W ⨯ Y ⟶ Y) B)) :
    IsInvariantAlong (prod.map a (𝟙 Y)) g (((externalProduct X Y).obj L).obj B) := by
  have := smooth_prod_hom ‹Smooth W.hom› ‹Smooth Y.hom›
  have := smooth_prod_hom ‹Smooth X.hom› ‹Smooth Y.hom›
  obtain ⟨e⟩ := hL
  obtain ⟨e'⟩ := hB
  refine isInvariantAlong_of_nonempty_iso _ _ hLB
    (nonempty_transferPullback_externalProduct_iso_of_components _ _ ⟨?_⟩ ⟨?_⟩)
  · exact (transferPullbackCongr (prod.map_fst a (𝟙 Y))).app L ≪≫
      ((transferPullbackCompIso (prod.fst : W ⨯ Y ⟶ W) a).app L).symm ≪≫
      (transferBimodule (prod.fst : W ⨯ Y ⟶ W)).sheafTensorOnSheaves.mapIso e.symm ≪≫
      (transferPullbackCompIso (prod.fst : W ⨯ Y ⟶ W) f).app L ≪≫
      (transferPullbackCongr hg.symm).app L
  · exact (transferPullbackCongr ((prod.map_snd a (𝟙 Y)).trans (Category.comp_id _))).app B ≪≫
      e'.symm

end General

variable {a} [Algebra.Smooth k (JetAlgebra k H (2 * a))]

/-- An invariant module on lattices has one inverse image along the lattices moved by the jets of a
point and the lattices. -/
theorem nonempty_transferPullback_shearHom_iso {Z : Over (Spec (CommRingCat.of k))} [Smooth Z.hom]
    (j₀ : Z ⟶ affineJetScheme k H (2 * a))
    {B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient a k))}
    (hB : isQuasicoherentDModule _ B)
    (hinv : IsInvariantAlong (ρ.ambientAction a)
      (ρ.ambientProjection a (JetAlgebra k H (2 * a))) B) :
    Nonempty (transferPullback (shearHom j₀ (fun j => ρ.jetMatrix j a)
        (fun j => ρ.jetMatrix_rightInverse j a) ≫ prod.snd) B ≅
      transferPullback (prod.snd : Z ⨯ ρ.latticeAmbient a k ⟶ _) B) := by
  have := smooth_prod_hom ‹Smooth Z.hom› (ρ.smooth_latticeAmbient a k)
  have := (smoothSeparated_familySource ρ (JetAlgebra k H (2 * a)) a).1
  let ψ : Z ⨯ ρ.latticeAmbient a k ⟶ baseOver k (JetAlgebra k H (2 * a)) ⨯ ρ.latticeAmbient a k :=
    prod.map j₀ (𝟙 _)
  have h₁ : shearHom j₀ (fun j => ρ.jetMatrix j a) (fun j => ρ.jetMatrix_rightInverse j a) ≫
      prod.snd = (ψ ≫ (familyProductIso ρ a (JetAlgebra k H (2 * a))).inv) ≫ ρ.ambientAction a := by
    rw [shearHom_jet_snd, Category.assoc]
    refine Eq.trans (Eq.trans (congrArg (· ≫ graphAct ρ a a) ?_) (Category.assoc ψ
      (prod.map (jetGraph ρ a) (𝟙 _)) (graphAct ρ a a))) (congrArg (ψ ≫ ·) (jetActMap_hom ρ))
    refine Eq.trans ?_ (prod.map_map j₀ (𝟙 _) (jetGraph ρ a) (𝟙 _)).symm
    exact Limits.prod.hom_ext ((prod.lift_fst _ _).trans (prod.map_fst _ _).symm)
      ((prod.lift_snd _ _).trans ((prod.map_snd _ _).trans (by simp)).symm)
  have h₂ : (ψ ≫ (familyProductIso ρ a (JetAlgebra k H (2 * a))).inv) ≫
      ρ.ambientProjection a (JetAlgebra k H (2 * a)) = prod.snd := by
    rw [Category.assoc, familyProductIso_inv_projection]
    exact (prod.map_snd _ _).trans (Category.comp_id _)
  obtain ⟨e⟩ := nonempty_transferPullback_comp_iso_of_isInvariantAlong
    (ψ ≫ (familyProductIso ρ a (JetAlgebra k H (2 * a))).inv) _ _ hB hinv
  exact ⟨(transferPullbackCongr h₁).app B ≪≫ e ≪≫ (transferPullbackCongr h₂).app B⟩

end LanglandsSatake
end
