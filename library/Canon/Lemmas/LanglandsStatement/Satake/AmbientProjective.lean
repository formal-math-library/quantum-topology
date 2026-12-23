import Canon.Lemmas.AlgebraicGeometry.Grassmannian.SubmoduleFunctor
import Canon.Lemmas.ClassicalLanglands.Convolution.Twisted.Surjective
import Canon.Lemmas.LanglandsStatement.Satake.DirectSumAmbient

/-!
# The lattice ambients are projective

A family of direct summands has a direct sum, a direct summand of one coordinate module. The direct
summands of one coordinate module are the points of a projective scheme.

## Main result

* `MainEquivalence.LatticeModel.isProjectiveOver_latticeAmbient`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Grassmannian LanglandsStatement

namespace MainEquivalence.LatticeModel

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)

/-- **The lattice ambient is projective** over the base. -/
theorem isProjectiveOver_latticeAmbient (N : ℕ) {K : Type u} [CommRing K]
    (q : ρ.latticeAmbient N K ⟶ Over.mk (𝟙 (Spec (CommRingCat.of K)))) : IsProjectiveOver q := by
  classical
  obtain ⟨Z, p, ⟨n, g, hg, hgp⟩, e, -, he⟩ := exists_projective_submoduleFunctor (k := K)
    (ι := (directSum ρ).Slots (0 : Fin 1) N) (p := 𝟙 (Spec (CommRingCat.of K)))
    (fun A _ _ _ L => Module.Projective A (_ ⧸ L)) (fun _ _ _ _ _ h => h)
    fun A _ _ _ L hL => ⟨⊥, fun B _ _ _ _ =>
      iff_of_true (projective_quotient_extendSubmodule L B) bot_le⟩
  let Y : Over (Spec (CommRingCat.of K)) := Over.mk (p ≫ 𝟙 _)
  have : IsProper p := IsProjectiveOver.isProper
    (f := (Over.homMk p rfl : Y ⟶ Over.mk (𝟙 (Spec (CommRingCat.of K))))) ⟨n, g, hg, hgp⟩
  have : IsProper Y.hom := inferInstanceAs (IsProper (p ≫ 𝟙 _))
  have x₀ (A : Type u) [CommRing A] [Algebra K A] :
      BasePoint (𝟙 (Spec (CommRingCat.of K))) A :=
    ⟨Spec.map (CommRingCat.ofHom (algebraMap K A)), Category.comp_id _⟩
  have hx (A : Type u) [CommRing A] [Algebra K A]
      (x y : BasePoint (𝟙 (Spec (CommRingCat.of K))) A) : x = y :=
    Subtype.ext ((Category.comp_id _).symm.trans (x.2.trans (y.2.symm.trans (Category.comp_id _))))
  let s (R : Type u) [CommRing R] [Algebra K R] (x : algebraPoint K R ⟶ ρ.latticeAmbient N K) :
      BasePoint (p ≫ 𝟙 (Spec (CommRingCat.of K))) R :=
    (e R).symm ⟨(x₀ R, sumSubmodule (directSumSlots ρ N (0 : Fin 1)) fun j =>
      (summandsEquiv ρ N x j).1), projective_quotient_sumSubmodule fun j => (summandsEquiv ρ N x j).2⟩
  have hs (R : Type u) [CommRing R] [Algebra K R] (x : algebraPoint K R ⟶ ρ.latticeAmbient N K) :
      (e R (s R x)).1.2 = sumSubmodule (directSumSlots ρ N (0 : Fin 1)) fun j =>
        (summandsEquiv ρ N x j).1 := by
    rw [Equiv.apply_symm_apply]
  obtain ⟨f, hf, -⟩ := exists_isClosedImmersion_of_points (X := ρ.latticeAmbient N K) (Y := Y)
    (fun R _ _ x => Over.homMk (s R x).1 (s R x).2)
    (fun R _ _ x y h => (summandsEquiv ρ N).injective <| funext fun j => Subtype.ext <|
      congrFun (sumSubmodule_injective ((hs R x).symm.trans ((congrArg (fun z => (e R z).1.2)
        (Subtype.ext (congrArg CommaMorphism.left h))).trans (hs R y)))) j)
    fun R S _ _ _ _ _ _ x => Over.OverMorphism.ext <| congrArg Subtype.val <|
      (e S).injective (a₂ := (s R x).map (IsScalarTower.toAlgHom K R S)) <|
        Subtype.ext <| Prod.ext (hx S _ _) <| by
          rw [hs, he, hs, extendSubmodule_sumSubmodule]
          exact congrArg _ (funext fun j => summandsEquiv_map x S j)
  refine ⟨n, f.left ≫ g, inferInstance, (Category.assoc _ _ _).trans ?_⟩
  refine (congrArg (f.left ≫ ·) (hgp.trans (Category.comp_id p).symm)).trans ?_
  exact (Over.w f).trans ((Over.w q).symm.trans (Category.comp_id _))

end MainEquivalence.LatticeModel

end
