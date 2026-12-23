import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.DeloopedModules
import Mathlib.AlgebraicTopology.MooreComplex
import Mathlib.Algebra.Homology.Single

/-!
# The delooping of a constant module

The delooping of the normalised chains of a constant simplicial module is the module in degree
one, naturally.

## Main definitions

* `LanglandsSpectral.deloopedConstIso`.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite DerivedGeometry

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] {K : CommAlgCat.{u} k}

/-- The normalised chains of a constant module vanish above degree zero. -/
theorem isZero_normalisedMoore_const (V : ModuleCat.{u} K) (n : ℕ) :
    IsZero (((AlgebraicTopology.normalizedMooreComplex (ModuleCat.{u} K)).obj
      ((Functor.const _).obj V)).X (n + 1)) := by
  let X : SimplicialObject (ModuleCat.{u} K) := (Functor.const _).obj V
  let S := AlgebraicTopology.NormalizedMooreComplex.objX X (n + 1)
  have h : S.arrow = 0 := by
    have h2 : S.arrow ≫ X.δ (0 : Fin (n + 1)).succ = 0 := by
      change (Finset.univ.inf fun j : Fin (n + 1) => kernelSubobject (X.δ j.succ)).arrow ≫ _ = 0
      rw [← Subobject.factorThru_arrow _ _ (Subobject.finset_inf_arrow_factors Finset.univ
        (fun j : Fin (n + 1) => kernelSubobject (X.δ j.succ)) 0 (Finset.mem_univ _)),
        Category.assoc, kernelSubobject_arrow_comp, comp_zero]
    exact (Category.comp_id _).symm.trans h2
  exact @IsZero.of_mono_eq_zero _ _ _ _ _ S.arrow (Subobject.arrow_mono S) h

variable (K) in
/-- The constant modules, delooped. -/
abbrev deloopedConst : ModuleCat.{u} K ⥤ ChainComplex (ModuleCat.{u} K) ℕ :=
  Functor.const SimplexCategoryᵒᵖ ⋙ normalisedChains K ⋙ deloopedChains

/-- The terms of a delooped constant module vanish outside degree one. -/
theorem isZero_deloopedConst (V : ModuleCat.{u} K) (n : ℕ) (hn : n ≠ 1) :
    IsZero (((deloopedConst K).obj V).X n) := by
  rcases n with _ | _ | n
  · have h := fun x : ((deloopedConst K).obj V).X 0 =>
      lowCycles_normalisedChains ((Functor.const _).obj V) x
    have : Subsingleton (((deloopedConst K).obj V).X 0) :=
      ⟨fun x y => (h x).trans (h y).symm⟩
    exact ModuleCat.isZero_of_subsingleton _
  · exact absurd rfl hn
  · exact (isZero_normalisedMoore_const V n).of_iso (chainsIso _ (n + 1))

/-- A delooped constant module in degree one. -/
def deloopedConstOne (V : ModuleCat.{u} K) : ((deloopedConst K).obj V).X 1 ≅ V :=
  chainsIso ((Functor.const _).obj V) 0 ≪≫
    Subobject.underlyingIso (𝟙 V)

/-- The map from a delooped constant module to the module in degree one. -/
def deloopedConstHom : deloopedConst K ⟶
    HomologicalComplex.single (ModuleCat.{u} K) (ComplexShape.down ℕ) 1 where
  app V := HomologicalComplex.mkHomToSingle (deloopedConstOne V).hom fun i hi =>
    (isZero_deloopedConst V i (by simp at hi; omega)).eq_of_src _ _
  naturality {V W} f := by
    refine HomologicalComplex.to_single_hom_ext ?_
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
      HomologicalComplex.mkHomToSingle_f, HomologicalComplex.mkHomToSingle_f,
      HomologicalComplex.single_map_f_self]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ?_).trans (Category.assoc _ _ _))
    have h : (chainsIso ((Functor.const _).obj V) 0).inv ≫
        ((normalisedChains K).map ((Functor.const _).map f)).f ((0 : ℕ) : ℤ) =
          ((AlgebraicTopology.normalizedMooreComplex (ModuleCat.{u} K)).map
            ((Functor.const _).map f)).f 0 ≫ (chainsIso ((Functor.const _).obj W) 0).inv := by
      refine (congrArg ((chainsIso _ 0).inv ≫ ·)
        (HomologicalComplex.extendMap_f _ natDegrees rfl)).trans ?_
      exact Iso.inv_hom_id_assoc _ _
    refine (cancel_epi (chainsIso ((Functor.const SimplexCategoryᵒᵖ).obj V) 0).inv).1 ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (deloopedConstOne W).hom) h).trans ?_)
    let M := fun U : ModuleCat.{u} K => (Functor.const SimplexCategoryᵒᵖ).obj U
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.inv_hom_id_assoc
      (chainsIso (M W) 0) (Subobject.underlyingIso (𝟙 W)).hom)).trans ?_)
    refine Eq.trans ?_ ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans
      (Iso.inv_hom_id_assoc (chainsIso (M V) 0) _)).symm
    rw [Subobject.underlyingIso_top_hom, Subobject.underlyingIso_top_hom]
    exact Subobject.factorThru_arrow (⊤ : Subobject W) _ (Subobject.top_factors _)

instance isIso_deloopedConstHom_app (V : ModuleCat.{u} K) : IsIso (deloopedConstHom.app V) := by
  have : ∀ n, IsIso ((deloopedConstHom.app V).f n) := fun n => by
    by_cases hn : n = 1
    · subst hn
      rw [deloopedConstHom, HomologicalComplex.mkHomToSingle_f]
      infer_instance
    · exact ⟨0, (isZero_deloopedConst V n hn).eq_of_src _ _,
        (HomologicalComplex.isZero_single_obj_X _ _ _ _ hn).eq_of_src _ _⟩
  exact HomologicalComplex.Hom.isIso_of_components _

variable (K) in
/-- **The delooping of a constant module is the module in degree one.** -/
def deloopedConstIso : Functor.const SimplexCategoryᵒᵖ ⋙ normalisedChains K ⋙ deloopedModules K ≅
    suspendedModules K :=
  have := NatIso.isIso_of_isIso_app (deloopedConstHom (K := K))
  Functor.isoWhiskerRight (asIso (deloopedConstHom (K := K)))
    (CategoryTheory.Abelian.DoldKan.equivalence (A := ModuleCat.{u} K)).inverse

end LanglandsSpectral

end
