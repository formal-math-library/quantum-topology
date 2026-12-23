import Canon.Lemmas.KhovanovStudies.WebsterNegativeCrossing.CornerModules
import Mathlib.CategoryTheory.Localization.Predicate

/-!
# The derived tensor product with the bimodule of a full corner

For two blocks with such a bimodule the termwise tensor product is an equivalence of the complexes
of `C↑` that keeps quasi-isomorphisms in both directions, so the derived tensor product is an
equivalence of the derived categories.

## Main results

* `KhovanovStudies.WebsterNegativeCrossing.CornerData.exists_equivalence`: that statement.
-/

universe u v

open CategoryTheory MulOpposite

namespace KhovanovStudies.WebsterNegativeCrossing

open FoamCat.Webster KLR KLR.CupCap QuantumGroup

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)]
  {l l' : ℕ} {ls : Fin l → I → ℕ} {ls' : Fin l' → I → ℕ} {ν ν' : Multiset I}
  {P : RightGradedModuleCat.GradedBimodule (grading C Q D ls ν) (grading C Q D ls' ν') ℤ}
  (c : CornerData (TensorProductAlgebra.flipHom Q ls' (ν := ν')) P)

namespace CornerData

/-- The functor `N ↦ e N` between the categories of the two blocks. -/
noncomputable def modRestriction : Mod C Q D ls' ν' ⥤ Mod C Q D ls ν :=
  c.finiteRestriction

instance modRestriction_additive : c.modRestriction.Additive :=
  c.finiteRestriction_additive

/-- The inclusion of `e N`, as vector spaces. -/
noncomputable def inclusion :
    c.modRestriction ⋙ toVector C Q D ls ⟶ toVector C Q D ls' where
  app N := ModuleCat.ofHom
    (X := ((toVector C Q D ls).obj (c.modRestriction.obj N) : Type _))
    (Y := ((toVector C Q D ls').obj N : Type _))
    (c.valLinear N.obj)
  naturality _ _ _ := rfl

/-- The projection to `e N`, as vector spaces. -/
noncomputable def projection :
    toVector C Q D ls' ⟶ c.modRestriction ⋙ toVector C Q D ls where
  app N := ModuleCat.ofHom
    (X := ((toVector C Q D ls').obj N : Type _))
    (Y := ((toVector C Q D ls).obj (c.modRestriction.obj N) : Type _))
    (c.projLinear N.obj)
  naturality N N' f := by
    ext x
    exact c.val_injective N'.obj (map_smul f.hom.1 c.e (ofVector x)).symm

/-- The inclusion followed by the projection is the identity. -/
theorem inclusion_projection : c.inclusion ≫ c.projection = 𝟙 _ := by
  ext N x
  exact c.proj_val N.obj x

/-- It keeps the bound on degrees. -/
theorem isDegreeBounded_modRestriction : IsDegreeBounded C Q D c.modRestriction :=
  ⟨0, fun N j h => c.deg_restriction_eq_bot N.obj j (h j (by omega))⟩

/-- Termwise restriction keeps quasi-isomorphisms. -/
theorem scaledQuasiIso_termwise_restriction {K L : Cplx C Q D ls' ν'} (f : K ⟶ L)
    (hf : scaledQuasiIso C Q D ls' ν' f) :
    scaledQuasiIso C Q D ls ν
      ((termwise c.modRestriction c.isDegreeBounded_modRestriction).map f) := by
  have hres : ∀ {m : ℕ} (lt : Fin m → I → ℕ) (μ : Multiset I), (ModuleCat.restrictScalars.{max u v}
      (algebraMap k (TensorProductAlgebra Q lt μ))).PreservesHomology := fun lt μ =>
    ((Functor.exact_tfae (ModuleCat.restrictScalars.{max u v}
      (algebraMap k (TensorProductAlgebra Q lt μ)))).out 1 2).1 fun S hS => by
      rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hS ⊢
      exact hS
  have := hres ls ν
  have := hres ls' ν'
  have : (toVector C Q D ls (ν := ν)).Additive := ⟨rfl⟩
  let ι := NatTrans.mapHomologicalComplex c.inclusion (ComplexShape.up ℤ)
  let π := NatTrans.mapHomologicalComplex c.projection (ComplexShape.up ℤ)
  have hιπ : ∀ X, ι.app X ≫ π.app X = 𝟙 _ := fun X => HomologicalComplex.hom_ext _ _ fun i =>
    congr_arg (fun η => NatTrans.app η (X.X i)) c.inclusion_projection
  have h : QuasiIso (((toVector C Q D ls').mapHomologicalComplex (ComplexShape.up ℤ)).map f.hom) :=
    HomologicalComplex.quasiIso_map_of_preservesHomology
      (((TensorProductAlgebra.FMod.forget (form C D) (symmetrizer C D) Q ls'
        ν').mapHomologicalComplex (ComplexShape.up ℤ)).map f.hom)
      (ModuleCat.restrictScalars.{max u v} (algebraMap k (TensorProductAlgebra Q ls' ν')))
      (hφ := hf)
  refine (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _
      (ModuleCat.restrictScalars.{max u v} (algebraMap k (TensorProductAlgebra Q ls ν)))).1 ?_
  exact quasiIso_of_retractArrow
    (f' := ((toVector C Q D ls').mapHomologicalComplex (ComplexShape.up ℤ)).map f.hom)
    { i := Arrow.homMk (ι.app K.obj) (ι.app L.obj) (ι.naturality f.hom).symm
      r := Arrow.homMk (π.app K.obj) (π.app L.obj) (π.naturality f.hom).symm
      retract := Arrow.hom_ext _ _ (hιπ K.obj) (hιπ L.obj) }

variable [Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls ν) P.carrier)]

include c in
/-- The derived tensor product with the bimodule of a full corner is an equivalence. -/
theorem exists_equivalence :
    ∃ E : ScaledDerivedCategory C Q D ls ν ≌ ScaledDerivedCategory C Q D ls' ν',
      IsDerivedTensor P E.functor := by
  let W := scaledQuasiIso C Q D ls ν
  let W' := scaledQuasiIso C Q D ls' ν'
  let T := termwise (tensorWith P) (isDegreeBounded_tensorWith C Q D P)
  let G := termwise c.modRestriction c.isDegreeBounded_modRestriction
  let K := scalarTensor P c.scalars.2
  let R : ScaledDerivedCategory C Q D ls' ν' ⥤ ScaledDerivedCategory C Q D ls ν :=
    Localization.Construction.lift (G ⋙ W.Q) fun _ _ f hf =>
      Localization.inverts W.Q W _ (c.scaledQuasiIso_termwise_restriction f hf)
  let u : 𝟭 (Mod C Q D ls ν) ≅ tensorWith P ⋙ c.modRestriction :=
    c.finiteUnitIso (TensorProductAlgebra.flipHom Q ls) (unop_flipHom_mem C Q D (ls := ls))
      (unop_flipHom_mem C Q D (ls := ls'))
  let w : c.modRestriction ⋙ tensorWith P ≅ 𝟭 (Mod C Q D ls' ν') :=
    c.finiteCounitIso (TensorProductAlgebra.flipHom Q ls) (unop_flipHom_mem C Q D (ls := ls))
      (unop_flipHom_mem C Q D (ls := ls'))
  let η : 𝟭 (Cplx C Q D ls ν) ≅ T ⋙ G := NatIso.ofComponents
    (fun L => ObjectProperty.isoMk _
      (HomologicalComplex.Hom.isoOfComponents (fun n => u.app (L.obj.X n))
        fun p q _ => (u.hom.naturality (L.obj.d p q)).symm))
    fun f => ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun n =>
      u.hom.naturality (f.hom.f n))
  let ε : G ⋙ T ≅ 𝟭 (Cplx C Q D ls' ν') := NatIso.ofComponents
    (fun L => ObjectProperty.isoMk _
      (HomologicalComplex.Hom.isoOfComponents (fun n => w.app (L.obj.X n))
        fun p q _ => (w.hom.naturality (L.obj.d p q)).symm))
    fun f => ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun n =>
      w.hom.naturality (f.hom.f n))
  let eK : W.Q ⋙ K ≅ T ⋙ W'.Q := eqToIso (Localization.Construction.fac _ _)
  let eR : W'.Q ⋙ R ≅ G ⋙ W.Q := eqToIso (Localization.Construction.fac _ _)
  let : Localization.Lifting W.Q W W.Q (K ⋙ R) :=
    ⟨(Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight eK R ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft T eR ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight η.symm W.Q ≪≫ Functor.leftUnitor _⟩
  let : Localization.Lifting W'.Q W' W'.Q (R ⋙ K) :=
    ⟨(Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight eR K ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft G eK ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight ε W'.Q ≪≫ Functor.leftUnitor _⟩
  exact ⟨CategoryTheory.Equivalence.mk K R
    (Localization.liftNatIso W.Q W W.Q W.Q (𝟭 _) (K ⋙ R) (Iso.refl _))
    (Localization.liftNatIso W'.Q W' W'.Q W'.Q (R ⋙ K) (𝟭 _) (Iso.refl _)),
    isDerivedTensor_scalarTensor P c.scalars.2⟩

end CornerData

end KhovanovStudies.WebsterNegativeCrossing
