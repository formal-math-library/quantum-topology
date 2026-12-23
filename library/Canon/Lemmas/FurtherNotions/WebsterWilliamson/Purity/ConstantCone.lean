import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Transport.ConstantDirect
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Frobenius.ConstantOperator
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Frobenius.DirectConstant

/-!
# The constant sheaf and the complement of a closed subset

The constant sheaf with its Frobenius map has a map to the derived direct image of the constant
sheaf of the complement of an invariant closed subset. If the complement is connected, the cone of
this map is the complex of the derived sections of the constant sheaf that are supported in the
subset, shifted by one. So the operator on the hypercohomology of the complement determines that on
the hypercohomology with supports.

## Main results

* `FurtherNotions.WebsterWilliamson.isConeOf_constantDirectPlus`: the cone.
* `FurtherNotions.WebsterWilliamson.hypercohomologyOperator_of_isConeOf`: the operator on it.
-/

universe u

open CategoryTheory Limits TopologicalSpace Pretriangulated TopCat.Sheaf.Microlocal
open StatementNotions.WebsterWilliamson WebsterWilliamson WebsterWilliamson.FrobeniusSheaf

noncomputable section

namespace FurtherNotions.WebsterWilliamson

/-- A morphism that one of two isomorphic functors takes to zero is taken to zero by the other. -/
theorem map_eq_zero_of_iso {C D : Type*} [Category* C] [Category* D] [HasZeroMorphisms D]
    {F G : C ⥤ D} (e : F ≅ G) {A B : C} {f : A ⟶ B} (h : F.map f = 0) : G.map f = 0 := by
  rw [← cancel_epi (e.hom.app A), ← e.hom.naturality, h, zero_comp, comp_zero]

section Single

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] [HasDerivedCategory A]
  [HasDerivedCategory B] (F : A ⥤ B) [F.Additive] [EnoughInjectives A] {V : A} {W : B}

/-- A map to the value of a functor at an object gives a map to the value of its derived functor. -/
def toDerivedSingle (f : W ⟶ F.obj V) : (DerivedCategory.Plus.singleFunctor B 0).obj W ⟶
    F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor A 0).obj V) :=
  (DerivedCategory.Plus.singleFunctor B 0).map f ≫ F.toRightDerivedPlusSingle.app V

/-- The map to the derived functor of a left exact functor vanishes on cohomology in degree zero
only if the given map is zero. -/
theorem eq_zero_of_toDerivedSingle [PreservesFiniteLimits F] {f : W ⟶ F.obj V}
    (h : (DerivedCategory.Plus.homologyFunctor B 0).map (toDerivedSingle F f) = 0) : f = 0 := by
  have := F.isIso_homology_map_toRightDerivedPlusSingle V
  rw [toDerivedSingle, Functor.map_comp] at h
  exact map_eq_zero_of_iso (G := 𝟭 B)
    (F := DerivedCategory.Plus.singleFunctor B 0 ⋙ DerivedCategory.Plus.homologyFunctor B 0)
    (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0)
    ((cancel_mono ((DerivedCategory.Plus.homologyFunctor B 0).map
      (F.toRightDerivedPlusSingle.app V))).1 (h.trans zero_comp.symm))

end Single

section Adjunction

variable {C D : Type*} [Category* C] [Category* D] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)

/-- If the right adjoint is fully faithful, the left adjoint inverts a map whose transpose is
invertible. -/
theorem isIso_map_of_homEquiv_symm (hR : IsIso adj.counit) {V : C} {W : D} {f : V ⟶ R.obj W}
    (h : IsIso ((adj.homEquiv _ _).symm f)) : IsIso (L.map f) := by
  rw [adj.homEquiv_counit] at h
  exact IsIso.of_isIso_comp_right _ (adj.counit.app W)

/-- The transpose of a nonzero map is invertible, if its source and target are isomorphic and have
only scalars as endomorphisms. -/
theorem isIso_homEquiv_symm_of_ne_zero {k : Type*} [Field k] [Preadditive C] [Preadditive D]
    [Linear k D] [L.Additive] {V : C} {W : D} (e : L.obj V ≅ W)
    (hW : ∀ f : W ⟶ W, ∃ r : k, f = r • 𝟙 _) {w : V ⟶ R.obj W} (hw : w ≠ 0) :
    IsIso ((adj.homEquiv _ _).symm w) := by
  obtain ⟨r, hr⟩ := hW (e.inv ≫ (adj.homEquiv _ _).symm w)
  have h₁ : (adj.homEquiv _ _).symm w = r • e.hom := by
    rw [← cancel_epi e.inv, hr, Linear.comp_smul, e.inv_hom_id]
  have h₀ : r ≠ 0 := by
    rintro rfl
    refine hw ((adj.homEquiv _ _).symm.injective (h₁.trans ?_))
    rw [zero_smul, adj.homEquiv_counit, Functor.map_zero, zero_comp]
  rw [h₁]
  exact ⟨r⁻¹ • e.inv, by simp [h₀], by simp [h₀]⟩

end Adjunction

section Triangle

variable {T : Type*} [Category* T] [Preadditive T] [HasZeroObject T] [HasShift T ℤ]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]

/-- Let a triangulated functor with a map to the identity vanish on the target of a morphism, and
let this map be invertible at its cones. Then the shifted value at its source is a cone. -/
theorem isConeOf_shift_of_isZero {A : T ⥤ T} [A.CommShift ℤ] [A.IsTriangulated] (τ : A ⟶ 𝟭 T)
    {V W : T} {f : V ⟶ W} (hW : IsZero (A.obj W)) (h : ∀ C, IsConeOf f C → IsIso (τ.app C)) :
    IsConeOf f ((A.obj V)⟦(1 : ℤ)⟧) := by
  obtain ⟨C, hC⟩ := exists_isConeOf f
  have h₁ := h C hC
  have ⟨a, b, hT⟩ := hC
  have h₂ := (Triangle.isZero₂_iff_isIso₃ _ (A.map_distinguished _ hT)).1 hW
  exact hC.of_iso (Iso.refl _) (Iso.refl _) (by simp)
    ((@asIso _ _ _ _ _ h₁).symm ≪≫ @asIso _ _ _ _ _ h₂)

/-- A homological functor takes the map to a cone to an epimorphism if it vanishes at the shifted
source. -/
theorem epi_map_of_distTriang {A : Type*} [Category* A] [Abelian A] (F : T ⥤ A) [F.IsHomological]
    {U V W : T} {f : U ⟶ V} {a : V ⟶ W} {b : W ⟶ U⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f a b ∈ distTriang T) (hU : IsZero (F.obj (U⟦(1 : ℤ)⟧))) : Epi (F.map a) :=
  (F.map_distinguished_exact _ (rot_of_distTriang _ hT)).epi_f (hU.eq_of_tgt _ _)

end Triangle

attribute [local instance] StatementNotions.EndofunctorCoalgebra.abelian
  StatementNotions.EndofunctorCoalgebra.enoughInjectives HasDerivedCategory.standard sheafLinear

variable {X I : TopCat.{0}} {φ : X ⟶ X} {χ : I ⟶ I}

section Direct

variable (j : X ⟶ I) (hj : φ ≫ j = j ≫ χ)

/-- The map from the constant sheaf to a direct image of the constant sheaf of a nonempty space is
not zero. -/
theorem constantDirect_ne_zero [Nonempty X] : constantDirect j hj ≠ 0 := fun h ↦ by
  let adj := constantSheafAdj (Opens.grothendieckTopology I) (ModuleCat.{0} ℂ) isTerminalTop
  let adj' := constantSheafAdj (Opens.grothendieckTopology X) (ModuleCat.{0} ℂ) isTerminalTop
  have h₁ : adj'.unit.app (ModuleCat.of ℂ ℂ) =
      adj.homEquiv _ _ (0 : (constant χ).V ⟶ ((directImage j hj).obj (constant φ)).V) :=
    (adj.homEquiv _ _).symm_apply_eq.1 (congrArg (fun f ↦ f.f) h)
  have h₂ (v : ℂ) : adj'.unit.app (ModuleCat.of ℂ ℂ) v = 0 :=
    ConcreteCategory.congr_hom (h₁.trans (adj.homEquiv_unit _ _ _)) v
  exact one_ne_zero (α := ℂ) (injective_constantSheafAdj_unit X ((h₂ 1).trans (h₂ 0).symm))

/-- The map from the constant sheaf to the derived direct image of the constant sheaf. -/
abbrev constantDirectPlus : (DerivedCategory.Plus.singleFunctor _ 0).obj (constant χ) ⟶
    (directPlus j hj).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj (constant φ)) :=
  toDerivedSingle (directImage j hj) (constantDirect j hj)

/-- The map from the constant sheaf to the derived direct image of the constant sheaf of a nonempty
space is not zero, also without Frobenius maps. -/
theorem forgetPlus_map_constantDirectPlus_ne_zero [Nonempty X] :
    (forgetPlus χ).map (constantDirectPlus j hj) ≠ 0 := fun h ↦ by
  let U := Endofunctor.Coalgebra.forget (TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ) χ)
  exact constantDirect_ne_zero j hj (eq_zero_of_toDerivedSingle _ (U.map_injective
    ((map_eq_zero_of_iso (U.mapDerivedPlusHomologyIso 0)
      ((congrArg (DerivedCategory.Plus.homologyFunctor _ 0).map h).trans
        (Functor.map_zero _ _ _))).trans (U.map_zero _ _).symm)))

/-- On a connected open subspace, the map from the constant sheaf to the derived direct image of the
constant sheaf of this subspace is invertible. -/
theorem isIso_inverseImage_constantDirectPlus [Nonempty X] (hj' : Topology.IsOpenEmbedding j)
    (hX : ∀ b : CohomologyClass ℂ X 0, ∃ r : ℂ, r • oneClass ℂ X = b) :
    IsIso ((inverseImagePlus ℂ j).map ((forgetPlus χ).map (constantDirectPlus j hj))) := by
  obtain ⟨c, -⟩ := exists_forgetPlus_constant_iso χ
  obtain ⟨d, -⟩ := exists_forgetPlus_directImage_constant_iso j hj
  let adj := directImageAdjunction ℂ j
  have hw : (forgetPlus χ).map (constantDirectPlus j hj) ≫ d.hom ≠ 0 := fun h ↦
    forgetPlus_map_constantDirectPlus_ne_zero j hj ((cancel_mono d.hom).1 (h.trans zero_comp.symm))
  have h := isIso_map_of_homEquiv_symm adj (isIso_counit_of_isOpenEmbedding hj')
    (isIso_homEquiv_symm_of_ne_zero adj ((inverseImagePlus ℂ j).mapIso c ≪≫ pullConstantIso j)
      (exists_eq_smul_id hX) hw)
  rw [Functor.map_comp] at h
  exact IsIso.of_isIso_comp_right _ ((inverseImagePlus ℂ j).map d.hom)

end Direct

section Support

variable (Z : InvariantClosed χ)

/-- The restriction of a map to the complement of an invariant closed subset. -/
def complMap : (Opens.toTopCat I).obj Z.1.compl ⟶ (Opens.toTopCat I).obj Z.1.compl :=
  TopCat.ofHom ⟨fun x ↦ ⟨χ x.1, fun h ↦ x.2 (Z.2 ▸ h)⟩, by fun_prop⟩

/-- The restricted map commutes with the inclusion of the complement. -/
theorem complMap_comp : complMap Z ≫ Z.1.compl.inclusion' = Z.1.compl.inclusion' ≫ χ := rfl

/-- A complex with Frobenius maps that is supported in a closed subset is the complex of its derived
sections supported there. -/
theorem isIso_supportMap_app {E : DerivedCategory.Plus (FrobeniusSheaf χ)}
    (hE : HasStalksInPlus (Z.1 : Set I) ((forgetPlus χ).obj E)) : IsIso ((supportMap Z).app E) := by
  obtain ⟨i, hi⟩ := exists_forget_supportMap Z
  have h₁ := isIso_supportPlusMap Z.1 hE
  have h₂ : IsIso ((forgetPlus χ).map ((supportMap Z).app E)) := hi E ▸ inferInstance
  exact isIso_of_reflects_iso _ (forgetPlus χ)

/-- A direct image from the complement of a closed subset has no derived sections supported in the
subset. -/
theorem isZero_support_directPlus (E : DerivedCategory.Plus (FrobeniusSheaf (complMap Z))) :
    IsZero ((kernel (restriction Z.compl)).rightDerivedFunctorPlus.obj
      ((directPlus Z.1.compl.inclusion' (complMap_comp Z)).obj E)) := by
  obtain ⟨i, -⟩ := exists_forget_supportMap Z
  exact isZero_of_mapDerivedPlus (Endofunctor.Coalgebra.forget _)
    ((isZero_supportPlus_directImage Z.1 ((forgetPlus _).obj E)).of_iso (i.app _ ≪≫
      (supportPlus ℂ Z.1).mapIso ((forgetPlusDirectImageIso _ (complMap_comp Z)).app E)))

attribute [local instance] Functor.rightDerivedPlusCommShift in
/-- The derived sections of the constant sheaf that are supported in a closed subset with connected
complement, shifted by one, are the cone of the map to the direct image from the complement. -/
theorem isConeOf_constantDirectPlus [Nonempty ((Opens.toTopCat I).obj Z.1.compl)]
    (hZ : ∀ b : CohomologyClass ℂ ((Opens.toTopCat I).obj Z.1.compl) 0,
      ∃ r : ℂ, r • oneClass ℂ _ = b) :
    IsConeOf (constantDirectPlus Z.1.compl.inclusion' (complMap_comp Z))
      (((kernel (restriction Z.compl)).rightDerivedFunctorPlus.obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj (constant χ)))⟦(1 : ℤ)⟧) := by
  have := (kernel (restriction Z.compl)).isTriangulated_rightDerivedFunctorPlus
  refine isConeOf_shift_of_isZero (supportMap Z) (isZero_support_directPlus Z _) fun C hC ↦
    isIso_supportMap_app Z ((isZero_restriction_iff Z.1).1 ?_)
  exact ((hC.map (forgetPlus χ)).map (inverseImagePlus ℂ Z.1.compl.inclusion')).isZero_iff.2
    (isIso_inverseImage_constantDirectPlus _ _ Z.1.compl.isOpenEmbedding hZ)

end Support

section Operator

/-- A functor with a universal element on a shift of an object vanishes on another shift if the
object has no endomorphisms of the degree between them. -/
theorem isZero_obj_shift {k C : Type*} [Ring k] [Category* C] [Preadditive C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] {F : C ⥤ ModuleCat.{u} k} [F.Additive] {E : C} {m : ℤ}
    (hF : HasUniversalElement F (E⟦m⟧)) {d s : ℤ} (hs : m + d = s)
    (h : ∀ a : ShiftedHom E E d, a = 0) : IsZero (F.obj (E⟦s⟧)) := by
  obtain ⟨u, hu⟩ := hF
  refine (IsZero.iff_id_eq_zero _).2 (ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_))
  obtain ⟨f, rfl⟩ := (hu _).2 x
  obtain ⟨a, rfl⟩ := (bijective_between hs).2 f
  rw [h a]
  simp [between]

/-- A space without reduced cohomology has no cohomology away from degree zero. -/
theorem isZero_hypercohomologyPlus_constant
    (h : IsIso (directImageAdjunction ℂ (toPoint X)).unit) {t s : ℤ} (hts : t + s ≠ 0) :
    IsZero ((hypercohomologyPlus X t).obj ((constantPlus ℂ X)⟦s⟧)) :=
  isZero_obj_shift (hasUniversalElement_hypercohomology ℂ X t) (neg_add_cancel_left t s)
    (cohomologyClass_eq_zero_of_ne h hts)

/-- The operator on the hypercohomology of a cone is a scalar if it is one on the target of the
morphism, and the hypercohomology of the shifted source vanishes. -/
theorem hypercohomologyOperator_of_isConeOf {t : ℤ} {μ : ℂ}
    {A B C : DerivedCategory.Plus (FrobeniusSheaf χ)} {f : A ⟶ B} (h : IsConeOf f C)
    (hB : (hypercohomologyOperator χ t).app B = μ • 𝟙 _)
    (hA : IsZero ((hypercohomologyPlus I t).obj ((forgetPlus χ).obj (A⟦(1 : ℤ)⟧)))) :
    (hypercohomologyOperator χ t).app C = μ • 𝟙 _ := by
  obtain ⟨a, b, hT⟩ := h
  obtain ⟨i, -⟩ := exists_hypercohomology_trans χ t
  have := (hasUniversalElement_hypercohomology ℂ I t).isHomological
  exact app_eq_smul_of_epi a (epi_of_square (i.app _) (i.app _) (i.hom.naturality a)
    (epi_map_of_distTriang (forgetPlus χ ⋙ hypercohomologyPlus I t) hT hA)) hB

/-- The operator on the hypercohomology of the direct image of the constant sheaf, if the map
multiplies the classes of degree `d` by `r ^ d`. -/
theorem hypercohomologyOperator_directPlus_constant [Nonempty X] (j : X ⟶ I) (hj : φ ≫ j = j ≫ χ)
    {r : ℂ} (hφ : ∀ (d : ℤ) (a : CohomologyClass ℂ X d), pullClass φ a = r ^ d • a)
    (hX : ∀ b : CohomologyClass ℂ X 0, ∃ c : ℂ, c • oneClass ℂ X = b) (t : ℤ) :
    (hypercohomologyOperator χ t).app ((directPlus j hj).obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj (constant φ))) = r ^ t • 𝟙 _ := by
  have h := (hypercohomologyOperator_constant φ hφ hX t 0).trans
    (congrArg (fun n : ℤ ↦ r ^ n • 𝟙 _) (show 0 - -t = t by lia))
  exact app_eq_smul_of_mono (T := StatementNotions.EndofunctorCoalgebra.structureMap _)
    ((hypercohomologyDirectImageIso j hj t).hom.app _) inferInstance
      (app_eq_smul_of_mono (T := hypercohomologyOperator φ t)
        ((shiftFunctorZero _ ℤ).inv.app _) inferInstance h)

end Operator

end FurtherNotions.WebsterWilliamson
