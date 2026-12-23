import Canon.Published2.LocalSystem.EtaleSection
import Canon.Topology.Sheaves.LocalSystem
import Mathlib.Geometry.RingedSpace.Stalks
import Mathlib.Topology.Sheaves.Sheafify

/-!
# The étalé space of a locally constant sheaf is a covering space
-/

open CategoryTheory TopologicalSpace Opposite TopCat TopCat.Presheaf Function Limits

universe u v w

noncomputable section

namespace Published2.LocalSystem

variable {X : TopCat.{v}} {C : Type u} [Category.{v} C] [HasColimits.{v} C]

section Concrete

variable {CC : C → Type v} {FC : C → C → Type w} [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)]
  [ConcreteCategory C FC] [PreservesFilteredColimits (forget C)]

/-- The topology of the étalé space is the finest one for which the maps `x ↦ s_x` are
continuous. -/
theorem isOpen_etaleSpace_iff {F : X.Presheaf C} {V : Set F.EtaleSpace} :
    IsOpen V ↔ ∀ (U : Opens X) (s : ToType (F.obj (op U))), IsOpen (etaleSection s ⁻¹' V) := by
  refine ⟨fun h U s => h.preimage (etaleSection s).continuous, fun h => ?_⟩
  refine isOpen_iff_mem_nhds.2 fun g hg => ?_
  obtain ⟨U, hU, s, hs⟩ := F.exists_germ_eq g.germ
  obtain ⟨W, hW, hWV⟩ := isOpen_induced_iff.1 (h U s)
  have hgW : g.base ∈ W := by
    have : (⟨g.base, hU⟩ : U) ∈ etaleSection s ⁻¹' V := by
      change (⟨g.base, F.germ U g.base hU s⟩ : F.EtaleSpace) ∈ V
      rwa [hs]
    rwa [← hWV] at this
  filter_upwards [g.eventually_nhds hU s hs,
    (EtaleSpace.continuous_base F).continuousAt (hW.mem_nhds hgW)] with g' ⟨h₁, h₂⟩ h₃
  have : (⟨g'.base, h₁⟩ : U) ∈ etaleSection s ⁻¹' V := by rw [← hWV]; exact h₃
  change (⟨g'.base, F.germ U g'.base h₁ s⟩ : F.EtaleSpace) ∈ V at this
  rwa [← h₂] at this

/-- If every point of `X` has an open neighbourhood `U` with a family of sections of `F` over `U`
whose germs at each point of `U` are all the elements of the stalk, each once, then the étalé space
of `F` is a covering space of `X`. -/
theorem isCoveringMap_base_of_sections {F : X.Presheaf C}
    (h : ∀ x : X, ∃ U : Opens X, x ∈ U ∧ ∃ (A : Type v) (η : A → ToType (F.obj (op U))),
      ∀ (y : X) (hy : y ∈ U), Bijective fun a => F.germ U y hy (η a)) :
    IsCoveringMap (EtaleSpace.base (F := F)) := by
  intro x
  obtain ⟨U, hxU, A, η, hη⟩ := h x
  refine .to_isEvenlyCovered_preimage (I := WithDiscreteTopology A) ⟨inferInstance, U, hxU,
    U.isOpen, U.isOpen.preimage (EtaleSpace.continuous_base F), ?_⟩
  let e : EtaleSpace.base (F := F) ⁻¹' U ≃ₜ U × WithDiscreteTopology A :=
    { toFun := fun g => (⟨g.1.base, g.2⟩,
        .toTopology ⊥ (surjInv (hη g.1.base g.2).surjective g.1.germ))
      invFun := fun p => ⟨etaleSection (η p.2.ofTopology) p.1, p.1.2⟩
      left_inv := by
        rintro ⟨⟨y, g⟩, hy⟩
        exact Subtype.ext (congrArg (EtaleSpace.mk y) (surjInv_eq (hη y hy).surjective g))
      right_inv := by
        rintro ⟨⟨y, hy⟩, ⟨a⟩⟩
        exact Prod.ext rfl (congrArg (WithTopology.toTopology ⊥)
          (leftInverse_surjInv (hη y hy) a))
      continuous_toFun := by
        refine .prodMk (((EtaleSpace.continuous_base F).comp continuous_subtype_val).subtype_mk _)
          (continuous_iff_continuousAt.2 fun g => ?_)
        rw [ContinuousAt, nhds_discrete (WithDiscreteTopology A), Filter.tendsto_pure,
          nhds_subtype, Filter.eventually_comap]
        filter_upwards [g.1.eventually_nhds g.2 (η (surjInv (hη g.1.base g.2).surjective g.1.germ))
          (surjInv_eq (hη g.1.base g.2).surjective g.1.germ)]
        rintro _ ⟨hgU, hgf⟩ g' rfl
        refine congrArg (WithTopology.toTopology ⊥) ((hη g'.1.base g'.2).injective ?_)
        exact (surjInv_eq (hη g'.1.base g'.2).surjective g'.1.germ).trans hgf
      continuous_invFun := by
        refine Continuous.subtype_mk (continuous_iff_continuousAt.2 ?_) _
        rintro ⟨y, ⟨a⟩⟩
        rw [continuousAt_prod_of_discrete_right]
        exact (etaleSection (η a)).continuous.continuousAt }
  exact ⟨e, fun _ => rfl⟩

end Concrete

attribute [local instance] IsFiltered.isConnected in
/-- The germ at `y` is an isomorphism from a constant presheaf's value to its stalk. -/
theorem isIso_germ_const (A : C) (y : X) :
    IsIso (Presheaf.germ ((Functor.const _).obj A : X.Presheaf C) ⊤ y trivial) := by
  let e : Presheaf.stalk ((Functor.const _).obj A : X.Presheaf C) y ≅ A :=
    colimit.isoColimitCocone ⟨constCocone _ A, isColimitConstCocone _ A⟩
  have h : Presheaf.germ ((Functor.const _).obj A : X.Presheaf C) ⊤ y trivial ≫ e.hom = 𝟙 A :=
    colimit.isoColimitCocone_ι_hom _ _
  have h' := ((Iso.eq_comp_inv e).2 h).trans (Category.id_comp e.inv)
  exact h' ▸ e.isIso_inv

variable [HasTerminal C] [∀ U : Opens X, HasWeakSheafify (Opens.grothendieckTopology U) C]

/-- Near each point a locally constant sheaf `F` has an object `A` and a morphism from `A` to the
sections of `F` which is an isomorphism to every stalk. -/
theorem exists_isIso_germ {F : X.Sheaf C} (hF : F.IsLocallyConstant) (x : X) :
    ∃ U : Opens X, x ∈ U ∧ ∃ (A : C) (η : A ⟶ F.presheaf.obj (op U)),
      ∀ (y : X) (hy : y ∈ U), IsIso (η ≫ F.presheaf.germ U y hy) := by
  obtain ⟨U, hxU, ⟨A, ⟨e⟩⟩⟩ := hF x
  have H : Topology.IsOpenEmbedding
      (TopCat.Hom.hom (TopCat.ofHom (X := TopCat.of U) ⟨_, continuous_subtype_val⟩)) :=
    U.isOpenEmbedding
  let P : (TopCat.of U).Presheaf C := (Functor.const _).obj A
  let Q : (TopCat.of U).Presheaf C := (U.sheafRestrict.obj F).obj
  let θ : P ⟶ ((constantSheaf (Opens.grothendieckTopology U) C).obj A).obj :=
    toSheafify (Opens.grothendieckTopology U) P
  let ε : ((constantSheaf (Opens.grothendieckTopology U) C).obj A).obj ⟶ Q := e.hom.hom
  refine ⟨H.functor.obj ⊤, ⟨⟨x, hxU⟩, trivial, rfl⟩, A, (θ ≫ ε).app (op ⊤), ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have h₁ := isIso_germ_const (X := TopCat.of U) A y
  have h₂ : IsIso ((Presheaf.stalkFunctor C y).map θ) :=
    Presheaf.stalkFunctor_map_unit_toSheafify_isIso (X := TopCat.of U) y C P
  have h₃ : IsIso ε := inferInstanceAs (IsIso ((sheafToPresheaf _ _).map e.hom))
  have h₄ : IsIso ((Presheaf.stalkFunctor C y).map (θ ≫ ε)) :=
    (Presheaf.stalkFunctor C y).map_comp θ ε ▸ inferInstance
  have h₅ := AlgebraicGeometry.PresheafedSpace.restrictStalkIso_hom_eq_germ (C := C)
    ⟨X, F.presheaf⟩ H ⊤ y hy
  have h₆ := Presheaf.stalkFunctor_map_germ (X := TopCat.of U) ⊤ y hy (θ ≫ ε)
  have h₇ : (θ ≫ ε).app (op ⊤) ≫ F.presheaf.germ (H.functor.obj ⊤) y.1 ⟨y, hy, rfl⟩ =
      (Presheaf.germ P ⊤ y hy ≫ (Presheaf.stalkFunctor C y).map (θ ≫ ε)) ≫
        (AlgebraicGeometry.PresheafedSpace.restrictStalkIso (C := C) ⟨X, F.presheaf⟩ H y).hom :=
    (congrArg _ h₅.symm).trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₆.symm))
  exact h₇ ▸ IsIso.comp_isIso' (IsIso.comp_isIso' h₁ h₄) (Iso.isIso_hom _)

/-- The étalé space of a locally constant sheaf is a covering space. -/
theorem isCoveringMap_base_of_isLocallyConstant {CC : C → Type v} {FC : C → C → Type w}
    [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory C FC]
    [PreservesFilteredColimits (forget C)] {F : X.Sheaf C} (hF : F.IsLocallyConstant) :
    IsCoveringMap (EtaleSpace.base (F := F.presheaf)) := by
  refine isCoveringMap_base_of_sections fun x => ?_
  obtain ⟨U, hxU, A, η, hη⟩ := exists_isIso_germ hF x
  refine ⟨U, hxU, ToType A, η, fun y hy => ?_⟩
  have := hη y hy
  convert ConcreteCategory.bijective_of_isIso (η ≫ F.presheaf.germ U y hy) using 1
  ext a
  exact (ConcreteCategory.comp_apply _ _ _).symm

end Published2.LocalSystem
