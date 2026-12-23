/-
The image of a fully faithful nerve as an orthogonality class.
-/
import Canon.Lemmas.FurtherNotions.KellyProduct.Nerve
import Mathlib.CategoryTheory.Presentable.Presheaf

/-!
# Represented presheaves are the objects orthogonal to a small family

* `FurtherNotions.KellyProduct.exists_essImage_iff`: the essential image of a fully faithful accessible
  right adjoint to a locally presentable category consists of the objects that are orthogonal to a
  small family of morphisms.
* `FurtherNotions.KellyProduct.exists_essImage_nerve_iff`: the same for the nerve of a functor to a
  locally presentable linear category.
-/

universe u

open CategoryTheory CategoryTheory.Limits Opposite PrTensor

namespace FurtherNotions.KellyProduct

/-- A small family of objects of a locally presentable category consists of `κ`-presentable
objects for some `κ`, which may be taken arbitrarily large. -/
theorem exists_isCardinalPresentable {C : Type (u + 1)} [Category.{u} C]
    [IsLocallyPresentable.{u} C] {I : Type u} (X : I → C) :
    ∃ (κ : Cardinal.{u}) (_ : Fact κ.IsRegular), IsCardinalLocallyPresentable C κ ∧
      ∀ i, IsCardinalPresentable (X i) κ := by
  obtain ⟨κ₀, _, _⟩ := IsLocallyPresentable.exists_cardinal.{u} C
  have (i : I) : IsPresentable.{u} (X i) := inferInstance
  choose κ hκ hX using fun i => (this i).exists_cardinal
  obtain ⟨κ', hκ', h⟩ := HasCardinalLT.exists_regular_cardinal_forall.{u}
    (fun i : Option I => (i.elim κ₀ κ).ord.ToType)
  have h' (i : Option I) : i.elim κ₀ κ ≤ κ' := by
    simpa [hasCardinalLT_iff_cardinal_mk_lt] using (h i).le
  have : Fact κ'.IsRegular := ⟨hκ'⟩
  have h₀ : κ₀ ≤ κ' := h' none
  have h₁ (i : I) : κ i ≤ κ' := h' (some i)
  exact ⟨κ', this, IsCardinalLocallyPresentable.of_le C h₀,
    fun i => isCardinalPresentable_of_le (X i) (h₁ i)⟩

section Reflective

variable {K : Type (u + 1)} [Category.{u} K] {M : Type (u + 1)} [Category.{u} M]

/-- The essential image of a fully faithful accessible right adjoint to a locally presentable
category consists of the objects that are orthogonal to a small family of morphisms. -/
theorem exists_essImage_iff (κ : Cardinal.{u}) [Fact κ.IsRegular] [IsCardinalLocallyPresentable K κ]
    {L : K ⥤ M} {R : M ⥤ K} (adj : L ⊣ R) [R.Full] [R.Faithful] [R.IsCardinalAccessible κ] :
    ∃ (I : Type u) (A B : I → K) (f : ∀ i, A i ⟶ B i), ∀ F, R.essImage F ↔
      ∀ i, Function.Bijective fun g : B i ⟶ F => f i ≫ g := by
  obtain ⟨P, _, hP⟩ := HasCardinalFilteredGenerator.exists_small_generator K κ
  refine ⟨Shrink (Subtype P), fun i => ((equivShrink _).symm i).1, fun i => R.obj (L.obj _),
    fun i => adj.unit.app _, fun F => ?_⟩
  refine Iff.trans ?_ ((equivShrink (Subtype P)).symm.surjective.forall
    (p := fun X => Function.Bijective fun g : R.obj (L.obj X.1) ⟶ F => adj.unit.app X.1 ≫ g))
  have hext {X : K} {Y : M} {g g' : R.obj (L.obj X) ⟶ R.obj Y}
      (h : adj.unit.app X ≫ g = adj.unit.app X ≫ g') : g = g' := by
    obtain ⟨g, rfl⟩ := R.map_surjective g
    obtain ⟨g', rfl⟩ := R.map_surjective g'
    exact congrArg R.map ((adj.homEquiv X Y).injective
      (by rw [adj.homEquiv_unit, adj.homEquiv_unit]; exact h))
  constructor
  · rintro ⟨Y, ⟨e⟩⟩ X
    refine ⟨fun g g' h => ?_, fun g => ?_⟩
    · rw [← cancel_mono e.inv]
      exact hext (by simpa using congrArg (· ≫ e.inv) h)
    · refine ⟨R.map ((adj.homEquiv _ _).symm (g ≫ e.inv)) ≫ e.hom, ?_⟩
      have h := (adj.homEquiv X.1 Y).apply_symm_apply (g ≫ e.inv)
      rw [adj.homEquiv_unit] at h
      simp [reassoc_of% h]
  · intro h
    obtain ⟨J, _, _, ⟨p⟩⟩ := hP.exists_colimitsOfShape F
    choose e he using fun j => (h ⟨_, p.prop_diag_obj j⟩).2 (p.ι.app j)
    have : PreservesColimitsOfShape J R :=
      R.preservesColimitsOfShape_of_isCardinalAccessible κ J
    have : PreservesColimitsOfSize.{u, u} L := adj.leftAdjoint_preservesColimits
    let c : Cocone (p.diag ⋙ L ⋙ R) :=
      { pt := F
        ι :=
          { app := e
            naturality := fun j j' f => by
              refine (h ⟨_, p.prop_diag_obj j⟩).1 ?_
              refine (adj.unit.naturality_assoc (p.diag.map f) (e j')).symm.trans ?_
              refine (congrArg _ (he j')).trans ((p.w f).trans ((he j).symm.trans ?_))
              exact congrArg _ (Category.comp_id _).symm } }
    let r : R.obj (L.obj F) ⟶ F := (isColimitOfPreserves (L ⋙ R) p.isColimit).desc c
    have hr : adj.unit.app F ≫ r = 𝟙 F := by
      refine p.isColimit.hom_ext fun j => ?_
      refine (adj.unit.naturality_assoc (p.ι.app j) r).trans ?_
      refine (congrArg _ ((isColimitOfPreserves (L ⋙ R) p.isColimit).fac c j)).trans ?_
      exact (he j).trans (Category.comp_id _).symm
    have hr' : r ≫ adj.unit.app F = 𝟙 _ :=
      hext (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ adj.unit.app F) hr)).trans
        ((Category.id_comp _).trans (Category.comp_id _).symm))
    exact ⟨L.obj F, ⟨⟨r, adj.unit.app F, hr', hr⟩⟩⟩

end Reflective

variable {k : Type u} [Field k] {D : Type u} [SmallCategory D]
  {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]

/-- The nerve of a functor with `κ`-presentable values is `κ`-accessible. -/
theorem isCardinalAccessible_nerve (κ : Cardinal.{u}) [Fact κ.IsRegular] (V : D ⥤ M)
    [∀ d, IsCardinalPresentable (V.obj d) κ] : (nerve k V).IsCardinalAccessible κ where
  preservesColimitOfShape J _ _ := by
    have : IsFiltered J := isFiltered_of_isCardinalFiltered J κ
    refine preservesColimitsOfShape_of_evaluation _ _ fun d => ?_
    have : PreservesColimitsOfShape J ((nerve k V ⋙ (evaluation Dᵒᵖ (ModuleCat.{u} k)).obj d) ⋙
        forget (ModuleCat.{u} k)) :=
      preservesColimitsOfShape_of_isCardinalPresentable (V.obj d.unop) κ J
    exact preservesColimitsOfShape_of_reflects_of_preserves _ (forget (ModuleCat.{u} k))

/-- The presheaves that are represented along a functor `V` with fully faithful nerve are those
orthogonal to a small family of morphisms. -/
theorem exists_essImage_nerve_iff [IsLocallyPresentable.{u} M] (V : D ⥤ M) [(nerve k V).Full]
    [(nerve k V).Faithful] :
    ∃ (I : Type u) (A B : I → Dᵒᵖ ⥤ ModuleCat.{u} k) (f : ∀ i, A i ⟶ B i), ∀ F,
      (nerve k V).essImage F ↔ ∀ i, Function.Bijective fun g : B i ⟶ F => f i ≫ g := by
  obtain ⟨κ, _, _, _⟩ := exists_isCardinalPresentable V.obj
  have := isCardinalAccessible_nerve (k := k) κ V
  have := isRightAdjoint_nerve k V
  have := Cardinal.fact_isRegular_aleph0
  have : IsCardinalLocallyPresentable (ModuleCat.{u} k) Cardinal.aleph0 :=
    isLocallyFinitelyPresentable_moduleCat k
  have := IsCardinalLocallyPresentable.of_le (ModuleCat.{u} k)
    (Fact.out : κ.IsRegular).aleph0_le
  exact exists_essImage_iff κ (Adjunction.ofIsRightAdjoint (nerve k V))

end FurtherNotions.KellyProduct
