/-
Fusion categories that are Drinfeld centres of multifusion categories.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.NotCentre

/-!
# Fusion categories as Drinfeld centres of multifusion categories

Let a fusion category with a simple object `g` other than the unit be the Drinfeld centre of a
multifusion category, the unit of which need not be simple.  Then some simple object other than the
unit has an image that receives a nonzero morphism from a simple summand `U` of the unit of the
multifusion category: otherwise the induction of `U` to the centre would be a retract of the unit
and receive one line of morphisms from `U`, while it has independent ones from the summands of the
unit and of any simple constituent of the restriction of `g`.

* `FurtherProofs.TVRT.exists_simple_hom_ne_zero`: the simple object.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open HigherFusion TensorCat TensorCat.ComponentCenter CenterInduction

universe w v₁ u₁ v u

noncomputable section

namespace FurtherProofs.TVRT

variable {k : Type w} [Field k] [IsAlgClosed k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalCategory M]
  [MonoidalPreadditive M] [MonoidalLinear k M] [IsMultifusion k M]

omit [MonoidalPreadditive M] in
/-- A nonzero morphism from a summand `U` of the unit to an object of the centre gives one from the
unit of the component of `U` to the restriction of the object. -/
theorem exists_hom_restrict_ne_zero {U : M} (R : Retract U (𝟙_ M)) {Y : DrinfeldCenter M}
    {f : U ⟶ (DrinfeldCenter.forget M).obj Y} (hf : f ≠ 0) :
    ∃ f' : 𝟙_ _ ⟶ (restrict R).obj Y, f' ≠ 0 := by
  refine ⟨ObjectProperty.homMk (f ≫ proj R _), fun h => hf ?_⟩
  have h' : f ≫ proj R _ = 0 := congrArg (fun t => t.hom) h
  rw [← comp_proj_incl R (componentSubcategory_retract R) f, reassoc_of% h', zero_comp]

/-- **Maps from the components of the unit.** Let a fusion category with a simple object `g` other
than the unit be equivalent, as a linear monoidal category, to the Drinfeld centre of a multifusion
category.  Then some simple summand of the unit of the multifusion category has a nonzero morphism
to the image of a simple object other than the unit. -/
theorem exists_simple_hom_ne_zero (E : C ⥤ DrinfeldCenter M) [E.Monoidal] [E.Additive]
    [E.Linear k] [E.IsEquivalence] {g g' : C} (hg : Simple g) (hg1 : IsEmpty (g ≅ 𝟙_ C))
    (r : Retract (𝟙_ C) (g ⊗ g')) :
    ∃ (U : M) (_ : Retract U (𝟙_ M)) (X : C), Simple U ∧ Simple X ∧ IsEmpty (X ≅ 𝟙_ C) ∧
      ∃ f : U ⟶ (DrinfeldCenter.forget M).obj (E.obj X), f ≠ 0 := by
  classical
  let _ : RigidCategory M := IsMultitensor.rigidCategory k M
  have : HasKernels M := IsLocallyFinite.hasKernels k M
  have : Simple (𝟙_ C) := IsFusion.simple_unit k C
  obtain ⟨n, c, -, hsum, -⟩ := exists_fin_unitComponent k (C := M)
  have hn : Nonempty (Fin n) := by
    by_contra hn
    have : IsEmpty (Fin n) := not_nonempty_iff.1 hn
    have h0 : 𝟙 (𝟙_ M) = 0 := by
      rw [← hsum, Finset.univ_eq_empty, Finset.sum_empty]
    refine id_nonzero (𝟙_ C) (E.map_injective ?_)
    rw [E.map_id, E.map_zero]
    have hU : 𝟙 (𝟙_ (DrinfeldCenter M)) = 0 := (DrinfeldCenter.forget M).map_injective (by
      rw [CategoryTheory.Functor.map_id, (DrinfeldCenter.forget M).map_zero]
      exact h0)
    have hz : IsZero (E.obj (𝟙_ C)) :=
      ((IsZero.iff_id_eq_zero _).2 hU).of_iso (Functor.Monoidal.εIso E).symm
    exact hz.eq_of_src _ _
  obtain ⟨j⟩ := hn
  obtain ⟨U, R, hU⟩ : ∃ (U : M) (_ : Retract U (𝟙_ M)), Simple U :=
    ⟨_, (c j).retract, (c j).simple_obj k⟩
  by_contra hall
  have hsimple : ∀ X : C, Simple X → Nonempty (X ≅ 𝟙_ C) ∨
      ∀ f : U ⟶ (DrinfeldCenter.forget M).obj (E.obj X), f = 0 := fun X hX => by
    by_contra h
    obtain ⟨h1, h2⟩ := not_or.1 h
    exact hall ⟨U, R, X, hU, hX, not_nonempty_iff.1 h1, not_forall.1 h2⟩
  let γ : DrinfeldCenter M := E.obj g
  have hγ : ∀ f : U ⟶ (DrinfeldCenter.forget M).obj γ, f = 0 :=
    (hsimple g hg).resolve_left (not_nonempty_iff.2 hg1)
  have hUmem := componentSubcategory_retract R
  -- a simple constituent of the restriction of `γ`, not isomorphic to `U`
  have hW0 : 𝟙 ((DrinfeldCenter.forget M).obj γ ⊗ U) ≠ 0 := fun h => by
    have hA : IsFusion k (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory :=
      isFusion_component k R hU
    have := IsMultitensor.monoidalPreadditiveB (k := k)
      (C := (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory)
    have := IsFusion.simple_unit k (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory
    let G := E ⋙ restrict R
    have h1 : 𝟙 (G.obj g) = 0 := ObjectProperty.hom_ext _ h
    have h2 : IsZero (G.obj g ⊗ G.obj g') := (IsZero.iff_id_eq_zero _).2 (by
      rw [← id_whiskerRight, h1, MonoidalPreadditive.zero_whiskerRight])
    have h3 : IsZero (G.obj (𝟙_ C)) := (IsZero.iff_id_eq_zero _).2 (by
      rw [← G.map_id, ← r.retract, G.map_comp,
        (h2.of_iso (Functor.Monoidal.μIso G g g').symm).eq_zero_of_tgt (G.map r.i), zero_comp])
    exact Simple.not_isZero _ (h3.of_iso (Functor.Monoidal.εIso G))
  obtain ⟨m, S, b, hS, ⟨hb⟩, ⟨ew⟩⟩ :=
    exists_bicone_simple k ((DrinfeldCenter.forget M).obj γ ⊗ U)
  have hm : Nonempty (Fin m) := by
    by_contra hm
    have : IsEmpty (Fin m) := not_nonempty_iff.1 hm
    have h0 : 𝟙 b.pt = 0 := by
      rw [← IsBilimit.total hb, Finset.univ_eq_empty, Finset.sum_empty]
    exact hW0 (by rw [← ew.hom_inv_id, ← Category.id_comp ew.inv, h0, zero_comp, comp_zero])
  obtain ⟨l⟩ := hm
  have := hS l
  have hfinM : Finite (SimpleClass M) := SimpleClass.finite_of_isFiniteAbelian k M
  let _ : Fintype (SimpleClass M) := Fintype.ofFinite _
  have : HasFiniteBiproducts M :=
    let _ := IsLocallyFinite.toAbelian k M
    Abelian.hasFiniteBiproducts
  have hX : IsSplitSemisimple k (fun a : SimpleClass M => a.out) :=
    MoritaCentre.isSplitSemisimple_out_of_isMultifusion k M
  let a₀ : SimpleClass M := SimpleClass.mk U
  let a₁ : SimpleClass M := SimpleClass.mk (S l)
  obtain ⟨o₀⟩ := SimpleClass.nonempty_out_mk_iso U
  obtain ⟨o₁⟩ := SimpleClass.nonempty_out_mk_iso (S l)
  let φ : a₁.out ⟶ (DrinfeldCenter.forget M).obj γ ⊗ U := o₁.hom ≫ b.ι l ≫ ew.inv
  have : Mono φ := by
    have : Mono (b.ι l) := mono_of_mono_fac (bicone_ι_π_self b l)
    infer_instance
  have h₀mem := componentSubcategory_of_mono o₀.hom hUmem
  have h₁mem := componentSubcategory_of_mono φ (mem_component R γ)
  have hne : a₀ ≠ a₁ := by
    intro h
    have hiso : Nonempty (U ≅ a₁.out) := ⟨o₀.symm ≪≫ eqToIso (congrArg SimpleClass.out h)⟩
    obtain ⟨θ⟩ := hiso
    have h0 : θ.hom ≫ φ ≫ incl R _ = 0 := hγ _
    have h2 : θ.hom ≫ φ = 0 := by
      have : Mono (incl R ((DrinfeldCenter.forget M).obj γ)) :=
        mono_of_mono_fac (incl_proj R _)
      rw [← cancel_mono (incl R ((DrinfeldCenter.forget M).obj γ)), Category.assoc, h0,
        zero_comp]
    have h3 : φ = 0 := by rw [← cancel_epi θ.hom, h2, comp_zero]
    exact id_nonzero a₁.out (by rw [← cancel_mono φ, Category.id_comp, h3, comp_zero])
  let X' : SimpleClass M → M := fun a => (a.out)ᘁ
  let I : DrinfeldCenter M := induction (X := fun a : SimpleClass M => a.out) X' U hX
  -- the line of morphisms `U ⟶ 𝟙`
  have hline : ∀ q : U ⟶ 𝟙_ M, ∃ s : k, q = s • R.i := fun q => by
    obtain ⟨s, hs⟩ := (IsLocallyFinite.bijective_algebraMap_end k U).2 (q ≫ R.r)
    refine ⟨s, ?_⟩
    calc q = (q ≫ R.r) ≫ R.i := by
          rw [Category.assoc, ← act_unit, act_naturality, act_eq_id R hUmem, Category.id_comp]
      _ = _ := by
          rw [← hs, Algebra.algebraMap_eq_smul_one]
          exact (Linear.smul_comp _ _ _ _ _ _).trans (congrArg (s • ·) (Category.id_comp R.i))
  let π₀ : I ⟶ 𝟙_ (DrinfeldCenter M) :=
    inductionDesc (V := U) X' hX (𝟙_ (Center M)) R.i
  have hπ : ∀ Ψ : I ⟶ 𝟙_ (DrinfeldCenter M), ∃ s : k, Ψ = s • π₀ := fun Ψ => by
    obtain ⟨s, hs⟩ := hline (inductionHomEquiv X' hX (𝟙_ (Center M)) Ψ)
    refine ⟨s, (inductionHomEquiv X' hX (𝟙_ (Center M))).injective ?_⟩
    rw [hs]
    exact ((congrArg (inductionUnit X' U hX ≫ ·) (TensorCat.center_smul_f k s π₀)).trans
      ((Linear.comp_smul _ _ _ _ _ _).trans
        (congrArg (s • ·) (inductionUnit_adjHom X' hX _ R.i)))).symm
  have : E.EssSurj := inferInstance
  obtain ⟨T, ⟨eT⟩⟩ : ∃ T : C, Nonempty (E.obj T ≅ I) := ⟨_, ⟨E.objObjPreimageIso I⟩⟩
  obtain ⟨p, Z, d, hZ, ⟨hd⟩, ⟨eZ⟩⟩ := exists_bicone_simple k T
  have hterm : ∀ x : Fin p, ∃ h : 𝟙_ (DrinfeldCenter M) ⟶ I,
      eT.inv ≫ E.map (eZ.hom ≫ (d.π x ≫ d.ι x) ≫ eZ.inv) ≫ eT.hom = π₀ ≫ h := by
    intro x
    rcases hsimple (Z x) (hZ x) with ⟨⟨z⟩⟩ | hz
    · obtain ⟨s, hs⟩ := hπ (eT.inv ≫ E.map (eZ.hom ≫ d.π x ≫ z.hom) ≫
        (Functor.Monoidal.εIso E).inv)
      refine ⟨s • ((Functor.Monoidal.εIso E).hom ≫ E.map (z.inv ≫ d.ι x ≫ eZ.inv) ≫ eT.hom), ?_⟩
      rw [Linear.comp_smul, ← Linear.smul_comp, ← hs]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      simp [Functor.map_comp]
    · have h0 := induction_hom_eq_zero X' hX hz
        (eT.inv ≫ E.map (eZ.hom ≫ d.π x) : I ⟶ E.obj (Z x))
      refine ⟨0, ?_⟩
      have hfac : eT.inv ≫ E.map (eZ.hom ≫ (d.π x ≫ d.ι x) ≫ eZ.inv) ≫ eT.hom =
          (eT.inv ≫ E.map (eZ.hom ≫ d.π x)) ≫ E.map (d.ι x ≫ eZ.inv) ≫ eT.hom := by
        simp [Functor.map_comp]
      rw [hfac, h0, zero_comp, comp_zero]
  choose h hh using hterm
  have hI : π₀ ≫ ∑ x, h x = 𝟙 I := by
    rw [Preadditive.comp_sum]
    simp only [← hh]
    rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, ← Functor.map_sum,
      ← Preadditive.comp_sum, ← Preadditive.sum_comp, IsBilimit.total hd]
    simp
  let v₀ : U ⟶ (DrinfeldCenter.forget M).obj I :=
    R.i ≫ (DrinfeldCenter.forget M).map (∑ x, h x)
  have hcol : ∀ u : U ⟶ (DrinfeldCenter.forget M).obj I, ∃ s : k, u = s • v₀ := fun u => by
    obtain ⟨s, hs⟩ := hline (u ≫ (DrinfeldCenter.forget M).map π₀)
    refine ⟨s, ?_⟩
    calc u = u ≫ (DrinfeldCenter.forget M).map (π₀ ≫ ∑ x, h x) := by
          rw [hI, CategoryTheory.Functor.map_id]
          exact (Category.comp_id u).symm
      _ = (u ≫ (DrinfeldCenter.forget M).map π₀) ≫
            (DrinfeldCenter.forget M).map (∑ x, h x) := by
          rw [Functor.map_comp, Category.assoc]
      _ = _ := by
          exact (congrArg (· ≫ (DrinfeldCenter.forget M).map (∑ x, h x)) hs).trans
            (Linear.smul_comp _ _ _ _ _ _)
  obtain ⟨u₀, hu₀⟩ := exists_hom_summand_ne_zero k R a₀.out h₀mem
  obtain ⟨u₁, hu₁⟩ := exists_hom_summand_ne_zero k R a₁.out h₁mem
  let F := summand (fun a : SimpleClass M => a.out) X' U
  obtain ⟨s₀, hs₀⟩ := hcol (u₀ ≫ biproduct.ι F a₀)
  obtain ⟨s₁, hs₁⟩ := hcol (u₁ ≫ biproduct.ι F a₁)
  have hv : s₁ • (v₀ ≫ biproduct.π F a₀) = 0 := by
    refine (Linear.smul_comp _ _ _ _ _ _).symm.trans
      ((congrArg (· ≫ biproduct.π F a₀) hs₁.symm).trans ?_)
    exact (Category.assoc _ _ _).trans
      ((congrArg (u₁ ≫ ·) (biproduct.ι_π_ne F hne.symm)).trans comp_zero)
  have hs1 : s₁ ≠ 0 := fun h0 => hu₁ (by
    refine (((congrArg (u₁ ≫ ·) (biproduct.ι_π_self F a₁)).trans (Category.comp_id u₁)).symm.trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ biproduct.π F a₁) hs₁))).trans ?_
    rw [h0]
    exact (Linear.smul_comp _ _ _ _ _ _).trans (zero_smul k _))
  refine hu₀ ((((congrArg (u₀ ≫ ·) (biproduct.ι_π_self F a₀)).trans
    (Category.comp_id u₀)).symm.trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ biproduct.π F a₀) hs₀))).trans ?_)
  exact (Linear.smul_comp _ _ _ _ _ _).trans
    ((congrArg (s₀ • ·) ((smul_eq_zero_iff_right hs1).1 hv)).trans (smul_zero s₀))

end FurtherProofs.TVRT
