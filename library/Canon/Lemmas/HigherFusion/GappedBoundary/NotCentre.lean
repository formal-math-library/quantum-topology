/-
Braided categories with two simple objects that are centres of no multifusion category.
-/
import Canon.Lemmas.Center.InductionDimension
import Canon.Lemmas.CategoryTheory.TensorInverse
import Canon.Lemmas.SemisimpleAbelian.Fusion
import Canon.Lemmas.TensorCat.ComponentCenter
import Canon.Lemmas.TensorCat.ComponentFusion
import Canon.Lemmas.TensorCat.Functor
import Canon.Lemmas.TensorCat.KongZheng.FullyFaithful.UnitSplit
import Canon.Lemmas.TensorCat.LeftRightDual
import Canon.Lemmas.TensorCat.SimpleUnit
import Canon.Lemmas.TensorCat.UnitComponentFamily
import Canon.Lemmas.TensorCat.VecG.Semion
import Canon.Lemmas.TensorCat.VecG.SingleBraiding
import Canon.Lemmas.TensorCat.VecG.DirectSum
import Canon.Lemmas.TensorCat.VecG.Grading
import Canon.TensorCat.Functor

/-!
# A modular category that is the centre of no multifusion category

A braided fusion category whose simple objects are the unit and one object `g` with `g ⊗ g ≅ 𝟙`
and with nontrivial braiding of `g` with itself is braided equivalent to the Drinfeld centre of
no multifusion category; the unit of the multifusion category need not be simple.

For a component `U` of the unit of `M` there are two cases.  If the image of `g` receives a
nonzero morphism from `U`, its restriction to the component of `U` is the unit, so its
self-braiding is trivial.  Otherwise the induction of `U` to the centre is a retract of the
unit, so receives one line of morphisms from `U`, while it has independent ones from the
summands of the unit and of any simple constituent of the restriction of `g`.

* `HigherFusion.not_isBraidedEquivalent_drinfeldCenter_of_two_simples`: the general fact.
* `HigherFusion.not_isBraidedEquivalent_drinfeldCenter_semion`: the semion category, which is
  modular (`TensorCat.VecG.isModular_semion`), is an example.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open TensorCat TensorCat.ComponentCenter CenterInduction

universe w v₁ u₁ v u

noncomputable section

namespace HigherFusion

/-- An object of a centre whose underlying object is the unit has trivial self-braiding. -/
theorem halfBraiding_self_eq_id_of_iso_unit {D : Type u} [Category.{v} D] [MonoidalCategory D]
    (T : Center D) (φ : T.1 ≅ 𝟙_ D) : (T.2.β T.1).hom = 𝟙 _ := by
  have hn := T.2.naturality φ.hom
  rw [HalfBraiding.β_unit_hom] at hn
  have key : T.1 ◁ φ.hom ≫ (ρ_ T.1).hom = φ.hom ▷ T.1 ≫ (λ_ T.1).hom := by
    rw [← cancel_mono φ.hom, Category.assoc, Category.assoc, ← rightUnitor_naturality,
      ← leftUnitor_naturality, whisker_exchange_assoc, unitors_equal]
  rw [reassoc_of% key, Iso.hom_inv_id, Category.comp_id] at hn
  rw [← cancel_mono (φ.hom ▷ T.1), Category.id_comp]
  exact hn.symm

section Component

variable {M : Type u} [Category.{v} M] [MonoidalCategory M] {U : M} (R : Retract U (𝟙_ M))

/-- On the component of `U` the idempotent of `U` acts as the identity. -/
theorem act_eq_id {Y : M} (hY : componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i) Y) :
    act R Y = 𝟙 Y :=
  ((componentSubcategory_iff_unitor Y).1 hY).2

/-- The action of the idempotent is natural. -/
theorem act_naturality {X Y : M} (f : X ⟶ Y) : f ≫ act R Y = act R X ≫ f := by
  rw [← proj_incl, ← proj_incl, proj_naturality_assoc, incl_naturality, Category.assoc]

/-- A morphism out of an object of the component is determined by its part in the component. -/
theorem comp_proj_incl {Z Y : M} (hZ : componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i) Z)
    (f : Z ⟶ Y) : f ≫ proj R Y ≫ incl R Y = f := by
  rw [proj_incl, act_naturality, act_eq_id R hZ, Category.id_comp]

end Component

section Summand

variable {M : Type u} [Category.{v} M] [Preadditive M] [MonoidalCategory M] [MonoidalPreadditive M]

/-- An object of the component has a nonzero morphism from `U` to its conjugate of `U`, for
every right dual. -/
theorem exists_hom_summand_ne_zero (k : Type w) [Field k] [Linear k M] [MonoidalLinear k M]
    [IsMultifusion k M] [RigidCategory M] {U : M} (R : Retract U (𝟙_ M)) (X : M)
    [Simple X] (hX : componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i) X) :
    ∃ f : U ⟶ Xᘁ ⊗ U ⊗ X, f ≠ 0 := by
  obtain ⟨ψ⟩ := IsMultifusion.nonempty_iso_of_exactPairing k X Xᘁ (ᘁX)
  let _ : ExactPairing (Xᘁ) X := exactPairingCongrLeft ψ
  let i₁ : X ⊗ U ≅ X := ⟨X ◁ R.i ≫ (ρ_ X).hom, (ρ_ X).inv ≫ X ◁ R.r,
    componentSubcategory_rightUnitor_hom_inv R X,
    componentSubcategory_rightUnitor_inv_hom R hX⟩
  let i₂ : U ⊗ X ≅ X := ⟨R.i ▷ X ≫ (λ_ X).hom, (λ_ X).inv ≫ R.r ▷ X,
    componentSubcategory_leftUnitor_hom_inv R X,
    componentSubcategory_leftUnitor_inv_hom R hX⟩
  refine ⟨Semisimple.tensorLeftHomLinearEquiv (k := k) U Xᘁ X (U ⊗ X) (i₁.hom ≫ i₂.inv),
    fun h0 => id_nonzero X ?_⟩
  have h1 : i₁.hom ≫ i₂.inv = 0 := (LinearEquiv.map_eq_zero_iff _).1 h0
  have h2 : i₁.hom = 0 := by
    rw [← Category.comp_id i₁.hom, ← i₂.inv_hom_id, ← Category.assoc, h1, zero_comp]
  rw [← i₁.inv_hom_id, h2, comp_zero]

end Summand

section Main

variable {k : Type w} [Field k] [IsAlgClosed k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [IsFusion k C]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalCategory M]
  [MonoidalPreadditive M] [MonoidalLinear k M] [IsMultifusion k M]

omit [IsAlgClosed k] [IsMultifusion k M] in
/-- A morphism out of the induction of `U` is zero as soon as `U` has no nonzero morphism to
the underlying object of its target. -/
theorem induction_hom_eq_zero {ι : Type*} [Fintype ι] {X : ι → M} (X' : ι → M)
    [∀ i, ExactPairing (X i) (X' i)] [RigidCategory M] (h : IsSplitSemisimple k X) {U : M}
    [HasBiproduct (summand X X' U)] {Y : DrinfeldCenter M}
    (hY : ∀ f : U ⟶ (DrinfeldCenter.forget M).obj Y, f = 0)
    (Ψ : (show DrinfeldCenter M from induction X' U h) ⟶ Y) : Ψ = 0 :=
  (inductionHomEquiv X' h (show Center M from Y)).injective ((hY _).trans (hY _).symm)

/-- **Two simple objects with nontrivial self-braiding.** A braided fusion category whose simple
objects are the unit and an object `g` with `g ⊗ g ≅ 𝟙`, with nontrivial braiding of `g` with
itself, is braided equivalent to the Drinfeld centre of no multifusion category. -/
theorem not_isBraidedEquivalent_drinfeldCenter_of_two_simples (g : C) (e : g ⊗ g ≅ 𝟙_ C)
    (hsimple : ∀ X : C, Simple X → Nonempty (X ≅ 𝟙_ C) ∨ Nonempty (X ≅ g))
    (hbr : (β_ g g).hom ≠ 𝟙 (g ⊗ g)) :
    ¬ IsBraidedEquivalent k C (DrinfeldCenter M) := by
  classical
  rintro ⟨E, hEb, hE, hEe⟩
  have hEadd : E.Additive := hE.additive
  have hElin : E.Linear k := hE.linear
  let _ : RigidCategory M := IsMultitensor.rigidCategory k M
  have : HasKernels M := IsLocallyFinite.hasKernels k M
  have h1C : 𝟙 (𝟙_ C) ≠ 0 := fun h => one_ne_zero (α := k)
    ((IsFusion.unit_end (k := k) (C := C)).1 (by
      rw [map_one, map_zero]
      exact h))
  obtain ⟨n, c, -, hsum, -⟩ := exists_fin_unitComponent k (C := M)
  have hn : Nonempty (Fin n) := by
    by_contra hn
    have : IsEmpty (Fin n) := not_nonempty_iff.1 hn
    have h0 : 𝟙 (𝟙_ M) = 0 := by
      rw [← hsum, Finset.univ_eq_empty, Finset.sum_empty]
    refine h1C (E.map_injective ?_)
    rw [E.map_id, E.map_zero]
    have hU : 𝟙 (𝟙_ (DrinfeldCenter M)) = 0 := (DrinfeldCenter.forget M).map_injective (by
      rw [CategoryTheory.Functor.map_id, (DrinfeldCenter.forget M).map_zero]
      exact h0)
    have hz : IsZero (E.obj (𝟙_ C)) :=
      ((IsZero.iff_id_eq_zero _).2 hU).of_iso (Functor.Monoidal.εIso E).symm
    exact hz.eq_of_src _ _
  obtain ⟨j⟩ := hn
  obtain ⟨U, R, hUsimple⟩ : ∃ (U : M) (_ : Retract U (𝟙_ M)), Simple U :=
    ⟨_, (c j).retract, (c j).simple_obj k⟩
  have hA : IsFusion k (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory :=
    isFusion_component k R hUsimple
  have : HasKernels (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory :=
    IsLocallyFinite.hasKernels k _
  have hUmem := componentSubcategory_retract R
  let γ : DrinfeldCenter M := E.obj g
  let eγ : γ ⊗ γ ≅ 𝟙_ (DrinfeldCenter M) :=
    Functor.Monoidal.μIso E g g ≪≫ E.mapIso e ≪≫ (Functor.Monoidal.εIso E).symm
  let eW : (restrict R).obj γ ⊗ (restrict R).obj γ ≅ 𝟙_ _ :=
    Functor.Monoidal.μIso (restrict R) γ γ ≪≫ (restrict R).mapIso eγ ≪≫
      (Functor.Monoidal.εIso (restrict R)).symm
  have hA1 : Simple (𝟙_ (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory) :=
    IsFusion.simple_unit k _
  have hWsimple : Simple ((restrict R).obj γ) := simple_of_tensorIso_unit eW eW
  by_cases hγ : ∀ f : U ⟶ (DrinfeldCenter.forget M).obj γ, f = 0
  swap
  · obtain ⟨f, hf⟩ := not_forall.1 hγ
    let f' : 𝟙_ _ ⟶ (restrict R).obj γ := ObjectProperty.homMk (f ≫ proj R _)
    have hf' : f' ≠ 0 := by
      intro h
      have h' : f ≫ proj R _ = 0 := congrArg (fun t => t.hom) h
      exact hf (by rw [← comp_proj_incl R hUmem f, reassoc_of% h', zero_comp])
    have : IsIso f' := isIso_of_hom_simple hf'
    let G : C ⥤ DrinfeldCenter (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory :=
      E ⋙ componentCenter R
    have hGb : (β_ (G.obj g) (G.obj g)).hom = 𝟙 _ := Center.ext _ _
      (halfBraiding_self_eq_id_of_iso_unit
        (show Center _ from G.obj g) (asIso f').symm)
    have hGmap : G.map (β_ g g).hom = 𝟙 _ := by
      rw [Functor.map_braiding, hGb, Category.id_comp, Functor.Monoidal.δ_μ]
    obtain ⟨s, hs⟩ : ∃ s : k, (β_ g g).hom = s • 𝟙 (g ⊗ g) := by
      obtain ⟨s, hs⟩ := (IsFusion.unit_end (k := k) (C := C)).2 (e.inv ≫ (β_ g g).hom ≫ e.hom)
      refine ⟨s, ?_⟩
      rw [← cancel_epi e.inv, ← cancel_mono e.hom, Category.assoc, ← hs]
      simp [Algebra.algebraMap_eq_smul_one]
    rw [hs, G.map_smul, G.map_id] at hGmap
    have hne : 𝟙 (G.obj (g ⊗ g)) ≠ 0 := by
      intro h
      have h' : IsZero (G.obj (g ⊗ g)) := (IsZero.iff_id_eq_zero _).2 h
      have h'' : IsZero (𝟙_ (DrinfeldCenter
          (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory)) :=
        h'.of_iso ((Functor.Monoidal.εIso G) ≪≫ G.mapIso e.symm)
      exact id_nonzero (𝟙_ (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory)
        (congrArg ((DrinfeldCenter.forget _).map ·) ((IsZero.iff_id_eq_zero _).1 h''))
    refine hbr ?_
    have hs1 : s = 1 := by
      by_contra h1
      refine hne ((smul_eq_zero_iff_right (sub_ne_zero.2 h1)).1 ?_)
      rw [sub_smul, hGmap, one_smul, sub_self]
    rw [hs, hs1, one_smul]
  · -- a simple constituent `s` of the restriction of `γ`, not isomorphic to `U`
    have hW0 : 𝟙 ((DrinfeldCenter.forget M).obj γ ⊗ U) ≠ 0 := fun h =>
      id_nonzero ((restrict R).obj γ) (ObjectProperty.hom_ext _ h)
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
      rcases hsimple (Z x) (hZ x) with ⟨⟨z⟩⟩ | ⟨⟨z⟩⟩
      · obtain ⟨s, hs⟩ := hπ (eT.inv ≫ E.map (eZ.hom ≫ d.π x ≫ z.hom) ≫
          (Functor.Monoidal.εIso E).inv)
        refine ⟨s • ((Functor.Monoidal.εIso E).hom ≫ E.map (z.inv ≫ d.ι x ≫ eZ.inv) ≫ eT.hom), ?_⟩
        rw [Linear.comp_smul, ← Linear.smul_comp, ← hs]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
        simp [Functor.map_comp]
      · have h0 := induction_hom_eq_zero X' hX hγ
          (eT.inv ≫ E.map (eZ.hom ≫ d.π x ≫ z.hom) : I ⟶ γ)
        refine ⟨0, ?_⟩
        have hfac : eT.inv ≫ E.map (eZ.hom ≫ (d.π x ≫ d.ι x) ≫ eZ.inv) ≫ eT.hom =
            (eT.inv ≫ E.map (eZ.hom ≫ d.π x ≫ z.hom)) ≫ E.map (z.inv ≫ d.ι x ≫ eZ.inv) ≫
              eT.hom := by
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

end Main

section Semion

open TensorCat.VecG groupCohomology groupCohomology.mulAbelianCocycles₃

/-- The semion category, a modular category, is braided equivalent to the Drinfeld centre of no
multifusion category over `ℂ`. -/
theorem not_isBraidedEquivalent_drinfeldCenter_semion (M : Type u) [Category.{v} M]
    [Preadditive M] [Linear ℂ M] [MonoidalCategory M] [MonoidalPreadditive M]
    [MonoidalLinear ℂ M] [IsMultifusion ℂ M] :
    ¬ IsBraidedEquivalent ℂ (VecG ℂ (toCocycle semion)) (DrinfeldCenter M) := by
  have : IsFusion ℂ (VecG ℂ (toCocycle semion)) := VecG.isFusion
  let e1 : single ℂ (toCocycle semion) (genTwo * genTwo) ≅ 𝟙_ _ :=
    eqToIso (by rw [genTwo_mul_genTwo]; rfl)
  refine not_isBraidedEquivalent_drinfeldCenter_of_two_simples
    (single ℂ (toCocycle semion) genTwo) (singleTensorIso genTwo genTwo ≪≫ e1) (fun X hX => ?_) ?_
  · obtain ⟨i, hi⟩ := exists_iso_single_of_simple X
    rcases eq_one_or_eq_genTwo (X.deg i) with hg | hg
    · exact Or.inl ⟨(asIso (incl X i)).symm ≪≫ eqToIso (by rw [hg]; rfl)⟩
    · exact Or.inr ⟨(asIso (incl X i)).symm ≪≫ eqToIso (by rw [hg])⟩
  · rw [braiding_hom_single_self, semion_braid, if_pos ⟨rfl, rfl⟩]
    intro h
    have h' : (Complex.I - 1) • 𝟙 (single ℂ (toCocycle semion) genTwo ⊗ single ℂ _ genTwo) = 0 := by
      rw [sub_smul, one_smul, sub_eq_zero]
      exact h
    rcases smul_eq_zero.1 h' with h1 | h1
    · simp [Complex.ext_iff] at h1
    · exact id_single_tensor_single_ne_zero _ _ h1

end Semion

end HigherFusion
