import Canon.Lemmas.FurtherProofs.EmergentFermions.Classes.Pseudofunctor
import Canon.Lemmas.FurtherProofs.EmergentFermions.Recognition.PointEndomorphisms

/-!
# From the delooping of an Ising category to a fusion 2-category with a fermion

The simple objects of a fusion 2-category whose line operators are the identity and a fermion form a
group with a central involution. The delooping of an Ising category over this group maps to the
2-category by equivalences of the categories of 1-morphisms. Its objects go to all simple objects,
and products go to tensor products.

## Main results

* `FurtherProofs.EmergentFermions.exists_delooping_pseudofunctor`
-/

universe w₁ v₁ u₁ w v u

open CategoryTheory MonoidalCategory Limits Bicategory HigherFusion
open scoped CategoryTheory.Prod

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] [TensorCat.IsFusion ℂ M]
  {F : FermionLines M}

/-- Objects that differ by the involution are not equivalent in the delooping of an Ising
category. -/
theorem FermionDelooping.not_isEquivalence {K : Type w} [Group K] {c : CentralInvolution K}
    (hF : F.IsIsing) (hc : c.elt ≠ 1) {x y : FermionDelooping F c} (h : y.elt = c.elt * x.elt)
    (f : x ⟶ y) : ¬ IsEquivalence f := by
  have h₁ := TensorCat.simple_unit_of_isSemisimple ℂ (C := M)
  rintro ⟨g, ⟨η⟩, ⟨ε⟩⟩
  let η' : StepDelooping.Hom.obj f ⊗ StepDelooping.Hom.obj g ≅ 𝟙_ M :=
    (StepDelooping.forget x x).mapIso η.symm
  let ε' : StepDelooping.Hom.obj g ⊗ StepDelooping.Hom.obj f ≅ 𝟙_ M :=
    (StepDelooping.forget y y).mapIso ε
  let ψ := F.mul (CharTwo.add_self_eq_zero 1) ≪≫ F.unit.symm
  have hf := simple_of_tensorIso_unit η' ε'
  have hψf := simple_of_tensorIso_unit (tensorIsoUnitTensor ψ η') (tensorIsoUnitTensor ε' ψ)
  obtain ⟨e, he, h'⟩ := (StepDelooping.Hom.isStep f).resolve_left (Simple.not_isZero _)
  obtain rfl : e = 1 := c.eq_of_shift_eq hc (h'.symm.trans (h.trans (c.shift_one _).symm))
  obtain ⟨σ, -, -, hσ⟩ := hF
  have key (X : M) (hX : Simple X) (hX₁ : F.HasCharge 1 X) : Nonempty (X ≅ σ) := by
    refine (hσ X hX).resolve_left fun ⟨a, ⟨i⟩⟩ => zero_ne_one (α := ZMod 2) ?_
    exact ((F.hasCharge_line a).of_retract (.ofIso i)).eq hX₁ (Simple.not_isZero _)
  obtain ⟨i⟩ := key _ hf he
  obtain ⟨j⟩ := key _ hψf (by simpa using (F.hasCharge_line 1).tensor he)
  exact F.isEmpty_iso.false ((MonoidalCategory.rightUnitor _).symm ≪≫
    MonoidalCategory.whiskerLeftIso _ η'.symm ≪≫ (MonoidalCategory.associator _ _ _).symm ≪≫
      MonoidalCategory.whiskerRightIso (j ≪≫ i.symm) _ ≪≫ η')

/-- A pseudofunctor that is an equivalence on 1-morphisms reflects equivalence of objects. -/
theorem exists_isEquivalence_of_map {A : Type u₁} [Bicategory.{w₁, v₁} A] {D : Type u}
    [Bicategory.{w, v} D] (P : A ⥤ᵖ D) [∀ x y, (P.mapFunctor x y).IsEquivalence] {x y : A}
    {u : P.obj x ⟶ P.obj y} (hu : IsEquivalence u) : ∃ f : x ⟶ y, IsEquivalence f := by
  obtain ⟨v, ⟨η⟩, ⟨ε⟩⟩ := hu
  let i := (P.mapFunctor x y).objObjPreimageIso u
  let j := (P.mapFunctor y x).objObjPreimageIso v
  exact ⟨_, (P.mapFunctor y x).objPreimage v,
    ⟨(P.mapFunctor x x).preimageIso (P.mapId x ≪≫ η ≪≫ whiskerRightIso i.symm v ≪≫
      whiskerLeftIso _ j.symm ≪≫ (P.mapComp _ _).symm)⟩,
    ⟨(P.mapFunctor y y).preimageIso (P.mapComp _ _ ≪≫ whiskerLeftIso _ i ≪≫
      whiskerRightIso j u ≪≫ ε ≪≫ (P.mapId y).symm)⟩⟩

theorem nonempty_equivalence {D : Type u₁} [Bicategory.{w₁, v₁} D] {a b : D} :
    Equivalent D a b → Nonempty (Bicategory.Equivalence a b)
  | ⟨_, _, ⟨η⟩, ⟨ε⟩⟩ => ⟨.mkOfAdjointifyCounit η ε⟩

variable {D : Type u₁} [Bicategory.{w₁, v₁} D] [∀ a b : D, Preadditive (a ⟶ b)]
  [∀ a b : D, Linear ℂ (a ⟶ b)] {MD : MonoidalBicategory D}

/-- **The delooping of a fermion maps to a fusion 2-category with a fermion.** -/
theorem exists_delooping_pseudofunctor (hD : IsFusionTwoCategory ℂ MD)
    {Ψ : MD.tensorUnit.unit ⟶ MD.tensorUnit.unit} (hΨ : IsFermion Ψ)
    (hs : ∀ θ, (MD.tensorUnit.endSwap θ Ψ Ψ).hom = -𝟙 (Ψ ≫ Ψ)) (hF : F.IsIsing) :
    ∃ (K : Type) (_ : Group K) (_ : Finite K) (c : CentralInvolution K)
      (P : FermionDelooping F c ⥤ᵖ D), c.elt ≠ 1 ∧ (∀ x y, (P.mapFunctor x y).IsEquivalence) ∧
        P.LocallyLinear ℂ ∧
        (∀ x y, Nonempty (Bicategory.Equivalence (MD.tensorObj (P.obj x) (P.obj y))
          (P.obj ((StepDelooping.tensor (F.steps c)).obj (x, y))))) ∧
        Nonempty (Bicategory.Equivalence MD.tensorUnit.unit (P.obj ⟨1⟩)) ∧
        ∀ X : D, Simple (𝟙 X) → ∃ x, Nonempty (Bicategory.Equivalence X (P.obj x)) := by
  have := hD.isLinear.toLocallyLinear
  have hB := hD.isFiniteSemisimpleTwoCategory
  obtain ⟨θ⟩ := nonempty_unitorsIso MD
  have := isFusion_endUnit hD
  let _ := UnitBraiding.endSwapBraided MD.tensorUnit θ
  have hS : IsSoleFermion (C := EndMonoidal MD.tensorUnit.unit) Ψ :=
    ⟨hΨ.simple, hΨ.isEmpty_iso, hΨ.square, hs θ, hΨ.iso_of_simple⟩
  have hA := hS.isCompletelyAnisotropic ℂ
  obtain ⟨K, _, _, X, c₀, h₁, -, h₃, h₄, h₅, hc₁, hcc, hcen, hX, -⟩ :=
    exists_group_of_lines hD θ hA (orbitLines hD θ hA hΨ.isEmpty_iso hΨ.square hΨ.iso_of_simple)
      (hS.exists_isTannakian ℂ)
  let c : CentralInvolution K := ⟨c₀, hcc, hcen⟩
  have hc : c.elt ≠ 1 := hc₁
  have hE (x : FermionDelooping F c) : ∃ (E : EndMonoidal x ⥤ EndMonoidal (X x.elt))
      (_ : E.Monoidal), E.IsEquivalence ∧ E.Additive ∧ E.Linear ℂ := by
    let _ := FermionDelooping.endBraided x
    have := FermionDelooping.isFusion_end hc x
    obtain ⟨E, _, hE, _⟩ := (FermionDelooping.isSoleFermion_loop hF hc x).isBraidedEquivalent
      (k := ℂ) hS
    have := hE.additive
    have := hE.linear
    have := h₁ x.elt
    have := isEquivalence_orbit_of_simple hD θ hA (X x.elt)
    have := isLinear_regular ℂ hD.isLinear
    have := Reduction.orbitFunctor_additive (k := ℂ) (ModuleTwoCategory.regular MD) (X x.elt)
    have := Reduction.orbitFunctor_linear (k := ℂ) (ModuleTwoCategory.regular MD) (X x.elt)
    exact ⟨E ⋙ orbit MD (X x.elt), inferInstance, inferInstance, inferInstance, inferInstance⟩
  choose E _ _ hE using hE
  have : Linear.HomFinite ℂ M := ⟨TensorCat.IsLocallyFinite.finite_hom⟩
  have := (TensorCat.linearIsFiniteSemisimple_of_isFiniteAbelian ℂ M).1.toHasFiniteBiproducts
  have := hasZeroObject_of_hasFiniteBiproducts M
  have (a b : D) : IsSemisimpleCategory (a ⟶ b) := (hB.isFiniteSemisimple a b).1
  have : LocallyPointed D := ⟨fun a b => hasZeroObject_of_hasFiniteBiproducts (a ⟶ b)⟩
  have hI (γ δ : K ⧸ c.subgroup) (f : X (FermionDelooping.point F γ).elt ⟶
      X (FermionDelooping.point F δ).elt) (h : γ ≠ δ) : IsZero f := by
    by_contra hf
    rw [← FermionDelooping.cls_point (F := F) γ, ← FermionDelooping.cls_point (F := F) δ] at h
    refine h (((hX _ _).1 ⟨f, hf⟩).elim
      (fun h => congrArg (QuotientGroup.mk (s := c.subgroup)) h.symm) fun h => ?_)
    exact (c.mk_shift 1 _).symm.trans (congrArg (QuotientGroup.mk (s := c.subgroup))
      ((c.shift_one _).trans h.symm))
  obtain ⟨P, hP, hP₁, hP₂⟩ := exists_pseudofunctor_of_points ℂ (R := FermionDelooping.point F)
    FermionDelooping.cls_point (FermionDelooping.exists_pointRetraction hF)
    (FermionDelooping.isIdempotentComplete_hom hc) FermionDelooping.isZero_of_cls_ne
    (fun a b => inferInstance) hB.separableMonadsSplit hI fun γ => E (FermionDelooping.point F γ)
  have hPI (γ : K ⧸ c.subgroup) : Equivalent D (P.obj (FermionDelooping.point F γ))
      (X (FermionDelooping.point F γ).elt) := by
    obtain ⟨e⟩ := hP₁ γ
    exact equivalent_symm ⟨e.hom, e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩
  have hPX (x : FermionDelooping F c) : Equivalent D (P.obj x) (X x.elt) := by
    obtain ⟨e, he⟩ := FermionDelooping.exists_shift_of_cls_eq
      (FermionDelooping.cls_point (F := F) (FermionDelooping.cls x))
    obtain rfl | rfl := bit_cases e
    · have hx : x = FermionDelooping.point F (FermionDelooping.cls x) :=
        congrArg StepDelooping.mk (he.trans (c.shift_zero _))
      rw [hx]
      exact hPI _
    · have : Simple (𝟙 x) := (FermionDelooping.isFermion_loop hF hc x).simple_id
      have : Simple (P.map (𝟙 x)) := simple_obj (P.mapFunctor x x) (𝟙 x)
      obtain ⟨g, hg⟩ := h₃ (P.obj x) (Simple.of_iso (P.mapId x).symm)
      obtain ⟨σ, hσ, hσ₁, -⟩ := id hF
      let s : FermionDelooping.point F (FermionDelooping.cls x) ⟶ x := ⟨σ, .inr ⟨1, hσ₁, he⟩⟩
      have : Simple s := (FermionDelooping.simple_iff s).2 hσ
      have : Simple (P.map s) := simple_obj (P.mapFunctor _ x) s
      obtain rfl | rfl := (hX _ g).1 (exists_not_isZero_of_equivalent ℂ (hPI _) hg
        ⟨P.map s, Simple.not_isZero _⟩)
      · obtain ⟨u, hu⟩ := equivalent_trans (hPI _) (equivalent_symm hg)
        obtain ⟨f, hf⟩ := exists_isEquivalence_of_map P hu
        exact absurd hf (FermionDelooping.not_isEquivalence hF hc (he.trans (c.shift_one _)) f)
      · rwa [he, c.shift_one]
  refine ⟨K, inferInstance, inferInstance, c, P, hc, hP, hP₂ fun γ => hE _, fun x y => ?_, ?_,
    fun Y hY => ?_⟩
  · exact nonempty_equivalence (equivalent_trans (equivalent_tensor MD (hPX x) (hPX y))
      (equivalent_trans (h₄ _ _) (equivalent_symm (hPX _))))
  · exact nonempty_equivalence (equivalent_trans h₅ (equivalent_symm (hPX _)))
  · obtain ⟨g, hg⟩ := h₃ Y hY
    exact ⟨⟨g⟩, nonempty_equivalence (equivalent_trans hg (equivalent_symm (hPX _)))⟩

end FurtherProofs.EmergentFermions

end
