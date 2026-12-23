import Canon.CategoryTheory.Bicategory.Monoidal.EndUnit
import Canon.Lemmas.TopologicalTheories.Fusion.CentreBicategory
import Canon.Lemmas.FurtherProofs.EmergentFermions.PointParticles.CellFamilies

/-!
# Endomorphisms of half-braided objects in the delooping of a fermion

## Main results

* `FurtherProofs.EmergentFermions.FermionDelooping.exists_equivariantization`: they are objects
  with an action of a group, in which one element acts by the parity of the underlying endomorphism.
-/

universe w v u

open CategoryTheory MonoidalCategory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions.FermionDelooping

open StepDelooping

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] [TensorCat.IsFusion ℂ M]
  {F : FermionLines M} {K : Type w} [Group K] {c : CentralInvolution K}

/-- **The endomorphisms of an object with a half-braiding in the delooping of a fermion.** If the
associator has signs only in its third variable, they are the objects with an action of a group, the
elements of the group being those of the delooping with their product changed by the signs. -/
theorem exists_equivariantization (hF : F.IsIsing) (hc : c.elt ≠ 1)
    {α : Bicategory.Equivalence (tensorLeftAssoc (tensor (F.steps c)))
      (tensorRightAssoc (tensor (F.steps c)))} {b : K → K → ZMod 2}
    (hα : AssociatorSigns α 0 0 fun k l _ => b k l) {MB : MonoidalBicategory (FermionDelooping F c)}
    (hMB : MB.toTensorAssociator = withAssociator α) (X : HalfBraided MB) {G : Type w} [Group G]
    {u : G} (φ : G ≃ K) (hφ : ∀ g h, φ (g * h) = c.shift (b (φ g) (φ h)) (φ g * φ h))
    (hu : ∀ g, φ (u * g) = c.elt * φ g) :
    ∃ p : ∀ f : EndMonoidal X.obj, f ⟶ f, IsParity p ∧
      Nonempty (Equivariantization ((HalfBraided.forget MB).endFunctor X) G u p) := by
  obtain ⟨S, _, _, _, _, _, _⟩ := MB
  change S = _ at hMB
  subst hMB
  obtain ⟨p, hp, hpξ⟩ := exists_parity hF hc X.obj
  have hh (x : FermionDelooping F c) : TensorCat.IsInvertible (Hom.obj (X.braiding.app x)) := by
    obtain ⟨e, he⟩ := X.braiding.isEquivalence x
    have h : Bicategory.IsEquivalence (X.braiding.braid.app x) :=
      he ▸ ⟨e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩
    exact isInvertible_obj h
  refine ⟨p, hp, ⟨?_⟩⟩
  have hT (f : X ⟶ X) (k : K) := exists_twists (hh ⟨k⟩) (mor (TwoHalfBraiding.Hom.cell f ⟨k⟩).hom)
  choose T hT using hT
  have hN (f : X ⟶ X) (k : K) : T f (c.elt * k) = T f k ≫ mor (p (TwoHalfBraiding.Hom.hom f)) := by
    refine hom_ext_lines hF hc _ fun {e} ξ => ?_
    have h := (cellNatural_iff hF hc hh (hT f)).1 (TwoHalfBraiding.Hom.natural f) 1 k ξ
    rw [c.shift_one, one_mul] at h
    rw [h, Category.assoc, hpξ, Linear.comp_smul]
  have hM (f : X ⟶ X) (k l : K) : T f (c.shift (b k l) (k * l)) = T f k ≫ T f l := by
    refine hom_ext_lines hF hc _ fun {e} ξ => ?_
    rw [← (cellMonoidal_iff hF hc hα hh (hT f)).1 (TwoHalfBraiding.Hom.monoidal f) k l ξ]
    exact (cellNatural_iff hF hc hh (hT f)).1 (TwoHalfBraiding.Hom.natural f) _ _ ξ
  have hmul (f : X ⟶ X) (g h : G) : T f (φ (g * h)) = T f (φ g) ≫ T f (φ h) := by rw [hφ, hM]
  have hone (f : X ⟶ X) : T f (φ 1) = 𝟙 _ := by
    have := (hT f (φ 1)).isIso (morIso (TwoHalfBraiding.Hom.cell f ⟨φ 1⟩)).isIso_hom (hh _)
    exact (cancel_epi (T f (φ 1))).1 ((hmul f 1 1).symm.trans (by rw [mul_one, Category.comp_id]))
  have hu₁ : φ u = c.elt * φ 1 := by rw [← hu, mul_one]
  have hu₂ : u⁻¹ = u := inv_eq_of_mul_eq_one_left (φ.injective (by
    rw [hu, hu₁, ← mul_assoc, c.mul_self, one_mul]))
  exact
    { act g f := T f (φ g⁻¹)
      act_one f := by rw [inv_one, hone]; rfl
      act_mul g h f := by rw [mul_inv_rev, hmul]; rfl
      act_parity f := by
        rw [hu₂, hu₁, hN, hone]
        exact Category.id_comp _
      naturality g f f' η :=
        ((compatible_iff (hT f _) (hT f' _) (hh _) η.1).1 (η.2 ⟨φ g⁻¹⟩)).symm
      unit g := by
        have e : T (𝟙 X) (φ g⁻¹) = 𝟙 (𝟙_ M) := (hT (𝟙 X) _).unique twists_idCell (hh _)
        exact (congrArg (_ ≫ ·) e).trans (Category.comp_id _)
      tensor g f f' := by
        have e : T (f ≫ f') (φ g⁻¹) = T f (φ g⁻¹) ⊗ₘ T f' (φ g⁻¹) :=
          (hT (f ≫ f') _).unique (twists_compCell (hT f _) (hT f' _)) (hh _)
        exact (Category.id_comp _).trans (e.trans
          ((MonoidalCategory.tensorHom_def _ _).trans (Category.comp_id _).symm))
      exists_map {f f'} η h := by
        refine ⟨⟨η, fun x => (compatible_iff (hT f x.elt) (hT f' x.elt) (hh x) η).2 ?_⟩, rfl⟩
        have e := h (φ.symm x.elt)⁻¹
        rw [inv_inv, φ.apply_symm_apply] at e
        exact e.symm
      exists_obj f ρ h₁ h₂ h₀ := by
        have hρ (g : G) : IsIso (mor (ρ g)) :=
          ⟨mor (ρ g⁻¹), by
            have e := h₂ g⁻¹ g
            rw [inv_mul_cancel, h₁] at e
            exact e.symm, by
            have e := h₂ g g⁻¹
            rw [mul_inv_cancel, h₁] at e
            exact e.symm⟩
        choose γ hγ using fun x : FermionDelooping F c => exists_cellAt (h := X.braiding.app)
          (f := f) (x := x) (hρ (φ.symm x.elt)⁻¹)
        have hγ' (k : K) : Twists (mor (γ ⟨k⟩).hom) (mor (ρ (φ.symm k)⁻¹)) := hγ ⟨k⟩
        have hn (e : ZMod 2) (k : K) {d : ZMod 2} (ξ : Hom.obj f ⟶ F.line d) :
            mor (ρ (φ.symm (c.shift e k))⁻¹) ≫ ξ =
              sign (e * d) • mor (ρ (φ.symm k)⁻¹) ≫ ξ := by
          obtain ⟨g, rfl⟩ := φ.surjective k
          obtain rfl | rfl := bit_cases e
          · rw [c.shift_zero, zero_mul, sign_zero, one_smul]
          · rw [c.shift_one, ← hu, φ.symm_apply_apply, φ.symm_apply_apply, mul_inv_rev, hu₂, h₂, h₀,
              one_mul]
            exact (congrArg (mor · ≫ ξ) (hp.natural (ρ g⁻¹)).symm).trans
              ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hpξ f ξ)).trans
                (Linear.comp_smul _ _ _ _ _ _)))
        have hm (k l : K) {d : ZMod 2} (ξ : Hom.obj f ⟶ F.line d) :
            sign (b k l * d) • mor (ρ (φ.symm (k * l))⁻¹) ≫ ξ =
              (mor (ρ (φ.symm k)⁻¹) ≫ mor (ρ (φ.symm l)⁻¹)) ≫ ξ := by
          obtain ⟨g, rfl⟩ := φ.surjective k
          obtain ⟨h, rfl⟩ := φ.surjective l
          rw [← hn, ← hφ, φ.symm_apply_apply, φ.symm_apply_apply, φ.symm_apply_apply, mul_inv_rev,
            h₂]
          rfl
        let f' : X ⟶ X := ⟨f, γ, (cellNatural_iff hF hc hh hγ').2 hn,
          (cellMonoidal_iff hF hc hα hh hγ').2 hm⟩
        refine ⟨f', Iso.refl _, fun g => ?_⟩
        have e := (hT f' (φ g⁻¹)).unique (hγ' (φ g⁻¹)) (hh _)
        rw [φ.symm_apply_apply, inv_inv] at e
        exact (Category.comp_id _).trans (e.trans (Category.id_comp _).symm) }

end FurtherProofs.EmergentFermions.FermionDelooping
