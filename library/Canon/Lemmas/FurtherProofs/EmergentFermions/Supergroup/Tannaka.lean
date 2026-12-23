/-
Tannaka duality for super fibre functors of the representations of a finite group.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.PointParticles.Equivariantization
import Canon.Lemmas.FurtherProofs.EmergentFermions.Supergroup.FibreFunctor

/-!
# Tannaka duality for super fibre functors

The representations of a finite group `G`, with the exchange of tensor factors signed by a central
element `u`, are the super vector spaces with an action of `G` in which `u` acts by the parity. This
holds for the underlying super vector spaces of every super fibre functor, and the monoidal
automorphisms of the functor are the elements of `G`.

## Main results

* `FurtherProofs.EmergentFermions.exists_spaceAct_eq`: the automorphisms of the underlying vector
  spaces.
* `FurtherProofs.EmergentFermions.exists_equivariantization`: **Tannaka duality for super fibre
  functors**.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal TensorCat HigherFusion

universe u

namespace FurtherProofs.EmergentFermions

variable {k : Type u} [Field k] {G : Type u} [Group G]

/-- The action of a group element on the underlying spaces of the representations. -/
def spaceAct (k : Type u) [Field k] (g : G) : space k G ⟶ space k G where
  app X := (Action.ρ X g).hom
  naturality _ _ f := congrArg (·.hom) (f.comm g).symm

instance (g : G) : NatTrans.IsMonoidal (spaceAct k g) where
  unit := rfl
  tensor _ _ := rfl

/-- The unit of the group acts by the identity. -/
theorem spaceAct_one : spaceAct k (1 : G) = 𝟙 _ :=
  NatTrans.ext (funext fun X => congrArg (·.hom) (map_one (Action.ρ X)))

/-- A product of elements of the group acts by the composite. -/
theorem spaceAct_mul (g h : G) : spaceAct k (g * h) = spaceAct k h ≫ spaceAct k g :=
  NatTrans.ext (funext fun X => congrArg (·.hom) (map_mul (Action.ρ X) g h))

/-- The monoidal automorphisms of the underlying spaces are the elements of the group. -/
theorem exists_spaceAct_eq [Finite G] (σ : space k G ≅ space k G) [hσ : NatTrans.IsMonoidal σ.hom] :
    ∃ g : G, σ.hom = spaceAct k g := by
  let η : Aut (TannakaDuality.FiniteGroup.forget k G) :=
    LaxMonoidalFunctor.isoOfComponents (fun X => ObjectProperty.isoMk _ (σ.app X))
      (fun f => ObjectProperty.hom_ext _ (σ.hom.naturality f))
      (ObjectProperty.hom_ext _ hσ.unit) fun X Y => ObjectProperty.hom_ext _ (hσ.tensor X Y)
  obtain ⟨g, hg⟩ := TannakaDuality.FiniteGroup.equivHom_surjective η
  exact ⟨g, NatTrans.ext (funext fun X => congr(($hg).hom.hom.app X |>.hom).symm)⟩

/-- **Tannaka duality for super fibre functors**: a super fibre functor of the representations of a
finite group identifies them with the super vector spaces with an action of the group in which the
central element acts by the parity, and the group with the automorphisms of the functor. -/
theorem exists_equivariantization [IsAlgClosed k] [CharZero k] [Finite G] {u : G}
    {hu : u ∈ Subgroup.center G} (hu2 : u * u = 1) (F : FDRep k G ⥤ (SuperVec k).1) [F.Monoidal]
    [F.Additive] [F.Linear k] (hF : ∀ X Y, μ F X Y ≫ F.map (FDRep.superBraiding u hu X Y) =
      (β_ (F.obj X) (F.obj Y)).hom ≫ μ F Y X) :
    ∃ t : Equivariantization F G u fun V => (HigherFusion.parity k).toIdInvolution.app V,
      ∀ σ : F ≅ F, NatTrans.IsMonoidal σ.hom → ∃ g, ∀ X, σ.hom.app X = t.act g X := by
  obtain ⟨W, _, _, hW, hfull, h⟩ := exists_superSpace k
  obtain ⟨hp, κ, hκ⟩ := h hu2 F hF
  -- the action of the group on the underlying spaces lifts
  let ρ (g : G) : space k G ≅ space k G :=
    { hom := spaceAct k g
      inv := spaceAct k g⁻¹
      hom_inv_id := by rw [← spaceAct_mul, inv_mul_cancel, spaceAct_one]
      inv_hom_id := by rw [← spaceAct_mul, mul_inv_cancel, spaceAct_one] }
  let ξ (g : G) : F ⋙ W ≅ F ⋙ W := κ ≪≫ ρ g ≪≫ κ.symm
  have hξ (g : G) : NatTrans.IsMonoidal (ξ g).hom := by
    dsimp only [ξ, ρ, Iso.trans_hom, Iso.symm_hom]
    infer_instance
  have h1 (g : G) := exists_monoidal_iso_of_whiskerRight W (ξ g)
    (fun X => hfull _ (by
      rw [← hp]
      exact (ξ g).hom.naturality _))
    fun X => hfull _ (by
      rw [← hp]
      exact (ξ g).inv.naturality _)
  choose a ha ha' using h1
  have hκ' {X : (SuperVec k).1} {Y : FDRep k G} {f g : X ⟶ F.obj Y}
      (h : W.map f ≫ κ.hom.app Y = W.map g ≫ κ.hom.app Y) : f = g :=
    W.map_injective ((cancel_mono (κ.hom.app Y)).1 h)
  have h2 (g : G) (X : FDRep k G) : W.map ((a g).hom.app X) ≫ κ.hom.app X =
      κ.hom.app X ≫ (spaceAct k g).app X := by
    rw [ha']
    simp [ξ, ρ]
  have h3 {X Y : FDRep k G} (f : X ⟶ Y) : W.map (F.map f) ≫ κ.hom.app Y =
      κ.hom.app X ≫ (space k G).map f := κ.hom.naturality f
  let t : Equivariantization F G u fun V => (HigherFusion.parity k).toIdInvolution.app V :=
    { act := fun g X => (a g).hom.app X
      act_one := fun X => hκ' (by
        rw [h2, spaceAct_one, W.map_id, Category.id_comp]
        exact Category.comp_id _)
      act_mul := fun g h X => hκ' (by
        rw [h2, W.map_comp, Category.assoc, h2, reassoc_of% h2, spaceAct_mul]
        rfl)
      act_parity := fun X => hκ' (by
        rw [h2, ← hp, h3]
        rfl)
      naturality := fun g _ _ f => (a g).hom.naturality f
      unit := fun g => (ha g).unit
      tensor := fun g X Y => (ha g).tensor X Y
      exists_map := fun {X Y} φ hφ => by
        let f : X ⟶ Y :=
          { hom := ObjectProperty.homMk (κ.inv.app X ≫ W.map φ ≫ κ.hom.app Y)
            comm := fun g => ObjectProperty.hom_ext _ ((cancel_epi (κ.hom.app X)).1 (by
              have h4 := congrArg (W.map · ≫ κ.hom.app Y) (hφ g)
              rw [W.map_comp, W.map_comp, Category.assoc, Category.assoc, h2] at h4
              have h5 {Z : ModuleCat k} (b : W.obj (F.obj X) ⟶ Z) :
                  κ.hom.app X ≫ κ.inv.app X ≫ b = b := κ.hom_inv_id_app_assoc X b
              change κ.hom.app X ≫ (spaceAct k g).app X ≫ κ.inv.app X ≫ W.map φ ≫ κ.hom.app Y =
                κ.hom.app X ≫ (κ.inv.app X ≫ W.map φ ≫ κ.hom.app Y) ≫ (spaceAct k g).app Y
              rw [Category.assoc, Category.assoc, h5, h4, ← reassoc_of% h2, h5])) }
        exact ⟨f, hκ' ((h3 f).trans (κ.hom_inv_id_app_assoc X _))⟩
      exists_obj := fun V ρ h₁ h₂ h₀ => by
        let Y : FDRep k G :=
          { V := ⟨W.obj V, hW V⟩
            ρ :=
              { toFun := fun g => ObjectProperty.homMk (W.map (ρ g))
                map_one' := ObjectProperty.hom_ext _ ((congrArg W.map h₁).trans (W.map_id V))
                map_mul' := fun g h =>
                  ObjectProperty.hom_ext _ ((congrArg W.map (h₂ g h)).trans (W.map_comp _ _)) } }
        have h4 : (spaceAct k u).app Y = W.map ((HigherFusion.parity k).toIdInvolution.app V) :=
          congrArg W.map h₀
        obtain ⟨i, hi⟩ := hfull (X := F.obj Y) (Y := V) (κ.hom.app Y) (by
          rw [← h4, ← hp]
          exact h3 _)
        obtain ⟨j, hj⟩ := hfull (X := V) (Y := F.obj Y) (κ.inv.app Y) (by
          rw [← h4, ← hp]
          exact κ.inv.naturality (FDRep.parity u hu Y))
        let e : F.obj Y ≅ V := ⟨i, j, W.map_injective (by
          rw [W.map_comp, hi, hj, W.map_id]
          exact κ.hom_inv_id_app Y), W.map_injective (by
          rw [W.map_comp, hi, hj, W.map_id]
          exact κ.inv_hom_id_app Y)⟩
        refine ⟨Y, e, fun g => W.map_injective ?_⟩
        rw [W.map_comp, W.map_comp, show W.map e.hom = κ.hom.app Y from hi]
        exact h2 g Y }
  refine ⟨t, fun σ hσ => ?_⟩
  let τ : space k G ≅ space k G := κ.symm ≪≫ Functor.isoWhiskerRight σ W ≪≫ κ
  have : NatTrans.IsMonoidal τ.hom := by
    dsimp only [τ, Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom]
    infer_instance
  obtain ⟨g, hg⟩ := exists_spaceAct_eq τ
  refine ⟨g, fun X => hκ' ((Eq.trans ?_ (h2 g X).symm))⟩
  rw [← hg]
  exact (κ.hom_inv_id_app_assoc X _).symm

end FurtherProofs.EmergentFermions
