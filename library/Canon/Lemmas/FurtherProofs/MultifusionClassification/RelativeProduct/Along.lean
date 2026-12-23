/-
Base changes along super fibre functors and products over super vector spaces.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.Over
import Canon.Lemmas.TensorCat.WittGroup.SuperPresentation

/-!
# Base changes along super fibre functors

* `along X t V`: the relative tensor product of `X` over `E` and `V` over `sVect`, along `t`.
* `over Y V`: the relative tensor product over `sVect`.
* `alongToOver`: the comparison of the two.

They are functorial, and the parity of both factors acts by the parity.
-/

universe u

open CategoryTheory MonoidalCategory HigherFusion TensorCat

namespace FurtherProofs.MultifusionClassification

open RelativeProduct

variable {k : Type u} [Field k]

instance isMultifusion_superVec : IsMultifusion k (SuperVec k).1 :=
  (SuperVec.isFusion k).toIsMultifusion

instance {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    (F : C ⥤ D) [F.LaxMonoidal] : NatTrans.IsMonoidal F.leftUnitor.symm.hom :=
  inferInstanceAs (NatTrans.IsMonoidal F.leftUnitor.inv)

instance {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    (F : C ⥤ D) [F.LaxMonoidal] : NatTrans.IsMonoidal F.rightUnitor.symm.hom :=
  inferInstanceAs (NatTrans.IsMonoidal F.rightUnitor.inv)

variable [IsAlgClosed k]

section

variable {E : Type (u + 1)} [Category.{u} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [SymmetricCategory E] [IsMultifusion k E]

/-- The base change of `X` along `t : E ⥤ sVect`, over `sVect` through `V`. -/
noncomputable def along (X : CentralCat.{u, u} k (Fin 1) E) (t : SuperFiberFunctor k E)
    (V : CentralCat.{u, u} k (Fin 1) (SuperVec k).1) : CentralCat.{u, u} k (Fin 1) (SuperVec k).1 :=
  productOver X t.functor V

/-- An isomorphism of super fibre functors as one with a composite with the identity. -/
def viaIdentity {t t' : SuperFiberFunctor k E} (f : t ⟶ t') : t.functor ≅ 𝟭 E ⋙ t'.functor :=
  f.iso ≪≫ t'.functor.leftUnitor.symm

instance {t t' : SuperFiberFunctor k E} (f : t ⟶ t') : NatTrans.IsMonoidal (viaIdentity f).hom := by
  have := f.isMonoidal
  dsimp only [viaIdentity, Iso.trans_hom, Iso.symm_hom]
  infer_instance

/-- Base change is functorial. -/
noncomputable def alongMap {X X' : CentralCat.{u, u} k (Fin 1) E} (Φ : X ⟶ X')
    {t t' : SuperFiberFunctor k E} (f : t ⟶ t')
    {V V' : CentralCat.{u, u} k (Fin 1) (SuperVec k).1} (Ψ : V ⟶ V') :
    along X t V ⟶ along X' t' V' :=
  mapOver (viaIdentity f) (overIdentity Φ) Ψ

omit [IsAlgClosed k] [IsMultifusion k E] in
theorem viaIdentity_app {t t' : SuperFiberFunctor k E} (f : t ⟶ t') (e : E) :
    (viaIdentity f).hom.app e = f.iso.hom.app e := Category.comp_id _

variable {X X' X'' : CentralCat.{u, u} k (Fin 1) E} {t t' t'' : SuperFiberFunctor k E}
  {V V' V'' : CentralCat.{u, u} k (Fin 1) (SuperVec k).1}

theorem alongMap_id (X : CentralCat.{u, u} k (Fin 1) E) (t : SuperFiberFunctor k E)
    (V : CentralCat.{u, u} k (Fin 1) (SuperVec k).1) : alongMap (𝟙 X) (𝟙 t) (𝟙 V) = 𝟙 _ :=
  mapOver_id (viaIdentity (𝟙 t)) (viaIdentity_app (𝟙 t))

theorem alongMap_comp (Φ : X ⟶ X') (Φ' : X' ⟶ X'') (f : t ⟶ t') (f' : t' ⟶ t'') (Ψ : V ⟶ V')
    (Ψ' : V' ⟶ V'') :
    alongMap (Φ ≫ Φ') (f ≫ f') (Ψ ≫ Ψ') = alongMap Φ f Ψ ≫ alongMap Φ' f' Ψ' := by
  refine (Category.comp_id _).symm.trans
    ((congrArg (_ ≫ ·) (alongMap_id X'' t'' V'').symm).trans ?_)
  refine mapOver_square _ _ _ _ (square_overIdentity (Category.comp_id _)) (Category.comp_id _)
    fun e => ?_
  rw [viaIdentity_app, viaIdentity_app, viaIdentity_app, viaIdentity_app]
  exact (congrArg (_ ≫ ·) (t''.functor.map_id e)).trans ((Category.comp_id _).trans
    (Category.comp_id _))

theorem alongMap_parity (X : CentralCat.{u, u} k (Fin 1) E) (t : SuperFiberFunctor k E)
    (V : CentralCat.{u, u} k (Fin 1) (SuperVec k).1) :
    alongMap (𝟙 X) (SuperFiberFunctor.parityAction.app t) ((CentralCat.twist (parity k)).app V) =
      (CentralCat.twist (parity k)).app (along X t V) :=
  mapOver_twist (parity k) _ fun e => (viaIdentity_app _ e).trans
    ((Category.id_comp _).trans (Category.comp_id _))

end

variable {ι : Type}

/-- The product over `sVect`, over `sVect` through the second factor. -/
noncomputable def over (Y V : CentralCat.{u, u} k ι (SuperVec k).1) :
    CentralCat.{u, u} k ι (SuperVec k).1 :=
  productOver Y (𝟭 (SuperVec k).1) V

/-- The product over `sVect` is functorial. -/
noncomputable def overMap {Y Y' V V' : CentralCat.{u, u} k ι (SuperVec k).1} (Φ : Y ⟶ Y')
    (Ψ : V ⟶ V') : over Y V ⟶ over Y' V' :=
  mapOver (𝟭 (SuperVec k).1).leftUnitor.symm (overIdentity Φ) Ψ

theorem overMap_id (Y V : CentralCat.{u, u} k ι (SuperVec k).1) :
    overMap (𝟙 Y) (𝟙 V) = 𝟙 _ :=
  mapOver_id _ fun _ => rfl

theorem overMap_comp {Y Y' Y'' V V' V'' : CentralCat.{u, u} k ι (SuperVec k).1}
    (Φ : Y ⟶ Y') (Φ' : Y' ⟶ Y'') (Ψ : V ⟶ V') (Ψ' : V' ⟶ V'') :
    overMap (Φ ≫ Φ') (Ψ ≫ Ψ') = overMap Φ Ψ ≫ overMap Φ' Ψ' := by
  refine (Category.comp_id _).symm.trans ((congrArg (_ ≫ ·) (overMap_id Y'' V'').symm).trans ?_)
  exact mapOver_square (τ := fun e => Iso.refl e) _ _ _ _ (square_overIdentity (Category.comp_id _))
    (Category.comp_id _) fun e => Category.comp_id _

theorem overMap_parity (Y V : CentralCat.{u, u} k ι (SuperVec k).1) :
    overMap ((CentralCat.twist (parity k)).app Y) ((CentralCat.twist (parity k)).app V) =
      (CentralCat.twist (parity k)).app (over Y V) :=
  mapOver_twist_twist (parity k) _ (fun _ => rfl) Y V

section

variable {E : Type (u + 1)} [Category.{u} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [SymmetricCategory E] [IsMultifusion k E]

/-- The base change of a linear Gray category over `sVect` maps to the product over `sVect`. -/
noncomputable def alongToOver (t : SuperFiberFunctor k E)
    (Y V : CentralCat.{u, u} k (Fin 1) (SuperVec k).1) :
    along (restricted t.functor Y) t V ⟶ over Y V :=
  mapOver (t₁ := 𝟭 (SuperVec k).1) t.functor.rightUnitor.symm (𝟙 (restricted t.functor Y)) (𝟙 V)

theorem alongToOver_naturality {t t' : SuperFiberFunctor k E} (f : t ⟶ t')
    {Y Y' V V' : CentralCat.{u, u} k (Fin 1) (SuperVec k).1} (Φ : Y ⟶ Y') (Ψ : V ⟶ V') :
    alongMap (restrictHom t.functor Φ ≫ (restrictAlong.map f).app Y') f Ψ ≫ alongToOver t' Y' V' =
      alongToOver t Y V ≫ overMap Φ Ψ := by
  refine mapOver_square _ _ _ _ (square_restrict f.iso Φ rfl)
    ((Category.comp_id _).trans (Category.id_comp _).symm) fun e => ?_
  rw [viaIdentity_app]
  exact ((congrArg (· ≫ _) (Category.comp_id _)).trans (f.iso.hom_inv_id_app e)).trans
    (Category.comp_id _).symm

end

end FurtherProofs.MultifusionClassification
