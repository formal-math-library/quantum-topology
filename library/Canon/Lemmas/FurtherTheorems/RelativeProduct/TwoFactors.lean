import Canon.Lemmas.DeligneProduct.ExtensionIso
import Canon.Lemmas.FurtherTheorems.RelativeProduct.Glue
import Canon.Lemmas.FurtherTheorems.RelativeProduct.Legs
import Canon.Lemmas.FurtherTheorems.RelativeProduct.LocalProduct
import Canon.Lemmas.FurtherTheorems.RelativeProduct.ThreeFactors
import Canon.Lemmas.TensorCat.ModularDeligneProduct
import Canon.FurtherTheorems.RelativeProduct

/-!
# The relative product of two of three factors

Let `R` be the Deligne product of three non-degenerate braided fusion categories `M`, `N` and `Q`.
The relative product `Z` of `M` and `N` over a symmetric category `E` is obtained by condensing the
gluing algebra `A` of `E` in the Deligne product of `M` and `N`.  Condensing `A` in `R` gives the
Deligne product of `Z` and `Q`:

* `FurtherTheorems.RelativeProduct.exists_localMod`.
-/

universe v u₀ u u' u₁ u₂ u₃ u₄ u₅

open CategoryTheory MonoidalCategory Limits TensorCat TensorCat.LocalMod

namespace FurtherTheorems.RelativeProduct

variable {E : Type u₀} [Category.{v} E] [Preadditive E] [Linear ℂ E] [MonoidalCategory E]
  [SymmetricCategory E] [MonoidalPreadditive E] [MonoidalLinear ℂ E] [RightRigidCategory E]
  [IsFusion ℂ E]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C]
  {D : Type u'} [Category.{v} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
  [BraidedCategory D]
  {M : Type u₁} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [IsFusion ℂ M]
  {N : Type u₂} [Category.{v} N] [Preadditive N] [Linear ℂ N] [MonoidalCategory N]
  [BraidedCategory N] [IsFusion ℂ N]
  {Q : Type u₃} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [BraidedCategory Q] [IsFusion ℂ Q]
  {Z : Type u₄} [Category.{v} Z] [Preadditive Z] [Linear ℂ Z] [MonoidalCategory Z]
  [BraidedCategory Z] [IsFusion ℂ Z]
  {R : Type u₅} [Category.{v} R] [Preadditive R] [Linear ℂ R] [MonoidalCategory R]
  [BraidedCategory R] [MonoidalPreadditive R] [MonoidalLinear ℂ R] [IsFusion ℂ R]
  [HasFiniteBiproducts R] [HasCoequalizers R]
  [∀ X : R, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : R, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

open scoped Obj in
/-- Let `Z` be a relative product of `M` and `N`, and let `F : M ⥤ R`, `G : N ⥤ R` and `L : Q ⥤ R`
be braided functors whose images centralize each other, where `R` has the dimension of the Deligne
product of `M`, `N` and `Q`.  Then the category of local modules over the gluing algebra `A` of `F`
and `G` has the dimension of the Deligne product of `Z` and `Q`, and there are braided functors `a`
from `Z` and `b` from `Q` to it whose images centralize each other.  The functor `b` is free on `L`,
and `a` is free on `F` on the objects that come from `C`, and on `G` on those that come from `D`. -/
theorem exists_localMod (hR : HasTrivialMugerCenter R) {η : E ⥤ C} [η.Braided] {θ : E ⥤ D}
    [θ.Braided] {ι : C ⥤ M} [ι.Braided] {κ : D ⥤ N} [κ.Braided] {j : C ⥤ Z} [j.Braided] {l : D ⥤ Z}
    [l.Braided] (h : IsRelativeProduct η θ ι κ j l) (F : M ⥤ R) [F.Braided] [F.Additive]
    [F.Linear ℂ] (G : N ⥤ R) [G.Braided] [G.Additive] [G.Linear ℂ] (L : Q ⥤ R) [L.Braided]
    [L.Additive] [L.Linear ℂ] (hFG : ∀ x y, Centralize (F.obj x) (G.obj y))
    (hFL : ∀ x y, Centralize (F.obj x) (L.obj y)) (hGL : ∀ x y, Centralize (G.obj x) (L.obj y))
    (hd : FPdimCat ℂ R = FPdimCat ℂ M * FPdimCat ℂ N * FPdimCat ℂ Q) :
    HasTrivialMugerCenter Z ∧ ∃ (A : R) (_ : MonObj A) (_ : IsCommMonObj A)
      (_ : IsFusion ℂ (LocalMod A)) (a : Z ⥤ LocalMod A) (_ : a.Braided) (_ : a.Additive)
      (_ : a.Linear ℂ) (b : Q ⥤ LocalMod A) (_ : b.Braided) (_ : b.Additive) (_ : b.Linear ℂ),
      FPdimCat ℂ (LocalMod A) = FPdimCat ℂ Z * FPdimCat ℂ Q ∧
      (∀ x y, Centralize (a.obj x) (b.obj y)) ∧
      IsFreeOn L A b ∧ IsFreeOn (ι ⋙ F) A (j ⋙ a) ∧ IsFreeOn (κ ⋙ G) A (l ⋙ a) ∧
      IsGlue ((η ⋙ ι ⋙ F).prod (θ ⋙ κ ⋙ G) ⋙ tensor R) A := by
  obtain ⟨⟨_, _, _, _, _, _, _⟩, ⟨_, _, _, _, _, _, _⟩, ⟨_, hM, _, _, _, _, _⟩,
    ⟨_, hN, _, _, _, _, _⟩, P, _, _, _, _, _, _, _, _, _, _, T, _, hT, hb, A, _, _, hA, hg, H, _,
    _, _, _, ⟨u, _, hu⟩, w, _, hw⟩ := h
  have hP : IsFusion ℂ P := hT.isFusion
  have := hT.hasFiniteBiproducts
  obtain ⟨Φ, _, _, _, e, _⟩ := hT.exists_braided_extension_iso hb F G hFG
  have hs (y : Q) (X : P) : Centralize (Φ.obj X) (L.obj y) :=
    centralize_obj_of_isDeligneProduct hT Φ e (fun x => hFL x y) (fun x => hGL x y) X
  have hs' (y : Q) : Centralize (L.obj y) (Φ.obj A) := (hs y A).symm
  let _ : RigidCategory P := IsMultitensor.rigidCategory ℂ P
  have hPm : HasTrivialMugerCenter P := hasTrivialMugerCenter_of_isDeligneProduct hT hb hM hN
  have := LocalMod.isFusion_of_isNondegenerate ℂ hPm hA
  have := LocalMod.isFusion_of_isNondegenerate ℂ hR (isCondensable_obj hPm Φ hA)
  have hZ : IsBraidedEquivalent ℂ Z (LocalMod A) :=
    ⟨H, inferInstance, IsTensorFunctor.of_isEquivalence H, inferInstance⟩
  let K := Published.LocalModule.map Φ A
  let _ : K.Braided := Published.LocalModule.mapBraided Φ hA.2.1
  let _ := Functor.constUnitMonoidalB C (D := N)
  let _ := Functor.constUnitMonoidalB D (D := M)
  have h5 : IsFreeOn (Functor.prod' ι ((Functor.const C).obj (𝟙_ N)) ⋙ T) A (j ⋙ H) :=
    ⟨u ≫ (Functor.associator j H (forget A)).inv, inferInstance, fun d => isIso_comp_id_act (hu d)⟩
  have h5' : IsFreeOn (Functor.prod' ((Functor.const D).obj (𝟙_ M)) κ ⋙ T) A (l ⋙ H) :=
    ⟨w ≫ (Functor.associator l H (forget A)).inv, inferInstance, fun d => isIso_comp_id_act (hw d)⟩
  obtain ⟨i, _⟩ := exists_prod'_const_iso ι T
  obtain ⟨i', _⟩ := exists_const_prod'_iso κ T
  have h6 : IsFreeOn (ι ⋙ fstFunctor T) A (j ⋙ H) := h5.of_iso_left i
  have h7 : IsFreeOn (κ ⋙ sndFunctor T) A (l ⋙ H) := h5'.of_iso_left i'
  obtain ⟨f, _⟩ := exists_fstFunctor_comp_iso e
  obtain ⟨g, _⟩ := exists_sndFunctor_comp_iso e
  let f' : ι ⋙ F ≅ (ι ⋙ fstFunctor T) ⋙ Φ :=
    Functor.isoWhiskerLeft ι f ≪≫ (Functor.associator ι (fstFunctor T) Φ).symm
  have : NatTrans.IsMonoidal f'.hom := inferInstanceAs (NatTrans.IsMonoidal
    (Functor.whiskerLeft ι f.hom ≫ (Functor.associator ι (fstFunctor T) Φ).inv))
  let g' : κ ⋙ G ≅ (κ ⋙ sndFunctor T) ⋙ Φ :=
    Functor.isoWhiskerLeft κ g ≪≫ (Functor.associator κ (sndFunctor T) Φ).symm
  have : NatTrans.IsMonoidal g'.hom := inferInstanceAs (NatTrans.IsMonoidal
    (Functor.whiskerLeft κ g.hom ≫ (Functor.associator κ (sndFunctor T) Φ).inv))
  let e₁ : (η ⋙ ι ⋙ F).prod (θ ⋙ κ ⋙ G) ⋙ tensor R ≅
      (η ⋙ ι).prod (θ ⋙ κ) ⋙ F.prod G ⋙ tensor R := Iso.refl _
  have : NatTrans.IsMonoidal e₁.hom := by constructor <;> simp [e₁]
  let e₂ := e₁ ≪≫ Functor.isoWhiskerLeft _ e.symm ≪≫ (Functor.associator _ T Φ).symm
  have : NatTrans.IsMonoidal e₂.hom :=
    inferInstanceAs (NatTrans.IsMonoidal (e₁.hom ≫ Functor.whiskerLeft _ e.inv ≫
      (Functor.associator _ T Φ).inv))
  refine ⟨hZ.hasTrivialMugerCenter_iff.2 (LocalMod.hasTrivialMugerCenter ℂ hPm hA), Φ.obj A,
    inferInstance, inferInstance, inferInstance, H ⋙ K, inferInstance, inferInstance, inferInstance,
    freeFunctor L hs', inferInstance, inferInstance, inferInstance, ?_,
    fun X Y => (centralize_free (hs' Y) (hs Y _).symm).symm, .free hs',
    ((h6.map hA.2.1 Φ).of_iso_left f').of_iso_right (Functor.associator j H K),
    ((h7.map hA.2.1 Φ).of_iso_left g').of_iso_right (Functor.associator l H K),
    (isGlue_of_isGluingAlgebra (η ⋙ ι) (θ ⋙ κ) T hT hg).map Φ e₂
      (CanonicalAlgebra.isBilinear_pairFunctor (η ⋙ ι) (θ ⋙ κ) hT) (isBilinear_prod_tensor _ _)⟩
  rw [FPdimCat_eq_of_isTensorEquivalent ℂ hZ.isTensorEquivalent]
  exact FPdimCat_localMod_obj hPm hR Φ hA (by rw [hd, hT.FPdimCat_eq_mul])

end FurtherTheorems.RelativeProduct
