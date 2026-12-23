import Canon.BraidedDualizability.BrFusDuals.Proofs.Objects.FiniteEquivalence
import Canon.BraidedDualizability.BrFusDuals.Proofs.Objects.Transfer
import Canon.Bridge.Proofs.Export.Category.CentreFullyFaithful
import Canon.Lemmas.FurtherProofs.WittPowers.Proofs.Corner.Absorbing
import Canon.Lemmas.TensorCat.Component

/-!
# Multifusion categories with a Morita trivial product

`FurtherProofs.WittPowers.nonempty_iso_of_absorbing`: let the product of two multifusion
categories `C` and `D` over an algebraically closed field be Morita equivalent to the vector spaces.
Then a simple object of `C` that absorbs a simple direct summand `U` of the unit on both sides is
isomorphic to `U`.

An equivalence with the vector spaces gives a finite semisimple category on which the product acts
so that its morphisms are the natural transformations of the actions. There a simple direct summand
of the unit is non-zero on a single simple object.
-/

open CategoryTheory Limits MonoidalCategory PrTensor
open Canon.Bridge.PrTensorCells BraidedDualizability.Objects
open MonoidalLeftAction MonoidalRightAction

namespace FurtherProofs.WittPowers

universe u

attribute [local instance] MonoidalCategory.selfLeftAction MonoidalCategory.selRightfAction
  Canon.BimoduleCategory.regular

variable {k : Type u} [Field k]

section Vect

variable {Q : Canon.TensorCat.{u, u, u + 1} k}
  {N : Canon.TensorCatBimodule (Canon.BraidedTensorCat.vect k).toTensorCat Q}

/-- Natural families of morphisms between two right actions are linear over the vector spaces. -/
theorem app_comp_middle {t t' : Q.carrier} (θ : ∀ n : N.carrier, n ⊙ᵣ t ⟶ n ⊙ᵣ t')
    (hθ : ∀ {n n' : N.carrier} (f : n ⟶ n'), f ⊵ᵣ t ≫ θ n' = θ n ≫ f ⊵ᵣ t')
    (V : (Canon.BraidedTensorCat.vect k).carrier) (n : N.carrier) :
    θ (V ⊙ₗ n) ≫ (Canon.BimoduleCategory.middle k V n t').hom =
      (Canon.BimoduleCategory.middle k V n t).hom ≫ V ⊴ₗ θ n := by
  let F : (Canon.BraidedTensorCat.vect k).carrier ⥤ N.carrier :=
    MonoidalLeftAction.actionRight (Canon.BraidedTensorCat.vect k).carrier n ⋙
      MonoidalRightAction.actionRight N.carrier t
  let G : (Canon.BraidedTensorCat.vect k).carrier ⥤ N.carrier :=
    MonoidalLeftAction.actionRight (Canon.BraidedTensorCat.vect k).carrier (n ⊙ᵣ t')
  let η₁ : F ⟶ G :=
    { app := fun V ↦ θ (V ⊙ₗ n) ≫ (Canon.BimoduleCategory.middle k V n t').hom
      naturality := fun V V' f ↦ by
        change (f ⊵ₗ n) ⊵ᵣ t ≫ θ (V' ⊙ₗ n) ≫ _ = (θ (V ⊙ₗ n) ≫ _) ≫ f ⊵ₗ (n ⊙ᵣ t')
        rw [reassoc_of% hθ (f ⊵ₗ n), Canon.BimoduleCategory.middle_naturality_left,
          Category.assoc] }
  let η₂ : F ⟶ G :=
    { app := fun V ↦ (Canon.BimoduleCategory.middle k V n t).hom ≫ V ⊴ₗ θ n
      naturality := fun V V' f ↦ by
        change (f ⊵ₗ n) ⊵ᵣ t ≫ _ ≫ V' ⊴ₗ θ n = (_ ≫ V ⊴ₗ θ n) ≫ f ⊵ₗ (n ⊙ᵣ t')
        rw [reassoc_of% Canon.BimoduleCategory.middle_naturality_left (k := k) f n t,
          Category.assoc, MonoidalLeftAction.action_exchange] }
  refine congr_app (Canon.CocontinuousModule.natTrans_ext (G := F) (G' := G)
    ((N.isCocontinuousLinear_left' n).comp (N.isCocontinuousLinear_right t))
    (η := η₁) (θ := η₂) ?_) V
  change θ (𝟙_ (Canon.BraidedTensorCat.vect k).carrier ⊙ₗ n) ≫
    (Canon.BimoduleCategory.middle k (𝟙_ (Canon.BraidedTensorCat.vect k).carrier) n t').hom =
    (Canon.BimoduleCategory.middle k (𝟙_ (Canon.BraidedTensorCat.vect k).carrier) n t).hom ≫
      𝟙_ (Canon.BraidedTensorCat.vect k).carrier ⊴ₗ θ n
  rw [← cancel_mono (MonoidalLeftAction.actionUnitIso (C := (Canon.BraidedTensorCat.vect k).carrier)
      (n ⊙ᵣ t')).hom, Category.assoc, Category.assoc, Canon.BimoduleCategory.triangle_left, ← hθ,
    ← MonoidalLeftAction.actionUnitIso_hom_naturality,
    reassoc_of% Canon.BimoduleCategory.triangle_left (k := k) n t]

variable {M : Canon.TensorCatBimodule Q (Canon.BraidedTensorCat.vect k).toTensorCat}
  {T₁ : Canon.BimoduleBalancedFunctor k Q.carrier (Canon.BraidedTensorCat.vect k).carrier Q.carrier
    M.carrier N.carrier Q.carrier}
  {T₂ : Canon.BimoduleBalancedFunctor k (Canon.BraidedTensorCat.vect k).carrier Q.carrier
    (Canon.BraidedTensorCat.vect k).carrier N.carrier M.carrier
      (Canon.BraidedTensorCat.vect k).carrier}

/-- In a tensor category inverse to the vector spaces, a non-zero object absorbing a simple summand
of the unit on both sides has a non-zero morphism to it. -/
theorem exists_hom_ne_zero_of_composite [IsAlgClosed k]
    (hT₁ : T₁.toBalancedFunctor.IsBalancedDeligneKellyProduct)
    (hT₂ : T₂.toBalancedFunctor.IsBalancedDeligneKellyProduct)
    (hQ : Canon.IsAbelianCategory Q.carrier)
    (hN : ∃ h : Canon.IsAbelianCategory N.carrier,
      letI := h.abelian; Canon.IsIndFiniteSemisimple k N.carrier)
    {e t : Q.carrier} (r : Retract e (𝟙_ Q.carrier)) (he : Simple e) (ht : ¬ IsZero t)
    (h₁ : Nonempty (t ≅ e ⊗ t)) (h₂ : Nonempty (t ≅ t ⊗ e)) : ∃ g : t ⟶ e, g ≠ 0 := by
  obtain ⟨iN, hN⟩ := hN
  let _ := iN.abelian
  let _ := hQ.abelian
  refine exists_hom_ne_zero_of_absorbing (k := k) (N := N.carrier)
    N.isCocontinuousLinear_right N.isCocontinuousLinear_right' (fun q q' θ ↦ ?_)
    (fun q q' g hg ↦ ?_) r he ht h₁ h₂
  · obtain ⟨g, hg⟩ := Canon.BimoduleBalancedFunctor.exists_represents hT₁ (fun n ↦ θ.app n)
      (fun f ↦ θ.naturality f) (app_comp_middle _ fun f ↦ θ.naturality f)
    exact ⟨g, fun n ↦ eq_of_whisker hT₂ hT₁ fun m ↦
      (cancel_epi (T₁.rightIso m n q).hom).1 ((hg m n).symm.trans
        (Canon.BimoduleBalancedFunctor.Represents.actionHomRight g m n))⟩
  · have h₀ (n : N.carrier) : n ⊴ᵣ g = n ⊴ᵣ (0 : q ⟶ q') :=
      have := (N.isCocontinuousLinear_right' n).additive
      (hg n).trans ((MonoidalRightAction.actionLeft Q.carrier n).map_zero q q').symm
    refine (Canon.BimoduleBalancedFunctor.Represents.actionHomRight g).unique hT₁ ?_
    rw [funext h₀]
    exact .actionHomRight 0

include M N in
/-- A tensor category inverse to the vector spaces is not zero. -/
theorem not_isZero_unit_of_composite
    (hT₂ : T₂.toBalancedFunctor.IsBalancedDeligneKellyProduct) : ¬ IsZero (𝟙_ Q.carrier) := by
  intro h
  have hn (n : N.carrier) : IsZero n :=
    have := (N.isCocontinuousLinear_right' n).additive
    ((MonoidalRightAction.actionLeft Q.carrier n).map_isZero h).of_iso
      (MonoidalRightAction.actionUnitIso n).symm
  have := (Canon.BraidedTensorCat.vect k).isLocallyPresentable
  have h₁ := hT₂.hom_ext
    ((Canon.BraidedTensorCat.vect k).isCocontinuousLinear_tensorRight (𝟙_ _))
    ((Canon.BraidedTensorCat.vect k).isCocontinuousLinear_tensorRight (𝟙_ _))
    (fun x ↦ 𝟙 _) (fun x ↦ 0) (fun u ↦ by simp) (fun u ↦ by simp)
    (fun n m ↦ by
      have := (hT₂.isCocontinuousBilinear.cocontinuousLinear_right m).additive
      have := ((Canon.BraidedTensorCat.vect k).isCocontinuousLinear_tensorRight (𝟙_ _)).additive
      exact ((tensorRight (𝟙_ (Canon.BraidedTensorCat.vect k).carrier)).map_isZero
        ((T₂.toFunctor.flip.obj m).map_isZero (hn n))).eq_of_src _ _)
    (𝟙_ (Canon.BraidedTensorCat.vect k).carrier)
  have h₂ : IsZero (𝟙_ (ModuleCat.{u} k)) :=
    ((IsZero.iff_id_eq_zero _).2 h₁).of_iso (λ_ (𝟙_ (ModuleCat.{u} k))).symm
  exact not_subsingleton k (ModuleCat.subsingleton_of_isZero h₂)

end Vect

/-- A non-zero morphism between pure tensors gives a non-zero morphism between the first factors. -/
theorem exists_hom_ne_zero_of_product {C D E : TensCat k} (T : TensCat.Product C D E)
    (hC : ∃ h : Canon.IsAbelianCategory C.carrier,
      letI := h.abelian; Canon.IsIndFiniteSemisimple k C.carrier)
    (hD : ∃ h : Canon.IsAbelianCategory D.carrier,
      letI := h.abelian; Canon.IsIndFiniteSemisimple k D.carrier)
    {x U : C.carrier} {y : D.carrier} [IsFinitelyPresentable.{u} y]
    {g : T.functor.obj (x, y) ⟶ T.functor.obj (U, y)} (hg : g ≠ 0) : ∃ f : x ⟶ U, f ≠ 0 := by
  obtain ⟨iC, hC⟩ := hC
  obtain ⟨iD, hD⟩ := hD
  let _ := iC.abelian
  let _ := iD.abelian
  have := (tens C).isLocallyPresentable
  have := Canon.IsIndFiniteSemisimple.hasCoproducts (k := k) (M := C.carrier)
  have := Canon.IsIndFiniteSemisimple.hasCoproducts (k := k) (M := D.carrier)
  have h := (BraidedDualizability.tensProduct T).isDeligneKellyProduct
  by_contra! hf
  obtain ⟨r, a, b, hab⟩ := h.exists_eq_sum (m := x) (m' := U) (n := y) (n' := y) g
  refine hg (hab.trans (Finset.sum_eq_zero fun i _ ↦ ?_))
  have := (h.isCocontinuousBilinear.cocontinuousLinear_right y).additive
  have h₀ : ((Functor.curry.obj (BraidedDualizability.tensProduct T).box).map (a i)).app y = 0 := by
    rw [hf (a i)]
    exact ((Functor.curry.obj (BraidedDualizability.tensProduct T).box).flip.obj y).map_zero x U
  rw [h₀, zero_comp]

/-- A direct summand of the unit object is idempotent. -/
def retractUnitIso {C : Type*} [Category* C] [MonoidalCategory C] {U : C} (r : Retract U (𝟙_ C)) :
    U ≅ U ⊗ U where
  hom := (λ_ U).inv ≫ r.r ▷ U
  inv := r.i ▷ U ≫ (λ_ U).hom
  hom_inv_id :=
    TensorCat.componentSubcategory_leftUnitor_inv_hom r (TensorCat.componentSubcategory_retract r)
  inv_hom_id := TensorCat.componentSubcategory_leftUnitor_hom_inv r U

/-- A non-zero object of a semisimple category has a simple direct summand. -/
theorem exists_simple_retract {D : Type (u + 1)} [Category.{u} D] [Abelian D] [Linear k D]
    [Canon.IsIndFiniteSemisimple k D] {X : D} (hX : ¬ IsZero X) :
    ∃ (V : D) (_ : Retract V X), Simple V := by
  obtain ⟨ι, f, c, hf, ⟨hc⟩, ⟨a⟩⟩ := Canon.IsIndFiniteSemisimple.exists_simple_cofan (k := k) X
  obtain h | ⟨⟨i⟩⟩ := isEmpty_or_nonempty ι
  · refine absurd ((IsZero.iff_id_eq_zero _).2 ?_) hX
    rw [← a.inv_hom_id, Cofan.IsColimit.hom_ext hc a.hom 0 fun i ↦ h.elim i, comp_zero]
  · exact ⟨f i, ⟨c.inj i ≫ a.hom, a.inv ≫ Canon.cofanProj hc i, by
      simp [Canon.inj_cofanProj_self]⟩, hf i⟩

variable {C D E : CentralAlg (BrTensCat.vect k) (BrTensCat.vect k)}

/-- Let the product of the multifusion categories `C` and `D` be Morita equivalent to the vector
spaces. A simple object of `C` absorbing a simple direct summand `U` of the unit on both sides is
isomorphic to `U`. -/
theorem nonempty_iso_of_absorbing [IsAlgClosed k]
    (T : TensCat.Product C.toTensCat D.toTensCat E.toTensCat)
    (hC : (alg C).IsMultifusion) (hD : (alg D).IsMultifusion)
    (h : AreFiniteEquivalent (alg E) (alg (CentralAlg.regular (BrTensCat.vect k))))
    {U : C.carrier} (r : Retract U (𝟙_ C.carrier)) (hU : Simple U) {x : C.carrier} (hx : Simple x)
    (h₁ : Nonempty (x ≅ U ⊗ x)) (h₂ : Nonempty (x ≅ x ⊗ U)) : Nonempty (x ≅ U) := by
  obtain ⟨e, -, iN, hN⟩ := h
  obtain ⟨T₁, hT₁, -, -⟩ := e.hom_inv
  obtain ⟨T₂, hT₂, -, -⟩ := e.inv_hom
  obtain ⟨iC, hC⟩ := hC
  obtain ⟨iD, hD⟩ := hD
  let _ := iC.abelian
  let _ := iD.abelian
  have := Canon.IsIndFiniteSemisimple.hasCoproducts (k := k) (M := C.carrier)
  have := Canon.IsIndFiniteSemisimple.hasCoproducts (k := k) (M := D.carrier)
  have hT := (BraidedDualizability.tensProduct T).isDeligneKellyProduct
  obtain ⟨iE, hE⟩ := Export.CopowerSemisimple.exists_isIndFiniteSemisimple hT
  let _ := iE.abelian
  have hE₀ := not_isZero_unit_of_composite (M := e.hom.toTensorCatBimodule)
    (N := e.inv.toTensorCatBimodule) hT₂
  let _ := T.monoidal
  let ε := Functor.Monoidal.εIso T.functor
  obtain ⟨V, rV, hV⟩ := exists_simple_retract (k := k) (X := 𝟙_ D.carrier) fun h ↦ hE₀ <| by
    have := (hT.isCocontinuousBilinear.cocontinuousLinear_left (𝟙_ C.carrier)).additive
    exact (((Functor.curry.obj T.functor).obj (𝟙_ C.carrier)).map_isZero h).of_iso ε
  have hxV : Simple (T.functor.obj (x, V)) := (hT.simple_obj x V :)
  have hUV : Simple (T.functor.obj (U, V)) := (hT.simple_obj U V :)
  let r' : Retract (U, V) (𝟙_ (C.carrier × D.carrier)) :=
    { i := (r.i, rV.i)
      r := (r.r, rV.r)
      retract := Prod.ext r.retract rV.retract }
  obtain ⟨g, hg⟩ := exists_hom_ne_zero_of_composite hT₁ hT₂ iE ⟨iN, hN⟩
    (e := T.functor.obj (U, V)) (t := T.functor.obj (x, V))
    ((r'.map T.functor).trans (.ofIso ε.symm)) hUV (Simple.not_isZero _)
    (h₁.map fun i ↦ T.functor.mapIso (Iso.prod i (retractUnitIso rV)) ≪≫
      (Functor.Monoidal.μIso T.functor (U, V) (x, V)).symm)
    (h₂.map fun i ↦ T.functor.mapIso (Iso.prod i (retractUnitIso rV)) ≪≫
      (Functor.Monoidal.μIso T.functor (x, V) (U, V)).symm)
  have := Canon.IsIndFiniteSemisimple.isFinitelyPresentable_simple (k := k) V hV
  obtain ⟨f, hf⟩ := exists_hom_ne_zero_of_product T ⟨iC, inferInstance⟩ ⟨iD, inferInstance⟩ hg
  have := isIso_of_hom_simple hf
  exact ⟨asIso f⟩

end FurtherProofs.WittPowers
