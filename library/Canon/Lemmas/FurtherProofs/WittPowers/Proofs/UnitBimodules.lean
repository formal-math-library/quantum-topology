/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.BraidedDualizability.BrFus.Proofs.Closure.Products
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.BasePoint.VectCells
import Canon.BraidedDualizability.BrFusDuals.Proofs.Objects.LabelEquiv
import Canon.BraidedDualizability.BrFusDuals.Proofs.TwoCells.Simples
import Canon.Lemmas.BraidedDualizability.VectRelativeProduct
import Canon.Lemmas.FurtherProofs.WittPowers.UnitLabels
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Restrict.VectLinearRight

/-!
# Invertible bimodule categories over the vector spaces

Over an algebraically closed field, let `M ⊠ N` be the category of vector spaces, for finite
semisimple categories `M` and `N`.  Then `M` has one simple object up to isomorphism, since any two
nonzero objects `r ⊠ n` have a nonzero morphism between them, so `M` is the category of vector
spaces.

## Main results

* `FurtherProofs.WittPowers.twoClass_eq_id`: an invertible 2-endomorphism of the identity of the
  vector spaces is the identity.
-/

universe v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor HigherCat Simplicial Opposite
  NUpleSimplicialSpace BraidedDualizability BraidedDualizability.Reading

open scoped MonoidalLeftAction MonoidalRightAction

noncomputable section

namespace FurtherProofs.WittPowers

attribute [local instance] Cardinal.fact_isRegular_aleph0

variable {k : Type u} [Field k]

section Category

variable {M : Type (u + 1)} [Category.{u} M] [Abelian M] [Linear k M]
  [Canon.IsIndFiniteSemisimple k M]

/-- **A category with one simple object is that of vector spaces**: a cocontinuous functor that
carries the line to the simple object is an equivalence. -/
theorem isEquivalence_of_unique_simple [IsAlgClosed k] {F : ModuleCat.{u} k ⥤ M}
    (hF : PrTensor.IsCocontinuousLinear k F) {r : M} [Simple r]
    (e : F.obj (𝟙_ (ModuleCat.{u} k)) ≅ r) (hr : ∀ s : M, Simple s → Nonempty (s ≅ r)) :
    F.IsEquivalence := by
  have := hF.1
  have := hF.2.1
  have := hF.2.2
  have := Canon.IsIndFiniteSemisimple.hasCoproducts (k := k) (M := M)
  have hline : ∀ S : ModuleCat.{u} k, Simple S → Nonempty (S ≅ 𝟙_ (ModuleCat.{u} k)) := by
    intro S hS
    have := isSimpleModule_of_simple S
    have := IsSimpleModule.nontrivial k S
    obtain ⟨x, hx⟩ := exists_ne (0 : S)
    exact ⟨(LinearEquiv.ofBijective (LinearMap.toSpanSingleton k S x)
      ⟨smul_left_injective k hx, IsSimpleModule.toSpanSingleton_surjective k hx⟩).symm.toModuleIso⟩
  have hobj : ∀ S : ModuleCat.{u} k, Simple S → Nonempty (F.obj S ≅ r) := fun S hS =>
    (hline S hS).map fun a => F.mapIso a ≪≫ e
  have : F.EssSurj := ⟨fun Y => by
    obtain ⟨ι, f, inj, hf, ⟨hc⟩⟩ := TwoCells.exists_simple_cofan_on k Y
    let U : ι → ModuleCat.{u} k := fun _ => 𝟙_ _
    let a : ∀ i, F.obj (U i) ≅ f i := fun i => e ≪≫ (hr (f i) (hf i)).some.symm
    exact ⟨∐ U, ⟨preservesColimitIso F (Discrete.functor U) ≪≫
      HasColimit.isoOfNatIso (Discrete.natIso fun i => a i.as :
        Discrete.functor U ⋙ F ≅ Discrete.functor f) ≪≫
      (colimit.isColimit (Discrete.functor f)).coconePointUniqueUpToIso hc⟩⟩⟩
  refine TwoCells.isEquivalence_of_simples k F (fun S hS => ?_) (fun S T hS hT _ => ?_)
    fun S hS f => ?_
  · obtain ⟨a⟩ := hobj S hS
    exact Simple.of_iso a
  · obtain ⟨a⟩ := hline S hS
    obtain ⟨b⟩ := hline T hT
    exact ⟨a ≪≫ b.symm⟩
  · obtain ⟨a⟩ := hobj S hS
    have := Simple.of_iso a
    have := Canon.IsIndFiniteSemisimple.finiteDimensional_hom (k := k) _ _ this this
    obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id k f
    exact ⟨c • 𝟙 S, by rw [F.map_smul, F.map_id, hc]⟩

include k in
/-- A category with a nonzero object has a simple object. -/
theorem exists_simple {X : M} (hX : ¬ IsZero X) : ∃ s : M, Simple s := by
  obtain ⟨ι, f, inj, hf, ⟨hc⟩⟩ := TwoCells.exists_simple_cofan_on k X
  rcases isEmpty_or_nonempty ι with h | ⟨⟨i⟩⟩
  · refine absurd ((IsZero.iff_id_eq_zero X).2 (Cofan.IsColimit.hom_ext hc _ _ fun i => ?_)) hX
    exact isEmptyElim i
  · exact ⟨f i, hf i⟩

variable {N Q : Type (u + 1)} [Category.{u} N] [Abelian N] [Linear k N]
  [Canon.IsIndFiniteSemisimple k N] [Category.{u} Q] [Abelian Q] [Linear k Q]
  [Canon.IsIndFiniteSemisimple k Q]

/-- **A factor of a product whose nonzero objects have nonzero morphisms between them** has one
simple object. -/
theorem exists_unique_simple {T : M ⥤ N ⥤ Q} (hT : Canon.IsDeligneKellyProduct k T) {q : Q}
    (hq : ¬ IsZero q) (hQ : ∀ X Y : Q, ¬ IsZero X → ¬ IsZero Y → ∃ f : X ⟶ Y, f ≠ 0) :
    ∃ r : M, Simple r ∧ ∀ s : M, Simple s → Nonempty (s ≅ r) := by
  have := Canon.IsIndFiniteSemisimple.hasColimits k (M := M)
  have := Canon.IsIndFiniteSemisimple.hasCoproducts (k := k) (M := M)
  have := Canon.IsIndFiniteSemisimple.hasCoproducts (k := k) (M := N)
  have : IsLocallyPresentable.{u} M := Canon.IsIndFiniteSemisimple.isLocallyPresentable k
  have hT1 := fun x => (hT.isCocontinuousBilinear.cocontinuousLinear_right x).additive
  have hT2 := fun x => (hT.isCocontinuousBilinear.cocontinuousLinear_left x).additive
  obtain ⟨s, hs⟩ := exists_simple (k := k) hq
  obtain ⟨m, n, -, -, ⟨ρ⟩⟩ := hT.exists_retract_simple s
  have hmn : ¬ IsZero ((T.obj m).obj n) := fun h =>
    id_nonzero s (by rw [← ρ.retract, h.eq_of_tgt ρ.i 0, zero_comp])
  obtain ⟨r, hr⟩ := exists_simple (k := k) fun h => hmn ((T.flip.obj n).map_isZero h)
  obtain ⟨n₀, hn₀⟩ := exists_simple (k := k) fun h => hmn ((T.obj m).map_isZero h)
  have := Canon.IsIndFiniteSemisimple.isFinitelyPresentable_simple (k := k) n₀ hn₀
  refine ⟨r, hr, fun s hs => ?_⟩
  obtain ⟨f, hf⟩ := hQ _ _ (hT.not_isZero_obj (Simple.not_isZero s) (Simple.not_isZero n₀))
    (hT.not_isZero_obj (Simple.not_isZero r) (Simple.not_isZero n₀))
  obtain ⟨l, x, y, rfl⟩ := hT.exists_eq_sum f
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hf
  have hx : x i ≠ 0 := fun h => hi (by
    rw [h, show (T.map (0 : s ⟶ r)).app n₀ = 0 from (T.flip.obj n₀).map_zero _ _, zero_comp])
  have := isIso_of_hom_simple hx
  exact ⟨asIso (x i)⟩

omit [Abelian M] [Canon.IsIndFiniteSemisimple k M] in
/-- In a category equivalent to that of vector spaces nonzero objects have nonzero morphisms between
them. -/
theorem exists_ne_zero_of_isEquivalence [Preadditive M] (Φ : M ⥤ ModuleCat.{u} k) [Φ.IsEquivalence]
    {X Y : M} (hX : ¬ IsZero X) (hY : ¬ IsZero Y) : ∃ f : X ⟶ Y, f ≠ 0 := by
  have key : ∀ {Z : M}, ¬ IsZero Z → ∃ v : Φ.obj Z, v ≠ 0 := fun {Z} hZ => by
    by_contra! h
    have : Subsingleton (Φ.obj Z) := ⟨fun a b => (h a).trans (h b).symm⟩
    exact hZ ((IsZero.iff_id_eq_zero Z).2 (Φ.map_injective
      ((ModuleCat.isZero_of_subsingleton (Φ.obj Z)).eq_of_src _ _)))
  obtain ⟨v, hv⟩ := key hX
  obtain ⟨w, hw⟩ := key hY
  obtain ⟨φ, hφ⟩ := not_forall.1 fun h => hv ((Module.forall_dual_apply_eq_zero_iff k v).1 h)
  refine ⟨Φ.preimage (ModuleCat.ofHom (φ.smulRight w)), fun h => ?_⟩
  have h1 := congrArg (fun g => g.hom v) ((Φ.map_preimage _).symm.trans (congrArg Φ.map h))
  rw [Φ.map_zero] at h1
  exact (smul_eq_zero.1 h1).elim hφ hw

end Category

/-- Composites of bimodule categories over the vector spaces are Deligne–Kelly products. -/
theorem isDeligneKellyProduct_of_composite {A B : TensCat k}
    {M : BimodCatB A (BrTensCat.vect k).toTensCat} {N : BimodCatB (BrTensCat.vect k).toTensCat B}
    {Q : BimodCatB A B} (c : BimodCatB.Composite M N Q) :
    PrTensor.IsDeligneKellyProduct k c.functor.functor :=
  let : MonoidalRightAction (ModuleCat.{u} k) M.carrier :=
    inferInstanceAs (MonoidalRightAction (BrTensCat.vect k).toTensCat.carrier M.carrier)
  let : MonoidalLeftAction (ModuleCat.{u} k) N.carrier :=
    inferInstanceAs (MonoidalLeftAction (BrTensCat.vect k).toTensCat.carrier N.carrier)
  isDeligneKellyProduct_of_isRelativeDeligneKellyProduct (k := k) c.isRelativeDeligneKellyProduct
    (fun x => M.rightAction_bilinear.2 x) (fun y => N.leftAction_bilinear.2 y)

/-- The functor of an equivalence of centred bimodule categories is an equivalence. -/
theorem isEquivalence_of_equivalence {A B : BrTensCat k} {C D : CentralAlg A B}
    {M N : CenteredBimod C D} (e : Bicategory.Equivalence M N) :
    e.hom.toHom.toBimoduleFunctor.toFunctor.IsEquivalence :=
  (CategoryTheory.Equivalence.mk e.hom.toHom.toBimoduleFunctor.toFunctor
    e.inv.toHom.toBimoduleFunctor.toFunctor
    ⟨e.unit.hom.1, e.unit.inv.1, congrArg Subtype.val e.unit.hom_inv_id,
      congrArg Subtype.val e.unit.inv_hom_id⟩
    ⟨e.counit.hom.1, e.counit.inv.1, congrArg Subtype.val e.counit.hom_inv_id,
      congrArg Subtype.val e.counit.inv_hom_id⟩).isEquivalence_functor

/-- A cocontinuous linear functor of bimodule categories over the vector spaces is the functor of a
bimodule functor. -/
theorem exists_bimodHom_vect
    {M N : BimodCatB (BrTensCat.vect k).toTensCat (BrTensCat.vect k).toTensCat}
    (Φ : M.carrier ⥤ N.carrier) (hΦ : PrTensor.IsCocontinuousLinear k Φ) :
    ∃ G : M ⟶ N, G.toBimoduleFunctor.toFunctor = Φ := by
  obtain ⟨r⟩ := AdjointOne.exists_rightLinearOver_vect (M := M) (Q := N) (F := Φ) hΦ
  let _ : Φ.RightLinear (BrTensCat.vect k).toTensCat.carrier :=
    TensorCat.rightLinearOfLineator Φ (fun m c => r.iso m c)
      (fun m {c c'} f => r.naturality_right m f) (fun {m m'} g c => r.naturality_left g c)
      (fun m c c' => by simpa using r.associativity m c c') (fun m => by simpa using r.unitality m)
  exact LevelOne.exists_bimodHom_of_rightLinear Φ hΦ

variable {S : SubBrTens k} {B : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  (P : BrTensPresentation S B)

/-- **Invertible bimodule categories over the vector spaces are trivial**: an invertible
2-endomorphism of the identity of the vector spaces is the identity, over an algebraically closed
field. -/
theorem twoClass_eq_id [IsAlgClosed k] (hS : S.IsBrFus) {M : S.Two (unitOne S) (unitOne S)}
    (hM : IsIso (twoClass P M)) : twoClass P M = 𝟙 (hoCat.mk (P.one (unitOne S))) := by
  obtain ⟨N, hN⟩ := exists_twoClass_eq P (inv (twoClass P M))
  obtain ⟨Q, hQ, ⟨c⟩⟩ := Closure.exists_two_composite S M.1 N.1 M.2 N.2
  have h1 : twoClass P ⟨Q, hQ⟩ = twoClass P (unitTwo S) := by
    rw [twoClass_regular, ← twoClass_composite P (Q := ⟨Q, hQ⟩) c, hN, IsIso.hom_inv_id]
  obtain ⟨e, -⟩ := Objects.isEquivalentTwo_of_twoClass_eq P h1
  have : CharZero k := hS.1
  obtain ⟨iM, hM'⟩ := Closure.exists_isIndFiniteSemisimple ((hS.2.2.2.1 M.1).1 M.2)
  obtain ⟨iN, hN'⟩ := Closure.exists_isIndFiniteSemisimple ((hS.2.2.2.1 N.1).1 N.2)
  obtain ⟨iQ, hQ'⟩ := Closure.exists_isIndFiniteSemisimple ((hS.2.2.2.1 Q).1 hQ)
  let _ := iM.abelian
  let _ := iN.abelian
  let _ := iQ.abelian
  have hT : PrTensor.IsDeligneKellyProduct k c.toComposite.functor.functor :=
    isDeligneKellyProduct_of_composite c.toComposite
  let Φ : Q.carrier ⥤ ModuleCat.{u} k := e.hom.toHom.toBimoduleFunctor.toFunctor
  have hΦ : Φ.IsEquivalence := isEquivalence_of_equivalence e
  obtain ⟨q, ⟨i⟩⟩ := hΦ.essSurj.mem_essImage (𝟙_ (ModuleCat.{u} k))
  have hq : ¬ IsZero q := fun h => one_ne_zero (α := k)
    (congrArg (fun f => f.hom (1 : k)) (((Φ.map_isZero h).of_iso i.symm).eq_of_src (𝟙 _) 0))
  obtain ⟨r, hr, hr'⟩ := exists_unique_simple (isDeligneKellyProduct_iff.1 hT) hq fun X Y =>
    exists_ne_zero_of_isEquivalence Φ
  have := isEquivalence_of_unique_simple (M.1.toBimodCatB.leftAction_bilinear.2 r) (λₗ r) hr'
  obtain ⟨G, hG⟩ := exists_bimodHom_vect (M := (unitTwo S).1.toBimodCatB) (N := M.1.toBimodCatB)
    _ (M.1.toBimodCatB.leftAction_bilinear.2 r)
  exact (LevelOne.twoClass_eq_of_hom hS P (unitTwo S) M ⟨⟨G, LevelOne.centering_comm_of_vect G⟩,
    (congrArg Functor.IsEquivalence hG :).mpr this⟩).symm.trans (twoClass_regular P _)

end FurtherProofs.WittPowers
