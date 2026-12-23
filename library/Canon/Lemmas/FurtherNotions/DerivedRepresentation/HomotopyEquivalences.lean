/-
Quasi-isomorphisms of complexes of comodules that are no homotopy equivalences.
-/
import Canon.Lemmas.CobordismGeneral.Localisation.HomotopyFunctor
import Canon.Lemmas.Comodule.Cofree
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.ComplexBridge.Nerve
import Canon.Lemmas.InfinityCat.LocalizationBridgeConverse
import Canon.Lemmas.InfinityCat.LocalizationIsoSource
import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact
import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors

/-!
# Quasi-isomorphisms and homotopy equivalences of complexes of comodules

Over a bialgebra with a nonzero primitive element, such as the functions on the additive group, the
unit of the bialgebra is a map of comodules without retraction. So some quasi-isomorphism of
complexes of comodules is no homotopy equivalence, and the homotopy category of complexes is not
the derived category: a localisation at homotopy equivalences leaves this quasi-isomorphism without
inverse.

* `FurtherNotions.DerivedRepresentation.isSplitEpi_of_quasiIso_le`
* `FurtherNotions.DerivedRepresentation.not_quasiIso_le_homotopyEquivalences`
* `FurtherNotions.DerivedRepresentation.exists_not_invertsEdge`
-/

universe w v u

open CategoryTheory DerivedGeometry InfinityCat Limits MonoidalCategory Opposite SSet Simplicial
open HomologicalComplex (quasiIso homotopyEquivalences)
open scoped TensorProduct

namespace FurtherNotions.DerivedRepresentation

open CochainComplex HomologicalComplex in
/-- If every quasi-isomorphism of complexes in an abelian category is a homotopy equivalence, every
epimorphism has a section. -/
theorem isSplitEpi_of_quasiIso_le {C : Type u} [Category.{v} C] [Abelian C]
    (h : quasiIso C (ComplexShape.up ℤ) ≤ homotopyEquivalences C (ComplexShape.up ℤ))
    {X Y : C} (g : X ⟶ Y) [Epi g] : IsSplitEpi g := by
  let S := (ShortComplex.mk (kernel.ι g) g (kernel.condition g)).map
    (single C (ComplexShape.up ℤ) 0)
  have hS : S.ShortExact := (ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel g)
    inferInstance inferInstance).map_of_exact _
  obtain ⟨e, he⟩ := h _ (mappingCone.quasiIso_descShortComplex hS)
  have hd : ∀ i j, S.X₃.d i j = 0 := fun _ _ => rfl
  have h1 : (e.inv ≫ e.hom).f 0 = 𝟙 _ := by
    rw [e.homotopyInvHomId.comm 0, dNext_eq _ (show (ComplexShape.up ℤ).Rel 0 1 by simp),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (-1) 0 by simp), hd, hd]
    simp
  let i : S.X₃.X 0 ≅ Y := singleObjXSelf _ 0 Y
  let j : S.X₂.X 0 ≅ X := singleObjXSelf _ 0 X
  have hg : S.g.f 0 = j.hom ≫ g ≫ i.inv := single_map_f_self _ _ _
  rw [he, comp_f, mappingCone.descShortComplex, mappingCone.desc_f _ _ _ _ 0 1 (by simp),
    HomComplex.Cochain.zero_v, comp_zero, zero_add, hg] at h1
  refine ⟨⟨i.inv ≫ e.inv.f 0 ≫ (mappingCone.snd S.f).v 0 0 (add_zero 0) ≫ j.hom, ?_⟩⟩
  rw [← cancel_mono i.inv, ← cancel_epi i.hom]
  simpa using h1

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [Bialgebra k H]

/-- **Not every quasi-isomorphism of complexes of comodules is a homotopy equivalence** over a
bialgebra with a nonzero primitive element. -/
theorem not_quasiIso_le_homotopyEquivalences {t : H}
    (ht : Coalgebra.comul (R := k) t = t ⊗ₜ 1 + 1 ⊗ₜ t) (h0 : t ≠ 0) :
    ¬ quasiIso (Comod.{u, u, u} k H) (ComplexShape.up ℤ) ≤ homotopyEquivalences _ _ := fun h => by
  let m := Comod.coactHom k H (𝟙_ (Comod.{u, u, u} k H))
  have := isSplitEpi_of_quasiIso_le h (cokernel.π m)
  let S := ShortComplex.Splitting.ofExactOfSection _ (ShortComplex.exact_cokernel m)
    (section_ (cokernel.π m)) (IsSplitEpi.id _) inferInstance
  let r : k ⊗[k] H →ₗ[k] k := Comod.Hom.toLinearMap S.r
  have h1 : r ((1 : k) ⊗ₜ (1 : H)) = (1 : k) := by
    refine .trans (congrArg r ?_)
      (LinearMap.congr_fun (congrArg Comod.Hom.toLinearMap S.f_r) (1 : k))
    exact (LinearMap.congr_fun (Comod.toLinearMap_coactHom (𝟙_ (Comod.{u, u, u} k H))) _).symm
  have h2 : r (1 ⊗ₜ t) ⊗ₜ[k] (1 : H) =
      r.rTensor H ((TensorProduct.assoc k k H H).symm (1 ⊗ₜ Coalgebra.comul (R := k) t)) :=
    LinearMap.congr_fun (Comod.Hom.comm S.r) ((1 : k) ⊗ₜ t)
  rw [ht, TensorProduct.tmul_add, map_add, map_add, TensorProduct.assoc_symm_tmul,
    TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, h1,
    left_eq_add] at h2
  exact h0 (by simpa using congrArg (TensorProduct.lid k H) h2)

open Truncated in
/-- A morphism that becomes invertible in a localisation of the nerve of a category is inverted by
every functor that inverts the localised morphisms. -/
theorem isIso_map_of_isLocalizationAt {B : Type (u + 1)} [Category.{u} B]
    {W : MorphismProperty B} {D : SSet.{u + 1}} [Quasicategory D] {L : nerve B ⟶ D}
    (hL : IsLocalizationAt (fun e => W (e : ComposableArrows B 1).hom) L)
    {E : Type w} [Category.{v} E] {F : B ⥤ E} (hF : W.IsInvertedBy F) {X Y : B} {f : X ⟶ Y}
    (hf : D.IsInvertibleEdge (L.app _ (ComposableArrows.mk₁ f))) : IsIso (F.map f) := by
  obtain ⟨η, -, hG, -⟩ := exists_functor_homotopyCategory hL
  have := CobordismGeneral.Localisation.isLocalization_of_isLocalizationAt W L hL _ hG
  have : IsIso (HomotopyCategory.homMk ((nerve.edgeMk f).map L).toTruncated) :=
    (SSet.isInvertibleEdge_iff_isIso_homMk _).1 hf
  have : IsIso ((functorOfMap (L ≫ η)).map f) := by
    obtain ⟨_, _, h⟩ := (Arrow.mk_eq_mk_iff _ _).1 (hG f)
    rw [h]
    infer_instance
  exact (NatIso.isIso_map_iff (Localization.fac F hF (functorOfMap (L ≫ η))) f).1
    (inferInstanceAs (IsIso ((Localization.lift F hF _).map ((functorOfMap (L ≫ η)).map f))))

open ComoduleTuple in
/-- **A localisation of the complexes of comodules at homotopy equivalences leaves some
quasi-isomorphism without inverse**, over a bialgebra with a nonzero primitive element. -/
theorem exists_not_invertsEdge {t : H} (ht : Coalgebra.comul (R := k) t = t ⊗ₜ 1 + 1 ⊗ₜ t)
    (h0 : t ≠ 0) {D : SSet.{u + 1}} {W : Set ((underlying (proj k H) : SSet.{u + 1}) _⦋1⦌)}
    {l : (underlying (proj k H) : SSet.{u + 1}) ⟶ D} (hl : IsLocalization l W)
    (hW : ∀ e ∈ W, homotopyEquivalences _ _ ((toCochainFunctor k H).map
      ((underlyingIso k H).inv.app (op ⦋1⦌) e : ComposableArrows (Point k H) 1).hom)) :
    ∃ e ∈ quasiIsoEdges, ¬ InvertsEdge l e := by
  by_contra! hinv
  refine not_quasiIso_le_homotopyEquivalences ht h0 fun K K' φ hφ => ?_
  have : Quasicategory D := hl.1
  have : Quasicategory (underlying (proj k H) : SSet.{u + 1}) :=
    quasicategory_of_iso (underlyingIso k H)
  let T := toCochainFunctor k H
  let V : MorphismProperty (Point k H) := fun X Y f =>
    (underlyingIso k H).hom.app (op ⦋1⦌) (ComposableArrows.mk₁ f) ∈ W
  have hV : IsLocalizationAt (fun e => V (e : ComposableArrows (Point k H) 1).hom)
      ((underlyingIso k H).hom ≫ l) :=
    isLocalizationAt_iso_comp (underlyingIso k H)
      (fun e => iff_of_eq (congrArg (· ∈ W) (congrArg _ (ComposableArrows.mk₁_hom e).symm)))
      (isLocalizationAt_mem_of_isLocalization hl)
  let a := Arrow.isoMk (f := Arrow.mk (T.map (T.preimage ((T.objObjPreimageIso K).hom ≫ φ ≫
    (T.objObjPreimageIso K').inv)))) (g := Arrow.mk φ) (T.objObjPreimageIso K)
      (T.objObjPreimageIso K') (by simp)
  rw [← (homotopyEquivalences _ _).arrow_mk_iso_iff a]
  rw [← (quasiIso _ _).arrow_mk_iso_iff a] at hφ
  refine (HomologicalComplex.isIso_quotient_map_iff_homotopyEquivalences _).1 ?_
  refine isIso_map_of_isLocalizationAt hV (F := T ⋙ HomotopyCategory.quotient _ _)
    (fun X Y f hf => ?_) ((invertsEdge_iff l _).1 (hinv _ ((mem_quasiIsoEdges_iff _).2 hφ)))
  have h : (underlyingIso k H).inv.app (op ⦋1⦌) ((underlyingIso k H).hom.app (op ⦋1⦌)
      (ComposableArrows.mk₁ f)) = ComposableArrows.mk₁ f :=
    congrArg (fun g : nerve (Point k H) ⟶ _ => g.app (op ⦋1⦌) (ComposableArrows.mk₁ f))
      (underlyingIso k H).hom_inv_id
  exact (HomologicalComplex.isIso_quotient_map_iff_homotopyEquivalences _).2 ((congrArg
    (fun e : ComposableArrows (Point k H) 1 => homotopyEquivalences _ _ (T.map e.hom)) h).mp
      (hW _ hf))

end FurtherNotions.DerivedRepresentation
