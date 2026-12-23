/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CategoryTheory.Monoidal.BraidedFunctorPrecomp
import Canon.Lemmas.HQFT.WeightedGCobordism.Proofs.Functor
import Canon.Lemmas.HQFT.WeightedGCobordism.Proofs.Theory

/-!
# Theories with gluing anomaly are symmetric monoidal functors

Let `X` be a `K(G, 1)` with a base point.  The homotopy quantum field theories with gluing anomaly,
which are given by generators and laws, are up to isomorphism the symmetric strong monoidal functors
from the category of extended `G`-surfaces and weighted `G`-cobordisms to modules.

## Main results

* `HQFT.WeightedGCob.exists_isIsomorphic_toExtendedHQFT`: every theory comes from a functor.
* `HQFT.WeightedGCob.isIsomorphic_toExtendedHQFT_iff_nonempty_iso`: two functors have isomorphic
  theories exactly when they are isomorphic.

## See more

* V. Turaev, A. Virelizier, *On 3-dimensional homotopy quantum field theory III*.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal DefectTQFT
  ShortProofs.SurgeryHQFT HQFT.WeightedXCob

universe v w w'

noncomputable section

namespace HQFT.WeightedGCob

variable {X : Type v} [TopologicalSpace X] {x : X} {G : Type w} [Group G]
  {E : PointedEilenbergMacLaneOne G X x} {k : Type w'} [CommRing k]

section

variable {F : WeightedGCob E ⥤ ModuleCat.{w'} k} [F.Braided] {H : ExtendedHQFT X x k}

/-- A monoidal isomorphism with the functor of a theory is an isomorphism of theories. -/
theorem isIsomorphic_of_isMonoidal (θ : inducedFunctor of ⋙ F ≅ H.functor E)
    [NatTrans.IsMonoidal θ.hom] : (toExtendedHQFT F).IsIsomorphic H := by
  obtain ⟨r, n, t, u⟩ : ∃ r : ∀ M, F.obj (of M) ≅ H.space M,
      (∀ {M N} (p : of M ⟶ of N), F.map p ≫ (r N).hom = (r M).hom ≫ H.map p) ∧
      (∀ M N, (μ F _ _ ≫ F.map (join (isSum M N)).hom) ≫ (r _).hom =
        ((r M).hom ⊗ₘ (r N).hom) ≫ (H.joinIso (isSum M N)).hom) ∧
      (ε F ≫ F.map emptyIso.hom) ≫ (r _).hom = (H.unitHom _ _).hom :=
    ⟨fun M => θ.app M, fun p => θ.hom.naturality (InducedCategory.homMk p),
      fun M N => NatTrans.IsMonoidal.tensor (τ := θ.hom) M N,
      NatTrans.IsMonoidal.unit (τ := θ.hom)⟩
  refine ⟨fun M => (r M).toLinearEquiv, fun f => congrArg ModuleCat.Hom.hom
    ((n (ofIso f).hom).trans (congrArg _ (H.map_ofIso f))), fun W => congrArg ModuleCat.Hom.hom
      ((n (ofCobordism W)).trans (congrArg _ (H.map_ofCobordism W))), fun {M N L} D => ?_,
        fun M h => ?_⟩
  · refine congrArg ModuleCat.Hom.hom (?_ : (r L).hom ≫ (H.joinIso D).inv =
      (F.map (join D).inv ≫ δ F _ _) ≫ ((r M).hom ⊗ₘ (r N).hom))
    have e : μ F _ _ ≫ F.map (join D).hom ≫ (r L).hom =
        ((r M).hom ⊗ₘ (r N).hom) ≫ (H.joinIso D).hom := by
      rw [← H.joinIso_comp_map (Iso.hom_inv_id_assoc (join (E := E) (isSum M N)) (join D).hom),
        ← reassoc_of% t, ← n, ← F.map_comp_assoc, Iso.hom_inv_id_assoc]
    rw [Iso.comp_inv_eq, Category.assoc, Category.assoc, ← e]
    simp
  · refine congrArg ModuleCat.Hom.hom (?_ : (r M).hom ≫ (H.unitHom M h).inv =
      F.map (unitIso M h).inv ≫ η F)
    have e : ε F ≫ F.map (unitIso M h).hom ≫ (r M).hom = (H.unitHom M h).hom := by
      rw [← H.unitHom_comp_map (E := E) h, ← u, Category.assoc, Category.assoc, ← n,
        ← F.map_comp_assoc, Iso.hom_inv_id_assoc]
    rw [Iso.comp_inv_eq, Category.assoc, ← e]
    simp

/-- An isomorphism of theories is a monoidal isomorphism of functors. -/
theorem exists_isMonoidal_of_isIsomorphic (h : (toExtendedHQFT F).IsIsomorphic H) :
    ∃ θ : inducedFunctor of ⋙ F ≅ H.functor E, NatTrans.IsMonoidal θ.hom := by
  obtain ⟨ρ, ha, hτ, ht, hu⟩ := h
  let r (M) : F.obj (of M) ≅ H.space M := (ρ M).toModuleIso
  have ha {M N : ExtendedXSurface X x} (a : M.Iso N) :
      F.map (ofIso a).hom ≫ (r N).hom = (r M).hom ≫ (H.actIso a).hom :=
    congrArg ModuleCat.ofHom (ha a)
  have hτ (W) : F.map (ofCobordism W) ≫ (r _).hom = (r _).hom ≫ H.op W :=
    congrArg ModuleCat.ofHom (hτ W)
  have n {M N : ExtendedXSurface X x} (p : of M ⟶ of N) :
      F.map p ≫ (r N).hom = (r M).hom ≫ H.map p := by
    obtain ⟨W, a, b, rfl⟩ := exists_ofEnds p
    have e := ofEnds_comp_ofIso (E := E) W a b
    rw [H.map_eq e, ← cancel_mono (H.actIso b).hom, Category.assoc, Category.assoc, H.endMap_comp,
      ← ha, ← F.map_comp_assoc, e, F.map_comp_assoc, hτ, reassoc_of% ha]
  refine ⟨NatIso.ofComponents r fun p => n p.hom, ?_, fun M N => ?_⟩
  · have h : (r _).hom ≫ (H.unitHom (emptySurface X x) _).inv = F.map emptyIso.inv ≫ η F :=
      congrArg ModuleCat.ofHom (hu (emptySurface X x) (isEmpty_emptySurface X x))
    change (ε F ≫ F.map emptyIso.hom) ≫ (r _).hom = (H.unitHom _ _).hom
    rw [(Iso.comp_inv_eq _).1 h]
    simp
  · have h : (r _).hom ≫ (H.joinIso (isSum M N)).inv =
        (F.map (join (isSum M N)).inv ≫ δ F _ _) ≫ ((r M).hom ⊗ₘ (r N).hom) :=
      congrArg ModuleCat.ofHom (ht (isSum M N))
    change (μ F _ _ ≫ F.map (join (isSum M N)).hom) ≫ (r _).hom =
      ((r M).hom ⊗ₘ (r N).hom) ≫ (H.joinIso (isSum M N)).hom
    rw [(Iso.comp_inv_eq _).1 h]
    simp

end

variable (F F' : BraidedFunctor (WeightedGCob E) (ModuleCat.{w'} k)) (H : ExtendedHQFT X x k)

/-- The theory of a functor is isomorphic to a given theory exactly when the functor is isomorphic
to that of the theory. -/
theorem isIsomorphic_toExtendedHQFT_iff : (toExtendedHQFT F.toFunctor).IsIsomorphic H ↔
    Nonempty ((BraidedFunctor.precomp (ModuleCat k) (inducedFunctor of)).obj F ≅
      ⟨H.functor E, inferInstance⟩) := by
  refine ⟨fun h => ?_, fun ⟨i⟩ => ?_⟩
  · obtain ⟨θ, hθ⟩ := exists_isMonoidal_of_isIsomorphic h
    exact ⟨@BraidedFunctor.isoMk _ _ _ _ _ _ _ _ ((BraidedFunctor.precomp (ModuleCat k)
      (inducedFunctor of)).obj F) ⟨H.functor E, inferInstance⟩ θ hθ⟩
  · let θ : inducedFunctor of ⋙ F.toFunctor ≅ H.functor E :=
      ⟨i.hom.hom, i.inv.hom, congrArg BraidedFunctor.Hom.hom i.hom_inv_id,
        congrArg BraidedFunctor.Hom.hom i.inv_hom_id⟩
    have : NatTrans.IsMonoidal θ.hom := i.hom.isMonoidal
    exact isIsomorphic_of_isMonoidal θ

variable (E) in
/-- **Theories with gluing anomaly are symmetric monoidal functors.**  Over `X = K(G, 1)`, every
theory with gluing anomaly is isomorphic to that of a symmetric strong monoidal functor from
extended `G`-surfaces and weighted `G`-cobordisms to modules. -/
theorem exists_isIsomorphic_toExtendedHQFT :
    ∃ F : BraidedFunctor (WeightedGCob E) (ModuleCat.{w'} k),
      (toExtendedHQFT F.toFunctor).IsIsomorphic H := by
  let P := BraidedFunctor.precomp (ModuleCat.{w'} k) (inducedFunctor (of (E := E)))
  have : P.IsEquivalence := BraidedFunctor.isEquivalence_precomp _ _
  exact ⟨_, (isIsomorphic_toExtendedHQFT_iff _ H).2 ⟨P.objObjPreimageIso _⟩⟩

/-- Two symmetric monoidal functors have isomorphic theories exactly when they are isomorphic. -/
theorem isIsomorphic_toExtendedHQFT_iff_nonempty_iso :
    (toExtendedHQFT F.toFunctor).IsIsomorphic (toExtendedHQFT F'.toFunctor) ↔
      Nonempty (F ≅ F') := by
  let P := BraidedFunctor.precomp (ModuleCat.{w'} k) (inducedFunctor (of (E := E)))
  have : P.IsEquivalence := BraidedFunctor.isEquivalence_precomp _ _
  obtain ⟨i⟩ := (isIsomorphic_toExtendedHQFT_iff F' (toExtendedHQFT F'.toFunctor)).1
    ⟨fun _ => .refl k _, by simp, by simp, by simp, by simp⟩
  rw [isIsomorphic_toExtendedHQFT_iff]
  exact ⟨fun ⟨j⟩ => ⟨P.preimageIso (j ≪≫ i.symm)⟩, fun ⟨j⟩ => ⟨P.mapIso j ≪≫ i⟩⟩

end HQFT.WeightedGCob

end
