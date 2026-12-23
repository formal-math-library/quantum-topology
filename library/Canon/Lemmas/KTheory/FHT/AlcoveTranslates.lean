/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.AlcoveFiltration
import Canon.Lemmas.KTheory.FHT.AlcoveWalls
import Canon.Lemmas.KTheory.FHT.TorusPart

/-!
# The translates of the open alcove in the torus

The coordinates of the torus carry the translates of the open alcove by the group of the
normaliser to disjoint open parts, which cover the elements of the torus whose classes lie in the
open alcove.  Next to a facet on a wall through the origin lie the alcove and its mirror image,
and the three together are open.  The translation by a normalising element is a homeomorphism
of the torus that moves these parts as its automorphism moves their coordinates.

## Main definitions

* `LieStrata.IsCompactFrame.torusImage`: the part of the torus with given coordinates.
* `LieStrata.IsCompactFrame.translateHomeomorph`: the translation.

## Main results

* `LieStrata.IsFactorFrame.isOpen_union_facet`: a facet between its two cells.
* `LieStrata.IsFactorFrame.disjoint_translates`: disjointness.
* `LieStrata.IsFactorFrame.exists_mem_translate`: the cover.
-/

open Topology Module LieAlgebra QuantumGroup Verlinde.AlcoveComplex KTheory
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LieStrata

namespace IsCompactFrame

variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [LieRing L] [LieAlgebra ℂ L]
  [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}
  {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {b : LieAlgebra.Basis ι H} {θ : L →ₛₗ[starRingEnd ℂ] L}
  (hF : IsCompactFrame (matrixSubmonoid G) φ b θ)

include hF

/-- The part of the torus with coordinates in a set. -/
def torusImage (s : Set (ι → ℝ)) : SubMulAction hF.torusGroup hF.torusPart where
  carrier := hF.torusMap '' s
  smul_mem' k x hx := by rwa [hF.torusPart_smul]

omit [DecidableEq ι] in
/-- The part of an open set of coordinates is open. -/
theorem isOpen_torusImage {s : Set (ι → ℝ)} (hs : IsOpen s) :
    IsOpen (hF.torusImage s : Set hF.torusPart) :=
  hF.isOpenQuotientMap_torusMap.isOpenMap s hs

variable {g : G} {A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)}
  (hg : ∀ y, hF.torusElement (A y) = g * hF.torusElement y * g⁻¹)

include hg

omit [DecidableEq ι] [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- Such an element maps the torus to itself. -/
theorem conj_mem_torusGroup (t : G) (ht : t ∈ hF.torusGroup) : g * t * g⁻¹ ∈ hF.torusGroup := by
  obtain ⟨y, rfl⟩ := ht
  exact ⟨A y, hg y⟩

omit [DecidableEq ι] [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- The inverse element moves the coordinates by the inverse automorphism. -/
theorem torusElement_symm_apply (y : ι → ℝ) :
    hF.torusElement (A.symm y) = g⁻¹ * hF.torusElement y * g⁻¹⁻¹ := by
  conv_rhs => rw [← A.apply_symm_apply y, hg]
  group

omit [DecidableEq ι] [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- A translation in coordinates. -/
theorem translate_torusMap (y : ι → ℝ) :
    hF.translate (hF.conj_mem_torusGroup hg) (hF.torusMap y) = hF.torusMap (A y) :=
  Subtype.ext (hg y).symm

omit [DecidableEq ι] [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- The translation is continuous. -/
theorem continuous_translate : Continuous (hF.translate (hF.conj_mem_torusGroup hg)) :=
  ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk _

/-- **The translation as a homeomorphism.** -/
def translateHomeomorph : hF.torusPart ≃ₜ hF.torusPart where
  toFun := hF.translate (hF.conj_mem_torusGroup hg)
  invFun := hF.translate (hF.conj_mem_torusGroup (hF.torusElement_symm_apply hg))
  left_inv x := Subtype.ext (inv_smul_smul g x.1)
  right_inv x := Subtype.ext (smul_inv_smul g x.1)
  continuous_toFun := hF.continuous_translate hg
  continuous_invFun := hF.continuous_translate (hF.torusElement_symm_apply hg)

omit [DecidableEq ι] [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- The homeomorphism in coordinates. -/
theorem translateHomeomorph_torusMap (y : ι → ℝ) :
    hF.translateHomeomorph hg (hF.torusMap y) = hF.torusMap (A y) :=
  hF.translate_torusMap hg y

omit [DecidableEq ι] [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- A translation moves the parts with their coordinates. -/
theorem translateHomeomorph_mem_iff {s : Set (ι → ℝ)} {x : hF.torusPart} :
    hF.translateHomeomorph hg x ∈ hF.torusImage s ↔ x ∈ hF.torusImage (A ⁻¹' s) := by
  constructor
  · rintro ⟨y, hy, hyx⟩
    refine ⟨A.symm y, by rwa [Set.mem_preimage, A.apply_symm_apply], ?_⟩
    apply (hF.translateHomeomorph hg).injective
    rw [hF.translateHomeomorph_torusMap hg, A.apply_symm_apply, hyx]
  · rintro ⟨y, hy, rfl⟩
    exact ⟨A y, hy, (hF.translateHomeomorph_torusMap hg y).symm⟩

end IsCompactFrame

variable {J : Type*} [Fintype J] [DecidableEq J] {I : J → Type*} [∀ j, Fintype (I j)]
  [∀ j, DecidableEq (I j)] {C : ∀ j, CartanDatum (I j)} {L : Type*} [LieRing L]
  [LieAlgebra ℂ L] [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}
  {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {B : LieAlgebra.Basis (Σ j, I j) H}
  {θ : L →ₛₗ[starRingEnd ℂ] L}

namespace IsFactorFrame

variable (h : IsFactorFrame (matrixSubmonoid G) φ C B θ)

/-- The strict side of a wall. -/
private def inner (w : Σ j, Option (I j)) : Set ((Σ j, I j) → ℝ) :=
  match w with
  | ⟨j, some i⟩ => {x | 0 < wallForm C ⟨j, some i⟩ x}
  | ⟨j, none⟩ => {x | wallForm C ⟨j, none⟩ x < 1}

omit [DecidableEq J] [∀ j, DecidableEq (I j)] [Fintype J] in
private theorem isOpen_inner [Finite J] (w : Σ j, Option (I j)) : IsOpen (inner (C := C) w) := by
  have := Fintype.ofFinite J
  obtain ⟨j, (_ | i)⟩ := w
  exacts [isOpen_lt (LinearMap.continuous_of_finiteDimensional _) continuous_const,
    isOpen_lt continuous_const (LinearMap.continuous_of_finiteDimensional _)]

include h

private theorem mem_cellSet_empty {x : (Σ j, I j) → ℝ} :
    x ∈ h.cellSet ∅ ↔ ∀ w, x ∈ inner (C := C) w := by
  constructor
  · rintro ⟨hx, he⟩ ⟨j, (_ | i)⟩
    · exact lt_of_le_of_ne ((h.mem_alcove_iff.1 hx).2 j) fun e =>
        Finset.notMem_empty _ (he ▸ mem_wallSet.2 e)
    · exact lt_of_le_of_ne ((h.mem_alcove_iff.1 hx).1 j i) fun e =>
        Finset.notMem_empty _ (he ▸ mem_wallSet.2 e.symm)
  · intro hx
    refine ⟨h.mem_alcove_iff.2 ⟨fun j i => le_of_lt (hx ⟨j, some i⟩),
      fun j => le_of_lt (hx ⟨j, none⟩)⟩, Finset.eq_empty_of_forall_notMem fun w hw => ?_⟩
    obtain ⟨j, (_ | i)⟩ := w
    exacts [(hx ⟨j, none⟩).ne (mem_wallSet.1 hw), (hx ⟨j, some i⟩).ne' (mem_wallSet.1 hw)]

/-- **The open alcove is open.** -/
theorem isOpen_cellSet_empty : IsOpen (h.cellSet ∅) := by
  rw [show h.cellSet ∅ = ⋂ w, inner (C := C) w from Set.ext fun x =>
    (h.mem_cellSet_empty).trans Set.mem_iInter.symm]
  exact isOpen_iInter_of_finite fun w => isOpen_inner w

private theorem mem_cellSet_facet {j : J} {i : I j} {x : (Σ j, I j) → ℝ}
    (h0 : wallForm C ⟨j, some i⟩ x = 0)
    (hx : ∀ w, w ≠ (⟨j, some i⟩ : Σ j, Option (I j)) → x ∈ inner (C := C) w) :
    x ∈ h.cellSet {⟨j, some i⟩} := by
  refine ⟨h.mem_alcove_iff.2 ⟨fun j' i' => ?_, fun j' => le_of_lt (hx ⟨j', none⟩ fun e =>
      (Option.some_ne_none i) (by
        obtain ⟨rfl, e'⟩ := Sigma.mk.inj e
        exact (eq_of_heq e').symm))⟩,
    Finset.ext fun w => ⟨fun hw => Finset.mem_singleton.2 ?_, fun hw => ?_⟩⟩
  · by_cases e : (⟨j', some i'⟩ : Σ j, Option (I j)) = ⟨j, some i⟩
    · rw [e, h0]
    · exact le_of_lt (hx _ e)
  · by_contra e
    have h1 := hx w e
    obtain ⟨j', (_ | i')⟩ := w
    exacts [(show wallForm C _ x < 1 from h1).ne (mem_wallSet.1 hw),
      (show (0 : ℝ) < wallForm C _ x from h1).ne' (mem_wallSet.1 hw)]
  · rw [Finset.mem_singleton.1 hw]
    exact mem_wallSet.2 h0

/-- The reflection of a simple root of the frame. -/
abbrev simpleReflection (j : J) (i : I j) : ((Σ j, I j) → ℝ) ≃ₗ[ℝ] ((Σ j, I j) → ℝ) :=
  Module.reflection (h.toIsCompactFrame.alcoveSystem.apply_coroot _
    (h.toIsCompactFrame.alcoveSystem.simple_mem ⟨j, i⟩))

/-- A reflection changes the sign of its root. -/
theorem wallForm_simpleReflection (j : J) (i : I j) (x : (Σ j, I j) → ℝ) :
    wallForm C ⟨j, some i⟩ (h.simpleReflection j i x) = -wallForm C ⟨j, some i⟩ x := by
  rw [← h.simple_eq, ← h.simple_eq, Module.reflection_apply, map_sub, map_smul,
    h.toIsCompactFrame.alcoveSystem.apply_coroot _
      (h.toIsCompactFrame.alcoveSystem.simple_mem _), smul_eq_mul]
  ring

/-- A reflection fixes the points of its wall. -/
theorem simpleReflection_apply_of_eq {j : J} {i : I j} {x : (Σ j, I j) → ℝ}
    (h0 : wallForm C ⟨j, some i⟩ x = 0) : h.simpleReflection j i x = x := by
  rw [Module.reflection_apply, h.simple_eq, h0, zero_smul, sub_zero]

/-- The root of a facet on a wall through the origin vanishes on it. -/
theorem wallForm_eq_zero_of_mem_facet {j : J} {i : I j} {x : (Σ j, I j) → ℝ}
    (hx : x ∈ h.cellSet {⟨j, some i⟩}) : wallForm C ⟨j, some i⟩ x = 0 :=
  mem_wallSet.1 (hx.2 ▸ Finset.mem_singleton_self _)

/-- **A facet on a wall through the origin between its two cells is open.** -/
theorem isOpen_union_facet (j : J) (i : I j) :
    IsOpen (h.cellSet ∅ ∪ h.simpleReflection j i ⁻¹' h.cellSet ∅ ∪
      h.cellSet {⟨j, some i⟩}) := by
  set s := h.simpleReflection j i
  have hs : Continuous s := s.toLinearMap.continuous_of_finiteDimensional
  let N : Set ((Σ j, I j) → ℝ) := ⋂ w : {w : Σ j, Option (I j) // w ≠ ⟨j, some i⟩},
    inner (C := C) w.1 ∩ s ⁻¹' inner (C := C) w.1
  have hN : IsOpen N := isOpen_iInter_of_finite fun w =>
    (isOpen_inner w.1).inter ((isOpen_inner w.1).preimage hs)
  have hsub : N ⊆ h.cellSet ∅ ∪ s ⁻¹' h.cellSet ∅ ∪ h.cellSet {⟨j, some i⟩} := fun x hx => by
    have hx' := fun w hw => Set.mem_iInter.1 hx ⟨w, hw⟩
    rcases lt_trichotomy (wallForm C ⟨j, some i⟩ x) 0 with hlt | heq | hgt
    · refine Or.inl (Or.inr (h.mem_cellSet_empty.2 fun w => ?_))
      by_cases hw : w = ⟨j, some i⟩
      · subst hw
        show 0 < wallForm C ⟨j, some i⟩ (s x)
        rw [h.wallForm_simpleReflection]
        linarith
      · exact (hx' w hw).2
    · exact Or.inr (h.mem_cellSet_facet heq fun w hw => (hx' w hw).1)
    · refine Or.inl (Or.inl (h.mem_cellSet_empty.2 fun w => ?_))
      by_cases hw : w = ⟨j, some i⟩
      · subst hw
        exact hgt
      · exact (hx' w hw).1
  have hfac : h.cellSet {⟨j, some i⟩} ⊆ N := fun x hx => Set.mem_iInter.2 fun w => by
    have hmem : x ∈ inner (C := C) w.1 := by
      obtain ⟨⟨j', (_ | i')⟩, hw⟩ := w
      · exact lt_of_le_of_ne ((h.mem_alcove_iff.1 hx.1).2 j') fun e =>
          hw (Finset.mem_singleton.1 (hx.2 ▸ mem_wallSet.2 e))
      · exact lt_of_le_of_ne ((h.mem_alcove_iff.1 hx.1).1 j' i') fun e =>
          hw (Finset.mem_singleton.1 (hx.2 ▸ mem_wallSet.2 e.symm))
    refine ⟨hmem, ?_⟩
    show s x ∈ inner (C := C) w.1
    rw [h.simpleReflection_apply_of_eq (h.wallForm_eq_zero_of_mem_facet hx)]
    exact hmem
  rw [show h.cellSet ∅ ∪ s ⁻¹' h.cellSet ∅ ∪ h.cellSet {⟨j, some i⟩} =
      h.cellSet ∅ ∪ s ⁻¹' h.cellSet ∅ ∪ N from subset_antisymm
    (Set.union_subset_union_right _ hfac) (Set.union_subset Set.subset_union_left hsub)]
  exact ((isOpen_cellSet_empty h).union ((isOpen_cellSet_empty h).preimage hs)).union hN

/-- A translate of the open alcove meets the part of a translate of the alcove only in itself. -/
theorem eq_of_torusMap_eq {A A' : ((Σ j, I j) → ℝ) ≃ₗ[ℝ] ((Σ j, I j) → ℝ)}
    (hA : A ∈ h.toIsCompactFrame.torusNormalizer)
    (hA' : A' ∈ h.toIsCompactFrame.torusNormalizer) {x y : (Σ j, I j) → ℝ}
    (hx : A x ∈ h.cellSet ∅) (hy : A' y ∈ h.toIsCompactFrame.alcoveSystem.alcove)
    (he : h.toIsCompactFrame.torusMap x = h.toIsCompactFrame.torusMap y) :
    A = A' ∧ A' y ∈ h.cellSet ∅ := by
  set S := h.toIsCompactFrame.alcoveSystem
  have hint : IsIntegral ((A' * A⁻¹) (A x) - A' y) := by
    rw [LinearEquiv.mul_apply, show A⁻¹ (A x) = x from A.symm_apply_apply x, ← map_sub]
    exact S.apply_integral A' hA' _ (h.toIsCompactFrame.torusMap_eq_iff.1 he)
  obtain ⟨heq, hmem⟩ := S.eq_and_mem_of_mem_alcove (S.weyl.mul_mem hA' (S.weyl.inv_mem hA))
    hx.1 hy hint
  rw [h.stabilizerGroup_eq_bot hx.1 hx.2, Subgroup.mem_bot] at hmem
  exact ⟨(mul_inv_eq_one.1 hmem).symm, heq ▸ hx⟩

/-- The open alcove and the facets are apart in the torus. -/
theorem disjoint_facet (j : J) (i : I j) :
    Disjoint (h.toIsCompactFrame.torusImage (h.cellSet ∅) : Set h.toIsCompactFrame.torusPart)
        (h.toIsCompactFrame.torusImage (h.cellSet {⟨j, some i⟩})) ∧
      Disjoint (h.toIsCompactFrame.torusImage (h.simpleReflection j i ⁻¹' h.cellSet ∅) :
          Set h.toIsCompactFrame.torusPart)
        (h.toIsCompactFrame.torusImage (h.cellSet {⟨j, some i⟩})) := by
  have key : ∀ A ∈ h.toIsCompactFrame.torusNormalizer,
      Disjoint (h.toIsCompactFrame.torusImage (A ⁻¹' h.cellSet ∅) :
          Set h.toIsCompactFrame.torusPart)
        (h.toIsCompactFrame.torusImage (h.cellSet {⟨j, some i⟩})) := fun A hA => by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    have h1 := (h.eq_of_torusMap_eq hA (one_mem _) hx hy.1 hyx.symm).2
    exact Finset.singleton_ne_empty _ (hy.2.symm.trans h1.2)
  exact ⟨key 1 (one_mem _), key _ (h.toIsCompactFrame.alcoveSystem.reflection_mem _
    (h.toIsCompactFrame.alcoveSystem.simple_mem ⟨j, i⟩))⟩

/-- **Translates of the open alcove are disjoint in the torus.** -/
theorem disjoint_translates {A A' : ((Σ j, I j) → ℝ) ≃ₗ[ℝ] ((Σ j, I j) → ℝ)}
    (hA : A ∈ h.toIsCompactFrame.torusNormalizer)
    (hA' : A' ∈ h.toIsCompactFrame.torusNormalizer) (hne : A ≠ A') :
    Disjoint (h.toIsCompactFrame.torusImage (A ⁻¹' h.cellSet ∅) :
        Set h.toIsCompactFrame.torusPart)
      (h.toIsCompactFrame.torusImage (A' ⁻¹' h.cellSet ∅)) := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
  exact hne (h.eq_of_torusMap_eq hA hA' hx (show A' y ∈ h.cellSet ∅ from hy).1 hyx.symm).1

/-- A simple reflection is not the identity. -/
theorem simpleReflection_ne_one (j : J) (i : I j) : h.simpleReflection j i ≠ 1 := fun he => by
  have h2 := h.toIsCompactFrame.alcoveSystem.apply_coroot _
    (h.toIsCompactFrame.alcoveSystem.simple_mem ⟨j, i⟩)
  rw [h.simple_eq] at h2
  have h3 := h.wallForm_simpleReflection j i
    (h.toIsCompactFrame.alcoveSystem.coroot (h.toIsCompactFrame.alcoveSystem.simple ⟨j, i⟩))
  rw [he, LinearEquiv.coe_one, id_eq, h2] at h3
  norm_num at h3

/-- A translate of the open alcove lies over it. -/
theorem classPoint_mem_of_translate {A : ((Σ j, I j) → ℝ) ≃ₗ[ℝ] ((Σ j, I j) → ℝ)}
    (hA : A ∈ h.toIsCompactFrame.torusNormalizer) {y : (Σ j, I j) → ℝ} (hy : A y ∈ h.cellSet ∅) :
    h.toIsCompactFrame.classPoint (h.toIsCompactFrame.torusMap y).1 = A y := by
  obtain ⟨M, hM, hMA⟩ := hA
  obtain ⟨g, rfl⟩ := exists_toMatrix_eq hM
  rw [← h.toIsCompactFrame.classPoint_smul g, show g • (h.toIsCompactFrame.torusMap y).1 =
    Conjugation.mk (h.toIsCompactFrame.torusElement (A y)) from
      (h.toIsCompactFrame.torusElement_apply_eq hMA y).symm]
  exact (congrArg _ (one_smul G _).symm).trans
    (h.toIsCompactFrame.classPoint_smul_torusElement 1 hy.1)

/-- **The translates cover the torus over the open alcove.** -/
theorem exists_mem_translate {t : h.toIsCompactFrame.torusPart}
    (ht : h.toIsCompactFrame.classPoint t.1 ∈ h.cellSet ∅) :
    ∃ A ∈ h.toIsCompactFrame.torusNormalizer,
      t ∈ h.toIsCompactFrame.torusImage (A ⁻¹' h.cellSet ∅) := by
  obtain ⟨z, hz⟩ := h.toIsCompactFrame.surjective_torusMap t
  obtain ⟨A, hA, m, hm, hmem⟩ := h.toIsCompactFrame.alcoveSystem.exists_mem_alcove z
  have he : h.toIsCompactFrame.torusMap (A.symm (A z - m)) = h.toIsCompactFrame.torusMap z := by
    refine h.toIsCompactFrame.torusMap_eq_iff.2 fun p => ?_
    rw [map_sub, A.symm_apply_apply, Pi.sub_apply, sub_sub_cancel_left]
    obtain ⟨k, hk⟩ := (h.toIsCompactFrame.alcoveSystem.apply_integral A⁻¹ (inv_mem hA) m hm).neg p
    exact ⟨k, hk⟩
  obtain ⟨M, hM, hMA⟩ := id hA
  obtain ⟨g, rfl⟩ := exists_toMatrix_eq hM
  have hval : h.toIsCompactFrame.classPoint (h.toIsCompactFrame.torusMap z).1 = A z - m := by
    rw [← he, ← h.toIsCompactFrame.classPoint_smul g,
      show g • (h.toIsCompactFrame.torusMap (A.symm (A z - m))).1 =
        Conjugation.mk (h.toIsCompactFrame.torusElement (A z - m)) from by
          conv_rhs => rw [← A.apply_symm_apply (A z - m),
            h.toIsCompactFrame.torusElement_apply_eq hMA]
          rfl]
    exact (congrArg _ (one_smul G _).symm).trans
      (h.toIsCompactFrame.classPoint_smul_torusElement 1 hmem)
  refine ⟨A, hA, A.symm (A z - m), ?_, he.trans hz⟩
  rw [Set.mem_preimage, A.apply_symm_apply, ← hval, hz]
  exact ht

end IsFactorFrame

end LieStrata
