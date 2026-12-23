/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TensorCat.CentralAlgebra.Dimension
import Canon.Lemmas.TensorCat.WittGroup.FullyFaithful

/-!
# Braided functors that are full on the Müger centre

Let `F : C ⥤ E` be a braided linear functor out of a braided fusion category over an algebraically
closed field of characteristic zero.

* `TensorCat.mugerCenter_of_unit_hom`: a simple object `a` with a non-zero morphism `𝟙 ⟶ F a` is
  transparent.  Such a morphism absorbs the loops around `a`; the sum of all loops around `a`
  is then a non-zero multiple of the identity, and it absorbs every double braiding.
* `TensorCat.full_of_essImage_eq_mugerCenter`: when `F` is full on the transparent objects, it is
  full.
-/

open CategoryTheory MonoidalCategory CategoryTheory.Semisimple
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

universe w v v₂ u u₂

namespace TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [IsFusion k C]
  {E : Type u₂} [Category.{v₂} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E] (F : C ⥤ E) [F.Braided] [F.Linear k]

include k in
/-- A simple object of a braided fusion category that a braided linear functor carries to an object
with a non-zero morphism from the unit object is transparent. -/
theorem mugerCenter_of_unit_hom {a : C} [Simple a] {g : 𝟙_ E ⟶ F.obj a} (hg : g ≠ 0) :
    mugerCenter C a := by
  classical
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hsplit := IsLocallyFinite.exists_eq_smul_id_of_simple k (C := C)
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  obtain ⟨ab, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hsimple1 : Simple (𝟙_ C) := simple_unit_of_isSemisimple k
  let r : RigidCategory C := IsMultitensor.rigidCategory k C
  let X' : SimpleClass C → C := fun a => (a.out)ᘁ
  let _ : ∀ a : SimpleClass C, ExactPairing (X' a) a.out := fun a =>
    Pivotal.twistedSwap a.out (a.out)ᘁ (Iso.refl _)
  choose dR hdR using fun i : SimpleClass C =>
    hsplit (𝟙_ C) hsimple1 (Pivotal.rightTrace i.out (X' i) (𝟙 i.out))
  choose dL hdL using fun i : SimpleClass C =>
    hsplit (𝟙_ C) hsimple1 (Pivotal.leftTrace i.out (X' i) (𝟙 i.out))
  obtain ⟨dual, hdual'⟩ := SimpleClass.exists_dual_of_split k hsplit X'
  have hdual : ∀ i, Nonempty (X' i ≅ (dual i).out) := fun i => ⟨(hdual' i).some.symm⟩
  obtain ⟨e1⟩ := SimpleClass.nonempty_out_mk_iso (𝟙_ C)
  -- the loops around `a` are multiples of the identity
  have hm : ∀ i : SimpleClass C, Pivotal.encircle i.out (X' i) a = dR i • 𝟙 a := fun i => by
    obtain ⟨m, hm⟩ := hsplit a inferInstance (Pivotal.encircle i.out (X' i) a)
    have h := comp_map_encircle F g i.out (X' i)
    rw [hm, hdR, F.map_smul, F.map_smul, F.map_id, F.map_id, Linear.comp_smul, Category.comp_id,
      Linear.smul_comp, Category.id_comp, Linear.comp_smul, Functor.Monoidal.ε_η_assoc] at h
    rw [hm, smul_left_injective k hg h]
  have hD := sum_leftDim_mul_rightDim_ne_zero k X' dL dR hdL hdR Finset.univ
    ⟨SimpleClass.mk (𝟙_ C), Finset.mem_univ _⟩
  have hsum : ∑ i : SimpleClass C, dL i • Pivotal.encircle i.out (X' i) a =
      (∑ i, dL i * dR i) • 𝟙 a := by
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ => by rw [hm, smul_smul]
  refine (centralizer_iff_forall_simpleClass k ⊤ a).mpr fun u _ => ?_
  have h := Pivotal.sum_smul_encircle_whiskerRight_comp_monodromy_of_finset
    (fun a : SimpleClass C => a.out) X' dL hdL SimpleClass.homOrthogonal_out
    (fun a => hsplit a.out inferInstance) SimpleClass.id_out_ne_zero _ e1 dual hdual Finset.univ
    (Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
    (fun y _ z _ => ⟨(nonempty_decomposition_out k _).some, fun _ => Finset.mem_univ _⟩)
    a u (Finset.mem_univ _)
  rw [hsum, MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp,
    Category.id_comp] at h
  exact smul_right_injective _ hD h

include k in
/-- A braided linear functor between braided fusion categories is full when it is full on the
transparent objects. -/
theorem full_of_essImage_eq_mugerCenter [IsFusion k E] [F.Additive] {S : Type*} [Category S]
    (e : S ⥤ C) (he : e.essImage = mugerCenter C) [(e ⋙ F).Full] : F.Full := by
  refine full_of_forall_hom_unit_eq_zero k F fun X _ f hf => ?_
  have := IsLocallyFinite.hasKernels k C
  have := IsLocallyFinite.hasKernels k E
  have := fun X Y : E => IsLocallyFinite.finite_hom (k := k) X Y
  have : Simple (𝟙_ C) := IsFusion.simple_unit k C
  have hpos : 0 < Module.finrank k (F.obj X ⟶ 𝟙_ E) :=
    Module.finrank_pos_iff_exists_ne_zero.2 ⟨f, hf⟩
  rw [finrank_hom_comm_of_isSemisimple] at hpos
  obtain ⟨g, hg⟩ := Module.finrank_pos_iff_exists_ne_zero.1 hpos
  obtain ⟨V, ⟨i⟩⟩ : e.essImage X := he ▸ mugerCenter_of_unit_hom k F hg
  obtain ⟨W, ⟨j⟩⟩ : e.essImage (𝟙_ C) := he ▸ (mugerCenter C).prop_unit
  obtain ⟨φ, hφ⟩ := (e ⋙ F).map_surjective (F.map i.hom ≫ f ≫ ε F ≫ F.map j.inv)
  have h0 : i.inv ≫ e.map φ ≫ j.hom ≠ 0 := fun h => hf (by
    have h1 : F.map i.inv ≫ (e ⋙ F).map φ ≫ F.map j.hom = 0 := by
      rw [Functor.comp_map, ← F.map_comp, ← F.map_comp, h, F.map_zero]
    rw [hφ] at h1
    simp only [Category.assoc, ← F.map_comp, j.inv_hom_id, F.map_id, Category.comp_id] at h1
    rw [← F.map_comp_assoc, i.inv_hom_id, F.map_id, Category.id_comp] at h1
    rw [← Category.comp_id f, ← Functor.Monoidal.ε_η F, reassoc_of% h1, Limits.zero_comp])
  exact ⟨@asIso _ _ _ _ _ (isIso_of_hom_simple h0)⟩

end TensorCat
