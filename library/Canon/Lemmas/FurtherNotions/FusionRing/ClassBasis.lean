/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.Normalization
import Canon.Lemmas.Verlinde.AlcoveComplex.Ring

/-!
# The classes of the representations of one level

## Main results

* `FurtherNotions.FusionRing.exists_basis_levelClass`: the classes are a basis of the Verlinde algebra
  over the integers.
-/

noncomputable section

open Module QuantumGroup Verlinde Verlinde.AlcoveComplex

namespace FurtherNotions.FusionRing

variable {J : Type*} [Fintype J] [DecidableEq J] {I : J → Type*} [∀ j, Fintype (I j)]
  [∀ j, DecidableEq (I j)] {C : ∀ j, CartanDatum (I j)}

/-- The classes of the representations of level `k` are a basis of the Verlinde algebra, for
normalised symmetrizers. -/
theorem exists_basis_productClass (hC : ∀ j, (C j).IsSimple) (k : J → ℕ) :
    ∃ b : Basis (∀ j, {x // x ∈ levelWeights (C j) (k j)}) ℤ (productRing C k),
      ∀ x, (b x).1 = productClass C k fun j => (x j).1 := by
  let u : (∀ j, {x // x ∈ levelWeights (C j) (k j)}) → ∀ j, I j → ℤ := fun x =>
    (fun j => (x j).1) + productRho C
  have hu : Function.Injective u := fun x y h =>
    funext fun j => Subtype.ext (congrFun (add_right_cancel h) j)
  have hrange : Set.range u = {y : ∀ j, I j → ℤ | ∀ j, (∀ i, 0 < y j i) ∧
      (C j).corootPairing (C j).highestRoot (y j) < shiftedLevelInt C k j} := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩ j
      have h := (mem_levelWeights_iff_forall_wallValue_pos hC j (x j).1).1 (x j).2
      exact ⟨fun i => h (some i), sub_pos.1 (h none)⟩
    · refine fun hy => ⟨fun j => ⟨y j - (C j).rho, ?_⟩, sub_add_cancel y (productRho C)⟩
      rw [mem_levelWeights_iff_forall_wallValue_pos hC, sub_add_cancel]
      exact fun i => i.rec (sub_pos.2 (hy j).2) (hy j).1
  have hspan : Submodule.span ℤ (Set.range fun x => Finsupp.single (u x) (1 : ℤ)) =
      Finsupp.supported ℤ ℤ (Set.range u) := by
    rw [Finsupp.supported_eq_span_single, ← Set.range_comp]
    rfl
  have hv : ∀ x, valueMap C k (Finsupp.single (u x) 1) = productClass C k fun j => (x j).1 :=
    fun x => valueMap_single_add_rho hC _
  let v : (∀ j, {x // x ∈ levelWeights (C j) (k j)}) → productRing C k := fun x =>
    ⟨productClass C k fun j => (x j).1, Subring.subset_closure ⟨_, fun j => (x j).2, rfl⟩⟩
  let ι : productRing C k →ₗ[ℤ] (∀ j, {σ // σ ∈ levelWeights (C j) (k j)}) → ℂ :=
    (productRing C k).subtype.toAddMonoidHom.toIntLinearMap
  have hι : ι ∘ v = valueMap C k ∘ fun x => Finsupp.single (u x) 1 := funext fun x => (hv x).symm
  refine ⟨Basis.mk (v := v) (.of_comp ι ?_) fun g _ => ?_, fun x => by rw [Basis.mk_apply]⟩
  · rw [hι]
    refine ((Finsupp.linearIndependent_single_one ℤ _).comp u hu).map_injOn _ fun a ha b hb hab =>
      sub_eq_zero.1 (eq_zero_of_valueMap_eq_zero hC (k := k) ?_ (by rw [map_sub, hab, sub_self]))
    rw [← hrange, ← hspan]
    exact sub_mem ha hb
  · obtain ⟨f, hf⟩ := (mem_range_valueMap_iff hC g.1).2 g.2
    obtain ⟨a, ha, r, hr, rfl⟩ := Submodule.mem_sup.1
      ((isCompl_alcove_relations hC (ℓ := shiftedLevelInt C k)
        (fun j => Int.natCast_pos.2 (shiftedLevel_pos j))).sup_eq_top.ge
          (Submodule.mem_top (x := f)))
    rw [map_add, relations_le_ker_valueMap hC hr, add_zero] at hf
    rw [← hrange, ← hspan] at ha
    have h := Submodule.mem_map_of_mem (f := valueMap C k) ha
    rw [Submodule.map_span, ← Set.range_comp, ← hι, hf, Set.range_comp, ← Submodule.map_span] at h
    obtain ⟨y, hy, hyg⟩ := h
    rwa [← Subtype.ext hyg]

/-- **The classes of the representations of level `k` are a basis** of the Verlinde algebra. -/
theorem exists_basis_levelClass (hC : ∀ j, (C j).IsFiniteType) (hI : ∀ j, (C j).IsIndecomposable)
    (k : J → ℕ) : ∃ b : Basis (∀ j, {x // x ∈ levelWeights (C j) (k j)}) ℤ (productRing C k),
      ∀ x, b x = levelClass C k x := by
  choose C' m hm hs using fun j => CartanDatum.exists_isMultiple_isSimple (hC j) (hI j)
  obtain ⟨Ψ, hΨ⟩ := exists_ringEquiv_of_isMultiple hm k
  obtain ⟨b, hb⟩ := exists_basis_productClass hs k
  let E : (∀ j, {x // x ∈ levelWeights (C' j) (k j)}) ≃ ∀ j, {x // x ∈ levelWeights (C j) (k j)} :=
    Equiv.piCongrRight fun j => Equiv.subtypeEquivRight fun x => by rw [(hm j).levelWeights_eq]
  refine ⟨(b.map Ψ.symm.toAddEquiv.toIntLinearEquiv).reindex E, fun x => ?_⟩
  rw [Basis.reindex_apply, Basis.map_apply]
  exact Ψ.symm_apply_eq.2 ((Subtype.ext (hb _)).trans (hΨ x (E.symm x) fun _ => rfl).symm)

end FurtherNotions.FusionRing
