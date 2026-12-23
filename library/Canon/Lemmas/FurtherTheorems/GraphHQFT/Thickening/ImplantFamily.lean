/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.Implant
import Mathlib.Topology.ContinuousOn

/-!
# Implanting a family of maps

Maps of a model space are implanted at disjoint places of the ambient space at once.

## Main results

* `FurtherTheorems.GraphHQFT.Thickening.exists_implant`.
-/

open Set Function Topology

namespace FurtherTheorems.GraphHQFT.Thickening

/-- **Maps implanted at disjoint places.** -/
theorem exists_implant {ι X Y K : Type*} [Finite ι] [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] [TopologicalSpace K] {f : ι → Y → X} {R O : ι → Set Y}
    (hR : ∀ i, IsCompact (R i)) (hf : ∀ i, ContinuousOn (f i) (R i)) (hi : ∀ i, InjOn (f i) (R i))
    (hd : ∀ i j, i ≠ j → Disjoint (f i '' R i) (f j '' R j)) (hOR : ∀ i, O i ⊆ R i)
    (hO : ∀ i, IsOpen (f i '' O i)) {g : ι → K → Y → Y}
    (hg : ∀ i, ContinuousOn (fun p : K × Y => g i p.1 p.2) (univ ×ˢ R i))
    (hgi : ∀ i k, InjOn (g i k) (R i)) (hm : ∀ i k, MapsTo (g i k) (R i) (R i))
    (hgO : ∀ i k, ∀ y ∈ R i, y ∉ O i → g i k y = y) :
    ∃ G : K → X → X, Continuous (fun p : K × X => G p.1 p.2) ∧ (∀ k, Injective (G k)) ∧
      (∀ i k, ∀ y ∈ R i, G k (f i y) = f i (g i k y)) ∧
      ∀ k x, (∀ i, x ∉ f i '' R i) → G k x = x := by
  let _ : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  set F : ι × Y → X := fun y => f y.1 y.2 with hF
  set S : Set (ι × Y) := {y | y.2 ∈ R y.1} with hS
  set P : Set (ι × Y) := {y | y.2 ∈ O y.1} with hP
  set h : K → ι × Y → ι × Y := fun k y => (y.1, g y.1 k y.2) with hh
  have hSc : IsCompact S := by
    have e : S = ⋃ i, Prod.mk i '' R i := by
      ext ⟨i, y⟩
      simp [hS]
    rw [e]
    exact isCompact_iUnion fun i => (hR i).image (by fun_prop)
  have hFc : ContinuousOn F S := continuousOn_prod_of_discrete_left.2 fun i => hf i
  have hFi : InjOn F S := by
    rintro ⟨i, y⟩ hy ⟨j, z⟩ hz hyz
    obtain rfl : i = j := by
      by_contra hij
      exact (hd i j hij).ne_of_mem (mem_image_of_mem _ hy) (mem_image_of_mem _ hz) hyz
    exact Prod.ext rfl (hi i hy hz hyz)
  have hmem : ∀ x, x ∈ F '' S ↔ ∃ i, x ∈ f i '' R i := fun x =>
    ⟨fun ⟨y, hy, h⟩ => ⟨y.1, y.2, hy, h⟩, fun ⟨i, y, hy, h⟩ => ⟨(i, y), hy, h⟩⟩
  have hFO : IsOpen (F '' P) := by
    have e : F '' P = ⋃ i, f i '' O i := by
      ext x
      simp [hF, hP]
    rw [e]
    exact isOpen_iUnion hO
  have hhm : ∀ k, MapsTo (h k) S S := fun k y hy => hm y.1 k hy
  have hhi : ∀ k, InjOn (h k) S := by
    rintro k ⟨i, y⟩ hy ⟨j, z⟩ hz hyz
    obtain rfl : i = j := congrArg Prod.fst hyz
    exact Prod.ext rfl (hgi i k hy hz (congrArg Prod.snd hyz))
  have hhc : ContinuousOn (fun p : K × ι × Y => h p.1 p.2) (univ ×ˢ S) := by
    have h₁ : ContinuousOn (fun p : ι × K × Y => g p.1 p.2.1 p.2.2) {p | p.2.2 ∈ R p.1} :=
      continuousOn_prod_of_discrete_left.2 fun i => (hg i).mono fun p hp => ⟨mem_univ _, hp⟩
    exact (by fun_prop : Continuous fun p : K × ι × Y => p.2.1).continuousOn.prodMk
      (h₁.comp (f := fun p : K × ι × Y => (p.2.1, p.1, p.2.2)) (by fun_prop) fun p hp => hp.2)
  refine ⟨fun k => implant F S (h k), continuous_implant hSc hFc hFi (fun y hy => hOR y.1 hy) hFO
    hhc hhm fun k y hy hy' => Prod.ext rfl (hgO y.1 k _ hy hy'),
    fun k => injective_implant hFi (hhi k) (hhm k), fun i k y hy => ?_, fun k x hx => ?_⟩
  · exact implant_apply hFi (y := (i, y)) hy
  · exact implant_of_notMem fun h => by
      obtain ⟨i, hi⟩ := (hmem x).1 h
      exact hx i hi

end FurtherTheorems.GraphHQFT.Thickening
