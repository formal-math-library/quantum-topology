/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ThomClass.KOrientedBundle

/-!
# The total space of an equivariant vector bundle

The multiplication of the vectors by real numbers is continuous and equivariant on the total space
of an equivariant vector bundle, and the total space over a compact space is locally compact and
`σ`-compact.

## Main definitions

* `KTheory.EquivariantVectorBundle.scale`: the multiplication by a real number.

## Main results

* `KTheory.EquivariantVectorBundle.continuous_scale`: it is continuous.
-/

noncomputable section

open Bundle Set Topology

namespace KTheory.EquivariantVectorBundle

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] (E : EquivariantVectorBundle G X)

/-- The multiplication of the vectors by a real number. -/
def scale (s : ℝ) (v : E.Total) : E.Total :=
  ⟨v.1, s • v.2⟩

@[simp]
theorem scale_zero (v : E.Total) : E.scale 0 v = E.zeroAt v.1 :=
  congrArg _ (zero_smul ℝ v.2)

@[simp]
theorem scale_one (v : E.Total) : E.scale 1 v = v :=
  congrArg _ (one_smul ℝ v.2)

theorem smul_scale (g : G) (s : ℝ) (v : E.Total) : g • E.scale s v = E.scale s (g • v) := by
  obtain ⟨L, hL⟩ := E.exists_linearMap_smul g v.1
  have h : g • v = ⟨g • v.1, L v.2⟩ := hL v.2
  rw [h]
  exact (hL _).trans (congrArg _ (map_smul L s v.2))

theorem continuous_scale : Continuous fun z : ℝ × E.Total => E.scale z.1 z.2 :=
  continuous_iff_continuousAt.2 fun ⟨s, v⟩ => by
    obtain ⟨n, e, hx, he⟩ := E.exists_trivialization v.1
    have h₁ : ContinuousAt (fun z : ℝ × E.Total => (z.2.1, z.1 • (e z.2).2)) (s, v) :=
      (E.continuous_proj.comp continuous_snd).continuousAt.prodMk (continuousAt_fst.smul
        ((e.toOpenPartialHomeomorph.continuousAt (e.mem_source.2 hx)).comp
          (f := fun z : ℝ × E.Total => z.2) (x := (s, v)) continuousAt_snd).snd)
    refine ((e.toOpenPartialHomeomorph.continuousAt_symm (x := (v.1, s • (e v).2))
      (e.mem_target.2 hx)).comp (x := (s, v)) h₁).congr ?_
    filter_upwards [(e.open_baseSet.preimage (E.continuous_proj.comp continuous_snd)).mem_nhds
      (x := (s, v)) hx] with z hz
    exact (congrArg e.toOpenPartialHomeomorph.symm (Prod.ext (e.coe_fst' (x := E.scale z.1 z.2) hz)
      ((he z.2.1 hz).map_smul z.1 z.2.2)).symm).trans (e.left_inv (e.mem_source.2 hz))

instance [LocallyCompactSpace X] : WeaklyLocallyCompactSpace E.Total where
  exists_compact_mem_nhds v := by
    obtain ⟨n, e, hx, -⟩ := E.exists_trivialization v.1
    have hv := e.mem_source.2 hx
    obtain ⟨K, hK, hvK, hKt⟩ :=
      exists_compact_subset e.open_target (e.toOpenPartialHomeomorph.map_source hv)
    refine ⟨e.toOpenPartialHomeomorph.symm '' K,
      hK.image_of_continuousOn (e.continuousOn_invFun.mono hKt), ?_⟩
    have h := e.toOpenPartialHomeomorph.symm.image_mem_nhds
      (e.toOpenPartialHomeomorph.map_source hv) (mem_interior_iff_mem_nhds.1 hvK)
    rwa [e.toOpenPartialHomeomorph.left_inv hv] at h

instance [CompactSpace X] [T2Space X] : SigmaCompactSpace E.Total := by
  choose n e hx _ using E.exists_trivialization
  choose K hK hxK hKe using fun x => exists_compact_subset (e x).open_baseSet (hx x)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => interior (K x))
    (fun _ => isOpen_interior) fun x _ => mem_iUnion.2 ⟨x, hxK x⟩
  rw [← isSigmaCompact_univ_iff]
  have h : (univ : Set E.Total) =
      ⋃ x ∈ t, (e x).toOpenPartialHomeomorph.symm '' (K x ×ˢ univ) := by
    refine (eq_univ_of_forall fun v => ?_).symm
    obtain ⟨x, hxt, hv⟩ := mem_iUnion₂.1 (ht (mem_univ v.1))
    have hv' := interior_subset hv
    have hve := (e x).mem_source.2 (hKe x hv')
    exact mem_iUnion₂.2 ⟨x, hxt, e x v, ⟨((e x).coe_fst hve).symm ▸ hv', mem_univ _⟩,
      (e x).left_inv hve⟩
  rw [h]
  refine isSigmaCompact_biUnion t.countable_toSet fun x _ => ?_
  refine (isSigmaCompact_univ.of_isClosed_subset ((hK x).isClosed.prod isClosed_univ)
    (subset_univ _)).image_of_continuousOn ((e x).continuousOn_invFun.mono fun z hz => ?_)
  exact (e x).mem_target.2 (hKe x hz.1)

end KTheory.EquivariantVectorBundle
