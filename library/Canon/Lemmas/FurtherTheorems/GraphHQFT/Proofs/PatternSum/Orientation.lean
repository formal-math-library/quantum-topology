/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Spanning.PushedCycle
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.Join

/-!
# Orientations of systems that lie side by side

Two systems are carried into an oriented manifold as local cycles and share a free triangle there,
on the two sides of which they lie.  Then they leave it in opposite directions.

## Main results

* `FurtherTheorems.GraphHQFT.exists_inner_mem`: inner points of tetrahedra are dense.
* `FurtherTheorems.GraphHQFT.outgoing_eq_not`: the opposite signs.
* `FurtherTheorems.GraphHQFT.exists_isLocalCycleAt`: a system with the opposite sign is a local cycle.
-/

open Set Function AlgebraicTopology Module DefectTQFT DefectTQFT.TetraSystem
open FieldTheoryResults.Orbifold (faceMapping)
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {N : Type} [TopologicalSpace N] {Y Y' : Type} [TopologicalSpace Y] [TopologicalSpace Y']
  {B : Set Y} {B' : Set Y'} {T : TetraSystem Y B} {T' : TetraSystem Y' B'} {f : C(Y, N)}
  {f' : C(Y', N)}

/-- **Inner points of tetrahedra are dense.** -/
theorem exists_inner_mem (T : TetraSystem Y B) (f : C(Y, N)) {O : Set N} (hO : IsOpen O) {z : Y}
    (hz : f z ∈ O) : ∃ t y, (∀ i, 0 < y i) ∧ f (T.cell t y) ∈ O := by
  obtain ⟨t, y, rfl⟩ := T.cell_surjective z
  have hmem : ∀ r ∈ Icc (0 : ℝ) 1, (1 - r) • y.1 +
      r • (stdSimplex.barycenter : stdSimplex ℝ (Fin 4)).1 ∈ stdSimplex ℝ (Fin 4) :=
    fun r hr => convex_stdSimplex ℝ (Fin 4) y.2 stdSimplex.barycenter.2 (sub_nonneg.2 hr.2) hr.1
      (sub_add_cancel 1 r)
  let m : Icc (0 : ℝ) 1 → stdSimplex ℝ (Fin 4) := fun r => ⟨_, hmem r r.2⟩
  have hm : Continuous m := Continuous.subtype_mk (by fun_prop) _
  have h0 : m ⟨0, le_rfl, zero_le_one⟩ = y := Subtype.ext (by simp [m])
  have hev : ∀ᶠ r in 𝓝 (⟨0, le_rfl, zero_le_one⟩ : Icc (0 : ℝ) 1), f (T.cell t (m r)) ∈ O :=
    ((f.continuous.comp ((T.cell t).continuous.comp hm)).tendsto _).eventually
      (hO.mem_nhds (by rwa [Function.comp_apply, Function.comp_apply, h0]))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set r : ℝ := min (δ / 2) 1
  have hr : 0 < r := lt_min (half_pos hδ) one_pos
  refine ⟨t, m ⟨r, hr.le, min_le_right _ _⟩, fun i => ?_, hball ?_⟩
  · show 0 < (1 - r) * y i + r * (stdSimplex.barycenter : stdSimplex ℝ (Fin 4)) i
    have hb : 0 < (stdSimplex.barycenter : stdSimplex ℝ (Fin 4)) i :=
      inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.2 (min_le_right _ _)) (y.2.1 i)) (mul_pos hr hb)
  · rw [Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hr]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)

/-- The boundary of the chain of a system, carried along, is one free triangle with its sign up to
the other free triangles. -/
theorem boundary_push_sub_mem (f : C(Y, N)) {a : Fin T.card × Fin 4} (ha : T.mate a = none) :
    singularChainBoundary N 3 (singularChainPush 3 f T.chain) -
      Finsupp.single (SingularSimplex.ofMap (f.comp (T.triangle a)))
        (if T.outgoing a then (1 : ℤ) else -1) ∈
      singularChainsIn N (⋃ c ∈ {c | T.mate c = none ∧ c ≠ a}, range (f.comp (T.triangle c)))
        2 := by
  classical
  rw [singularChainBoundary_singularChainPush, boundary_chain, ← Finset.sum_erase_add _ _
    (Finset.mem_filter.2 ⟨Finset.mem_univ a, ha⟩), map_add]
  rw [show singularChainPush 2 f (Finsupp.single (SingularSimplex.ofMap (T.triangle a))
      (if T.outgoing a then (1 : ℤ) else -1)) =
    Finsupp.single (SingularSimplex.ofMap (f.comp (T.triangle a)))
      (if T.outgoing a then (1 : ℤ) else -1) from singularChainPush_single_ofMap _ _ _,
    add_sub_cancel_right, map_sum]
  refine Submodule.sum_mem _ fun c hc => ?_
  rw [singularChainPush_single_ofMap]
  refine single_mem_singularChainsIn_of_forall_mem _ (fun w => ?_) _
  rw [SingularSimplex.toMap_ofMap]
  exact mem_biUnion (show c ∈ {c | T.mate c = none ∧ c ≠ a} from
    ⟨(Finset.mem_filter.1 (Finset.mem_of_mem_erase hc)).2, Finset.ne_of_mem_erase hc⟩)
    (mem_range_self w)

/-- The barycentre of a free triangle lies on this triangle only. -/
theorem eq_of_mem_range {a c : Fin T.card × Fin 4} (ha : T.mate a = none)
    {q : stdSimplex ℝ (Fin 3)} (h : faceMapping T c q = faceMapping T a stdSimplex.barycenter) :
    a = c := by
  rcases T.cell_injective _ _ _ _ (FieldTheoryResults.RimSystem.card_zero_face_barycenter a.2) h.symm with
    ⟨e₁, e₂⟩ | ⟨j, j', hm, hj, -, -⟩
  · refine Prod.ext e₁ ((faceMiddle_eq_zero_iff _ _).1 ?_).symm
    exact (congrArg (· c.2) e₂).trans (stdSimplex.map_succAbove_apply_self c.2 q)
  · obtain rfl := (faceMiddle_eq_zero_iff _ _).1 hj
    rw [ha] at hm
    cases hm

section Common

variable [T2Space N] [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]
  {o : Manifold.Orientation (𝓡∂ 3) N} (hf : Injective f) (hf' : Injective f')
  {a : Fin T.card × Fin 4} {b : Fin T'.card × Fin 4} (ha : T.mate a = none) (hb : T'.mate b = none)
  (hab : ∀ q, f (faceMapping T a q) = f' (faceMapping T' b q))
  (hint : (𝓡∂ 3).IsInteriorPoint (f (faceMapping T a stdSimplex.barycenter)))

include hf hf' ha hb hab hint in
/-- Across a common free triangle of two systems there is a connected open set with inner points of
tetrahedra of both, off which their chains together, with the right sign, have their boundary. -/
theorem exists_region : ∃ Ω : Set N, IsOpen Ω ∧ IsPreconnected Ω ∧
    (∀ z ∈ Ω, (𝓡∂ 3).IsInteriorPoint z) ∧ (∃ t y, (∀ i, 0 < y i) ∧ f (T.cell t y) ∈ Ω) ∧
    (∃ t y, (∀ i, 0 < y i) ∧ f' (T'.cell t y) ∈ Ω) ∧
    singularChainBoundary N 3 (singularChainPush 3 f T.chain +
      (if T.outgoing a = T'.outgoing b then (-1 : ℤ) else 1) • singularChainPush 3 f' T'.chain) ∈
        singularChainsIn N Ωᶜ (3 - 1) := by
  classical
  have : LocallyConnectedSpace N := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 3) N
  set s : ℤ := if T.outgoing a then 1 else -1 with hs
  set s' : ℤ := if T'.outgoing b then 1 else -1 with hs'
  set F : Set N := ⋃ c ∈ {c | T.mate c = none ∧ c ≠ a}, range (f.comp (T.triangle c))
  set F' : Set N := ⋃ c ∈ {c | T'.mate c = none ∧ c ≠ b}, range (f'.comp (T'.triangle c))
  have hF : IsClosed F := (Set.toFinite _).isClosed_biUnion fun c _ =>
    (isCompact_range (f.comp (T.triangle c)).continuous).isClosed
  have hF' : IsClosed F' := (Set.toFinite _).isClosed_biUnion fun c _ =>
    (isCompact_range (f'.comp (T'.triangle c)).continuous).isClosed
  set x₀ : N := f (faceMapping T a stdSimplex.barycenter) with hx₀
  have hxF : x₀ ∉ F := fun h => by
    obtain ⟨c, ⟨hc, hca⟩, q, hq⟩ := mem_iUnion₂.1 h
    exact hca (eq_of_mem_range ha (hf hq)).symm
  have hx₀' : x₀ = f' (faceMapping T' b stdSimplex.barycenter) := hab _
  have hxF' : x₀ ∉ F' := fun h => by
    obtain ⟨c, ⟨hc, hca⟩, q, hq⟩ := mem_iUnion₂.1 h
    exact hca (eq_of_mem_range hb (hf' (hq.trans hx₀'))).symm
  set Ω : Set N := connectedComponentIn ((𝓡∂ 3).interior N ∩ (F ∪ F')ᶜ) x₀
  have hΩo : IsOpen Ω := (((𝓡∂ 3).isOpen_interior (by simp : (∞ : ℕ∞ω) ≠ 0)).inter
    (hF.union hF').isOpen_compl).connectedComponentIn
  have hΩF : Ω ⊆ (F ∪ F')ᶜ := fun y hy => (connectedComponentIn_subset _ _ hy).2
  have hxΩ : x₀ ∈ Ω := mem_connectedComponentIn ⟨hint, fun h => h.elim hxF hxF'⟩
  refine ⟨Ω, hΩo, isPreconnected_connectedComponentIn,
    fun z hz => (connectedComponentIn_subset _ _ hz).1, exists_inner_mem T f hΩo hxΩ,
    exists_inner_mem T' f' hΩo (z := faceMapping T' b _) (hx₀' ▸ hxΩ), ?_⟩
  have e := boundary_push_sub_mem f ha
  have e' := boundary_push_sub_mem f' hb
  rw [show f'.comp (T'.triangle b) = f.comp (T.triangle a) from
    ContinuousMap.ext fun q => (hab q).symm] at e'
  have key := add_mem (singularChainsIn_mono (subset_union_left.trans
    (subset_compl_comm.1 hΩF)) 2 e) (Submodule.smul_mem _
      (if T.outgoing a = T'.outgoing b then (-1 : ℤ) else 1) (singularChainsIn_mono
        (subset_union_right.trans (subset_compl_comm.1 hΩF)) 2 e'))
  rw [map_add, map_zsmul]
  convert key using 1
  have hss : (if T.outgoing a = T'.outgoing b then (-1 : ℤ) else 1) * s' = -s := by
    rw [hs, hs']
    cases T.outgoing a <;> cases T'.outgoing b <;> simp
  rw [smul_sub, Finsupp.smul_single, smul_eq_mul, hss, Finsupp.single_neg]
  abel

variable (hc : ∀ t y, (∀ i, 0 < y i) →
    Manifold.IsLocalCycleAt o (singularChainPush 3 f T.chain) (f (T.cell t y)))

include hf hf' ha hb hab hint hc

/-- **Opposite signs at a common free triangle** of two systems that are carried side by side into
an oriented manifold as local cycles. -/
theorem outgoing_eq_not (hc' : ∀ t y, (∀ i, 0 < y i) →
      Manifold.IsLocalCycleAt o (singularChainPush 3 f' T'.chain) (f' (T'.cell t y)))
    (hd : ∀ t y, (∀ i, 0 < y i) → f (T.cell t y) ∉ range f')
    (hd' : ∀ t y, (∀ i, 0 < y i) → f' (T'.cell t y) ∉ range f) :
    T.outgoing a = !T'.outgoing b := by
  obtain ⟨Ω, hΩo, hΩc, hΩi, ⟨t, y, hy, hyΩ⟩, ⟨t', y', hy', hyΩ'⟩, hbd⟩ :=
    exists_region hf hf' ha hb hab hint
  have key := FieldTheoryResults.CutExterior.sign_eq_of_boundary_avoid hΩo hΩc hΩi hbd (κ := 1) hyΩ' hyΩ
    (hc t y hy) (singularChainPush_mem_singularChainsIn_of_forall 3 f' (T := {f (T.cell t y)}ᶜ)
      (fun z e => hd t y hy ⟨z, e⟩) _)
    (singularChainPush_mem_singularChainsIn_of_forall 3 f (T := {f' (T'.cell t' y')}ᶜ)
      (fun z e => hd' t' y' hy' ⟨z, e⟩) _)
    (by rw [one_smul]; exact hc' t' y' hy') (one_mul 1)
  revert key
  cases T.outgoing a <;> cases T'.outgoing b <;> simp

/-- **A system that continues a local cycle** with the opposite sign at a common free triangle is a
local cycle at an inner point of a tetrahedron. -/
theorem exists_isLocalCycleAt (hd : ∀ t y, (∀ i, 0 < y i) → f (T.cell t y) ∉ range f')
    (hd' : ∀ t y, (∀ i, 0 < y i) → f' (T'.cell t y) ∉ range f)
    (hs : T.outgoing a = !T'.outgoing b) : ∃ t y, (∀ i, 0 < y i) ∧
    Manifold.IsLocalCycleAt o (singularChainPush 3 f' T'.chain) (f' (T'.cell t y)) := by
  obtain ⟨Ω, hΩo, hΩc, hΩi, ⟨t, y, hy, hyΩ⟩, ⟨t', y', hy', hyΩ'⟩, hbd⟩ :=
    exists_region hf hf' ha hb hab hint
  rw [if_neg (by rw [hs]; cases T'.outgoing b <;> simp), one_smul] at hbd
  have hA : singularChainPush 3 f T.chain ∈ singularChainsIn N {f' (T'.cell t' y')}ᶜ 3 :=
    singularChainPush_mem_singularChainsIn_of_forall 3 f (T := {f' (T'.cell t' y')}ᶜ)
      (fun z e => hd' t' y' hy' ⟨z, e⟩) _
  have hB : singularChainPush 3 f' T'.chain ∈ singularChainsIn N {f (T.cell t y)}ᶜ 3 :=
    singularChainPush_mem_singularChainsIn_of_forall 3 f' (T := {f (T.cell t y)}ᶜ)
      (fun z e => hd t y hy ⟨z, e⟩) _
  set A := singularChainPush 3 f T.chain
  set B := singularChainPush 3 f' T'.chain
  have h₁ := (HomologousRel.refl {f (T.cell t y)}ᶜ A).add (HomologousRel.of_mem hB)
  rw [add_zero] at h₁
  have h₂ := (HomologousRel.of_mem hA).add (HomologousRel.refl {f' (T'.cell t' y')}ᶜ B)
  rw [zero_add] at h₂
  exact ⟨t', y', hy', (((hc t y hy).of_homologousRel h₁.symm).of_isPreconnected
    finrank_euclideanSpace_fin hΩo hΩc hΩi hbd hyΩ hyΩ').of_homologousRel h₂⟩

end Common

end FurtherTheorems.GraphHQFT

end
