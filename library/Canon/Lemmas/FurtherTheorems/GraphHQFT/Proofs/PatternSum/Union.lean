/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Orientation
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Part

/-!
# Unions of regions

A region is glued from two parts that meet in common triangles.  Systems of tetrahedra in the parts
together are a system in the whole.

## Main definitions

* `FurtherTheorems.GraphHQFT.Region.Gluing`: regions glued from two parts.

## Main results

* `FurtherTheorems.GraphHQFT.Region.Gluing.isSeam`: systems in the parts meet in a seam.
* `FurtherTheorems.GraphHQFT.Region.Gluing.exists_union`: their union.
-/

open Function Set CategoryTheory MonoidalCategory TensorCat HQFT HQFT.StateSum DefectTQFT
  DefectTQFT.SurgeryHQFT DefectTQFT.TetraSystem FieldTheoryResults.RimSystem FieldTheoryResults.DeltaSurface
  AlgebraicTopology Module
open FieldTheoryResults.Orbifold (faceMapping freeFaces)
open scoped Manifold

universe w w' v' v₁ u₁

noncomputable section

namespace FurtherTheorems.GraphHQFT

/-- The chain of a system with two parts is the sum of their chains. -/
theorem chain_eq_push_add_push {W W₁ W₂ : Type} [TopologicalSpace W] [TopologicalSpace W₁]
    [TopologicalSpace W₂] {B : Set W} {B₁ : Set W₁} {B₂ : Set W₂} {T₁ : TetraSystem W₁ B₁}
    {T₂ : TetraSystem W₂ B₂} {U : TetraSystem W B} {i₁ : C(W₁, W)} {i₂ : C(W₂, W)}
    (e : Fin T₁.card ⊕ Fin T₂.card ≃ Fin U.card) (h₁ : IsPart T₁ U i₁ (e ∘ Sum.inl))
    (h₂ : IsPart T₂ U i₂ (e ∘ Sum.inr)) :
    U.chain = singularChainPush 3 i₁ T₁.chain + singularChainPush 3 i₂ T₂.chain := by
  simp only [TetraSystem.chain, map_sum, singularChainPush_single_ofMap]
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun t _ => ?_) (Finset.sum_congr rfl fun t _ => ?_)
  · rw [show U.cell (e (Sum.inl t)) = i₁.comp (T₁.cell t) from ContinuousMap.ext (h₁.cell_eq t),
      show U.positive (e (Sum.inl t)) = T₁.positive t from h₁.positive_eq t]
  · rw [show U.cell (e (Sum.inr t)) = i₂.comp (T₂.cell t) from ContinuousMap.ext (h₂.cell_eq t),
      show U.positive (e (Sum.inr t)) = T₂.positive t from h₂.positive_eq t]

namespace Region

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]

theorem IsRegular.isClosed_rim {P : Region X x} (hP : P.IsRegular) : IsClosed P.rim := by
  obtain ⟨n, e, -⟩ := hP.isClosedPattern
  have : Finite P.Index := .of_equiv _ e
  exact isClosed_iUnion_of_finite fun i => (isCompact_range (P.face i).continuous).isClosed

/-- **A region glued from two parts** that meet in common triangles; the other triangles of the
parts are those of the region. -/
structure Gluing (P₀ P₁ P : Region X x) (φ : FundamentalGroup.Concat X x ≃* G) where
  /-- The first part. -/
  left : P₀.Part P φ
  /-- The second part. -/
  right : P₁.Part P φ
  carrier_subset : P.carrier ⊆ left.map '' P₀.carrier ∪ right.map '' P₁.carrier
  /-- The indices of the common triangles. -/
  Common : Type
  /-- A common triangle in the first part. -/
  first : Common → P₀.Index
  /-- A common triangle in the second part. -/
  second : Common → P₁.Index
  injective_first : Injective first
  injective_second : Injective second
  face_eq : ∀ c q, left.map (P₀.face (first c) q) = right.map (P₁.face (second c) q)
  exists_of_eq : ∀ q₀ ∈ P₀.carrier, ∀ q₁ ∈ P₁.carrier, left.map q₀ = right.map q₁ →
    ∃ c q, P₀.face (first c) q = q₀
  exists_left : ∀ i ∉ range first, ∃ j, ∀ q, P.face j q = left.map (P₀.face i q)
  exists_right : ∀ i ∉ range second, ∃ j, ∀ q, P.face j q = right.map (P₁.face i q)
  face_cases : ∀ j, (∃ i ∉ range first, ∀ q, P.face j q = left.map (P₀.face i q)) ∨
    ∃ i ∉ range second, ∀ q, P.face j q = right.map (P₁.face i q)

namespace Gluing

variable {P₀ P₁ P : Region X x} {φ : FundamentalGroup.Concat X x ≃* G} (g : Gluing P₀ P₁ P φ)

/-- The two parts in the other order. -/
def symm (hP₁ : P₁.IsProper) : Gluing P₁ P₀ P φ where
  left := g.right
  right := g.left
  carrier_subset := g.carrier_subset.trans (union_comm _ _).le
  Common := g.Common
  first := g.second
  second := g.first
  injective_first := g.injective_second
  injective_second := g.injective_first
  face_eq c q := (g.face_eq c q).symm
  exists_of_eq q₁ h₁ q₀ h₀ h := by
    obtain ⟨c, q, rfl⟩ := g.exists_of_eq q₀ h₀ q₁ h₁ h.symm
    exact ⟨c, q, g.right.injOn (hP₁.face_mem _ q) h₁ ((g.face_eq c q).symm.trans h.symm)⟩
  exists_left := g.exists_right
  exists_right := g.exists_left
  face_cases j := (g.face_cases j).symm

variable (S₀ : P₀.System φ) (S₁ : P₁.System φ) (T : P.System φ) (h₀ : P₀.IsProper)
  (h₁ : P₁.IsProper)

include S₀ S₁ h₀ h₁ in
/-- The inner points of the common triangles are inner points of the region. -/
theorem map_face_notMem (c : g.Common) {q : stdSimplex ℝ (Fin 3)} (hq : ∀ l, q l ≠ 0) :
    g.left.map (P₀.face (g.first c) q) ∉ P.rim := fun h => by
  obtain ⟨j, q', e⟩ := mem_iUnion.1 h
  rcases g.face_cases j with ⟨i, hi, hij⟩ | ⟨i, hi, hij⟩
  · obtain ⟨rfl, -⟩ := S₀.eq_of_face_eq h₀ hq (g.left.injOn (h₀.face_mem _ q) (h₀.face_mem _ q')
      (e.symm.trans (hij q')))
    exact hi (mem_range_self c)
  · obtain ⟨rfl, -⟩ := S₁.eq_of_face_eq h₁ hq (g.right.injOn (h₁.face_mem _ q) (h₁.face_mem _ q')
      ((g.face_eq c q).symm.trans (e.symm.trans (hij q'))))
    exact hi (mem_range_self c)

include h₀ h₁ in
/-- Matched faces are over common triangles. -/
theorem exists_of_isMatched {a : Fin S₀.system.card × Fin 4} {b : Fin S₁.system.card × Fin 4}
    (h : IsMatched S₀.system S₁.system (g.left.lift S₀ T) (g.right.lift S₁ T) a b) :
    ∃ c, (∀ q, S₀.place (faceMapping S₀.system a q) = P₀.face (g.first c) q) ∧
      ∀ q, S₁.place (faceMapping S₁.system b q) = P₁.face (g.second c) q := by
  obtain ⟨i, hi⟩ := (S₀.mem_freeFaces _).1 ⟨a, h.1, rfl⟩
  obtain ⟨j, hj⟩ := (S₁.mem_freeFaces _).1 ⟨b, h.2.1, rfl⟩
  have key : ∀ q, g.left.map (P₀.face i q) = g.right.map (P₁.face j q) := fun q => by
    rw [← hi, ← hj, ← g.left.place_lift S₀ T, ← g.right.place_lift S₁ T, h.2.2 q]
  obtain ⟨c, q, hq⟩ := g.exists_of_eq _ (h₀.face_mem i stdSimplex.barycenter) _
    (h₁.face_mem j stdSimplex.barycenter) (key _)
  obtain ⟨rfl, -⟩ := S₀.eq_of_face_eq h₀ barycenter_ne_zero hq.symm
  exact ⟨c, hi, fun q => (hj q).trans (g.right.injOn (h₁.face_mem _ q) (h₁.face_mem _ q)
    ((key q).symm.trans (g.face_eq c q)))⟩

/-- Free faces over a common triangle are matched. -/
theorem isMatched_of_eq {a : Fin S₀.system.card × Fin 4} {b : Fin S₁.system.card × Fin 4}
    (ha : S₀.system.mate a = none) (hb : S₁.system.mate b = none) {c : g.Common}
    (hac : ∀ q, S₀.place (faceMapping S₀.system a q) = P₀.face (g.first c) q)
    (hbc : ∀ q, S₁.place (faceMapping S₁.system b q) = P₁.face (g.second c) q) :
    IsMatched S₀.system S₁.system (g.left.lift S₀ T) (g.right.lift S₁ T) a b :=
  ⟨ha, hb, fun q => T.isEmbedding.injective (by
    rw [g.left.place_lift, g.right.place_lift, hac, hbc, g.face_eq])⟩

/-- The inner points of the tetrahedra of one part are not in the other part. -/
theorem map_place_cell_notMem {t : Fin S₀.system.card} {y : stdSimplex ℝ (Fin 4)}
    (hy : ∀ i, 0 < y i) :
    g.left.map (S₀.place (S₀.system.cell t y)) ∉ range (g.right.onSpace S₁) := by
  rintro ⟨z, hz⟩
  obtain ⟨c, q, hq⟩ := g.exists_of_eq _ (S₀.place_mem _) _ (S₁.place_mem z) hz.symm
  exact S₀.place_cell_notMem hy (mem_iUnion.2 ⟨_, q, hq⟩)

include h₀ h₁

/-- **Systems in the two parts meet in a seam.** -/
theorem isSeam (hP : P.IsRegular) :
    IsSeam S₀.system S₁.system (g.left.lift S₀ T) (g.right.lift S₁ T) := by
  refine isSeam_of_isGlued (g.left.injective_lift S₀ T) (g.right.injective_lift S₁ T) (fun w => ?_)
    (fun a b hab => ?_) (fun z z' h => ?_) S₀.isGlued S₁.isGlued
  · rcases g.carrier_subset (T.place_mem w) with ⟨q, hq, e⟩ | ⟨q, hq, e⟩
    · obtain ⟨z, rfl⟩ := S₀.range_place.ge hq
      exact .inl ⟨z, T.isEmbedding.injective ((g.left.place_lift S₀ T z).trans e)⟩
    · obtain ⟨z, rfl⟩ := S₁.range_place.ge hq
      exact .inr ⟨z, T.isEmbedding.injective ((g.right.place_lift S₁ T z).trans e)⟩
  · obtain ⟨c, hac, hbc⟩ := g.exists_of_isMatched S₀ S₁ T h₀ h₁ hab
    refine outgoing_eq_not (f := g.left.onSpace S₀) (f' := g.right.onSpace S₁)
      (o := P.around.orientation.toOrientation) (g.left.injective_onSpace S₀)
      (g.right.injective_onSpace S₁) hab.1 hab.2.1 (fun q => ?_) ?_
      (fun t y hy => g.left.isLocalCycleAt_place S₀ (S₀.place_cell_notMem hy))
      (fun t y hy => g.right.isLocalCycleAt_place S₁ (S₁.place_cell_notMem hy))
      (fun t y hy => ?_) fun t y hy => ?_
    · exact (congrArg g.left.map (hac q)).trans
        ((g.face_eq c q).trans (congrArg g.right.map (hbc q)).symm)
    · exact hP.inner_subset ⟨g.left.mapsTo (S₀.place_mem _), fun h =>
        g.map_face_notMem S₀ S₁ h₀ h₁ c barycenter_ne_zero (congrArg g.left.map (hac _) ▸ h)⟩
    · exact g.map_place_cell_notMem S₀ S₁ hy
    · exact (g.symm h₁).map_place_cell_notMem S₁ S₀ hy
  · obtain ⟨c, q, hq⟩ := g.exists_of_eq _ (S₀.place_mem z) _ (S₁.place_mem z')
      (by rw [← g.left.place_lift S₀ T, h, g.right.place_lift])
    obtain ⟨a, ha, hac⟩ := S₀.exists_faceMapping_eq h₀ (g.first c)
    obtain ⟨b, hb, hbc⟩ := S₁.exists_faceMapping_eq h₁ (g.second c)
    exact ⟨a, b, q, g.isMatched_of_eq S₀ S₁ T ha hb hac hbc,
      S₀.isEmbedding.injective ((hac q).trans hq)⟩

/-- A free face of a system in the first part is matched if it is over a common triangle. -/
theorem forall_not_isMatched_iff {a : Fin S₀.system.card × Fin 4} (ha : S₀.system.mate a = none)
    {i : P₀.Index} (hi : ∀ q, S₀.place (faceMapping S₀.system a q) = P₀.face i q) :
    (∀ b, ¬IsMatched S₀.system S₁.system (g.left.lift S₀ T) (g.right.lift S₁ T) a b) ↔
      i ∉ range g.first := by
  constructor
  · rintro h ⟨c, rfl⟩
    obtain ⟨b, hb, hbc⟩ := S₁.exists_faceMapping_eq h₁ (g.second c)
    exact h b (g.isMatched_of_eq S₀ S₁ T ha hb hi hbc)
  · intro h b hb
    obtain ⟨c, hc, -⟩ := g.exists_of_isMatched S₀ S₁ T h₀ h₁ hb
    obtain ⟨rfl, -⟩ := S₀.eq_of_face_eq h₀ barycenter_ne_zero ((hc _).symm.trans (hi _))
    exact h (mem_range_self c)

/-- The free faces of a system in the first part that are not matched are those on the triangles of
the region. -/
theorem lift_cell_mem_iff (t : Fin S₀.system.card) (y : stdSimplex ℝ (Fin 4))
    (hy : (Finset.univ.filter fun i => y i = 0).card ≤ 1) :
    g.left.lift S₀ T (S₀.system.cell t y) ∈ T.place ⁻¹' P.rim ↔
      ∃ j, y j = 0 ∧ S₀.system.mate (t, j) = none ∧
        ∀ b, ¬IsMatched S₀.system S₁.system (g.left.lift S₀ T) (g.right.lift S₁ T) (t, j) b := by
  have hface : ∀ {i q}, P₀.face i q = S₀.place (S₀.system.cell t y) →
      ∃ j, y = stdSimplex.map j.succAbove q ∧ S₀.system.mate (t, j) = none ∧
        ∀ q, S₀.place (faceMapping S₀.system (t, j) q) = P₀.face i q := fun {i q} h => by
    obtain ⟨⟨t', j⟩, ha, hi⟩ := S₀.exists_faceMapping_eq h₀ i
    obtain ⟨rfl, rfl⟩ := eq_face_of_cell_eq ha hy
      (S₀.isEmbedding.injective (h.symm.trans (hi q).symm))
    exact ⟨j, rfl, ha, hi⟩
  rw [mem_preimage, g.left.place_lift]
  constructor
  · intro h
    obtain ⟨j, q, e⟩ := mem_iUnion.1 h
    rcases g.face_cases j with ⟨i, hi, hij⟩ | ⟨i, hi, hij⟩
    · obtain ⟨j, rfl, hm, hj⟩ := hface (g.left.injOn (h₀.face_mem i q) (S₀.place_mem _)
        ((hij q).symm.trans e))
      exact ⟨j, stdSimplex.map_succAbove_apply_self j q, hm,
        (g.forall_not_isMatched_iff S₀ S₁ T h₀ h₁ hm hj).2 hi⟩
    · obtain ⟨c, q', hq'⟩ := g.exists_of_eq _ (S₀.place_mem _) _ (h₁.face_mem i q)
        (e.symm.trans (hij q))
      obtain ⟨j', rfl, -, -⟩ := hface hq'
      have h0 : ∀ l, q' l ≠ 0 := fun l hl => Fin.succAbove_ne j' l <| Finset.card_le_one.1 hy _
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, (stdSimplex.map_succAbove_apply j' q' l).trans hl⟩)
        j' (Finset.mem_filter.2 ⟨Finset.mem_univ _, stdSimplex.map_succAbove_apply_self j' q'⟩)
      obtain ⟨rfl, -⟩ := S₁.eq_of_face_eq h₁ h0 (g.right.injOn (h₁.face_mem _ q') (h₁.face_mem _ q)
        ((g.face_eq c q').symm.trans ((congrArg g.left.map hq').trans (e.symm.trans (hij q)))))
      exact absurd (mem_range_self c) hi
  · rintro ⟨j, hj, hm, hb⟩
    obtain ⟨q, rfl⟩ := stdSimplex.exists_map_succAbove_eq j y hj
    obtain ⟨i, hi⟩ := (S₀.mem_freeFaces _).1 ⟨(t, j), hm, rfl⟩
    obtain ⟨j', hj'⟩ := g.exists_left i ((g.forall_not_isMatched_iff S₀ S₁ T h₀ h₁ hm hi).1 hb)
    exact mem_iUnion.2 ⟨j', q, (hj' q).trans (congrArg g.left.map (hi q).symm)⟩

/-- The free faces of a system in the first part that are not matched, in the region. -/
theorem exists_face_left_iff (f : stdSimplex ℝ (Fin 3) → T.Space) :
    (∃ a, S₀.system.mate a = none ∧
      (∀ b, ¬IsMatched S₀.system S₁.system (g.left.lift S₀ T) (g.right.lift S₁ T) a b) ∧
        f = g.left.lift S₀ T ∘ faceMapping S₀.system a) ↔
      ∃ i ∉ range g.first, ∀ q, T.place (f q) = g.left.map (P₀.face i q) := by
  constructor
  · rintro ⟨a, ha, hb, rfl⟩
    obtain ⟨i, hi⟩ := (S₀.mem_freeFaces _).1 ⟨a, ha, rfl⟩
    exact ⟨i, (g.forall_not_isMatched_iff S₀ S₁ T h₀ h₁ ha hi).1 hb, fun q =>
      (g.left.place_lift S₀ T _).trans (congrArg g.left.map (hi q))⟩
  · rintro ⟨i, hi, hf⟩
    obtain ⟨a, ha, hai⟩ := S₀.exists_faceMapping_eq h₀ i
    exact ⟨a, ha, (g.forall_not_isMatched_iff S₀ S₁ T h₀ h₁ ha hai).2 hi, funext fun q =>
      T.isEmbedding.injective ((hf q).trans ((congrArg g.left.map (hai q)).symm.trans
        (g.left.place_lift S₀ T _).symm))⟩

omit h₀ h₁ in
/-- At an inner point of a tetrahedron of one part the sum of the chains is a local cycle. -/
theorem isLocalCycleAt_add {t : Fin S₀.system.card} {y : stdSimplex ℝ (Fin 4)}
    (hy : ∀ i, 0 < y i) : Manifold.IsLocalCycleAt P.around.orientation.toOrientation
      (singularChainPush 3 (g.left.onSpace S₀) S₀.system.chain +
        singularChainPush 3 (g.right.onSpace S₁) S₁.system.chain)
      (g.left.map (S₀.place (S₀.system.cell t y))) := by
  have h := (HomologousRel.refl {g.left.map (S₀.place (S₀.system.cell t y))}ᶜ
    (singularChainPush 3 (g.left.onSpace S₀) S₀.system.chain)).add (HomologousRel.of_mem
      (singularChainPush_mem_singularChainsIn_of_forall 3 (g.right.onSpace S₁)
        (T := {g.left.map (S₀.place (S₀.system.cell t y))}ᶜ)
        (fun z e => g.map_place_cell_notMem S₀ S₁ hy ⟨z, e⟩) S₁.system.chain))
  rw [add_zero] at h
  exact (g.left.isLocalCycleAt_place S₀ (S₀.place_cell_notMem hy)).of_homologousRel h.symm

/-- **The union of systems in the two parts is a system in the region.** -/
theorem exists_union (hP : P.IsRegular) :
    ∃ (U : TetraSystem T.Space (T.place ⁻¹' P.rim))
      (e : Fin S₀.system.card ⊕ Fin S₁.system.card ≃ Fin U.card),
      IsPart S₀.system U (g.left.lift S₀ T) (e ∘ Sum.inl) ∧
      IsPart S₁.system U (g.right.lift S₁ T) (e ∘ Sum.inr) ∧ U.IsGlued ∧
      (∀ z, T.place z ∉ P.rim → Manifold.IsLocalCycleAt P.around.orientation.toOrientation
        (singularChainPush 3 T.place U.chain) (T.place z)) ∧
      ∀ f, f ∈ freeFaces U ↔ ∃ j, ∀ q, T.place (f q) = P.face j q := by
  have hsymm : ∀ {a b}, IsMatched S₀.system S₁.system (g.left.lift S₀ T) (g.right.lift S₁ T) a b ↔
      IsMatched S₁.system S₀.system (g.right.lift S₁ T) (g.left.lift S₀ T) b a :=
    ⟨fun h => ⟨h.2.1, h.1, fun w => (h.2.2 w).symm⟩, fun h => ⟨h.2.1, h.1, fun w => (h.2.2 w).symm⟩⟩
  obtain ⟨U, e, hU₀, hU₁, hU, -, -, -, hfree⟩ := (g.isSeam S₀ S₁ T h₀ h₁ hP).exists_join
    (T.place ⁻¹' P.rim) (g.lift_cell_mem_iff S₀ S₁ T h₀ h₁) fun t y hy =>
      ((g.symm h₁).lift_cell_mem_iff S₁ S₀ T h₁ h₀ t y hy).trans <| exists_congr fun j =>
        and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun a =>
          not_congr hsymm.symm
  have hplace₀ : ∀ z, T.place (g.left.lift S₀ T z) = g.left.map (S₀.place z) :=
    g.left.place_lift S₀ T
  have hplace₁ : ∀ z, T.place (g.right.lift S₁ T z) = g.right.map (S₁.place z) :=
    g.right.place_lift S₁ T
  refine ⟨U, e, hU₀, hU₁, hU, fun z hz => ?_, fun f => ?_⟩
  · have : LocallyConnectedSpace P.around.W :=
      ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 3) P.around.W
    set Ω : Set P.around.W := connectedComponentIn (P.carrier \ P.rim) (T.place z)
    have hΩ : IsOpen Ω := hP.isOpen_inner.connectedComponentIn
    have hzΩ : T.place z ∈ Ω := mem_connectedComponentIn ⟨T.place_mem z, hz⟩
    have hchain : singularChainPush 3 T.place U.chain =
        singularChainPush 3 (g.left.onSpace S₀) S₀.system.chain +
          singularChainPush 3 (g.right.onSpace S₁) S₁.system.chain := by
      rw [chain_eq_push_add_push e hU₀ hU₁, map_add, ← singularChainPush_comp,
        ← singularChainPush_comp, show T.place.comp (g.left.lift S₀ T) = g.left.onSpace S₀
          from ContinuousMap.ext hplace₀, show T.place.comp (g.right.lift S₁ T) =
            g.right.onSpace S₁ from ContinuousMap.ext hplace₁]
    obtain ⟨t, y, hy, hyΩ⟩ := exists_inner_mem U T.place hΩ hzΩ
    refine Manifold.IsLocalCycleAt.of_isPreconnected finrank_euclideanSpace_fin hΩ
      isPreconnected_connectedComponentIn
      (fun w hw => hP.inner_subset (connectedComponentIn_subset _ _ hw)) ?_ hyΩ hzΩ ?_
    · rw [singularChainBoundary_singularChainPush]
      refine singularChainPush_mem_singularChainsIn _ T.place (T := Ωᶜ)
        (fun w hw hwΩ => (connectedComponentIn_subset _ _ hwΩ).2 hw)
        (U.boundary_chain_mem (hP.isClosed_rim.preimage T.place.continuous))
    · rw [hchain]
      obtain ⟨t | t, rfl⟩ := e.surjective t
      · rw [show U.cell (e (.inl t)) y = _ from hU₀.cell_eq t y, hplace₀]
        exact g.isLocalCycleAt_add S₀ S₁ hy
      · rw [show U.cell (e (.inr t)) y = _ from hU₁.cell_eq t y, hplace₁,
          add_comm (singularChainPush 3 (g.left.onSpace S₀) _)]
        exact (g.symm h₁).isLocalCycleAt_add S₁ S₀ hy
  · rw [hfree]
    refine (or_congr (g.exists_face_left_iff S₀ S₁ T h₀ h₁ f) ((exists_congr fun b =>
      and_congr_right fun _ => and_congr_left' (forall_congr' fun a => not_congr hsymm)).trans
        ((g.symm h₁).exists_face_left_iff S₁ S₀ T h₁ h₀ f))).trans ⟨?_, ?_⟩
    · rintro (⟨i, hi, hf⟩ | ⟨i, hi, hf⟩)
      · exact (g.exists_left i hi).imp fun j hj q => (hf q).trans (hj q).symm
      · exact (g.exists_right i hi).imp fun j hj q => (hf q).trans (hj q).symm
    · rintro ⟨j, hj⟩
      exact (g.face_cases j).imp (fun ⟨i, hi, h⟩ => ⟨i, hi, fun q => (hj q).trans (h q)⟩)
        fun ⟨i, hi, h⟩ => ⟨i, hi, fun q => (hj q).trans (h q)⟩

end Gluing

end Region

end FurtherTheorems.GraphHQFT

end
