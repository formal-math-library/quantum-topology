/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.Continuity
import Canon.Lemmas.KTheory.Sections.Pieces

/-!
# Exhaustion by open parts

The values of a function vanishing at infinity with values in the sections are small outside one
compact set of the base, so a cut off of the function lies over one part of an increasing open
exhaustion.  The suspended groups of a part are then exhausted by those of the open parts: if
these all vanish, so do those of the whole.

## Main results

* `KTheory.CompactOperatorBundle.exists_isCompact_forall_value_lt`: uniform smallness.
* `KTheory.CompactOperatorBundle.eq_zero_of_exhaustion`: vanishing passes to an increasing union.
-/

open Topology
open scoped ZeroAtInfty
open ZeroAtInftyContinuousMap

noncomputable section

namespace KTheory.CompactOperatorBundle

variable {G X X' X'' H P P' P'' : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace X'] [MulAction G X'] [ContinuousSMul G X']
  [TopologicalSpace X''] [MulAction G X''] [ContinuousSMul G X'']
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace P'] [MulAction G P']
  [TopologicalSpace P''] [MulAction G P'']
  {τ : CompactOperatorBundle G X H P} {τ' : CompactOperatorBundle G X' H P'}
  {τ'' : CompactOperatorBundle G X'' H P''}

/-- Extensions of sections by zero compose. -/
theorem IsBundleMap.extend_extend [T2Space X] [T2Space X'] {f : X' → X} {F : P' → P}
    {f' : X'' → X'} {F' : P'' → P'} (hb : IsBundleMap τ' τ f F) (hb' : IsBundleMap τ'' τ' f' F')
    (hf : IsOpenEmbedding f) (hf' : IsOpenEmbedding f') {f'' : X'' → X} {F'' : P'' → P}
    (hb'' : IsBundleMap τ'' τ f'' F'') (hf'' : IsOpenEmbedding f'') (he : f'' = f ∘ f')
    (hE : F'' = F ∘ F') (s : τ''.Sections) :
    hb.extend hf (hb'.extend hf' s) = hb''.extend hf'' s := Sections.ext fun q => by
  subst he hE
  by_cases hq : τ.proj q ∈ Set.range (f ∘ f')
  · obtain ⟨p, rfl⟩ := hb''.exists_map_eq hq
    rw [hb''.extend_apply_map]
    exact (hb.extend_apply_map hf _ (F' p)).trans (hb'.extend_apply_map hf' s p)
  · rw [hb''.extend_apply_of_not_mem hf'' _ hq]
    by_cases hq' : τ.proj q ∈ Set.range f
    · obtain ⟨p, rfl⟩ := hb.exists_map_eq hq'
      rw [hb.extend_apply_map]
      refine hb'.extend_apply_of_not_mem hf' _ ?_
      rintro ⟨z, hz⟩
      exact hq ⟨z, by rw [Function.comp_apply, hz, hb.proj_map]⟩
    · exact hb.extend_apply_of_not_mem hf _ hq'

/-- **The values of a function vanishing at infinity with values in the sections are small
outside one compact set of the base.** -/
theorem exists_isCompact_forall_value_lt {Y : Type*} [TopologicalSpace Y]
    (φ : C₀(Y, τ.Sections)) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : Set X, IsCompact L ∧ ∀ y p, τ.proj p ∉ L → ‖φ y p‖ < ε := by
  obtain ⟨K, hK, hout⟩ := exists_isCompact_forall_norm_lt φ hε
  obtain ⟨t, -, ht, hcov⟩ := (hK.image (map_continuous φ)).finite_cover_balls (half_pos hε)
  choose L hL hLout using fun a : τ.Sections => a.isSection.2.2.2 (ε / 2) (half_pos hε)
  refine ⟨⋃ a ∈ t, L a, ht.isCompact_biUnion fun a _ => hL a, fun y p hp => ?_⟩
  by_cases hy : y ∈ K
  · obtain ⟨a, ha, hya⟩ := Set.mem_iUnion₂.1 (hcov ⟨y, hy, rfl⟩)
    have h₁ : ‖φ y p - a p‖ < ε / 2 := by
      rw [← Sections.sub_apply]
      exact ((φ y - a).norm_apply_le p).trans_lt
        (by simpa [dist_eq_norm] using Metric.mem_ball.1 hya)
    have h₂ : ‖a p‖ < ε / 2 := hLout a p fun h => hp (Set.mem_iUnion₂.2 ⟨a, ha, h⟩)
    calc ‖φ y p‖ = ‖(φ y p - a p) + a p‖ := by rw [sub_add_cancel]
      _ ≤ ‖φ y p - a p‖ + ‖a p‖ := norm_add_le _ _
      _ < ε := by linarith
  · exact ((φ y).norm_apply_le p).trans_lt (hout y hy)

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space X]

/-- **The suspended groups of an increasing union of open parts vanish when those of the parts
do.** -/
theorem eq_zero_of_exhaustion {S : SubMulAction G X} [LocallyCompactSpace S]
    (U : ℕ → SubMulAction G X) (hsub : ∀ k, (U k : Set X) ⊆ S)
    (ho : ∀ k, IsOpenEmbedding (Set.inclusion (hsub k)))
    (hmono : ∀ {i k}, i ≤ k → (U i : Set X) ⊆ U k)
    (hcover : ∀ x ∈ S, ∃ k, x ∈ U k) {j : ℕ} (h0 : ∀ k (z : τ.PartK (U k) j), z = 0)
    (x : τ.PartK S j) : x = 0 := by
  have hs := fun k => τ.isBundleMap_id.restrictParts (S' := U k) (S := S) (h := hsub k)
  have ht := fun i k (h : i ≤ k) =>
    τ.isBundleMap_id.restrictParts (S' := U i) (S := U k) (h := hmono h)
  have hto : ∀ i k (h : i ≤ k), IsOpenEmbedding (Set.inclusion (hmono h)) := fun i k h =>
    IsOpenEmbedding.inclusion (hmono h) <| by
      rw [show (Subtype.val ⁻¹' (U i : Set X) : Set (U k : Set X)) =
          Set.inclusion (hsub k) ⁻¹' Set.range (Set.inclusion (hsub i)) from Set.ext fun z => by
        rw [Set.range_inclusion]; rfl]
      exact (ho i).isOpen_range.preimage (continuous_inclusion (hsub k))
  have comp : ∀ i k (h : i ≤ k) (s : (τ.restrict (U i)).Sections),
      (hs k).extend (ho k) ((ht i k h).extend (hto i k h) s) = (hs i).extend (ho i) s :=
    fun i k h => (hs k).extend_extend (ht i k h) (ho k) (hto i k h) (hs i) (ho i) rfl rfl
  let Y := EuclideanSpace ℝ (Fin j)
  have hL : AlgAction.IsLimitCone (fun k => C₀(Y, (τ.restrict (U k)).Sections))
      ((τ.restrict S).sectionsAction.zeroAtInfty Y)
      (fun k => (τ.restrict (U k)).sectionsAction.zeroAtInfty Y)
      (fun {i k} h => mapValues Y ((ht i k h).extend (hto i k h))
        ((ht i k h).continuous_extend (hto i k h)))
      (fun k => mapValues Y ((hs k).extend (ho k)) ((hs k).continuous_extend (ho k))) :=
    { directed := fun i k => ⟨max i k, le_max_left _ _, le_max_right _ _⟩
      equivariant_map := fun h => ((ht _ _ h).isEquivariant_extend _).mapValues _
      equivariant_cone := fun k => ((hs k).isEquivariant_extend _).mapValues _
      continuous_cone := fun k => continuous_mapValues Y _ _
      map_map := fun h h' φ => ZeroAtInftyContinuousMap.ext fun y =>
        (hs _).extend_injective (ho _) (by
          simp only [mapValues_apply]
          rw [comp _ _ h', comp _ _ h, comp _ _ (h.trans h')])
      cone_map := fun h φ => ZeroAtInftyContinuousMap.ext fun y => comp _ _ h (φ y)
      norm_map_le := fun h φ => norm_le_of_forall (norm_nonneg φ) fun y =>
        ((ht _ _ h).norm_extend (hto _ _ h) _).le.trans (φ.norm_apply_le_norm y)
      exists_norm_map_lt := fun i φ ε hε => ⟨i, le_rfl, lt_of_le_of_lt
        (norm_le_of_forall (norm_nonneg _) fun y => by
          refine le_trans ?_ (norm_apply_le_norm
            (mapValues Y ((hs i).extend (ho i)) ((hs i).continuous_extend (ho i)) φ) y)
          exact ((ht i i le_rfl).norm_extend (hto i i le_rfl) _).le.trans_eq
            ((hs i).norm_extend (ho i) _).symm)
        hε⟩
      dense := fun φ ε hε => by
        obtain ⟨L, hL, hout⟩ := exists_isCompact_forall_value_lt φ (half_pos hε)
        obtain ⟨K, hK, hLK⟩ := exists_compact_superset hL
        obtain ⟨u, hu1, hu0, -, hu⟩ := exists_continuous_one_zero_of_isCompact hL
          isOpen_interior.isClosed_compl (Set.disjoint_compl_right_iff_subset.2 hLK)
        obtain ⟨k, hk⟩ := hK.elim_directed_cover (fun k => Set.range (Set.inclusion (hsub k)))
          (fun k => (ho k).isOpen_range)
          (fun z _ => Set.mem_iUnion.2 ((hcover z.1 z.2).imp fun k hk => ⟨⟨z.1, hk⟩, rfl⟩))
          (fun a b => ⟨max a b,
            fun z ⟨w, hw⟩ => ⟨⟨w.1, hmono (le_max_left a b) w.2⟩, hw⟩,
            fun z ⟨w, hw⟩ => ⟨⟨w.1, hmono (le_max_right a b) w.2⟩, hw⟩⟩)
        -- the cut off of a section
        let c : τ.frames S → ℂ := fun p => (u ((τ.restrict S).proj p) : ℝ)
        have hc : Continuous c := Complex.continuous_ofReal.comp
          (u.continuous.comp (τ.restrict S).continuous_proj)
        have hc1 : ∀ p, ‖c p‖ ≤ 1 := fun p => by
          simp only [c, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hu _).1]
          exact (hu _).2
        have hsec : ∀ a : (τ.restrict S).Sections,
            (τ.restrict S).IsSection fun p => c p • a p := fun a => by
          refine ⟨hc.smul a.isSection.1, fun p => (a.isSection.2.1 p).smul (c p), fun p v => ?_,
            fun δ hδ => ?_⟩
          · simp only [c, (τ.restrict S).proj_act, a.isSection.2.2.1, mul_smul_comm,
              smul_mul_assoc]
          · obtain ⟨M, hM, hMout⟩ := a.isSection.2.2.2 δ hδ
            exact ⟨M, hM, fun p hp => lt_of_le_of_lt
              ((norm_smul_le (c p) (a p)).trans (mul_le_of_le_one_left (norm_nonneg (a p)) (hc1 p)))
              (hMout p hp)⟩
        let cut : (τ.restrict S).Sections → (τ.restrict S).Sections := fun a =>
          Sections.mk _ (hsec a)
        have hcut : ∀ a p, cut a p = c p • a p := fun a p => rfl
        have hlift : ∀ a, ∃ t, (hs k).extend (ho k) t = cut a := fun a =>
          (hs k).exists_extend_eq (ho k) _ fun q hq => by
            have hq' : (τ.restrict S).proj q ∈ (interior K)ᶜ := fun h =>
              hq (hk (interior_subset h))
            rw [hcut, show c q = 0 by simp [c, hu0 hq'], zero_smul]
        choose lift hlift using hlift
        have hlip : ∀ a b, ‖lift a - lift b‖ ≤ ‖a - b‖ := fun a b => by
          rw [← (hs k).norm_extend (ho k), map_sub, hlift, hlift]
          refine (Sections.norm_le (norm_nonneg _)).2 fun p => ?_
          rw [Sections.sub_apply, hcut, hcut, ← smul_sub, ← Sections.sub_apply]
          exact (norm_smul_le _ _).trans
            ((mul_le_of_le_one_left (norm_nonneg _) (hc1 p)).trans ((a - b).norm_apply_le p))
        have hlift0 : lift 0 = 0 := (hs k).extend_injective (ho k) <| by
          rw [hlift, map_zero]
          exact Sections.ext fun p => smul_zero _
        have hlc : Continuous lift := Metric.continuous_iff.2 fun a δ hδ =>
          ⟨δ, hδ, fun b hb => by
            rw [dist_eq_norm] at hb ⊢
            exact (hlip b a).trans_lt hb⟩
        refine ⟨k, ⟨⟨fun y => lift (φ y), hlc.comp (map_continuous φ)⟩,
          (hlc.tendsto' 0 0 hlift0).comp (zero_at_infty φ)⟩, lt_of_le_of_lt
            (norm_le_of_forall (half_pos hε).le fun y => ?_) (half_lt_self hε)⟩
        refine (Sections.norm_le (half_pos hε).le).2 fun p => ?_
        show ‖((hs k).extend (ho k) (lift (φ y)) - φ y) p‖ ≤ ε / 2
        rw [hlift, Sections.sub_apply, hcut]
        by_cases hp : (τ.restrict S).proj p ∈ L
        · rw [show c p = 1 by simp [c, hu1 hp], one_smul, sub_self, norm_zero]
          exact (half_pos hε).le
        · have h1 : c p • φ y p - φ y p = (((u ((τ.restrict S).proj p) - 1 : ℝ)) : ℂ) • φ y p := by
            rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
          rw [h1]
          refine (norm_smul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) ?_).trans
            (hout y p hp).le)
          rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
          obtain ⟨g₁, g₂⟩ := hu ((τ.restrict S).proj p)
          constructor <;> linarith }
  obtain ⟨k, y, rfl⟩ := hL.exists_k0Map_eq x
  rw [h0 k y]
  exact map_zero _

end KTheory.CompactOperatorBundle
