/-
Charts of a space with a doubled subset.
-/
import Canon.AlgebraicTopology.InstantonFloer.Singular.Configuration
import Mathlib.Topology.LocalAtTarget

/-!
# Charts of a doubled space

The space `NonHausdorffDouble S p` doubles a space `X` along a subset `S` by a covering `p` of `S`.
Its projection to `X` is continuous, and a chart `ℝ × ℂ → X` that meets `S` in the line `ℝ × 0`
lifts, through a sheet of the covering over this line, to an open embedding into the doubled space.

* `NonHausdorffDouble.continuous_proj`: the projection is continuous.
* `InstantonFloer.isOpenEmbedding_sheetChart`: the lifted chart is an open embedding.
-/

open Set Topology

namespace NonHausdorffDouble

variable {X E : Type} [TopologicalSpace X] [TopologicalSpace E] {S : Set X} {p : E → S}

omit [TopologicalSpace X] [TopologicalSpace E] in
/-- Points of the doubled space are determined by their coordinate in the space or in the
covering. -/
theorem ext_toSum {a b : NonHausdorffDouble S p} (h : a.toSum = b.toSum) : a = b := by
  cases a
  cases b
  cases h
  rfl

/-- **The projection of a doubled space is continuous.** -/
theorem continuous_proj (hp : Continuous p) (hs : Function.Surjective p) :
    Continuous (proj : NonHausdorffDouble S p → X) := by
  refine continuous_def.2 fun U hU => ?_
  refine TopologicalSpace.isOpen_generateFrom_of_mem ⟨U, p ⁻¹' (Subtype.val ⁻¹' U), hU,
    (hU.preimage continuous_subtype_val).preimage hp, image_preimage_eq _ hs, ?_⟩
  ext ⟨x | e, h⟩ <;> rfl

end NonHausdorffDouble

namespace InstantonFloer

variable {Y E : Type} [TopologicalSpace Y] [TopologicalSpace E] {K : Set Y} {p : E → K}
  {φ : ℝ × ℂ → Y} {hφ : ∀ q, φ q ∈ K ↔ q.2 = 0} {s : ℝ → E}

omit [TopologicalSpace Y] [TopologicalSpace E] in
/-- On the line the lifted chart is the sheet. -/
theorem sheetChart_toSum_of_eq {q : ℝ × ℂ} (hq : q.2 = 0) :
    (sheetChart p φ hφ s q).toSum = .inr (s q.1) := by
  simp [sheetChart, hq]

omit [TopologicalSpace Y] [TopologicalSpace E] in
/-- Off the line the lifted chart is the chart. -/
theorem sheetChart_toSum_of_ne {q : ℝ × ℂ} (hq : q.2 ≠ 0) :
    (sheetChart p φ hφ s q).toSum = .inl (φ q) := by
  simp [sheetChart, hq]

omit [TopologicalSpace Y] [TopologicalSpace E] in
/-- The lifted chart lies over the chart. -/
theorem proj_sheetChart (hs : ∀ t, (p (s t) : Y) = φ (t, 0)) (q : ℝ × ℂ) :
    (sheetChart p φ hφ s q).proj = φ q := by
  by_cases hq : q.2 = 0
  · rw [NonHausdorffDouble.proj, sheetChart_toSum_of_eq hq, Sum.elim_inr, hs, ← hq]
  · rw [NonHausdorffDouble.proj, sheetChart_toSum_of_ne hq, Sum.elim_inl, id]

/-- The sheet of a covering over the line of a chart is an open map. -/
theorem isOpenMap_sheet (hp : IsCoveringMap p) (hφo : IsOpenEmbedding φ)
    (hφ : ∀ q, φ q ∈ K ↔ q.2 = 0) (hsc : Continuous s) (hs : ∀ t, (p (s t) : Y) = φ (t, 0)) :
    IsOpenMap s := by
  let e : ℝ ≃ₜ φ ⁻¹' K :=
    { toFun := fun t => ⟨(t, 0), (hφ _).2 rfl⟩
      invFun := fun q => q.1.1
      left_inv := fun _ => rfl
      right_inv := fun q => Subtype.ext (Prod.ext rfl ((hφ _).1 q.2).symm)
      continuous_toFun := (continuous_id.prodMk continuous_const).subtype_mk _
      continuous_invFun := continuous_fst.comp continuous_subtype_val }
  have h : IsOpenEmbedding (p ∘ s) := by
    convert (hφo.restrictPreimage K).comp e.isOpenEmbedding using 1
    funext t
    exact Subtype.ext (hs t)
  exact (h.isLocalHomeomorph.of_comp hp.isLocalHomeomorph hsc).isOpenMap

/-- **Charts of a doubled space.**  A chart that meets the doubled subset in a line lifts, through a
sheet of the covering over the line, to an open embedding into the doubled space. -/
theorem isOpenEmbedding_sheetChart (hK : IsClosed K) (hp : IsCoveringMap p)
    (hφo : IsOpenEmbedding φ) (hsc : Continuous s) (hs : ∀ t, (p (s t) : Y) = φ (t, 0)) :
    IsOpenEmbedding (sheetChart p φ hφ s) := by
  have hinj : Function.Injective (sheetChart p φ hφ s) := fun q q' h =>
    hφo.injective ((proj_sheetChart (hφ := hφ) hs q).symm.trans
      ((congrArg NonHausdorffDouble.proj h).trans (proj_sheetChart hs q')))
  refine .of_continuous_injective_isOpenMap (continuous_generateFrom_iff.2 ?_) hinj fun O hO => ?_
  · rintro _ ⟨U, V, hU, hV, hpV, rfl⟩
    have h : sheetChart p φ hφ s ⁻¹' {y | Sum.elim (· ∈ U) (· ∈ V) y.toSum} =
        φ ⁻¹' (U ∩ Kᶜ) ∪ (φ ⁻¹' U ∩ {q | s q.1 ∈ V}) := by
      ext q
      by_cases hq : q.2 = 0
      · have hqK : φ q ∈ K := (hφ q).2 hq
        have hqU : s q.1 ∈ V → φ q ∈ U := fun h => by
          have h' : p (s q.1) ∈ Subtype.val ⁻¹' U := hpV ▸ mem_image_of_mem p h
          rwa [mem_preimage, hs, ← hq] at h'
        simp only [mem_preimage, mem_ofPred_eq, sheetChart_toSum_of_eq hq, Sum.elim_inr, mem_union,
          mem_inter_iff, mem_compl_iff, hqK, not_true_eq_false, and_false, false_or]
        exact ⟨fun h => ⟨hqU h, h⟩, And.right⟩
      · have hqK : φ q ∉ K := mt (hφ q).1 hq
        simp only [mem_preimage, mem_ofPred_eq, sheetChart_toSum_of_ne hq, Sum.elim_inl, mem_union,
          mem_inter_iff, mem_compl_iff, hqK, not_false_eq_true, and_true]
        exact ⟨Or.inl, fun h => h.elim id And.left⟩
    rw [h]
    exact ((hU.inter hK.isOpen_compl).preimage hφo.continuous).union
      ((hU.preimage hφo.continuous).inter (hV.preimage (hsc.comp continuous_fst)))
  · refine TopologicalSpace.isOpen_generateFrom_of_mem ⟨φ '' O, s '' {t | (t, (0 : ℂ)) ∈ O},
      hφo.isOpenMap O hO, isOpenMap_sheet hp hφo hφ hsc hs _
        (hO.preimage (continuous_id.prodMk continuous_const)), ?_, ?_⟩
    · ext k
      constructor
      · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
        exact ⟨(t, 0), ht, (hs t).symm⟩
      · rintro ⟨q, hq, hqk⟩
        have h0 : q.2 = 0 := (hφ q).1 (hqk ▸ k.2)
        have hq' : (q.1, (0 : ℂ)) = q := Prod.ext rfl h0.symm
        refine ⟨_, ⟨q.1, ?_, rfl⟩, Subtype.ext ?_⟩
        · change (q.1, (0 : ℂ)) ∈ O
          rwa [hq']
        · rw [hs, hq', hqk]
    · ext y
      constructor
      · rintro ⟨q, hq, rfl⟩
        by_cases h0 : q.2 = 0
        · simp only [mem_ofPred_eq, sheetChart_toSum_of_eq h0, Sum.elim_inr]
          refine ⟨q.1, ?_, rfl⟩
          change (q.1, (0 : ℂ)) ∈ O
          rwa [← h0]
        · simp only [mem_ofPred_eq, sheetChart_toSum_of_ne h0, Sum.elim_inl]
          exact ⟨q, hq, rfl⟩
      · rcases y with ⟨x | e, hx⟩
        · rintro ⟨q, hq, rfl⟩
          exact ⟨q, hq, NonHausdorffDouble.ext_toSum
            (sheetChart_toSum_of_ne (mt (hφ q).2 (hx _ rfl)))⟩
        · rintro ⟨t, ht, rfl⟩
          exact ⟨(t, 0), ht, NonHausdorffDouble.ext_toSum (sheetChart_toSum_of_eq rfl)⟩

end InstantonFloer
