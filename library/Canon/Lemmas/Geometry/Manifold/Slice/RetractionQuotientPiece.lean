/-
Open pieces of quotients by fibrewise constant retractions.
-/
import Canon.Lemmas.Geometry.Manifold.Slice.RetractionQuotient
import Canon.Lemmas.Manifold.Orientation.Opens

/-!
# Open pieces of quotients by retractions

Over an open subset `O` of `M` a retraction cover of `q : N → M` restricts to one of
`q ⁻¹' O → O`, with the same ranks.  So `O` is a manifold of dimension `n` as soon as the ranks
over it are `n`; this covers quotients with components of different dimensions.

## Main definitions and statements

* `Manifold.restrictRetraction`: the restricted retractions.
* `Manifold.IsRetractionCover.restrict`: they form a retraction cover.
* `Manifold.IsRetractionCover.rank_restrict`: the ranks are unchanged.
-/

open Set Filter Module TopologicalSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] {M : Type*} [TopologicalSpace M]
  {ι : Type*} {I : ModelWithCorners ℝ E H} {q : N → M} {U : ι → Set M} {r : ι → N → N}
  {O : Opens M} {O' : Opens N} (hO : ∀ z, z ∈ O' ↔ q z ∈ O)

/-- The retractions on the part `O'` of `N` over `O`, the identity where they leave it. -/
def restrictRetraction (O' : Opens N) (r : ι → N → N) (i : ι) (z : O') : O' :=
  open Classical in if hz : r i z ∈ O' then ⟨r i z, hz⟩ else z

namespace IsRetractionCover

variable (h : IsRetractionCover I q U r)
include h hO

/-- Where a retraction is defined it stays over `O`. -/
theorem retraction_mem {i : ι} {z : O'} (hz : q z ∈ U i) : r i z ∈ O' :=
  (hO _).2 (by rw [h.apply_retraction i z hz]; exact (hO z).1 z.2)

/-- The restricted retraction is the retraction. -/
theorem val_restrictRetraction {i : ι} {z : O'} (hz : q z ∈ U i) :
    (restrictRetraction O' r i z : N) = r i z := by
  rw [restrictRetraction, dif_pos (h.retraction_mem hO hz)]

/-- **The restricted cover.** -/
theorem restrict :
    IsRetractionCover I (fun z : O' => (⟨q z, (hO z).1 z.2⟩ : O))
      (fun i => ((↑) : O → M) ⁻¹' U i) (restrictRetraction O' r) where
  isOpenQuotientMap := by
    refine ⟨fun m => ?_, (h.isOpenQuotientMap.continuous.comp continuous_subtype_val).subtype_mk _,
      fun s hs => ?_⟩
    · obtain ⟨z, hz⟩ := h.isOpenQuotientMap.surjective m
      exact ⟨⟨z, (hO z).2 (hz ▸ m.2)⟩, Subtype.ext hz⟩
    · have h1 : IsOpen (q '' (((↑) : O' → N) '' s)) :=
        h.isOpenQuotientMap.isOpenMap _ (O'.2.isOpenMap_subtype_val s hs)
      convert h1.preimage (continuous_subtype_val (p := fun m => m ∈ O)) using 1
      ext m
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z, ⟨z, hz, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨z, hz, rfl⟩, hzm⟩
        exact ⟨z, hz, Subtype.ext hzm⟩
  isOpen i := (h.isOpen i).preimage continuous_subtype_val
  exists_mem m := h.exists_mem m
  contMDiffOn i := by
    intro z hz
    refine (ContMDiffAt.contMDiffWithinAt ?_)
    have h1 : ContMDiffAt I I ∞ (r i) (z : N) :=
      (h.contMDiffOn i).contMDiffAt ((h.isOpen_preimage i).mem_nhds hz)
    have h2 : ContMDiffAt I I ∞ (Subtype.val ∘ restrictRetraction O' r i) z := by
      refine (h1.comp z (contMDiff_subtype_val z)).congr_of_eventuallyEq ?_
      filter_upwards [((h.isOpen_preimage i).preimage continuous_subtype_val).mem_nhds hz]
        with w hw
      exact h.val_restrictRetraction hO hw
    exact (ContMDiffAt.subtypeVal_comp_iff _ _ _).1 h2
  apply_retraction i z hz := Subtype.ext <| by
    show q (restrictRetraction O' r i z) = q z
    rw [h.val_restrictRetraction hO hz, h.apply_retraction i z hz]
  retraction_eq i z z' hzz' hz := Subtype.ext <| by
    have he : q z = q z' := congrArg Subtype.val hzz'
    have hz' : q z' ∈ U i := he ▸ hz
    rw [h.val_restrictRetraction hO hz, h.val_restrictRetraction hO hz',
      h.retraction_eq i z z' he hz]

/-- **The ranks are unchanged.** -/
theorem rank_restrict {i : ι} {p : O'} (hp : q p ∈ U i)
    (hfix : restrictRetraction O' r i p = p) :
    r i p = p ∧
      LinearMap.range (mfderiv I I (restrictRetraction O' r i) p : E →L[ℝ] E).toLinearMap =
        LinearMap.range (mfderiv I I (r i) (p : N) : E →L[ℝ] E).toLinearMap := by
  have hr : r i p = p := by rw [← h.val_restrictRetraction hO hp, hfix]
  refine ⟨hr, ?_⟩
  have hsub : MDifferentiableAt I I ((↑) : O' → N) p :=
    contMDiff_subtype_val.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hd' : MDifferentiableAt I I (restrictRetraction O' r i) p :=
    (((h.restrict hO).contMDiffOn i).contMDiffAt
      (((h.restrict hO).isOpen_preimage i).mem_nhds hp)).mdifferentiableAt (by simp)
  have hd : MDifferentiableAt I I (r i) (p : N) :=
    ((h.contMDiffOn i).contMDiffAt ((h.isOpen_preimage i).mem_nhds hp)).mdifferentiableAt (by simp)
  have hev : ((↑) : O' → N) ∘ restrictRetraction O' r i =ᶠ[𝓝 p] r i ∘ ((↑) : O' → N) := by
    filter_upwards [((h.isOpen_preimage i).preimage continuous_subtype_val).mem_nhds hp] with w hw
    exact h.val_restrictRetraction hO hw
  have he : (mfderiv I I (restrictRetraction O' r i) p : E →L[ℝ] E) =
      (mfderiv I I (r i) (p : N) : E →L[ℝ] E) := by
    refine ContinuousLinearMap.ext fun v => ?_
    have h1 := mfderiv_comp_apply_of_eq (g := ((↑) : O' → N)) (f := restrictRetraction O' r i) p
      hsub hd' hfix v
    have h2 := mfderiv_comp_apply p hd hsub v
    rw [hev.mfderiv_eq, mfderiv_opens_subtype_val] at h1
    rw [mfderiv_opens_subtype_val] at h2
    exact h1.symm.trans h2
  exact congrArg (fun T : E →L[ℝ] E => LinearMap.range T.toLinearMap) he

end IsRetractionCover

end Manifold
