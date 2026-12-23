/-
Extending a function on an open subset by a constant.
-/
import Mathlib.Topology.Separation.Hausdorff

/-!
# Extension by a constant

A continuous function on an open subset of a Hausdorff space which is constant off a compact set
extends continuously by this constant.

## Main results

* `FurtherProofs.KuperbergFramed.continuous_extend_const`: the extension is continuous.
* `FurtherProofs.KuperbergFramed.continuous_extend_const_family`: a continuous family of functions
  extends to a continuous family.
-/

open Set Topology

namespace FurtherProofs.KuperbergFramed

variable {X Y Z T : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace T] {e : X → Y} {K : Set X} {z : Z}

/-- **The extension is continuous.** -/
theorem continuous_extend_const [T2Space Y] (he : IsOpenEmbedding e) {f : X → Z} (hf : Continuous f)
    (hK : IsCompact K) (h1 : ∀ x ∉ K, f x = z) : Continuous (Function.extend e f fun _ => z) := by
  have hout : ∀ y ∉ e '' K, Function.extend e f (fun _ => z) y = z := fun y hy => by
    by_cases h : ∃ x, e x = y
    · obtain ⟨x, rfl⟩ := h
      rw [he.injective.extend_apply]
      exact h1 x fun hx => hy ⟨x, hx, rfl⟩
    · exact Function.extend_apply' _ _ _ h
  refine continuous_iff_continuousAt.2 fun y => ?_
  by_cases hy : y ∈ range e
  · obtain ⟨x, rfl⟩ := hy
    exact he.continuousAt_iff.1 (hf.continuousAt.congr (Filter.Eventually.of_forall fun x' =>
      (he.injective.extend_apply f _ x').symm))
  · have hopen : IsOpen (e '' K)ᶜ := (hK.image he.continuous).isClosed.isOpen_compl
    have h2 : y ∈ (e '' K)ᶜ := fun h => hy (image_subset_range e K h)
    exact continuousAt_const.congr ((hopen.eventually_mem h2).mono fun y' hy' => (hout y' hy').symm)

/-- **A continuous family of functions extends to a continuous family.** -/
theorem continuous_extend_const_family [T2Space Y] [T2Space T] [CompactSpace T]
    (he : IsOpenEmbedding e) {f : T × X → Z} (hf : Continuous f) (hK : IsCompact K)
    (h1 : ∀ t, ∀ x ∉ K, f (t, x) = z) :
    Continuous fun q : T × Y => Function.extend e (fun x => f (q.1, x)) (fun _ => z) q.2 := by
  have he' : IsOpenEmbedding (Prod.map (id : T → T) e) := IsOpenEmbedding.id.prodMap he
  refine (continuous_extend_const he' hf (isCompact_univ.prod hK) fun q hq => h1 q.1 q.2 fun h =>
    hq ⟨mem_univ _, h⟩).congr fun q => ?_
  obtain ⟨t, y⟩ := q
  dsimp only
  by_cases hy : ∃ x, e x = y
  · obtain ⟨x, rfl⟩ := hy
    rw [he.injective.extend_apply]
    exact he'.injective.extend_apply f _ (t, x)
  · rw [Function.extend_apply' _ _ _ hy]
    refine Function.extend_apply' _ _ _ ?_
    rintro ⟨⟨t', x⟩, h⟩
    exact hy ⟨x, congrArg Prod.snd h⟩

end FurtherProofs.KuperbergFramed
