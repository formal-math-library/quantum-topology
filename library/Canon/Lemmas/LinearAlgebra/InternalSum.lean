import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.Algebra.Exact.Basic

/-!
# Maps that move the summands

A map between direct sums that moves the summands moves the components of each element.
-/

namespace DirectSum

variable {ι ι' M M' M'' σ σ' σ'' F F' : Type*} [DecidableEq ι] [DecidableEq ι'] [AddCommMonoid M]
  [AddCommMonoid M'] [AddCommMonoid M''] [SetLike σ M] [AddSubmonoidClass σ M] [SetLike σ' M']
  [AddSubmonoidClass σ' M'] [SetLike σ'' M''] [AddSubmonoidClass σ'' M''] [FunLike F M M']
  [AddMonoidHomClass F M M'] [FunLike F' M' M''] [AddMonoidHomClass F' M' M''] {f : F} {g : F'}

/-- **A map that moves the summands moves the components.** -/
theorem coe_decompose_map (ℳ : ι → σ) (ℳ' : ι' → σ') [Decomposition ℳ] [Decomposition ℳ']
    {e : ι → ι'} (he : Function.Injective e) (hf : ∀ i, ∀ m ∈ ℳ i, f m ∈ ℳ' (e i)) (m : M) {i : ι}
    {k : ι'} (hk : e i = k) : (decompose ℳ' (f m) k : M') = f (decompose ℳ m i) := by
  subst hk
  induction m using Decomposition.inductionOn ℳ with
  | zero => simp
  | @homogeneous j m =>
    by_cases hj : j = i
    · subst hj
      rw [decompose_of_mem_same ℳ m.2, decompose_of_mem_same ℳ' (hf j m m.2)]
    · rw [decompose_of_mem_ne ℳ m.2 hj, map_zero,
        decompose_of_mem_ne ℳ' (hf j m m.2) (he.ne hj)]
  | add m n hm hn => simp [hm, hn]

/-- **A sequence of maps that preserve the summands is exact if and only if it is on each.** -/
theorem exact_iff_forall_mem (ℳ : ι → σ) (ℳ' : ι → σ') (ℳ'' : ι → σ'') [Decomposition ℳ]
    [Decomposition ℳ'] [Decomposition ℳ''] (hf : ∀ i, ∀ m ∈ ℳ i, f m ∈ ℳ' i)
    (hg : ∀ i, ∀ m ∈ ℳ' i, g m ∈ ℳ'' i) :
    Function.Exact f g ↔ ∀ i, ∀ m ∈ ℳ' i, g m = 0 ↔ ∃ l ∈ ℳ i, f l = m := by
  refine ⟨fun h i m hm => ⟨fun hgm => ?_, fun ⟨l, _, hl⟩ => (h m).2 ⟨l, hl⟩⟩,
    fun h m => ⟨fun hgm => ?_, ?_⟩⟩
  · obtain ⟨l, rfl⟩ := (h m).1 hgm
    refine ⟨decompose ℳ l i, SetLike.coe_mem _, ?_⟩
    rw [← coe_decompose_map ℳ ℳ' Function.injective_id hf _ rfl, id, decompose_of_mem_same ℳ' hm]
  · have h0 (i) : ∃ l ∈ ℳ i, f l = decompose ℳ' m i := (h i _ (SetLike.coe_mem _)).1 <| by
      rw [← coe_decompose_map ℳ' ℳ'' Function.injective_id hg _ rfl, hgm]
      simp
    choose l _ hl using h0
    classical
    refine ⟨∑ i ∈ (decompose ℳ' m).support, l i, ?_⟩
    rw [map_sum, Finset.sum_congr rfl fun i _ => hl i, sum_support_decompose]
  · rintro ⟨l, rfl⟩
    induction l using Decomposition.inductionOn ℳ with
    | zero => simp
    | @homogeneous i l => exact (h i _ (hf i l l.2)).2 ⟨l, l.2, rfl⟩
    | add l l' hl hl' => rw [map_add, map_add, hl, hl', add_zero]

end DirectSum
