/-
Exactness inside an element passes to everything around it.
-/
import Canon.Lemmas.FurtherProofs.BlobGluing.Squeeze
import Mathlib.Algebra.Module.BigOperators
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Exchanging the inner part of a field

Fields with an inner part and an outer part, whose inner part can be exchanged for any other one
with the same boundary value, are pairs.  So a condition on the inner parts and one on the outer
parts define, over a field, a sum of tensor products, and exactness passes from the inner parts to
the whole.

## Main results

* `FurtherProofs.BlobGluing.exactAt_of_exchange`
-/

noncomputable section

namespace FurtherProofs.BlobGluing

open Finsupp

variable {K : Type*} [Field K] {γ : Type*} [LinearOrder γ] {F α ρ β : Type*}

open scoped Classical in
/-- The inner parts of the terms of a combination of fields with the outer part `r`. -/
def innerPart (i : F → α) (o : F → ρ) (r : ρ) : (F →₀ K) →ₗ[K] (α →₀ K) :=
  linearCombination K fun x => if o x = r then single (i x) 1 else 0

open scoped Classical in
/-- A vector of one of a family of subspaces with bases, from its coordinates. -/
theorem sum_coord {M : Type*} [AddCommGroup M] [Module K M] {ι : β → Type*}
    {O : β → Submodule K M} (B : ∀ b, Module.Basis (ι b) K (O b)) (ξ : (Σ b, ι b) → M →ₗ[K] K)
    (hξ : ∀ b (w : O b) y, ξ ⟨b, y⟩ w = (B b).repr w y) {b : β} {c : M} (hc : c ∈ O b)
    {T : Finset (Σ b, ι b)} (hT : ((B b).repr ⟨c, hc⟩).support.image (Sigma.mk b) ⊆ T) :
    (∑ p ∈ T, if b = p.1 then ξ p c • (B p.1 p.2 : M) else 0) = c := by
  rw [← Finset.sum_subset hT fun p _ hp => ?_]
  · rw [Finset.sum_image fun y _ y' _ h => eq_of_heq (Sigma.mk.inj h).2]
    simp only [if_true]
    have h := congrArg (Subtype.val (p := (· ∈ O b))) ((B b).linearCombination_repr ⟨c, hc⟩)
    rw [linearCombination_apply, Finsupp.sum, Submodule.coe_sum] at h
    refine (Finset.sum_congr rfl fun y _ => ?_).trans h
    rw [Submodule.coe_smul, ← hξ b ⟨c, hc⟩ y]
  · obtain ⟨b', y⟩ := p
    split_ifs with h
    · obtain rfl : b = b' := h
      rw [hξ b ⟨c, hc⟩ y, notMem_support_iff.1 fun h => hp (Finset.mem_image_of_mem _ h), zero_smul]
    · rfl

open scoped Classical in
/-- **Exchange.** Let the fields `x` of `S` be determined by an inner part `i x` and an outer part
`o x`, and let every inner part with the same boundary value fit to `o x`.  If conditions `E b` on
the inner parts form exact complexes, so do the combinations of fields that satisfy these
conditions and one that is stable under exchanging the inner part. -/
theorem exactAt_of_exchange {S : Set F} {i : F → α} {o : F → ρ} {bd : α → β}
    (hinj : ∀ x ∈ S, ∀ x' ∈ S, i x = i x' → o x = o x' → x = x')
    (hbd : ∀ x ∈ S, ∀ x' ∈ S, o x = o x' → bd (i x) = bd (i x'))
    (hex : ∀ x ∈ S, ∀ a, bd a = bd (i x) → ∃ x' ∈ S, i x' = a ∧ o x' = o x)
    {A : Set γ} {E : β → Finset γ → Submodule K (α →₀ K)}
    (hE : ∀ b P, E b P ≤ supported K K {a | bd a = b}) {N : Submodule K (F →₀ K)}
    (hN : ∀ u ∈ N, u ∈ supported K K S → ∀ a a', bd a = bd a' → ∀ g : F → F,
      (∀ x ∈ S, i x = a → g x ∈ S ∧ i (g x) = a' ∧ o (g x) = o x) →
        mapDomain g (u.filter fun x => i x = a) ∈ N)
    {G : Finset γ → Submodule K (F →₀ K)}
    (hG : ∀ P : Finset γ, (P : Set γ) ⊆ A → ∀ u, u ∈ G P ↔ u ∈ supported K K S ∧ u ∈ N ∧
      ∀ x ∈ S, innerPart i o (o x) u ∈ E (bd (i x)) P)
    {e : ℕ} (h : ∀ b, ExactAt K A (E b) e) : ExactAt K A G e := by
  -- fields with given parts
  let fit : α → ρ → (F →₀ K) := fun a r =>
    if h : ∃ x ∈ S, i x = a ∧ o x = r then single h.choose 1 else 0
  have hfit : ∀ x ∈ S, fit (i x) (o x) = single x 1 := fun x hx => by
    have h : ∃ x' ∈ S, i x' = i x ∧ o x' = o x := ⟨x, hx, rfl, rfl⟩
    have h' := h.choose_spec
    rw [show fit (i x) (o x) = single h.choose 1 from dif_pos h,
      hinj _ h'.1 x hx h'.2.1 h'.2.2]
  have hfit0 : ∀ a r, (¬∃ x ∈ S, i x = a ∧ o x = r) → fit a r = 0 := fun a r h => dif_neg h
  let join : α → (ρ →₀ K) →ₗ[K] (F →₀ K) := fun a => linearCombination K (fit a)
  -- the outer parts
  obtain ⟨O, hO⟩ : ∃ O : β → Submodule K (ρ →₀ K), ∀ b w, w ∈ O b ↔
      w ∈ supported K K {r | ∃ x ∈ S, o x = r ∧ bd (i x) = b} ∧ ∀ a, bd a = b → join a w ∈ N :=
    ⟨fun b => supported K K {r | ∃ x ∈ S, o x = r ∧ bd (i x) = b} ⊓
      ⨅ a, ⨅ _ : bd a = b, N.comap (join a), fun b w => by simp [Submodule.mem_iInf]⟩
  obtain ⟨J, ⟨B⟩⟩ : ∃ J : β → Type _, Nonempty (∀ b, Module.Basis (J b) K (O b)) :=
    ⟨_, ⟨fun b => Module.Basis.ofVectorSpace K (O b)⟩⟩
  choose ξ hξ using fun p : Σ b, J b =>
    LinearMap.exists_extend ((B p.1).coord p.2)
  have hξ' : ∀ b (w : O b) y, ξ ⟨b, y⟩ w = (B b).repr w y := fun b w y =>
    LinearMap.congr_fun (hξ ⟨b, y⟩) w
  have hpart : ∀ a r r', r' ≠ r → innerPart i o r (fit a r') = 0 := fun a r r' hr => by
    by_cases h : ∃ x ∈ S, i x = a ∧ o x = r'
    · obtain ⟨x, hx, rfl, rfl⟩ := h
      rw [hfit x hx, innerPart, linearCombination_single, if_neg hr, smul_zero]
    · rw [hfit0 a r' h, map_zero]
  have hjoin : ∀ a r w, innerPart i o r (join a w) = w r • innerPart i o r (fit a r) :=
    fun a r w => by
      rw [linearCombination_apply, Finsupp.sum, map_sum]
      simp only [map_smul]
      refine Finset.sum_eq_single r (fun r' _ hr => ?_) fun hr => ?_
      · rw [hpart a r r' hr, smul_zero]
      · rw [notMem_support_iff.1 hr, zero_smul]
  refine exactAt_of_retract (ι := Σ b, J b)
    (M := fun _ => α →₀ K) (E := fun p => E p.1) (fun p => h p.1)
    (fun p => linearCombination K fun x => if bd (i x) = p.1 then
      ξ p (single (o x) 1) • single (i x) (1 : K) else 0)
    (fun p => linearCombination K fun a => if bd a = p.1 then join a (B p.1 p.2) else 0)
    (fun p P hP u hu => ?_) (fun p P hP v hv => ?_) fun P hP u hu => ?_
  · obtain ⟨hS, -, hu⟩ := (hG P hP u).1 hu
    rw [linearCombination_apply, Finsupp.sum,
      ← Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem o hx)]
    refine Submodule.sum_mem _ fun r hr => ?_
    obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.1 hr
    have hx₀S : x₀ ∈ S := hS hx₀
    have hbd' : ∀ x ∈ u.support.filter fun x => o x = o x₀, bd (i x) = bd (i x₀) := fun x hx =>
      hbd x (hS (Finset.mem_filter.1 hx).1) x₀ hx₀S (Finset.mem_filter.1 hx).2
    by_cases hb : bd (i x₀) = p.1
    · have h1 := (E (bd (i x₀)) P).smul_mem (ξ p (single (o x₀) 1)) (hu x₀ hx₀S)
      rw [hb] at h1
      convert h1 using 1
      rw [innerPart, linearCombination_apply, Finsupp.sum, Finset.smul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x hx => ?_
      by_cases hx' : o x = o x₀
      · rw [if_pos hx', if_pos hx', if_pos ((hbd' x (Finset.mem_filter.2 ⟨hx, hx'⟩)).trans hb), hx',
          smul_comm]
      · rw [if_neg hx', if_neg hx', smul_zero, smul_zero]
    · convert zero_mem (E p.1 P) using 1
      exact Finset.sum_eq_zero fun x hx => by
        rw [if_neg fun h => hb ((hbd' x hx).symm.trans h), smul_zero]
  · have hv' : ∀ a ∈ v.support, bd a = p.1 := fun a ha => hE p.1 P hv ha
    have hw := (hO _ _).1 (B p.1 p.2).2
    generalize (B p.1 p.2 : ρ →₀ K) = w at hw ⊢
    have hsum : linearCombination K (fun a => if bd a = p.1 then join a w else 0) v =
        ∑ a ∈ v.support, v a • join a w := by
      rw [linearCombination_apply]
      exact Finset.sum_congr rfl fun a ha => congrArg _ (if_pos (hv' a ha))
    rw [hsum]
    refine (hG P hP _).2 ⟨?_, ?_, fun x₀ hx₀ => ?_⟩
    · refine Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ ?_
      rw [linearCombination_apply]
      refine Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ ?_
      by_cases h : ∃ x ∈ S, i x = a ∧ o x = r
      · obtain ⟨x, hx, rfl, rfl⟩ := h
        rw [hfit x hx]
        exact single_mem_supported K 1 hx
      · rw [hfit0 a r h]
        exact zero_mem _
    · exact Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _
        (hw.2 a (hv' a ha))
    · rw [map_sum]
      simp only [map_smul, hjoin]
      by_cases hb : bd (i x₀) = p.1
      · rw [hb]
        convert (E p.1 P).smul_mem (w (o x₀)) hv using 1
        conv_rhs => rw [← v.sum_single, Finsupp.sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun a ha => ?_
        obtain ⟨x, hx, rfl, hox⟩ := hex x₀ hx₀ a ((hv' a ha).trans hb.symm)
        rw [← hox, hfit x hx, innerPart, linearCombination_single, if_pos rfl, one_smul, smul_comm,
          smul_single_one]
      · have : w (o x₀) = 0 := by
          by_contra h
          obtain ⟨x, hx, hox, hxb⟩ := hw.1 (mem_support_iff.2 h)
          exact hb ((hbd x₀ hx₀ x hx hox.symm).trans hxb)
        simp only [this, zero_smul, smul_zero, Finset.sum_const_zero]
        exact zero_mem _
  · obtain ⟨hS, hN', -⟩ := (hG P hP u).1 hu
    let v : α → (F →₀ K) := fun a => u.filter fun x => i x = a
    let c : α → (ρ →₀ K) := fun a => mapDomain o (v a)
    have hv : ∀ a, ∀ x ∈ (v a).support, x ∈ S ∧ i x = a := fun a x hx => by
      rw [support_filter, Finset.mem_filter] at hx
      exact ⟨hS hx.1, hx.2⟩
    have hjc : ∀ a a' (g : F → F), (∀ x ∈ S, i x = a → g x ∈ S ∧ i (g x) = a' ∧ o (g x) = o x) →
        join a' (c a) = mapDomain g (v a) := fun a a' g hg => by
      rw [linearCombination_mapDomain, linearCombination_apply, mapDomain]
      refine Finsupp.sum_congr fun x hx => ?_
      obtain ⟨h1, h2, h3⟩ := hg x (hv a x hx).1 (hv a x hx).2
      rw [Function.comp_apply, ← h2, ← h3, hfit _ h1, smul_single_one]
    have hc : ∀ a, c a ∈ O (bd a) := fun a => by
      refine (hO _ _).2 ⟨fun r hr => ?_, fun a' ha' => ?_⟩
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (mapDomain_support hr)
        exact ⟨x, (hv a x hx).1, rfl, congrArg bd (hv a x hx).2⟩
      · let g : F → F := fun x =>
          if h : ∃ x' ∈ S, i x' = a' ∧ o x' = o x then h.choose else x
        have hg : ∀ x ∈ S, i x = a → g x ∈ S ∧ i (g x) = a' ∧ o (g x) = o x := fun x hx hxa => by
          have h := hex x hx a' (ha'.trans (congrArg bd hxa.symm))
          rw [show g x = h.choose from dif_pos h]
          exact h.choose_spec
        exact hjc a a' g hg ▸ hN u hN' hS a a' ha'.symm g hg
    have hsum : ∑ a ∈ u.support.image i, v a = u := by
      ext x
      rw [Finsupp.finsetSum_apply]
      simp only [v, filter_apply]
      rw [Finset.sum_ite_eq]
      split_ifs with h
      · rfl
      · exact (notMem_support_iff.1 fun hx => h (Finset.mem_image_of_mem i hx)).symm
    refine ⟨(u.support.image i).biUnion fun a =>
      ((B (bd a)).repr ⟨c a, hc a⟩).support.image (Sigma.mk (bd a)), fun T hT => ?_⟩
    have hfa : ∀ (p : Σ b, J b) a, linearCombination K (fun x => if bd (i x) = p.1 then
        ξ p (single (o x) 1) • single (i x) (1 : K) else 0) (v a) =
          if bd a = p.1 then ξ p (c a) • single a 1 else 0 := fun p a => by
      rw [linearCombination_apply, Finsupp.sum]
      split_ifs with h
      · rw [show c a = ∑ x ∈ (v a).support, single (o x) (v a x) from rfl, map_sum, Finset.sum_smul]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [(hv a x hx).2, if_pos h, ← smul_single_one (o x) (v a x), map_smul, smul_assoc]
      · exact Finset.sum_eq_zero fun x hx => by
          rw [if_neg ((hv a x hx).2 ▸ h), smul_zero]
    conv_rhs => rw [← hsum]
    conv_lhs => rw [← hsum]
    simp only [map_sum, hfa]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a ha => ?_
    have h1 := congrArg (join a) (sum_coord B ξ hξ' (hc a) ((Finset.subset_biUnion_of_mem (fun a =>
        ((B (bd a)).repr ⟨c a, hc a⟩).support.image (Sigma.mk (bd a))) ha).trans hT))
    rw [hjc a a id fun x hx hxa => ⟨hx, hxa, rfl⟩, mapDomain_id, map_sum] at h1
    refine (Finset.sum_congr rfl fun p _ => ?_).trans h1
    split_ifs with h
    · rw [map_smul, map_smul, linearCombination_single, if_pos h, one_smul]
    · rw [map_zero, map_zero]

end FurtherProofs.BlobGluing

end
