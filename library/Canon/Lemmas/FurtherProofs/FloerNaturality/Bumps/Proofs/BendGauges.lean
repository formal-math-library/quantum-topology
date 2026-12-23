/-
Local cocycles of a side before and after a bend, on the two boundaries.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Bumps.Proofs.BendPotentials
import Canon.Lemmas.FurtherProofs.FloerNaturality.Bumps.Proofs.CocyclesOn

/-!
# Cocycles on the boundaries before and after a bend

When two local cocycles agree off the ball of a bend, and the first has a potential on the circle of
the cut and the second one in the ball, then the first is the second on the capped surface, up to a
potential that is trivial off the ball.

## Main results

* `FurtherProofs.FloerNaturality.IsBendPair.exists_gauge`
-/

noncomputable section

open Set Filter Canon FloerAnalysis IsLocalCocycle
open scoped Manifold Topology

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F F' : BasedSurface} {M : Type*} [TopologicalSpace M] {G : Type} [Group G]

namespace IsBendPair

variable {i : C(F, M)} {i' : C(F', M)} {K : Cut F'} {h : Diffeo F K.base} {B B' A : Set M}

open Classical in
/-- **Cocycles before and after a bend** are the same up to a potential. -/
theorem exists_gauge (H : IsBendPair i i' K h B B') (hA : B' ⊆ A) {V : Set M} (hV : ∀ x, i x ∈ V)
    {φ φ' : M → M → G} (hφ : IsCocycleOn (fun x y => φ (i' x) (i' y)) (i' ⁻¹' A))
    (hk : Killed (fun x y => φ (i' x) (i' y)) K.curve.range) (hφ' : Killed φ' (V ∩ B'))
    (he : ∀ x ∉ B, ∀ y ∉ B, φ' x y = φ x y) :
    ∃ u : F' → G, (∀ x, i' x ∉ B → u x = 1) ∧
      ∀ x ∉ K.curve.range, i' x ∈ A → ∀ᶠ y in 𝓝 x, φ (i' x) (i' y) = u x *
        φ' (i (h.symm (K.cap.toFun x))) (i (h.symm (K.cap.toFun y))) * (u y)⁻¹ := by
  obtain ⟨n, hn⟩ := hφ'
  have hB : IsClosed (i' ⁻¹' B) := H.isClosed.preimage i'.continuous
  have hB' : IsOpen (i' ⁻¹' B') := H.isOpen.preimage i'.continuous
  -- the cocycle becomes trivial off the ball
  let N : F' → G := fun x => if i' x ∈ B then 1 else n (i' x)
  have hoff : ∀ x ∈ i' ⁻¹' B' \ i' ⁻¹' B, ∀ᶠ y in 𝓝 x, (N x)⁻¹ * φ (i' x) (i' y) * N y = 1 := by
    rintro x ⟨hxB', hxB⟩
    have h1 : ∀ᶠ y in 𝓝 x, y ∈ i' ⁻¹' B' \ i' ⁻¹' B := (hB'.sdiff hB).mem_nhds ⟨hxB', hxB⟩
    have h2 : Tendsto i' (𝓝 x) (𝓝[V ∩ B'] (i' x)) := tendsto_nhdsWithin_iff.2
      ⟨i'.continuous.tendsto x, h1.mono fun y hy => ⟨H.apply_symm hy.2 ▸ hV _, hy.1⟩⟩
    filter_upwards [h1, h2.eventually (hn _ ⟨H.apply_symm hxB ▸ hV _, hxB'⟩)] with y hy hny
    rw [show N x = n (i' x) from if_neg hxB, show N y = n (i' y) from if_neg hy.2, hny,
      he _ hxB _ hy.2, mul_assoc, inv_mul_cancel]
  obtain ⟨α, hα, hα1, hα2⟩ := ((hφ.mono (preimage_mono hA)).gauge N).exists_extension hB' hB
    (preimage_mono H.subset) hoff
  obtain ⟨s, hs1, hs⟩ := H.exists_potential hα hα2 (by
    obtain ⟨w, hw⟩ := hk
    refine ⟨fun x => (N x)⁻¹ * w x, ?_⟩
    rintro _ ⟨t, rfl⟩
    filter_upwards [hw _ ⟨t, rfl⟩, nhdsWithin_le_nhds (hα1 _ (H.subset (H.curve_mem t)))]
      with y h1 h2
    rw [h1, h2]
    group)
  let p : F' → M := fun x => i (h.symm (K.cap.toFun x))
  refine ⟨fun x => if i' x ∈ B then s x * (n (p x))⁻¹ else 1, fun x hx => if_neg hx,
    fun x hxK _ => ?_⟩
  by_cases hx : i' x ∈ B
  · have hpB' : ∀ y ∉ K.curve.range, i' y ∈ B' → p y ∈ V ∩ B' := fun y hyK hy => ⟨hV _, by
      by_cases hyB : i' y ∈ B
      · exact H.subset ((H.mem_iff hyK).2 hyB)
      · exact mem_of_eq_of_mem (H.apply_symm hyB) hy⟩
    have hu : ∀ y, (if i' y ∈ B then s y * (n (p y))⁻¹ else 1) = N y * s y * (n (p y))⁻¹ := by
      intro y
      by_cases hy : i' y ∈ B
      · rw [if_pos hy, show N y = 1 from if_pos hy, one_mul]
      · rw [if_neg hy, show N y = n (i' y) from if_neg hy, hs1 y hy, mul_one,
          show p y = i' y from H.apply_symm hy, mul_inv_cancel]
    have h1 : ∀ᶠ y in 𝓝 x, y ∈ K.curve.rangeᶜ ∩ i' ⁻¹' B' :=
      (K.curve.isCompact_range.isClosed.isOpen_compl.inter hB').mem_nhds ⟨hxK, H.subset hx⟩
    have h2 : Tendsto p (𝓝 x) (𝓝[V ∩ B'] (p x)) := tendsto_nhdsWithin_iff.2
      ⟨continuousAt_symm i h hxK, h1.mono fun y hy => hpB' y hy.1 hy.2⟩
    filter_upwards [hα1 x (H.subset hx), hs x hxK, h2.eventually (hn _ (hpB' x hxK (H.subset hx)))]
      with y h3 h4 h5
    have h6 : φ (i' x) (i' y) = N x * (s x * (s y)⁻¹) * (N y)⁻¹ := by
      rw [← h4, h3]
      group
    change _ = _ * φ' (p x) (p y) * _
    rw [h6, hu, hu, h5]
    group
  · filter_upwards [hB.isOpen_compl.mem_nhds hx] with y (hy : i' y ∉ B)
    rw [if_neg hx, if_neg hy, one_mul, inv_one, mul_one, ← he _ hx _ hy]
    exact (congrArg₂ φ' (H.apply_symm hx) (H.apply_symm hy)).symm

end IsBendPair

end FurtherProofs.FloerNaturality

end
