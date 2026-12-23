/-
Standard forms of relative 2-handlebodies carried by isotopies that keep the legs.
-/
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Carry
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Thin
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Widths

/-!
# Isotopies that keep the legs

An isotopy of the front face that keeps the legs of a relative 2-handlebody in standard form carries
it to one in standard form, when it carries thin ribbons of the framed tangle to ribbons of another
one.

## Main results

* `FurtherNotions.RelativeHandlebody.Handlebody.IsBuiltFrom.exists_image`,
  `FurtherNotions.RelativeHandlebody.Handlebody.IsBuiltFrom.exists_image_above`
-/

open Set Function Metric Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

variable {s t m a c a' c' : ℕ} {k : ℕ → ℕ} {S : FramedTangleB a c} {S' : FramedTangleB a' c'}

/-- The upper legs are translated with the ceiling. -/
theorem image_raise_upperLegs (h z ε : ℝ) :
    raise z '' upperLegs t h ε = upperLegs t (h + z) ε := by
  have key : ∀ (h z : ℝ) (p : Space), p ∈ upperLegs t h ε → raise z p ∈ upperLegs t (h + z) ε := by
    rintro h z p ⟨h1, i, hi, h2⟩
    refine ⟨by rw [raise_apply_two]; linarith, i, hi, ?_⟩
    convert h2 using 2
    simp [raise]
  refine Subset.antisymm (image_subset_iff.2 fun p hp => key h z p hp) fun p hp => ?_
  refine ⟨raise (-z) p, by simpa using key _ (-z) p hp, ?_⟩
  rw [raise_raise, neg_add_cancel, raise_zero, id]

/-- Thin ribbons of a framed tangle in place are embedded strips. -/
theorem IsPlaced.eventually_isThin (hS : IsPlaced s t m k S) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsThin ε S := by
  obtain ⟨ε₀, h0, h⟩ := exists_isThin hS.hasBlackboardEnds
  filter_upwards [Ioc_mem_nhdsGT h0] with ε hε
  exact h ε hε.1 hε.2

namespace Handlebody

variable {W : Handlebody s t}

/-- **Isotopies that keep the legs** carry relative 2-handlebodies in standard form to such ones,
when they carry thin ribbons of the framed tangle to ribbons of another one. -/
theorem IsBuiltFrom.exists_image (h : W.IsBuiltFrom m k S) (hS' : IsPlaced s t m k S')
    {F : ℝ → Space → Space} (hF : IsFaceIsotopy s t (S.height + 2) (S'.height + 2) F)
    (hfeet : ∀ i < m, ∀ b, ∀ v ∈ closedBall (0 : Space) 2,
      F 1 (standardFoot (s + i) (1 / 2) b v) = standardFoot (s + i) (1 / 2) b v)
    (hlow : ∀ᶠ ε in 𝓝[>] (0 : ℝ), EqOn (F 1) id (lowerLegs s m k ε))
    (hup : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      EqOn (F 1) (raise (S'.height - S.height)) (upperLegs t (S.height + 2) ε))
    (himage : ∀ᶠ ε in 𝓝[>] (0 : ℝ), F 1 '' (raise 1 '' ribbon ε S) = raise 1 '' ribbon ε S') :
    ∃ W' : Handlebody s t, W.TwoEquivalent W' ∧ W'.IsBuiltFrom m k S' := by
  obtain ⟨ε, ⟨V, h0, hV, -, htr⟩, him, hε, hl, hu⟩ := (h.eventually_exists_isIsotopic.and
    (himage.and (hS'.eventually_isThin.and (hlow.and hup)))).exists
  have hh : 2 < S'.height + 2 := by linarith [S'.height_pos]
  have hF' : IsFaceIsotopy s t V.height (standingBase s m t hh).height F := by
    rw [hV.height_eq]
    exact hF
  have hc : V.toOneHandlebody.IsCarriedTo (standingBase s m t hh) (F 1) := by
    constructor
    · intro φ hφ
      rw [hV.handles_eq] at hφ
      obtain ⟨i, hi, rfl⟩ := hφ
      exact ⟨_, ⟨i, hi, rfl⟩, fun b v hv => (hfeet i hi b v hv).symm⟩
    · rintro _ ⟨i, hi, rfl⟩
      exact ⟨_, hV.handles_eq ▸ ⟨i, hi, rfl⟩, fun b v hv => (hfeet i hi b v hv).symm⟩
  refine ⟨V.carryTo _ hF' hc, ?_, hS', rfl, rfl, ε, hε, ?_⟩
  · exact .trans _ _ _ (.rel _ _ (Or.inl h0)) (.rel _ _ (Or.inl (V.isIsotopic_carryTo _ hF' hc)))
  rw [trace_carryTo, htr, image_inter (hF.bijective 1).1, hc.image_outside hF', image_union,
    image_union, him, hl.image_eq, image_id, hV.height_eq, hu.image_eq, image_raise_upperLegs,
    show S.height + 2 + (S'.height - S.height) = S'.height + 2 by ring]
  rfl

/-- The same for isotopies that rest up to the height `1` and translate all points above the box of
the framed tangle. -/
theorem IsBuiltFrom.exists_image_above (h : W.IsBuiltFrom m k S) (hS' : IsPlaced s t m k S')
    {F : ℝ → Space → Space} (hF : IsFaceIsotopy s t (S.height + 2) (S'.height + 2) F)
    (hlow : ∀ p : Space, p 2 ≤ 1 → F 1 p = p)
    (hup : ∀ p : Space, S.height + 1 ≤ p 2 → F 1 p = raise (S'.height - S.height) p)
    (himage : ∀ᶠ ε in 𝓝[>] (0 : ℝ), F 1 '' (raise 1 '' ribbon ε S) = raise 1 '' ribbon ε S') :
    ∃ W' : Handlebody s t, W.TwoEquivalent W' ∧ W'.IsBuiltFrom m k S' := by
  refine h.exists_image hS' hF (fun i _ b v hv => hlow _ ?_)
    (.of_forall fun ε p hp => hlow p hp.1) (.of_forall fun ε p hp => hup p ?_) himage
  · have h1 := abs_le.1 (abs_apply_le hv 2)
    rw [standardFoot_apply_two]
    linarith
  · linarith [hp.1]

end Handlebody

end FurtherNotions.RelativeHandlebody

end
