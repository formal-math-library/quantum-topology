/-
Good sides of one function and along paths of Morse functions.
-/
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.Basic
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.FlowsOff
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.Stability

/-!
# Good sides are unique up to flows off the domain

Splitting sets containing a good domain, of one Morse function with its germ or of the members of a
path of such functions, are moved into each other by flows which fix a neighbourhood of the domain.

## Main results

* `HandleCalculus.IsGoodDomain.isFlowMovableOff_of_isSplittingSet`: one function;
* `HandleCalculus.IsGoodDomain.isFlowMovableOff_of_path`: a path.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace HandleCalculus

open Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  [T2Space M] [CompactSpace M] {g f : M → ℝ} {N : Set M}

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] in
/-- A good domain is closed. -/
theorem IsGoodDomain.isClosed (h : IsGoodDomain g N) : IsClosed N :=
  h.eq_sublevel ▸ isClosed_le h.contMDiff.continuous continuous_const

omit [T2Space M] [CompactSpace M] in
/-- The orbits of a pseudo-gradient of a function with the germ of a good domain stay in it
backwards. -/
theorem IsGoodDomain.flow_mem (h : IsGoodDomain g N) (hf : ∀ x ∈ N, f =ᶠ[𝓝 x] g) {X : M → E3}
    (hX : IsPseudoGradient f X) {φ : ℝ → M → M} (hφ : IsFlowOf φ X) {x : M} (hx : x ∈ N) {t : ℝ}
    (ht : t ≤ 0) : φ t x ∈ N := by
  rcases ht.eq_or_lt with rfl | ht
  · rwa [hφ.map_zero]
  rw [h.eq_sublevel]
  by_contra hpos
  have := (h.isFlowCut hf hX).pos_of_lt hφ (s := t) (t := 0) (le_of_lt (not_le.1 hpos)) ht
  rw [hφ.map_zero] at this
  rw [h.eq_sublevel] at hx
  exact (not_le.2 this) hx

/-- Two splittings with one field which have a good domain below are moved into each other off
it. -/
theorem IsGoodDomain.isFlowMovableOff_of_isSplitting (h : IsGoodDomain g N)
    (hfm : IsMorseFunction (𝓡 3) f) (hf : ∀ x ∈ N, f =ᶠ[𝓝 x] g) {X : M → E3} {k k' : M → ℝ}
    (hs : IsSplitting f X k) (hs' : IsSplitting f X k') (hN : ∀ x ∈ N, k x < 0)
    (hN' : ∀ x ∈ N, k' x < 0) : IsFlowMovableOff 3 N {x | k x < 0} {x | k' x < 0} := by
  obtain ⟨φ, hφ⟩ := exists_isFlowOf hs.pseudoGradient.contMDiff_field
  exact isFlowMovableOff_of_isPseudoGradient hs.pseudoGradient hfm hφ hs.cut hs'.cut
    (fun p hp => (hs.neg_iff p hp).trans (hs'.neg_iff p hp).symm) h.isClosed
    (fun x hx t ht => h.flow_mem hf hs.pseudoGradient hφ hx ht) hN hN'

/-- The splittings with a good domain below at the ends of a continuous family of pseudo-gradients
without connections into the low critical points are moved into each other off it. -/
theorem IsGoodDomain.isFlowMovableOff_of_family (h : IsGoodDomain g N)
    (hfm : IsMorseFunction (𝓡 3) f) (hf : ∀ x ∈ N, f =ᶠ[𝓝 x] g) {V : ℝ → M → E3}
    (hV : ∀ u ∈ Icc (0 : ℝ) 1, IsPseudoGradient f (V u))
    (hcont : Continuous fun q : ℝ × M => (⟨q.2, V q.1 q.2⟩ : TangentBundle (𝓡 3) M))
    (hno : ∀ u ∈ Icc (0 : ℝ) 1, ∀ φ : ℝ → M → M, IsFlowOf φ (V u) →
      HasNoConnection (V u) φ {p | IsLowCritical f p})
    {k₀ k₁ : M → ℝ} (hs₀ : IsSplitting f (V 0) k₀) (hs₁ : IsSplitting f (V 1) k₁)
    (hN₀ : ∀ x ∈ N, k₀ x < 0) (hN₁ : ∀ x ∈ N, k₁ x < 0) :
    IsFlowMovableOff 3 N {x | k₀ x < 0} {x | k₁ x < 0} := by
  have hnear : ∀ u ∈ Icc (0 : ℝ) 1, ∃ k : M → ℝ, (∀ x ∈ N, k x < 0) ∧
      ∀ᶠ v in 𝓝[Icc 0 1] u, IsSplitting f (V v) k := by
    intro u hu
    obtain ⟨φ, hφ⟩ := exists_isFlowOf (hV u hu).contMDiff_field
    obtain ⟨k, hk⟩ := (hV u hu).exists_isSplitting hfm hφ (hno u hu φ hφ)
    obtain ⟨s, hks, hksN⟩ := h.exists_subset_low hfm hf hk hφ
    refine ⟨_, hksN, ?_⟩
    have hc : Continuous fun q : ℝ × M =>
        differential (𝓡 3) 𝓘(ℝ, ℝ) (fun x => k (φ s x)) q.2 (V q.1 q.2) :=
      (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ) (n := ∞)).continuous.comp
        ((hks.cut.contMDiff.continuous_tangentMap (by simp)).comp hcont)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hks.cut.eventually_of_continuous (V := V) hc),
      self_mem_nhdsWithin] with v hcut hv using ⟨hV v hv, hcut, hks.neg_iff⟩
  set P : ℝ → Prop := fun u => ∀ k, IsSplitting f (V u) k → (∀ x ∈ N, k x < 0) →
    IsFlowMovableOff 3 N {x | k₀ x < 0} {x | k x < 0}
  choose! k hkN hk using hnear
  have hP : ∀ u ∈ Icc (0 : ℝ) 1, ∀ᶠ v in 𝓝[Icc 0 1] u, (P u → P v) ∧ (P v → P u) := by
    intro u hu
    have hku := (hk u hu).self_of_nhdsWithin hu
    filter_upwards [hk u hu] with v hv
    exact ⟨fun hPu l hl hlN => (hPu _ hku (hkN u hu)).trans
        (h.isFlowMovableOff_of_isSplitting hfm hf hv hl (hkN u hu) hlN),
      fun hPv l hl hlN => (hPv _ hv (hkN u hu)).trans
        (h.isFlowMovableOff_of_isSplitting hfm hf hku hl (hkN u hu) hlN)⟩
  have h0 : P 0 := fun l hl hlN => h.isFlowMovableOff_of_isSplitting hfm hf hs₀ hl hN₀ hlN
  exact (isPreconnected_Icc.induction₂' (fun u v => P u → P v)
    (fun u hu => hP u hu) (fun u v w _ _ _ a b => b ∘ a) (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one)) h0 k₁ hs₁ hN₁

/-- Two splitting sets of one Morse function with the germ of a good domain which contain it are
moved into each other off it. -/
theorem IsGoodDomain.isFlowMovableOff_of_isSplittingSet (h : IsGoodDomain g N)
    (hfm : IsMorseFunction (𝓡 3) f) (hf : ∀ x ∈ N, f =ᶠ[𝓝 x] g) {U V : Set M}
    (hU : IsSplittingSet f U) (hV : IsSplittingSet f V) (hNU : N ⊆ U) (hNV : N ⊆ V) :
    IsFlowMovableOff 3 N U V := by
  obtain ⟨X, k₀, hs₀, rfl⟩ := hU
  obtain ⟨Y, k₁, hs₁, rfl⟩ := hV
  set L : Set M := {x | k₀ x = 0} ∪ {x | k₁ x = 0}
  have hLc : IsClosed L := (isClosed_eq hs₀.cut.contMDiff.continuous continuous_const).union
    (isClosed_eq hs₁.cut.contMDiff.continuous continuous_const)
  have hL : ∀ p, IsCriticalPoint (𝓡 3) f p → p ∉ L := by
    rintro p hp (h | h)
    · exact hs₀.cut.ne_zero_of_field_eq_zero (hs₀.pseudoGradient.eq_zero p hp) h
    · exact hs₁.cut.ne_zero_of_field_eq_zero (hs₁.pseudoGradient.eq_zero p hp) h
  obtain ⟨X', Y', hX', hY', hXL, hYL, hno⟩ :=
    hs₀.pseudoGradient.exists_segment_hasNoConnection hs₁.pseudoGradient hfm hLc hL
  refine h.isFlowMovableOff_of_family hfm hf (V := fun u x => (1 - u) • X' x + u • Y' x)
    (fun u hu => hX'.convexComb hY' hu.1 hu.2)
    (continuous_segment_field hX'.contMDiff_field hY'.contMDiff_field) hno ?_ ?_ hNU hNV
  · simp only [sub_zero, one_smul, zero_smul, add_zero]
    exact ⟨hX', ⟨hs₀.cut.contMDiff, fun x hx => by
      rw [hXL (Or.inl hx)]
      exact hs₀.cut.pos x hx⟩, hs₀.neg_iff⟩
  · simp only [sub_self, zero_smul, one_smul, zero_add]
    exact ⟨hY', ⟨hs₁.cut.contMDiff, fun x hx => by
      rw [hYL (Or.inr hx)]
      exact hs₁.cut.pos x hx⟩, hs₁.neg_iff⟩

/-- A Morse function with the germ of a good domain has a splitting set containing it. -/
theorem IsGoodDomain.exists_isSplittingSet (h : IsGoodDomain g N)
    (hfm : IsMorseFunction (𝓡 3) f) (hf : ∀ x ∈ N, f =ᶠ[𝓝 x] g) :
    ∃ U, IsSplittingSet f U ∧ N ⊆ U := by
  obtain ⟨-, X, k, hs, rfl⟩ := hfm.exists_isSplittingSet
  obtain ⟨φ, hφ⟩ := exists_isFlowOf hs.pseudoGradient.contMDiff_field
  obtain ⟨s, hs', hN⟩ := h.exists_subset_low hfm hf hs hφ
  exact ⟨_, ⟨X, _, hs', rfl⟩, hN⟩

/-- Along a path of Morse functions with the germ of a good domain the splitting sets containing it
are moved into each other off it. -/
theorem IsGoodDomain.isFlowMovableOff_of_path (h : IsGoodDomain g N) {F : ℝ → M → ℝ} {s : Set ℝ}
    (hs : IsPreconnected s) (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (uncurry F))
    (hm : ∀ t ∈ s, IsMorseFunction (𝓡 3) (F t)) (hg : ∀ t ∈ s, ∀ x ∈ N, F t =ᶠ[𝓝 x] g)
    {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) {U V : Set M} (hU : IsSplittingSet (F a) U)
    (hV : IsSplittingSet (F b) V) (hNU : N ⊆ U) (hNV : N ⊆ V) : IsFlowMovableOff 3 N U V := by
  let P : ℝ → ℝ → Prop := fun a b => ∀ U V, IsSplittingSet (F a) U → IsSplittingSet (F b) V →
    N ⊆ U → N ⊆ V → IsFlowMovableOff 3 N U V
  suffices hP : P a b from hP U V hU hV hNU hNV
  refine hs.induction₂' P (fun x hx => ?_) (fun x y z _ hy _ hxy hyz => ?_) ha hb
  · obtain ⟨W, hW, hNW⟩ := h.exists_isSplittingSet (hm x hx) (hg x hx)
    filter_upwards [(hW.eventually_of_contMDiff hF (hm x hx)).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with y hy hys
    have hx' := fun U (hU : IsSplittingSet (F x) U) (hNU : N ⊆ U) =>
      h.isFlowMovableOff_of_isSplittingSet (hm x hx) (hg x hx) hU hW hNU hNW
    have hy' := fun V (hV : IsSplittingSet (F y) V) (hNV : N ⊆ V) =>
      h.isFlowMovableOff_of_isSplittingSet (hm y hys) (hg y hys) hy hV hNW hNV
    exact ⟨fun U V hU hV hNU hNV => (hx' U hU hNU).trans (hy' V hV hNV),
      fun U V hU hV hNU hNV => ((hx' V hV hNV).trans (hy' U hU hNU)).symm⟩
  · obtain ⟨W, hW, hNW⟩ := h.exists_isSplittingSet (hm y hy) (hg y hy)
    exact fun U V hU hV hNU hNV =>
      (hxy U W hU hW hNU hNW).trans (hyz W V hW hV hNW hNV)

end HandleCalculus

end
