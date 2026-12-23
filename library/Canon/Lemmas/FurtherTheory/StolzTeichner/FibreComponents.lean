import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Sets.Opens

/-!
# Components of the fibres of a proper map

The components of the fibres of a proper map are locally constant if each point has arbitrarily
small neighbourhoods that meet the nearby fibres in connected sets.

## Main results

* `FurtherTheory.IsFibrewiseConnected.exists_locallyConstant`
-/

open TopologicalSpace Set Filter Topology
open scoped Function

namespace FurtherTheory

variable {X S : Type*} [TopologicalSpace X] [TopologicalSpace S] {p : X → S}

/-- Each point has arbitrarily small neighbourhoods that meet the nearby fibres in connected
sets. -/
def IsFibrewiseConnected (p : X → S) : Prop :=
  ∀ x, ∀ N ∈ 𝓝 x, ∃ W ∈ 𝓝 x, W ⊆ N ∧ ∀ᶠ t in 𝓝 (p x), IsConnected (W ∩ p ⁻¹' {t})

namespace IsFibrewiseConnected

/-- Near a connected part of a fibre the fibres are connected. -/
theorem eventually_joined (h : IsFibrewiseConnected p) (hp : Continuous p) {s : S} {K : Set X}
    (hK : IsPreconnected K) (hKs : ∀ x ∈ K, p x = s) {O : Set X} (hO : ∀ x ∈ K, O ∈ 𝓝 x) {A : Set X}
    {x₀ : X} (hx₀ : x₀ ∈ K) (hA : A ∈ 𝓝 x₀) (hAO : A ⊆ O)
    (hAc : ∀ᶠ t in 𝓝 s, IsConnected (A ∩ p ⁻¹' {t})) {x : X} (hx : x ∈ K) :
    ∀ᶠ y in 𝓝 x, ∀ a ∈ A, p a = p y →
      ∃ C ⊆ O ∩ p ⁻¹' {p y}, a ∈ C ∧ y ∈ C ∧ IsPreconnected C := by
  have hp' : ∀ {P : S → Prop}, (∀ᶠ t in 𝓝 s, P t) → ∀ x ∈ K, ∀ᶠ y in 𝓝 x, P (p y) :=
    fun hP x hx => hp.continuousAt.eventually (by rwa [hKs x hx])
  let Q : X → Prop := fun x => ∀ᶠ y in 𝓝 x, ∀ a ∈ A, p a = p y →
    ∃ C ⊆ O ∩ p ⁻¹' {p y}, a ∈ C ∧ y ∈ C ∧ IsPreconnected C
  have key : ∀ W ⊆ O, (∀ᶠ t in 𝓝 s, IsConnected (W ∩ p ⁻¹' {t})) → ∀ x ∈ K, ∀ y ∈ K, W ∈ 𝓝 x →
      W ∈ 𝓝 y → Q x → Q y := by
    intro W hW hWc x hx y hy hWx hWy hQ
    obtain ⟨W', -, hW', hc⟩ := h x _ (inter_mem hQ hWx)
    rw [hKs x hx] at hc
    filter_upwards [hWy, hp' hWc y hy, hp' hc y hy] with z hz hzc ⟨⟨b, hb, hbz⟩, _⟩ a ha haz
    obtain ⟨C, hC, haC, hbC, hCc⟩ := (hW' hb).1 a ha (haz.trans hbz.symm)
    rw [show p b = p z from hbz] at hC
    exact ⟨C ∪ W ∩ p ⁻¹' {p z}, union_subset hC (inter_subset_inter_left _ hW), .inl haC,
      .inr ⟨hz, rfl⟩, hCc.union b hbC ⟨(hW' hb).2, hbz⟩ hzc.isPreconnected⟩
  refine hK.induction₂' (fun x y => Q x → Q y) (fun x hx => ?_) (fun _ _ _ _ _ _ h h' => h' ∘ h)
    hx₀ hx ?_
  · obtain ⟨W, hW, hWO, hc⟩ := h x O (hO x hx)
    rw [hKs x hx] at hc
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_mem_nhds_iff.2 hW)]
      with y hy hWy
    exact ⟨key W hWO hc x hx y hy hW hWy, key W hWO hc y hy x hx hWy hW⟩
  · filter_upwards [hA, hp' hAc x₀ hx₀] with y hy hc a ha hay
    exact ⟨A ∩ p ⁻¹' {p y}, inter_subset_inter_left _ hAO, ⟨ha, hay⟩, ⟨hy, rfl⟩, hc.isPreconnected⟩

theorem locallyConnectedSpace (h : IsFibrewiseConnected p) (s : S) :
    LocallyConnectedSpace (p ⁻¹' {s}) := by
  refine locallyConnectedSpace_iff_connected_subsets.2 fun x U hU => ?_
  obtain ⟨N, hN, hNU⟩ := (mem_nhds_subtype _ x U).1 hU
  obtain ⟨W, hW, hWN, hc⟩ := h x N hN
  refine ⟨(↑) ⁻¹' W, continuous_subtype_val.continuousAt.preimage_mem_nhds hW, ?_,
    (preimage_mono hWN).trans hNU⟩
  have hc := hc.self_of_nhds
  rw [show p x = s from x.2] at hc
  rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe, inter_comm]
  exact hc.isPreconnected

/-- The components of the fibres of a proper map are locally constant if the fibres are connected
locally. -/
theorem exists_locallyConstant [T2Space X] (h : IsFibrewiseConnected p) (hp : IsProperMap p)
    (s : S) : ∃ V : Opens S, s ∈ V ∧ ∃ (n : ℕ) (κ : LocallyConstant (p ⁻¹' V) (Fin n)),
      ∀ t ∈ V, ∀ k, IsConnected {x | p x.1 = t ∧ κ x = k} := by
  have := h.locallyConnectedSpace s
  have := isCompact_iff_compactSpace.1 (hp.isCompact_preimage (isCompact_singleton (x := s)))
  let ι := ConnectedComponents (p ⁻¹' {s})
  let K : ι → Set X := fun c => (↑) '' (ConnectedComponents.mk ⁻¹' {c})
  have hK : ∀ c, IsCompact (K c) := fun c => by
    refine IsCompact.image (IsClosed.isCompact ?_) continuous_subtype_val
    exact isClosed_singleton.preimage ConnectedComponents.continuous_coe
  have hKc : ∀ c, IsConnected (K c) := fun c => by
    refine IsConnected.image ?_ _ continuous_subtype_val.continuousOn
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rw [connectedComponents_preimage_singleton]
    exact isConnected_connectedComponent
  have hd : Pairwise (Disjoint on fun c => 𝓝ˢ (K c)) := fun c c' hc => by
    refine (SeparatedNhds.of_isCompact_isCompact (hK c) (hK c') ?_).disjoint_nhdsSet
    rw [disjoint_left]
    rintro _ ⟨x, rfl, rfl⟩ ⟨y, rfl, hy⟩
    exact hc (congrArg _ (Subtype.ext hy.symm))
  obtain ⟨O, hO, hOd⟩ := hd.exists_mem_filter_of_disjoint
  have hO : ∀ c, ∀ x ∈ K c, O c ∈ 𝓝 x := fun c => mem_nhdsSet_iff_forall.1 (hO c)
  have hO' : ∀ {c c' x}, x ∈ O c → x ∈ O c' → c = c' := fun {c c' x} hx hx' =>
    by_contra fun hc => disjoint_left.1 (hOd hc) hx hx'
  choose x₀ hx₀ using fun c => (hKc c).nonempty
  have hs : ∀ c, ∀ x ∈ K c, p x = s := by
    rintro _ _ ⟨x, -, rfl⟩
    exact x.2
  choose A hA hAO hAc using fun c => h _ _ (hO c _ (hx₀ c))
  replace hAc : ∀ c, ∀ᶠ t in 𝓝 s, IsConnected (A c ∩ p ⁻¹' {t}) := fun c => by
    have := hAc c
    rwa [hs c _ (hx₀ c)] at this
  have hj := fun c x (hx : x ∈ K c) => h.eventually_joined hp.continuous (hKc c).isPreconnected
    (hs c) (hO c) (hx₀ c) (hA c) (hAO c) (hAc c) hx
  have h₁ := hp.isClosedMap.eventually_nhds_fiber s (p := fun y => ∃ c, O c ∈ 𝓝 y ∧ ∀ a ∈ A c,
    p a = p y → ∃ C ⊆ O c ∩ p ⁻¹' {p y}, a ∈ C ∧ y ∈ C ∧ IsPreconnected C) fun x hx => by
      have hxK : x ∈ K ((⟨x, hx⟩ : p ⁻¹' {s}) : ι) := ⟨⟨x, hx⟩, rfl, rfl⟩
      filter_upwards [eventually_mem_nhds_iff.2 (hO _ x hxK), hj _ x hxK] with y hy hy'
      exact ⟨_, hy, hy'⟩
  obtain ⟨V, hV, hVo, hsV⟩ := eventually_nhds_iff.1 (h₁.and (eventually_all.2 hAc))
  choose κ hκ using fun y : p ⁻¹' V => (hV _ y.2).1 y rfl
  have hκ' : ∀ {c} (y : p ⁻¹' V), y.1 ∈ O c ↔ κ y = c := fun {c} y =>
    ⟨hO' (mem_of_mem_nhds (hκ y).1), fun h => h ▸ mem_of_mem_nhds (hκ y).1⟩
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  let κ' : LocallyConstant (p ⁻¹' V) ι := ⟨κ, (IsLocallyConstant.iff_eventually_eq κ).2 fun y => by
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds (hκ y).1] with z hz
    exact (hκ' z).1 hz⟩
  refine ⟨⟨V, hVo⟩, hsV, n, κ'.map e, fun t ht k => ?_⟩
  obtain ⟨c, rfl⟩ := e.surjective k
  obtain ⟨a, ha, hat⟩ := ((hV t ht).2 c).nonempty
  have ht' : ∀ {y}, p y = t → y ∈ p ⁻¹' V := fun h => show _ ∈ V from h ▸ ht
  have h' : (↑) '' {x : p ⁻¹' V | p x.1 = t ∧ κ'.map e x = e c} = O c ∩ p ⁻¹' {t} := by
    ext y
    constructor
    · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
      exact ⟨(hκ' x).2 (e.injective hx'), hx⟩
    · rintro ⟨hy, hyt⟩
      exact ⟨⟨y, ht' hyt⟩, ⟨hyt, congrArg e ((hκ' ⟨y, ht' hyt⟩).1 hy)⟩, rfl⟩
  refine ⟨⟨⟨a, ht' hat⟩, hat, congrArg e ((hκ' ⟨a, ht' hat⟩).1 (hAO c ha))⟩,
    IsInducing.subtypeVal.isPreconnected_image.1 ((congrArg IsPreconnected h').mpr ?_)⟩
  refine isPreconnected_of_forall a ?_
  rintro y ⟨hy, rfl⟩
  obtain ⟨c', hc', hj⟩ := (hV _ ht).1 y rfl
  obtain rfl := hO' hy (mem_of_mem_nhds hc')
  obtain ⟨C, hC, h⟩ := hj a ha hat
  exact ⟨C, hC, h⟩

end IsFibrewiseConnected

end FurtherTheory
