/-
Parts of a fibred space over discs of the base that are made of the pieces of a tree.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.Code
import Canon.Lemmas.Topology.TrivialPullback

/-!
# Legs over discs of the base

A graph manifold is mapped to a surface by collapsing the fibres of one Seifert fibred piece and
all that lies behind each of its ends.  Off finitely many discs of the surface the map is a circle
bundle, and over each of the discs stands a leg, which is made of the pieces of a rooted tree.

## Main definitions

* `GraphManifold.Code.RealisesOn`: a closed part of a space that is made of the pieces of a tree.
* `GraphManifold.IsCircleBundleAt`: maps that are circle bundles near a point.
* `GraphManifold.IsLeg`: the legs.
* `GraphManifold.IsCollaredOver`: sets with a collar over a disc.

## Main results

* `GraphManifold.IsCircleBundleAt.map`: parts of the base may be collapsed elsewhere.
* `GraphManifold.IsCircleBundleAt.of_subtype`: a neighbourhood of the fibre is enough.
-/

open Topology Metric Set

universe u v

namespace FurtherProofs.GraphManifold

variable {Y : Type u} {B : Type v} [TopologicalSpace Y] [TopologicalSpace B]

/-- The part `K` of a space, with the map `f` from the torus onto its boundary, is made of the
pieces of the tree. -/
def Code.RealisesOn (s : Code) (K : Set Y) (f : Circle × Circle → Y) : Prop :=
  ∃ g : Circle × Circle → K, s.Realises K g ∧ ∀ x, (g x : Y) = f x

/-- Over a neighbourhood of the point `x` the map `q` is a circle bundle. -/
def IsCircleBundleAt (q : Y → B) (x : B) : Prop :=
  ∃ A ∈ 𝓝 x, ∃ (Φ : Y × B → Circle) (Ψ : B × Circle → Y), IsTrivialPullback q id A Φ Ψ

/-- The part of the space `Y` over the closed unit disc of the chart `D` of the base is made of the
pieces of the tree `s`, all of whose solid tori are neighbourhoods of exceptional fibres.  If it is
a solid torus itself, then its meridian runs at least `m` times round the disc. -/
structure IsLeg (q : Y → B) (D : ℂ → B) (m : ℤ) (s : Code) : Prop where
  isReduced : s.IsReduced
  exists_realisesOn : ∃ f : Circle × Circle → Y, s.RealisesOn (q ⁻¹' (D '' closedBall 0 1)) f ∧
    range f = q ⁻¹' (D '' sphere 0 1) ∧ (s = .solid → ∃ (β : Circle → B) (a : ℤ), Continuous β ∧
      Function.Injective β ∧ range β = D '' sphere 0 1 ∧ m ≤ |a| ∧ ∀ z, q (f (z, 1)) = β (z ^ a))

/-- Over the closed unit disc of the chart `D` of the base stands the closed set `W`, with a collar
`C` of its boundary `T`, which is a torus. -/
structure IsCollaredOver (q : Y → B) (D : ℂ → B) (W T : Set Y)
    (C : (Circle × Circle) × unitInterval → Y) : Prop where
  isClosedEmbedding : IsClosedEmbedding C
  range_zero : (range fun a => C (a, 0)) = T
  range_one : (range fun a => C (a, 1)) = q ⁻¹' (D '' sphere 0 1)
  union_eq : W ∪ range C = q ⁻¹' (D '' closedBall 0 1)
  inter_eq : W ∩ range C = T

/-- The bound for the winding number may be lowered. -/
theorem IsLeg.mono {q : Y → B} {D : ℂ → B} {m n : ℤ} {s : Code} (h : IsLeg q D m s) (hn : n ≤ m) :
    IsLeg q D n s := by
  obtain ⟨f, hf, hr, hs⟩ := h.exists_realisesOn
  refine ⟨h.isReduced, f, hf, hr, fun h1 => ?_⟩
  obtain ⟨β, a, hβ, hi, hβr, ha, hq⟩ := hs h1
  exact ⟨β, a, hβ, hi, hβr, hn.trans ha, hq⟩

/-- A map from a compact space has a continuous inverse over a set with one-point fibres. -/
theorem exists_continuousOn_inverse {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace B]
    {π : B → X} (hπ : Continuous π) (hB : Nonempty B) {U : Set X} (hs : U ⊆ range π)
    (hU : ∀ a b, π a ∈ U → π a = π b → a = b) :
    ∃ τ : X → B, (∀ x ∈ U, π (τ x) = x) ∧ (∀ b, π b ∈ U → τ (π b) = b) ∧ ContinuousOn τ U := by
  have hτ : ∀ x ∈ U, π (Function.invFun π x) = x := fun x hx => Function.invFun_eq (hs hx)
  have hτπ : ∀ b, π b ∈ U → Function.invFun π (π b) = b := fun b hb =>
    (hU _ _ hb (hτ _ hb).symm).symm
  refine ⟨Function.invFun π, hτ, hτπ, continuousOn_iff_isClosed.2 fun t ht =>
    ⟨π '' t, (ht.isCompact.image hπ).isClosed, ?_⟩⟩
  ext x
  refine and_congr_left fun hx => ⟨fun hxt => ⟨_, hxt, hτ x hx⟩, ?_⟩
  rintro ⟨b, hb, rfl⟩
  show Function.invFun π (π b) ∈ t
  rwa [hτπ b hx]

/-- A map that collapses parts of the base keeps a circle bundle elsewhere. -/
theorem IsCircleBundleAt.map {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace B]
    {q : Y → B} {π : B → X} (hπ : Continuous π) {U : Set X} (hUo : IsOpen U) (hs : U ⊆ range π)
    (hU : ∀ a b, π a ∈ U → π a = π b → a = b) {b : B} (hb : π b ∈ U)
    (h : IsCircleBundleAt q b) : IsCircleBundleAt (π ∘ q) (π b) := by
  obtain ⟨τ, hτ, hτπ, hτc⟩ := exists_continuousOn_inverse hπ ⟨b⟩ hs hU
  obtain ⟨A, hA, Φ, Ψ, hΦ⟩ := h
  have hq : ∀ y, π (q y) ∈ U → q y = τ (π (q y)) := fun y hy => (hτπ _ hy).symm
  refine ⟨U ∩ τ ⁻¹' A, Filter.inter_mem (hUo.mem_nhds hb)
    ((hτc.continuousAt (hUo.mem_nhds hb)).preimage_mem_nhds ((hτπ b hb).symm ▸ hA)),
    fun p => Φ (p.1, τ p.2), fun p => Ψ (τ p.1, p.2), ?_, ?_, fun x hx v => ?_, fun x hx v => ?_,
    fun y x hx hy => ?_⟩
  · refine hΦ.continuousOn_coord.comp (continuousOn_fst.prodMk
      (hτc.comp continuousOn_snd fun p hp => hp.1.1)) fun p hp => ⟨hp.1.2, ?_⟩
    have h1 : π (q p.1) = p.2 := hp.2
    exact (hq p.1 (h1 ▸ hp.1.1)).trans (congrArg τ h1)
  · exact hΦ.continuousOn_param.comp ((hτc.comp continuousOn_fst fun p hp => hp.1.1).prodMk
      continuousOn_snd) fun p hp => ⟨hp.1.2, trivial⟩
  · exact (congrArg π (hΦ.proj_param _ hx.2 v)).trans (hτ x hx.1)
  · exact hΦ.coord_param _ hx.2 v
  · have h1 : π (q y) = x := hy
    exact hΦ.param_coord y _ hx.2 ((hq y (h1 ▸ hx.1)).trans (congrArg τ h1))

/-- A part of a space that contains the neighbouring fibres is enough for a circle bundle. -/
theorem IsCircleBundleAt.of_subtype {K : Set Y} {q : Y → B} {x : B}
    (h : IsCircleBundleAt (fun y : K => q y) x) {U : Set B} (hU : U ∈ 𝓝 x) (hUK : q ⁻¹' U ⊆ K) :
    IsCircleBundleAt q x := by
  classical
  obtain ⟨A, hA, Φ, Ψ, hΦ⟩ := h
  have hK : ∀ y b, b ∈ A ∩ U → q y = b → y ∈ K := fun y b hb hy =>
    hUK (show q y ∈ U from hy ▸ hb.2)
  refine ⟨A ∩ U, Filter.inter_mem hA hU, fun p => if hp : p.1 ∈ K then Φ (⟨p.1, hp⟩, p.2) else 1,
    fun p => Ψ p, ?_, ?_, fun b hb v => ?_, fun b hb v => ?_, fun y b hb hy => ?_⟩
  · have hc := continuousOn_iff_continuous_domRestrict.1 hΦ.continuousOn_coord
    rw [continuousOn_iff_continuous_domRestrict]
    have h2 : Continuous fun p : {p : Y × B | p.2 ∈ A ∩ U ∧ q p.1 = id p.2} =>
        (⟨(⟨p.1.1, hK _ _ p.2.1 p.2.2⟩, p.1.2), p.2.1.1, p.2.2⟩ :
          {p : K × B | p.2 ∈ A ∧ q p.1 = id p.2}) := by fun_prop
    refine (hc.comp h2).congr fun p => ?_
    show Φ _ = dite _ _ _
    rw [dif_pos (hK _ _ p.2.1 p.2.2)]
  · exact continuous_subtype_val.comp_continuousOn
      (hΦ.continuousOn_param.mono (prod_mono inter_subset_left Subset.rfl))
  · exact hΦ.proj_param b hb.1 v
  · show dite _ _ _ = v
    rw [dif_pos (Ψ (b, v)).2]
    exact hΦ.coord_param b hb.1 v
  · show (Ψ (b, dite _ _ _) : Y) = y
    rw [dif_pos (hK y b hb hy)]
    exact congrArg Subtype.val (hΦ.param_coord ⟨y, hK y b hb hy⟩ b hb.1 hy)

section Collapse

variable {B' : Type*} {q : Y → B} {κ : B → B'} {V : Set B} {D : ℂ → B}

omit [TopologicalSpace Y] [TopologicalSpace B] in
/-- Collapsing parts of the base elsewhere does not change the part over a disc. -/
theorem preimage_collapse (hV : ∀ a ∈ V, ∀ b, κ b = κ a → b = a) (hD : range D ⊆ V) (A : Set ℂ) :
    κ ∘ q ⁻¹' (κ ∘ D '' A) = q ⁻¹' (D '' A) := by
  ext y
  exact ⟨fun ⟨z, hz, hy⟩ => ⟨z, hz, (hV _ (hD (mem_range_self z)) _ hy.symm).symm⟩,
    fun ⟨z, hz, hy⟩ => ⟨z, hz, congrArg κ hy⟩⟩

/-- Collapsing parts of the base elsewhere keeps legs. -/
theorem IsLeg.map [TopologicalSpace B'] {m : ℤ} {s : Code} (h : IsLeg q D m s) (hκ : Continuous κ)
    (hV : ∀ a ∈ V, ∀ b, κ b = κ a → b = a) (hD : range D ⊆ V) : IsLeg (κ ∘ q) (κ ∘ D) m s := by
  obtain ⟨f, hf, hr, hs⟩ := h.exists_realisesOn
  refine ⟨h.isReduced, f, by rwa [preimage_collapse hV hD], by rwa [preimage_collapse hV hD],
    fun h1 => ?_⟩
  obtain ⟨β, a, hβ, hi, hβr, ha, hq⟩ := hs h1
  have hβV : ∀ u, β u ∈ V := fun u => hD (image_subset_range _ _ (hβr ▸ mem_range_self u))
  exact ⟨κ ∘ β, a, hκ.comp hβ, fun u v huv => hi (hV _ (hβV v) _ huv), by
    rw [range_comp, hβr, image_comp], ha, fun z => congrArg κ (hq z)⟩

omit [TopologicalSpace B] in
/-- Collapsing parts of the base elsewhere keeps collared sets over discs. -/
theorem IsCollaredOver.map {W T : Set Y} {C : (Circle × Circle) × unitInterval → Y}
    (h : IsCollaredOver q D W T C) (hV : ∀ a ∈ V, ∀ b, κ b = κ a → b = a) (hD : range D ⊆ V) :
    IsCollaredOver (κ ∘ q) (κ ∘ D) W T C :=
  ⟨h.isClosedEmbedding, h.range_zero, by rw [preimage_collapse hV hD, h.range_one],
    by rw [preimage_collapse hV hD, h.union_eq], h.inter_eq⟩

end Collapse

end FurtherProofs.GraphManifold
