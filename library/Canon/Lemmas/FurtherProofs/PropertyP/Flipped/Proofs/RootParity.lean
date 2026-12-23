/-
The boundary circles of a surface on which a map to the circle has no square root.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.General.SphereDrop
import Canon.Bridge.Proofs.Topology.CoverEuler
import Canon.Bridge.Proofs.Topology.SurfaceDoubleCover
import Canon.Lemmas.Topology.CirclePower
import Canon.Lemmas.Topology.CirclePower.Core
import Canon.Lemmas.Topology.FinitePieces

/-!
# The parity of the boundary circles without a square root

A map of a compact surface to the circle has a square root on a double cover.  Over a boundary
circle on which the map has a square root already the cover has two circles, over another one it has
one.  The Euler characteristic of the cover is even, so it has an even number of boundary circles:
the circles without a square root are even in number.  They are those where the map has odd degree.

## Main definitions

* `FurtherProofs.PropertyP.HasRootOn`

## Main results

* `FurtherProofs.PropertyP.even_ncard_not_hasRootOn`
-/

noncomputable section

open Set Function Topology Canon

namespace FurtherProofs.PropertyP

/-- The map `a` has a continuous square root on the set `K`. -/
def HasRootOn {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Monoid Y] (a : X → Y)
    (K : Set X) : Prop :=
  ∃ s : X → Y, ContinuousOn s K ∧ ∀ x ∈ K, s x ^ 2 = a x

/-- Square roots on the image of a set under an embedding. -/
theorem hasRootOn_comp_iff {X X' : Type*} [TopologicalSpace X] [TopologicalSpace X'] {j : X → X'}
    (hj : IsEmbedding j) {a : X' → ℂ} {K : Set X} :
    HasRootOn (a ∘ j) K ↔ HasRootOn a (j '' K) := by
  refine ⟨fun ⟨s, hs, h⟩ => ⟨extend j s 1, hj.isInducing.continuousOn_image_iff.2 ?_, ?_⟩,
    fun ⟨s, hs, h⟩ => ⟨s ∘ j, hj.isInducing.continuousOn_image_iff.1 hs,
      fun x hx => h _ (mem_image_of_mem j hx)⟩⟩
  · rwa [extend_comp hj.injective]
  · rintro _ ⟨x, hx, rfl⟩
    rw [hj.injective.extend_apply]
    exact h x hx

/-- A map to the circle has a square root if it has one with complex values. -/
theorem hasRootOn_coe_iff {X : Type*} [TopologicalSpace X] {α : X → Circle} {K : Set X} :
    HasRootOn (fun x => (α x : ℂ)) K ↔ HasRootOn α K := by
  refine ⟨fun ⟨s, hs, h⟩ => ?_, fun ⟨s, hs, h⟩ => ⟨fun x => s x,
    continuous_subtype_val.comp_continuousOn hs, fun x hx =>
      (Circle.coe_pow (s x) 2).symm.trans (congrArg _ (h x hx))⟩⟩
  have h1 : ∀ x ∈ K, s x ∈ Metric.sphere (0 : ℂ) 1 := fun x hx => by
    rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
      ← norm_pow, h x hx, Circle.norm_coe]
  classical
  let r : X → Circle := fun x => if hx : x ∈ K then ⟨s x, h1 x hx⟩ else 1
  have hr : ∀ x ∈ K, (r x : ℂ) = s x := fun x hx => by simp [r, hx]
  exact ⟨r, IsInducing.subtypeVal.continuousOn_iff.2 (hs.congr hr), fun x hx => Circle.ext (by
    rw [Circle.coe_pow, hr x hx, h x hx])⟩

variable {S : Type} [TopologicalSpace S] {α : C(S, Circle)}

/-- The double cover on which the map `α` to the circle has a square root. -/
private abbrev RootCover (α : C(S, Circle)) : Type :=
  RetractCover.Pullback α fun z : Circle => z ^ ((2 : ℕ) : ℤ)

namespace RootCover

private theorem sq_eq (q : RootCover α) : q.1.2 ^ 2 = α q.1.1 := by
  have h := q.2
  rw [h]
  exact (zpow_natCast q.1.2 2).symm

/-- The point with another sign. -/
private def mul (ζ : Circle) (hζ : ζ ^ 2 = 1) (q : RootCover α) : RootCover α :=
  ⟨(q.1.1, ζ * q.1.2), by
    show α q.1.1 = (ζ * q.1.2) ^ ((2 : ℕ) : ℤ)
    rw [zpow_natCast, mul_pow, hζ, one_mul, sq_eq]⟩

private theorem mul_one_or (q q' : RootCover α) (h : q'.1.1 = q.1.1) :
    q' = q ∨ q' = mul (-1) (by simp) q := by
  have h1 : (q'.1.2 : ℂ) ^ 2 = (q.1.2 : ℂ) ^ 2 := by
    rw [← Circle.coe_pow, ← Circle.coe_pow, sq_eq, sq_eq, h]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h2 | h2
  · exact .inl (Subtype.ext (Prod.ext h (Circle.ext h2)))
  · refine .inr (Subtype.ext (Prod.ext h (Circle.ext ?_)))
    rw [h2]
    simp [mul]

private theorem continuous_mul (ζ : Circle) (hζ : ζ ^ 2 = 1) :
    Continuous (mul ζ hζ : RootCover α → RootCover α) :=
  Continuous.subtype_mk (by fun_prop) _

private instance [CompactSpace S] : CompactSpace (RootCover α) :=
  (isClosed_eq (α.continuous.comp continuous_fst)
    ((continuous_zpow _).comp continuous_snd)).isClosedEmbedding_subtypeVal.compactSpace

/-- Over a connected set without a square root the cover is connected. -/
private theorem isConnected_preimage [CompactSpace S] [T2Space S] {K : Set S} (hK : IsConnected K)
    (hc : IsClosed K) (h : ¬ HasRootOn α K) : IsConnected {q : RootCover α | q.1.1 ∈ K} := by
  let p : RootCover α → S := fun q => q.1.1
  have hp : Continuous p := by fun_prop
  let τ : RootCover α → RootCover α := mul (-1) (by simp)
  have hτ : Continuous τ := continuous_mul _ _
  have hττ : ∀ q, τ (τ q) = q := fun q => Subtype.ext (Prod.ext rfl (by simp [τ, mul]))
  have hsurj : ∀ x, ∃ q : RootCover α, p q = x := fun x => by
    obtain ⟨ζ, hζ⟩ := (Circle.isQuotientCoveringMap_zpow (2 : ℤ)).surjective (α x)
    exact ⟨⟨(x, ζ), hζ.symm⟩, rfl⟩
  set s := {q : RootCover α | q.1.1 ∈ K} with hs
  have hsc : IsClosed s := hc.preimage hp
  refine ⟨hK.nonempty.elim fun x hx => (hsurj x).elim fun q hq => ⟨q, (hq ▸ hx : p q ∈ K)⟩,
    isPreconnected_closed_iff.2 fun t t' ht ht' hst hne hne' => ?_⟩
  by_contra h0
  have hdis : ∀ q ∈ s, q ∈ t → q ∈ t' → False := fun q hq h1 h2 => h0 ⟨q, hq, h1, h2⟩
  have himg : ∀ {A : Set (RootCover α)}, IsClosed A → IsClosed (p '' (s ∩ A)) := fun hA =>
    ((hsc.inter hA).isCompact.image hp).isClosed
  have hτs : ∀ {q}, q ∈ s → τ q ∈ s := id
  -- the points over which the parts have one point each, and those over which one part has both
  have hA := himg (ht.inter (ht'.preimage hτ))
  have hB := himg ((ht.inter (ht.preimage hτ)).union (ht'.inter (ht'.preimage hτ)))
  have hcov : K ⊆ p '' (s ∩ (t ∩ τ ⁻¹' t')) ∪
      p '' (s ∩ (t ∩ τ ⁻¹' t ∪ t' ∩ τ ⁻¹' t')) := fun x hx => by
    obtain ⟨q, rfl⟩ := hsurj x
    rcases hst (show q ∈ s from hx) with h1 | h1 <;>
      rcases hst (hτs (show q ∈ s from hx)) with h2 | h2
    · exact .inr ⟨q, ⟨hx, .inl ⟨h1, h2⟩⟩, rfl⟩
    · exact .inl ⟨q, ⟨hx, h1, h2⟩, rfl⟩
    · exact .inl ⟨τ q, ⟨hx, h2, by rwa [mem_preimage, hττ]⟩, rfl⟩
    · exact .inr ⟨q, ⟨hx, .inr ⟨h1, h2⟩⟩, rfl⟩
  have hAB : ∀ x, x ∈ p '' (s ∩ (t ∩ τ ⁻¹' t')) →
      x ∉ p '' (s ∩ (t ∩ τ ⁻¹' t ∪ t' ∩ τ ⁻¹' t')) := by
    rintro _ ⟨q, ⟨hq, h1, h2⟩, rfl⟩ ⟨q', ⟨hq', h3⟩, he⟩
    rcases mul_one_or q q' he with rfl | rfl
    · rcases h3 with h3 | h3
      · exact hdis _ (hτs hq) h3.2 h2
      · exact hdis _ hq h1 h3.1
    · rcases h3 with h3 | h3
      · exact hdis _ hq' h3.1 h2
      · exact hdis _ hq h1 (hττ q ▸ h3.2)
  have hor : K ⊆ p '' (s ∩ (t ∩ τ ⁻¹' t')) ∨
      K ⊆ p '' (s ∩ (t ∩ τ ⁻¹' t ∪ t' ∩ τ ⁻¹' t')) := by
    by_contra! hn
    obtain ⟨⟨x, hx, hxA⟩, y, hy, hyB⟩ := hn.imp not_subset.1 not_subset.1
    obtain ⟨z, -, hz, hz'⟩ := isPreconnected_closed_iff.1 hK.isPreconnected _ _ hA hB hcov
      ⟨y, hy, (hcov hy).resolve_right hyB⟩ ⟨x, hx, (hcov hx).resolve_left hxA⟩
    exact hAB z hz hz'
  rcases hor with hor | hor
  · -- a part with one point over each point of the set is a square root
    refine h ?_
    have : Nonempty (RootCover α) := ⟨hne.some⟩
    choose! r hr hpr using
      show ∀ x, x ∈ K → ∃ q, q ∈ s ∩ (t ∩ τ ⁻¹' t') ∧ p q = x from fun x hx => hor hx
    have huniq : ∀ q ∈ s ∩ t, r (p q) = q := fun q hq => by
      have h1 := hr _ (show p q ∈ K from hq.1)
      rcases mul_one_or q (r (p q)) (hpr _ hq.1) with h2 | h2
      · exact h2
      · rw [h2] at h1
        exact (hdis _ hq.1 hq.2 (hττ q ▸ h1.2.2)).elim
    refine ⟨fun x => (r x).1.2, continuousOn_iff_isClosed.2 fun C hC => ⟨_, himg (ht.inter
      (hC.preimage (f := fun q : RootCover α => q.1.2) (by fun_prop))), ?_⟩, fun x hx => ?_⟩
    · ext x
      refine and_congr_left fun hx =>
        ⟨fun h1 => ⟨r x, ⟨(hr x hx).1, (hr x hx).2.1, h1⟩, hpr x hx⟩, ?_⟩
      rintro ⟨q, ⟨hq, hqt, hqC⟩, rfl⟩
      rwa [mem_preimage, huniq q ⟨hq, hqt⟩]
    · rw [sq_eq]
      exact congrArg α (hpr x hx)
  · -- otherwise the parts lie over disjoint closed sets
    have hinv : ∀ q ∈ s, q ∈ t → τ q ∈ t := fun q hq hqt => by
      obtain ⟨q', ⟨hq', h3⟩, he⟩ := hor (show p q ∈ K from hq)
      rcases mul_one_or q q' he with rfl | rfl
      · exact h3.elim And.right fun h3 => (hdis _ hq hqt h3.1).elim
      · exact h3.elim And.left fun h3 => (hdis _ hq hqt (hττ q ▸ h3.2)).elim
    obtain ⟨q, hq, hqt⟩ := hne
    obtain ⟨q', hq', hqt'⟩ := hne'
    obtain ⟨_, -, ⟨u, ⟨hu, hut⟩, rfl⟩, v, ⟨hv, hvt⟩, he⟩ := isPreconnected_closed_iff.1
      hK.isPreconnected _ _ (himg ht) (himg ht') (fun x hx => by
        obtain ⟨u, rfl⟩ := hsurj x
        exact (hst (show u ∈ s from hx)).imp (fun h1 => ⟨u, ⟨hx, h1⟩, rfl⟩)
          fun h1 => ⟨u, ⟨hx, h1⟩, rfl⟩)
      ⟨p q, hq, q, ⟨hq, hqt⟩, rfl⟩ ⟨p q', hq', q', ⟨hq', hqt'⟩, rfl⟩
    rcases mul_one_or u v he with rfl | rfl
    · exact hdis _ hu hut hvt
    · exact hdis _ hv (hinv u hu hut) hvt

/-- The cover has one circle over a boundary circle without a square root and two over another. -/
private theorem card_pieces [CompactSpace S] [T2Space S] {ι : Type*} [Finite ι] {K : ι → Set S}
    (hK : ∀ i, IsConnected (K i)) (hc : ∀ i, IsClosed (K i)) (hd : Pairwise (Disjoint on K)) :
    Nat.card (ConnectedComponents {q : RootCover α | q.1.1 ∈ ⋃ i, K i}) =
      {i | ¬ HasRootOn α (K i)}.ncard + {i | HasRootOn α (K i)}.ncard * 2 := by
  choose s hs hsq using fun i : {i | HasRootOn α (K i)} => i.2
  let ζ : Bool → Circle := fun b => bif b then 1 else -1
  have hζ : ∀ b, ζ b ^ 2 = 1 := by simp [ζ]
  let f : ∀ j : {i | HasRootOn α (K i)} × Bool, K j.1 → RootCover α := fun j x =>
    mul (ζ j.2) (hζ j.2) ⟨(x, s j.1 x), by
      show α x = s j.1 x ^ ((2 : ℕ) : ℤ)
      rw [zpow_natCast, hsq j.1 x x.2]⟩
  have hf : ∀ j, Continuous (f j) := fun j => (continuous_mul _ _).comp
    (Continuous.subtype_mk (continuous_subtype_val.prodMk
      (continuousOn_iff_continuous_domRestrict.1 (hs j.1))) _)
  let D : {i | ¬ HasRootOn α (K i)} ⊕ {i | HasRootOn α (K i)} × Bool → Set (RootCover α) :=
    Sum.elim (fun i => {q | q.1.1 ∈ K i}) fun j => range (f j)
  let e : {i | ¬ HasRootOn α (K i)} ⊕ {i | HasRootOn α (K i)} × Bool → ι :=
    Sum.elim Subtype.val fun j => j.1.1
  have he : ∀ j, ∀ q ∈ D j, q.1.1 ∈ K (e j) := by
    rintro (i | j) q hq
    · exact hq
    · obtain ⟨x, rfl⟩ := hq
      exact x.2
  have hU : {q : RootCover α | q.1.1 ∈ ⋃ i, K i} = ⋃ j, D j := by
    ext q
    refine ⟨fun hq => ?_, fun hq => ?_⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hq
      by_cases hr : HasRootOn α (K i)
      · rcases mul_one_or (f (⟨i, hr⟩, true) ⟨q.1.1, hi⟩) q rfl with h | h
        · exact mem_iUnion.2 ⟨.inr (⟨i, hr⟩, true), _, h.symm⟩
        · refine mem_iUnion.2 ⟨.inr (⟨i, hr⟩, false), ⟨q.1.1, hi⟩, Eq.trans ?_ h.symm⟩
          exact Subtype.ext (Prod.ext rfl (by simp [f, mul, ζ]))
      · exact mem_iUnion.2 ⟨.inl ⟨i, hr⟩, hi⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hq
      exact mem_iUnion.2 ⟨e j, he j q hj⟩
  rw [hU, FinitePieces.card_connectedComponents (C := D)]
  · rw [Nat.card_sum, Nat.card_prod, Nat.card_coe_set_eq, Nat.card_coe_set_eq,
      Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
  · rintro (i | j)
    · exact isConnected_preimage (hK i) (hc i) i.2
    · have := isConnected_iff_connectedSpace.1 (hK j.1)
      exact isConnected_range (hf j)
  · rintro (i | j)
    · exact (hc i).preimage (by fun_prop)
    · have := isCompact_iff_compactSpace.1 (hc j.1).isCompact
      exact (isCompact_range (hf j)).isClosed
  · intro j j' hne
    refine disjoint_left.2 fun q hq hq' => hne ?_
    have h1 : e j = e j' := by
      by_contra h1
      exact disjoint_left.1 (hd h1) (he j q hq) (he j' q hq')
    rcases j with i | ⟨i, b⟩ <;> rcases j' with i' | ⟨i', b'⟩
    · exact congrArg _ (Subtype.ext h1)
    · exact (i.2 ((show i.1 = i'.1 from h1) ▸ i'.2)).elim
    · exact (i'.2 ((show i.1 = i'.1 from h1) ▸ i.2)).elim
    · obtain rfl : i = i' := Subtype.ext h1
      obtain ⟨x, rfl⟩ := hq
      obtain ⟨x', hx'⟩ := hq'
      obtain rfl : x' = x := Subtype.ext (congrArg (fun q => q.1.1) hx')
      have h2 : ζ b' = ζ b := mul_right_cancel (congrArg (fun q => q.1.2) hx')
      have h3 : (1 : Circle) ≠ -1 := (Circle.neg_ne_self 1).symm
      cases b <;> cases b' <;> simp [ζ, h3, h3.symm] at h2 ⊢

end RootCover

open RootCover in
/-- **The parity of the boundary circles without a square root**: a map of a compact connected
orientable surface to the circle has no square root on an even number of boundary circles. -/
theorem even_ncard_not_hasRootOn [CompactSpace S] [ConnectedSpace S]
    (hS : IsOrientableManifold 2 S) {a : S → ℂ} (ha : Continuous a) (h1 : ∀ x, ‖a x‖ = 1)
    {ι : Type*} [Finite ι] {K : ι → Set S} (hK : ∀ i, IsConnected (K i)) (hc : ∀ i, IsClosed (K i))
    (hd : Pairwise (Disjoint on K)) (hU : ⋃ i, K i = manifoldBoundary 2 S) :
    Even {i | ¬ HasRootOn a (K i)}.ncard := by
  let α : C(S, Circle) :=
    ⟨fun x => ⟨a x, mem_sphere_zero_iff_norm.2 (h1 x)⟩, ha.subtype_mk _⟩
  have hα : ∀ i, HasRootOn a (K i) ↔ HasRootOn α (K i) := fun i => hasRootOn_coe_iff (α := α)
  simp only [hα]
  have := hS.1.t2Space
  rcases eq_empty_or_nonempty {i | ¬ HasRootOn α (K i)} with h0 | ⟨i₀, hi₀⟩
  · simp [h0]
  let p : RootCover α → S := fun q => q.1.1
  have hp : IsLocalHomeomorph p :=
    RetractCover.isLocalHomeomorph_fst (Circle.isCoveringMap_zpow_natCast two_pos)
  have h2 : ∀ x, Nat.card (p ⁻¹' {x}) = 2 := fun x =>
    (RetractCover.natCard_fiber x).trans (Circle.card_zpow_preimage two_pos _)
  have hE := hS.1.of_isLocalHomeomorph hp
  have hEo := hS.of_isLocalHomeomorph hE hp
  have : ConnectedSpace (RootCover α) := connectedSpace_iff_univ.2 (by
    simpa using isConnected_preimage (α := α) isConnected_univ isClosed_univ fun ⟨s, hs, h⟩ =>
      hi₀ ⟨s, hs.mono (subset_univ _), fun x _ => h x trivial⟩)
  have hbd : manifoldBoundary 2 (RootCover α) = {q | q.1.1 ∈ ⋃ i, K i} := by
    rw [hU]
    exact congrArg compl (preimage_manifoldInterior hp).symm
  have hcard := card_pieces (α := α) hK hc hd
  rw [← hbd] at hcard
  obtain ⟨x⟩ := (inferInstance : Nonempty S)
  obtain ⟨q⟩ := (inferInstance : Nonempty (RootCover α))
  obtain ⟨g, b, hg, -, -⟩ := hS.exists_isSurfaceOfType x
  obtain ⟨g', b', hg', -, -⟩ := hEo.exists_isSurfaceOfType q
  obtain ⟨σ⟩ := hg'.boundaryComponents
  rw [Nat.card_congr σ, Nat.card_fin] at hcard
  have hb' : 0 < b' := by
    have h1 : 0 < {i | ¬ HasRootOn α (K i)}.ncard := (ncard_pos (toFinite _)).2 ⟨i₀, hi₀⟩
    omega
  have hb : 0 < b := by
    obtain ⟨τ⟩ := hg.boundaryComponents
    obtain ⟨x, hx⟩ := (hK i₀).nonempty
    exact (τ (ConnectedComponents.mk ⟨x, hU ▸ mem_iUnion_of_mem i₀ hx⟩)).pos
  have h3 := (hg'.hasEulerChar hb').unique
    ((hg.hasEulerChar hb).of_isLocalHomeomorph_two hS.1 hp h2)
  simp only [surfaceEulerChar] at h3
  rw [Nat.even_iff]
  omega

end FurtherProofs.PropertyP

end
