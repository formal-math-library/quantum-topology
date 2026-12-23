/-
Products in four-manifolds with long necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.SlicedFamily
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.LaterNeck
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.NeckProduct
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.OtherMetric
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Identification
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Products
import Canon.Lemmas.FurtherProofs.InstantonKnot.UniqueContinuation.Products

/-!
# Products in four-manifolds with long necks

Let the halves of a long neck be covered by open sets and products, among which are the ends that
are joined.  Then the whole is covered by an open set and products, which are those on the neck and
the other ones of the halves.  If the terms of an equation only depend on the slices of the products
on the halves, this is so on the whole.

## Main definition

* `FurtherProofs.InstantonKnot.LongNeck.AgreesOnHalf X F F' Q Q'`: on the left half the term `Q`
  is the term `Q'`.

## Main result

* `FurtherProofs.InstantonKnot.LongNeck.JoinsEnds.exists_isProductSystem`: the products on the
  whole.
-/

open scoped Manifold ContDiff Topology
open Set Manifold
open FurtherProofs.PropertyP (FormSpace lateTime lateTime_nonpos)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R]
  {T : MetricFrame I M 4} {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4}
  {s : L → ℝ} {s' : R → ℝ} {r : ℝ}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''}

section Index

variable {η A B : Type*} {a : η → A}

/-- The products on a manifold with a long neck are those on the neck, which are the products `a k`
on one half, the other ones on this half, and those on the other half. -/
private def halfIndex (a : η → A) : η ⊕ {i // ∀ k, a k ≠ i} ⊕ B → Option A :=
  Sum.elim (fun k => some (a k)) (Sum.elim (fun i => some i.1) fun _ => none)

private theorem eq_of_mem_halfIndex (ha : a.Injective) {k l : η ⊕ {i // ∀ k, a k ≠ i} ⊕ B} {i : A}
    (hk : i ∈ halfIndex a k) (hl : i ∈ halfIndex a l) : k = l := by
  rcases k with k | k | k <;> rcases l with l | l | l
  · exact congrArg _ (ha (Option.some.inj (hk.trans hl.symm)))
  · exact absurd (Option.some.inj (hk.trans hl.symm)) (l.2 k)
  · exact nomatch hl
  · exact absurd (Option.some.inj (hl.trans hk.symm)) (k.2 l)
  · exact congrArg _ (congrArg _ (Subtype.ext (Option.some.inj (hk.trans hl.symm))))
  · exact nomatch hl
  all_goals exact nomatch hk

private theorem exists_mem_halfIndex (i : A) :
    ∃ k : η ⊕ {i // ∀ k, a k ≠ i} ⊕ B, i ∈ halfIndex a k := by
  by_cases h : ∃ k, a k = i
  · exact h.imp' .inl fun k => congrArg _
  · exact ⟨.inr (.inl ⟨i, not_exists.1 h⟩), rfl⟩

end Index

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}

variable {X : LongNeck T' s T'' s' T r} {η' : Type*} {Ω' : Set L} {t' : η' → L → ℝ}
  {N' : η' → Set L} {J' : η' → Set ℝ} {Ω : Set M} {t : M → ℝ} {N : Set M} {o : Option η'}

section Ends

variable {κ : Type*} {K : κ → SliceDatum J} {ε : κ → ℝ}

/-- On the ends the time is positive. -/
private theorem sep_target (V : F'.Ends K ε) (k : κ) :
    {x | x ∈ (V.endAt k).map.target ∧ 0 < V.time x} = (V.endAt k).map.target := by
  refine sep_eq_self_iff_mem_true.2 fun x hx => ?_
  obtain ⟨p, hp, rfl⟩ := (V.endAt k).map.image_source_eq_target.superset hx
  have h1 := ((V.endAt k).mem_source_map p).1 hp
  exact h1.trans_eq (V.time_map k h1).symm

/-- Different ends are disjoint. -/
private theorem eq_of_target_eq (V : F'.Ends K ε) {k l : κ} (y : (K k).Slice)
    (hkl : (V.endAt k).map.target = (V.endAt l).map.target) : k = l := by
  by_contra h1
  have h2 : (V.endAt k).map (ε k, y) ∈ (V.endAt k).map.target :=
    (V.endAt k).map.map_source (((V.endAt k).mem_source_map _).2
      (one_pos.trans_eq (V.sign_mul_self k).symm))
  exact disjoint_left.1 (V.isEndSystem.disjoint h1) h2 (hkl.subset h2)

end Ends

namespace LongNeck

/-- Up to the middle of the neck the set `N` with the time `t` is `N' i` for `o = some i`, and it is
empty for `o = none`. -/
private def IsPart (X : LongNeck T' s T'' s' T r) (t' : η' → L → ℝ) (N' : η' → Set L) (t : M → ℝ)
    (N : Set M) (o : Option η') : Prop :=
  (∀ y ∈ N, X.time y ≤ 0 → o.isSome) ∧ ∀ i ∈ o, ∃ b, ∀ x, s x ≤ r →
    (X.left x ∈ N ↔ x ∈ N' i) ∧ (x ∈ N' i → t (X.left x) = t' i x + b)

private theorem IsPart.exists_eq (h : X.IsPart t' N' t N o) {y : M} (hy : y ∈ N)
    (hy' : X.time y ≤ 0) : ∃ i ∈ o, ∃ x ∈ N' i, X.left x = y ∧ s x = X.time y + r := by
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 (h.1 y hy hy')
  obtain ⟨b, hb⟩ := h.2 i hi
  obtain ⟨h1, h2⟩ := X.apply_left_symm (y := y) (by linarith [X.pos])
  exact ⟨i, hi, X.left.symm y, (hb _ (by linarith)).1.1 (by rwa [X.left.right_inv h1]),
    X.left.right_inv h1, h2⟩

/-- Before the middle of the neck the part of `N` in `Ω` is given by the times. -/
private theorem IsPart.exists_isOpen (h : X.IsPart t' N' t N o)
    (hΩ' : ∀ i, ∃ O, IsOpen O ∧ N' i ∩ Ω' = N' i ∩ t' i ⁻¹' O)
    (hΩ : ∀ x, s x < r → (X.left x ∈ Ω ↔ x ∈ Ω')) :
    ∃ O, IsOpen O ∧ ∀ y ∈ N, X.time y < 0 → (y ∈ Ω ↔ t y ∈ O) := by
  obtain _ | i := o
  · exact ⟨∅, isOpen_empty, fun y hy hy' => by simpa using h.1 y hy hy'.le⟩
  obtain ⟨b, hb⟩ := h.2 i rfl
  obtain ⟨O, hO, h1⟩ := hΩ' i
  refine ⟨(fun u => u - b) ⁻¹' O, hO.preimage (continuous_id.sub continuous_const),
    fun y hy hy' => ?_⟩
  obtain ⟨j, hj, x, hx, rfl, hxs⟩ := h.exists_eq hy hy'.le
  obtain rfl := Option.some.inj hj
  rw [hΩ x (by linarith), mem_preimage, (hb x (by linarith)).2 hx, add_sub_cancel_right]
  exact ⟨fun h2 => (h1.subset ⟨hx, h2⟩).2, fun h2 => (h1.superset ⟨hx, h2⟩).2⟩

/-- Up to the middle of the neck the products are disjoint. -/
private theorem eq_of_mem {ι : Type*} {t : ι → M → ℝ} {N : ι → Set M} {f : ι → Option η'}
    (h : ∀ k, X.IsPart t' N' (t k) (N k) (f k)) (hf : ∀ k l, ∀ i ∈ f k, i ∈ f l → k = l)
    (hN' : ∀ i j x, x ∈ N' i → x ∈ N' j → i = j) {k l : ι} {y : M} (hy : X.time y ≤ 0)
    (hk : y ∈ N k) (hl : y ∈ N l) : k = l := by
  obtain ⟨i, hi, x, hx, rfl, hxs⟩ := (h k).exists_eq hk hy
  obtain ⟨j, hj, z, hz, hzx, hzs⟩ := (h l).exists_eq hl hy
  have h1 {z : L} (hz : s z = X.time (X.left x) + r) : z ∈ X.left.source := by
    rw [X.isNeckHalf_left.source_eq]
    exact (hz.trans_le (by linarith)).trans_lt (by linarith [X.pos] : r < 2 * r)
  obtain rfl := X.left.injOn (h1 hzs) (h1 hxs) hzx
  exact hf k l i hi (hN' i j _ hx hz ▸ hj)

/-- Up to the middle of the neck the whole is covered. -/
private theorem mem_or_exists_mem {ι : Type*} {t : ι → M → ℝ} {N : ι → Set M} {f : ι → Option η'}
    (h : ∀ k, X.IsPart t' N' (t k) (N k) (f k)) (hf : ∀ i, ∃ k, i ∈ f k)
    (hΩ : ∀ {x}, s x < r → (X.left x ∈ Ω ↔ x ∈ Ω')) (hN' : ∀ x, x ∈ Ω' ∨ ∃ i, x ∈ N' i)
    (h0 : ∀ {x}, 0 < s x → ∃ i, x ∈ N' i) {y : M} (hy : X.time y ≤ 0) :
    y ∈ Ω ∨ ∃ k, y ∈ N k := by
  obtain ⟨h1, h2⟩ := X.apply_left_symm (y := y) (by linarith [X.pos])
  have h3 : (∃ i, X.left.symm y ∈ N' i) → ∃ k, y ∈ N k := fun ⟨i, hi⟩ => by
    obtain ⟨k, hk⟩ := hf i
    obtain ⟨b, hb⟩ := (h k).2 i hk
    exact ⟨k, X.left.right_inv h1 ▸ (hb _ (by linarith)).1.2 hi⟩
  rcases hy.lt_or_eq with h4 | h4
  · exact (hN' (X.left.symm y)).imp
      (fun h5 => X.left.right_inv h1 ▸ (hΩ (by linarith)).2 h5) h3
  · exact .inr (h3 (h0 (by linarith [X.pos])))

/-- A product on the left half. -/
private theorem isPart_image {i : η'} (hi : N' i ⊆ X.left.source) :
    X.IsPart t' N' (t' i ∘ X.left.symm) (X.left '' N' i) (some i) := by
  refine ⟨fun _ _ _ => rfl, fun j hj => ?_⟩
  obtain rfl := Option.some.inj hj
  refine ⟨0, fun x hx => ?_⟩
  have h1 : x ∈ X.left.source := by
    rw [X.isNeckHalf_left.source_eq]
    exact hx.trans_lt (by linarith [X.pos])
  exact ⟨X.left.injOn.mem_image_iff hi h1, fun _ => by
    rw [Function.comp_apply, X.left.left_inv h1, add_zero]⟩

/-- A product on the right half. -/
private theorem isPart_none {S : Set R} (hS : ∀ x ∈ S, s' x < r) :
    X.IsPart t' N' t (X.right '' S) none := by
  refine ⟨?_, fun _ h => nomatch h⟩
  rintro _ ⟨x, hx, rfl⟩ h
  linarith [X.isNeckHalf_right.apply_eq x (by linarith [hS x hx, X.pos]), hS x hx]

/-- A product on the neck. -/
private theorem isPart_neck {S : Type*} [TopologicalSpace S]
    {g : OpenPartialHomeomorph (ℝ × S) L} {c : OpenPartialHomeomorph (ℝ × S) M} {i : η'} {b : ℝ}
    (hc : X.IsContinued g c) (hg : N' i = g.target)
    (ht : ∀ p ∈ g.source, t' i (g p) = p.1 + b) :
    X.IsPart t' N' (fun y => (c.symm y).1) c.target (some i) := by
  refine ⟨fun _ _ _ => rfl, fun j hj => ?_⟩
  obtain rfl := Option.some.inj hj
  have h0 {x : L} (hx : s x ≤ r) : x ∈ X.left.source := by
    rw [X.isNeckHalf_left.source_eq]
    exact hx.trans_lt (by linarith [X.pos])
  have h1 {x : L} (hx : s x ≤ r) (h : x ∈ N' i) :
      ∃ p ∈ c.source, c p = X.left x ∧ p.1 = t' i x + -b := by
    obtain ⟨p, hp, rfl⟩ := g.image_source_eq_target.superset (hg.subset h)
    have h2 : p ∈ (g.trans X.left).source := ⟨hp, h0 hx⟩
    exact ⟨p, hc.mem_source h2, hc.apply_eq h2, by rw [ht p hp, add_neg_cancel_right]⟩
  refine ⟨-b, fun x hx => ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩⟩
  · have h2 := hc.mem_source_trans (c.map_target h) (by
      rw [c.right_inv h, X.isNeckHalf_left.apply_eq x (by linarith [X.pos])]
      linarith)
    have h3 := hc.apply_eq h2
    rw [c.right_inv h] at h3
    rw [X.left.injOn (h0 hx) h2.2 h3, hg]
    exact g.map_source h2.1
  · obtain ⟨p, hp, h3, -⟩ := h1 hx h
    exact h3 ▸ c.map_source hp
  · obtain ⟨p, hp, h3, h4⟩ := h1 hx h
    rw [← h3]
    exact (congrArg Prod.fst (c.left_inv hp)).trans h4

/-- Open sets of both halves. -/
private theorem mem_union_image {Ω'' : Set R} {x : L} (hx : s x < r) :
    X.left x ∈ X.left '' (Ω' ∩ {x | s x < r}) ∪ X.right '' (Ω'' ∩ {x | s' x < r}) ↔ x ∈ Ω' := by
  have h1 {x : L} (hx : s x < r) : x ∈ X.left.source := by
    rw [X.isNeckHalf_left.source_eq]
    exact hx.trans (by linarith [X.pos])
  constructor
  · rintro (⟨z, hz, hzx⟩ | ⟨z, hz, hzx⟩)
    · exact X.left.injOn (h1 hz.2) (h1 hx) hzx ▸ hz.1
    · have hz' : s' z < r := hz.2
      have h2 := X.isNeckHalf_right.apply_eq z (by linarith [X.pos])
      rw [hzx, X.isNeckHalf_left.apply_eq x (by linarith [X.pos])] at h2
      linarith
  · exact fun h => .inl ⟨x, ⟨h, hx⟩, rfl⟩

/-- The images of connected parts of a product. -/
private theorem isPreconnected_image {S : Type*} [TopologicalSpace S]
    {e : OpenPartialHomeomorph S M} {C : Set S} (hC : C ⊆ e.source) {τ : S → ℝ} {O : Set ℝ}
    (h : IsPreconnected (C ∩ τ ⁻¹' O)) : IsPreconnected (e '' C ∩ (τ ∘ e.symm) ⁻¹' O) := by
  have h1 : e '' C ∩ (τ ∘ e.symm) ⁻¹' O = e '' (C ∩ τ ⁻¹' O) := by
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, h1⟩
      refine ⟨x, ⟨hx, ?_⟩, rfl⟩
      rwa [mem_preimage, Function.comp_apply, e.left_inv (hC hx)] at h1
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
      rw [mem_preimage, Function.comp_apply, e.left_inv (hC hx.1)]
      exact hx.2
  rw [h1]
  exact h.image _ (e.continuousOn.mono (inter_subset_left.trans hC))

/-- Connected parts of a cylinder. -/
private theorem isPreconnected_neck {S : Type*} [TopologicalSpace S] [PreconnectedSpace S]
    {c : OpenPartialHomeomorph (ℝ × S) M} {b : ℝ} (hc : c.source = Ioo 0 b ×ˢ univ) {O : Set ℝ}
    (hO : O.OrdConnected) (hb : O ⊆ Ioo 0 b) :
    IsPreconnected (c.target ∩ (fun y => (c.symm y).1) ⁻¹' O) := by
  have h1 : c.source ∩ Prod.fst ⁻¹' O = O ×ˢ univ := by
    rw [hc, prod_univ, prod_univ, ← preimage_inter, inter_eq_right.2 hb]
  have h2 := isPreconnected_image subset_rfl (h1 ▸ hO.isPreconnected.prod isPreconnected_univ)
  rwa [c.image_source_eq_target] at h2

/-- An outer end of a half as a product. -/
private theorem exists_outer {N₀ : SliceDatum J} {δ : ℝ} {e' : F'.EndAt N₀ δ} {e : F.EndAt N₀ δ}
    (he : ∀ p : ℝ × N₀.Slice, 0 < δ * p.1 → e.map p = X.left (e'.map p))
    (hl : e'.map.target ⊆ X.left.source) {τ : L → ℝ} {b : ℝ}
    (hτ : ∀ p ∈ e'.map.source, τ (e'.map p) = p.1 + b) : X.left '' e'.map.target = e.map.target ∧
      ∀ x ∈ e.map.target, (τ ∘ X.left.symm) x = (e.map.symm x).1 + b := by
  have h1 {p : ℝ × N₀.Slice} (hp : p ∈ e.map.source) : p ∈ e'.map.source ∧
      e.map p = X.left (e'.map p) :=
    have h1 := (e.mem_source_map p).1 hp
    ⟨(e'.mem_source_map p).2 h1, he p h1⟩
  refine ⟨Subset.antisymm ?_ fun y hy => ?_, fun y hy => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨p, hp, rfl⟩ := e'.map.image_source_eq_target.superset hx
    have h2 := (e'.mem_source_map p).1 hp
    exact he p h2 ▸ e.map.map_source ((e.mem_source_map p).2 h2)
  · obtain ⟨p, hp, rfl⟩ := e.map.image_source_eq_target.superset hy
    exact ⟨_, e'.map.map_source (h1 hp).1, (h1 hp).2.symm⟩
  · obtain ⟨p, hp, rfl⟩ := e.map.image_source_eq_target.superset hy
    rw [e.map.left_inv hp, (h1 hp).2, Function.comp_apply,
      X.left.left_inv (hl (e'.map.map_source (h1 hp).1)), hτ p (h1 hp).1]

end LongNeck

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E₁]

namespace LongNeck

/-- On the left half, up to the middle of the neck, the term `Q` is the term `Q'`. -/
def AgreesOnHalf (X : LongNeck T' s T'' s' T r) (F : QuaternionBundle T) (F' : QuaternionBundle T')
    (Q : (M → FormSpace) → M → FormSpace) (Q' : (L → FormSpace) → L → FormSpace) : Prop :=
  ∀ ⦃A A'⦄, F.IsConnection A → F'.IsConnection A' → (∀ y, s y ≤ r → A (X.left y) = A' y) →
    ∀ x, s x ≤ r → Q A (X.left x) = Q' A' x

/-- Up to the middle of the neck a sliced term vanishes where it does on the half. -/
private theorem AgreesOnHalf.eq_zero [SigmaCompactSpace L] [T2Space L]
    {Q : (M → FormSpace) → M → FormSpace} {Q' : (L → FormSpace) → L → FormSpace}
    (hQ : X.AgreesOnHalf F F' Q Q')
    (hl : F'.toMetricBundle.IsIdentification F.toMetricBundle X.left)
    (hQ' : F'.IsSliced Ω' t' N' Q') {A : M → FormSpace} (hA : F.IsConnection A) {x : L}
    (hx : x ∈ Ω') (hxr : s x ≤ r) : Q A (X.left x) = 0 := by
  obtain ⟨A', hA', h1⟩ := exists_isConnection_left hl hA (by linarith [X.pos] : r < 2 * r)
  rw [hQ hA hA' (fun z hz => (h1 z hz).eq_of_nhds.symm) x hxr, hQ'.eq_zero hA' hx]

/-- Up to the middle of the neck the values of a sliced term only depend on the slices. -/
private theorem IsPart.eq_of_slice [SigmaCompactSpace L] [T2Space L] (h : X.IsPart t' N' t N o)
    (hl : F'.toMetricBundle.IsIdentification F.toMetricBundle X.left)
    {Q : (M → FormSpace) → M → FormSpace} {Q' : (L → FormSpace) → L → FormSpace}
    (hQ : X.AgreesOnHalf F F' Q Q') (hQ' : F'.IsSliced Ω' t' N' Q')
    (hs : ∀ i x z, x ∈ N' i → z ∈ N' i → t' i z = t' i x → s z = s x) {A B : M → FormSpace} {y : M}
    (hA : F.IsConnection A) (hB : F.IsConnection B) (hy : y ∈ N) (hy' : X.time y ≤ 0)
    (hAB : ∀ z ∈ N, t z = t y → A z = B z) : Q A y = Q B y := by
  obtain ⟨i, hi, x, hx, rfl, hxs⟩ := h.exists_eq hy hy'
  obtain ⟨b, hb⟩ := h.2 i hi
  have hr : r < 2 * r := by linarith [X.pos]
  have hxr : s x ≤ r := by linarith
  obtain ⟨A', hA', h1⟩ := exists_isConnection_left hl hA hr
  obtain ⟨B', hB', h2⟩ := exists_isConnection_left hl hB hr
  rw [hQ hA hA' (fun z hz => (h1 z hz).eq_of_nhds.symm) x hxr,
    hQ hB hB' (fun z hz => (h2 z hz).eq_of_nhds.symm) x hxr]
  refine hQ'.eq_of_slice i hA' hB' hx fun z hz hzx => ?_
  have hzr : s z ≤ r := (hs i x z hx hz hzx).trans_le hxr
  rw [(h1 z hzr).eq_of_nhds, (h2 z hzr).eq_of_nhds]
  exact hAB _ ((hb z hzr).1.2 hz) (by rw [(hb z hzr).2 hz, (hb x hxr).2 hx, hzx])

omit [FiniteDimensional ℝ E] in
/-- A cylinder as a product. -/
private theorem isProduct_neck [J.Boundaryless] {S : SliceDatum J}
    {c : OpenPartialHomeomorph (ℝ × S.Slice) M} {b : ℝ} {G : T.Stretch}
    (hc : S.frame.cylinder.IsIdentification T c) (hcs : c.source = Ioo 0 b ×ˢ univ) :
    (T.stretch G).IsProduct (fun y => (c.symm y).1) c.target (Ioo 0 b) := by
  have h1 := (S.frame.isProduct_cylinder.inter_preimage isOpen_Ioo ordConnected_Ioo
    (subset_univ (Ioo 0 b))).image hc (by rw [hcs, univ_inter, ← prod_univ])
  rw [univ_inter, ← prod_univ, ← hcs, c.image_source_eq_target] at h1
  exact (MetricFrame.isProduct_stretch G).2 h1

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E₁] in
/-- The image of a product before the middle of the neck. -/
private theorem isProduct_image {G : T.Stretch} {G' : T'.Stretch} {τ : L → ℝ} {S : Set L}
    {O : Set ℝ} (h : (T'.stretch G').IsProduct τ S O)
    (hG : ∀ x, s x ≤ r → G.toFun (X.left x) = G'.toFun x) (hS : ∀ x ∈ S, s x < r) :
    (T.stretch G).IsProduct (τ ∘ X.left.symm) (X.left '' S) O := by
  have h1 : IsOpen {x | s x < r} :=
    isOpen_lt X.isNeckTime_left.contMDiff.continuous continuous_const
  have h2 : T'.IsIdentification T (X.left.restrOpen _ h1) :=
    ⟨X.isNeckHalf_left.contMDiffOn.mono inter_subset_left,
      X.isNeckHalf_left.contMDiffOn_symm.mono inter_subset_left,
      fun i x hx => X.isNeckHalf_left.mfderiv_frame i x hx.1⟩
  have h3 := h.image (h2.stretch fun x hx => hG x (le_of_lt hx.2)) fun x hx => ⟨by
    rw [X.isNeckHalf_left.source_eq]
    exact (hS x hx).trans (by linarith [X.pos]), hS x hx⟩
  exact h3

end LongNeck

section Ends

variable {κ : Type*} {K : κ → SliceDatum J} {ε : κ → ℝ} {V : F'.Ends K ε} {G' : T'.Stretch} {R₁ : ℝ}

namespace QuaternionBundle.Ends.IsProductSystem

variable (h : V.IsProductSystem G' 0 R₁ Ω' t' N' J')
include h
omit [FiniteDimensional ℝ E₁]

/-- The ends are among the products. -/
private theorem exists_end (k : κ) : ∃ i b, N' i = (V.endAt k).map.target ∧
    ∀ p ∈ (V.endAt k).map.source, t' i ((V.endAt k).map p) = p.1 + b := by
  obtain ⟨i, b, h1, h2⟩ := h.exists_eq k
  rw [sep_target] at h1
  exact ⟨i, b, h1, fun p hp => by
    rw [h2 _ (h1 ▸ (V.endAt k).map.map_source hp), (V.endAt k).map.left_inv hp]⟩

/-- The time of some ends is constant on the slices of the products. -/
private theorem eq_of_time_eq {η : Type*} {f : η → κ}
    (hs : IsEndTime (fun k => (V.toEnd (f k)).toEnd) s) {i : η'} {x z : L} (hx : x ∈ N' i)
    (hz : z ∈ N' i) (hxz : t' i z = t' i x) : s z = s x := by
  by_cases h1 : ∃ k, ∃ x ∈ N' i, x ∈ (V.endAt (f k)).map.target
  · obtain ⟨k, y, hy, hyk⟩ := h1
    obtain ⟨j, b, h2, h3⟩ := h.exists_end (f k)
    obtain rfl := h.toIsProductSystem.eq_of_mem _ _ _ (h2.superset hyk) hy
    have h4 {x : L} (hx : x ∈ N' j) : s x = lateTime (ε (f k) * (t' j x - b) - 1) := by
      obtain ⟨p, hp, rfl⟩ := (V.endAt (f k)).map.image_source_eq_target.superset (h2.subset hx)
      rw [h3 p hp, add_sub_cancel_right]
      exact hs.apply_map k p hp
    rw [h4 hx, h4 hz, hxz]
  · push Not at h1
    have h4 {x : L} (hx : x ∈ N' i) : s x = -1 :=
      hs.eq_neg_one x fun h => let ⟨k, hk⟩ := mem_iUnion.1 h; h1 k x hx hk
    rw [h4 hx, h4 hz]

/-- An end is another product than some other ends. -/
private theorem exists_other_end {η : Type*} {f : η → κ} (y : ∀ j, (K (f j)).Slice) {a : η → η'}
    (ha : ∀ j, N' (a j) = (V.endAt (f j)).map.target) {k : κ} (hk : ∀ j, f j ≠ k) :
    ∃ i b, (∀ j, a j ≠ i) ∧ N' i = (V.endAt k).map.target ∧
      ∀ p ∈ (V.endAt k).map.source, t' i ((V.endAt k).map p) = p.1 + b := by
  obtain ⟨i, b, h1, h2⟩ := h.exists_end k
  exact ⟨i, b, fun j hj => hk j (eq_of_target_eq V (y j)
    ((ha j).symm.trans ((congrArg N' hj).trans h1))), h1, h2⟩

/-- Where the time of some ends is positive the points are in products. -/
private theorem exists_mem {η : Type*} {f : η → κ}
    (hs : IsEndTime (fun k => (V.toEnd (f k)).toEnd) s) {x : L} (hx : 0 < s x) :
    ∃ i, x ∈ N' i := by
  obtain ⟨k, hk⟩ := mem_iUnion.1 (by_contra fun h1 => by linarith [hs.eq_neg_one x h1])
  obtain ⟨i, -, h1, -⟩ := h.exists_end (f k)
  exact ⟨i, h1.superset hk⟩

/-- The time of some ends off these ends. -/
private theorem eq_neg_one {η : Type*} {f : η → κ}
    (hs : IsEndTime (fun k => (V.toEnd (f k)).toEnd) s) {a : η → η'}
    (ha : ∀ k, N' (a k) = (V.endAt (f k)).map.target) {i : η'} (hi : ∀ k, a k ≠ i) {x : L}
    (hx : x ∈ N' i) : s x = -1 :=
  hs.eq_neg_one x fun h1 => let ⟨k, hk⟩ := mem_iUnion.1 h1
    hi k (h.toIsProductSystem.eq_of_mem _ _ x ((ha k).superset hk) hx)

end QuaternionBundle.Ends.IsProductSystem

end Ends

namespace LongNeck

variable [FiniteDimensional ℝ E₂] {η η' η'' : Type} {κ κ' : Type*} {K : η → SliceDatum J}
  {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : F.Ends (Sum.elim N N') (Sum.elim ε ε')} {G : T.Stretch} {G' : T'.Stretch} {G'' : T''.Stretch}
  {R₁ : ℝ} {t' : η' → L → ℝ} {P' : η' → Set L} {J' : η' → Set ℝ} {Ω'' : Set R} {t'' : η'' → R → ℝ}
  {P'' : η'' → Set R} {J'' : η'' → Set ℝ}

/-- **Products on the halves** of a neck are parts of products on the whole, which meet the left
half in these products alone, and terms which are sliced on the halves are sliced.  The components
of the neck are among the products. -/
theorem JoinsEnds.exists_isProductSystem [J.Boundaryless] [∀ k, ConnectedSpace (K k).Slice]
    [SigmaCompactSpace L] [T2Space L] [SigmaCompactSpace R] [T2Space R]
    (hX : X.JoinsEnds F W' W'') (hW : X.HasOuterEnds W' W'' W)
    (hG : ∀ x, s x ≤ r → G.toFun (X.left x) = G'.toFun x)
    (hG' : ∀ x, s' x ≤ r → G.toFun (X.right x) = G''.toFun x)
    (h' : W'.IsProductSystem G' 0 R₁ Ω' t' P' J')
    (h'' : W''.IsProductSystem G'' 0 R₁ Ω'' t'' P'' J'') :
    ∃ (ι : Type) (Ω : Set M) (t : ι → M → ℝ) (P : ι → Set M) (J : ι → Set ℝ),
      W.IsProductSystem G 0 R₁ Ω t P J ∧
      (∀ {Q Q' Q''}, X.AgreesOnHalf F F' Q Q' → X.swap.AgreesOnHalf F F'' Q Q'' →
        F'.IsSliced Ω' t' P' Q' → F''.IsSliced Ω'' t'' P'' Q'' → F.IsSliced Ω t P Q) ∧
      (∀ k : η, ∃ (i : ι) (c : OpenPartialHomeomorph (ℝ × (K k).Slice) M),
        (K k).bundle.toMetricBundle.cylinder.IsIdentification F.toMetricBundle c ∧
        c.source = Ioo 0 (2 * r + 6) ×ˢ univ ∧ X.IsContinued (W'.endAt (.inl k)).map c ∧
        P i = c.target ∧ (∀ y, t i y = (c.symm y).1) ∧ (0 < R₁ → (Ω ∩ P i).Nonempty)) ∧
      ∀ k x, s x ≤ r → X.left x ∈ P k → ∃ i, x ∈ P' i := by
  have hr := X.pos
  choose a b ha hta using fun k : η => h'.exists_end (.inl k)
  choose a' b' ha' hta' using fun k : η => h''.exists_end (.inl k)
  choose c hc hcs hct hct' hcl hcr using hX.exists_neck
  have hs {i} (hi : ∀ k, a k ≠ i) {x} (hx : x ∈ P' i) : s x = -1 :=
    h'.eq_neg_one hX.isEndTime_left ha hi hx
  have hs' {i} (hi : ∀ k, a' k ≠ i) {x} (hx : x ∈ P'' i) : s' x = -1 :=
    h''.eq_neg_one hX.isEndTime_right ha' hi hx
  have hl {x} (hx : s x < r) : x ∈ X.left.source := by
    rw [X.isNeckHalf_left.source_eq]
    exact hx.trans (by linarith)
  have hl' {x} (hx : s' x < r) : x ∈ X.right.source := by
    rw [X.isNeckHalf_right.source_eq]
    exact hx.trans (by linarith)
  have htl {x} (hx : s x < r) : X.time (X.left x) < 0 := by
    linarith [X.isNeckHalf_left.apply_eq x (by linarith)]
  have htr {x} (hx : s' x < r) : 0 < X.time (X.right x) := by
    linarith [X.isNeckHalf_right.apply_eq x (by linarith)]
  -- the products on the whole
  let ι := η ⊕ {i : η' // ∀ k, a k ≠ i} ⊕ {i : η'' // ∀ k, a' k ≠ i}
  let t : ι → M → ℝ := Sum.elim (fun k y => ((c k).symm y).1)
    (Sum.elim (fun i => t' i ∘ X.left.symm) fun i => t'' i ∘ X.right.symm)
  let P : ι → Set M := Sum.elim (fun k => (c k).target)
    (Sum.elim (fun i => X.left '' P' i) fun i => X.right '' P'' i)
  let J₀ : ι → Set ℝ := Sum.elim (fun _ => Ioo 0 (2 * r + 6))
    (Sum.elim (fun i => J' i) fun i => J'' i)
  let e : ι ≃ η ⊕ {i : η'' // ∀ k, a' k ≠ i} ⊕ {i : η' // ∀ k, a k ≠ i} :=
    (Equiv.refl η).sumCongr (Equiv.sumComm _ _)
  let Ω : Set M := X.left '' (Ω' ∩ {x | s x < r}) ∪ X.right '' (Ω'' ∩ {x | s' x < r})
  -- they are those on the halves
  have hp : ∀ k : ι, X.IsPart t' P' (t k) (P k) (halfIndex a k) := Sum.rec
    (fun k => isPart_neck (hcl k) (ha k) (hta k)) (Sum.rec (fun i => isPart_image fun x hx =>
      hl (by linarith [hs i.2 hx])) fun i => isPart_none fun x hx => by linarith [hs' i.2 hx])
  have hp' : ∀ k : ι, X.swap.IsPart t'' P'' (t k) (P k) (halfIndex a' (e k)) := Sum.rec
    (fun k => isPart_neck (X := X.swap) (b := -(2 * r + 6) + b' k) (hcr k)
      ((ha' k).trans (inter_univ _).symm) fun p hp => (hta' k _ hp.2).trans (add_assoc _ _ _))
        (Sum.rec (fun i => isPart_none (X := X.swap) fun x hx => by linarith [hs i.2 hx]) fun i =>
          isPart_image (X := X.swap) fun x hx => hl' (by linarith [hs' i.2 hx]))
  have y (k : η) : (K k).Slice := Classical.arbitrary _
  have hi : a.Injective := fun k l h => Sum.inl_injective
    (eq_of_target_eq W' (y k) ((ha k).symm.trans ((congrArg P' h).trans (ha l))))
  have hi' : a'.Injective := fun k l h => Sum.inl_injective
    (eq_of_target_eq W'' (y k) ((ha' k).symm.trans ((congrArg P'' h).trans (ha' l))))
  have hΩ {x} (hx : s x < r) : X.left x ∈ Ω ↔ x ∈ Ω' := mem_union_image hx
  have hΩ' {x} (hx : s' x < r) : X.right x ∈ Ω ↔ x ∈ Ω'' :=
    (union_comm _ _ ▸ mem_union_image (X := X.swap) hx :)
  -- each of them is a product with connected slices
  have hprod : ∀ k, (T.stretch G).IsProduct (t k) (P k) (J₀ k) := Sum.rec
    (fun k => isProduct_neck (hc k).toIsIdentification (hcs k))
    (Sum.rec (fun i => isProduct_image (h'.toIsProductSystem.isProduct i) hG fun x hx => by
        linarith [hs i.2 hx]) fun i => isProduct_image (X := X.swap)
          (h''.toIsProductSystem.isProduct i) hG' fun x hx => by linarith [hs' i.2 hx])
  have hconn : ∀ k (O : Set ℝ), IsOpen O → O.OrdConnected → O ⊆ J₀ k →
      IsPreconnected (P k ∩ t k ⁻¹' O) := Sum.rec
    (fun k O _ hO hb => isPreconnected_neck (hcs k) hO hb)
    (Sum.rec (fun i O hO hO' hb => isPreconnected_image (fun x hx => hl (by linarith [hs i.2 hx]))
        (h'.toIsProductSystem.isPreconnected i O hO hO' hb)) fun i O hO hO' hb =>
      isPreconnected_image (fun x hx => hl' (by linarith [hs' i.2 hx]))
        (h''.toIsProductSystem.isPreconnected i O hO hO' hb))
  -- the middle of the neck is given by the times
  have hΩ0 {y} (hy : y ∈ Ω) : X.time y ≠ 0 := by
    obtain ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ := hy
    · exact (htl hx.2).ne
    · exact (htr hx.2).ne'
  have hsign : ∀ k, ∃ U U', IsOpen U ∧ IsOpen U' ∧ ∀ y ∈ P k,
      (X.time y < 0 ↔ t k y ∈ U) ∧ (0 < X.time y ↔ t k y ∈ U') := by
    refine Sum.rec (fun k => ⟨Iio (r + 3), Ioi (r + 3), isOpen_Iio, isOpen_Ioi, fun y hy => ?_⟩)
      (Sum.rec (fun i => ⟨univ, ∅, isOpen_univ, isOpen_empty, ?_⟩) fun i =>
        ⟨∅, univ, isOpen_empty, isOpen_univ, ?_⟩)
    · have h1 := (c k).map_target hy
      have h2 := hct k _ h1
      have h3 := hct' k _ h1
      rw [(c k).right_inv hy] at h2 h3
      exact ⟨h2, h3⟩
    · rintro _ ⟨x, hx, rfl⟩
      have h1 := htl (x := x) (by linarith [hs i.2 hx])
      exact ⟨iff_of_true h1 trivial, iff_of_false h1.not_gt id⟩
    · rintro _ ⟨x, hx, rfl⟩
      have h1 := htr (x := x) (by linarith [hs' i.2 hx])
      exact ⟨iff_of_false h1.not_gt id, iff_of_true h1 trivial⟩
  -- the outer ends
  have hout {y} (hy : 0 < W.time y) : (∃ x, s x < r ∧ X.left x = y ∧ W'.time x = W.time y) ∨
      ∃ x, s' x < r ∧ X.right x = y ∧ W''.time x = W.time y := by
    obtain ⟨k | k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq hy
    · have h1 := ((W.endAt (.inl k)).mem_source_map p).1 hp
      exact .inl ⟨_, by linarith [hX.isEndTime_left.apply_inr k h1], (hW.apply_left k p h1).symm,
        (W'.time_map (.inr k) h1).trans (W.time_map (.inl k) h1).symm⟩
    · have h1 := ((W.endAt (.inr k)).mem_source_map p).1 hp
      exact .inr ⟨_, by linarith [hX.isEndTime_right.apply_inr k h1], (hW.apply_right k p h1).symm,
        (W''.time_map (.inr k) h1).trans (W.time_map (.inr k) h1).symm⟩
  refine ⟨ι, Ω, t, P, J₀, ⟨⟨?_, hprod, fun y => ?_, fun k l y hk hl => ?_, fun k => ?_, hconn⟩,
    fun {y} hy => ?_, fun {y} hy hy' => ?_, ?_⟩, ?_, fun k => ⟨.inl k, c k, hc k, hcs k, hcl k, rfl,
      fun _ => rfl, fun h0 => ?_⟩, fun k x hx hxk => ?_⟩
  · exact (X.left.isOpen_image_of_subset_source (h'.toIsProductSystem.isOpen.inter (isOpen_lt
      X.isNeckTime_left.contMDiff.continuous continuous_const)) fun x hx => hl hx.2).union
        (X.right.isOpen_image_of_subset_source (h''.toIsProductSystem.isOpen.inter (isOpen_lt
          X.isNeckTime_right.contMDiff.continuous continuous_const)) fun x hx => hl' hx.2)
  · exact (le_total (X.time y) 0).elim
      (mem_or_exists_mem hp exists_mem_halfIndex hΩ h'.toIsProductSystem.mem_or_exists_mem
        (h'.exists_mem hX.isEndTime_left))
      fun hy => mem_or_exists_mem (X := X.swap) hp'
        (fun i => e.surjective.exists.1 (exists_mem_halfIndex i)) hΩ'
          h''.toIsProductSystem.mem_or_exists_mem (h''.exists_mem hX.isEndTime_right)
            (neg_nonpos.2 hy)
  · exact (le_total (X.time y) 0).elim (fun hy => eq_of_mem hp
      (fun _ _ _ hk hl => eq_of_mem_halfIndex hi hk hl) h'.toIsProductSystem.eq_of_mem hy hk hl)
      fun hy => eq_of_mem (X := X.swap) hp'
        (fun _ _ _ hk hl => e.injective (eq_of_mem_halfIndex hi' hk hl))
          h''.toIsProductSystem.eq_of_mem (neg_nonpos.2 hy) hk hl
  · obtain ⟨O, hO, h1⟩ := (hp k).exists_isOpen h'.toIsProductSystem.exists_inter_eq fun x => hΩ
    obtain ⟨O', hO', h2⟩ := (hp' k).exists_isOpen h''.toIsProductSystem.exists_inter_eq fun x => hΩ'
    obtain ⟨U, U', hU, hU', h3⟩ := hsign k
    refine ⟨U ∩ O ∪ U' ∩ O', (hU.inter hO).union (hU'.inter hO'), ?_⟩
    ext y
    refine and_congr_right fun hy => ?_
    obtain ⟨h4, h5⟩ := h3 y hy
    refine Iff.trans ?_ (or_congr (and_congr_left' h4) (and_congr_left' h5))
    rcases lt_trichotomy (X.time y) 0 with h | h | h
    · simpa [h, h.not_gt] using h1 y hy h
    · simpa [h] using fun h6 => hΩ0 h6 h
    · simpa [h, h.not_gt] using h2 y hy (neg_neg_of_pos h)
  · obtain ⟨x, hx, rfl, hxy⟩ | ⟨x, hx, rfl, hxy⟩ := hout hy
    · exact (hG x (by linarith)).trans (h'.eq_one (hy.trans_eq hxy.symm))
    · exact (hG' x (by linarith)).trans (h''.eq_one (hy.trans_eq hxy.symm))
  · obtain ⟨x, hx, rfl, hxy⟩ | ⟨x, hx, rfl, hxy⟩ := hout hy
    · exact (hΩ hx).2 (h'.mem (hy.trans_eq hxy.symm) (hxy.trans_lt hy'))
    · exact (hΩ' hx).2 (h''.mem (hy.trans_eq hxy.symm) (hxy.trans_lt hy'))
  · refine Sum.rec (fun k => ?_) fun k => ?_
    · obtain ⟨i, b, h1, h2, h3⟩ := h'.exists_other_end y ha fun _ => Sum.inl_ne_inr (b := k)
      obtain ⟨h4, h5⟩ := exists_outer (hW.apply_left k)
        (fun x hx => hl (by linarith [hs h1 (h2.superset hx)])) h3
      rw [← show P' i = (W'.endAt (.inr k)).map.target from h2] at h4
      exact ⟨.inr (.inl ⟨i, h1⟩), b, h4.trans (sep_target W (.inl k)).symm,
        fun x hx => h5 x (h4.subset hx)⟩
    · obtain ⟨i, b, h1, h2, h3⟩ := h''.exists_other_end y ha' fun _ => Sum.inl_ne_inr (b := k)
      obtain ⟨h4, h5⟩ := exists_outer (X := X.swap) (hW.apply_right k)
        (fun x hx => hl' (by linarith [hs' h1 (h2.superset hx)])) h3
      rw [← show P'' i = (W''.endAt (.inr k)).map.target from h2] at h4
      exact ⟨.inr (.inr ⟨i, h1⟩), b, h4.trans (sep_target W (.inr k)).symm,
        fun x hx => h5 x (h4.subset hx)⟩
  · intro Q Q' Q'' hQ hQ' hq hq'
    refine ⟨?_, fun k A B y hA hB hy hAB => ?_⟩
    · rintro A _ hA (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · exact hQ.eq_zero hX.isIdentification_left hq hA hx.1 (le_of_lt hx.2)
      · exact hQ'.eq_zero hX.isIdentification_right hq' hA hx.1 (le_of_lt hx.2)
    · exact (le_total (X.time y) 0).elim
        (fun h => (hp k).eq_of_slice hX.isIdentification_left hQ hq
          (fun _ _ _ => h'.eq_of_time_eq hX.isEndTime_left) hA hB hy h hAB)
        fun h => (hp' k).eq_of_slice hX.isIdentification_right hQ' hq'
          (fun _ _ _ => h''.eq_of_time_eq hX.isEndTime_right) hA hB hy (neg_nonpos.2 h) hAB
  · obtain ⟨u, hu0, hu⟩ := exists_between (lt_min h0 two_pos)
    obtain ⟨hu1, hu2⟩ := lt_min_iff.1 hu
    have hu' : 0 < 1 * u := by rwa [one_mul]
    have h1 : W'.time ((W'.endAt (.inl k)).map (u, y k)) = u :=
      (W'.time_map (.inl k) (p := (u, y k)) hu').trans (one_mul u)
    have h2 : s ((W'.endAt (.inl k)).map (u, y k)) < r :=
      ((hX.isEndTime_left.apply_inl k (p := (u, y k)) hu').trans_le (lateTime_nonpos (by
        show 1 * u - 1 ≤ 2
        linarith))).trans_lt hr
    have h3 : (u, y k) ∈ ((W'.endAt (.inl k)).map.trans X.left).source :=
      ⟨((W'.endAt (.inl k)).mem_source_map _).2 hu', hl h2⟩
    exact ⟨_, (hΩ h2).2 (h'.mem (h1.symm ▸ hu0) (h1.symm ▸ hu1)),
      (hcl k).apply_eq h3 ▸ (c k).map_source ((hcl k).mem_source h3)⟩
  · obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 ((hp k).1 _ hxk (by
      linarith [X.isNeckHalf_left.apply_eq x (by linarith)]))
    obtain ⟨b, hb⟩ := (hp k).2 i hi
    exact ⟨i, (hb x hx).1.1 hxk⟩

end LongNeck

end FurtherProofs.InstantonKnot
