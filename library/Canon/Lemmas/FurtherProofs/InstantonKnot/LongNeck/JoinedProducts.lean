/-
Long necks of products: surfaces with joined ends, times a closed surface.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ProductConnection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ProductUnion
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.JoinedBundle
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.StretchedNeck
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.PlaneFactorUnion

/-!
# Long necks of products

Let a surface consist of two others whose ends are joined.  Bundles over the products of the two
parts with a surface `Q`, whose connections are products on the ends, make up bundles with necks of
every length over the product with `Q`.  The metrics are products with the given one of `Q`.

## Main definition

* `FurtherProofs.InstantonKnot.LongNeck.prod`: the product of a long neck with a manifold.

## Main result

* `FurtherProofs.InstantonKnot.IsJoined.exists_joinsEnds_prod`: the bundles.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {B : Type*} [TopologicalSpace B] [ChartedSpace H₁ B]
  [IsManifold I₁ ∞ B]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {B' : Type*} [TopologicalSpace B'] [ChartedSpace H₂ B']
  [IsManifold I₂ ∞ B']
  {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] {H₀ : Type*} [TopologicalSpace H₀]
  {I₀ : ModelWithCorners ℝ E₀ H₀} {Q : Type*} [TopologicalSpace Q] [ChartedSpace H₀ Q]
  [IsManifold I₀ ∞ Q]

section Neck

variable {m n : ℕ} {T : MetricFrame I S n} {T₁ : MetricFrame I₁ B n} {T₂ : MetricFrame I₂ B' n}
  {T₀ : MetricFrame I₀ Q m} {U : MetricFrame (I.prod I₀) (S × Q) (n + m)}
  {U₁ : MetricFrame (I₁.prod I₀) (B × Q) (n + m)} {U₂ : MetricFrame (I₂.prod I₀) (B' × Q) (n + m)}
  (hU : U.frame = (T.prod T₀).frame) (hU₁ : U₁.frame = (T₁.prod T₀).frame)
  (hU₂ : U₂.frame = (T₂.prod T₀).frame) {σ : S → ℝ} {s : B → ℝ} {s' : B' → ℝ} {r : ℝ}
include hU

/-- The time on a neck, times a manifold. -/
theorem MetricFrame.IsNeckTime.prod (h : T.IsNeckTime σ) : U.IsNeckTime fun p => σ p.1 where
  contMDiff := h.contMDiff.comp contMDiff_fst
  sum_sq_frameDeriv_le p := by
    have h1 := frameDeriv_productFrame_comp_fst (p := p) T.frame T₀.frame
      (h.contMDiff.mdifferentiableAt (by simp))
    refine le_of_eq_of_le ?_ (h.sum_sq_frameDeriv_le p.1)
    rw [hU, Fin.sum_univ_add]
    simp [MetricFrame.prod, h1]

include hU₁

/-- A half of a neck, times a manifold. -/
theorem MetricFrame.IsNeckHalf.prod {j : OpenPartialHomeomorph B S} (h : T₁.IsNeckHalf T j s σ r) :
    U₁.IsNeckHalf U (j.prod (.refl Q)) (fun p => s p.1) (fun p => σ p.1) r where
  toIsIdentification := h.toIsIdentification.prod hU hU₁
  source_eq := by
    ext p
    simp [h.source_eq]
  target_eq := by
    ext p
    simp [h.target_eq]
  apply_eq p hp := h.apply_eq p.1 hp

include hU₂

/-- **The product of a long neck with a manifold.** -/
def LongNeck.prod (X : LongNeck T₁ s T₂ s' T r) :
    LongNeck U₁ (fun p => s p.1) U₂ (fun p => s' p.1) U r where
  left := X.left.prod (.refl Q)
  right := X.right.prod (.refl Q)
  time p := X.time p.1
  pos := X.pos
  isNeckTime := X.isNeckTime.prod hU
  isNeckTime_left := X.isNeckTime_left.prod hU₁
  isNeckTime_right := X.isNeckTime_right.prod hU₂
  isNeckHalf_left := X.isNeckHalf_left.prod hU hU₁
  isNeckHalf_right := X.isNeckHalf_right.prod hU hU₂

end Neck

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {K₁ : Type*} [TopologicalSpace K₁]
  {J₁ : ModelWithCorners ℝ G K₁}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {η : Type*} {T₁ : MetricFrame I₁ B 2} {T₂ : MetricFrame I₂ B' 2}
  {T₀ : MetricFrame I₀ Q 2} {T' : MetricFrame (I₁.prod I₀) (B × Q) 4}
  {T'' : MetricFrame (I₂.prod I₀) (B' × Q) 4}

section Ends

/-- The ends `Ψ k` of `B × Q` are the products of the ends `Φ k` of `B` with `Q`. -/
private structure IsProductEnds (Ψ : η → T'.End J) (Φ : η → T₁.End J₁)
    (e : ∀ k, (Ψ k).Slice ≃ (Φ k).Slice × Q) : Prop where
  sign_eq (k : η) : (Ψ k).sign = (Φ k).sign
  apply_eq (k : η) (t : ℝ) (y : (Ψ k).Slice) : 0 < (Φ k).sign * t →
    (Ψ k).map (t, y) = ((Φ k).map (t, (e k y).1), (e k y).2)

namespace IsProductEnds

variable {Ψ : η → T'.End J} {Φ : η → T₁.End J₁} {e : ∀ k, (Ψ k).Slice ≃ (Φ k).Slice × Q}
  (h : IsProductEnds Ψ Φ e)
include h

/-- The points of an end. -/
private theorem apply_symm (k : η) {t : ℝ} (ht : 0 < (Φ k).sign * t) (y : (Φ k).Slice) (q : Q) :
    (Ψ k).map (t, (e k).symm (y, q)) = ((Φ k).map (t, y), q) := by
  rw [h.apply_eq k t _ ht, (e k).apply_symm_apply]

private theorem mem_target_iff (k : η) (p : B × Q) :
    p ∈ (Ψ k).map.target ↔ p.1 ∈ (Φ k).map.target := by
  refine ⟨fun hp => ?_, fun hp => ?_⟩
  · obtain ⟨⟨t, y⟩, hz, rfl⟩ : ∃ z ∈ (Ψ k).map.source, (Ψ k).map z = p :=
      ⟨_, (Ψ k).map.map_target hp, (Ψ k).map.right_inv hp⟩
    have ht := ((Ψ k).mem_source_map _).1 hz
    rw [h.sign_eq] at ht
    rw [h.apply_eq k t y ht]
    exact (Φ k).map.map_source (((Φ k).mem_source_map _).2 ht)
  · obtain ⟨x, q⟩ := p
    obtain ⟨⟨t, y⟩, hz, rfl⟩ : ∃ z ∈ (Φ k).map.source, (Φ k).map z = x :=
      ⟨_, (Φ k).map.map_target hp, (Φ k).map.right_inv hp⟩
    have ht := ((Φ k).mem_source_map _).1 hz
    rw [← h.apply_symm k ht]
    exact (Ψ k).map.map_source (((Ψ k).mem_source_map _).2 (h.sign_eq k ▸ ht))

private theorem mem_iUnion_iff (p : B × Q) :
    p ∈ ⋃ k, (Ψ k).map.target ↔ p.1 ∈ ⋃ k, (Φ k).map.target := by
  simp only [mem_iUnion, h.mem_target_iff]

variable {s : B × Q → ℝ}

/-- The time on the ends of the product is that on the ends of the factor. -/
private theorem time_eq (hs : IsEndTime Ψ s) (x : B) (q q' : Q) : s (x, q) = s (x, q') := by
  by_cases hx : x ∈ ⋃ k, (Φ k).map.target
  · obtain ⟨k, hk⟩ := mem_iUnion.1 hx
    obtain ⟨⟨t, y⟩, hz, rfl⟩ : ∃ z ∈ (Φ k).map.source, (Φ k).map z = x :=
      ⟨_, (Φ k).map.map_target hk, (Φ k).map.right_inv hk⟩
    have ht := ((Φ k).mem_source_map _).1 hz
    have ht' (y : (Ψ k).Slice) : (t, y) ∈ (Ψ k).map.source :=
      ((Ψ k).mem_source_map _).2 (h.sign_eq k ▸ ht)
    rw [← h.apply_symm k ht, ← h.apply_symm k ht, hs.apply_map k _ (ht' _),
      hs.apply_map k _ (ht' _)]
  · rw [hs.eq_neg_one _ (mt (h.mem_iUnion_iff _).1 hx), hs.eq_neg_one _
      (mt (h.mem_iUnion_iff _).1 hx)]

private theorem isEndTime (hT' : T'.frame = (T₁.prod T₀).frame) (hs : IsEndTime Ψ s) (q : Q) :
    IsEndTime Φ fun x => s (x, q) where
  contMDiff := hs.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
  sum_sq_frameDeriv_le x := by
    refine le_trans ?_ (hs.sum_sq_frameDeriv_le (x, q))
    have h1 (i : Fin 2) : frameDeriv (T₁.prod T₀).frame (Fin.castAdd 2 i) s (x, q) =
        frameDeriv T₁.frame i (fun x => s (x, q)) x :=
      frameDeriv_productFrame_castAdd (hs.contMDiff.mdifferentiableAt (by simp)) i
    have h2 := Fin.sum_univ_add (a := 2) (b := 2) fun i =>
      frameDeriv (T₁.prod T₀).frame i s (x, q) ^ 2
    simp only [← h1, hT']
    exact (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans_eq h2.symm
  apply_map k p hp := by
    have ht := ((Φ k).mem_source_map p).1 hp
    rw [← h.apply_symm k ht, hs.apply_map k _ (((Ψ k).mem_source_map _).2 (h.sign_eq k ▸ ht)),
      h.sign_eq]
  eq_neg_one x hx := hs.eq_neg_one _ (mt (h.mem_iUnion_iff _).1 hx)

end IsProductEnds

variable {Φ : η → T₁.End J₁} {Φ' : η → T₂.End J₁} {g : ∀ k, (Φ k).Slice ≃ₜ (Φ' k).Slice}
  {a : B → S} {a' : B' → S} {c : ∀ k, ℝ × (Φ k).Slice → S} {r : ℝ} {b : ℝ → ℝ}
  {j : OpenPartialHomeomorph B S} {j' : OpenPartialHomeomorph B' S}
  {Ψ : η → T'.End J} {Ψ' : η → T''.End J} {e : ∀ k, (Ψ k).Slice ≃ (Φ k).Slice × Q}
  {e' : ∀ k, (Ψ' k).Slice ≃ (Φ' k).Slice × Q} {f : ∀ k, (Ψ k).Slice ≃ₜ (Ψ' k).Slice}

omit [IsManifold I ∞ S] in
/-- Longer necks, times a manifold. -/
private theorem isStretched_prod (hopp : AreOpposite Φ Φ' g)
    (st : IsStretched Φ Φ' g a a' c r j j' b) (h : IsProductEnds Ψ Φ e)
    (h' : IsProductEnds Ψ' Φ' e') (hf : ∀ k y, e' k (f k y) = (g k (e k y).1, (e k y).2)) :
    IsStretched Ψ Ψ' f (Prod.map a id) (Prod.map a' id)
      (fun k p => (c k (p.1, (e k p.2).1), (e k p.2).2)) r (j.prod (.refl Q)) (j'.prod (.refl Q))
        b where
  apply_left p hp := by
    obtain ⟨h1, h2⟩ := st.apply_left p.1 (mt (h.mem_iUnion_iff p).2 hp)
    exact ⟨⟨h1, mem_univ _⟩, Prod.ext h2 rfl⟩
  apply_right p hp := by
    obtain ⟨h1, h2⟩ := st.apply_right p.1 (mt (h'.mem_iUnion_iff p).2 hp)
    exact ⟨⟨h1, mem_univ _⟩, Prod.ext h2 rfl⟩
  abs_lt_one := st.abs_lt_one
  apply_map_left k t y ht := by
    obtain ⟨h1, h2⟩ := st.apply_map_left k t (e k y).1 ht
    rw [h.sign_eq, h.apply_eq k _ y (by rw [← mul_assoc, (Φ k).sign_mul_self, one_mul]; exact ht.1)]
    exact ⟨⟨h1, mem_univ _⟩, Prod.ext h2 rfl⟩
  apply_map_right k t y ht := by
    obtain ⟨h1, h2⟩ := st.apply_map_right k t (e k y).1 ht
    rw [h.sign_eq, h'.apply_eq k _ (f k y) (by
      rw [hopp.sign_eq, neg_mul, ← mul_assoc, (Φ k).sign_mul_self]; linarith [ht.2]), hf]
    exact ⟨⟨h1, mem_univ _⟩, Prod.ext h2 rfl⟩
  exists_of_mem_source p hp := by
    obtain ⟨k, t, ht, y, hy⟩ := st.exists_of_mem_source p.1 ⟨hp.1.1, hp.2.1⟩
    refine ⟨k, t, ht, (e k).symm (y, p.2), ?_⟩
    rw [h.sign_eq, h.apply_symm k (by
      rw [← mul_assoc, (Φ k).sign_mul_self]; linarith [ht.1]), ← hy]

end Ends

variable [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {κ κ' : Type*}
  {K : η → SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {Φ : η → T₁.End J₁} {Φ' : η → T₂.End J₁} {g : ∀ k, (Φ k).Slice ≃ₜ (Φ' k).Slice}
  {a : B → S} {a' : B' → S} {c : ∀ k, ℝ × (Φ k).Slice → S}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')} {s : B × Q → ℝ} {s' : B' × Q → ℝ}
  {r : ℝ}

/-- **Necks of every length on the product of two surfaces**, whose halves are products with a given
metric of the second factor. -/
theorem IsJoined.exists_joinsEnds_prod [CompleteSpace E] [FiniteDimensional ℝ E₁]
    [FiniteDimensional ℝ E₂] [FiniteDimensional ℝ E₀] [BoundarylessManifold I₁ B]
    [BoundarylessManifold I₂ B'] [BoundarylessManifold I₀ Q] [Nonempty B] [Nonempty B'] [Nonempty Q]
    (h : IsJoined I Φ Φ' g a a' c) (hΦ : ∀ k, (Φ k).sign = 1)
    (hT' : T'.frame = (T₁.prod T₀).frame) (hT'' : T''.frame = (T₂.prod T₀).frame)
    (q : ∀ k, (K k).Slice ≃ (Φ k).Slice × Q)
    (hW' : ∀ k t y, 0 < t →
      (W'.endAt (.inl k)).map (t, y) = ((Φ k).map (t, (q k y).1), (q k y).2))
    (hW'' : ∀ k t y, t < 0 →
      (W''.endAt (.inl k)).map (t, y) = ((Φ' k).map (t, g k (q k y).1), (q k y).2))
    (hs : IsEndTime (fun k => (W'.toEnd (.inl k)).toEnd) s)
    (hs' : IsEndTime (fun k => (W''.toEnd (.inl k)).toEnd) s') (hr : 0 < r) :
    ∃ (T₃ : MetricFrame I S 2) (T : MetricFrame (I.prod I₀) (S × Q) 4) (F : QuaternionBundle T)
      (X : LongNeck T' s T'' s' T r), X.JoinsEnds F W' W'' ∧ T.frame = (T₃.prod T₀).frame ∧
        (∀ k, T₃.HasNeck (Φ k).frame (c k) (2 * r + 6)) ∧
        (∀ p, (p.1 ∉ ⋃ k, (Φ k).map.target) → p ∈ X.left.source ∧ X.left p = (a p.1, p.2)) ∧
        (∀ p, (p.1 ∉ ⋃ k, (Φ' k).map.target) → p ∈ X.right.source ∧ X.right p = (a' p.1, p.2)) ∧
        (∀ k, ∀ t ∈ Ioo 0 (2 * r + 3), ∀ y, ∃ u ∈ Ioo (-1 : ℝ) 1,
          X.left ((W'.endAt (.inl k)).map (t, y)) = (c k (u, (q k y).1), (q k y).2)) ∧
        (∀ k, ∀ t ∈ Ioo 0 (2 * r + 3), ∀ y, ∃ u ∈ Ioo (-1 : ℝ) 1,
          X.right ((W''.endAt (.inl k)).map (-t, y)) = (c k (u, (q k y).1), (q k y).2)) ∧
        ∀ κ₁ κ₂, T'.HasPlaneFactor κ₁ → T''.HasPlaneFactor κ₂ → ∃ κ, T.HasPlaneFactor κ := by
  obtain ⟨q₀⟩ := ‹Nonempty Q›
  have h1 : IsProductEnds (fun k => (W'.toEnd (.inl k)).toEnd) Φ q :=
    ⟨fun k => (hΦ k).symm, fun k t y ht => hW' k t y (by rwa [hΦ, one_mul] at ht)⟩
  have h2 : IsProductEnds (fun k => (W''.toEnd (.inl k)).toEnd) Φ'
      fun k => (q k).trans ((g k).toEquiv.prodCongr (.refl Q)) :=
    ⟨fun k => by rw [h.sign_eq, hΦ]; rfl, fun k t y ht => hW'' k t y (by
      rw [h.sign_eq, hΦ] at ht
      linarith)⟩
  obtain ⟨s, rfl⟩ : ∃ s₁ : B → ℝ, s = fun p => s₁ p.1 :=
    ⟨fun x => s (x, q₀), funext fun p => h1.time_eq hs p.1 p.2 q₀⟩
  obtain ⟨s', rfl⟩ : ∃ s₁ : B' → ℝ, s' = fun p => s₁ p.1 :=
    ⟨fun x => s' (x, q₀), funext fun p => h2.time_eq hs' p.1 p.2 q₀⟩
  obtain ⟨b, hb, hb0, hb1⟩ := exists_neckPlace (ℓ := 2 * r + 6) (T := 2) (by linarith)
  obtain ⟨j, j', hj, st, X, hX, hX'⟩ := h.exists_longNeck_of_neckPlace (h1.isEndTime hT' hs q₀)
    (h2.isEndTime hT'' hs' q₀) hr hb hb0 hb1
  have hU := hj.prod (m := 2) (n := 2) hT' hT''
  have hfr : hU.union.frame = (hj.union.prod T₀).frame :=
    hj.frame_union_prod (m := 2) (n := 2) hT' hT''
  have st' := isStretched_prod (f := fun k => .refl (K k).Slice) h.toAreOpposite st h1 h2
    fun _ _ => rfl
  have hopp : AreOpposite (n := 3) (fun k => (W'.toEnd (.inl k)).toEnd)
      (fun k => (W''.toEnd (.inl k)).toEnd) fun k => .refl (K k).Slice :=
    ⟨W'.isEndSystem.disjoint.comp_of_injective Sum.inl_injective,
      W''.isEndSystem.disjoint.comp_of_injective Sum.inl_injective, fun _ => rfl,
      fun k => (K k).bundle.toMetricBundle.isIdentification_refl.toIsIdentification⟩
  have hF : F'.toMetricBundle.IsIdentification F''.toMetricBundle
      ((j.prod (.refl Q)).trans (j'.prod (.refl Q)).symm) :=
    st'.isIdentification hopp (B := fun k => (K k).bundle.toMetricBundle)
      (B' := fun k => (K k).bundle.toMetricBundle)
      (fun k => (W'.endAt (.inl k)).isIdentification)
      (fun k => (W''.endAt (.inl k)).isIdentification)
      fun k => (K k).bundle.toMetricBundle.isIdentification_refl
  refine ⟨hj.union, hU.union, F'.union hU F'' hF, X.prod (n := 2) (m := 2) hfr hT' hT'',
    ⟨?_, ?_, hs, hs', fun k t y ht => ?_⟩, hfr, fun k => h.hasNeck hr hb hb0 hb1 st
      hj.isIdentification_left hj.isIdentification_right (hΦ k), fun p hp => ?_, fun p hp => ?_,
      fun k t ht y => ⟨b t, abs_lt.1 (st.abs_lt_one t ⟨ht.1, by linarith [ht.2]⟩), ?_⟩,
      fun k t ht y => ⟨b (2 * r + 6 - t), abs_lt.1 (st.abs_lt_one _
        ⟨by linarith [ht.2], by linarith [ht.1]⟩), ?_⟩,
      fun κ₁ κ₂ hκ₁ hκ₂ => ⟨_, hκ₁.union hκ₂ hU⟩⟩
  · show MetricBundle.IsIdentification _ _ (X.left.prod (.refl Q))
    rw [hX]
    exact MetricBundle.isIdentification_union_left hU hF
  · show MetricBundle.IsIdentification _ _ (X.right.prod (.refl Q))
    rw [hX']
    exact MetricBundle.isIdentification_union_right hU hF
  · show X.left.prod (.refl Q) _ = X.right.prod (.refl Q) _
    have h3 := (st'.apply_map_left k t y ⟨by linarith [ht.1], ht.2⟩).2
    have h4 := (st'.apply_map_right k t y ⟨ht.1, by linarith [ht.2]⟩).2
    have h5 : (W'.toEnd (.inl k)).toEnd.sign = 1 := rfl
    simp only [h5, one_mul] at h3 h4
    rw [hX, hX']
    exact h3.trans h4.symm
  · show p ∈ (X.left.prod (.refl Q)).source ∧ X.left.prod (.refl Q) p = _
    rw [hX]
    exact st'.apply_left p (mt (h1.mem_iUnion_iff p).1 hp)
  · show p ∈ (X.right.prod (.refl Q)).source ∧ X.right.prod (.refl Q) p = _
    rw [hX']
    exact st'.apply_right p (mt (h2.mem_iUnion_iff p).1 hp)
  · show X.left.prod (.refl Q) _ = _
    have h3 := (st'.apply_map_left k t y ht).2
    have h5 : (W'.toEnd (.inl k)).toEnd.sign = 1 := rfl
    simp only [h5, one_mul] at h3
    rw [hX]
    exact h3
  · show X.right.prod (.refl Q) _ = _
    have h3 := (st'.apply_map_right k (2 * r + 6 - t) y ⟨by linarith [ht.2], by linarith [ht.1]⟩).2
    have h5 : (W'.toEnd (.inl k)).toEnd.sign = 1 := rfl
    simp only [h5, one_mul, sub_sub_cancel_left] at h3
    rw [hX']
    exact h3

end FurtherProofs.InstantonKnot
