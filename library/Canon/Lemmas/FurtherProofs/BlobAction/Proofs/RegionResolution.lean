import Canon.Lemmas.FurtherProofs.BlobAction.DiffuseMeasures
import Canon.Lemmas.FurtherProofs.BlobAction.Proofs.Boxes
import Canon.Lemmas.FurtherProofs.BlobAction.Proofs.EnlargedRegions
import Canon.Lemmas.FurtherProofs.BlobAction.SmallParts
import Canon.Lemmas.FurtherProofs.PLTopology.PartFibres
import Canon.Lemmas.Topology.MeagreReal

/-!
# Functors on regions are determined by small regions

Let `L` be a functor on the regions of a manifold that does not change when regions are squeezed at
boxes.  Then the value of `L` at each region is the homotopy colimit of the values at small regions.

The proof is by induction on the degree.  The blobs of a region are cubes.  If a box `B` among the
blobs is long in the direction of a coordinate, then one compares the region with the union of two
kinds of smaller ones: the part above a level, and the parts that contain no more of `B` than the
part below a higher level.  The union of the latter with a small region is again such a part, up to
a small region outside `B`.

## Main definitions

* `FurtherProofs.BlobAction.HasBoxSqueezes L`: the values of `L` do not change under squeezes.

## Main results

* `FurtherProofs.BlobAction.contractsBelow_smallRegions`
-/

open Set Filter Topology PLBlob PLTopology MeasureTheory BoxIntegral
open scoped ENNReal

noncomputable section

namespace FurtherProofs.BlobAction

universe u w

variable {K : Type u} [CommRing K] {n k : ℕ} {S : SystemOfFields n} {X : Manifold (k + 1)}

/-- A generic level that a small set does not meet. -/
theorem exists_level {T : Blob X} {f : T.ball → ℝ} (hf : Continuous f) {Z : Set X} (hZ : IsClosed Z)
    {a b : ℝ} {N : Set ℝ} (hN : IsMeagre N)
    (h : volume (f '' (T.map ⁻¹' Z)) < ENNReal.ofReal (b - a)) :
    ∃ t ∈ Ioo a b, t ∉ N ∧ ∀ y, T.map y ∈ Z → f y ≠ t := by
  have hcl : IsClosed (f '' (T.map ⁻¹' Z)) :=
    ((hZ.preimage T.isPart_map.isPL.continuous).isCompact.image hf).isClosed
  obtain ⟨t, ⟨ht, htZ⟩, htN⟩ := not_subset.1 fun h' =>
    hcl.not_isMeagre_Ioo_sdiff (h.trans_eq Real.volume_Ioo.symm) (hN.mono h')
  exact ⟨t, ht, htN, fun y hy hyt => htZ ⟨y, hy, hyt⟩⟩

variable (L : Coefficients.{u, 0, w} K (Region S X))

/-- Regions can be squeezed at each of their blobs that is a box. -/
def HasBoxSqueezes : Prop :=
  ∀ (v : Region S X) (B : Blob X) (I : Box (Fin (k + 1)))
    (h : (Polytope.ofBox I).carrier ⊆ cube (k + 1)), B.sub h ∈ v.blobs →
      ∀ (i : Fin (k + 1)) (l u : ℝ), I.lower i ≤ l → l < u →
        2 * (u - I.lower i) ≤ I.upper i - I.lower i →
          ∃ β ∈ Ioo l u, HasSqueeze L v (B.sub h) (fun y => (B.subHomeo h y).1 i) β
            (β + (β - I.lower i))

variable {L}

/-- **A region with a long box.**  Let a blob of the region `v` be a box, and let `v` have a squeeze
in the direction of a coordinate.  If all regions in `v` that contain less of this box are homotopy
colimits of small regions in degrees `≤ m + 1`, then so is `v`. -/
theorem contractsBelow_of_hasSqueeze {m : ℕ}
    (ih : ∀ μ : OuterMeasure X, IsDiffuse μ →
      ∀ v, ContractsBelow (L.resolution (smallRegions μ)) v m)
    {μ : OuterMeasure X} (hμ : IsDiffuse μ) {v : Region S X} {B : Blob X} {I : Box (Fin (k + 1))}
    {h : (Polytope.ofBox I).carrier ⊆ cube (k + 1)} (hB : B.sub h ∈ v.blobs) {i : Fin (k + 1)}
    {β γ θ : ℝ} (hβ : I.lower i < β) (hβγ : β < γ) (hγθ : γ < θ) (hθ : θ < I.upper i)
    (hsq : HasSqueeze L v (B.sub h) (fun y => (B.subHomeo h y).1 i) β γ)
    (h₁ : ∀ v' : Region S X, (∀ c ∈ v'.blobs, IsBoxIn B (slab I i ((hβγ.trans hγθ).trans hθ)) c ∨
      c ∈ v.blobs ∧ c ≠ B.sub h) → ContractsBelow (L.resolution (smallRegions μ)) v' (m + 1))
    (h₂ : ∀ (l u : ℝ) (hlu : l < u), I.lower i ≤ l → u ≤ θ → ∀ (v' : Region S X) (Z : Set X),
      μ Z ≤ 1 / 2 → (∀ c ∈ v'.blobs, IsBoxIn B (slab I i hlu) c ∨ range c.map ⊆ Z) →
        ContractsBelow (L.resolution (smallRegions μ)) v' (m + 1)) :
    ContractsBelow (L.resolution (smallRegions μ)) v (m + 1) := by
  classical
  set T := B.sub h
  set f : T.ball → ℝ := fun y => (B.subHomeo h y).1 i
  obtain ⟨N, sq, hN, H⟩ := hsq
  have hfI : ∀ y, I.lower i ≤ f y ∧ f y ≤ I.upper i := fun y =>
    ⟨(B.subHomeo h y).2.1 i, (B.subHomeo h y).2.2 i⟩
  have hlow : ∀ {t x}, I.lower i ≤ x → (x ∈ Iic t ↔ x ∈ Icc (I.lower i) t) := fun hx =>
    (and_iff_right hx).symm
  -- the levels
  let ρ : ℝ := (θ - γ) / (m + 2)
  have hm : (0 : ℝ) < m + 2 := by positivity
  have hρ : 0 < ρ := div_pos (sub_pos.2 hγθ) hm
  let τ (j : ℕ) : ℝ := θ - j * ρ
  have hτ : ∀ {j j'}, j ≤ j' → τ j' ≤ τ j := fun {j j'} h => by
    have : (j : ℝ) ≤ j' := by exact_mod_cast h
    simp only [τ]
    gcongr
  have hτγ : ∀ j ≤ m + 1, γ < τ j := fun j hj => by
    have h1 : (j : ℝ) ≤ m + 1 := by exact_mod_cast hj
    have h2 : ρ * (m + 2) = θ - γ := div_mul_cancel₀ _ hm.ne'
    simp only [τ]
    nlinarith
  have hτθ : ∀ j, τ j ≤ θ := fun j => sub_le_self _ (by positivity)
  -- small regions
  let ν : OuterMeasure X := OuterMeasure.map T.map (OuterMeasure.comap f volume.toOuterMeasure)
  have hν : IsDiffuse ν := isDiffuse_levels T.isPart_map.isPL.continuous
    T.isPart_map.finite_preimage (B.isPLMap_coord h i).1
  let μ' : OuterMeasure X := (2 : ℝ≥0∞) • μ + (ENNReal.ofReal ρ)⁻¹ • ν
  have hρ' : ENNReal.ofReal ρ ≠ 0 := (ENNReal.ofReal_pos.2 hρ).ne'
  have hμ' : IsDiffuse μ' := (hμ.smul (by simp)).add (hν.smul (ENNReal.inv_ne_top.2 hρ'))
  have hw : ∀ w ∈ smallRegions (S := S) μ', μ w.space ≤ 1 / 2 ∧ ν w.space < ENNReal.ofReal ρ :=
    fun w hw => by
      have hw : 2 * μ w.space + (ENNReal.ofReal ρ)⁻¹ * ν w.space < 1 := hw
      constructor
      · rw [ENNReal.le_div_iff_mul_le (by simp) (by simp), mul_comm]
        exact le_self_add.trans hw.le
      · have := le_add_self.trans_lt hw
        rwa [mul_comm, ← div_eq_mul_inv, ENNReal.div_lt_iff (.inl hρ') (.inl ENNReal.ofReal_ne_top),
          one_mul] at this
  have hS : smallRegions (S := S) μ' ⊆ smallRegions μ := fun w h =>
    (hw w h).1.trans_lt (by simp)
  -- the region itself
  obtain ⟨t₁, ht₁, ht₁N⟩ := (hN v.field).exists_mem_Ioo (lt_add_one (I.upper i))
  replace ht₁ : I.upper i < t₁ := ht₁.1
  have hTT : T.IsPreimage f (Iic t₁) T := ⟨id, ⟨isPL_id, Function.injective_id, by
    rw [range_id]
    exact (eq_univ_of_forall fun y => (hfI y).2.trans ht₁.le).symm⟩, isPart_id _, rfl⟩
  have hvT : v.IsFilledBelow T f t₁ := ⟨T, hB, hTT, fun c hc hcT hcT' =>
    absurd (v.isAntichain.eq hc hB hcT) hcT'⟩
  obtain ⟨⟨hv₁, hv₁L⟩, hv₁b, -⟩ := H v le_rfl t₁ ht₁N (hγθ.trans (hθ.trans ht₁)) hvT
  -- the pairs of regions
  let E (j : ℕ) : Set (Region S X × Region S X) := {p | ∃ t ∈ Ioo (τ (min j (m + 1))) θ, ∃ e,
    p = (e, sq t e) ∧ t ∉ N e.field ∧ e ≤ v ∧ e.IsFilledBelow T f t ∧
      ∃ w ∈ smallRegions (S := S) μ', ∀ c ∈ e.blobs, T.IsPreimage f (Iic t) c ∨ c ∈ w.blobs}
  refine contractsBelow_succ hS (fun q _ _ => ih μ' hμ' q) (V₁ := sq t₁ v)
    (B := {p | ContractsBelow (L.resolution (smallRegions μ)) p.2 (m + 1) ∧
      ∃ h : p.2 ≤ p.1, ∀ n, Function.Bijective (L.res n h)}) (fun p hp => hp)
      ⟨h₁ _ fun c hc => ?_, hv₁, hv₁L⟩ (E := E) ?_ ?_ ?_
  · refine (hv₁b c hc).imp (fun h' => isBoxIn_slab B h _ hβ.le le_rfl (fun x _ hx => ?_) h')
      fun h' => ⟨h'.1, ?_⟩
    · exact ⟨fun h => ⟨h.1, hx⟩, fun h => ⟨h.1, hx.trans ht₁.le⟩⟩
    · rintro rfl
      exact h'.2 hTT
  · rintro j j' hj p ⟨t, ht, h'⟩
    exact ⟨t, ⟨(hτ (min_le_min_right _ hj)).trans_lt ht.1, ht.2⟩, h'⟩
  · rintro j _ ⟨t, ht, e, rfl, htN, hev, heT, w, hwS, hew⟩
    have htγ : γ < t := (hτγ _ (min_le_right _ _)).trans ht.1
    obtain ⟨⟨hse, hseL⟩, hsb, hmono⟩ := H e hev t htN htγ heT
    refine ⟨⟨h₂ β t (hβγ.trans htγ) hβ.le ht.2.le _ _ (hw w hwS).1 fun c hc => ?_, hse, hseL⟩,
      ⟨hev, hmono v hev le_rfl t₁ ht₁N (ht.2.trans (hθ.trans ht₁)) hvT⟩,
      h₂ (I.lower i) t (hβ.trans (hβγ.trans htγ)) le_rfl ht.2.le _ _ (hw w hwS).1 fun c hc => ?_⟩
    · refine (hsb c hc).imp (isBoxIn_slab B h _ hβ.le (ht.2.trans hθ).le fun x _ _ => Iff.rfl)
        fun h' => ?_
      exact Region.range_subset_space ((hew c h'.1).resolve_left h'.2)
    · exact (hew c hc).imp (isBoxIn_slab B h _ le_rfl (ht.2.trans hθ).le fun x hx _ => hlow hx)
        Region.range_subset_space
  · intro q hq hqv j hj s hs hsE
    have key : ∀ p ∈ s, ∃ N' : Set ℝ, IsMeagre N' ∧ ∀ t ∉ N', I.lower i < t → t < τ j →
        (∀ y, T.map y ∈ q.space → f y ≠ t) → ∀ E, T.IsPreimage f (Iic t) E →
          ∀ e, q.IsEnlarged E e → e ≤ p.1 := by
      rintro p hp
      obtain ⟨hqp, t', ht', e', rfl, -, -, ⟨E', hE', hE'T, -⟩, -⟩ := hsE p hp
      have ht'I : t' < I.upper i := ht'.2.trans hθ
      have ht'l : I.lower i < t' :=
        hβ.trans (hβγ.trans ((hτγ _ (min_le_right _ _)).trans ht'.1))
      obtain ⟨h', rfl⟩ := isBoxIn_slab B h ht'l le_rfl ht'I.le (fun x hx _ => hlow hx) hE'T
      obtain ⟨N', hN', key⟩ := Region.exists_isMeagre_isEnlarged hqp hE' (B.isPLMap_coord h' i)
      refine ⟨N', hN', fun t ht htl htτ htq E hE e he => ?_⟩
      have htt' : t < t' := htτ.trans_le ((hτ (min_le_left _ _)).trans ht'.1.le)
      have ht'' : t < I.upper i := htt'.trans ht'I
      obtain ⟨h'', rfl⟩ := isBoxIn_slab B h htl le_rfl ht''.le (fun x hx _ => hlow hx) hE
      refine (key t ht (mem_range_coord B h' ?_ ?_) (fun y hy => ?_) _
        (B.isPreimage_sub (g := fun x => x i) h'' h' ?_)).2 e he
      · exact (Function.update_self i (I.lower i) I.lower).trans_le htl.le
      · exact htt'.le.trans_eq (Function.update_self i t' I.upper).symm
      · obtain ⟨y', hy', hyy⟩ := B.exists_map_sub_eq h' h (slab_subset ht'l le_rfl ht'I.le) y
        exact hyy ▸ htq y' (hy' ▸ hy)
      · refine (Icc_slab I i htl le_rfl ht''.le).trans (.trans ?_
          (congrArg (· ∩ _) (Icc_slab I i ht'l le_rfl ht'I.le)).symm)
        ext x
        exact ⟨fun hx => ⟨⟨hx.1, hx.2.1, hx.2.2.trans htt'.le⟩, hx.2.2⟩,
          fun hx => ⟨hx.1.1, hx.1.2.1, hx.2⟩⟩
    choose! N' hN' key using key
    obtain ⟨N'', hN'', h''⟩ := Region.exists_isMeagre_isEnlarged hqv hB (B.isPLMap_coord h i)
    have hjm : min (j + 1) (m + 1) = j + 1 := min_eq_left (Nat.succ_le_succ hj)
    obtain ⟨t, ht, htN, htq⟩ := exists_level (T := T) (B.isPLMap_coord h i).1 q.isClosed_space
      (a := τ (j + 1)) (b := τ j)
      (((hN q.field).union hN'').union (isMeagre_biUnion hs.countable hN')) (by
        have : τ j - τ (j + 1) = ρ := by
          simp only [τ]
          push_cast
          ring
        rw [this]
        exact (hw q hq).2)
    simp only [mem_union, not_or, mem_iUnion, not_exists] at htN
    have htγ : γ < t := (hτγ _ (Nat.succ_le_succ hj)).trans ht.1
    have htI : I.lower i < t := hβ.trans (hβγ.trans htγ)
    have htθ : t < θ := ht.2.trans_le (hτθ j)
    have hE := isPreimage_slab B h htI le_rfl (htθ.trans hθ).le (J := Iic t) fun x hx _ => hlow hx
    obtain ⟨⟨e, heq, hqe, he⟩, hev⟩ :=
      h'' t htN.1.2 (mem_range_coord B h htI.le (htθ.trans hθ).le) htq _ hE
    have htN' : t ∉ N e.field := heq.2 ▸ htN.1.1
    refine ⟨(e, sq t e), ⟨t, ⟨hjm.symm ▸ ht.1, htθ⟩, e, rfl, htN', hev e heq, he, q, hq,
      fun c hc => ?_⟩, hqe, fun p hp => ?_⟩
    · rw [heq.1] at hc
      refine (Finset.mem_insert.1 hc).imp (fun h => ?_) fun h => (Finset.mem_filter.1 h).1
      rw [h]
      exact hE
    · have hep := key p hp t (htN.2 p hp) htI ht.2 htq _ hE e heq
      obtain ⟨-, t', ht', e', rfl, ht'N, he'v, he'T, -⟩ := hsE p hp
      refine ⟨hep, (H e (hev e heq) t htN' htγ he).2.2 e' hep he'v t' ht'N ?_ he'T⟩
      exact ht.2.trans_le ((hτ (min_le_left _ _)).trans ht'.1.le)

/-- Regions that consist of small boxes and small parts are small. -/
theorem mem_smallRegions_of_boxes {μ : OuterMeasure X} {κ : Finset (Blob X)} {δ : ℝ} {ε : ℝ≥0∞}
    (hε : κ.card * ε < 1 / 2) (hsmall : ∀ B ∈ κ, ∀ I c, IsBoxIn B I c →
      (∀ i, I.upper i - I.lower i ≤ δ) → μ (range c.map) ≤ ε) {v : Region S X}
    {I : Blob X → Box (Fin (k + 1))} {Z : Set X} (hZ : μ Z ≤ 1 / 2)
    (hv : ∀ c ∈ v.blobs, (∃ B ∈ κ, IsBoxIn B (I B) c) ∨ range c.map ⊆ Z)
    (hsm : ∀ B ∈ κ, ∀ c ∈ v.blobs, IsBoxIn B (I B) c → ∀ i, (I B).upper i - (I B).lower i ≤ δ) :
    v ∈ smallRegions μ := by
  let R (B : Blob X) : Set X := ⋃ c ∈ {c | c ∈ v.blobs ∧ IsBoxIn B (I B) c}, range c.map
  have hR : ∀ B ∈ κ, μ (R B) ≤ ε := fun B hB => by
    by_cases h : ∃ c ∈ v.blobs, IsBoxIn B (I B) c
    · obtain ⟨c, hc, hcB⟩ := h
      refine (measure_mono (iUnion₂_subset fun c' hc' => ?_)).trans
        (hsmall B hB _ c hcB (hsm B hB c hc hcB))
      obtain ⟨h, rfl⟩ := hcB
      obtain ⟨-, h', rfl⟩ := hc'
      exact subset_rfl
    · refine (measure_mono (t := ∅) (iUnion₂_subset fun c hc => absurd ⟨c, hc⟩ h)).trans ?_
      simp
  refine (measure_mono (t := Z ∪ ⋃ B ∈ κ, R B) (iUnion₂_subset fun c hc => ?_)).trans_lt
    ((measure_union_le _ _).trans_lt ?_)
  · refine (hv c hc).elim (fun ⟨B, hB, h⟩ => subset_union_of_subset_right ?_ _)
      (subset_union_of_subset_left · _)
    exact (subset_biUnion_of_mem (u := fun c : Blob X => range c.map)
      (show c ∈ {c | c ∈ v.blobs ∧ IsBoxIn B (I B) c} from ⟨hc, h⟩)).trans
        (subset_biUnion_of_mem (u := R) hB)
  · calc μ Z + μ (⋃ B ∈ κ, R B) ≤ 1 / 2 + κ.card * ε :=
          add_le_add hZ ((measure_biUnion_finset_le κ R).trans
            ((Finset.sum_le_card_nsmul κ _ ε hR).trans_eq (nsmul_eq_mul _ _)))
      _ < 1 / 2 + 1 / 2 := ENNReal.add_lt_add_left (by simp) hε
      _ = 1 := ENNReal.add_halves 1

/-- **Regions that consist of boxes and small parts.**  The induction is on the total size of the
boxes. -/
theorem contractsBelow_boxes (hL : HasBoxSqueezes L) {m : ℕ}
    (ih : ∀ μ : OuterMeasure X, IsDiffuse μ →
      ∀ v, ContractsBelow (L.resolution (smallRegions μ)) v m)
    {μ : OuterMeasure X} (hμ : IsDiffuse μ) {κ : Finset (Blob X)} {δ : ℝ} (hδ : 0 < δ) {ε : ℝ≥0∞}
    (hε : κ.card * ε < 1 / 2) (hsmall : ∀ B ∈ κ, ∀ I c, IsBoxIn B I c →
      (∀ i, I.upper i - I.lower i ≤ δ) → μ (range c.map) ≤ ε) (N : ℕ) (v : Region S X)
    (I : Blob X → Box (Fin (k + 1))) (Z : Set X) (hZ : μ Z ≤ 1 / 2)
    (hv : ∀ c ∈ v.blobs, (∃ B ∈ κ, IsBoxIn B (I B) c) ∨ range c.map ⊆ Z)
    (hN : ∑ B ∈ κ, ∑ i, ((I B).upper i - (I B).lower i) ≤ N * (δ / 4)) :
    ContractsBelow (L.resolution (smallRegions μ)) v (m + 1) := by
  classical
  induction N generalizing v I Z with
  | zero =>
    refine contractsBelow_of_mem L (mem_smallRegions_of_boxes hε hsmall hZ hv
      fun B hB _ _ _ i => ?_) _
    refine absurd hN (not_le.2 ?_)
    rw [Nat.cast_zero, zero_mul]
    exact Finset.sum_pos (fun B _ => Finset.sum_pos (fun i _ => sub_pos.2 ((I B).lower_lt_upper i))
      ⟨i, Finset.mem_univ i⟩) ⟨B, hB⟩
  | succ N ihN =>
    by_cases hsm : ∀ B ∈ κ, ∀ c ∈ v.blobs, IsBoxIn B (I B) c →
        ∀ i, (I B).upper i - (I B).lower i ≤ δ
    · exact contractsBelow_of_mem L (mem_smallRegions_of_boxes hε hsmall hZ hv hsm) _
    push Not at hsm
    obtain ⟨B, hB, _, hc, ⟨h, rfl⟩, i, hi⟩ := hsm
    set a := (I B).lower i
    set s := (I B).upper i - a with hs
    obtain ⟨β, hβ, hsq⟩ := hL v B (I B) h hc i (a + s / 4) (a + s / 3) (by linarith) (by linarith)
      (by linarith)
    have key : ∀ (l u : ℝ) (hlu : l < u), u - l ≤ s - δ / 4 → ∀ (v' : Region S X) (Z : Set X),
        μ Z ≤ 1 / 2 → (∀ c ∈ v'.blobs, IsBoxIn B (slab (I B) i hlu) c ∨
          (∃ B' ∈ κ, B' ≠ B ∧ IsBoxIn B' (I B') c) ∨ range c.map ⊆ Z) →
            ContractsBelow (L.resolution (smallRegions μ)) v' (m + 1) := by
      intro l u hlu hsl v' Z hZ hv'
      refine ihN v' (Function.update I B (slab (I B) i hlu)) Z hZ (fun c hc => ?_) ?_
      · obtain h | ⟨B', hB', hne, h⟩ | h := hv' c hc
        · exact .inl ⟨B, hB, by rwa [Function.update_self]⟩
        · exact .inl ⟨B', hB', by rwa [Function.update_of_ne hne]⟩
        · exact .inr h
      · rw [← Finset.add_sum_erase _ _ hB] at hN ⊢
        have h : ∀ B' ∈ κ.erase B, ∑ j, ((Function.update I B (slab (I B) i hlu) B').upper j -
            (Function.update I B (slab (I B) i hlu) B').lower j) =
              ∑ j, ((I B').upper j - (I B').lower j) := fun B' hB' => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hB')]
        rw [Finset.sum_congr rfl h, Function.update_self, sum_slab]
        push_cast at hN
        linarith
    refine contractsBelow_of_hasSqueeze ih hμ hc (θ := a + 3 / 4 * s) ?_ ?_ ?_ ?_ hsq
      (fun v' hv' => ?_) fun l u hlu hl hu v' Z hZ hv' => ?_
    · linarith [hβ.1]
    · linarith [hβ.1]
    · linarith [hβ.2]
    · linarith
    · refine key _ _ _ (by linarith [hβ.1]) v' Z hZ fun c hc' => (hv' c hc').imp_right fun hc' => ?_
      refine (hv c hc'.1).imp_left fun ⟨B', hB', h'⟩ => ⟨B', hB', ?_, h'⟩
      rintro rfl
      obtain ⟨h', rfl⟩ := h'
      exact hc'.2 rfl
    · exact key l u hlu (by linarith) v' Z hZ fun c hc => (hv' c hc).imp_right .inr

/-- Small boxes in a blob have small measure. -/
theorem exists_box_lt {μ : OuterMeasure X} (hμ : IsDiffuse μ) {ε : ℝ≥0∞} (hε : ε ≠ 0)
    (B : Blob X) : ∃ δ > 0, ∀ I c, IsBoxIn B I c → (∀ i, I.upper i - I.lower i ≤ δ) →
      μ (range c.map) ≤ ε := by
  have : CompactSpace (cube (k + 1)) := isCompact_iff_compactSpace.1 isCompact_Icc
  obtain ⟨δ, hδ, h⟩ := hμ.exists_image_lt (f := B.map ∘ B.chart.symm)
    (B.isPart_map.isPL.continuous.comp B.chart.symm.continuous) hε
  refine ⟨δ / 2, half_pos hδ, fun I c ⟨hI, hc⟩ hIδ => ?_⟩
  rw [hc, B.range_sub hI]
  refine (measure_mono ?_).trans (h {x | x.1 ∈ (Polytope.ofBox I).carrier} fun x hx y hy => ?_)
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨B.chart y, hy, congrArg B.map (B.chart.symm_apply_apply y)⟩
  · refine ((dist_pi_le_iff (half_pos hδ).le).2 fun i => ?_).trans_lt (half_lt_self hδ)
    refine (abs_le.2 ⟨?_, ?_⟩).trans (hIδ i)
    · linarith [hx.1 i, hy.2 i]
    · linarith [hx.2 i, hy.1 i]

/-- **Small regions.**  Let `L` be a functor on regions that does not change when regions are
squeezed at boxes.  Then its value at each region is the homotopy colimit of its values at small
ones. -/
theorem contractsBelow_smallRegions (hL : HasBoxSqueezes L) {μ : OuterMeasure X} (hμ : IsDiffuse μ)
    (v : Region S X) : ContractsBelow (L.resolution (smallRegions μ)) v ⊤ := by
  refine contractsBelow_top fun m => ?_
  induction m generalizing μ v with
  | zero => exact ⟨fun _ => 0, fun h => absurd h (lt_irrefl _), fun n hn => absurd hn (by simp)⟩
  | succ m ih =>
    obtain ⟨ε, hε, hε'⟩ : ∃ ε : ℝ≥0∞, ε ≠ 0 ∧ v.blobs.card * ε < 1 / 2 := by
      have h0 : (v.blobs.card + 1 : ℝ≥0∞) ≠ ∞ := by finiteness
      refine ⟨1 / 2 / (v.blobs.card + 1), (ENNReal.div_pos (by simp) h0).ne', ?_⟩
      rw [← mul_div_assoc, ENNReal.div_lt_iff (by simp) (.inl h0), mul_comm]
      exact (ENNReal.mul_lt_mul_iff_right (by simp) (by simp)).2
        (ENNReal.lt_add_right (by simp) one_ne_zero)
    choose δ hδ h using fun B : Blob X => exists_box_lt hμ hε B
    have hsmall : ∀ᶠ x in 𝓝[>] (0 : ℝ), (∀ B ∈ v.blobs, x < δ B) ∧ x ∈ Ioi (0 : ℝ) :=
      (((eventually_all_finset v.blobs).2 fun B _ => eventually_lt_nhds (hδ B)).filter_mono
        nhdsWithin_le_nhds).and self_mem_nhdsWithin
    obtain ⟨δ₀, hδ₀', hδ₀⟩ := hsmall.exists
    let I : Box (Fin (k + 1)) := ⟨0, 1, fun _ => one_pos⟩
    obtain ⟨N, hN⟩ := exists_nat_ge ((∑ B ∈ v.blobs, ∑ i, (I.upper i - I.lower i)) / (δ₀ / 4))
    rw [Nat.cast_add, Nat.cast_one]
    exact contractsBelow_boxes hL (fun μ hμ v => ih hμ v) hμ hδ₀ hε'
      (fun B hB J c hc hJ => h B J c hc fun i => (hJ i).trans (hδ₀' B hB).le) N v (fun _ => I) ∅
        (by simp) (fun c hc => .inl ⟨c, hc, subset_rfl, (c.sub_eq rfl).symm⟩)
          ((div_le_iff₀ (div_pos hδ₀ (by positivity))).1 hN)

end FurtherProofs.BlobAction
