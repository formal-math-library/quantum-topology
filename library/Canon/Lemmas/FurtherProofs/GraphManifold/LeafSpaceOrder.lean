/-
The leaves of the universal cover of a foliation form a leaf order.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.LeafSeparation

/-!
# The order of the leaves of the universal cover

Let `F` be a co-oriented foliation of codimension one of a three-manifold, such that no path that
crosses the leaves upwards is homotopic to a path in a leaf.  Then the upward paths order the leaves
of the universal cover, and the order is that of an oriented simply connected one-manifold.

## Main results

* `LeafSpace.exists_isLeafOrder`: the order of the leaves.
-/

open Set Filter Topology Topology.Pseudogroup
open scoped unitInterval

noncomputable section

namespace FurtherProofs.GraphManifold

universe u

variable {Y : Type u} [TopologicalSpace Y] {F : CodimensionFoliation 3 1 Y}
  {S : Set (HeightChart Y)} {x : Y}

namespace LeafSpace

open UniversalCover

/-- No upward path returns to the leaf in which it begins. -/
theorem not_isBelow_self
    (hN : ∀ {a b : Y} (t d : Path a b), IsUpPath S t → IsLeafMap F d → ¬ t.Homotopic d)
    (l : LeafSpace F x) : ¬ IsBelow S l l := by
  rintro ⟨y, z, g, t, ht, rfl, e⟩
  obtain ⟨δ, hδ, h⟩ := mk_eq_mk_iff.1 e
  refine hN t δ ht hδ (Path.Homotopic.Quotient.eq.1 ?_)
  simpa [← Path.Homotopic.Quotient.trans_assoc] using congrArg g.symm.trans h

section

variable [PathConnectedSpace Y] [LocallyPathConnectedSpace Y] [PartialOrder (LeafSpace F x)]

/-- Near every leaf there are larger and smaller ones. -/
theorem frequently_lt_mk (hS : IsCoorientation F S) (hY : SemilocallySimplyConnected Y)
    (hlt : ∀ l m : LeafSpace F x, l < m ↔ IsBelow S l m) (z : UniversalCover Y x) :
    (∃ᶠ w in 𝓝 z, mk F z.2 < mk F w.2) ∧ ∃ᶠ w in 𝓝 z, mk F w.2 < mk F z.2 := by
  obtain ⟨B, f, hB, ⟨v, rfl⟩, hf, h⟩ := exists_strictMono_box hS hY hlt z
  have hc : Tendsto (fun r => B (v.1, r)) (𝓝 v.2) (𝓝 (B v)) :=
    (hB.continuous.comp (by fun_prop : Continuous fun r : ℝ => (v.1, r))).tendsto' _ _ rfl
  have h₁ : ∀ r ∈ Ioi v.2, mk F (B v).2 < mk F (B (v.1, r)).2 := fun r hr => by
    rw [h, h]
    exact hf hr
  have h₂ : ∀ r ∈ Iio v.2, mk F (B (v.1, r)).2 < mk F (B v).2 := fun r hr => by
    rw [h, h]
    exact hf hr
  exact ⟨(hc.mono_left nhdsWithin_le_nhds).frequently
    (eventually_mem_nhdsWithin.mono h₁).frequently, (hc.mono_left nhdsWithin_le_nhds).frequently
    (eventually_mem_nhdsWithin.mono h₂).frequently⟩

/-- An upward path between two leaves of the universal cover. -/
theorem exists_strictMono_of_lt (hY : SemilocallySimplyConnected Y)
    (hlt : ∀ l m : LeafSpace F x, l < m ↔ IsBelow S l m) {a b : LeafSpace F x} (h : a < b) :
    ∃ c : C(I, UniversalCover Y x), mk F (c 0).2 = a ∧ mk F (c 1).2 = b ∧
      StrictMono fun t => mk F (c t).2 := by
  obtain ⟨y, y', g, t, ht, rfl, rfl⟩ := (hlt _ _).1 h
  obtain ⟨c, hc⟩ := exists_lift hY (z := ⟨y, g⟩) (w := ⟨y', g.trans (.mk t)⟩) (t := t) rfl
  refine ⟨c.toContinuousMap, congrArg (fun z => mk F z.2) c.source,
    congrArg (fun z => mk F z.2) c.target,
    fun r s h => (hlt _ _).2 (isBelow_of_lt hY (c := c) ?_ h)⟩
  simpa only [hc] using isUpPath_iff.1 ht

/-- Every leaf of the universal cover has an upper side: a set of leaves that one enters and leaves
only through the given one. -/
theorem exists_upperSide (hS : IsCoorientation F S) (hY : SemilocallySimplyConnected Y)
    (hlt : ∀ l m : LeafSpace F x, l < m ↔ IsBelow S l m) (m : LeafSpace F x) :
    ∃ A : Set (UniversalCover Y x), (∀ z w, mk F z.2 = mk F w.2 → (z ∈ A ↔ w ∈ A)) ∧
      (∀ z, m < mk F z.2 → z ∈ A) ∧ (∀ z, mk F z.2 ≤ m → z ∉ A) ∧
        ∀ K : Set (UniversalCover Y x), IsPreconnected K → (∀ z ∈ K, mk F z.2 ≠ m) →
          ∀ z ∈ K, ∀ w ∈ K, z ∈ A ↔ w ∈ A := by
  obtain ⟨A, h₁, h₂⟩ := exists_side hS (fun l => by simp [← hlt]) m
  simp only [← hlt] at h₁
  have hp (K : Set (UniversalCover Y x)) (hK : IsPreconnected K) (hKm : ∀ z ∈ K, mk F z.2 ≠ m) :
      ∀ z ∈ K, ∀ w ∈ K, z ∈ A ↔ w ∈ A := fun z hz w hw =>
    hK.induction₂ (fun z w => z ∈ A ↔ w ∈ A)
      (fun z hz => nhdsWithin_le_nhds ((h₂ z (hKm z hz)).mono fun w => Iff.symm))
      (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) hz hw
  have hm : ∀ z, mk F z.2 = m → z ∉ A := fun z hz h =>
    ((h₁ z hz).self_of_nhds.1 h).ne' hz
  have hs : ∀ z w, mk F z.2 = mk F w.2 → (z ∈ A ↔ w ∈ A) := fun z w hzw => by
    by_cases hz : mk F z.2 = m
    · exact iff_of_false (hm z hz) (hm w (hzw ▸ hz))
    obtain ⟨δ, hδ, h⟩ := mk_eq_mk_iff.1 hzw
    obtain ⟨c, hc⟩ := exists_lift hY h
    refine hp (range c) (isPreconnected_range c.continuous) ?_ z ⟨0, c.source⟩ w ⟨1, c.target⟩
    rintro _ ⟨t, rfl⟩ ht
    refine hz (Eq.trans ?_ ht)
    have hc' : (fun s => (c.subpath 0 t s).proj) = δ ∘ Icc.convexComb 0 t := funext fun s => hc _
    rw [← mk_eq_of_isLeafMap hY (c.subpath 0 t), c.source]
    exact hc' ▸ fun s φ hφ h =>
      (Icc.continuous_convexComb 0 t).continuousAt.eventually (hδ _ φ hφ h)
  refine ⟨A, hs, fun z hz => ?_, fun z hz => ?_, hp⟩
  · obtain ⟨c, h₀, hz, hc⟩ := exists_strictMono_of_lt hY hlt hz
    have := left_nhdsWithin_Ioo_neBot (zero_lt_one (α := I))
    obtain ⟨t, ht, ht₀, -⟩ := ((c.continuous.continuousAt.eventually (h₁ _ h₀)).filter_mono
      nhdsWithin_le_nhds).and (eventually_mem_nhdsWithin (s := Ioo 0 1)) |>.exists
    have h (t : I) (ht : t ∈ Ioi 0) : m < mk F (c t).2 := h₀.symm.trans_lt (hc ht)
    refine (hs _ z hz).1 ((hp (c '' Ioi 0) (isPreconnected_Ioi.image _ c.continuous.continuousOn)
      ?_ _ ⟨t, ht₀, rfl⟩ _ ⟨1, zero_lt_one (α := I), rfl⟩).1 (ht.2 (h t ht₀)))
    rintro _ ⟨s, hs, rfl⟩
    exact (h s hs).ne'
  · obtain hz | hz := hz.eq_or_lt
    · exact hm z hz
    obtain ⟨c, hz, h₀, hc⟩ := exists_strictMono_of_lt hY hlt hz
    have := right_nhdsWithin_Ioo_neBot (zero_lt_one (α := I))
    obtain ⟨t, ht, -, ht₀⟩ := ((c.continuous.continuousAt.eventually (h₁ _ h₀)).filter_mono
      nhdsWithin_le_nhds).and (eventually_mem_nhdsWithin (s := Ioo 0 1)) |>.exists
    have h (t : I) (ht : t ∈ Iio 1) : mk F (c t).2 < m := (hc ht).trans_eq h₀
    refine fun hzA => (h t ht₀).not_gt (ht.1 ((hp (c '' Iio 1)
      (isPreconnected_Iio.image _ c.continuous.continuousOn)
      ?_ _ ⟨0, zero_lt_one (α := I), rfl⟩ _ ⟨t, ht₀, rfl⟩).1 ((hs _ z hz).2 hzA)))
    rintro _ ⟨s, hs, rfl⟩
    exact (h s hs).ne

/-- **The leaves of the universal cover form a leaf order.** -/
theorem isLeafOrder (hS : IsCoorientation F S) (hY : SemilocallySimplyConnected Y)
    (hlt : ∀ l m : LeafSpace F x, l < m ↔ IsBelow S l m) : IsLeafOrder (LeafSpace F x) := by
  have hsurj : ∀ l : LeafSpace F x, ∃ z : UniversalCover Y x, mk F z.2 = l := Quot.exists_rep
  have := simplyConnectedSpace (x₀ := x) hY
  refine ⟨fun {a b} hab => ?_, fun {l a b} ha hb => ?_, fun {l a b} ha hb => ?_, fun a b => ?_,
    fun m => ?_⟩
  · obtain ⟨c, rfl, rfl, hc⟩ := exists_strictMono_of_lt hY hlt hab
    refine ⟨_, hc, Subset.antisymm (range_subset_iff.2 fun t =>
      ⟨hc.monotone unitInterval.nonneg', hc.monotone unitInterval.le_one'⟩) fun m hm => ?_⟩
    by_contra h
    obtain ⟨A, -, h₁, h₂, h₃⟩ := exists_upperSide hS hY hlt m
    refine h₂ _ hm.1 ((h₃ (range c) (isPreconnected_range c.continuous) ?_ _ ⟨0, rfl⟩ _
      ⟨1, rfl⟩).2 (h₁ _ (hm.2.lt_of_ne fun e => h ⟨1, e.symm⟩)))
    rintro _ ⟨t, rfl⟩ ht
    exact h ⟨t, ht⟩
  · obtain ⟨z, rfl⟩ := hsurj l
    obtain ⟨w, hw, h₁, h₂⟩ := ((frequently_lt_mk hS hY hlt z).1.and_eventually
      (((isOpen_setOf_mk_lt hS hY hlt a).eventually_mem ha).and
        ((isOpen_setOf_mk_lt hS hY hlt b).eventually_mem hb))).exists
    exact ⟨_, hw, h₁.le, h₂.le⟩
  · obtain ⟨z, rfl⟩ := hsurj l
    obtain ⟨w, hw, h₁, h₂⟩ := ((frequently_lt_mk hS hY hlt z).2.and_eventually
      (((isOpen_setOf_lt_mk hS hY hlt a).eventually_mem ha).and
        ((isOpen_setOf_lt_mk hS hY hlt b).eventually_mem hb))).exists
    exact ⟨_, hw, h₁.le, h₂.le⟩
  · obtain ⟨z, rfl⟩ := hsurj a
    obtain ⟨w, rfl⟩ := hsurj b
    exact PreconnectedSpace.induction₂' (fun z w : UniversalCover Y x =>
      Relation.ReflTransGen LeafOrder.Cmp (mk F z.2) (mk F w.2)) (fun z =>
        (eventually_cmp hS hY hlt z).mono fun w h => ⟨.single h, .single h.symm⟩)
          ⟨fun _ _ _ => Relation.ReflTransGen.trans⟩ z w
  · obtain ⟨A, h₀, h₁, h₂, h₃⟩ := exists_upperSide hS hY hlt m
    refine ⟨{l | ∃ z ∈ A, mk F z.2 = l}, fun l hl => ?_, ?_, fun a b hab h => ?_⟩
    · obtain ⟨z, rfl⟩ := hsurj l
      exact ⟨z, h₁ z hl, rfl⟩
    · rintro _ hl ⟨z, hz, rfl⟩
      exact h₂ z hl hz
    · obtain rfl | hab := hab.eq_or_lt
      · rfl
      obtain ⟨c, rfl, rfl, hc⟩ := exists_strictMono_of_lt hY hlt hab
      have hA (z) : mk F z.2 ∈ {l | ∃ z ∈ A, mk F z.2 = l} ↔ z ∈ A :=
        ⟨fun ⟨z', hz', e⟩ => (h₀ z' z e).1 hz', fun hz => ⟨z, hz, rfl⟩⟩
      refine (hA _).trans (Iff.trans ?_ (hA _).symm)
      refine h₃ (range c) (isPreconnected_range c.continuous) ?_ _ ⟨0, rfl⟩ _ ⟨1, rfl⟩
      rintro _ ⟨t, rfl⟩ rfl
      exact h ⟨hc.monotone unitInterval.nonneg', hc.monotone unitInterval.le_one'⟩

end

/-- **The leaves of the universal cover are ordered by the upward paths, as a leaf order**, if no
upward path is homotopic to a path in a leaf. -/
theorem exists_isLeafOrder [PathConnectedSpace Y] (hS : IsCoorientation F S)
    (hN : ∀ {a b : Y} (t d : Path a b), IsUpPath S t → IsLeafMap F d → ¬ t.Homotopic d) (x : Y) :
    ∃ _ : PartialOrder (LeafSpace F x), (∀ l m : LeafSpace F x, l < m ↔ IsBelow S l m) ∧
      IsLeafOrder (LeafSpace F x) := by
  have := locallyPathConnectedSpace_of_foliation F
  have : IsStrictOrder (LeafSpace F x) (IsBelow S) :=
    { irrefl := not_isBelow_self hN
      trans := fun _ _ _ => IsBelow.trans hS }
  exact ⟨partialOrderOfSO (IsBelow S), fun _ _ => .rfl,
    letI := partialOrderOfSO (IsBelow (x := x) (F := F) S)
    isLeafOrder hS (semilocallySimplyConnected_of_foliation F) fun _ _ => .rfl⟩

end LeafSpace

end FurtherProofs.GraphManifold
