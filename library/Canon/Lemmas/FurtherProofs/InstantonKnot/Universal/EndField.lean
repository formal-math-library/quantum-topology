/-
Fields of connections which are those of the slices on the ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.FieldExtension
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.FieldUnion
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.SliceField

/-!
# Fields of connections on a manifold with ends

On a four-manifold with ends there are smooth fields of connections over the connections modulo
gauge which far out are those of the slices.

## Main definitions

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsSliceField W θ a`: from the time `a` on the
  field `θ` is that of the slices.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.SliceFields W a b`: such fields up to any
  time.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.exists_sliceFields`: they exist.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Manifold
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
  (W : F.Ends N ε)

/-- On the ends, from the time `a` on, the field of connections is that of the slices. -/
def IsSliceField {𝒟 : Set (M → FormSpace)} {O : Set M} (θ : F.ConnectionField 𝒟 O) (a : ℝ) : Prop :=
  ∀ (k : κ) (t : ℝ) (ht : ∀ y, (t, y) ∈ (W.endAt k).map.source) (y : (N k).Slice), a < ε k * t →
    (W.endAt k).map (t, y) ∈ O → (θ.toFun ((W.endAt k).map (t, y))).Agrees
      (((N k).bundle.horizontalConnection y).comapSlice (W.endAt k).isIdentification ht rfl)

/-- Fields of connections up to any time which continue each other.  From the time `b` on they are
those of the slices, which have to be irreducible from the time `a` on. -/
structure SliceFields (a b : ℝ) where
  /-- The field up to the time `D`. -/
  field (D : ℝ) : b ≤ D → F.ConnectionField {A | F.IsConnection A ∧ A ∈ W.irreducibleOn (Ioo a D)}
    {x | W.time x < D}
  isSliceField (D : ℝ) (hD : b ≤ D) : W.IsSliceField (field D hD) b
  seesOnly (D : ℝ) (hD : b ≤ D) : (field D hD).SeesOnly {x | W.time x < D}
  agrees (D D' : ℝ) (hD : b ≤ D) (hD' : b ≤ D') (x : M) : W.time x < D → W.time x < D' →
    ((field D hD).toFun x).Agrees ((field D' hD').toFun x)

variable {W} {a b : ℝ}

section

variable {𝒟 𝒟' : Set (M → FormSpace)} {O O' : Set M} {θ : F.ConnectionField 𝒟 O}
  {θ' : F.ConnectionField 𝒟' O'}

theorem IsSliceField.mono (h : W.IsSliceField θ a) (hab : a ≤ b) : W.IsSliceField θ b :=
  fun k t ht y hb => h k t ht y (hab.trans_lt hb)

/-- Two fields of the slices agree. -/
theorem IsSliceField.agrees (h : W.IsSliceField θ a) (h' : W.IsSliceField θ' a) (ha : 0 ≤ a) {x : M}
    (hx : a < W.time x) (hxO : x ∈ O) (hxO' : x ∈ O') : (θ.toFun x).Agrees (θ'.toFun x) := by
  obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq (ha.trans_lt hx)
  have h1 : W.time ((W.endAt k).map p) = ε k * p.1 := W.isEndSystem.apply_map k p hp
  have h2 (y : (N k).Slice) : (p.1, y) ∈ (W.endAt k).map.source :=
    ((W.endAt k).mem_source_map _).2 (((W.endAt k).mem_source_map p).1 hp)
  have h3 : a < ε k * p.1 := h1 ▸ hx
  exact (h k p.1 h2 p.2 h3 hxO).trans (h' k p.1 h2 p.2 h3 hxO').symm

end

variable (W)

/-- The field of the slices on all ends. -/
private theorem exists_isSliceField [Nonempty κ] (ha : 0 ≤ a) :
    ∃ θ : F.ConnectionField {A | F.IsConnection A ∧ A ∈ W.irreducibleOn (Ioo a b)}
      {x | W.time x ∈ Ioo a b}, W.IsSliceField θ a ∧ θ.SeesOnly {x | W.time x ∈ Ioo a b} := by
  have hsq (k : κ) (t : ℝ) : ε k * (ε k * t) = t := by rw [← mul_assoc, W.sign_mul_self, one_mul]
  have htime {k : κ} {p : ℝ × (N k).Slice} (hp : p ∈ (W.endAt k).map.source) :
      W.time ((W.endAt k).map p) = ε k * p.1 := W.isEndSystem.apply_map k p hp
  let J (k : κ) : Set ℝ := {t | ε k * t ∈ Ioo a b}
  have hJ (k : κ) : IsOpen (J k) := isOpen_Ioo.preimage (continuous_const_mul (ε k))
  have hj (k : κ) : J k ×ˢ univ ⊆ (W.endAt k).map.source := fun p hp =>
    ((W.endAt k).mem_source_map p).2 (ha.trans_lt hp.1.1)
  let O (k : κ) : Set M := (W.endAt k).map '' (J k ×ˢ univ)
  have hO (k : κ) : IsOpen (O k) :=
    (W.endAt k).map.isOpen_image_of_subset_source ((hJ k).prod isOpen_univ) (hj k)
  have hOt (k : κ) : O k ⊆ {x | W.time x ∈ Ioo a b} := by
    rintro _ ⟨p, hp, rfl⟩
    show W.time _ ∈ Ioo a b
    rw [htime (hj k hp)]
    exact hp.1
  have hU : {x | W.time x ∈ Ioo a b} ⊆ ⋃ k, O k := fun x hx => by
    obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq (ha.trans_lt hx.1)
    have h1 : W.time ((W.endAt k).map p) ∈ Ioo a b := hx
    rw [htime hp] at h1
    exact mem_iUnion_of_mem k ⟨p, ⟨h1, mem_univ _⟩, rfl⟩
  let θ (k : κ) : F.ConnectionField {A | F.IsConnection A ∧ A ∈ W.irreducibleOn (Ioo a b)} (O k) :=
    (sliceField (W.endAt k).isIdentification (hJ k) (hj k)).mono
      (fun A hA => ⟨hA.1, fun t ht => hsq k t ▸ hA.2 k _ ht⟩) Subset.rfl
  obtain ⟨θ', h⟩ := ConnectionField.exists_iUnion hO θ fun i j x hx => by
    obtain rfl : i = j := by
      by_contra hij
      exact disjoint_left.1 (W.isEndSystem.disjoint hij)
        ((image_subset_iff.2 fun p hp => (W.endAt i).map.map_source (hj i hp)) hx.1)
        ((image_subset_iff.2 fun p hp => (W.endAt j).map.map_source (hj j hp)) hx.2)
    exact ⟨rfl, rfl, rfl⟩
  refine ⟨θ'.mono Subset.rfl hU, fun k t ht y hat hx => ?_, fun x hx => ?_⟩
  · have h1 : W.time ((W.endAt k).map (t, y)) ∈ Ioo a b := hx
    rw [htime (ht y)] at h1
    have h2 := sliceField_agrees (W.endAt k).isIdentification (hJ k) (hj k) (y := y) h1 rfl
    exact ((θ'.mono_agrees _ _ _).trans (h k _ ⟨(t, y), ⟨h1, mem_univ y⟩, rfl⟩)).trans
      ((ConnectionField.mono_agrees _ _ _ _).trans h2)
  · obtain ⟨k, hk⟩ := mem_iUnion.1 (hU hx)
    have h1 : ((θ'.mono Subset.rfl hU).toFun x).support = ((θ k).toFun x).support :=
      (h k x hk).support_eq
    rw [h1]
    exact (seesOnly_sliceField _ _ _ x hk).trans (hOt k)

/-- **Fields of connections which are those of the slices far out** exist up to any time. -/
theorem exists_sliceFields [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
    (hM : ∃ x, 0 < W.time x) (ha : 0 ≤ a) : ∃ b₀, ∀ b ≥ b₀, Nonempty (W.SliceFields a b) := by
  have hτ := W.isEndSystem.contMDiff.continuous
  obtain ⟨x₀, hx₀⟩ := hM
  obtain ⟨k, p, hp, -⟩ := W.isEndSystem.exists_map_eq hx₀
  have : Nonempty κ := ⟨k⟩
  obtain ⟨y, hy⟩ : ∃ y, W.time y = a + 1 := by
    have h1 : ε k * (ε k * (a + 1)) = a + 1 := by rw [← mul_assoc, W.sign_mul_self, one_mul]
    exact ⟨_, (W.isEndSystem.apply_map k (ε k * (a + 1), p.2)
      (((W.endAt k).mem_source_map _).2 (by rw [h1]; linarith))).trans h1⟩
  obtain ⟨θ₀, h0, hK0⟩ := W.exists_isSliceField (a := a) (b := a + 3) ha
  obtain ⟨O, -, hQO, θ₁, ⟨K, hK, hθK⟩, h1⟩ := θ₀.exists_extension
    (isOpen_Ioo.preimage hτ) (W.isEndSystem.isCompact_le (a + 3))
    (fun x hx => (hK0 x hx).trans fun y hy => hy.2.le) (V := {x | W.time x < a + 2})
    (isOpen_lt hτ continuous_const) (W.isEndSystem.isCompact_le (a + 1))
    (fun x (hx : W.time x ≤ a + 1) => hx.trans_lt (by linarith)) fun x _ => ⟨y, by
      show W.time y ∈ Ioo a (a + 3)
      rw [hy]
      constructor <;> linarith, PreconnectedSpace.connectedComponent_eq_univ y ▸ mem_univ x⟩
  have hO : {x | W.time x < a + 3} ⊆ O := fun x hx => by
    refine hQO ?_
    rcases le_or_gt (W.time x) (a + 1) with h2 | h2
    · exact .inr h2
    · exact .inl ⟨by linarith, hx⟩
  obtain ⟨b, hb⟩ := hK.bddAbove_image hτ.continuousOn
  set c := max (a + 3) (b + 1) with hc
  have key (D : ℝ) (hD : c ≤ D) : ∃ θ : F.ConnectionField
      {A | F.IsConnection A ∧ A ∈ W.irreducibleOn (Ioo a D)} {x | W.time x < D},
        (∀ x, W.time x < a + 3 → (θ.toFun x).Agrees (θ₁.toFun x)) ∧ W.IsSliceField θ (a + 2) ∧
          θ.SeesOnly {x | W.time x < D} := by
    obtain ⟨θ₂, h2, hK2⟩ := W.exists_isSliceField (a := a + 2) (b := D) (by linarith)
    replace hD : a + 3 ≤ D ∧ b + 1 ≤ D := max_le_iff.1 hD
    obtain ⟨θ, hθ₁, hθ₂⟩ := ConnectionField.exists_union (isOpen_lt hτ continuous_const)
      (isOpen_Ioo.preimage hτ) (θ₁.mono Subset.rfl hO) θ₂ fun x hx =>
        have h3 : W.time x ∈ Ioo a (a + 3) := ⟨by linarith [hx.2.1], hx.1⟩
        (θ₁.mono_agrees _ hO x).trans ((h1 x ⟨h3, hx.2.1.le.not_gt⟩).trans
          ((h0.mono (by linarith)).agrees h2 (by linarith) hx.2.1 h3 hx.2))
    have h𝒟 : {A | F.IsConnection A ∧ A ∈ W.irreducibleOn (Ioo a D)} ⊆
        {A | F.IsConnection A ∧ A ∈ W.irreducibleOn (Ioo a (a + 3))} ∩
          {A | F.IsConnection A ∧ A ∈ W.irreducibleOn (Ioo (a + 2) D)} := fun A hA =>
      ⟨⟨hA.1, fun k t ht => hA.2 k t ⟨ht.1, by linarith [ht.2]⟩⟩,
        hA.1, fun k t ht => hA.2 k t ⟨by linarith [ht.1], ht.2⟩⟩
    have hDO (x : M) (hx : W.time x < D) : W.time x < a + 3 ∨ W.time x ∈ Ioo (a + 2) D :=
      (lt_or_ge (W.time x) (a + 3)).imp_right fun h5 => ⟨by linarith, hx⟩
    refine ⟨θ.mono h𝒟 hDO, fun x hx => (θ.mono_agrees _ hDO x).trans ((hθ₁ x hx).trans
      (θ₁.mono_agrees _ hO x)), fun k t ht y hat hx => ?_, fun x hx => ?_⟩
    · have h5 : W.time ((W.endAt k).map (t, y)) ∈ Ioo (a + 2) D :=
        ⟨hat.trans_eq (W.isEndSystem.apply_map k _ (ht y)).symm, hx⟩
      exact (θ.mono_agrees _ hDO _).trans ((hθ₂ _ h5).trans (h2 k t ht y hat h5))
    · refine (θ.mono_agrees h𝒟 hDO x).support_eq.trans_subset ?_
      rcases hDO x hx with h5 | h5
      · rw [(hθ₁ x h5).support_eq]
        exact (hθK x (hO h5)).trans fun z hz => (hb (mem_image_of_mem _ hz)).trans_lt (by linarith)
      · rw [(hθ₂ x h5).support_eq]
        exact (hK2 x h5).trans fun z hz => hz.2
  choose θ h2 h3 h4 using key
  refine ⟨c, fun b hb => ⟨fun D hD => θ D (hb.trans hD), fun D hD => (h3 D _).mono
    (by linarith [(le_max_left _ _).trans hb]), fun D hD => h4 D _, fun D D' hD hD' x hx hx' => ?_⟩⟩
  rcases lt_or_ge (W.time x) (a + 3) with h5 | h5
  · exact (h2 D _ x h5).trans (h2 D' _ x h5).symm
  · exact (h3 D _).agrees (h3 D' _) (by linarith) (by linarith) hx hx'

end FurtherProofs.InstantonKnot.QuaternionBundle.Ends
