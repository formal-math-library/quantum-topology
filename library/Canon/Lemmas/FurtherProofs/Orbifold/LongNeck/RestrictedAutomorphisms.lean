/-
Automorphisms over a four-orbifold with a long neck give automorphisms over its halves.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.PartAutomorphisms
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.MatchedGlue
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.HeldAutomorphisms
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.InnerLines
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Orbits
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.StaticTurns

/-!
# Parts of automorphisms on long necks

An automorphism over a four-orbifold with a long neck is held after the middle of the neck.  So it
gives automorphisms over both halves.

## Main results

* `FurtherProofs.Orbifold.LongNeck.JoinsEnds.slice_mem`: the slices on the neck.
* `FurtherProofs.Orbifold.LongNeck.JoinsEnds.exists_halves`: **the parts of an automorphism**.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter
open FurtherProofs.PropertyP (FormSpace lateTime_lt_iff)

noncomputable section

namespace FurtherProofs.Orbifold.LongNeck

open QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M] {E₁ : Type*} [NormedAddCommGroup E₁]
  [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] {L : Type*} [TopologicalSpace L]
  [OrbifoldSpace I₁ L] [T2Space L] {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [FiniteDimensional ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  [I₂.Boundaryless] {R : Type*} [TopologicalSpace R] [OrbifoldSpace I₂ R] {T : MetricFrame I M 4}
  {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {s : L → ℝ} {s' : R → ℝ} {r : ℝ}
  {X : LongNeck T' s T'' s' T r} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {F'' : QuaternionBundle T''} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {η κ κ' : Type*} {K : η → SliceDatum J}
  {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : M → FormSpace}
  {G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
  {GK : ∀ k, Subgroup ((K k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}

omit [I₂.Boundaryless] in
/-- One half. -/
private theorem exists_half (X : LongNeck T' s T'' s' T r)
    (hX : F'.toMetricBundle.IsIdentification F.toMetricBundle X.left) {δ : η → ℝ}
    {W' : F'.Ends (Sum.elim K N) (Sum.elim δ ε)}
    (hs : IsEndTime (fun k => (W'.toEnd (.inl k)).toEnd) s) (h : F.IsTurn F U b)
    (hG : ∃ c, ∀ k t, c < ε k * t →
      (fun y : (N k).Slice => U (X.left ((W'.endAt (.inr k)).map (t, y)))) ∈ G k)
    (hGK : ∀ k, (fun y : (K k).Slice =>
      U (X.left ((W'.endAt (.inl k)).map (δ k * (7 / 4 * r + 3), y)))) ∈ GK k) :
    ∃ V ∈ W'.symmetries (Sum.rec GK G), ∃ b', F'.IsTurn F' V b' ∧
      ∀ x, s x < 3 / 2 * r → V x = U (X.left x) := by
  classical
  have hr := X.pos
  have hU : U ∈ F.automorphisms := ⟨b, h.isBundleMap⟩
  have hsrc {x : L} (hx : s x < 2 * r) : x ∈ X.left.source :=
    X.isNeckHalf_left.source_eq.superset hx
  have hend {x : L} (hx : 0 < s x) := hs.exists_map_eq (Φ := fun k => (W'.toEnd k).toEnd)
    W'.isEndSystem hx
  have hcont : Continuous s := X.isNeckTime_left.contMDiff.continuous
  -- the automorphism which is held on all ends
  obtain ⟨V₀, ⟨b₀, hb₀⟩, hV₀, hV₀'⟩ := W'.exists_held (U := U ∘ X.left) (δ := r / 4) (by positivity)
    (c := fun _ => 7 / 4 * r + 3) (fun _ => by linarith) fun x hx => (isAutomorphismAt_comp_iff hX
      (hsrc (by
        by_contra! h1
        obtain ⟨k, t, y, h2, rfl, h3, h4⟩ := hend (x := x) (by linarith)
        have h5 : _ ≤ 7 / 4 * r + 3 := hx (.inl k) ((W'.endAt (.inl k)).map.map_source
          (((W'.endAt (.inl k)).mem_source_map (t, y)).2 (zero_lt_three.trans h2)))
        linarith))).2 (mem_automorphisms_iff.1 hU _)
  have h₀ := W'.isTurn hb₀ (R := 7 / 4 * r + 3) fun k y => ⟨_, fun t ht => hV₀' k t y ht.le⟩
  -- it is only held on the neck
  let O : Set L := ⋃ k, (W'.endAt (.inr k)).map.target
  let V (x : L) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] := if x ∈ O then U (X.left x) else V₀ x
  have hV {k : η} {x : L} (hx : x ∈ (W'.endAt (.inl k)).map.target) : V x = V₀ x :=
    if_neg fun hx' => by
      obtain ⟨l, hl⟩ := mem_iUnion.1 hx'
      exact disjoint_left.1 (W'.isEndSystem.disjoint (i := .inl k) (j := .inr l) (by simp)) hx hl
  have hV' {x : L} (hx : s x < 3 / 2 * r) : V x = U (X.left x) := by
    by_cases hxO : x ∈ O
    · exact if_pos hxO
    · refine (if_neg hxO).trans (hV₀ x (Sum.rec (fun k hk => ?_) fun k hk =>
        (hxO (mem_iUnion.2 ⟨k, hk⟩)).elim))
      obtain ⟨p, hp, rfl⟩ : ∃ p ∈ (W'.endAt (.inl k)).map.source, (W'.endAt (.inl k)).map p = x :=
        ⟨_, (W'.endAt (.inl k)).map.map_target hk, (W'.endAt (.inl k)).map.right_inv hk⟩
      have h1 : δ k * p.1 - 1 < 3 / 2 * r + 2 :=
        (lateTime_lt_iff (by positivity)).1 ((hs.apply_map k p hp).symm.trans_lt hx)
      have h2 : W'.time ((W'.endAt (.inl k)).map p) = δ k * p.1 :=
        W'.isEndSystem.apply_map (.inl k) p hp
      linarith
  have hneck {x : L} (hx : ¬s x < 3 / 2 * r) : ∃ k, x ∈ (W'.endAt (.inl k)).map.target := by
    obtain ⟨k, t, y, h2, rfl, -⟩ := hend (x := x) (by linarith)
    exact ⟨k, (W'.endAt (.inl k)).map.map_source
      (((W'.endAt (.inl k)).mem_source_map (t, y)).2 (zero_lt_three.trans h2))⟩
  obtain ⟨b', hb'⟩ : V ∈ F'.automorphisms := mem_automorphisms_iff.2 fun x => by
    by_cases hx : s x < 3 / 2 * r
    · refine ((isAutomorphismAt_comp_iff hX (hsrc (by linarith))).2
        (mem_automorphisms_iff.1 hU _)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt hcont continuous_const).mem_nhds hx] with y hy using hV' hy
    · obtain ⟨k, hk⟩ := hneck hx
      refine (mem_automorphisms_iff.1 ⟨b₀, hb₀⟩ x).congr_of_eventuallyEq ?_
      filter_upwards [(W'.endAt (.inl k)).map.open_target.mem_nhds hk] with y hy using hV hy
  obtain ⟨C, hC⟩ := h.exists_norm_le
  obtain ⟨C₀, hC₀⟩ := h₀.exists_norm_le
  have hb : F'.IsTurn F' V b' := ⟨hb', max C C₀, fun x => by
    by_cases hx : s x < 3 / 2 * r
    · rw [← h.isBundleMap.shift_eq_of_regular hb'
        (hX.restrOpen (isOpen_lt hcont (continuous_const (y := 3 / 2 * r))))
        (fun y hy _ => (hV' hy.2).symm) ⟨hsrc (by linarith), hx⟩]
      exact (hC _).trans (le_max_left _ _)
    · obtain ⟨k, hk⟩ := hneck hx
      rw [← hb₀.shift_eq_of_regular hb' (F'.toMetricBundle.isIdentification_refl.restrOpen
        (W'.endAt (.inl k)).map.open_target) (fun y hy _ => (hV hy.2).symm) ⟨trivial, hk⟩]
      exact (hC₀ _).trans (le_max_right _ _)⟩
  obtain ⟨c₀, hG⟩ := hG
  refine ⟨V, ⟨⟨b', hb'⟩, max (max c₀ 0) (7 / 4 * r + 3), Sum.rec (fun k t ht => ?_)
    fun k t ht => ?_⟩, b', hb, fun x hx => hV' hx⟩
  · have ht' : 7 / 4 * r + 3 < δ k * t := (le_max_right _ _).trans_lt ht
    have h1 (y : (K k).Slice) : V ((W'.endAt (.inl k)).map (t, y)) =
        U (X.left ((W'.endAt (.inl k)).map (δ k * (7 / 4 * r + 3), y))) :=
      (hV ((W'.endAt (.inl k)).map.map_source (((W'.endAt (.inl k)).mem_source_map (t, y)).2
        (lt_trans (by positivity) ht')))).trans (hV₀' (.inl k) t y ht'.le)
    exact (funext h1 : _ = _) ▸ hGK k
  · have ht' : max c₀ 0 < ε k * t := (le_max_left _ _).trans_lt ht
    have h1 (y : (N k).Slice) : V ((W'.endAt (.inr k)).map (t, y)) =
        U (X.left ((W'.endAt (.inr k)).map (t, y))) :=
      if_pos (mem_iUnion.2 ⟨k, (W'.endAt (.inr k)).map.map_source
        (((W'.endAt (.inr k)).mem_source_map (t, y)).2 ((le_max_right _ _).trans_lt ht'))⟩)
    exact (funext h1 : _ = _) ▸ hG k t ((le_max_left _ _).trans_lt ht')

variable {G' : ∀ k, Subgroup ((N' k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : F.Ends (Sum.elim N N') (Sum.elim ε ε')}

omit [T2Space M] [T2Space L] in
/-- **The slices of an automorphism on a neck** are in a group if one of them is. -/
theorem JoinsEnds.slice_mem (hX : X.JoinsEnds F W' W'') (hU : U ∈ F.automorphisms) {k : η}
    (hK : (K k).bundle.innerAutomorphisms ≤ GK k) (hGK : ∃ t ∈ Ioo 0 (2 * r + 3),
      (fun y : (K k).Slice => U (X.left ((W'.endAt (.inl k)).map (t, y)))) ∈ GK k) {t : ℝ}
    (ht : t ∈ Ioo 0 (2 * r + 3)) :
    (fun y : (K k).Slice => U (X.left ((W'.endAt (.inl k)).map (t, y)))) ∈ GK k := by
  have hr := X.pos
  obtain ⟨t₀, ht₀, h2⟩ := hGK
  have h3 := (W'.endAt (.inl k)).isIdentification.trans hX.isIdentification_left
  refine (mul_mem_cancel_right (inv_mem h2)).1 (hK (slice_mul_inv_mem_innerAutomorphisms
    ⟨h3.toIsIdentification.isPositive, h3.isCovered⟩ hU isOpen_Ioo ordConnected_Ioo
    (fun p hp => ?_) ht ht₀))
  have hp' : p ∈ (W'.endAt (.inl k)).map.source :=
    ((W'.endAt (.inl k)).mem_source_map p).2 (hp.1.1.trans_eq (one_mul p.1).symm)
  refine ⟨hp', X.isNeckHalf_left.source_eq.superset ?_⟩
  refine (hX.isEndTime_left.apply_map k p hp').trans_lt ((lateTime_lt_iff (by positivity)).2 ?_)
  show 1 * p.1 - 1 < _
  linarith [hp.1.2]

/-- **The parts of an automorphism** on the halves: automorphisms which agree with it on the halves
up to the middle of the neck, and later. -/
theorem JoinsEnds.exists_halves [T2Space R] (hX : X.JoinsEnds F W' W'')
    (hW : X.HasOuterEnds W' W'' W) (hU : U ∈ W.symmetries (Sum.rec G G')) (h : F.IsTurn F U b)
    (hK : ∀ k, (K k).bundle.innerAutomorphisms ≤ GK k)
    (hGK : ∀ k, ∃ t ∈ Ioo 0 (2 * r + 3),
      (fun y : (K k).Slice => U (X.left ((W'.endAt (.inl k)).map (t, y)))) ∈ GK k) :
    (∃ V ∈ W'.symmetries (Sum.rec GK G), ∃ b', F'.IsTurn F' V b' ∧
      ∀ x, s x < 3 / 2 * r → V x = U (X.left x)) ∧
    ∃ V ∈ W''.symmetries (Sum.rec GK G'), ∃ b'', F''.IsTurn F'' V b'' ∧
      ∀ x, s' x < 3 / 2 * r → V x = U (X.right x) := by
  have hr := X.pos
  obtain ⟨hU₁, c, hc⟩ := hU
  have h1 (k) {t : ℝ} (ht : t ∈ Ioo 0 (2 * r + 3)) :=
    hX.slice_mem hU₁ (hK k) (hGK k) ht
  refine ⟨exists_half X hX.isIdentification_left hX.isEndTime_left h
    ⟨max c 0, fun k t ht => ?_⟩ (fun k => ?_), exists_half X.swap
      hX.isIdentification_right hX.isEndTime_right h ⟨max c 0, fun k t ht => ?_⟩ fun k => ?_⟩
  · exact (funext fun y => congrArg U (hW.apply_left k (t, y) ((le_max_right _ _).trans_lt ht)) :
      _ = _) ▸ hc (.inl k) t ((le_max_left _ _).trans_lt ht)
  · exact h1 k ⟨by positivity, by linarith⟩
  · exact (funext fun y => congrArg U (hW.apply_right k (t, y) ((le_max_right _ _).trans_lt ht)) :
      _ = _) ▸ hc (.inr k) t ((le_max_left _ _).trans_lt ht)
  · have h2 : r / 4 + 3 - (2 * r + 6) = -1 * (7 / 4 * r + 3) := by ring
    refine (funext fun y => congrArg U ?_ : _ = _) ▸
      h1 k (t := r / 4 + 3) ⟨by positivity, by linarith⟩
    rw [hX.apply_neck k (r / 4 + 3) y ⟨by linarith, by linarith⟩, h2]
    rfl

end FurtherProofs.Orbifold.LongNeck
