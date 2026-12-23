/-
Automorphisms of a bundle over an orbifold which consists of two others whose ends are joined.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderBundleMap
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.JoinedBundle
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.Jumps
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.EndSlices
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.NeckSlices

/-!
# Automorphisms and joined ends

Let a four-orbifold with a bundle consist of two others whose ends are joined.  Automorphisms of the
bundle give automorphisms of the parts with the same slices on the necks.  Conversely two
automorphisms of the parts with the same slices can be joined, up to gauge transformations.

## Main results

* `FurtherProofs.Orbifold.IsJoin.exists_hasSlice`: the slices on the necks.
* `FurtherProofs.Orbifold.IsJoin.exists_mem_automorphisms`: automorphisms which do not depend on
  the time far out on the necks can be joined.
* `FurtherProofs.Orbifold.IsJoin.exists_div_mem`: **automorphisms with the same slices** can be
  joined up to gauge transformations.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [I.Boundaryless] {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [FiniteDimensional ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {L : Type*} [TopologicalSpace L] [OrbifoldSpace I₁ L] [I₁.Boundaryless] {E₂ : Type*}
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] {H₂ : Type*}
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R]
  [OrbifoldSpace I₂ R] [I₂.Boundaryless] {T : MetricFrame I M 4} {T' : MetricFrame I₁ L 4}
  {T'' : MetricFrame I₂ R 4} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {F'' : QuaternionBundle T''} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {η κ κ' : Type*} {K : η → SliceDatum J}
  {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')} {a : OpenPartialHomeomorph L M}
  {a' : OpenPartialHomeomorph R M} {c : ∀ k, OpenPartialHomeomorph (ℝ × (K k).Slice) M}

namespace IsJoin

variable (h : IsJoin F W' W'' a a' c)
include h

omit [I.Boundaryless] [I₁.Boundaryless] [I₂.Boundaryless] [J.Boundaryless] in
/-- Functions on the parts and on the slices between them are functions on the whole orbifold. -/
theorem exists_eq {Z : Type*} (f : L → Z) (f' : R → Z) (g : ∀ k, (K k).Slice → Z) :
    ∃ φ : M → Z, (∀ x, φ (a x) = f x) ∧ (∀ x, φ (a' x) = f' x) ∧ ∀ k y, φ (c k (0, y)) = g k y := by
  have hl (x : L) : x ∈ a.source := h.source_left ▸ mem_univ x
  have hr (x : R) : x ∈ a'.source := h.source_right ▸ mem_univ x
  have h0 (k : η) (y : (K k).Slice) : c k (0, y) ∉ a.target ∪ a'.target := by
    rw [← mem_compl_iff, h.compl_eq]
    exact mem_iUnion.2 ⟨k, y, rfl⟩
  choose φ h1 h2 h3 using fun x : M => show ∃ z : Z, (∀ w, a w = x → f w = z) ∧
      (∀ w, a' w = x → f' w = z) ∧ ∀ k y, c k (0, y) = x → g k y = z by
    by_cases hx : x ∈ a.target ∪ a'.target
    · rcases hx with hx | hx
      · refine ⟨f (a.symm x), ?_, fun w hw => ?_, fun k y hy => ?_⟩
        · rintro w rfl
          rw [a.left_inv (hl w)]
        · exact (disjoint_left.1 h.disjoint hx (hw ▸ a'.map_source (hr w))).elim
        · exact (h0 k y (hy ▸ .inl hx)).elim
      · refine ⟨f' (a'.symm x), fun w hw => ?_, ?_, fun k y hy => ?_⟩
        · exact (disjoint_left.1 h.disjoint (hw ▸ a.map_source (hl w)) hx).elim
        · rintro w rfl
          rw [a'.left_inv (hr w)]
        · exact (h0 k y (hy ▸ .inr hx)).elim
    · rw [← mem_compl_iff, h.compl_eq] at hx
      obtain ⟨k, y, hy⟩ := mem_iUnion.1 hx
      obtain rfl : c k (0, y) = x := hy
      refine ⟨g k y, fun w hw => ?_, fun w hw => ?_, fun l z hz => ?_⟩
      · exact (h0 k y (hw ▸ .inl (a.map_source (hl w)))).elim
      · exact (h0 k y (hw ▸ .inr (a'.map_source (hr w)))).elim
      · cases h.injective_neck (a₁ := ⟨l, z⟩) (a₂ := ⟨k, y⟩) hz
        rfl
  exact ⟨φ, fun x => (h1 _ x rfl).symm, fun x => (h2 _ x rfl).symm, fun k y => (h3 _ k y rfl).symm⟩

omit [I.Boundaryless] [I₁.Boundaryless] [I₂.Boundaryless] [J.Boundaryless] in
/-- The points of the parts and those of the slices between them. -/
theorem exists_eq_or (x : M) :
    (∃ w, a w = x) ∨ (∃ w, a' w = x) ∨ ∃ k, ∃ y : (K k).Slice, c k (0, y) = x := by
  by_cases hx : x ∈ a.target ∪ a'.target
  · exact hx.imp (fun hx => ⟨_, a.right_inv hx⟩) fun hx => .inl ⟨_, a'.right_inv hx⟩
  · rw [← mem_compl_iff, h.compl_eq] at hx
    exact .inr (.inr (mem_iUnion.1 hx))

omit [I.Boundaryless] [I₁.Boundaryless] [I₂.Boundaryless] [J.Boundaryless] in
/-- Just before its middle, a neck lies far out on an end of the first part. -/
theorem exists_neck_eq_left (k : η) (r : ℝ) : ∃ δ > 0, ∀ t, -δ < t → t < 0 → ∃ s > r, ∀ y,
    c k (t, y) = a ((W'.endAt (.inl k)).map (s, y)) := by
  obtain ⟨q, hq⟩ := h.exists_neck_left k
  refine ⟨(|q| + |r| + 1)⁻¹, by positivity, fun t ht ht0 => ⟨-t⁻¹ - 1, ?_, fun y => ?_⟩⟩
  all_goals
    have h1 : |q| + |r| + 1 < (-t)⁻¹ := (lt_inv_comm₀ (by positivity) (by linarith)).2 (by linarith)
    rw [inv_neg] at h1
  · linarith [le_abs_self r, abs_nonneg q]
  · rw [← hq _ (by linarith [le_abs_self q, abs_nonneg r]), add_sub_cancel, inv_neg, inv_inv,
      neg_neg]

omit [I.Boundaryless] [I₁.Boundaryless] [I₂.Boundaryless] [J.Boundaryless] in
/-- Just after its middle, a neck lies far out on an end of the second part. -/
theorem exists_neck_eq_right (k : η) (r : ℝ) : ∃ δ > 0, ∀ t, 0 < t → t < δ → ∃ s > r, ∀ y,
    c k (t, y) = a' ((W''.endAt (.inl k)).map (-s, y)) := by
  obtain ⟨q, hq⟩ := h.exists_neck_right k
  refine ⟨(|q| + |r| + 1)⁻¹, by positivity, fun t ht0 ht => ⟨t⁻¹ - 1, ?_, fun y => ?_⟩⟩
  all_goals
    have h1 : |q| + |r| + 1 < t⁻¹ := (lt_inv_comm₀ (by positivity) ht0).2 ht
  · linarith [le_abs_self r, abs_nonneg q]
  · rw [← hq _ (by linarith [le_abs_self q, abs_nonneg r]), add_sub_cancel, inv_inv]

omit [I.Boundaryless] [I₁.Boundaryless] [I₂.Boundaryless] [J.Boundaryless] in
/-- The two sides of a neck. -/
theorem exists_mem_target_iff (k : η) : ∃ δ > 0, ∀ t, |t| < δ → ∀ y,
    (c k (t, y) ∈ a.target ↔ t < 0) ∧ (c k (t, y) ∈ a'.target ↔ 0 < t) := by
  obtain ⟨δ, hδ, h1⟩ := h.exists_neck_eq_left k 0
  obtain ⟨δ', hδ', h2⟩ := h.exists_neck_eq_right k 0
  refine ⟨min δ δ', lt_min hδ hδ', fun t ht y => ?_⟩
  obtain ⟨ht1, ht2⟩ := lt_min_iff.1 ht
  have h3 (ht0 : t < 0) : c k (t, y) ∈ a.target := by
    obtain ⟨s, -, h3⟩ := h1 t (abs_lt.1 ht1).1 ht0
    exact h3 y ▸ a.map_source (h.source_left ▸ mem_univ _)
  have h4 (ht0 : 0 < t) : c k (t, y) ∈ a'.target := by
    obtain ⟨s, -, h4⟩ := h2 t ht0 (abs_lt.1 ht2).2
    exact h4 y ▸ a'.map_source (h.source_right ▸ mem_univ _)
  have h5 (ht0 : t = 0) : c k (t, y) ∉ a.target ∪ a'.target := by
    rw [← mem_compl_iff, h.compl_eq, ht0]
    exact mem_iUnion.2 ⟨k, y, rfl⟩
  refine ⟨⟨fun h6 => ?_, h3⟩, fun h6 => ?_, h4⟩ <;> by_contra! h7
  · exact h7.eq_or_lt.elim (fun h8 => h5 h8.symm (.inl h6)) fun h8 =>
      disjoint_left.1 h.disjoint h6 (h4 h8)
  · exact h7.eq_or_lt.elim (fun h8 => h5 h8 (.inr h6)) fun h8 =>
      disjoint_left.1 h.disjoint (h3 h8) h6

omit [I.Boundaryless] [I₁.Boundaryless] [I₂.Boundaryless] [J.Boundaryless] in
/-- Near the middle of a neck the points of the first part lie far out on its end. -/
theorem exists_eq_map_left (k : η) (r : ℝ) : ∃ δ > 0, ∀ t, |t| < δ → ∀ y x, a x = c k (t, y) →
    ∃ s > r, x = (W'.endAt (.inl k)).map (s, y) := by
  obtain ⟨δ, hδ, h1⟩ := h.exists_neck_eq_left k r
  obtain ⟨δ', hδ', h2⟩ := h.exists_mem_target_iff k
  have hl (x : L) : x ∈ a.source := h.source_left ▸ mem_univ x
  refine ⟨min δ δ', lt_min hδ hδ', fun t ht y x hx => ?_⟩
  obtain ⟨ht1, ht2⟩ := lt_min_iff.1 ht
  obtain ⟨s, hs, h3⟩ := h1 t (abs_lt.1 ht1).1 ((h2 t ht2 y).1.1 (hx ▸ a.map_source (hl x)))
  exact ⟨s, hs, a.injOn (hl _) (hl _) (hx.trans (h3 y))⟩

omit [I.Boundaryless] [I₁.Boundaryless] [I₂.Boundaryless] [J.Boundaryless] in
/-- Near the middle of a neck the points of the second part lie far out on its end. -/
theorem exists_eq_map_right (k : η) (r : ℝ) : ∃ δ > 0, ∀ t, |t| < δ → ∀ y x, a' x = c k (t, y) →
    ∃ s > r, x = (W''.endAt (.inl k)).map (-s, y) := by
  obtain ⟨δ, hδ, h1⟩ := h.exists_neck_eq_right k r
  obtain ⟨δ', hδ', h2⟩ := h.exists_mem_target_iff k
  have hr (x : R) : x ∈ a'.source := h.source_right ▸ mem_univ x
  refine ⟨min δ δ', lt_min hδ hδ', fun t ht y x hx => ?_⟩
  obtain ⟨ht1, ht2⟩ := lt_min_iff.1 ht
  obtain ⟨s, hs, h3⟩ := h1 t ((h2 t ht2 y).2.1 (hx ▸ a'.map_source (hr x))) (abs_lt.1 ht1).2
  exact ⟨s, hs, a'.injOn (hr _) (hr _) (hx.trans (h3 y))⟩

/-- **Automorphisms of the parts can be joined** if they are given by the same automorphisms of the
slices far out on the necks. -/
theorem exists_mem_automorphisms {U' : L → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hU' : U' ∈ F'.automorphisms)
    {U'' : R → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hU'' : U'' ∈ F''.automorphisms)
    {u : ∀ k, (K k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hu : ∀ k, u k ∈ (K k).bundle.automorphisms)
    (h1 : ∀ k, ∃ r, ∀ t > r, ∀ y : (K k).Slice, U' ((W'.endAt (.inl k)).map (t, y)) = u k y)
    (h2 : ∀ k, ∃ r, ∀ t > r, ∀ y : (K k).Slice, U'' ((W''.endAt (.inl k)).map (-t, y)) = u k y) :
    ∃ U ∈ F.automorphisms, (∀ x, U (a x) = U' x) ∧ (∀ x, U (a' x) = U'' x) ∧
      ∀ k, ∃ δ > 0, ∀ t, |t| < δ → ∀ y, U (c k (t, y)) = u k y := by
  obtain ⟨U, hl, hr, h0⟩ := h.exists_eq U' U'' u
  have h3 (k : η) : ∃ δ > 0, ∀ t, |t| < δ → ∀ y, U (c k (t, y)) = u k y := by
    obtain ⟨r, hr'⟩ := h1 k
    obtain ⟨δ, hδ, h3⟩ := h.exists_neck_eq_left k r
    obtain ⟨r', hr''⟩ := h2 k
    obtain ⟨δ', hδ', h4⟩ := h.exists_neck_eq_right k r'
    refine ⟨min δ δ', lt_min hδ hδ', fun t ht y => ?_⟩
    obtain ⟨ht1, ht2⟩ := lt_min_iff.1 ht
    rcases lt_trichotomy t 0 with h5 | rfl | h5
    · obtain ⟨s, hs, h6⟩ := h3 t (abs_lt.1 ht1).1 h5
      exact (congrArg U (h6 y)).trans ((hl _).trans (hr' s hs y))
    · exact h0 k y
    · obtain ⟨s, hs, h6⟩ := h4 t h5 (abs_lt.1 ht2).2
      exact (congrArg U (h6 y)).trans ((hr _).trans (hr'' s hs y))
  refine ⟨U, QuaternionBundle.exists_isBundleMap_one (fun x p q => ?_) fun x => ?_, hl, hr, h3⟩
  · obtain ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨k, y, rfl⟩ := h.exists_eq_or x
    · rw [hl]
      exact hU'.choose_spec.map_mul w p q
    · rw [hr]
      exact hU''.choose_spec.map_mul w p q
    · rw [h0]
      exact (hu k).choose_spec.map_mul y p q
  · obtain ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨k, y, rfl⟩ := h.exists_eq_or x
    · exact exists_isCoveredLift_conj h.agreesAlong_left.symm.isCovered hU'
        (fun z hz => (congrArg U (a.right_inv hz)).symm.trans (hl _))
        (a.map_source (h.source_left ▸ mem_univ w))
    · exact exists_isCoveredLift_conj h.agreesAlong_right.symm.isCovered hU''
        (fun z hz => (congrArg U (a'.right_inv hz)).symm.trans (hr _))
        (a'.map_source (h.source_right ▸ mem_univ w))
    · obtain ⟨δ, hδ, h3⟩ := h3 k
      let e := (c k).restrOpen {p | |p.1| < δ} (isOpen_lt continuous_fst.abs continuous_const)
      obtain ⟨b, hb⟩ := hu k
      refine exists_isCoveredLift_conj (j := e.symm) (F := (K k).bundle.cylinder)
        ((h.agreesAlong_neck k).of_eqOn (j' := e) (fun p hp => hp.1) fun _ _ => rfl).symm.isCovered
        ⟨_, hb.isTurn.cylinder.isBundleMap⟩ (fun z hz => ?_)
        (e.map_source (x := (0, y)) ⟨h.mem_source_neck k y, abs_zero.trans_lt hδ⟩)
      obtain ⟨p, hp, rfl⟩ : ∃ p ∈ e.source, e p = z := ⟨_, e.map_target hz, e.right_inv hz⟩
      exact (h3 p.1 hp.2 p.2).trans
        (congrArg (fun p : ℝ × (K k).Slice => u k p.2) (e.left_inv hp)).symm

/-- **Automorphisms of the parts can be joined up to gauge transformations** if they have the same
slices on the necks. -/
theorem exists_div_mem (hJ : ∀ g : ∀ k, (K k).Slice → ℍ[ℝ],
      (∀ k, g k ∈ (K k).bundle.gaugeGroup) → W'.AreJumps W'' g)
    {U' : L → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hU' : U' ∈ F'.automorphisms)
    {U'' : R → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hU'' : U'' ∈ F''.automorphisms)
    {u : ∀ k, (K k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (h1 : ∀ k, W'.HasSlice U' (.inl k) (u k))
    (h2 : ∀ k, W''.HasSlice U'' (.inl k) (u k)) :
    ∃ U ∈ F.automorphisms, (fun x => U (a x)) / U' ∈ F'.innerAutomorphisms ∧
      (fun x => U (a' x)) / U'' ∈ F''.innerAutomorphisms := by
  obtain ⟨C', hC', u', hu', h3⟩ : ∃ C' ∈ F'.innerAutomorphisms,
      ∃ u' : ∀ k, (K k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], (∀ k, W'.HasSlice U' (.inl k) (u' k)) ∧
        ∀ k, ∀ t > 1 / 4, ∀ y : (K k).Slice, (C' * U') ((W'.endAt (.inl k)).map (t, y)) = u' k y :=
    let ⟨C', hC', u', h3⟩ := W'.exists_hasSlice hU'
    ⟨C', hC', fun k => u' (.inl k), fun k => (h3 _).2.1, fun k t ht =>
      (h3 (.inl k)).2.2 t (ht.trans_eq (one_mul t).symm)⟩
  obtain ⟨C'', hC'', u'', hu'', h4⟩ : ∃ C'' ∈ F''.innerAutomorphisms,
      ∃ u'' : ∀ k, (K k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ],
        (∀ k, u'' k ∈ (K k).bundle.automorphisms ∧ W''.HasSlice U'' (.inl k) (u'' k)) ∧
          ∀ k, ∀ t > 1 / 4, ∀ y : (K k).Slice,
            (C'' * U'') ((W''.endAt (.inl k)).map (-t, y)) = u'' k y :=
    let ⟨C'', hC'', u'', h4⟩ := W''.exists_hasSlice hU''
    ⟨C'', hC'', fun k => u'' (.inl k), fun k => ⟨(h4 (.inl k)).1, (h4 (.inl k)).2.1⟩, fun k t ht =>
      (h4 (.inl k)).2.2 (-t) (ht.trans_eq ((neg_mul_neg 1 t).trans (one_mul t)).symm)⟩
  have h5 (k : η) : u' k / u'' k ∈ (K k).bundle.innerAutomorphisms := by
    have h5 : u' k / u k ∈ (K k).bundle.innerAutomorphisms := (hu' k).div_mem (h1 k)
    have h6 : u k / u'' k ∈ (K k).bundle.innerAutomorphisms := (h2 k).div_mem (hu'' k).2
    have h7 := mul_mem h5 h6
    rwa [div_mul_div_cancel] at h7
  choose g hg hgu using h5
  obtain ⟨v', hv', v'', hv'', w', w'', r, hw', hw'', h6, h7, h8⟩ := hJ g hg
  obtain ⟨B', hB', h9⟩ := F'.exists_mem_innerAutomorphisms (QuaternionBundle.inv_mem_gaugeGroup hv')
  obtain ⟨B'', hB'', h10⟩ :=
    F''.exists_mem_innerAutomorphisms (QuaternionBundle.inv_mem_gaugeGroup hv'')
  choose A hA hAw using fun k =>
    (K k).bundle.exists_mem_innerAutomorphisms (QuaternionBundle.inv_mem_gaugeGroup (hw'' (.inl k)))
  have h11 (k : η) (t : ℝ) (ht : t > max r (1 / 4)) (y : (K k).Slice) :
      (B' * (C' * U')) ((W'.endAt (.inl k)).map (t, y)) = A k y * u'' k y := by
    have h12 : v' ((W'.endAt (.inl k)).map (t, y)) = g k y * w'' (.inl k) y :=
      (h6 (.inl k) t y (((le_max_left r _).trans_lt ht).trans_eq (one_mul t).symm)).trans (h8 k y)
    refine LinearIsometryEquiv.ext fun q => (h9 _ _).trans (Eq.trans ?_ (hAw k y _).symm)
    have h13 : (C' * U') ((W'.endAt (.inl k)).map (t, y)) q = g k y * u'' k y q * (g k y)⁻¹ := by
      refine Eq.trans ?_ (hgu k y (u'' k y q))
      rw [h3 k t ((le_max_right r _).trans_lt ht) y]
      exact congrArg (u' k y) ((u'' k y).symm_apply_apply q).symm
    show (v' _)⁻¹ * (C' * U') _ q * (v' _)⁻¹⁻¹ = (w'' (.inl k) y)⁻¹ * u'' k y q * _
    rw [h12, h13]
    simp [mul_assoc, QuaternionBundle.ne_zero_of_mem_gaugeGroup (hg k) y]
  have h12 (k : η) (t : ℝ) (ht : t > max r (1 / 4)) (y : (K k).Slice) :
      (B'' * (C'' * U'')) ((W''.endAt (.inl k)).map (-t, y)) = A k y * u'' k y := by
    have h13 : v'' ((W''.endAt (.inl k)).map (-t, y)) = w'' (.inl k) y :=
      h7 (.inl k) (-t) y (((le_max_left r _).trans_lt ht).trans_eq
        ((neg_mul_neg 1 t).trans (one_mul t)).symm)
    refine LinearIsometryEquiv.ext fun q => (h10 _ _).trans (Eq.trans ?_ (hAw k y _).symm)
    rw [h13]
    exact congrArg (fun f : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] => (w'' (.inl k) y)⁻¹ * f q * (w'' (.inl k) y)⁻¹⁻¹)
      (h4 k t ((le_max_right r _).trans_lt ht) y)
  obtain ⟨U, hU, h13, h14, -⟩ := h.exists_mem_automorphisms
    (mul_mem (F'.innerAutomorphisms_le hB') (mul_mem (F'.innerAutomorphisms_le hC') hU'))
    (mul_mem (F''.innerAutomorphisms_le hB'') (mul_mem (F''.innerAutomorphisms_le hC'') hU''))
    (fun k => mul_mem ((K k).bundle.innerAutomorphisms_le (hA k)) (hu'' k).1)
    (fun k => ⟨_, h11 k⟩) fun k => ⟨_, h12 k⟩
  refine ⟨U, hU, ?_, ?_⟩
  · rw [funext h13, ← mul_assoc, mul_div_cancel_right]
    exact mul_mem hB' hC'
  · rw [funext h14, ← mul_assoc, mul_div_cancel_right]
    exact mul_mem hB'' hC''

omit [I₂.Boundaryless] [J.Boundaryless] in
/-- Automorphisms give automorphisms of the first part. -/
theorem comp_left_mem_automorphisms {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hU : U ∈ F.automorphisms) :
    (fun x => U (a x)) ∈ F'.automorphisms :=
  QuaternionBundle.conj_mem_automorphisms h.agreesAlong_left.isCovered h.source_left
    (fun _ _ _ => rfl) hU

omit [I₁.Boundaryless] [J.Boundaryless] in
/-- Automorphisms give automorphisms of the second part. -/
theorem comp_right_mem_automorphisms {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hU : U ∈ F.automorphisms) :
    (fun x => U (a' x)) ∈ F''.automorphisms :=
  QuaternionBundle.conj_mem_automorphisms h.agreesAlong_right.isCovered h.source_right
    (fun _ _ _ => rfl) hU

/-- **The slices of an automorphism** on both sides of a neck agree.  Near the middle of the neck it
is given by them, up to a section of length one. -/
theorem exists_hasSlice {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hU : U ∈ F.automorphisms) (k : η) :
    ∃ u ∈ (K k).bundle.automorphisms, W'.HasSlice (fun x => U (a x)) (.inl k) u ∧
      W''.HasSlice (fun x => U (a' x)) (.inl k) u ∧ ∃ v : ℝ × (K k).Slice → ℍ[ℝ], ∃ δ > 0,
        ∀ t, |t| < δ → ∀ y, (t, y) ∈ (c k).source ∧ (K k).bundle.cylinder.IsSmoothAt v (t, y) ∧
          ‖v (t, y)‖ = 1 ∧ ∀ q, U (c k (t, y)) q = v (t, y) * u y q * (v (t, y))⁻¹ := by
  obtain ⟨v, u, hu, δ, hδ, h1⟩ :=
    QuaternionBundle.exists_static_neck hU (h.agreesAlong_neck k) (h.mem_source_neck k)
  have h2 (t : ℝ) (ht : |t| < δ) : (fun y => U (c k (t, y))) / u ∈
      (K k).bundle.innerAutomorphisms :=
    ⟨fun y => v (t, y), ⟨MetricBundle.isSmooth_iff.2 fun y => (h1 t ht y).2.1.slice,
      fun y => (h1 t ht y).2.2.1⟩, fun y q => by
        refine ((h1 t ht y).2.2.2 ((u y).symm q)).trans ?_
        rw [LinearIsometryEquiv.apply_symm_apply]⟩
  obtain ⟨δ', hδ', h3⟩ := h.exists_neck_eq_left k (1 / 4)
  obtain ⟨δ'', hδ'', h4⟩ := h.exists_neck_eq_right k (1 / 4)
  obtain ⟨t, ht, ht'⟩ := exists_between (lt_min hδ (lt_min hδ' hδ''))
  simp only [lt_min_iff] at ht'
  refine ⟨u, hu, ?_, ?_, v, δ, hδ, h1⟩
  · obtain ⟨s, hs, h5⟩ := h3 (-t) (neg_lt_neg ht'.2.1) (neg_lt_zero.2 ht)
    refine .of_div_mem (h.comp_left_mem_automorphisms hU) (hs.trans_eq (one_mul s).symm) ?_
    have h6 := h2 (-t) (by rw [abs_neg, abs_of_pos ht]; exact ht'.1)
    rwa [funext fun y => congrArg U (h5 y)] at h6
  · obtain ⟨s, hs, h5⟩ := h4 t ht ht'.2.2
    refine .of_div_mem (h.comp_right_mem_automorphisms hU)
      (hs.trans_eq ((neg_mul_neg 1 s).trans (one_mul s)).symm) ?_
    have h6 := h2 t (by rw [abs_of_pos ht]; exact ht'.1)
    rwa [funext fun y => congrArg U (h5 y)] at h6

end IsJoin

end FurtherProofs.Orbifold
