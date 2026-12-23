/-
Isomorphisms of bundles over joined four-orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.CarriedChange
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SameFrames
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.JoinedBundle

/-!
# Isomorphisms of joined bundles

Let two bundles over a four-orbifold consist of bundles over the same two parts.  Isomorphisms of
the bundles over the parts which are the identity on the neck are an isomorphism of the whole
bundles.

## Main result

* `FurtherProofs.Orbifold.IsJoin.exists_isBundleMap`
-/

open scoped Manifold Quaternion Topology
open Set TopologicalSpace
open FurtherProofs.PropertyP (FormSpace)

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M L R : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [TopologicalSpace L] [OrbifoldSpace I L]
  [TopologicalSpace R] [OrbifoldSpace I R] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {η κ κ' : Type*} {B : η → SliceDatum J} {N : κ → SliceDatum J}
  {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ} {T T' : MetricFrame I M 4}
  {T₁ T₁' : MetricFrame I L 4} {T₂ T₂' : MetricFrame I R 4} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {F₁ : QuaternionBundle T₁} {F₁' : QuaternionBundle T₁'}
  {F₂ : QuaternionBundle T₂} {F₂' : QuaternionBundle T₂'}
  {W₁ : F₁.Ends (Sum.elim B N) (Sum.elim (fun _ => 1) ε)}
  {W₁' : F₁'.Ends (Sum.elim B N) (Sum.elim (fun _ => 1) ε)}
  {W₂ : F₂.Ends (Sum.elim B N') (Sum.elim (fun _ => -1) ε')}
  {W₂' : F₂'.Ends (Sum.elim B N') (Sum.elim (fun _ => -1) ε')} {a : OpenPartialHomeomorph L M}
  {a' : OpenPartialHomeomorph R M} {c : ∀ k, OpenPartialHomeomorph (ℝ × (B k).Slice) M}
  {O : Opens M}

omit [I.Boundaryless] in
/-- Isomorphisms of the parts are isomorphisms where the parts lie. -/
private theorem exists_isCovered_part (h : F₁.AgreesAlong F.toMetricBundle a)
    (h' : F₁'.AgreesAlong F'.toMetricBundle a) (ha : a.source = univ) {O₁ : Opens L}
    (hO₁ : ∀ x, x ∈ O₁ ↔ a x ∈ O) {U₁ : L → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b₁ : L → FormSpace}
    (h₁ : F₁'.IsBundleMap F₁ (.ofSet O₁ O₁.isOpen) U₁ (fun _ => 1) b₁) {y : M} (hy : y ∈ O)
    (hya : y ∈ a.target) : ∃ j' : OpenPartialHomeomorph M M, y ∈ j'.source ∧
      j' =ᶠ[𝓝 y] OpenPartialHomeomorph.ofSet (O : Set M) O.isOpen ∧
        F'.toMetricBundle.IsCovered F.toMetricBundle j' fun y => U₁ (a.symm y) := by
  have h1 := h'.symm.isCovered.trans (h₁.isCovered.trans h.isCovered)
  refine ⟨_, ?_, ?_, h1⟩
  · have h2 : a.symm y ∈ O₁ := (hO₁ _).2 (by rwa [a.right_inv hya])
    exact ⟨hya, h2, ha ▸ mem_univ _⟩
  · filter_upwards [a.open_target.mem_nhds hya] with z hz using a.right_inv hz

/-- **Isomorphisms of the parts** which are the identity on the neck may be joined. -/
theorem IsJoin.exists_isBundleMap (h : IsJoin F W₁ W₂ a a' c) (h' : IsJoin F' W₁' W₂' a a' c)
    (hT : T'.IsIdentification T (.refl M)) {O₁ : Opens L} (hO₁ : ∀ x, x ∈ O₁ ↔ a x ∈ O)
    {O₂ : Opens R} (hO₂ : ∀ x, x ∈ O₂ ↔ a' x ∈ O) {U₁ : L → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b₁ : L → FormSpace}
    (h₁ : F₁'.IsBundleMap F₁ (.ofSet O₁ O₁.isOpen) U₁ (fun _ => 1) b₁)
    {U₂ : R → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b₂ : R → FormSpace}
    (h₂ : F₂'.IsBundleMap F₂ (.ofSet O₂ O₂.isOpen) U₂ (fun _ => 1) b₂) {r : ℝ}
    (hU₁ : ∀ k, ∀ t > r, ∀ y, U₁ ((W₁.endAt (.inl k)).map (t, y)) = .refl ℝ ℍ[ℝ])
    (hU₂ : ∀ k, ∀ t > r, ∀ y, U₂ ((W₂.endAt (.inl k)).map (-t, y)) = .refl ℝ ℍ[ℝ]) :
    ∃ (U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (b : M → FormSpace),
      F'.IsBundleMap F (.ofSet O O.isOpen) U (fun _ => 1) b ∧
        (∀ x, lift x ∈ (regular : Set (Cover I L)) → U (a x) = U₁ x) ∧
          ∀ x, lift x ∈ (regular : Set (Cover I R)) → U (a' x) = U₂ x := by
  classical
  let U₀ (y : M) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] := if y ∈ a.target then U₁ (a.symm y) else
    if y ∈ a'.target then U₂ (a'.symm y) else .refl ℝ ℍ[ℝ]
  have hl {y : M} (hy : y ∈ a.target) : U₀ y = U₁ (a.symm y) := if_pos hy
  have hr {y : M} (hy : y ∈ a'.target) : U₀ y = U₂ (a'.symm y) :=
    (if_neg (disjoint_right.1 h.disjoint hy)).trans (if_pos hy)
  have hmul (y : M) (p q : ℍ[ℝ]) : U₀ y (p * q) = U₀ y p * U₀ y q := by
    by_cases hy : y ∈ a.target
    · rw [hl hy, h₁.map_mul]
    · by_cases hy' : y ∈ a'.target
      · rw [hr hy', h₂.map_mul]
      · simp only [U₀, if_neg hy, if_neg hy']
        rfl
  have hUa (x : L) : U₀ (a x) = U₁ x := by
    have hx : x ∈ a.source := h.source_left ▸ mem_univ x
    rw [hl (a.map_source hx), a.left_inv hx]
  have hUa' (x : R) : U₀ (a' x) = U₂ x := by
    have hx : x ∈ a'.source := h.source_right ▸ mem_univ x
    rw [hr (a'.map_source hx), a'.left_inv hx]
  -- near the slices between the parts it is the identity
  have hUc (k : η) (y : (B k).Slice) : ∀ᶠ p in 𝓝 ((0, y) : ℝ × (B k).Slice),
      U₀ (c k p) = .refl ℝ ℍ[ℝ] := by
    obtain ⟨r₁, hr₁⟩ := h.exists_neck_left k
    obtain ⟨r₂, hr₂⟩ := h.exists_neck_right k
    have h1 : ∀ᶠ u : ℝ in 𝓝 0, |u| < (1 + (|r| + |r₁| + |r₂|))⁻¹ :=
      continuous_abs.tendsto' 0 0 abs_zero |>.eventually (gt_mem_nhds (by positivity))
    filter_upwards [(continuous_fst.tendsto ((0, y) : ℝ × (B k).Slice)).eventually h1] with p hp
    obtain ⟨u, z⟩ := p
    have h2 (hu : 0 < |u|) : |r| + |r₁| + |r₂| < |u|⁻¹ - 1 := by
      have h3 := (lt_inv_comm₀ hu (by positivity)).1 hp
      linarith
    rcases lt_trichotomy u 0 with h0 | rfl | h0
    · have h3 := h2 (abs_pos.2 h0.ne)
      rw [abs_of_neg h0] at h3
      have h4 := hr₁ ((-u)⁻¹ - 1) (by linarith [le_abs_self r₁, abs_nonneg r, abs_nonneg r₂]) z
      rw [add_sub_cancel, inv_inv, neg_neg] at h4
      rw [h4, hUa]
      exact hU₁ k _ (by linarith [le_abs_self r, abs_nonneg r₁, abs_nonneg r₂]) z
    · have h3 : c k (0, z) ∈ (a.target ∪ a'.target)ᶜ := h.compl_eq ▸ mem_iUnion.2 ⟨k, z, rfl⟩
      simp only [U₀, if_neg fun h => h3 (.inl h), if_neg fun h => h3 (.inr h)]
    · have h3 := h2 (abs_pos.2 h0.ne')
      rw [abs_of_pos h0] at h3
      have h4 := hr₂ (u⁻¹ - 1) (by linarith [le_abs_self r₂, abs_nonneg r, abs_nonneg r₁]) z
      rw [add_sub_cancel, inv_inv] at h4
      rw [h4, hUa']
      exact hU₂ k _ (by linarith [le_abs_self r, abs_nonneg r₁, abs_nonneg r₂]) z
  have hc : F'.toMetricBundle.IsCovered F.toMetricBundle (.ofSet O O.isOpen) U₀ := by
    refine .of_forall fun y hy => ?_
    by_cases hya : y ∈ a.target
    · refine ⟨_, ?_, exists_isCovered_part h.agreesAlong_left h'.agreesAlong_left h.source_left hO₁
        h₁ hy hya⟩
      filter_upwards [a.open_target.mem_nhds hya] with z hz using (hl hz).symm
    by_cases hya' : y ∈ a'.target
    · refine ⟨_, ?_, exists_isCovered_part h.agreesAlong_right h'.agreesAlong_right
        h.source_right hO₂ h₂ hy hya'⟩
      filter_upwards [a'.open_target.mem_nhds hya'] with z hz using (hr hz).symm
    have h1 : y ∈ ⋃ k, range fun y => c k (0, y) := h.compl_eq ▸ fun h => h.elim hya hya'
    obtain ⟨k, z, rfl⟩ := mem_iUnion.1 h1
    have hs := h.mem_source_neck k z
    have h2 := ((h'.agreesAlong_neck k).symm.trans (h.agreesAlong_neck k)).isCovered
    refine ⟨_, ?_, _, ?_, ?_, h2⟩
    · rw [← (c k).map_nhds_eq hs]
      exact (hUc k z).mono fun p hp => hp.symm
    · exact ⟨(c k).map_source hs, (c k).map_target ((c k).map_source hs)⟩
    · filter_upwards [(c k).open_target.mem_nhds ((c k).map_source hs)] with w hw
        using (c k).right_inv hw
  obtain ⟨U, b, hb, hU⟩ := ((hT.restrOpen O.isOpen).of_eqOnSource (i := .ofSet O O.isOpen)
    ⟨(univ_inter _).symm, fun _ _ => rfl⟩).exists_isBundleMap hmul hc
  have hU' (y : M) (hy : lift y ∈ (regular : Set (Cover I M))) :
      (O : Set M).piecewise U U₀ y = U₀ y := by
    by_cases hyO : y ∈ (O : Set M)
    · rw [piecewise_eq_of_mem _ _ _ hyO, hU y hyO hy]
    · rw [piecewise_eq_of_notMem _ _ _ hyO]
  obtain ⟨b', hb'⟩ := QuaternionBundle.exists_isBundleMap_of_forall
    (U := (O : Set M).piecewise U U₀) (F := F') (G := F) (j := .ofSet O O.isOpen) (fun y p q => by
      by_cases hyO : y ∈ (O : Set M)
      · rw [piecewise_eq_of_mem _ _ _ hyO, hb.map_mul]
      · rw [piecewise_eq_of_notMem _ _ _ hyO, hmul])
    fun y hy => ⟨_, _, _, _, hb, hy, rfl, fun z hz => ⟨hz, rfl, piecewise_eq_of_mem _ _ _ hz⟩⟩
  refine ⟨_, b', hb', fun x hx => (hU' _ ?_).trans (hUa x), fun x hx => (hU' _ ?_).trans (hUa' x)⟩
  · obtain ⟨e, W, he⟩ := h.agreesAlong_left.isCovered x (h.source_left ▸ mem_univ x)
    exact he.apply_lift ▸ (he.mem_regular_iff he.lift_mem_source).2 hx
  · obtain ⟨e, W, he⟩ := h.agreesAlong_right.isCovered x (h.source_right ▸ mem_univ x)
    exact he.apply_lift ▸ (he.mem_regular_iff he.lift_mem_source).2 hx

end FurtherProofs.Orbifold
