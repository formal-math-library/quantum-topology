/-
The parts between walls in two four-orbifolds which correspond to each other.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.Metrics
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderIdentification
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Isometry
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.LocalIsometry
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Carried
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Identification
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.Passage
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.Replicas

/-!
# Parts between walls which correspond

If two four-orbifolds with bundles are the same up to a compact set and walls in them correspond to
each other, then the parts between the walls are equivalent, and the ends at the walls correspond.

## Main results

* `FurtherProofs.Orbifold.IsPiece.exists_isIdentification_subtype`: the bundle of a piece, far
  from the walls.
* `FurtherProofs.Orbifold.IsPiece.exists_isEquivalence`: pieces between walls.
* `FurtherProofs.Orbifold.WallPart.exists_isEquivalence`: parts between walls.
-/

open scoped Manifold Quaternion Topology
open Set TopologicalSpace

noncomputable section

namespace FurtherProofs.Orbifold

section Piece

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {M' : Type*} [TopologicalSpace M'] [OrbifoldSpace I M']
  {T : MetricFrame I M 4} {T' : MetricFrame I M' 4} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {κ : Type*} {N : κ → SliceDatum J}
  {ε : κ → ℝ} {r : ℝ}

/-- The points of a piece which do not lie near a wall. -/
private theorem IsPiece.sign_mul_place_le {w : ∀ k, Wall F (N k) r} {O : Opens M}
    {T₁ : MetricFrame I O 4} {F₁ : QuaternionBundle T₁} {W : F₁.Ends N ε} (h : IsPiece w W) {x : O}
    {k : κ} (hx : (x : M) ∉ (w k).core) : ε k * (w k).place x ≤ -(r + 4) := by
  have h1 := h.mem_iff.1 x.2 k
  have h2 : ¬|(w k).place x| < r + 4 := fun h2 =>
    hx ((w k).target_subset ((w k).mem_target_iff.2 h2))
  rcases mul_self_eq_one_iff.1 (W.sign_mul_self k) with h3 | h3 <;> rw [h3] at h1 ⊢ <;>
    by_contra! h4 <;> refine h2 (abs_lt.2 ⟨?_, ?_⟩) <;> linarith

/-- Near a point of a piece which does not lie near the walls, the bundle is the given one. -/
theorem IsPiece.exists_isIdentification_subtype [Finite κ] [T2Space M]
    {w : ∀ k, Wall F (N k) r} {O : Opens M} {T₁ : MetricFrame I O 4} {F₁ : QuaternionBundle T₁}
    {W : F₁.Ends N ε} (h : IsPiece w W) (hr : 0 ≤ r) {x : O} (hx : ∀ k, (x : M) ∉ (w k).core) :
    ∃ l : OpenPartialHomeomorph O M, x ∈ l.source ∧ (∀ z ∈ l.source, l z = z) ∧
      F₁.toMetricBundle.IsIdentification F.toMetricBundle l := by
  obtain ⟨G, l, -, h1, h2, h3, h4⟩ := h.exists_isIdentification
  have hO : IsOpen {z : M | ∀ k, z ∉ (w k).core} := by
    rw [show {z : M | ∀ k, z ∉ (w k).core} = ⋂ k, (w k).coreᶜ by ext; simp]
    exact isOpen_iInter_of_finite fun k => (w k).isCompact_core.isClosed.isOpen_compl
  have hxl : x ∈ l.source := h2.superset fun k =>
    (h.sign_mul_place_le (hx k)).trans_lt (by linarith)
  refine ⟨l.trans (OpenPartialHomeomorph.ofSet _ hO), ⟨hxl, ?_⟩, fun z hz => h3 z hz.1,
    h4.trans ?_⟩
  · show l x ∈ {z : M | ∀ k, z ∉ (w k).core}
    rw [h3 x hxl]
    exact hx
  · exact (F.toMetricBundle.isIdentification_stretch hO fun z hz => h1 z hz).symm

/-- **The parts between walls which correspond** are equivalent. -/
theorem IsPiece.exists_isEquivalence [Finite κ] [T2Space M] [T2Space M']
    {i : OpenPartialHomeomorph M' M} {U : M' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {K : Set M'} {G : T'.Stretch}
    {w : ∀ k, Wall F (N k) r} {w' : ∀ k, Wall F' (N k) r}
    {O : Opens M} {T₁ : MetricFrame I O 4} {F₁ : QuaternionBundle T₁} {W : F₁.Ends N ε}
    {O' : Opens M'} {T₁' : MetricFrame I O' 4} {F₁' : QuaternionBundle T₁'} {W' : F₁'.Ends N ε}
    (h' : IsPiece w' W') (h : IsPiece w W) (hF : F'.IsReplica F i U K G)
    (hw : ∀ k, (w' k).IsReplica (w k) i K) (hs : ∀ x : O', (x : M') ∈ i.source)
    (ht : ∀ x : O, (x : M) ∈ i.target) (hr : 0 ≤ r) :
    ∃ (j : OpenPartialHomeomorph O' O) (G' : T₁'.Stretch),
      F₁'.IsEquivalence F₁ j (fun x => U x) {x | (x : M') ∈ K} ∧
      (∀ x, (j x : M) = i x) ∧ (∀ x, G'.toFun x = G.toFun x) ∧
      (T₁'.stretch G').IsIsometry T₁ j ∧
      ∀ k t y, 0 < ε k * t → j ((W'.endAt k).map (t, y)) = (W.endAt k).map (t, y) := by
  have hmul (k : κ) : ε k * ε k = 1 := W.sign_mul_self k
  -- the places
  have hp {x : M'} (hx : x ∈ i.source) (k : κ) {c : ℝ} (h1 : -(r + 4) < c) (h2 : c ≤ r + 4) :
      ε k * (w k).place (i x) < c ↔ ε k * (w' k).place x < c := by
    have h3 := (hw k).min_place hx
    rcases mul_self_eq_one_iff.1 (hmul k) with h4 | h4 <;> rw [h4] <;>
      rcases min_cases ((w k).place (i x)) (r + 4) with h5 | h5 <;>
        rcases min_cases ((w' k).place x) (r + 4) with h6 | h6 <;> constructor <;> intro h7 <;>
          linarith
  have hm {x : M'} (hx : x ∈ i.source) : i x ∈ O ↔ x ∈ O' := by
    rw [h.mem_iff, h'.mem_iff]
    exact forall_congr' fun k => hp hx k (by linarith) (by linarith)
  -- the map
  let e : O' ≃ₜ O :=
    { toFun := fun x => ⟨i x, (hm (hs x)).2 x.2⟩
      invFun := fun y => ⟨i.symm y, (hm (i.map_target (ht y))).1 (by
        rw [i.right_inv (ht y)]
        exact y.2)⟩
      left_inv := fun x => Subtype.ext (i.left_inv (hs x))
      right_inv := fun y => Subtype.ext (i.right_inv (ht y))
      continuous_toFun := (i.continuousOn.comp_continuous continuous_subtype_val hs).subtype_mk _
      continuous_invFun :=
        (i.symm.continuousOn.comp_continuous continuous_subtype_val ht).subtype_mk _ }
  have hend (k : κ) {t : ℝ} (y : (N k).Slice) (h1 : 0 < ε k * t) :
      e ((W'.endAt k).map (t, y)) = (W.endAt k).map (t, y) := Subtype.ext <| by
    show i ((W'.endAt k).map (t, y)) = _
    have h2 := hs ((W'.endAt k).map (t, y))
    rw [h'.coe_map k (t, y) h1] at h2 ⊢
    rw [h.coe_map k (t, y) h1]
    exact (hw k).map_eq ((w' k).sign_mul_mem_source hr (hmul k) h1 y) h2
  have hK : IsClosed K := hF.isCompact.isClosed
  have hKi : interior Kᶜ = Kᶜ := hK.isOpen_compl.interior_eq
  -- off the compact set
  have hid (x : O') (hx : (x : M') ∉ K) : ∃ l : OpenPartialHomeomorph O' O,
      F₁'.toMetricBundle.IsIdentification F₁.toMetricBundle l ∧ x ∈ l.source ∧ e =ᶠ[𝓝 x] l := by
    by_cases hc : ∀ k, ε k * (w' k).place x < r + 1
    · obtain ⟨G₂, i₂, a1, a2, a3, a4, a5⟩ := h'.exists_isIdentification
      obtain ⟨G₁, i₁, b1, b2, b3, b4, b5⟩ := h.exists_isIdentification
      have hG {z : M'} (hz : z ∈ i.source) : G₁.toFun (i z) = G₂.toFun z := by
        by_cases h1 : ∃ k, z ∈ (w' k).core
        · obtain ⟨k, h1⟩ := h1
          rw [a1 k z h1, b1 k _ (((hw k).mem_core_iff hz).2 h1), (hw k).metric_eq hz]
        · push Not at h1
          rw [a2 z h1, b2 _ fun k hk => h1 k (((hw k).mem_core_iff hz).1 hk)]
      have h1 : x ∈ i₂.source := a3.superset hc
      have h2 : e x ∈ i₁.source := b3.superset fun k =>
        (hp (hs x) k (by linarith) (by linarith)).2 (hc k)
      refine ⟨i₂.trans ((i.restr Kᶜ).trans i₁.symm), a5.trans
        ((hF.isIdentification.stretch fun z hz => hG hz.1).trans b5.symm), ⟨h1, ?_⟩, ?_⟩
      · show i₂ x ∈ (i.source ∩ interior Kᶜ) ∩ i ⁻¹' i₁.target
        rw [a4 x h1, hKi]
        refine ⟨⟨hs x, hx⟩, ?_⟩
        show (e x : M) ∈ i₁.target
        exact b4 _ h2 ▸ i₁.map_source h2
      · filter_upwards [i₂.open_source.mem_nhds h1,
          e.continuous.continuousAt.preimage_mem_nhds (i₁.open_source.mem_nhds h2)] with z hz hz'
        show _ = i₁.symm (i (i₂ z))
        rw [a4 z hz]
        exact (i₁.left_inv hz').symm.trans (congrArg i₁.symm (b4 _ hz'))
    · push Not at hc
      obtain ⟨k, hk⟩ := hc
      have h1 : x ∈ (W'.endAt k).map.target := (h'.mem_target_iff k hr).2 (by linarith)
      refine ⟨(W'.endAt k).map.symm.trans (W.endAt k).map,
        (W'.endAt k).isIdentification.symm.trans (W.endAt k).isIdentification, ⟨h1, ?_⟩, ?_⟩
      · exact ((W.endAt k).mem_source_map _).2 (((W'.endAt k).mem_source_map _).1
          ((W'.endAt k).map.map_target h1))
      · filter_upwards [(W'.endAt k).map.open_target.mem_nhds h1] with z hz
        have h2 := hend k ((W'.endAt k).map.symm z).2 (((W'.endAt k).mem_source_map _).1
          ((W'.endAt k).map.map_target hz))
        exact (congrArg e ((W'.endAt k).map.right_inv hz)).symm.trans h2
  -- near the compact set
  have hnear (x : O') (hx : (x : M') ∈ K) : ∃ (l' : OpenPartialHomeomorph O' M')
      (l : OpenPartialHomeomorph O M), x ∈ l'.source ∧ e x ∈ l.source ∧
        (∀ z ∈ l'.source, l' z = z) ∧ (∀ z ∈ l.source, l z = z) ∧
          F₁'.toMetricBundle.IsIdentification F'.toMetricBundle l' ∧
            F₁.toMetricBundle.IsIdentification F.toMetricBundle l := by
    have h1 (k : κ) : (x : M') ∉ (w' k).core := disjoint_left.1 (hw k).disjoint_core hx
    obtain ⟨l', h2, h3, h4⟩ := h'.exists_isIdentification_subtype hr h1
    obtain ⟨l, h5, h6, h7⟩ := h.exists_isIdentification_subtype hr (x := e x) fun k hk =>
      h1 k (((hw k).mem_core_iff (hs x)).1 hk)
    exact ⟨l', l, h2, h5, h3, h6, h4, h7⟩
  have hnear' {x : O'} {l' : OpenPartialHomeomorph O' M'} {l : OpenPartialHomeomorph O M}
      (h1 : x ∈ l'.source) (h2 : e x ∈ l.source) (h3 : ∀ z ∈ l'.source, l' z = z)
      (h4 : ∀ z ∈ l.source, l z = z) : x ∈ (l'.trans (i.trans l.symm)).source ∧
        l'.trans (i.trans l.symm) =ᶠ[𝓝 x] e := by
    refine ⟨⟨h1, ?_⟩, ?_⟩
    · show l' x ∈ i.source ∩ i ⁻¹' l.target
      rw [h3 x h1]
      refine ⟨hs x, ?_⟩
      show (e x : M) ∈ l.target
      exact h4 _ h2 ▸ l.map_source h2
    · filter_upwards [l'.open_source.mem_nhds h1,
        e.continuous.continuousAt.preimage_mem_nhds (l.open_source.mem_nhds h2)] with z hz hz'
      show l.symm (i (l' z)) = _
      rw [h3 z hz]
      exact (congrArg l.symm (h4 _ hz')).symm.trans (l.left_inv hz')
  -- the metric
  obtain ⟨G', hG'⟩ : ∃ G' : T₁'.Stretch, ∀ x, G'.toFun x = G.toFun x := by
    obtain ⟨G₂, i₂, a1, a2, a3, a4, a5⟩ := h'.exists_isIdentification
    have h1 {x : O'} (hx : (x : M') ∈ K) : x ∈ i₂.source := a3.superset fun k =>
      (h'.sign_mul_place_le (disjoint_left.1 (hw k).disjoint_core hx)).trans_lt (by linarith)
    have h2 {z : M'} (hz : z ∈ i₂.target) : (i₂.symm z : M') = z :=
      (a4 _ (i₂.map_target hz)).symm.trans (i₂.right_inv hz)
    obtain ⟨G', h3, h4⟩ := a5.toIsIdentification.symm.exists_stretch
      ⟨G.toFun, G.det_pos, G.contMDiffOn⟩ (C := {x : O' | (x : M') ∈ K})
      (hK.preimage continuous_subtype_val) (fun x hx => h1 hx) fun z hz hz' =>
        hF.metric_eq_one fun hzK => hz' (show (i₂.symm z : M') ∈ K from (h2 hz).symm ▸ hzK)
    refine ⟨G', fun x => ?_⟩
    by_cases hx : (x : M') ∈ K
    · have h5 := h3 _ (i₂.map_source (h1 hx))
      rw [i₂.left_inv (h1 hx), a4 _ (h1 hx)] at h5
      exact h5
    · rw [h4 x hx, hF.metric_eq_one hx]
  have hiso : (T₁'.stretch G').IsIsometry T₁ e.toOpenPartialHomeomorph := by
    refine .of_forall fun x _ => ?_
    by_cases hx : (x : M') ∈ K
    · obtain ⟨l', l, h1, h2, h3, h4, h5, h6⟩ := hnear x hx
      refine ⟨_, (hnear' h1 h2 h3 h4).1, (hnear' h1 h2 h3 h4).2, ?_⟩
      have h7 : (F₁'.stretch G').toMetricBundle.IsIdentification (F'.stretch G).toMetricBundle l' :=
        h5.stretch fun z hz => by rw [h3 z hz, hG']
      exact h7.toIsIdentification.isIsometry.trans
        (hF.isIsometry.trans h6.symm.toIsIdentification.isIsometry)
    · obtain ⟨l, h1, h2, h3⟩ := hid x hx
      have h4 : IsOpen {z : O' | (z : M') ∉ K} := hK.isOpen_compl.preimage continuous_subtype_val
      have h5 := F₁'.toMetricBundle.isIdentification_stretch (G := G') h4 fun z hz =>
        (hG' z).trans (hF.metric_eq_one hz)
      exact ⟨(OpenPartialHomeomorph.ofSet _ h4).symm.trans l, ⟨hx, h2⟩, h3.symm,
        (h5.symm.trans h1).toIsIdentification.isIsometry⟩
  refine ⟨e.toOpenPartialHomeomorph, G', ⟨rfl, rfl, ?_, ?_, fun x => hF.map_mul x, ?_, ?_,
    fun hx => hF.lift_eq hx⟩, fun _ => rfl, hG', hiso, fun k t y h1 => hend k y h1⟩
  · have h1 := (F₁'.toMetricBundle.isIdentification_refl.toIsIdentification.isPositive.stretch
      G').symm.trans hiso.isPositive
    rwa [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_trans] at h1
  · refine .of_forall fun x _ => ?_
    by_cases hx : (x : M') ∈ K
    · obtain ⟨l', l, h1, h2, h3, h4, h5, h6⟩ := hnear x hx
      refine ⟨_, ?_, _, (hnear' h1 h2 h3 h4).1, (hnear' h1 h2 h3 h4).2,
        h5.isCovered.trans (hF.isCovered.trans h6.symm.isCovered)⟩
      filter_upwards [l'.open_source.mem_nhds h1] with z hz
      rw [h3 z hz]
      rfl
    · obtain ⟨l, h1, h2, h3⟩ := hid x hx
      refine ⟨_, ?_, l, h2, h3.symm, h1.isCovered⟩
      filter_upwards [(hK.isOpen_compl.preimage continuous_subtype_val).mem_nhds hx] with z hz
        using (hF.lift_eq hz).symm
  · refine Topology.IsEmbedding.subtypeVal.isCompact_iff.2 ?_
    have h1 : Subtype.val '' {x : O' | (x : M') ∈ K} =
        K ∩ ⋂ k, {x | ε k * (w' k).place x ≤ -(r + 4)} := by
      ext x
      refine ⟨?_, fun hx => ?_⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨hx, mem_iInter.2 fun k =>
          h'.sign_mul_place_le (disjoint_left.1 (hw k).disjoint_core hx)⟩
      · exact ⟨⟨x, h'.mem_iff.2 fun k => (mem_iInter.1 hx.2 k).trans_lt (by linarith)⟩, hx.1, rfl⟩
    rw [h1]
    exact hF.isCompact.inter_right (isClosed_iInter fun k =>
      isClosed_le (continuous_const.mul (w' k).continuous_place) continuous_const)
  · refine .of_forall_exists fun x hx => ?_
    exact hid x (interior_subset hx.2)

end Piece

variable {M : Type} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {F : QuaternionBundle T} {M' : Type} [TopologicalSpace M'] [T2Space M'] [MeasurableSpace M']
  [BorelSpace M'] [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M']
  {T' : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M' 4} {F' : QuaternionBundle T'} {r : ℝ}
  {i : OpenPartialHomeomorph M' M} {U : M' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {K : Set M'} {G : T'.Stretch}
  {κ : Type} [Finite κ] {N : κ → SliceDatum (𝓡 3)} {ε : κ → ℝ} {w : ∀ k, Wall F (N k) r}
  {w' : ∀ k, Wall F' (N k) r}

/-- **The parts between walls which correspond** are equivalent. -/
theorem WallPart.exists_isEquivalence (X' : WallPart w' ε) (X : WallPart w ε)
    (hF : F'.IsReplica F i U K G) (hw : ∀ k, (w' k).IsReplica (w k) i K)
    (hs : ∀ x : X'.part, (x : M') ∈ i.source) (ht : ∀ x : X.part, (x : M) ∈ i.target) (hr : 0 ≤ r) :
    ∃ (j : OpenPartialHomeomorph X'.part X.part) (G' : X'.frame.Stretch),
      X'.bundle.IsEquivalence X.bundle j (fun x => U x) {x | (x : M') ∈ K} ∧
      (∀ x, (j x : M) = i x) ∧ (∀ x, G'.toFun x = G.toFun x) ∧
      (X'.frame.stretch G').IsIsometry X.frame j ∧
      ∀ k t y, 0 < ε k * t → j ((X'.ends.endAt k).map (t, y)) = (X.ends.endAt k).map (t, y) :=
  X'.isPiece.exists_isEquivalence X.isPiece hF hw hs ht hr

end FurtherProofs.Orbifold
