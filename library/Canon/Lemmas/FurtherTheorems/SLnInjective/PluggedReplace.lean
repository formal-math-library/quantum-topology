/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.FurtherTheorems.SLnInjective.FillTangle
import Canon.Lemmas.FurtherTheorems.SLnInjective.PluggedMember
import Canon.Lemmas.FurtherTheorems.SLnInjective.TanglePictures
import Canon.Lemmas.FurtherTheorems.SLnInjective.WebGluing
import Canon.Lemmas.Tangle.Components
import Canon.Lemmas.Tangle.FramedProductIsotopy

/-!
# Replacing a plugged tangle

A plain framed tangle which is plugged into a web can be taken out, and any other plain framed
tangle with the same ends can be plugged in instead.

## Main results

* `FurtherTheorems.SLnInjective.SameEnds.exists_collar`: plain tangles with the same ends are equal
  near the faces of the box.
* `FurtherTheorems.SLnInjective.IsPlugged.exists_replace`: the web with the other tangle.
-/

open scoped Manifold ContDiff Topology
open Set Filter Skein TangleB

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {a c : ℕ}

/-- Near the two faces the framed points of a plain tangle are those of every plain tangle with the
same ends. -/
theorem SameEnds.exists_collar {a' c' : ℕ} {T : FramedTangleB a c} {T' : FramedTangleB a' c'}
    (h : SameEnds T T') (hT : IsPlain T) (hT' : IsPlain T') : ∃ ρ > 0, ∀ x ∈ tanglePicture T,
      x.1 0 < ρ ∨ T.height - ρ < x.1 0 → x ∈ tanglePicture T' := by
  have key : ∀ z₀ : ℝ, z₀ = 0 ∨ z₀ = T.height → (∀ x v, ((x, 0, z₀), v) ∈ T.orientedCarrier →
      ((x, 0, z₀), v) ∈ T'.orientedCarrier) → ∃ ρ > 0, ∀ p v f : ℝ × ℝ × ℝ,
      (p, v) ∈ T.orientedCarrier → (p, f) ∈ T.framing → |p.2.2 - z₀| < ρ →
        (p, v) ∈ T'.orientedCarrier ∧ (p, f) ∈ T'.framing := by
    intro z₀ hz₀ hends
    have hz₀' : z₀ = 0 ∨ z₀ = T'.height := hz₀.imp_right fun h1 => h1.trans h.height
    obtain ⟨ε, hε, -, -, h1⟩ := hT.straight.exists_collar hT.vertical.deriv_ends hz₀
    obtain ⟨ε', hε', -, h2, -⟩ := hT'.straight.exists_collar hT'.vertical.deriv_ends hz₀'
    obtain ⟨r, hr, h3⟩ := hT.blackboard.exists_pos_forall_mem_framing
    obtain ⟨r', hr', h4⟩ := hT'.blackboard.exists_pos_forall_mem_framing
    refine ⟨min (min ε ε') (min r r'), by positivity, fun p v f hv hf hp => ?_⟩
    obtain ⟨⟨hp1, hp2⟩, hp3, hp4⟩ := And.imp lt_min_iff.1 lt_min_iff.1 (lt_min_iff.1 hp)
    have hz := T.toTangleB.snd_snd_mem_Icc_of_mem_orientedCarrier hv
    have hz' : ∀ ρ, |p.2.2 - z₀| < ρ → p.2.2 < ρ ∨ T.height - ρ < p.2.2 := fun ρ hρ => by
      rcases hz₀ with rfl | rfl
      · exact Or.inl (by linarith [(abs_lt.1 hρ).2])
      · exact Or.inr (by linarith [(abs_lt.1 hρ).1])
    obtain ⟨hy, h5⟩ := h1 _ _ hv hp1
    have h6 : (p, v) ∈ T'.orientedCarrier := by
      have h7 := h2 _ _ p.2.2 (hends _ _ h5) (h.height ▸ hz) hp2
      rwa [← hy] at h7
    obtain ⟨f', hf'⟩ := exists_mem_framing (mem_carrier_of_mem_orientedCarrier h6)
    obtain rfl : f = (0, -1, 0) := h3 _ hf (hz' r hp3)
    obtain rfl : f' = (0, -1, 0) := h4 _ hf' (h.height ▸ hz' r' hp4)
    exact ⟨h6, hf'⟩
  obtain ⟨ρ, hρ, h0⟩ := key 0 (Or.inl rfl) fun x v => (h.bot x v).1
  obtain ⟨ρ', hρ', h1⟩ := key T.height (Or.inr rfl) fun x v hv => by
    have h2 := (h.top x v).1 hv
    rwa [← h.height] at h2
  refine ⟨min ρ ρ', lt_min hρ hρ', ?_⟩
  rintro _ ⟨p, v, f, hv, hf, b, r, hb, rfl⟩ hp
  obtain ⟨hp0, hp1⟩ := T.toTangleB.snd_snd_mem_Icc_of_mem_orientedCarrier hv
  have h2 : (p, v) ∈ T'.orientedCarrier ∧ (p, f) ∈ T'.framing := by
    rcases hp with hp | hp
    · refine h0 p v f hv hf ?_
      rw [sub_zero, abs_of_nonneg hp0]
      exact hp.trans_le (min_le_left _ _)
    · refine h1 p v f hv hf ?_
      have h3 : T.height - min ρ ρ' < p.2.2 := hp
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith [min_le_right ρ ρ']
  exact ⟨p, v, f, h2.1, h2.2, b, r, hb, rfl⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {n : ℕ} {o : Manifold.Orientation (𝓡∂ 2) S} {φ : Space → S × ℝ}
  {Q : Set Space}

/-- Oriented coordinates are a diffeomorphism onto an open set in the interior. -/
theorem IsOrientedChart.isOpenChart (hφ : IsOrientedChart o φ Q) :
    IsOpenChart (𝓡 3) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) φ Q ∧ ∀ q ∈ Q, (φ q).1 ∈ (𝓡∂ 2).interior S := by
  have hbij : ∀ q ∈ Q, Function.Bijective (mfderiv (𝓡 3) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) φ q) := by
    intro q hq
    obtain ⟨A, hA, -⟩ := hφ.preservesAt q hq
    rw [show ⇑(mfderiv (𝓡 3) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) φ q) = A from funext fun v => (hA v).symm]
    exact A.bijective
  have hat : ∀ q ∈ Q, ContMDiffAt (𝓡 3) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ φ q := fun q hq =>
    hφ.contMDiffOn.contMDiffAt (hφ.isOpen.mem_nhds hq)
  refine ⟨⟨hφ.isOpen, hφ.contMDiffOn, hφ.injOn, fun q hq => (hbij q hq).1, fun O hOQ hO =>
    isOpen_iff_mem_nhds.2 ?_⟩, fun q hq => ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    have h : IsLocalDiffeomorphAt (𝓡 3) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ φ q :=
      Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        BoundarylessManifold.isInteriorPoint (by
          filter_upwards [hφ.isOpen.mem_nhds (hOQ hq)] with y hy using hat y hy) (hbij q (hOQ hq))
    rw [← h.map_nhds_eq']
    exact Filter.image_mem_map (hO.mem_nhds hq)
  · have h := ((hat q hq).mdifferentiableAt (by simp)).isInteriorPoint_of_surjective_mfderiv
      (hbij q hq).2 BoundarylessManifold.isInteriorPoint
    have h' : φ q ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).interior (S × ℝ) := h
    rw [ModelWithCorners.interior_prod] at h'
    exact h'.1

/-- The points of a tangle between the faces are in the open box. -/
theorem mem_openBox_of_mem_carrier {T : TangleB a c} {z : ℝ × ℝ × ℝ} (hz : z ∈ T.carrier)
    (h0 : 0 < z.2.2) (h1 : z.2.2 < T.height) : z ∈ openBox T.width T.height := by
  obtain ⟨k, t, ht, rfl⟩ := T.mem_carrier_iff_comp.1 hz
  rcases k with i | j
  · refine T.arc_mem_openBox i t ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩
    · rintro rfl
      exact (T.arc_zero_mem i).2.2.2.elim h0.ne' h1.ne
    · rintro rfl
      exact (T.arc_one_mem i).2.2.2.elim h0.ne' h1.ne
  · exact T.circle_mem_openBox j t

/-- **A plugged tangle may be replaced.**  If a plain framed tangle is plugged into a web, then
every plain framed tangle with the same ends can be plugged in instead. -/
theorem IsPlugged.exists_replace [T2Space S] (hφ : IsOrientedChart o φ Q) {a' c' : ℕ}
    {T : FramedTangleB a c} {T' : FramedTangleB a' c'} (hQ : tangleBox T.width T.height ⊆ Q)
    (hT : IsPlain T) (hT' : IsPlain T') (he : SameEnds T T') {W : FramedWeb (𝓡∂ 2) S n}
    (hW : IsPlugged φ T W) : ∃ W' : FramedWeb (𝓡∂ 2) S n, IsPlugged φ T' W' ∧
      W'.vertices = W.vertices ∧ W'.states = W.states ∧
        FramedWeb.AgreeOutside (φ '' tangleBox T.width T.height) W W' := by
  obtain ⟨hc, hint⟩ := hφ.isOpenChart
  obtain ⟨ρ, hρ, h1⟩ := he.exists_collar hT hT'
  obtain ⟨ρ', hρ', h2⟩ := SameEnds.exists_collar (T := T') (T' := T) ⟨he.width.symm, he.height.symm,
    fun x v => (he.bot x v).symm, fun x v => (he.top x v).symm⟩ hT' hT
  rw [← he.height] at h2
  set B : Set Space := tangleBox T.width T.height with hB
  have hB' : tangleBox T'.width T'.height = B := by rw [hB, he.width, he.height]
  have hBc : IsCompact B :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image boxCoord.continuous
  set K : Set Space := B ∩ {q | min ρ ρ' ≤ q 0 ∧ q 0 ≤ T.height - min ρ ρ'} with hK
  have hKc : IsCompact K := hBc.inter_right (IsClosed.and
    (isClosed_le continuous_const (by fun_prop)) (isClosed_le (by fun_prop) continuous_const))
  set U : Set Space := boxCoord '' openBox T.width T.height with hU
  have hUo : IsOpen U := boxCoord.toHomeomorph.isOpenMap _
    (interior_closedBox T.width T.height ▸ isOpen_interior)
  have hUB : U ⊆ B := image_mono (openBox_subset_closedBox _ _)
  set N : Set (TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) := W.frames \ pairsOver (φ '' B) ∪
    tangentPairMap φ '' tanglePicture T' with hN
  have hpB : ∀ y ∈ tanglePicture T', y.1 ∈ B := fun y hy => hB' ▸ tanglePicture_subset hy
  have hWB : ∀ {q}, q ∈ B → ∀ x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ), x.1 = φ q →
      (x ∈ W.frames ↔ ∃ y ∈ tanglePicture T, y.1 = q ∧ tangentPairMap φ y = x) := by
    intro q hq x hx
    constructor
    · intro hxW
      obtain ⟨y, hy, rfl⟩ := hW.1.subset ⟨hxW, q, hq, hx.symm⟩
      exact ⟨y, hy.1, hφ.injOn (hQ hy.2) (hQ hq) hx, rfl⟩
    · rintro ⟨y, hy, rfl, rfl⟩
      exact (hW.1.symm.subset ⟨y, ⟨hy, hq⟩, rfl⟩).1
  have hNB : ∀ {q}, q ∈ B → ∀ x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ), x.1 = φ q →
      (x ∈ N ↔ ∃ y ∈ tanglePicture T', y.1 = q ∧ tangentPairMap φ y = x) := by
    intro q hq x hx
    constructor
    · rintro (h3 | ⟨y, hy, rfl⟩)
      · exact absurd ⟨q, hq, hx.symm⟩ h3.2
      · exact ⟨y, hy, hφ.injOn (hQ (hpB y hy)) (hQ hq) hx, rfl⟩
    · rintro ⟨y, hy, -, rfl⟩
      exact Or.inr ⟨y, hy, rfl⟩
  have hNo : ∀ x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ), x.1 ∉ φ '' K →
      (x ∈ N ↔ x ∈ W.frames) := by
    intro x hx
    by_cases hxB : x.1 ∈ φ '' B
    · obtain ⟨q, hq, hqx⟩ := hxB
      have h3 : q 0 < min ρ ρ' ∨ T.height - min ρ ρ' < q 0 := by
        by_contra! h4
        exact hx ⟨q, ⟨hq, h4⟩, hqx⟩
      rw [hNB hq x hqx.symm, hWB hq x hqx.symm]
      refine exists_congr fun y => ⟨fun h4 => ⟨h2 y h4.1 ?_, h4.2⟩, fun h4 => ⟨h1 y h4.1 ?_, h4.2⟩⟩
      all_goals
        rw [h4.2.1]
        refine h3.imp (fun h5 => h5.trans_le ?_) fun h5 => lt_of_le_of_lt (sub_le_sub_left ?_ _) h5
      exacts [min_le_right _ _, min_le_right _ _, min_le_left _ _, min_le_left _ _]
    · refine ⟨fun h3 => h3.elim And.left ?_, fun h3 => Or.inl ⟨h3, hxB⟩⟩
      rintro ⟨y, hy, rfl⟩
      exact absurd ⟨y.1, hpB y hy, rfl⟩ hxB
  have hKU : ∀ {a₁ c₁ : ℕ} {T₁ : FramedTangleB a₁ c₁} {y}, T₁.width = T.width →
      T₁.height = T.height → y ∈ tanglePicture T₁ → y.1 ∈ K →
        ∃ z ∈ T₁.carrier, z ∈ openBox T₁.width T₁.height ∧ boxCoord z = y.1 := by
    rintro a₁ c₁ T₁ _ - h3 ⟨z, v, f, hv, -, b, r, -, rfl⟩ ⟨-, h4, h5⟩
    have hz := T₁.toTangleB.mem_carrier_iff_exists.2 ⟨v, hv⟩
    have h6 : (0 : ℝ) < min ρ ρ' := lt_min hρ hρ'
    have h7 : min ρ ρ' ≤ z.2.2 := h4
    have h8 : z.2.2 ≤ T.height - min ρ ρ' := h5
    exact ⟨z, hz, mem_openBox_of_mem_carrier hz (by linarith) (by linarith), rfl⟩
  have hempty : ∀ {X : Set (S × ℝ)}, X ∩ φ '' B = φ '' (∅ ∩ B) → ∀ p ∈ X, p ∉ φ '' B := by
    intro X hX p hp hpB
    rw [empty_inter, image_empty] at hX
    exact (hX.subset ⟨hp, hpB⟩).elim
  have hsub : ∀ p ∈ W.carrier, p ∉ φ '' B → p ∈ Sigma.fst '' N := by
    rintro _ ⟨x, hx, rfl⟩ hxB
    exact ⟨x, Or.inl ⟨hx, hxB⟩, rfl⟩
  have hcomp : IsCompact (Sigma.fst '' N) := by
    have h3 : Sigma.fst '' N = (W.carrier \ φ '' U) ∪ φ '' (boxCoord '' T'.carrier) := by
      ext p
      constructor
      · rintro ⟨x, hx | ⟨y, hy, rfl⟩, rfl⟩
        · exact Or.inl ⟨⟨x, hx.1, rfl⟩, fun h4 => hx.2 (image_mono hUB h4)⟩
        · obtain ⟨z, v, f, hv, -, b, r, -, rfl⟩ := hy
          exact Or.inr ⟨_, ⟨z, T'.toTangleB.mem_carrier_iff_exists.2 ⟨v, hv⟩, rfl⟩, rfl⟩
      · rintro (⟨⟨x, hx, rfl⟩, h4⟩ | ⟨_, ⟨z, hz, rfl⟩, rfl⟩)
        · refine ⟨x, (hNo x ?_).2 hx, rfl⟩
          rintro ⟨q, hq, hqx⟩
          obtain ⟨y, hy, rfl, -⟩ := (hWB hq.1 x hqx.symm).1 hx
          obtain ⟨z, -, hz, hzy⟩ := hKU rfl rfl hy hq
          exact h4 ⟨_, ⟨z, hz, hzy⟩, hqx⟩
        · obtain ⟨y, hy, hyz⟩ := mem_carrier_iff_mem_tanglePicture.1 hz
          exact ⟨_, Or.inr ⟨y, hy, rfl⟩, congrArg φ hyz⟩
    rw [h3]
    refine ((isCompact_carrier W).diff (hc.isOpen_image U (hUB.trans hQ) hUo)).union ?_
    refine (T'.isCompact_carrier.image boxCoord.continuous).image_of_continuousOn
      (hφ.contMDiffOn.continuousOn.mono ?_)
    rintro _ ⟨z, hz, rfl⟩
    exact hQ (hB' ▸ mem_image_of_mem _ (mem_closedBox_of_mem_carrier hz))
  have hat : ∀ p ∈ Sigma.fst '' N, IsWebAt N W.vertices W.states p := by
    rintro _ ⟨x, hx, rfl⟩
    by_cases hxK : x.1 ∈ φ '' K
    · obtain ⟨q, hq, hqx⟩ := hxK
      have hqB := mem_image_of_mem φ hq.1
      obtain ⟨y, hy, rfl, -⟩ := (hNB hq.1 x hqx.symm).1 hx
      obtain ⟨z, -, hzb, hzy⟩ := hKU he.width.symm he.height.symm hy hq
      rw [← hqx]
      refine Or.inl ⟨hint _ (hQ hq.1), fun k hk => hempty (hW.2.2 k) _ hk hqB, ?_⟩
      refine (isInnerWebAt_tanglePicture (V := ∅) hy ⟨z, hzb, hzy⟩ (notMem_empty _)).image hc
        (hQ hq.1) ?_ (iff_of_false (notMem_empty _) fun h3 => hempty hW.2.1 _ h3 hqB)
      have hyU : y.1 ∈ U := ⟨z, by rwa [← he.width, ← he.height] at hzb, hzy⟩
      filter_upwards [(hc.isOpen_image U (hUB.trans hQ) hUo).mem_nhds (mem_image_of_mem φ hyU)]
        with p hp x hx
      obtain ⟨q', hq', rfl⟩ := hp
      rw [hNB (hUB hq') x hx]
      constructor
      · rintro ⟨y, hy, rfl, rfl⟩
        exact ⟨y, ⟨hy, hQ (hUB hq')⟩, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y, hy.1, hφ.injOn hy.2 (hQ (hUB hq')) hx, rfl⟩
    · refine (isWebAt_framedWeb W ⟨x, (hNo x hxK).1 hx, rfl⟩).congr ?_ Iff.rfl fun k => Iff.rfl
      have h3 : _root_.IsClosed (φ '' K) := (hKc.image_of_continuousOn
        (hφ.contMDiffOn.continuousOn.mono (inter_subset_left.trans hQ))).isClosed
      filter_upwards [h3.isOpen_compl.mem_nhds hxK] with p hp y hy
      exact (hNo y (hy ▸ hp)).symm
  obtain ⟨W', hf, hv, hs⟩ := exists_framedWeb hcomp hat W.finite_vertices W.finite_states
    (fun p hp => hsub p (W.vertices_subset_carrier hp) (hempty hW.2.1 p hp))
    (fun k p hp => hsub p (W.states_subset_carrier k hp) (hempty (hW.2.2 k) p hp)) (by
      intro p hp q hq hpq h3
      obtain ⟨nC, nE, c, e, s, h4, -, -, hs⟩ := W.exists_param
      obtain ⟨⟨k, hk⟩, l, hl⟩ := And.intro (mem_iUnion.1 hp) (mem_iUnion.1 hq)
      rw [hs] at hk hl
      obtain ⟨⟨hpb, x, rfl, -⟩, hqb, y, rfl, -⟩ := And.intro hk hl
      rw [h4.2.2.2.2.2.2.1 x y hpb hqb hpq h3])
  refine ⟨W', ⟨?_, ?_, fun k => ?_⟩, hv, hs, ?_, by rw [hv], fun k => by rw [hs]⟩
  · rw [hB', hf]
    refine Subset.antisymm ?_ ?_
    · rintro x ⟨hx | ⟨y, hy, rfl⟩, hxB⟩
      · exact absurd hxB hx.2
      · exact ⟨y, ⟨hy, hpB y hy⟩, rfl⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨Or.inr ⟨y, hy.1, rfl⟩, y.1, hy.2, rfl⟩
  · rw [hB', hv]
    exact hW.2.1
  · rw [hB', hs]
    exact hW.2.2 k
  · rw [hf]
    refine Set.ext fun x => ⟨fun h3 => ⟨Or.inl h3, h3.2⟩, fun h3 => h3.1.resolve_right ?_⟩
    rintro ⟨y, hy, rfl⟩
    exact h3.2 ⟨y.1, hpB y hy, rfl⟩

end FurtherTheorems.SLnInjective
