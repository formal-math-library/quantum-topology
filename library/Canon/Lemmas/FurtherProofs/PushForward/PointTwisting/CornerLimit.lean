/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.PointTwisting.SliceHom
import Canon.Lemmas.FurtherProofs.PushForward.PointTwisting.StrongLimit

/-!
# The corners of invariant subspaces are dense

## Main results

* `KTheory.CompactOperatorBundle.Pairing.exists_mem_corner_norm_sub_lt`: the sections of the product
  with a twisting of a point are limits of sections that live on invariant subspaces.
-/

open Filter Topology

noncomputable section

namespace KTheory.CompactOperatorBundle.Pairing

variable {G X₁ X₂ X H₁ H₂ H P₁ P₂ P : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace P] [MulAction G P]
  {τ₁ : CompactOperatorBundle G X₁ H₁ P₁} {τ₂ : CompactOperatorBundle G X₂ H₂ P₂}
  {τ : CompactOperatorBundle G X H P} {f : EquivariantMap G (X₁ × X₂) X}
  (μ : Pairing τ₁ τ₂ τ f) {π : G →* unitary (H₂ →L[ℂ] H₂)}

/-- Corners of larger subspaces are larger. -/
theorem corner_mono (q : P₂) {V V' : FiniteInvariant ((unitary (H₂ →L[ℂ] H₂)).subtype.comp π)}
    (h : V ≤ V') : μ.corner q V ≤ μ.corner q V' := fun c hc => by
  have hl : V'.1.starProjection * V.1.starProjection = V.1.starProjection :=
    ContinuousLinearMap.ext fun x =>
      Submodule.starProjection_eq_self_iff.2 (h (Submodule.starProjection_apply_mem _ x))
  have hr : V.1.starProjection * V'.1.starProjection = V.1.starProjection :=
    Submodule.starProjection_comp_starProjection_of_le h
  refine μ.mem_corner.2 fun p => ?_
  obtain ⟨h₁, h₂⟩ := μ.mem_corner.1 hc p
  exact ⟨by rw [← h₁, ← mul_assoc, ← map_mul, hl], by rw [← h₂, mul_assoc, ← map_mul, hr]⟩

/-- A section can be compressed to an invariant subspace of the second factor. -/
theorem exists_compress [Subsingleton X₂] (hf : IsHomeomorph f.1) (q : P₂)
    (V : FiniteInvariant ((unitary (H₂ →L[ℂ] H₂)).subtype.comp π)) (c : τ.Sections) :
    ∃ b : τ.Sections, ∀ p, b (μ.frame p q) =
      μ.right V.1.starProjection * c (μ.frame p q) * μ.right V.1.starProjection := by
  obtain ⟨s, hs⟩ := τ₂.exists_frameEval_eq q (T := V.1.starProjection)
    ((isCompactOperator_of_locallyCompactSpace_rng (T := V.1.subtypeL)).comp_clm
      V.1.orthogonalProjectionOnto)
  rw [frameEval_apply] at hs
  have hb : ∀ p q, ‖μ.right (s q)‖ ≤ ‖s‖ := fun (_ : P₁) q =>
    (μ.norm_right_le _).trans (s.norm_apply_le q)
  have hc := μ.continuous_right.comp (s.isSection.1.comp (continuous_snd (X := P₁)))
  obtain ⟨c₁, h₁⟩ := (μ.exists_section_mul hf hc (μ.isCovariant_right s) hb c).1
  obtain ⟨c₂, h₂⟩ := (μ.exists_section_mul hf hc (μ.isCovariant_right s) hb c₁).2
  refine ⟨c₂, fun p => ?_⟩
  rw [← hs]
  exact (h₂ p q).trans (congrArg (· * _) (h₁ p q))

/-- The corners are complete. -/
instance completeSpace_corner (q : P₂)
    (V : FiniteInvariant ((unitary (H₂ →L[ℂ] H₂)).subtype.comp π)) :
    CompleteSpace (μ.corner q V) := by
  have hev : ∀ r, Continuous fun c : τ.Sections => c r := fun r =>
    AddMonoidHomClass.continuous_of_bound (τ.frameEval r) 1 fun c => by
      rw [one_mul]
      exact c.norm_apply_le r
  have h : (μ.corner q V : Set τ.Sections) = ⋂ p, {c |
      μ.right V.1.starProjection * c (μ.frame p q) = c (μ.frame p q) ∧
        c (μ.frame p q) * μ.right V.1.starProjection = c (μ.frame p q)} := by
    ext c
    rw [Set.mem_iInter]
    exact μ.mem_corner
  have hc : IsClosed (μ.corner q V : Set τ.Sections) := by
    rw [h]
    exact isClosed_iInter fun p => (isClosed_eq (continuous_const.mul (hev _)) (hev _)).inter
      (isClosed_eq ((hev _).mul continuous_const) (hev _))
  exact IsClosed.completeSpace_coe (hs := hc)

variable [IsTopologicalGroup G] [CompactSpace G]

/-- The projections onto large invariant subspaces converge strongly to the identity. -/
theorem tendsto_right_starProjection (hπ : ∀ v, Continuous fun g => (π g : H₂ →L[ℂ] H₂) v) (x : H) :
    Tendsto (fun V : FiniteInvariant ((unitary (H₂ →L[ℂ] H₂)).subtype.comp π) =>
      μ.right V.1.starProjection x) atTop (𝓝 x) := by
  have hiso : ∀ g v, ‖((unitary (H₂ →L[ℂ] H₂)).subtype.comp π) g v‖ = ‖v‖ := fun g v =>
    Unitary.norm_map (π g) v
  have hdir : IsDirectedOrder (FiniteInvariant ((unitary (H₂ →L[ℂ] H₂)).subtype.comp π)) :=
    ⟨FiniteInvariant.directed⟩
  have h₂ : ∀ w, Tendsto (fun V : FiniteInvariant ((unitary (H₂ →L[ℂ] H₂)).subtype.comp π) =>
      V.1.starProjection w) atTop (𝓝 w) :=
    tendsto_apply_of_dense_span (fun V => Submodule.starProjection_norm_le _)
      (s := ⋃ V : FiniteInvariant ((unitary (H₂ →L[ℂ] H₂)).subtype.comp π), (V.1 : Set H₂))
      (by rw [← Submodule.iSup_eq_span]; exact topologicalClosure_iSup_finiteInvariant hπ hiso)
      fun z hz => by
        obtain ⟨V₀, hz⟩ := Set.mem_iUnion.1 hz
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop V₀] with V hV
        exact (Submodule.starProjection_eq_self_iff.2 (hV hz)).symm
  refine tendsto_apply_of_dense_span (fun V => (μ.norm_right_le _).trans
    (Submodule.starProjection_norm_le _)) μ.dense_tensor ?_ x
  rintro _ ⟨⟨v, w⟩, rfl⟩
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have h₃ := (tendsto_iff_norm_sub_tendsto_zero.1 (h₂ w)).const_mul ‖v‖
  rw [mul_zero] at h₃
  refine h₃.congr fun V => ?_
  rw [μ.right_tensor, ← map_sub, norm_tensor_eq μ.inner_tensor]

/-- **The corners are dense.** -/
theorem exists_mem_corner_norm_sub_lt [Subsingleton X₂] (hf : IsHomeomorph f.1)
    (hπ : ∀ v, Continuous fun g => (π g : H₂ →L[ℂ] H₂) v) (q : P₂) (c : τ.Sections) {ε : ℝ}
    (hε : 0 < ε) : ∃ V : FiniteInvariant ((unitary (H₂ →L[ℂ] H₂)).subtype.comp π),
      ∃ b ∈ μ.corner q V, ‖b - c‖ < ε := by
  have hdir : IsDirectedOrder (FiniteInvariant ((unitary (H₂ →L[ℂ] H₂)).subtype.comp π)) :=
    ⟨FiniteInvariant.directed⟩
  choose b hb using fun V : FiniteInvariant ((unitary (H₂ →L[ℂ] H₂)).subtype.comp π) =>
    μ.exists_compress hf q V c
  have hP : ∀ V : FiniteInvariant ((unitary (H₂ →L[ℂ] H₂)).subtype.comp π),
      ‖μ.right V.1.starProjection‖ ≤ 1 := fun V =>
    (μ.norm_right_le _).trans (Submodule.starProjection_norm_le _)
  -- the compression of an operator is at most twice as far from it as the operator is large
  have htwo : ∀ (V : FiniteInvariant ((unitary (H₂ →L[ℂ] H₂)).subtype.comp π)) (T : H →L[ℂ] H),
      ‖μ.right V.1.starProjection * T * μ.right V.1.starProjection - T‖ ≤ 2 * ‖T‖ := fun V T => by
    have h := (norm_mul_le (μ.right V.1.starProjection * T) (μ.right V.1.starProjection)).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (hP V)).trans ((norm_mul_le _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (hP V))))
    linarith [norm_sub_le (μ.right V.1.starProjection * T * μ.right V.1.starProjection) T]
  obtain ⟨K, hK, hout⟩ := c.isSection.2.2.2 (ε / 8) (by positivity)
  -- near each point, and so over a compact set, the compressions converge uniformly
  have hunif : ∀ᶠ V in atTop, ∀ p, τ.proj (μ.frame p q) ∈ K →
      ‖(b V - c) (μ.frame p q)‖ ≤ ε / 2 := by
    refine hK.induction_on (p := fun S => ∀ᶠ V in atTop, ∀ p, τ.proj (μ.frame p q) ∈ S →
      ‖(b V - c) (μ.frame p q)‖ ≤ ε / 2) (by simp) (fun S S' hS h => ?_) (fun S S' h h' => ?_)
      fun x _ => ?_
    · filter_upwards [h] with V hV p hp using hV p (hS hp)
    · filter_upwards [h, h'] with V hV hV' p hp using hp.elim (hV p) (hV' p)
    · obtain ⟨⟨x₁, x₂⟩, rfl⟩ := hf.surjective x
      obtain ⟨p₀, rfl⟩ := τ₁.surjective_proj x₁
      have hU : IsOpen {p | ‖c (μ.frame p q) - c (μ.frame p₀ q)‖ < ε / 8} :=
        isOpen_lt ((c.isSection.1.comp (μ.continuous_frame.comp
          (Continuous.prodMk_left q))).sub continuous_const).norm continuous_const
      refine ⟨f.1 '' ((τ₁.proj '' {p | ‖c (μ.frame p q) - c (μ.frame p₀ q)‖ < ε / 8}) ×ˢ Set.univ),
        mem_nhdsWithin_of_mem_nhds ((hf.isOpenMap _ ((τ₁.isOpenMap_proj _ hU).prod
          isOpen_univ)).mem_nhds ⟨_, ⟨⟨p₀, by simpa using by positivity, rfl⟩, trivial⟩, rfl⟩), ?_⟩
      filter_upwards [eventually_norm_compress_lt hP (fun V => by
        rw [← μ.right_star, (isSelfAdjoint_starProjection V.1).star_eq])
        (μ.tendsto_right_starProjection hπ) (c.isSection.2.1 (μ.frame p₀ q))
        (ε := ε / 4) (by positivity)] with V hV p hp
      obtain ⟨⟨_, x₂'⟩, ⟨⟨p', hp', rfl⟩, -⟩, he⟩ := hp
      have hr : τ.proj (μ.frame p' q) = τ.proj (μ.frame p q) := by
        rw [← he, μ.proj_frame, Subsingleton.elim x₂']
      rw [norm_eq_of_proj_eq (b V - c).isSection.2.2.1 hr, Sections.sub_apply, hb]
      have hd := (htwo V (c (μ.frame p' q) - c (μ.frame p₀ q))).trans
        (mul_le_mul_of_nonneg_left (le_of_lt hp') zero_le_two)
      calc _ = ‖(μ.right V.1.starProjection * (c (μ.frame p' q) - c (μ.frame p₀ q)) *
            μ.right V.1.starProjection - (c (μ.frame p' q) - c (μ.frame p₀ q))) +
            (μ.right V.1.starProjection * c (μ.frame p₀ q) * μ.right V.1.starProjection -
              c (μ.frame p₀ q))‖ := by congr 1; noncomm_ring
        _ ≤ ε / 2 := (norm_add_le _ _).trans (by linarith)
  obtain ⟨V, hV⟩ := hunif.exists
  refine ⟨V, b V, μ.mem_corner.2 fun p => ?_, lt_of_le_of_lt ((Sections.norm_le
    (half_pos hε).le).2 fun r => ?_) (half_lt_self hε)⟩
  · have hPP : V.1.starProjection * V.1.starProjection = V.1.starProjection :=
      (Submodule.isIdempotentElem_starProjection V.1).eq
    rw [hb]
    exact ⟨by rw [← mul_assoc, ← mul_assoc, ← map_mul, hPP], by rw [mul_assoc, ← map_mul, hPP]⟩
  · obtain ⟨⟨x₁, x₂⟩, hx⟩ := hf.surjective (τ.proj r)
    obtain ⟨p, rfl⟩ := τ₁.surjective_proj x₁
    have hr : τ.proj (μ.frame p q) = τ.proj r := by
      rw [μ.proj_frame, ← hx, Subsingleton.elim x₂]
    rw [norm_eq_of_proj_eq (b V - c).isSection.2.2.1 hr]
    by_cases hp : τ.proj (μ.frame p q) ∈ K
    · exact hV p hp
    · rw [Sections.sub_apply, hb]
      linarith [htwo V (c (μ.frame p q)), hout _ hp]

end KTheory.CompactOperatorBundle.Pairing
