/-
The parts of a fibre are joined.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.ConnectedFibre.Disc
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.ConnectedFibre.Patch
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.ConnectedFibre.Tube

/-!
# Connected fibres

In a connected manifold of dimension at least three a regular zero set of positive dimension, all
of whose components but one are compact, becomes connected after a change of the functions in a
compact set: the components are joined by tubes along chords.

## Main result

* `Manifold.exists_isConnected_zeroSet`
-/

open Set Metric Function Topology Manifold Module
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  {i k : ℕ} {f : Fin (i + 1) → M → ℝ}

/-- A connected part of `Z` lies in `A` or in its complement, when both are closed. -/
theorem subset_or_subset_sdiff {Z A D : Set M} (hA : IsClosed A) (hAZ : A ⊆ Z)
    (hcpt : IsCompact (Z \ A)) (hD : IsPreconnected D) (hDZ : D ⊆ Z) : D ⊆ A ∨ D ⊆ Z \ A :=
  isPreconnected_iff_subset_of_disjoint_closed.1 hD _ _ hA hcpt.isClosed
    (hDZ.trans (union_sdiff_cancel hAZ).symm.subset) (by
      rw [disjoint_iff_inter_eq_empty.1 disjoint_sdiff_right, inter_empty])

/-- **One tube.**  A connected part `A` of a regular zero set is joined with one of the other
components. -/
theorem exists_merge [ConnectedSpace M] (hk : k ≠ 0) (hE : 2 < finrank ℝ E)
    (h : IsRegularZeroSet I k f) {A : Set M} (hA : IsClosed A) (hAf : A ⊆ zeroSet f)
    (hAc : IsConnected A) (hcpt : IsCompact (zeroSet f \ A)) (hne : (zeroSet f \ A).Nonempty) :
    ∃ (f' : Fin (i + 1) → M → ℝ) (A' K : Set M) (b : M), IsRegularZeroSet I k f' ∧ IsCompact K ∧
      (∀ x ∉ K, ∀ l, f' l x = f l x) ∧ b ∈ zeroSet f \ A ∧ IsClosed A' ∧ A' ⊆ zeroSet f' ∧
      IsConnected A' ∧ IsCompact (zeroSet f' \ A') ∧
      zeroSet f' \ A' = (zeroSet f \ A) \ connectedComponentIn (zeroSet f) b := by
  have hunion : A ∪ zeroSet f \ A = zeroSet f := union_sdiff_cancel hAf
  obtain ⟨e, he, hei, he0, he1, hmid, ht⟩ := exists_chord_chart h hE
    (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin i)) (by
      rw [h.finrank_eq, finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
        add_assoc]) hA hcpt.isClosed hunion disjoint_sdiff_right hAc.nonempty hne
  have hends : ∀ ε : ℝ, ε ^ 2 = 1 → e (ε, 0) ∈ zeroSet f := fun ε hε => by
    rcases mul_self_eq_one_iff.1 ((pow_two ε).symm.trans hε) with rfl | rfl
    exacts [he1.1, hAf he0]
  obtain ⟨f', Φ, U, η, ρ, r, hf', hU, hΦ, hΦi, hΦe, hη, hr, hρ, hKU, hout, hin⟩ :=
    exists_chord_tube hk h he hei hends hmid ht
  set K₀ : Set (ChordModel k i) := closedBall 0 (1 + η) ×ˢ closedBall 0 ρ with hK₀
  have hρ0 : 0 < ρ := hr.trans hρ
  have hΦc : ContinuousOn Φ U := fun w hw =>
    (hΦ w hw).contMDiffAt.continuousAt.continuousWithinAt
  have hK : IsCompact (Φ '' K₀) :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image_of_continuousOn
      (hΦc.mono hKU)
  -- the sheet along the chord
  let σ : ℝ × EuclideanSpace ℝ (Fin k) → M := fun p => Φ (p.1, (p.2, 0))
  have hmem : ∀ {u : ℝ} {t : EuclideanSpace ℝ (Fin k)}, |u| ≤ 1 → ‖t‖ ≤ ρ → (u, (t, 0)) ∈ K₀ :=
    fun {u t} hu ht => ⟨mem_closedBall_zero_iff.2 (hu.trans (by linarith)),
      mem_closedBall_zero_iff.2 (max_le ht (by rw [norm_zero]; exact hρ0.le))⟩
  have hσc : ContinuousOn σ (Icc (-1 : ℝ) 1 ×ˢ closedBall 0 ρ) :=
    hΦc.comp (Continuous.continuousOn (by fun_prop)) fun p hp =>
      hKU (hmem (abs_le.2 hp.1) (mem_closedBall_zero_iff.1 hp.2))
  have hσi : ∀ {u v : ℝ} {t t' : EuclideanSpace ℝ (Fin k)}, |u| ≤ 1 → |v| ≤ 1 → ‖t‖ ≤ ρ → ‖t'‖ ≤ ρ →
      σ (u, t) = σ (v, t') → u = v ∧ t = t' := fun hu hv ht ht' h => by
    have h1 := hΦi (hKU (hmem hu ht)) (hKU (hmem hv ht')) h
    exact ⟨congrArg Prod.fst h1, congrArg (fun w => w.2.1) h1⟩
  have hσf : ∀ {u : ℝ} {t : EuclideanSpace ℝ (Fin k)}, |u| ≤ 1 → ‖t‖ ≤ ρ →
      (σ (u, t) ∈ zeroSet f ↔ u ^ 2 = 1) ∧
      (σ (u, t) ∈ zeroSet f' ↔ u ^ 2 + tubeProfile r ‖t‖ = 1) := fun hu ht =>
    ⟨(hin _ (hmem hu ht)).1.trans (and_iff_left rfl),
      (hin _ (hmem hu ht)).2.trans (and_iff_left rfl)⟩
  have hform : ∀ x ∈ Φ '' K₀, x ∈ zeroSet f ∨ x ∈ zeroSet f' → ∃ (u : ℝ)
      (t : EuclideanSpace ℝ (Fin k)), |u| ≤ 1 ∧ ‖t‖ ≤ ρ ∧ x = σ (u, t) := by
    rintro _ ⟨⟨u, t, v⟩, hw, rfl⟩ hx
    have ht : ‖t‖ ≤ ρ := (le_max_left _ _).trans (mem_closedBall_zero_iff.1 hw.2)
    have h1 : u ^ 2 ≤ 1 ∧ v = 0 := by
      rcases hx with hx | hx
      · exact ⟨((hin _ hw).1.1 hx).1.le, ((hin _ hw).1.1 hx).2⟩
      · refine ⟨?_, ((hin _ hw).2.1 hx).2⟩
        have h2 := ((hin _ hw).2.1 hx).1
        have h3 := tubeProfile_nonneg r ‖t‖
        simp only at h2
        linarith
    refine ⟨u, t, ?_, ht, ?_⟩
    · rw [← abs_one (α := ℝ), ← sq_le_sq, one_pow]
      exact h1.1
    · rw [h1.2]
  -- the component at the other end of the chord
  set b := e (1, 0)
  set B := connectedComponentIn (zeroSet f) b
  have hBf : B ⊆ zeroSet f := connectedComponentIn_subset _ _
  have hbB : b ∈ B := mem_connectedComponentIn he1.1
  have hsplit : ∀ D, IsPreconnected D → D ⊆ zeroSet f → D ⊆ A ∨ D ⊆ zeroSet f \ A :=
    fun D hD hDf => subset_or_subset_sdiff hA hAf hcpt hD hDf
  have hBA : B ⊆ zeroSet f \ A :=
    (hsplit B isPreconnected_connectedComponentIn hBf).resolve_left fun h1 => he1.2 (h1 hbB)
  have hBc : IsClosed B := by
    rw [show B = _ from connectedComponentIn_eq_image he1.1]
    exact h.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
  have hBcpt : IsCompact B := hcpt.of_isClosed_subset hBc hBA
  obtain ⟨G, hG, hBG⟩ := exists_isOpen_component h b
  -- the two sheets
  have hsheet : ∀ ε : ℝ, ε ^ 2 = 1 → IsPreconnected ((fun t => σ (ε, t)) '' closedBall 0 ρ) ∧
      (fun t => σ (ε, t)) '' closedBall 0 ρ ⊆ zeroSet f := fun ε hε => by
    have h1 : |ε| ≤ 1 := by rw [← abs_one (α := ℝ), ← sq_le_sq, one_pow, hε]
    refine ⟨(convex_closedBall _ _).isPreconnected.image _ (hσc.comp
      (Continuous.continuousOn (by fun_prop)) fun t ht => ⟨abs_le.1 h1, ht⟩), ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact (hσf h1 (mem_closedBall_zero_iff.1 ht)).1.2 hε
  have hσA : ∀ t : EuclideanSpace ℝ (Fin k), ‖t‖ ≤ ρ → σ (-1, t) ∈ A := fun t ht => by
    have h1 := hsheet (-1) (by norm_num)
    exact (hsplit _ h1.1 h1.2).resolve_right (fun h2 => (h2 ⟨0, mem_closedBall_self hρ0.le,
      hΦe (-1)⟩).2 he0) ⟨t, mem_closedBall_zero_iff.2 ht, rfl⟩
  have hσB : ∀ t : EuclideanSpace ℝ (Fin k), ‖t‖ ≤ ρ → σ (1, t) ∈ B := fun t ht => by
    have h1 := hsheet 1 (by norm_num)
    exact h1.1.subset_connectedComponentIn ⟨0, mem_closedBall_self hρ0.le, hΦe 1⟩ h1.2
      ⟨t, mem_closedBall_zero_iff.2 ht, rfl⟩
  have hAf' : ∀ x ∈ A, x ∈ Φ '' K₀ → ∃ t : EuclideanSpace ℝ (Fin k), ‖t‖ ≤ ρ ∧ x = σ (-1, t) :=
    fun x hx hxK => by
    obtain ⟨u, t, hu, ht, rfl⟩ := hform x hxK (Or.inl (hAf hx))
    rcases mul_self_eq_one_iff.1 ((pow_two u).symm.trans ((hσf hu ht).1.1 (hAf hx))) with rfl | rfl
    · exact absurd hx (hBA (hσB t ht)).2
    · exact ⟨t, ht, rfl⟩
  have hBf' : ∀ x ∈ B, x ∈ Φ '' K₀ → ∃ t : EuclideanSpace ℝ (Fin k), ‖t‖ ≤ ρ ∧ x = σ (1, t) :=
    fun x hx hxK => by
    obtain ⟨u, t, hu, ht, rfl⟩ := hform x hxK (Or.inl (hBf hx))
    rcases mul_self_eq_one_iff.1 ((pow_two u).symm.trans ((hσf hu ht).1.1 (hBf hx))) with rfl | rfl
    · exact ⟨t, ht, rfl⟩
    · exact absurd (hσA t ht) (hBA hx).2
  -- the open box
  let O : Set M := Φ '' (ball 0 (1 + η) ×ˢ ball 0 ρ)
  have hsub : (ball 0 (1 + η) ×ˢ ball 0 ρ : Set (ChordModel k i)) ⊆ K₀ :=
    prod_mono ball_subset_closedBall ball_subset_closedBall
  have hO : IsOpen O := isOpen_iff_mem_nhds.2 <| by
    rintro _ ⟨w, hw, rfl⟩
    have hwU := hΦ w (hKU (hsub hw))
    have h1 := hwU.localInverse_contMDiffAt.continuousAt
    rw [ContinuousAt, hwU.localInverse_left_inv hwU.localInverse_mem_target] at h1
    filter_upwards [hwU.localInverse.open_source.mem_nhds hwU.localInverse_mem_source,
      h1.eventually_mem ((isOpen_ball.prod isOpen_ball).mem_nhds hw)] with y hy hyO
    exact ⟨_, hyO, hwU.localInverse_right_inv hy⟩
  have hσO : ∀ {u : ℝ} {t : EuclideanSpace ℝ (Fin k)}, |u| ≤ 1 → ‖t‖ ≤ ρ →
      (σ (u, t) ∈ O ↔ ‖t‖ < ρ) := fun {u t} hu ht => by
    constructor
    · rintro ⟨w, hw, hwσ⟩
      have h1 := hΦi (hKU (hsub hw)) (hKU (hmem hu ht)) hwσ
      rw [h1] at hw
      exact (le_max_left _ _).trans_lt (mem_ball_zero_iff.1 hw.2)
    · exact fun ht' => mem_image_of_mem Φ ⟨mem_ball_zero_iff.2 (hu.trans_lt (by linarith)),
        mem_ball_zero_iff.2 (max_lt ht' (by rw [norm_zero]; exact hρ0))⟩
  have hOK : O ⊆ Φ '' K₀ := image_mono hsub
  have h1 : |(1 : ℝ)| ≤ 1 := by simp
  have h1' : |(-1 : ℝ)| ≤ 1 := by simp
  have hAO : A ∩ O = σ '' ({-1} ×ˢ ball 0 ρ) := by
    refine Subset.antisymm ?_ ?_
    · rintro x ⟨hx, hxO⟩
      obtain ⟨t, ht, rfl⟩ := hAf' x hx (hOK hxO)
      exact ⟨(-1, t), ⟨rfl, mem_ball_zero_iff.2 ((hσO h1' ht).1 hxO)⟩, rfl⟩
    · rintro _ ⟨⟨u, t⟩, ⟨rfl, ht⟩, rfl⟩
      have ht' := mem_ball_zero_iff.1 ht
      exact ⟨hσA t ht'.le, (hσO h1' ht'.le).2 ht'⟩
  have hBO : B ∩ O = (fun t => σ (1, t)) '' ball 0 ρ := by
    refine Subset.antisymm ?_ ?_
    · rintro x ⟨hx, hxO⟩
      obtain ⟨t, ht, rfl⟩ := hBf' x hx (hOK hxO)
      exact ⟨t, mem_ball_zero_iff.2 ((hσO h1 ht).1 hxO), rfl⟩
    · rintro _ ⟨t, ht, rfl⟩
      have ht' := mem_ball_zero_iff.1 ht
      exact ⟨hσB t ht'.le, (hσO h1 ht'.le).2 ht'⟩
  -- the component without a disc
  have hB' : IsPreconnected (B \ (fun t => σ (1, t)) '' closedBall 0 r) :=
    isPreconnected_sdiff_disc hk hBcpt ⟨⟨b, hbB⟩, isPreconnected_connectedComponentIn⟩
      (fun hk1 => exists_arc_component h hk1) hr hρ
      (hσc.comp (Continuous.continuousOn (by fun_prop)) fun t ht =>
        ⟨abs_le.1 h1, ball_subset_closedBall ht⟩)
      (fun t ht t' ht' h2 =>
        (hσi h1 h1 (mem_ball_zero_iff.1 ht).le (mem_ball_zero_iff.1 ht').le h2).2)
      hO hBO
  have hsum := isPreconnected_tubeSum hk hr hρ
    (hσc.mono (prod_mono_right ball_subset_closedBall)) hAc.isPreconnected hO
    (((isCompact_singleton.prod (isCompact_closedBall 0 r)).image_of_continuousOn
      (hσc.mono (prod_mono (singleton_subset_iff.2 (abs_le.1 h1'))
        (closedBall_subset_closedBall hρ.le)))).isClosed) hAO hB' fun t ht ht' =>
      ⟨hσB t ht'.le, fun ⟨t', ht'', h2⟩ => by
        have h3 := (hσi h1 h1 ((mem_closedBall_zero_iff.1 ht'').trans hρ.le) ht'.le h2).2
        rw [h3, mem_closedBall_zero_iff] at ht''
        exact ht.not_ge ht''⟩
  -- the joined part
  have hff' : ∀ x ∉ Φ '' K₀, (x ∈ zeroSet f' ↔ x ∈ zeroSet f) := fun x hx =>
    forall_congr' fun l => by rw [hout x hx l]
  have htube : ∀ {u : ℝ} {t : EuclideanSpace ℝ (Fin k)}, u ^ 2 + tubeProfile r ‖t‖ = 1 → |u| ≤ 1 :=
    fun {u t} h2 => by
    rw [← abs_one (α := ℝ), ← sq_le_sq, one_pow]
    linarith [tubeProfile_nonneg r ‖t‖]
  have hrad : ∀ {t : EuclideanSpace ℝ (Fin k)}, r ≤ ‖t‖ → tubeProfile r ‖t‖ = 0 := fun ht =>
    tubeProfile_of_le hr ht
  have heq : zeroSet f' ∩ (A ∪ B ∪ Φ '' K₀) = A \ σ '' ({-1} ×ˢ closedBall 0 r) ∪
      (B \ (fun t => σ (1, t)) '' closedBall 0 r ∪
        σ '' {p | ‖p.2‖ < ρ ∧ p.1 ^ 2 + tubeProfile r ‖p.2‖ = 1}) := by
    refine Subset.antisymm ?_ ?_
    · rintro x ⟨hx, hxu⟩
      by_cases hxK : x ∈ Φ '' K₀
      · obtain ⟨u, t, hu, ht, rfl⟩ := hform x hxK (Or.inr hx)
        have h2 := (hσf hu ht).2.1 hx
        by_cases ht' : ‖t‖ < ρ
        · exact Or.inr (Or.inr ⟨(u, t), ⟨ht', h2⟩, rfl⟩)
        · have ht'' : r < ‖t‖ := hρ.trans_le (not_lt.1 ht')
          rw [hrad ht''.le, add_zero] at h2
          rcases mul_self_eq_one_iff.1 ((pow_two u).symm.trans h2) with rfl | rfl
          · refine Or.inr (Or.inl ⟨hσB t ht, fun ⟨t', h3, h4⟩ => ?_⟩)
            rw [(hσi h1 h1 ((mem_closedBall_zero_iff.1 h3).trans hρ.le) ht h4).2,
              mem_closedBall_zero_iff] at h3
            exact ht''.not_ge h3
          · refine Or.inl ⟨hσA t ht, fun ⟨⟨v, t'⟩, ⟨hv, h3⟩, h4⟩ => ?_⟩
            obtain rfl : v = -1 := hv
            have h5 : ‖t'‖ ≤ r := mem_closedBall_zero_iff.1 h3
            rw [(hσi h1' h1' (h5.trans hρ.le) ht h4).2] at h5
            exact ht''.not_ge h5
      · rcases hxu with (hxA | hxB) | hxK'
        · refine Or.inl ⟨hxA, fun ⟨⟨v, t'⟩, ⟨hv, h3⟩, h4⟩ => hxK ?_⟩
          obtain rfl : v = -1 := hv
          exact h4 ▸ mem_image_of_mem Φ (hmem h1' ((mem_closedBall_zero_iff.1 h3).trans hρ.le))
        · exact Or.inr (Or.inl ⟨hxB, fun ⟨t', h3, h4⟩ => hxK (h4 ▸ mem_image_of_mem Φ
            (hmem h1 ((mem_closedBall_zero_iff.1 h3).trans hρ.le)))⟩)
        · exact absurd hxK' hxK
    · rintro x (⟨hx, hxr⟩ | ⟨hx, hxr⟩ | ⟨⟨u, t⟩, ⟨ht, h2⟩, rfl⟩)
      · refine ⟨?_, Or.inl (Or.inl hx)⟩
        by_cases hxK : x ∈ Φ '' K₀
        · obtain ⟨t, ht, rfl⟩ := hAf' x hx hxK
          have ht' : r ≤ ‖t‖ := le_of_not_ge fun h3 =>
            hxr ⟨(-1, t), ⟨rfl, mem_closedBall_zero_iff.2 h3⟩, rfl⟩
          refine (hσf h1' ht).2.2 ?_
          rw [hrad ht']
          norm_num
        · exact (hff' x hxK).2 (hAf hx)
      · refine ⟨?_, Or.inl (Or.inr hx)⟩
        by_cases hxK : x ∈ Φ '' K₀
        · obtain ⟨t, ht, rfl⟩ := hBf' x hx hxK
          have ht' : r ≤ ‖t‖ := le_of_not_ge fun h3 =>
            hxr ⟨t, mem_closedBall_zero_iff.2 h3, rfl⟩
          refine (hσf h1 ht).2.2 ?_
          rw [hrad ht']
          norm_num
        · exact (hff' x hxK).2 (hBf hx)
      · exact ⟨(hσf (htube h2) (le_of_lt ht)).2.2 h2,
          Or.inr (mem_image_of_mem Φ (hmem (htube h2) (le_of_lt ht)))⟩
  have hdiff : zeroSet f' \ (zeroSet f' ∩ (A ∪ B ∪ Φ '' K₀)) = (zeroSet f \ A) \ B := by
    refine Subset.antisymm ?_ ?_
    · rintro x ⟨hx, hxu⟩
      have h2 : x ∉ A ∪ B ∪ Φ '' K₀ := fun h3 => hxu ⟨hx, h3⟩
      exact ⟨⟨(hff' x fun h3 => h2 (Or.inr h3)).1 hx, fun h3 => h2 (Or.inl (Or.inl h3))⟩,
        fun h3 => h2 (Or.inl (Or.inr h3))⟩
    · rintro x ⟨⟨hx, hxA⟩, hxB⟩
      have hxK : x ∉ Φ '' K₀ := fun h2 => by
        obtain ⟨u, t, hu, ht, rfl⟩ := hform x h2 (Or.inl hx)
        rcases mul_self_eq_one_iff.1 ((pow_two u).symm.trans ((hσf hu ht).1.1 hx)) with rfl | rfl
        exacts [hxB (hσB t ht), hxA (hσA t ht)]
      exact ⟨(hff' x hxK).2 hx, fun h2 => h2.2.elim (fun h3 => h3.elim hxA hxB) hxK⟩
  refine ⟨f', zeroSet f' ∩ (A ∪ B ∪ Φ '' K₀), Φ '' K₀, b, hf', hK, hout, he1,
    hf'.isClosed.inter ((hA.union hBc).union hK.isClosed), inter_subset_left, ⟨?_, heq ▸ hsum⟩, ?_,
    hdiff⟩
  · obtain ⟨l⟩ : Nonempty (Fin k) := ⟨⟨0, Nat.pos_of_ne_zero hk⟩⟩
    have h2 : ‖(EuclideanSpace.single l r : EuclideanSpace ℝ (Fin k))‖ = r := by
      rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_pos hr]
    refine ⟨σ (1, EuclideanSpace.single l r), (hσf h1 (h2.trans_le hρ.le)).2.2 ?_,
      Or.inl (Or.inr (hσB _ (h2.trans_le hρ.le)))⟩
    rw [hrad h2.ge]
    norm_num
  · rw [hdiff]
    have h2 : (zeroSet f \ A) \ B = (zeroSet f \ A) \ G := by
      ext x
      exact and_congr_right fun hx => not_congr ((Set.ext_iff.1 hBG x).trans (and_iff_right hx.1))
    rw [h2]
    exact hcpt.diff hG

/-- The components are joined one after the other. -/
theorem exists_isConnected_of_cover [ConnectedSpace M] (hk : k ≠ 0) (hE : 2 < finrank ℝ E) (n : ℕ) :
    ∀ {f : Fin (i + 1) → M → ℝ} {A : Set M} (S : Finset (Set M)), IsRegularZeroSet I k f →
      IsClosed A → A ⊆ zeroSet f → IsConnected A → IsCompact (zeroSet f \ A) → S.card ≤ n →
      (∀ D ∈ S, IsPreconnected D ∧ D ⊆ zeroSet f \ A) → zeroSet f \ A ⊆ ⋃ D ∈ S, D →
      ∃ (f' : Fin (i + 1) → M → ℝ) (K : Set M), IsRegularZeroSet I k f' ∧ IsConnected (zeroSet f') ∧
        IsCompact K ∧ ∀ x ∉ K, ∀ l, f' l x = f l x := by
  classical
  induction n with
  | zero =>
    intro f A S h hA hAf hAc hcpt hS _ hcov
    obtain rfl : S = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hS)
    have h1 : zeroSet f = A := Subset.antisymm (fun x hx => by_contra fun hxA => by
      simpa using hcov ⟨hx, hxA⟩) hAf
    exact ⟨f, ∅, h, h1 ▸ hAc, isCompact_empty, fun _ _ _ => rfl⟩
  | succ n ih =>
    intro f A S h hA hAf hAc hcpt hS hSD hcov
    rcases (zeroSet f \ A).eq_empty_or_nonempty with hne | hne
    · have h1 : zeroSet f = A := Subset.antisymm (sdiff_eq_empty.1 hne) hAf
      exact ⟨f, ∅, h, h1 ▸ hAc, isCompact_empty, fun _ _ _ => rfl⟩
    obtain ⟨f₁, A₁, K₁, b, hf₁, hK₁, hout, hb, hA₁, hA₁f, hA₁c, hcpt₁, hdiff⟩ :=
      exists_merge hk hE h hA hAf hAc hcpt hne
    obtain ⟨D₀, hD₀, hbD⟩ := mem_iUnion₂.1 (hcov hb)
    have hcomp : ∀ D ∈ S, ¬ Disjoint D (connectedComponentIn (zeroSet f) b) →
        D ⊆ connectedComponentIn (zeroSet f) b := fun D hD hDb => by
      obtain ⟨y, hy, hyb⟩ := not_disjoint_iff.1 hDb
      rw [connectedComponentIn_eq hyb]
      exact (hSD D hD).1.subset_connectedComponentIn hy ((hSD D hD).2.trans sdiff_subset)
    have hnd : ¬ Disjoint D₀ (connectedComponentIn (zeroSet f) b) :=
      not_disjoint_iff.2 ⟨b, hbD, mem_connectedComponentIn hb.1⟩
    obtain ⟨f₂, K₂, hf₂, hf₂c, hK₂, hout₂⟩ := ih
      (S.filter fun D => Disjoint D (connectedComponentIn (zeroSet f) b)) hf₁ hA₁ hA₁f hA₁c hcpt₁
      (Nat.le_of_lt_succ ((Finset.card_lt_card
        (Finset.filter_ssubset.2 ⟨D₀, hD₀, hnd⟩)).trans_le hS))
      (fun D hD => by
        rw [Finset.mem_filter] at hD
        exact ⟨(hSD D hD.1).1, hdiff ▸ fun x hx => ⟨(hSD D hD.1).2 hx,
          fun h1 => disjoint_left.1 hD.2 hx h1⟩⟩)
      (fun x hx => by
        rw [hdiff] at hx
        obtain ⟨D, hD, hxD⟩ := mem_iUnion₂.1 (hcov hx.1)
        exact mem_iUnion₂.2 ⟨D, Finset.mem_filter.2 ⟨hD, by_contra fun h1 =>
          hx.2 (hcomp D hD h1 hxD)⟩, hxD⟩)
    exact ⟨f₂, K₁ ∪ K₂, hf₂, hf₂c, hK₁.union hK₂, fun x hx l =>
      (hout₂ x (fun h1 => hx (Or.inr h1)) l).trans (hout x (fun h1 => hx (Or.inl h1)) l)⟩

/-- **Connected fibres.**  In a connected manifold of dimension at least three let `A` be a
connected part of a regular zero set of positive dimension whose other components are compact.
After a change of the functions in a compact set the zero set is connected. -/
theorem _root_.Manifold.exists_isConnected_zeroSet [ConnectedSpace M] {j : ℕ} {f : Fin j → M → ℝ}
    (hE : 2 < finrank ℝ E) (hk : k ≠ 0) (hj : j ≠ 0) (h : IsRegularZeroSet I k f) {A : Set M}
    (hA : IsClosed A) (hAf : A ⊆ zeroSet f) (hAc : IsConnected A)
    (hcpt : IsCompact (zeroSet f \ A)) :
    ∃ (f' : Fin j → M → ℝ) (K : Set M), IsRegularZeroSet I k f' ∧ IsConnected (zeroSet f') ∧
      IsCompact K ∧ ∀ x ∉ K, ∀ l, f' l x = f l x := by
  classical
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
  obtain ⟨t, ht, hcov⟩ := hcpt.elim_nhdsWithin_subcover (connectedComponentIn (zeroSet f))
    fun x hx => by
      obtain ⟨G, hG, hxG⟩ := exists_isOpen_component h x
      have h1 : x ∈ G := (hxG.subset (mem_connectedComponentIn hx.1)).2
      rw [hxG]
      exact Filter.inter_mem (Filter.mem_of_superset self_mem_nhdsWithin sdiff_subset)
        (mem_nhdsWithin_of_mem_nhds (hG.mem_nhds h1))
  refine exists_isConnected_of_cover hk hE _ (t.image (connectedComponentIn (zeroSet f))) h hA hAf
    hAc hcpt le_rfl (fun D hD => ?_) (by simpa using hcov)
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hD
  have h1 := ht x hx
  exact ⟨isPreconnected_connectedComponentIn, (subset_or_subset_sdiff hA hAf hcpt
    isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)).resolve_left
      fun h2 => h1.2 (h2 (mem_connectedComponentIn h1.1))⟩

end HandleCalculus.Gompf
