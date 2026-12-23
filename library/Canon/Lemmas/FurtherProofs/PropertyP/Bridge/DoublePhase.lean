/-
A map from the double of the filled ring to the circle.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.FoldPhase
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Filling
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Glue
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SlowHalf

/-!
# The double of the filled ring

Two halves which are mirror images are filled with the folded surfaces.  On the union of the
fillings the maps to the circle of both halves fit together.

## Main results

* `FurtherProofs.PropertyP.IsFoldPhase.exists_union`
-/

open scoped Manifold ContDiff Quaternion Topology ComplexConjugate
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

/-- Functions which agree in a short part of the neck. -/
theorem IsLongNeck.contMDiff_neckGlue_of_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {L : Type*} [TopologicalSpace L] [ChartedSpace H L]
    {R : Type*} [TopologicalSpace R] [ChartedSpace H R]
    {G : Type*} [Group G] [MulAction G M] [MulAction G L] [MulAction G R]
    {ι : Type*} {e : ι → (x : M) → TangentSpace I x} {e' : ι → (x : L) → TangentSpace I x}
    {e'' : ι → (x : R) → TangentSpace I x} {i : OpenPartialHomeomorph L M}
    {k : OpenPartialHomeomorph R M} {s : L → ℝ} {s' : R → ℝ} {σ : M → ℝ} {T δ : ℝ}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : L → V} {g : R → V}
    (h : IsLongNeck G e' e'' e i k s s' σ T) (hδ : 0 < δ) (hδT : δ ≤ T)
    (hfg : ∀ y, |σ y| < δ → f (i.symm y) = g (k.symm y)) (hf : ContMDiff I 𝓘(ℝ, V) ∞ f)
    (hg : ContMDiff I 𝓘(ℝ, V) ∞ g) : ContMDiff I 𝓘(ℝ, V) ∞ (neckGlue i k σ f g) ∧
      ∀ x, s' x < T + δ → neckGlue i k σ f g (k x) = g x := by
  have hσ := h.time.contMDiff.continuous
  have h1 {y : M} (hy : σ y < δ) : neckGlue i k σ f g y = f (i.symm y) := by
    rw [neckGlue]
    split_ifs with h0
    · rfl
    · exact (hfg y (abs_lt.2 ⟨by linarith, hy⟩)).symm
  have h2 {y : M} (hy : -δ < σ y) : neckGlue i k σ f g y = g (k.symm y) := by
    rw [neckGlue]
    split_ifs with h0
    · exact hfg y (abs_lt.2 ⟨hy, by linarith⟩)
    · rfl
  refine ⟨fun y => ?_, fun x hx => ?_⟩
  · rcases lt_or_ge (σ y) δ with hy | hy
    · have h3 : y ∈ i.target := h.left.target_eq.superset (hy.trans_le hδT)
      refine (hf.contMDiffAt.comp y (h.left.identification.contMDiffOn_symm.contMDiffAt
        (i.open_target.mem_nhds h3))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt hσ continuous_const).mem_nhds hy] with z hz using h1 hz
    · have h3 : y ∈ k.target := h.right.target_eq.superset (show -σ y < T by linarith)
      refine (hg.contMDiffAt.comp y (h.right.identification.contMDiffOn_symm.contMDiffAt
        (k.open_target.mem_nhds h3))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const hσ).mem_nhds (show -δ < σ y by linarith)]
        with z hz using h2 hz
  · have h3 : s' x < 2 * T := by linarith
    have h4 := h.right.apply_eq x h3
    rw [h2 (by linarith), k.left_inv (by rwa [h.right.source_eq])]

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [MulAction (Fin 2 → ℤˣ) N] {f f' : Fin 3 → (y : N) → TangentSpace J y}
  {A A' : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]} {m : ℕ}
  {W : Piece (Fin 2 → ℤˣ) pairTwist} {s : smoothRing.piece m → ℍ[ℝ]} {w : W → ℍ[ℝ]} {O : Set W}
  {μ : W → smoothRing.piece m} {t : W → ℝ} {Φ : TorusEnd W.frame (Fin 2 → ℤˣ)}
  {K : Set (smoothRing.piece m)} {v : W → ℂ} {L L' : TwistedHalf f A c} {R R' : TwistedHalf f' A' c}
  {σ : L.toPiece → smoothRing.piece m} {τ : R.toPiece → smoothRing.piece m} {σ' : L'.toPiece → W}
  {τ' : R'.toPiece → W}

/-- **The maps of the two fillings to the circle fit together.** -/
theorem IsFoldPhase.exists_union (hv : IsFoldPhase O μ t K v)
    (hL : TwistedHalf.IsFilling s w O μ t Φ σ σ') (hR : TwistedHalf.IsFilling s w O μ t Φ τ τ')
    (hn : ∀ r y, 0 < r → σ (L.neck (r, y)) = ringMirror m (τ (R.neck (r, y))))
    (hτ : ∀ x, ringHeight (smoothRing.base m (τ x)) ≤ 4) (hK : K ⊆ τ '' {x | R.neckTime x ≤ 0})
    {X : TwistedSpace} {i : OpenPartialHomeomorph L'.toPiece X}
    {k : OpenPartialHomeomorph R'.toPiece X} {T : ℝ} (hX : L'.IsUnion R' X i k T) :
    ∃ u : X → ℂ, ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ u ∧ (∀ x, ‖u x‖ = 1) ∧
      (∀ (g : Fin 2 → ℤˣ) x, g 0 * g 1 ^ m = 1 ∧ u (g • x) = u x ∨
        g 0 * g 1 ^ m = -1 ∧ u (g • x) = conj (u x)) ∧ (∃ r, ∀ x, r < X.time x → u x = 1) ∧
      ∃ (S : Bool → Set X) (c : ℝ → X) (b : ℝ → ℝ), (∀ a, IsPreconnected (S a)) ∧
        (∀ a (g : Fin 2 → ℤˣ), ∀ x ∈ S a, g • x ∈ S a) ∧
        (∀ a, ∀ x ∈ S a, ∀ᶠ y in 𝓝 x, u y = 1) ∧ ContMDiff 𝓘(ℝ) (𝓡 4) ∞ c ∧
        c 0 ∈ S false ∧ c 1 ∈ S true ∧ ContDiff ℝ ∞ b ∧ b 0 = 0 ∧ b 1 = 1 ∧
        ∀ s, u (c s) = Complex.exp (2 * Real.pi * b s * Complex.I) := by
  obtain ⟨α, hα, hαg, hα1, hα2⟩ := L'.exists_slowMap
  obtain ⟨β, hβ, hβg, hβ1, hβ2⟩ := R'.exists_slowMap
  obtain ⟨ρ, hρ⟩ := hX.exists_isLongNeck
  have hT := hX.one_le
  have hT2 : T < 2 * T := by linarith
  let vL (z : L'.toPiece) : ℂ := conj (v (σ' (α z)))
  let vR (z : R'.toPiece) : ℂ := v (τ' (β z))
  have hvL : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ vL := Complex.conjCLE.contDiff.contMDiff.comp
    (hv.contMDiff.comp (hL.isPart_new.contMDiff.comp hα))
  have hvR : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ vR := hv.contMDiff.comp (hR.isPart_new.contMDiff.comp hβ)
  have hneck (r : ℝ) (y : N) (hr : 0 < r) : τ (R.neck (r, y)) ∉ K := fun h1 => by
    obtain ⟨z, hz, hzy⟩ := hK h1
    rw [hR.isPart_old.injective hzy] at hz
    exact hr.not_ge ((R.isProductEnd.height (r, y) hr).symm.trans_le hz)
  have hagree (y : X) (hy : |ρ y| < 1 / 2) : vL (i.symm y) = vR (k.symm y) := by
    obtain ⟨hy1, hy2⟩ := abs_lt.1 hy
    have h1 : y ∈ i.target := hρ.left.target_eq.superset (show ρ y < T by linarith)
    have h2 : L'.neckTime (i.symm y) < 2 * T := hρ.left.source_eq.subset (i.map_target h1)
    have h3 := hρ.left.apply_eq _ h2
    rw [i.right_inv h1] at h3
    obtain ⟨n, h4⟩ := L'.isProductEnd.isNeckEnd.exists_eq (i.symm y) (by linarith)
    have h5 := hX.apply_neck (L'.neckTime (i.symm y)) n (by linarith) h2
    have h6 : k.symm y = R'.neck (2 * T - L'.neckTime (i.symm y), n) := by
      have h6 : R'.neck (2 * T - L'.neckTime (i.symm y), n) ∈ k.source :=
        hρ.right.source_eq.superset ((R'.isProductEnd.height (_, n) (sub_pos.2 h2)).trans_lt
          (show 2 * T - L'.neckTime (i.symm y) < 2 * T by linarith))
      rw [← k.left_inv h6, ← h5, h4, i.right_inv h1]
    have h7 := hv.map_mirror (hR.neck_mem n one_half_pos) (hL.neck_mem n one_half_pos)
      (by rw [hR.map_neck n one_half_pos]; exact hneck _ n one_half_pos)
      (by rw [hR.map_neck n one_half_pos]; exact hτ _)
      (by rw [hR.map_neck n one_half_pos, hL.map_neck n one_half_pos, hn _ _ one_half_pos])
    show conj (v (σ' (α (i.symm y)))) = v (τ' (β (k.symm y)))
    rw [h6, ← h4, hα2 _ n (by linarith), hβ2 _ n (by rw [h4]; linarith), h7, Complex.conj_conj]
  obtain ⟨hu, huk⟩ := hρ.contMDiff_neckGlue_of_lt (by norm_num) (by linarith) hagree hvL hvR
  refine ⟨neckGlue i k ρ vL vR, hu, fun x => ?_, fun g x => ?_, ?_, ?_⟩
  · simp only [neckGlue]
    split_ifs
    · exact (RCLike.norm_conj _).trans (hv.norm_eq_one _)
    · exact hv.norm_eq_one _
  · simp only [neckGlue, hρ.time.smul]
    split_ifs with h1
    · rw [hρ.left.symm_smul hρ.time_left g (by linarith)]
      simp only [vL, hαg, hL.isPart_new.map_smul]
      exact (hv.map_smul g _).imp (fun h => ⟨h.1, by rw [h.2]⟩) fun h => ⟨h.1, by rw [h.2]⟩
    · rw [hρ.right.symm_smul hρ.time_right g (by linarith)]
      simp only [vR, hβg, hR.isPart_new.map_smul]
      exact hv.map_smul g _
  · -- far out the map is `1`
    obtain ⟨r₀, hr₀⟩ := hv.exists_eq_one
    have key {x : ℝ} {a : ℝ} {z : W} (hx : x = lateTime (t z - a)) (hx' : lateTime (r₀ - a) < x) :
        v z = 1 := hr₀ z (by
      by_contra! h1
      exact hx'.not_ge (hx.trans_le (monotone_lateTime (by linarith))))
    obtain ⟨a₁, -, ha₁, -⟩ := hL.exists_time
    obtain ⟨a₂, -, ha₂, -⟩ := hR.exists_time
    let r := max (max 0 T) (max (lateTime (r₀ - a₁)) (lateTime (r₀ - a₂)))
    have hr1 : 0 ≤ r := (le_max_left _ _).trans (le_max_left _ _)
    have hr2 : T ≤ r := (le_max_right _ _).trans (le_max_left _ _)
    have hr3 : lateTime (r₀ - a₁) ≤ r := (le_max_left _ _).trans (le_max_right _ _)
    have hr4 : lateTime (r₀ - a₂) ≤ r := (le_max_right _ _).trans (le_max_right _ _)
    have h1 (z) (hz : r < L'.time z) : vL z = 1 := by
      have h2 := L'.neckTime_eq_of_time z (hr1.trans_lt hz)
      simp only [vL, hα1 z (by rw [h2]; norm_num), key (ha₁ z) (hr3.trans_lt hz), map_one]
    have h2 (z) (hz : r < R'.time z) : vR z = 1 := by
      have h2 := R'.neckTime_eq_of_time z (hr1.trans_lt hz)
      simp only [vR, hβ1 z (by rw [h2]; norm_num), key (ha₂ z) (hr4.trans_lt hz)]
    have h3 : IsCompact (i '' {z | (L'.time z ≤ r ∧ L'.neckTime z ≤ r) ∧ L'.neckTime z ≤ T} ∪
        k '' {z | (R'.time z ≤ r ∧ R'.neckTime z ≤ r) ∧ R'.neckTime z ≤ T}) :=
      (((L'.isCompact_le r).inter_right (isClosed_le
        L'.isNeckTimeFunction.contMDiff.continuous continuous_const)).image_of_continuousOn
          (i.continuousOn.mono fun z hz => hρ.left.source_eq.superset (hz.2.trans_lt hT2))).union
      (((R'.isCompact_le r).inter_right (isClosed_le
        R'.isNeckTimeFunction.contMDiff.continuous continuous_const)).image_of_continuousOn
          (k.continuousOn.mono fun z hz => hρ.right.source_eq.superset (hz.2.trans_lt hT2)))
    obtain ⟨r', hr'⟩ := h3.bddAbove_image X.isEndSystem.contMDiff.continuous.continuousOn
    refine ⟨r', fun x hx => ?_⟩
    have h4 := fun h => hx.not_ge (hr' ⟨x, h, rfl⟩)
    rw [neckGlue]
    split_ifs with h5
    · have h6 : x ∈ i.target := hρ.left.target_eq.superset (show ρ x < T by linarith)
      have h7 := hρ.left.apply_eq _ (hρ.left.source_eq.subset (i.map_target h6))
      rw [i.right_inv h6] at h7
      refine h1 _ (not_le.1 fun h8 => h4 (.inl ⟨i.symm x, ⟨⟨h8, ?_⟩, ?_⟩, i.right_inv h6⟩))
      · linarith
      · show L'.neckTime _ ≤ T
        linarith
    · have h6 : x ∈ k.target := hρ.right.target_eq.superset (show -ρ x < T by linarith)
      have h7 := hρ.right.apply_eq _ (hρ.right.source_eq.subset (k.map_target h6))
      rw [k.right_inv h6] at h7
      refine h2 _ (not_le.1 fun h8 => h4 (.inr ⟨k.symm x, ⟨⟨h8, ?_⟩, ?_⟩, k.right_inv h6⟩))
      · linarith
      · show R'.neckTime _ ≤ T
        linarith
  · -- the tori and the path
    obtain ⟨S, c, b, hS, hSg, hS1, hc, hc0, hc1, hb, hb0, hb1, hcb⟩ := hv.exists_path
    have hin {x : W} (hx : x ∈ O → μ x ∈ K) : x ∈ range τ' := hR.range_eq.superset fun hxO => by
      obtain ⟨z, -, hz⟩ := hK (hx hxO)
      exact ⟨z, hz⟩
    have hneg {z : R'.toPiece} (hz : τ' z ∈ O → μ (τ' z) ∈ K) : R'.neckTime z ≤ 0 := by
      by_contra! h1
      obtain ⟨n, h2⟩ := R'.isProductEnd.isNeckEnd.exists_eq z h1
      have h3 := hz (h2 ▸ hR.neck_mem n h1)
      rw [← h2, hR.map_neck n h1] at h3
      exact hneck _ n h1 h3
    obtain ⟨z₀, -⟩ := hin (hcb 0).1
    have : Nonempty R'.toPiece := ⟨z₀⟩
    obtain ⟨η, hη, hητ⟩ := (Piece.isPartOn_univ.2 hR.isPart_new).exists_inverse
    rw [image_univ] at hη
    have hτη {x : W} (hx : x ∈ O → μ x ∈ K) : τ' (η x) = x := by
      obtain ⟨z, rfl⟩ := hin hx
      rw [hητ z trivial]
    have hsource {z : R'.toPiece} (hz : R'.neckTime z ≤ 0) : z ∈ k.source :=
      hρ.right.source_eq.superset (hz.trans_lt (by linarith))
    refine ⟨fun a => k '' (τ' ⁻¹' S a), fun s => k (η (c s)), b, fun a => ?_, ?_, ?_, fun s => ?_,
      ⟨_, ?_, rfl⟩, ⟨_, ?_, rfl⟩, hb, hb0, hb1, fun s => ?_⟩
    · have h1 : τ' '' (τ' ⁻¹' S a) = S a :=
        image_preimage_eq_of_subset fun x hx => hin (hS1 a x hx).1
      refine (hR.isPart_new.isOpenEmbedding.isInducing.isPreconnected_image.1
        (h1.symm ▸ hS a)).image k (k.continuousOn.mono fun z hz => hsource (hneg (hS1 a _ hz).1))
    · rintro a g _ ⟨z, hz, rfl⟩
      refine ⟨g • z, ?_, hρ.right.map_smul g z (hρ.right.source_eq.subset
        (hsource (hneg (hS1 a _ hz).1)))⟩
      show τ' (g • z) ∈ S a
      rw [hR.isPart_new.map_smul]
      exact hSg a g _ hz
    · rintro a _ ⟨z, hz, rfl⟩
      have h1 := hneg (hS1 a _ hz).1
      rw [← k.map_nhds_eq (hsource h1), eventually_map]
      filter_upwards [hR.isPart_new.contMDiff.continuous.continuousAt.eventually (hS1 a _ hz).2,
        R'.isNeckTimeFunction.contMDiff.continuous.continuousAt.eventually
          (gt_mem_nhds (h1.trans_lt (by norm_num : (0 : ℝ) < 1 / 4)))] with y hy hy'
      rw [huk y (by linarith)]
      simp only [vR, hβ1 y hy'.le, hy]
    · have h1 := hneg (z := η (c s)) (by rw [hτη (hcb s).1]; exact (hcb s).1)
      exact (hρ.right.identification.contMDiffOn.contMDiffAt (k.open_source.mem_nhds
        (hsource h1))).comp s ((hη.contMDiffAt (hin (hcb s).1)).comp s hc.contMDiffAt)
    · show τ' (η (c 0)) ∈ S false
      rwa [hτη (hcb 0).1]
    · show τ' (η (c 1)) ∈ S true
      rwa [hτη (hcb 1).1]
    · have h1 := hneg (z := η (c s)) (by rw [hτη (hcb s).1]; exact (hcb s).1)
      rw [huk _ (by linarith)]
      simp only [vR, hβ1 _ (h1.trans (by norm_num)), hτη (hcb s).1, (hcb s).2]

end FurtherProofs.PropertyP
