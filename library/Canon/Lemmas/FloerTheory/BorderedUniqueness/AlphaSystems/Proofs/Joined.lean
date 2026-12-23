/-
Diagrams whose α-systems are joined by moves and whose β-circles kill each other are joined.
-/
import Canon.Lemmas.FloerTheory.BorderedMoves.Proofs.BetaSystems
import Canon.Lemmas.FloerTheory.BorderedUniqueness.AlphaSystems.Chain
import Canon.Lemmas.Manifold3.HandlebodySurface
import Canon.Lemmas.Surface.EulerType

/-!
# Diagrams with joined systems of α-curves

Suppose a match of two diagrams carries the α-curves of the first to a system of α-curves on the
surface of the second, and moves lead from this system to the one of the second diagram.  Each
system on the way is put in admissible general position against the carried β-circles, so moves
through admissible diagrams lead to the α-curves of the second; then the β-circles are joined.

## Main results

* `FloerTheory.BorderedUniqueness.isJoined_of_alphaJoined`: the diagrams are joined.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric Function HeegaardFloer BorderedFloer FloerAnalysis FloerTheory.BorderedMoves

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {k : ℕ} {Z : PointedMatchedCircle k} {H H' : AnalyticBorderedDiagram Z}

/-- Matched diagrams have the same number of α-circles. -/
theorem alphaCount_eq_of_surfaceMatch (e : SurfaceMatch H H') : H.alphaCount = H'.alphaCount := by
  obtain ⟨h⟩ := H.genus_spec
  obtain ⟨h'⟩ := H'.genus_spec
  have := Surface.IsOfType.genus_eq_of_punctured
    ((Manifold3.isOfType_frontier_handlebody _).of_homeomorph h.symm)
    (((Manifold3.isOfType_frontier_handlebody _).of_homeomorph h'.symm).of_homeomorph
      e.map.toHomeomorph.symm) rfl
  omega

/-- A circle moved by an isotopy fixing the puncture is killed by the same cocycles of the
punctured surface. -/
theorem killed_map {N : Set H.Surface} (hN : H.puncture ∈ N)
    (Φ : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) N) {c : Circle → H.Surface}
    (hc : Topology.IsEmbedding c) (hcp : ∀ u, c u ≠ H.puncture) {G : Type} [Group G]
    {φ : punctured H → punctured H → G} (hφ : IsLocalCocycle φ) :
    Killed φ (Subtype.val ⁻¹' (Φ.map 1 '' range c)) ↔ Killed φ (Subtype.val ⁻¹' range c) := by
  have key : ∀ (Φ : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) N) {c : Circle → H.Surface},
      Topology.IsEmbedding c → (∀ u, c u ≠ H.puncture) →
      Killed φ (Subtype.val ⁻¹' range c) → Killed φ (Subtype.val ⁻¹' (Φ.map 1 '' range c)) := by
    intro Φ c hc hcp h
    have hoff : ∀ t u, Φ.map t (c u) ∈ punctured H := fun t u he =>
      hcp u ((Φ.map t).injective ((mem_singleton_iff.1 he).trans
        (Φ.map_eq_self t _ hN).symm))
    let K : unitInterval × Circle → punctured H := fun q => ⟨Φ.map q.1 (c q.2), hoff _ _⟩
    have hK : Continuous K :=
      (Φ.contMDiff_map.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (hc.continuous.comp continuous_snd))).subtype_mk _
    have hval : ∀ t : unitInterval, Subtype.val '' (range fun u => K (t, u)) = Φ.map t '' range c :=
      fun t => by rw [← range_comp, ← range_comp]; rfl
    have h0 : range (fun u => K (0, u)) = Subtype.val ⁻¹' range c := by
      rw [← preimage_image_eq (range fun u => K (0, u)) Subtype.val_injective, hval]
      simp [Φ.map_zero]
    have h1 : range (fun u => K (1, u)) = Subtype.val ⁻¹' (Φ.map 1 '' range c) := by
      rw [← preimage_image_eq (range fun u => K (1, u)) Subtype.val_injective, hval]
      norm_num
    rw [← h1]
    refine Killed.of_homotopy hφ hK ?_ (h0 ▸ h)
    exact ((Φ.map 1).toHomeomorph.isEmbedding.comp hc).codRestrict _ fun u => hoff 1 u
  refine ⟨fun h => ?_, key Φ hc hcp⟩
  have h' := key Φ.inv (c := Φ.map 1 ∘ c) ((Φ.map 1).toHomeomorph.isEmbedding.comp hc)
    (fun u he => hcp u ((Φ.map 1).injective (he.trans (Φ.map_eq_self 1 _ hN).symm)))
    (by rwa [range_comp])
  rw [range_comp, image_image] at h'
  simpa [Φ.inv_map] using h'

/-- A move of systems is a move of the diagrams of one family of β-circles. -/
theorem isStep_diagram {A A' : AlphaSystem H} (hA : AlphaStep A A') {s : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) (hsA : s ≤ A.1) (hsA' : s ≤ A'.1) {B : BetaCurves H s}
    (h : (A.2.shrink hs.1 hsA).Crosses B) (h' : (A'.2.shrink hs.1 hsA').Crosses B) :
    IsSurfaceStep ((A.2.shrink hs.1 hsA).diagram B hs h) ((A'.2.shrink hs.1 hsA').diagram B hs h') := by
  rcases hA with hT | ⟨harc, hsl⟩ |
    ⟨⟨σ, hσ⟩, i, j, U, g, hrest, hU, hUs, hinj, hg, hd, hbd, hp, harc, halp, h1, h2, h3⟩
  · obtain ⟨τ, ⟨hpos, hfix, hout⟩, N, hN, Ψ, hΨarc, σ, hΨ⟩ := hT _ (endDisc_mem_nhds hs)
    let e : SurfaceMatch ((A.2.shrink hs.1 hsA).diagram B hs h)
        ((A'.2.shrink hs.1 hsA').diagram B hs h') :=
      { map := τ
        positive := hpos
        map_puncture := hfix.self_of_nhds
        map_end := fun q => by
          have hc : Tendsto (fun u : ℝ => (H.shrunkChart hs.1.ne').symm
              ((u : ℂ) * Complex.exp ((H.angle q : ℂ) * Complex.I))) (𝓝[>] 0) (𝓝 H.puncture) := by
            simp only [AnalyticBorderedDiagram.shrunkChart_symm_apply]
            obtain ⟨hp, hp0, ht, -, -⟩ := H.endChart_spec
            have h : ContinuousAt (fun u : ℝ => H.endChart.symm
                ((s : ℂ) * ((u : ℂ) * Complex.exp ((H.angle q : ℂ) * Complex.I)))) 0 :=
              ContinuousAt.comp (g := H.endChart.symm)
                (H.endChart.continuousAt_symm (by simp [ht])) (by fun_prop)
            have h0 := h.tendsto
            simp only [Complex.ofReal_zero, zero_mul, mul_zero] at h0
            rw [show H.endChart.symm 0 = H.puncture by rw [← hp0, H.endChart.left_inv hp]] at h0
            exact h0.mono_left nhdsWithin_le_nhds
          filter_upwards [hc.eventually hfix, Ioo_mem_nhdsGT one_pos] with u hu hu1
          exact ⟨u, hu1, hu⟩ }
    refine Or.inr (Or.inl ⟨e, ⟨Equiv.refl _, fun j => ?_⟩, N, hN, Ψ, hΨarc, σ, hΨ⟩)
    show τ '' range (B.beta j) = range (B.beta j)
    rw [show τ '' range (B.beta j) = id '' range (B.beta j) from image_congr fun x hx =>
      hout x (disjoint_left.1 (B.circle_spec.1 j).2 hx), image_id]
  · refine Or.inr <| Or.inr <| Or.inr <| Or.inl
      ⟨surfaceMatchOfChart hs hs h h', ⟨Equiv.refl _, fun _ => image_id _⟩,
        fun l => (image_id _).trans (harc l), hsl⟩
  · refine Or.inr <| Or.inr <| Or.inr <| Or.inr
      ⟨surfaceMatchOfChart hs hs h h', ⟨Equiv.refl _, fun _ => image_id _⟩,
        ⟨σ, fun l => (image_id _).trans (hσ l)⟩, i, j, U, g,
        fun l hl => (image_id _).trans (hrest l hl), hU, hUs, hinj, hg, hd, hbd, hp, harc, halp,
        ?_, h2, ?_⟩
    · show (Diffeomorph.refl 𝓘(ℝ, ℂ) H.Surface ∞ '' range (A.2.arc i)) ∩ _ = _
      rw [show (Diffeomorph.refl 𝓘(ℝ, ℂ) H.Surface ∞ '' range (A.2.arc i)) = range (A.2.arc i) from
        image_id _]
      exact h1
    · show _ = (Diffeomorph.refl 𝓘(ℝ, ℂ) H.Surface ∞ '' range (A.2.arc i)) \ _
      rw [show (Diffeomorph.refl 𝓘(ℝ, ℂ) H.Surface ∞ '' range (A.2.arc i)) = range (A.2.arc i) from
        image_id _]
      exact h3

/-- **Joined α-systems.**  A match carries the α-curves of a diagram to a system joined to that of
a second diagram, and its β-circles and those of the second kill each other: then the diagrams
are joined by moves. -/
theorem isJoined_of_alphaJoined (hH' : H'.IsProvinciallyAdmissible) (e : SurfaceMatch H H')
    (A : AlphaSystem H')
    (ha : ∃ σ : Fin H.alphaCount ≃ Fin H'.alphaCount,
      ∀ i, e.map '' range (H.alpha i) = range (A.2.alpha (σ i)))
    (hc : ∀ i, e.map '' range (H.arc i) = range (A.2.arc i))
    (h : AlphaJoined A (AlphaSystem.mk' ⟨one_pos, le_rfl⟩ (AlphaCurves.self H')))
    (hk : ∀ j, Sutured.Slides.IsKilledBy
      (fun i => (Subtype.val ⁻¹' range (H'.beta i) : Set (punctured H')))
      (Subtype.val ⁻¹' (e.map '' range (H.beta j))))
    (hk' : ∀ i, Sutured.Slides.IsKilledBy
      (fun j => (Subtype.val ⁻¹' (e.map '' range (H.beta j)) : Set (punctured H')))
      (Subtype.val ⁻¹' range (H'.beta i))) :
    IsJoinedOnSurface H H' := by
  obtain ⟨τ, hτ⟩ := ha
  have hg : H.genus = H'.genus := congrArg (k + ·) (Fin.equiv_iff_eq.1 ⟨τ⟩)
  obtain ⟨r₀, hr₀, B₀, hB₀⟩ := e.exists_betaCurves hg
  have hB₀r : ∀ j, e.map '' range (H.beta j) = range (B₀.beta (Fin.cast hg j)) := fun j => by
    simp [hB₀, range_comp]
  -- every system on the way has a diagram joined to the first, with carried circles
  let Good : AlphaSystem H' → Prop := fun A' =>
    ∃ (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) 1) (hsA : s ≤ A'.1) (B : BetaCurves H' s)
      (h : (A'.2.shrink hs.1 hsA).Crosses B),
      IsJoinedOnSurface H ((A'.2.shrink hs.1 hsA).diagram B hs h) ∧
      ∃ N ∈ 𝓝 H'.puncture, ∃ Φ : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) N,
        ∀ j, Φ.map 1 '' range (B₀.beta j) = range (B.beta j)
  have hpos : ∀ A₁ A₂ : AlphaSystem H', ∃ (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) 1) (hs₁ : s ≤ A₁.1)
      (hs₂ : s ≤ A₂.1) (B : BetaCurves H' s) (h₁ : (A₁.2.shrink hs.1 hs₁).Crosses B)
      (h₂ : (A₂.2.shrink hs.1 hs₂).Crosses B),
      ((A₁.2.shrink hs.1 hs₁).diagram B hs h₁).IsProvinciallyAdmissible ∧
      ((A₂.2.shrink hs.1 hs₂).diagram B hs h₂).IsProvinciallyAdmissible ∧
      ∃ N ∈ 𝓝 H'.puncture, ∃ Φ : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) N,
        ∀ j, Φ.map 1 '' range (B₀.beta j) = range (B.beta j) := by
    intro A₁ A₂
    set r := min r₀ (min (A₁.1 : ℝ) A₂.1)
    have hr : r ∈ Ioc (0 : ℝ) 1 :=
      ⟨lt_min hr₀.1 (lt_min A₁.1.2.1 A₂.1.2.1), (min_le_left _ _).trans hr₀.2⟩
    have hr₁ : r ≤ A₁.1 := (min_le_right _ _).trans (min_le_left _ _)
    have hr₂ : r ≤ A₂.1 := (min_le_right _ _).trans (min_le_right _ _)
    obtain ⟨s, hs, hsr, B, hiso, hA⟩ := exists_position hr
      ![A₁.2.shrink hr.1 hr₁, A₂.2.shrink hr.1 hr₂] (B₀.shrink (min_le_left _ _))
    obtain ⟨h₁, ha₁⟩ := hA 0
    obtain ⟨h₂, ha₂⟩ := hA 1
    exact ⟨s, hs, hsr.trans hr₁, hsr.trans hr₂, B, h₁, h₂,
      fun n hn _ hp => ha₁ n hn hp, fun n hn _ hp => ha₂ n hn hp, hiso⟩
  have hfirst : Good A := by
    obtain ⟨s, hs, hsA, -, B, hx, -, hadm, -, N, hN, Φ, hΦ⟩ := hpos A A
    refine ⟨s, hs, hsA, B, hx, .single ⟨hadm, Or.inl <| Or.inl
      ⟨e.trans (surfaceMatchOfSelf hs hx), ⟨τ, fun i => hτ i⟩, fun i => hc i, N, hN, Φ,
        finCongr hg, fun j => ?_⟩⟩, N, hN, Φ, hΦ⟩
    show Φ.map 1 '' (e.map '' range (H.beta j)) = range (B.beta (Fin.cast hg j))
    rw [hB₀r, hΦ]
  have hmain : ∀ A', AlphaJoined A A' → Good A' := by
    intro A' hA'
    induction hA' with
    | refl => exact hfirst
    | @tail A₁ A₂ _ hstep ih =>
      obtain ⟨s, hs, hsA, B, hx, hjoin, N, hN, Φ, hΦ⟩ := ih
      obtain ⟨s', hs', hs₁, hs₂, B', h₁, h₂, hadm₁, hadm₂, N', hN', Φ', hΦ'⟩ := hpos A₁ A₂
      obtain ⟨Ψ, hΨ⟩ := Isotopy.AmbientIsotopy.exists_trans (subset_refl (N ∩ N'))
        (Φ.inv.restrict inter_subset_left) (Φ'.restrict inter_subset_right)
      refine ⟨s', hs', hs₂, B', h₂, (hjoin.tail ⟨hadm₁, Or.inl <| Or.inl
        ⟨surfaceMatchOfChart hs hs' hx h₁, ⟨Equiv.refl _, fun _ => image_id _⟩,
          fun _ => image_id _, N ∩ N', inter_mem hN hN', Ψ, Equiv.refl _, fun j => ?_⟩⟩).tail
        ⟨hadm₂, hstep.imp (isStep_diagram · hs' hs₁ hs₂ h₁ h₂)
          (isStep_diagram · hs' hs₂ hs₁ h₂ h₁)⟩, N', hN', Φ', hΦ'⟩
      show Ψ.map 1 '' (id '' range (B.beta j)) = range (B'.beta j)
      rw [image_id, ← hΦ j, ← hΦ' j, image_image]
      refine image_congr fun x _ => ?_
      rw [(hΨ _).1]
      exact congrArg (Φ'.map 1) (Φ.inv_map 1 x)
  obtain ⟨s, hs, hsA, B, hx, hjoin, N, hN, Φ, hΦ⟩ := hmain _ h
  -- the last diagram differs from the second one by its β-circles alone
  let e' : SurfaceMatch (((AlphaCurves.self H').shrink hs.1 hs.2).diagram B hs hx) H' :=
    { map := Diffeomorph.refl 𝓘(ℝ, ℂ) H'.Surface ∞
      positive := (SurfaceMatch.refl H').positive
      map_puncture := rfl
      map_end := fun q => eventually_of_mem (Ioo_mem_nhdsGT one_pos) fun u hu =>
        ⟨s * u, ⟨mul_pos hs.1 hu.1, mul_lt_one_of_nonneg_of_lt_one_right hs.2 hu.1.le hu.2⟩, by
          show (H'.shrunkChart hs.1.ne').symm _ = _
          rw [AnalyticBorderedDiagram.shrunkChart_symm_apply, ← mul_assoc, ← Complex.ofReal_mul]
          rfl⟩ }
  have hmem : H'.puncture ∈ N := mem_of_mem_nhds hN
  have hoff : ∀ j u, B₀.beta j u ≠ H'.puncture := fun j u hu =>
    disjoint_left.1 (B₀.circle_spec.1 j).2 ⟨u, hu⟩ (puncture_mem_endDisc hr₀.1)
  have hkilled : ∀ (j : Fin H'.genus) {G : Type} [Group G] {φ : punctured H' → punctured H' → G},
      IsLocalCocycle φ → (Killed φ (Subtype.val ⁻¹' range (B.beta j)) ↔
        Killed φ (Subtype.val ⁻¹' (e.map '' range (H.beta (Fin.cast hg.symm j))))) :=
    fun j G _ φ hφ => by
      rw [hB₀r, ← hΦ j]
      exact killed_map hmem Φ (B₀.circle_spec.1 j).1.isEmbedding (hoff j) hφ
  refine hjoin.trans (isJoined_of_beta_killed hH' e' ⟨Equiv.refl _, fun _ => image_id _⟩
    (fun _ => image_id _) (fun j G _ φ hφ hA => ?_) fun i G _ φ hφ hA => ?_)
  · show Killed φ (Subtype.val ⁻¹' (id '' range (B.beta j)))
    rw [image_id, hkilled j hφ]
    exact hk _ G φ hφ hA
  · refine hk' i G φ hφ fun j => ?_
    have hj := hA (Fin.cast hg j)
    change Killed φ (Subtype.val ⁻¹' (id '' range (B.beta (Fin.cast hg j)))) at hj
    rw [image_id, hkilled _ hφ] at hj
    exact hj

end FloerTheory.BorderedUniqueness

end
