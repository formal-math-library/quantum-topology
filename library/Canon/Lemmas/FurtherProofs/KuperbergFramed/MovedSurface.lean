/-
The fans up to homotopy of a framing for a surface which moves.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.LooseFanSide
import Canon.Lemmas.FurtherProofs.KuperbergFramed.SurfaceFixed

/-!
# Fans up to homotopy for a moving surface

A surface is moved by an isotopy of the manifold, and the framing stays where it is. If the first
vector of the framing never becomes normal to the surface on the given side, except at the base
points of the circles and in the ball in which the fan starts, then the framing has a fan up to
homotopy for the surface at the end as well.

## Main results

* `IsSidePinned.moved`: the condition at the normal points, for a diffeomorphism which moves the
  surface.
* `HasLooseFan.move_surface`: the fans.
-/

open Set Filter Kuperberg Manifold
open IsPresentedFraming (bijective_mfderiv_diffeomorph)
open scoped Manifold ContDiff Topology

namespace FurtherProofs.KuperbergFramed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {h h' : M → ℝ} {σ δ : ℝ} {g : ℕ} {γ : Fin g → Circle → M} {χ : EuclideanSpace ℝ (Fin 3) → M}
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- The normal of a surface moved by a diffeomorphism, in the framing carried by it. -/
theorem exists_frameGradient_moved (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hh' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h') (hreg : ∀ p, h p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0)
    (hreg' : ∀ p, h' p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h' p ≠ 0) (φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M)
    (hφ : ∀ p, SignType.sign (h' (φ p)) = SignType.sign (h p)) {p : M} (hp : h p = 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ i, frameGradient (mapFraming φ (by simp) F) h' (φ p) i =
      r * frameGradient F h p i := by
  have hle : ∀ q, h q ≤ 0 ↔ h' (φ q) ≤ 0 := fun q => by
    rw [← not_lt, ← sign_eq_one_iff, ← hφ, sign_eq_one_iff, not_lt]
  have hge : ∀ q, 0 ≤ h q ↔ 0 ≤ h' (φ q) := fun q => by
    rw [← not_lt, ← sign_eq_neg_one_iff, ← hφ, sign_eq_neg_one_iff, not_lt]
  have hφp : h' (φ p) = 0 := le_antisymm ((hle p).1 hp.le) ((hge p).1 hp.ge)
  have hd : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (h' ∘ φ) p
      ((mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h' (φ p)).comp (mfderiv (𝓡 3) (𝓡 3) φ p)) :=
    (hh'.mdifferentiableAt (by simp)).hasMFDerivAt.comp p
      (φ.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt
  obtain ⟨r, hr, hrL⟩ := exists_pos_smul_of_hasMFDerivAt
    (hh.mdifferentiableAt (x := p) (by simp)).hasMFDerivAt hd (Set.ext hle) (Set.ext hge) hp
    (hreg p hp) fun h0 => by
      refine hreg' _ hφp (ContinuousLinearMap.ext fun w => ?_)
      obtain ⟨v, rfl⟩ := (bijective_mfderiv_diffeomorph φ p).2 w
      exact congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L v) h0
  refine ⟨r, hr, fun i => ?_⟩
  rw [frameGradient, mapFraming_apply]
  exact congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L (F p (EuclideanSpace.single i 1)))
    hrL

/-- **A diffeomorphism which moves the surface** carries the condition at the normal points to the
one for the new surface, if it is the identity near the base points and the ball of the chart. -/
theorem IsSidePinned.moved (hp : IsSidePinned h σ γ χ δ F) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hh' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h') (hreg : ∀ p, h p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0)
    (hreg' : ∀ p, h' p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h' p ≠ 0) (φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M)
    (hφ : ∀ p, SignType.sign (h' (φ p)) = SignType.sign (h p)) (hγ : ∀ j, h (γ j 1) = 0) {U : Set M}
    (hU : IsOpen U) (hZU : sideZeros γ χ σ ⊆ U) (hfix : ∀ p ∈ U, φ p = p)
    (hγU : ∀ j τ, |τ| < δ → γ j (Circle.exp τ) ∈ U) :
    IsSidePinned h' σ γ χ δ (mapFraming φ (by simp) F) := by
  have hmap : ∀ p ∈ U, mapFraming φ (by simp) F p = F p := fun p hp =>
    mapFraming_of_eventuallyEq φ ((hU.eventually_mem hp).mono hfix)
  have hγZ : ∀ j, γ j 1 ∈ U := fun j => hZU (.inl ⟨j, rfl⟩)
  have hball : ∀ v ∈ startBall σ, mapFraming φ (by simp) F (χ v) = F (χ v) := fun v hv =>
    hmap _ (hZU (.inr (mem_image_of_mem χ hv)))
  have hvel : ∀ j τ, |τ| < δ →
      frameVelocity (mapFraming φ (by simp) F) (γ j) τ = frameVelocity F (γ j) τ := fun j τ hτ =>
    frameVelocity_congr EventuallyEq.rfl (hmap _ (hγU j τ hτ))
  refine ⟨fun j => ?_, fun j τ hτ => ?_, fun v hv => hball v hv ▸ hp.model v hv,
    fun v hv => hball v hv ▸ hp.vertical v hv, fun q hq hz hpos => ?_⟩
  · obtain ⟨r, hr, hrF⟩ := exists_frameGradient_moved (F := F) hh hh' hreg hreg' φ hφ (hγ j)
    rw [hfix _ (hγZ j)] at hrF
    simp only [IsCombingZero, hrF, mul_left_comm σ]
    exact ⟨by simp [(hp.zero j).1.1, (hp.zero j).1.2], mul_pos hr (hp.zero j).2⟩
  · have hτ' : |τ| < δ := (abs_of_pos hτ.1).trans_lt hτ.2
    rw [hvel j τ hτ', hvel j (-τ) ((abs_neg τ).trans_lt hτ')]
    exact hp.leaves j τ hτ
  · obtain ⟨p, rfl⟩ : ∃ p, φ p = q := φ.surjective q
    have hp0 : h p = 0 := by rw [← sign_eq_zero_iff, ← hφ, hq, sign_zero]
    obtain ⟨r, hr, hrF⟩ := exists_frameGradient_moved (F := F) hh hh' hreg hreg' φ hφ hp0
    simp only [IsCombingZero, hrF, mul_left_comm σ] at hz hpos
    have hpZ := hp.mem p hp0 ⟨(mul_eq_zero.1 hz.1).resolve_left hr.ne',
      (mul_eq_zero.1 hz.2).resolve_left hr.ne'⟩ ((mul_pos_iff_of_pos_left hr).1 hpos)
    rwa [hfix p (hZU hpZ)]

variable [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- **Fans up to homotopy for a moving surface.**  The surface `H t = 0` is moved by the isotopy
`Φ`, which rests on the circles and near the points at which the framing may be normal to it.  If
there are no other such points at any time, the framing has a fan up to homotopy for the surface at
the end. -/
theorem HasLooseFan.move_surface [T2Space M] (hF : HasLooseFan o h σ γ χ F) (hσ : σ = 1 ∨ σ = -1)
    (hγ : ∀ j, Continuous (γ j)) {H : ℝ → M → ℝ} (hH : ∀ t, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (H t))
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p, H t p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (H t) p ≠ 0)
    (hH0 : H 0 = h) {Φ : ℝ → M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M}
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × M => Φ q.1 q.2)
    (h0 : ∀ p, Φ 0 p = p)
    (hside : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p, SignType.sign (H t (Φ t p)) = SignType.sign (h p))
    (hfix : ∀ᶠ p in 𝓝ˢ (sideZeros γ χ σ ∪ ⋃ j, range (γ j)), ∀ t, Φ t p = p)
    (hmem : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p, H t p = 0 → IsCombingZero F (H t) p →
      0 < σ * frameGradient F (H t) p 0 → p ∈ sideZeros γ χ σ) :
    HasLooseFan o (H 1) σ γ χ F := by
  subst hH0
  obtain ⟨G, Θ, ⟨δ, hδ, K, hK, rfl, rfl, hp⟩, hΘ⟩ := hF
  obtain ⟨U, hU, hZU, hfixU⟩ := eventually_nhdsSet_iff_exists.1 hfix
  have hZ := subset_union_left.trans hZU
  obtain ⟨δ', hδ', hγU⟩ := exists_pos_forall_mem_of_sideZeros hU hZ hγ
  have hγU' : ∀ j τ, |τ| < min δ δ' → γ j (Circle.exp τ) ∈ U := fun j τ hτ =>
    hγU j τ (hτ.trans_le (min_le_right _ _))
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hγ0 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ j, H t (γ j 1) = 0 := fun t ht j => by
    have h1 := hside t ht (γ j 1)
    rwa [hfixU _ (hZ (.inl ⟨j, rfl⟩)) t, eq_zero_of_isFan (by rcases hσ with rfl | rfl <;> norm_num)
      hΘ j 1, sign_zero, sign_eq_zero_iff] at h1
  have hmove : ∀ {F}, IsSidePinned (H 0) σ γ χ δ F → ∀ t ∈ Icc (0 : ℝ) 1,
      IsSidePinned (H t) σ γ χ (min δ δ') (mapFraming (Φ t) (by simp) F) := fun hF t ht =>
    (hF.anti (min_le_left _ _)).moved (hH 0) (hH t) (hreg 0 h01) (hreg t ht) (Φ t) (hside t ht)
      (hγ0 0 h01) hU hZ (fun p hp => hfixU p hp t) hγU'
  -- the framing has this form for the surfaces at all times
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1, IsSidePinned (H t) σ γ χ (min δ δ') (K 0) := fun t ht => by
    have hp0 := (hp 0).2.anti (min_le_left δ δ')
    refine ⟨fun j => ?_, hp0.leaves, hp0.model, hp0.vertical, hmem t ht⟩
    have h1 : mapFraming (Φ t) (by simp) (K 0) (γ j 1) = K 0 (γ j 1) :=
      mapFraming_of_eventuallyEq _ ((hU.eventually_mem (hZ (.inl ⟨j, rfl⟩))).mono fun p hp =>
        hfixU p hp t)
    simpa only [IsCombingZero, frameGradient, h1] using (hmove (hp 0).2 t ht).zero j
  -- the path from the framing to the carried one
  let ψ : ℝ → M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M := fun t => (Φ (1 - t)).symm.trans (Φ 1)
  have hψ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × M => ψ q.1 q.2 := by
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × M => (Φ q.1).symm q.2 :=
      fun q => contMDiffAt_symm_family hΦ BoundarylessManifold.isInteriorPoint
    have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
        fun q : ℝ × M => (1 - q.1, q.2) :=
      ((contDiff_const.sub contDiff_id).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
    exact (Φ 1).contMDiff.comp (h1.comp h2)
  have hinv : ∀ t {p q}, Φ t q = p → (Φ t).symm p = q := fun t p q hq => by
    rw [← hq, Diffeomorph.symm_apply_apply]
  have hψ0 : ψ 0 = Diffeomorph.refl (𝓡 3) M ∞ := Diffeomorph.ext fun p => by simp [ψ]
  have hψ1 : ψ 1 = Φ 1 := Diffeomorph.ext fun p => by
    simp [ψ, hinv 0 (h0 p)]
  have hpath : IsSideHomotopic o (H 1) σ γ χ (K 0) (mapFraming (Φ 1) (by simp) (K 0)) := by
    refine ⟨min δ δ', lt_min hδ hδ', fun t => mapFraming (ψ t) (by simp) (K 0),
      continuous_mapFraming_family hψ (K := fun _ => K 0) ((hp 0).1.1.comp
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd)), ?_, ?_, fun t => ⟨?_, ?_⟩⟩
    · exact funext fun p => mapFraming_of_eventuallyEq _ (Eventually.of_forall fun q => by
        simp [hψ0])
    · simp [hψ1]
    · exact (hp 0).1.map_diffeomorph (ψ t) (o.preserves_of_diffeomorph_family ψ hψ hψ0 t)
        fun p v => mapFraming_apply ..
    · have ht : 1 - (t : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 t.2.2, sub_le_self _ t.2.1⟩
      have hψt : ∀ {p q}, Φ (1 - t) q = p → ψ t p = Φ 1 q := fun hq => congrArg (Φ 1) (hinv _ hq)
      refine (hpt _ ht).moved (hH _) (hH 1) (hreg _ ht) (hreg 1 h11) (ψ t) (fun p => ?_)
        (hγ0 _ ht) hU hZ (fun p hp => (hψt (hfixU p hp _)).trans (hfixU p hp 1)) hγU'
      obtain ⟨q, hq⟩ : ∃ q, Φ (1 - t) q = p := (Φ (1 - t)).surjective p
      rw [hψt hq, hside 1 h11, ← hq, hside _ ht]
  have hcarry : IsSideHomotopic o (H 1) σ γ χ (mapFraming (Φ 1) (by simp) (K 0))
      (mapFraming (Φ 1) (by simp) (K 1)) :=
    ⟨min δ δ', lt_min hδ hδ', fun t => mapFraming (Φ 1) (by simp) (K t),
      continuous_mapFraming_family (Φ := fun _ => Φ 1) ((Φ 1).contMDiff.comp contMDiff_snd) hK, rfl,
      rfl, fun t => ⟨(hp t).1.map_diffeomorph (Φ 1) (o.preserves_of_diffeomorph_family Φ hΦ
        (Diffeomorph.ext h0) 1) fun p v => mapFraming_apply .., hmove (hp t).2 1 h11⟩⟩
  -- the fan is carried along
  have hsign : ∀ p, SignType.sign (σ * H 1 (Φ 1 p)) = SignType.sign (σ * H 0 p) := fun p => by
    rw [sign_mul, sign_mul, hside 1 h11]
  have himage : ∀ {P Q : M → Prop}, (∀ p, Q (Φ 1 p) ↔ P p) → Φ 1 '' {p | P p} = {p | Q p} :=
    fun {P Q} hPQ => by
      refine subset_antisymm (image_subset_iff.2 fun p hp => (hPQ p).2 hp) fun p hp => ?_
      obtain ⟨q, rfl⟩ : ∃ q, Φ 1 q = p := (Φ 1).surjective p
      exact ⟨q, (hPQ q).1 hp, rfl⟩
  have hfan := hΘ.map_diffeomorph (Φ 1) (G := mapFraming (Φ 1) (by simp) (K 1))
    fun p v => mapFraming_apply ..
  rw [himage (Q := fun p => 0 ≤ σ * H 1 p) fun p => by rw [← sign_nonneg_iff, hsign,
    sign_nonneg_iff], himage (Q := fun p => σ * H 1 p ≤ 0) fun p => by rw [← sign_nonpos_iff, hsign,
    sign_nonpos_iff], show (fun j z => Φ 1 (γ j z)) = γ from funext fun j => funext fun z =>
      hfixU _ (hZU (.inr (mem_iUnion.2 ⟨j, z, rfl⟩))) 1] at hfan
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hfan
  exact ⟨mapFraming (Φ 1) (by simp) (K 1), Φ 1 ∘ Θ, hpath.trans hcarry, h1, h2, h3, h4, h5,
    fun v hv hv2 => (h6 v hv hv2).trans (hfixU _ (hZ (.inr (mem_image_of_mem _
      (add_fanInversion_mem_startBall hv2)))) 1), h7⟩

end FurtherProofs.KuperbergFramed
