/-
Framings carried by diffeomorphisms which do not move the points of a surface.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.LooseFan

/-!
# Diffeomorphisms which rest on the surface

The condition on a framing at the points where its first vector is normal to a surface concerns the
directions along the surface and the two sides only. So it is kept by a diffeomorphism which does
not move the points of the surface, keeps the sides and is the identity near the singular point, and
a smooth family of such diffeomorphisms carries a path of framings to a path of framings.

## Main results

* `FurtherProofs.KuperbergFramed.IsSidePinned.carried`: one diffeomorphism.
* `FurtherProofs.KuperbergFramed.IsSideHomotopic.carried`: a family of diffeomorphisms.
* `FurtherProofs.KuperbergFramed.isFan_mapFraming`: the carried fan.
-/

open Set Filter Kuperberg Manifold
open scoped Manifold ContDiff Topology

namespace FurtherProofs.KuperbergFramed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {h : M → ℝ} {σ δ : ℝ} {g : ℕ}
  {γ : Fin g → Circle → M} {χ : EuclideanSpace ℝ (Fin 3) → M}
  {F G : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

omit [IsManifold (𝓡 3) ∞ M] in
/-- **A diffeomorphism which does not move the points of the surface** keeps the form of a framing
at the points where its first vector is normal to the surface. -/
theorem IsSidePinned.carried (hp : IsSidePinned h σ γ χ δ F) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ p, h p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0) (hγ : ∀ j z, h (γ j z) = 0)
    (φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M) (hfix : ∀ p, h p = 0 → φ p = p)
    (hside : ∀ p, (h (φ p) ≤ 0 ↔ h p ≤ 0) ∧ (0 ≤ h (φ p) ↔ 0 ≤ h p))
    (hχ : ∀ᶠ p in 𝓝ˢ (χ '' startBall σ), φ p = p) :
    IsSidePinned h σ γ χ δ (mapFraming φ (by simp) F) := by
  have hgrad : ∀ p, h p = 0 → ∃ r : ℝ, 0 < r ∧ ∀ i,
      frameGradient (mapFraming φ (by simp) F) h p i = r * frameGradient F h p i := fun p hp => by
    obtain ⟨r, hr, hrF⟩ := exists_frameGradient_mapFraming (F := F) hh hreg φ hside hp
    rw [hfix p hp] at hrF
    exact ⟨r, hr, hrF⟩
  have hball : ∀ v ∈ startBall σ, mapFraming φ (by simp) F (χ v) = F (χ v) := fun v hv =>
    mapFraming_of_eventuallyEq φ (mem_nhdsSet_iff_forall.1 hχ _ (mem_image_of_mem χ hv))
  have hvel : ∀ j τ, frameVelocity (mapFraming φ (by simp) F) (γ j) τ = frameVelocity F (γ j) τ :=
    fun j τ => by
      have h1 := frameVelocity_map_diffeomorph φ (F := F) (fun p v => mapFraming_apply φ (by simp) F
        p v) (γ j) τ
      rwa [show (fun z => φ (γ j z)) = γ j from funext fun z => hfix _ (hγ j z)] at h1
  refine ⟨fun j => ?_, fun j τ hτ => ?_, fun v hv => hball v hv ▸ hp.model v hv,
    fun v hv => hball v hv ▸ hp.vertical v hv, fun p hp0 hz hpos => ?_⟩
  · obtain ⟨r, hr, hrF⟩ := hgrad _ (hγ j 1)
    simp only [IsCombingZero, hrF, mul_left_comm σ]
    exact ⟨by simp [(hp.zero j).1.1, (hp.zero j).1.2], mul_pos hr (hp.zero j).2⟩
  · rw [hvel, hvel]
    exact hp.leaves j τ hτ
  · obtain ⟨r, hr, hrF⟩ := hgrad p hp0
    simp only [IsCombingZero, hrF, mul_left_comm σ] at hz hpos
    exact hp.mem p hp0 ⟨(mul_eq_zero.1 hz.1).resolve_left hr.ne',
      (mul_eq_zero.1 hz.2).resolve_left hr.ne'⟩ ((mul_pos_iff_of_pos_left hr).1 hpos)

/-- A path of framings carried by a smooth family of diffeomorphisms is a path of framings. -/
theorem continuous_mapFraming_family [T2Space M] {Φ : ℝ → M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M}
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × M => Φ q.1 q.2)
    {K : unitInterval → (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
    (hK : Continuous fun q : (unitInterval × M) × EuclideanSpace ℝ (Fin 3) =>
      (⟨q.1.2, K q.1.1 q.1.2 q.2⟩ : TangentBundle (𝓡 3) M)) :
    Continuous fun q : (unitInterval × M) × EuclideanSpace ℝ (Fin 3) =>
      (⟨q.1.2, mapFraming (Φ q.1.1) (by simp) (K q.1.1) q.1.2 q.2⟩ : TangentBundle (𝓡 3) M) := by
  have hsymm : Continuous fun q : ℝ × M => (Φ q.1).symm q.2 := continuous_iff_continuousAt.2
    fun q => (contMDiffAt_symm_family hΦ BoundarylessManifold.isInteriorPoint).continuousAt
  have ht : Continuous fun q : (unitInterval × M) × EuclideanSpace ℝ (Fin 3) => (q.1.1 : ℝ) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
  have hc : Continuous fun q : (unitInterval × M) × EuclideanSpace ℝ (Fin 3) =>
      tangentMap (𝓡 3) (𝓡 3) (Φ q.1.1) (⟨(Φ q.1.1).symm q.1.2,
        K q.1.1 ((Φ q.1.1).symm q.1.2) q.2⟩ : TangentBundle (𝓡 3) M) :=
    (continuous_tangentMap_family (θ := fun t => Φ t) hΦ).comp (ht.prodMk (hK.comp
      (((continuous_fst.comp continuous_fst).prodMk (hsymm.comp (ht.prodMk
        (continuous_snd.comp continuous_fst)))).prodMk continuous_snd)))
  refine hc.congr fun ⟨⟨t, q⟩, v⟩ => ?_
  obtain ⟨p, rfl⟩ := (Φ t).surjective q
  have hp : (Φ t).symm (Φ t p) = p := (Φ t).symm_apply_apply p
  change tangentMap (𝓡 3) (𝓡 3) (Φ t) (⟨(Φ t).symm (Φ t p), K t ((Φ t).symm (Φ t p)) v⟩ :
    TangentBundle (𝓡 3) M) = ⟨Φ t p, mapFraming (Φ t) (by simp) (K t) (Φ t p) v⟩
  rw [hp, tangentMap, mapFraming_apply]

/-- **A family of diffeomorphisms which do not move the points of the surface** carries a path of
framings to one. -/
theorem IsSideHomotopic.carried [T2Space M] (hFG : IsSideHomotopic o h σ γ χ F G)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hreg : ∀ p, h p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0)
    (hγ : ∀ j z, h (γ j z) = 0) {Φ : ℝ → M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M}
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × M => Φ q.1 q.2)
    (ho : ∀ t, o.Preserves o (Φ t)) (hfix : ∀ t p, h p = 0 → Φ t p = p)
    (hside : ∀ t p, (h (Φ t p) ≤ 0 ↔ h p ≤ 0) ∧ (0 ≤ h (Φ t p) ↔ 0 ≤ h p))
    (hχ : ∀ t, ∀ᶠ p in 𝓝ˢ (χ '' startBall σ), Φ t p = p) :
    IsSideHomotopic o h σ γ χ (mapFraming (Φ 0) (by simp) F) (mapFraming (Φ 1) (by simp) G) := by
  obtain ⟨δ, hδ, K, hK, rfl, rfl, hp⟩ := hFG
  exact ⟨δ, hδ, fun t => mapFraming (Φ t) (by simp) (K t), continuous_mapFraming_family hΦ hK, rfl,
    rfl, fun t => ⟨(hp t).1.map_diffeomorph (Φ t) (ho t) fun p v => mapFraming_apply ..,
      (hp t).2.carried hh hreg hγ (Φ t) (hfix t) (hside t) (hχ t)⟩⟩

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- An injective map which does not move the points of the surface and keeps one side keeps both. -/
theorem side_iff_of_fix (hσ : σ = 1 ∨ σ = -1) {φ : M → M} (hφ : Function.Injective φ)
    (hfix : ∀ p, h p = 0 → φ p = p) (hpos : ∀ p, 0 < σ * h (φ p) ↔ 0 < σ * h p) (p : M) :
    (h (φ p) ≤ 0 ↔ h p ≤ 0) ∧ (0 ≤ h (φ p) ↔ 0 ≤ h p) := by
  have h0 : h (φ p) = 0 ↔ h p = 0 :=
    ⟨fun h1 => by rwa [hφ (hfix _ h1)] at h1, fun h1 => by rwa [hfix p h1]⟩
  have h1 := hpos p
  rcases hσ with rfl | rfl
  · simp only [one_mul] at h1
    exact ⟨by rw [← not_lt, ← not_lt, h1], by rw [le_iff_lt_or_eq, le_iff_lt_or_eq, h1, eq_comm, h0,
      eq_comm]⟩
  · simp only [neg_one_mul, neg_pos] at h1
    exact ⟨by rw [le_iff_lt_or_eq, le_iff_lt_or_eq, h1, h0], by rw [← not_lt, ← not_lt, h1]⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- **A fan carried by a diffeomorphism** which keeps the sides and rests on the circles. -/
theorem isFan_mapFraming {e Θ : EuclideanSpace ℝ (Fin 3) → M} (hσ : σ = 1 ∨ σ = -1)
    (hΘ : IsPresentedFraming.IsFan G {p | 0 ≤ σ * h p} {p | σ * h p ≤ 0} γ σ e Θ)
    (φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M) (hγ : ∀ j z, φ (γ j z) = γ j z)
    (hside : ∀ p, (h (φ p) ≤ 0 ↔ h p ≤ 0) ∧ (0 ≤ h (φ p) ↔ 0 ≤ h p)) :
    IsPresentedFraming.IsFan (mapFraming φ (by simp) G) {p | 0 ≤ σ * h p} {p | σ * h p ≤ 0} γ σ
      (φ ∘ e) (φ ∘ Θ) := by
  have himage : ∀ P : ℝ → Prop, (∀ p, P (h (φ p)) ↔ P (h p)) → φ '' {p | P (h p)} = {p | P (h p)} :=
    fun P hP => by
      refine subset_antisymm (image_subset_iff.2 fun p hp => (hP p).2 hp) fun p hp => ?_
      obtain ⟨y, rfl⟩ : ∃ y, φ y = p := φ.surjective p
      exact ⟨y, (hP y).1 hp, rfl⟩
  have hfan := hΘ.map_diffeomorph φ (G := mapFraming φ (by simp) G) fun p v => mapFraming_apply ..
  rwa [himage (fun r => 0 ≤ σ * r) fun p => ?_, himage (fun r => σ * r ≤ 0) fun p => ?_,
    funext fun j => funext (hγ j)] at hfan
  · rcases hσ with rfl | rfl
    · simpa using (hside p).1
    · simpa using (hside p).2
  · rcases hσ with rfl | rfl
    · simpa using (hside p).2
    · simpa using (hside p).1

omit [IsManifold (𝓡 3) ∞ M] in
/-- **A fan carried by a diffeomorphism** which keeps the sides and rests on the circles and on the
ball in which the fan starts. -/
theorem isFan_carried {Θ : EuclideanSpace ℝ (Fin 3) → M} (hσ : σ = 1 ∨ σ = -1)
    (hΘ : IsPresentedFraming.IsFan G {p | 0 ≤ σ * h p} {p | σ * h p ≤ 0} γ σ
      (fun q => χ (!₂[0, σ / 2, 0] + q)) Θ)
    (φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M) (hγ : ∀ j z, φ (γ j z) = γ j z)
    (hside : ∀ p, (h (φ p) ≤ 0 ↔ h p ≤ 0) ∧ (0 ≤ h (φ p) ↔ 0 ≤ h p))
    (hχ : ∀ v ∈ startBall σ, φ (χ v) = χ v) :
    IsPresentedFraming.IsFan (mapFraming φ (by simp) G) {p | 0 ≤ σ * h p} {p | σ * h p ≤ 0} γ σ
      (fun q => χ (!₂[0, σ / 2, 0] + q)) (φ ∘ Θ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := isFan_mapFraming hσ hΘ φ hγ hside
  exact ⟨h1, h2, h3, h4, h5, fun v hv hv2 => (h6 v hv hv2).trans
    (hχ _ (add_fanInversion_mem_startBall hv2)), h7⟩

end FurtherProofs.KuperbergFramed
