/-
Paths of framings which keep their form on both sides of a Heegaard surface.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.LooseFanSide
import Canon.Lemmas.FurtherProofs.KuperbergFramed.LooseScalar

/-!
# Paths of loosely presented framings

Two framings which are loosely presented by one Heegaard diagram can be compared along paths of
framings whose first vector becomes normal to the surface at the base points of the circles only,
and in the balls in which the fans start.

## Main definitions

* `startSet χ`: the balls of the chart `χ` in which the fans start.
* `IsPinnedHomotopic o h α β χ F G`: the framings `F` and `G` are joined by such a path.

## Main results

* `IsPinnedHomotopic.isLooselyPresented`: the diagram presents the framing at the end of the path.
* `IsPinnedHomotopic.transfer`: the path for a framing which is the same on the surface.
-/

open Set Filter Kuperberg Manifold Manifold3.KKT
open scoped Manifold ContDiff Topology

namespace FurtherProofs.KuperbergFramed

section Definitions

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The balls of the chart `χ` in which the fans of the two sides start. -/
def startSet (χ : EuclideanSpace ℝ (Fin 3) → M) : Set M := χ '' (startBall 1 ∪ startBall (-1))

/-- The framings `F` and `G` are joined by a path of framings whose first vector keeps its form at
the base points of the circles `α` and `β` and in the balls of the chart `χ` in which the fans
start, and at no other points becomes normal to the surface `h = 0`. -/
def IsPinnedHomotopic (o : Manifold.Orientation (𝓡 3) M) (h : M → ℝ) {g : ℕ}
    (α β : Fin g → Circle → M) (χ : EuclideanSpace ℝ (Fin 3) → M)
    (F G : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p) : Prop :=
  ∃ δ > 0, ∃ K : unitInterval → (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p,
    (Continuous fun q : (unitInterval × M) × EuclideanSpace ℝ (Fin 3) =>
      (⟨q.1.2, K q.1.1 q.1.2 q.2⟩ : TangentBundle (𝓡 3) M)) ∧
    K 0 = F ∧ K 1 = G ∧
      ∀ t, IsFraming o (K t) ∧ IsSidePinned h (-1) α χ δ (K t) ∧ IsSidePinned h 1 β χ δ (K t)

variable {o : Manifold.Orientation (𝓡 3) M} {h : M → ℝ} {σ : ℝ} {g : ℕ}
  {α β γ : Fin g → Circle → M} {χ : EuclideanSpace ℝ (Fin 3) → M}
  {F F' G : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- A path of framings can be run backwards. -/
theorem IsSideHomotopic.symm (hF : IsSideHomotopic o h σ γ χ F G) :
    IsSideHomotopic o h σ γ χ G F := by
  obtain ⟨δ, hδ, K, hK, h0, h1, hp⟩ := hF
  exact ⟨δ, hδ, fun t => K (unitInterval.symm t), hK.comp (f := fun q : (unitInterval × M) ×
    EuclideanSpace ℝ (Fin 3) => ((unitInterval.symm q.1.1, q.1.2), q.2)) (by fun_prop), by simpa,
    by simpa, fun t => hp _⟩

/-- A path of framings can be run backwards. -/
theorem IsPinnedHomotopic.symm (hF : IsPinnedHomotopic o h α β χ F G) :
    IsPinnedHomotopic o h α β χ G F := by
  obtain ⟨δ, hδ, K, hK, h0, h1, hp⟩ := hF
  exact ⟨δ, hδ, fun t => K (unitInterval.symm t), hK.comp (f := fun q : (unitInterval × M) ×
    EuclideanSpace ℝ (Fin 3) => ((unitInterval.symm q.1.1, q.1.2), q.2)) (by fun_prop), by simpa,
    by simpa, fun t => hp _⟩

/-- Two paths of framings which have a property, joined one after the other. -/
theorem exists_framingPath_trans_of {Q : ((p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ]
      TangentSpace (𝓡 3) p) → Prop}
    {K L : unitInterval → (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
    (hK : Continuous fun q : (unitInterval × M) × EuclideanSpace ℝ (Fin 3) =>
      (⟨q.1.2, K q.1.1 q.1.2 q.2⟩ : TangentBundle (𝓡 3) M))
    (hL : Continuous fun q : (unitInterval × M) × EuclideanSpace ℝ (Fin 3) =>
      (⟨q.1.2, L q.1.1 q.1.2 q.2⟩ : TangentBundle (𝓡 3) M))
    (hKL : L 0 = K 1) (hKQ : ∀ t, Q (K t)) (hLQ : ∀ t, Q (L t)) :
    ∃ J : unitInterval → (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p,
      (Continuous fun q : (unitInterval × M) × EuclideanSpace ℝ (Fin 3) =>
        (⟨q.1.2, J q.1.1 q.1.2 q.2⟩ : TangentBundle (𝓡 3) M)) ∧
      J 0 = K 0 ∧ J 1 = L 1 ∧ ∀ t, Q (J t) := by
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have hproj : Continuous fun q : (unitInterval × M) × EuclideanSpace ℝ (Fin 3) => (q.1.1 : ℝ) := by
    fun_prop
  have hm : ∀ {u : ℝ → ℝ}, Continuous u → Continuous fun q :
      (unitInterval × M) × EuclideanSpace ℝ (Fin 3) =>
        (((projIcc (0 : ℝ) 1 h01 (u q.1.1), q.1.2), q.2) :
          (unitInterval × M) × EuclideanSpace ℝ (Fin 3)) := fun hu =>
    ((continuous_projIcc.comp (hu.comp hproj)).prodMk (by fun_prop)).prodMk continuous_snd
  refine ⟨fun t => if (t : ℝ) ≤ 1 / 2 then K (projIcc 0 1 h01 (2 * t)) else
    L (projIcc 0 1 h01 (2 * t - 1)), ?_, ?_, ?_, fun t => ?_⟩
  · have key : (fun q : (unitInterval × M) × EuclideanSpace ℝ (Fin 3) =>
        (⟨q.1.2, (if (q.1.1 : ℝ) ≤ 1 / 2 then K (projIcc 0 1 h01 (2 * q.1.1)) else
          L (projIcc 0 1 h01 (2 * q.1.1 - 1))) q.1.2 q.2⟩ : TangentBundle (𝓡 3) M)) =
        fun q => if (q.1.1 : ℝ) ≤ 1 / 2 then
          (⟨q.1.2, K (projIcc 0 1 h01 (2 * q.1.1)) q.1.2 q.2⟩ : TangentBundle (𝓡 3) M)
          else ⟨q.1.2, L (projIcc 0 1 h01 (2 * q.1.1 - 1)) q.1.2 q.2⟩ := by
      funext q
      split_ifs <;> rfl
    rw [key]
    refine Continuous.if_le (hK.comp (hm (continuous_const_mul (2 : ℝ))))
      (hL.comp (hm ((continuous_const_mul (2 : ℝ)).sub continuous_const))) hproj continuous_const
      fun q hq => ?_
    have e₁ : projIcc (0 : ℝ) 1 h01 (2 * (q.1.1 : ℝ)) = 1 := by
      rw [hq]
      exact projIcc_of_right_le h01 (by norm_num)
    have e₂ : projIcc (0 : ℝ) 1 h01 (2 * (q.1.1 : ℝ) - 1) = 0 := by
      rw [hq]
      exact projIcc_of_le_left h01 (by norm_num)
    simp only [e₁, e₂, hKL]
  · have h : ((0 : unitInterval) : ℝ) ≤ 1 / 2 := by simp
    simp only [if_pos h]
    rw [projIcc_of_le_left h01 (by simp)]
    rfl
  · have h : ¬((1 : unitInterval) : ℝ) ≤ 1 / 2 := by norm_num
    simp only [if_neg h]
    rw [projIcc_of_right_le h01 (by norm_num)]
    rfl
  · dsimp only
    split_ifs
    exacts [hKQ _, hLQ _]

/-- Paths of framings can be joined. -/
theorem IsPinnedHomotopic.trans (hF : IsPinnedHomotopic o h α β χ F F')
    (hG : IsPinnedHomotopic o h α β χ F' G) : IsPinnedHomotopic o h α β χ F G := by
  obtain ⟨δ₁, hδ₁, K, hK, rfl, rfl, hKp⟩ := hF
  obtain ⟨δ₂, hδ₂, L, hL, hLK, rfl, hLp⟩ := hG
  have h₁ := min_le_left δ₁ δ₂
  have h₂ := min_le_right δ₁ δ₂
  exact ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, exists_framingPath_trans_of (Q := fun J => IsFraming o J ∧
    IsSidePinned h (-1) α χ (min δ₁ δ₂) J ∧ IsSidePinned h 1 β χ (min δ₁ δ₂) J) hK hL hLK
    (fun t => ⟨(hKp t).1, (hKp t).2.1.anti h₁, (hKp t).2.2.anti h₁⟩)
    fun t => ⟨(hLp t).1, (hLp t).2.1.anti h₂, (hLp t).2.2.anti h₂⟩⟩

/-- The path on the lower side. -/
theorem IsPinnedHomotopic.lower (hF : IsPinnedHomotopic o h α β χ F G) :
    IsSideHomotopic o h (-1) α χ F G :=
  let ⟨δ, hδ, K, hK, h0, h1, hp⟩ := hF
  ⟨δ, hδ, K, hK, h0, h1, fun t => ⟨(hp t).1, (hp t).2.1⟩⟩

/-- The path on the upper side. -/
theorem IsPinnedHomotopic.upper (hF : IsPinnedHomotopic o h α β χ F G) :
    IsSideHomotopic o h 1 β χ F G :=
  let ⟨δ, hδ, K, hK, h0, h1, hp⟩ := hF
  ⟨δ, hδ, K, hK, h0, h1, fun t => ⟨(hp t).1, (hp t).2.2⟩⟩

/-- The two framings are homotopic. -/
theorem IsPinnedHomotopic.framingHomotopic (hF : IsPinnedHomotopic o h α β χ F G) :
    FramingHomotopic o F G :=
  let ⟨_, _, K, hK, h0, h1, hp⟩ := hF
  ⟨K, hK, fun t => (hp t).1, h0, h1⟩

/-- A fan up to homotopy, for the framing at the end of a path. -/
theorem HasLooseFan.of_isSideHomotopic (hF : HasLooseFan o h σ γ χ F)
    (hFG : IsSideHomotopic o h σ γ χ F G) : HasLooseFan o h σ γ χ G :=
  let ⟨G', Θ, h₁, h₂⟩ := hF
  ⟨G', Θ, hFG.symm.trans h₁, h₂⟩

/-- **The diagram presents the framing at the end of the path.** -/
theorem IsPinnedHomotopic.isLooselyPresented (hFG : IsPinnedHomotopic o h α β χ F G)
    (hF : IsLooselyPresented o F h α β χ) : IsLooselyPresented o G h α β χ :=
  ⟨hF.chart, hF.off, hF.lower.of_isSideHomotopic hFG.lower, hF.upper.of_isSideHomotopic hFG.upper⟩

end Definitions

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {h : M → ℝ} {σ δ : ℝ} {g : ℕ}
  {α β γ : Fin g → Circle → M} {χ : VecThree → M}
  {F F' G G' : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The form of a framing on one side depends on its values on the surface and in the ball. -/
theorem IsSidePinned.congr_surface (hF : IsSidePinned h σ γ χ δ F) (hγ : ∀ j z, h (γ j z) = 0)
    (hσ : σ = 1 ∨ σ = -1) (hG : ∀ p, h p = 0 ∨ p ∈ startSet χ → G p = F p) :
    IsSidePinned h σ γ χ δ G := by
  have hgrad : ∀ p, h p = 0 → frameGradient G h p = frameGradient F h p := fun p hp => by
    funext i
    rw [frameGradient, frameGradient, hG p (.inl hp)]
  have hball : ∀ v ∈ startBall σ, G (χ v) = F (χ v) := fun v hv =>
    hG _ (.inr (mem_image_of_mem χ (by
      rcases hσ with rfl | rfl
      exacts [.inl hv, .inr hv])))
  have hv : ∀ j τ, frameVelocity G (γ j) τ = frameVelocity F (γ j) τ := fun j τ =>
    frameVelocity_congr EventuallyEq.rfl (hG _ (.inl (hγ j _)))
  refine ⟨fun j => ?_, fun j τ hτ => ?_, fun v hv => hball v hv ▸ hF.model v hv,
    fun v hv => hball v hv ▸ hF.vertical v hv, fun p hp hz hpos => ?_⟩
  · rw [IsCombingZero, hgrad _ (hγ j 1)]
    exact hF.zero j
  · rw [hv, hv]
    exact hF.leaves j τ hτ
  · rw [IsCombingZero, hgrad p hp] at hz
    rw [hgrad p hp] at hpos
    exact hF.mem p hp hz hpos

/-- **The path for a framing which is the same on the surface** and in the balls in which the fans
start. -/
theorem IsPinnedHomotopic.transfer (hF : IsPinnedHomotopic o h α β χ F F') (hG : IsFraming o G)
    (hα : ∀ i z, h (α i z) = 0) (hβ : ∀ j z, h (β j z) = 0)
    (hGF : ∀ p, h p = 0 ∨ p ∈ startSet χ → G p = F p) :
    ∃ G', IsPinnedHomotopic o h α β χ G G' ∧ ∀ p, h p = 0 ∨ p ∈ startSet χ → G' p = F' p := by
  obtain ⟨δ, hδ, K, hK, rfl, rfl, hp⟩ := hF
  have hK0 : IsFraming o (K 0) := (hp 0).1
  have hdet : ∀ t x, 0 < (frameRatio (K 0) (K t) x).det := fun t x =>
    det_frameRatio_pos (hK0.2 x) ((hp t).1.2 x)
  have hL : ∀ t p, h p = 0 ∨ p ∈ startSet χ → frameMul G (frameRatio (K 0) (K t)) p = K t p :=
    fun t p h1 => by
      refine LinearEquiv.ext fun v => ?_
      rw [frameMul_apply G _ (bijective_frameRatio p), frameRatio_apply, hGF p h1,
        LinearEquiv.apply_symm_apply]
  refine ⟨_, ⟨δ, hδ, fun t => frameMul G (frameRatio (K 0) (K t)), continuous_frameMul_family hG
    (continuous_frameRatio hK hK0) hdet, ?_, rfl, fun t => ⟨isFraming_frameMul hG
      ((continuous_frameRatio hK hK0).comp (Continuous.prodMk_right t)) (hdet t),
      (hp t).2.1.congr_surface hα (.inr rfl) (hL t),
      (hp t).2.2.congr_surface hβ (.inl rfl) (hL t)⟩⟩, hL 1⟩
  refine funext fun p => LinearEquiv.ext fun v => ?_
  rw [frameMul_apply G _ (bijective_frameRatio p), frameRatio_apply, LinearEquiv.symm_apply_apply]

end FurtherProofs.KuperbergFramed
