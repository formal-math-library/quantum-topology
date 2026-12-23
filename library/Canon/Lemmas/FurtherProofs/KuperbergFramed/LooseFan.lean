/-
Framings of a handlebody that have a fan up to homotopy.
-/
import Canon.Kuperberg.Presentation
import Canon.Lemmas.Kuperberg.FramedCodeUnique
import Canon.Lemmas.Kuperberg.FramedDiagramDiffeomorph
import Canon.Lemmas.Kuperberg.PresentedDiffeomorph
import Canon.Lemmas.Manifold.FamilyInverse
import Canon.Lemmas.Manifold.FramingDiffeomorph
import Canon.Lemmas.Manifold.FramingHomotopy
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily

/-!
# Fans up to homotopy

A framing is presented by a Heegaard diagram when its first vector never points against the fans of
the two handlebodies, which arrive at the surface exactly along the normal of the framing. After an
isotopy of the circles a fan of the handlebody is moved along, and then it arrives in another
direction. So the condition is relaxed here to one on the homotopy class of the framing on one of
the handlebodies: the framing can be deformed to one with a fan, and on the way its zeros on the
surface which belong to this handlebody stay where they are, and do not turn.

## Main definitions

* `startBall σ`: the ball in which the fan of the side `σ` starts, in a chart around the singular
  point of the combing.
* `IsSidePinned h σ γ χ δ F`: on the surface `h = 0` the first vector of `F` is normal and points to
  the side `σ` at the base points of the circles `γ` and in this ball of the chart `χ` only, where
  it has the prescribed form.
* `IsSideHomotopic o h σ γ χ F G`: the framings `F` and `G` are homotopic through such framings.
* `HasLooseFan o h σ γ χ F`: the framing `F` has a fan on the side `σ` up to such a homotopy.

## Main results

* `hasLooseFan_of_isFan`: a fan is a fan up to homotopy.
* `HasLooseFan.isotopy`: the condition survives an isotopy of the circles, for the same framing.
-/

open Set Filter Kuperberg Manifold
open IsPresentedFraming (IsFan bijective_mfderiv_diffeomorph fanInversion modelCombing)
open scoped Manifold ContDiff Topology

namespace FurtherProofs.KuperbergFramed

section Definitions

variable {B : Type*} [TopologicalSpace B] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {M : Type*} [TopologicalSpace M] [ChartedSpace B M] [IsManifold I ∞ M]

/-- The ball around the point `(0, σ / 2, 0)` from which the fan of the side `σ` starts in a chart
around the singular point of the combing. All fans of this side are the same there. -/
def startBall (σ : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  Metric.closedBall !₂[0, σ / 2, 0] (1 / 2)

/-- The points at which the first vector of a framing presented in the chart `χ` may be normal to
the surface and point into the handlebody of the circles `γ`: their base points, and the ball of the
chart in which the fan starts. -/
def sideZeros {g : ℕ} (γ : Fin g → Circle → M) (χ : EuclideanSpace ℝ (Fin 3) → M) (σ : ℝ) : Set M :=
  range (fun j => γ j 1) ∪ χ '' startBall σ

/-- Where the first vector of the framing `F` is normal to the surface `h = 0` and points to the
side `0 < σ * h`, it has the form which it has for a framing presented by a diagram with the circles
`γ` on this side, in the chart `χ`. -/
structure IsSidePinned (h : M → ℝ) (σ : ℝ) {g : ℕ} (γ : Fin g → Circle → M)
    (χ : EuclideanSpace ℝ (Fin 3) → M) (δ : ℝ)
    (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p) : Prop where
  /-- At the base points of the circles it is normal to the surface and points to this side. -/
  zero : ∀ j, IsCombingZero F h (γ j 1) ∧ 0 < σ * frameGradient F h (γ j 1) 0
  /-- Along the circles it leaves the base points on both sides, as far as `δ`. -/
  leaves : ∀ j, ∀ τ ∈ Ioo 0 δ, 0 < frameVelocity F (γ j) τ 0 ∧ frameVelocity F (γ j) (-τ) 0 < 0
  /-- In the ball of the chart in which the fan starts it is a positive multiple of the model. -/
  model : ∀ v ∈ startBall σ, ∃ c : ℝ, 0 < c ∧
    F (χ v) (EuclideanSpace.single 0 1) = c • mfderiv (𝓡 3) I χ v (modelCombing v)
  /-- In this ball the third direction of the chart is normal to the surface. -/
  vertical : ∀ v ∈ startBall σ, v 2 = 0 → ∀ i ≠ 2,
    inner ℝ ((F (χ v)).symm (mfderiv (𝓡 3) I χ v (EuclideanSpace.single 2 (1 : ℝ))))
      ((F (χ v)).symm (mfderiv (𝓡 3) I χ v (EuclideanSpace.single i (1 : ℝ)))) = 0
  /-- There are no other points of this kind. -/
  mem : ∀ p, h p = 0 → IsCombingZero F h p → 0 < σ * frameGradient F h p 0 → p ∈ sideZeros γ χ σ

/-- The framings `F` and `G` are joined by a path of framings whose first vector keeps its form at
the base points of the circles `γ` and in the ball of the chart `χ`, and at no other points becomes
normal to the surface `h = 0` and points to the side `0 < σ * h`. -/
def IsSideHomotopic (o : Manifold.Orientation I M) (h : M → ℝ) (σ : ℝ) {g : ℕ}
    (γ : Fin g → Circle → M) (χ : EuclideanSpace ℝ (Fin 3) → M)
    (F G : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p) : Prop :=
  ∃ δ > 0, ∃ K : unitInterval → (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p,
    (Continuous fun q : (unitInterval × M) × EuclideanSpace ℝ (Fin 3) =>
      (⟨q.1.2, K q.1.1 q.1.2 q.2⟩ : TangentBundle I M)) ∧
    K 0 = F ∧ K 1 = G ∧ ∀ t, IsFraming o (K t) ∧ IsSidePinned h σ γ χ δ (K t)

/-- Up to a homotopy the framing `F` has a fan on the side `0 ≤ σ * h`, for the circles `γ` and the
chart `χ` around the singular point of the combing. -/
def HasLooseFan (o : Manifold.Orientation I M) (h : M → ℝ) (σ : ℝ) {g : ℕ}
    (γ : Fin g → Circle → M) (χ : EuclideanSpace ℝ (Fin 3) → M)
    (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p) : Prop :=
  ∃ (G : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p)
    (Θ : EuclideanSpace ℝ (Fin 3) → M), IsSideHomotopic o h σ γ χ F G ∧
      IsFan G {p | 0 ≤ σ * h p} {p | σ * h p ≤ 0} γ σ (fun q => χ (!₂[0, σ / 2, 0] + q)) Θ

variable {o : Manifold.Orientation I M} {h : M → ℝ} {σ δ δ' : ℝ} {g : ℕ} {γ γ' : Fin g → Circle → M}
  {χ : EuclideanSpace ℝ (Fin 3) → M}
  {F F' G : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}

/-- The fan starts in the unit ball of the chart. -/
theorem norm_le_one_of_mem_startBall (hσ : σ = 1 ∨ σ = -1) {v : EuclideanSpace ℝ (Fin 3)}
    (hv : v ∈ startBall σ) : ‖v‖ ≤ 1 := by
  have h1 : ‖(!₂[0, σ / 2, 0] : EuclideanSpace ℝ (Fin 3))‖ = 1 / 2 := by
    have : ‖(!₂[0, σ / 2, 0] : EuclideanSpace ℝ (Fin 3))‖ = |σ / 2| := by
      simp [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_sq_eq_abs]
    rw [this]
    rcases hσ with rfl | rfl <;> norm_num [abs_of_nonneg, abs_div]
  rw [startBall, mem_closedBall_iff_norm] at hv
  linarith [norm_le_norm_add_norm_sub' v !₂[0, σ / 2, 0]]

omit [IsManifold I ∞ M] in
/-- The condition concerns a neighbourhood of the base points only. -/
theorem IsSidePinned.anti (hF : IsSidePinned h σ γ χ δ F) (hδ : δ' ≤ δ) :
    IsSidePinned h σ γ χ δ' F :=
  ⟨hF.zero, fun j τ hτ => hF.leaves j τ ⟨hτ.1, hτ.2.trans_le hδ⟩, hF.model, hF.vertical, hF.mem⟩

omit [IsManifold I ∞ M] in
/-- The velocity of a circle depends on the circle and the frame near this point only. -/
theorem frameVelocity_congr {c c' : Circle → M} {τ : ℝ}
    (hc : (fun s : ℝ => c' (Circle.exp s)) =ᶠ[𝓝 τ] fun s => c (Circle.exp s))
    (hF : F' (c (Circle.exp τ)) = F (c (Circle.exp τ))) :
    frameVelocity F' c' τ = frameVelocity F c τ := by
  have key : ∀ q, q = c (Circle.exp τ) → ∀ w : EuclideanSpace ℝ (Fin 3),
      (F' q).symm w = (F (c (Circle.exp τ))).symm w := by
    rintro _ rfl w
    rw [hF]
  refine (key _ hc.eq_of_nhds _).trans (congrArg (F (c (Circle.exp τ))).symm ?_)
  exact congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => L 1) hc.mfderiv_eq

omit [IsManifold I ∞ M] in
/-- The condition for another framing and other circles, which are the same near the base points and
in the ball of the chart. -/
theorem IsSidePinned.congr (hF : IsSidePinned h σ γ χ δ F) (hδ : 0 < δ')
    (hγ : ∀ j τ, |τ| < δ' → γ' j (Circle.exp τ) = γ j (Circle.exp τ) ∧
      F' (γ j (Circle.exp τ)) = F (γ j (Circle.exp τ)))
    (hχ : ∀ v ∈ startBall σ, F' (χ v) = F (χ v))
    (hmem : ∀ p, h p = 0 → IsCombingZero F' h p → 0 < σ * frameGradient F' h p 0 →
      p ∈ sideZeros γ χ σ) : IsSidePinned h σ γ' χ (min δ δ') F' := by
  have h1 : ∀ j, γ' j 1 = γ j 1 := fun j => by simpa using (hγ j 0 (by simpa using hδ)).1
  have hv : ∀ j τ, |τ| < δ' → frameVelocity F' (γ' j) τ = frameVelocity F (γ j) τ := fun j τ hτ =>
    frameVelocity_congr ((continuous_abs.continuousAt.eventually_lt continuousAt_const hτ).mono
      fun s hs => (hγ j s hs).1) (hγ j τ hτ).2
  refine ⟨fun j => ?_, fun j τ hτ => ?_, fun v hv => hχ v hv ▸ hF.model v hv,
    fun v hv => hχ v hv ▸ hF.vertical v hv, ?_⟩
  · have hF1 : F' (γ j 1) = F (γ j 1) := Circle.exp_zero ▸ (hγ j 0 (by simpa using hδ)).2
    rw [h1]
    simpa only [IsCombingZero, frameGradient, hF1] using hF.zero j
  · have hτ' : |τ| < δ' := (abs_of_pos hτ.1).trans_lt (hτ.2.trans_le (min_le_right _ _))
    rw [hv j τ hτ', hv j (-τ) ((abs_neg τ).trans_lt hτ')]
    exact hF.leaves j τ ⟨hτ.1, hτ.2.trans_le (min_le_left _ _)⟩
  · simpa only [sideZeros, h1] using hmem

/-- Another family of circles, which agree with the first one near the base points. -/
theorem IsSideHomotopic.congr (hFG : IsSideHomotopic o h σ γ χ F G) (hδ : 0 < δ')
    (hγ : ∀ j τ, |τ| < δ' → γ' j (Circle.exp τ) = γ j (Circle.exp τ)) :
    IsSideHomotopic o h σ γ' χ F G := by
  obtain ⟨δ, hδ0, K, hK, hF, hG, hp⟩ := hFG
  exact ⟨min δ δ', lt_min hδ0 hδ, K, hK, hF, hG, fun t => ⟨(hp t).1,
    (hp t).2.congr hδ (fun j τ hτ => ⟨hγ j τ hτ, rfl⟩) (fun _ _ => rfl) (hp t).2.mem⟩⟩

/-- A framing of this form is joined to itself. -/
theorem IsSideHomotopic.refl (hF : IsFraming o F) (hδ : 0 < δ) (hp : IsSidePinned h σ γ χ δ F) :
    IsSideHomotopic o h σ γ χ F F :=
  ⟨δ, hδ, fun _ => F, hF.1.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd), rfl,
    rfl, fun _ => ⟨hF, hp⟩⟩

/-- Paths of framings can be joined. -/
theorem IsSideHomotopic.trans (h₁ : IsSideHomotopic o h σ γ χ F F')
    (h₂ : IsSideHomotopic o h σ γ χ F' G) : IsSideHomotopic o h σ γ χ F G := by
  obtain ⟨δ₁, hδ₁, K, hK, rfl, rfl, hKp⟩ := h₁
  obtain ⟨δ₂, hδ₂, L, hL, hLK, rfl, hLp⟩ := h₂
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  let J : unitInterval → (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p := fun t =>
    if (t : ℝ) ≤ 1 / 2 then K (projIcc 0 1 h01 (2 * t)) else L (projIcc 0 1 h01 (2 * t - 1))
  have hJ : ∀ t, (∃ s, J t = K s) ∨ ∃ s, J t = L s := fun t => by
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · exact .inl ⟨_, if_pos ht⟩
    · exact .inr ⟨_, if_neg ht⟩
  have hproj : Continuous fun q : (unitInterval × M) × EuclideanSpace ℝ (Fin 3) => (q.1.1 : ℝ) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, J, ?_, ?_, ?_, fun t => ?_⟩
  · have key : (fun q : (unitInterval × M) × EuclideanSpace ℝ (Fin 3) =>
        (⟨q.1.2, J q.1.1 q.1.2 q.2⟩ : TangentBundle I M)) = fun q => if (q.1.1 : ℝ) ≤ 1 / 2 then
          (⟨q.1.2, K (projIcc 0 1 h01 (2 * q.1.1)) q.1.2 q.2⟩ : TangentBundle I M)
          else ⟨q.1.2, L (projIcc 0 1 h01 (2 * q.1.1 - 1)) q.1.2 q.2⟩ := by
      funext q
      simp only [J]
      split_ifs <;> rfl
    rw [key]
    have hm : ∀ {u : ℝ → ℝ}, Continuous u → Continuous fun q :
        (unitInterval × M) × EuclideanSpace ℝ (Fin 3) =>
          (((projIcc (0 : ℝ) 1 h01 (u q.1.1), q.1.2), q.2) :
            (unitInterval × M) × EuclideanSpace ℝ (Fin 3)) := fun hu =>
      ((continuous_projIcc.comp (hu.comp hproj)).prodMk
        (continuous_snd.comp continuous_fst)).prodMk continuous_snd
    refine Continuous.if_le (hK.comp (hm (continuous_const_mul (2 : ℝ))))
      (hL.comp (hm ((continuous_const_mul (2 : ℝ)).sub continuous_const))) hproj continuous_const
      fun q hq => ?_
    have e₁ : projIcc (0 : ℝ) 1 h01 (2 * (q.1.1 : ℝ)) = 1 := by
      rw [hq]
      exact projIcc_of_right_le h01 (by norm_num)
    have e₂ : projIcc (0 : ℝ) 1 h01 (2 * (q.1.1 : ℝ) - 1) = 0 := by
      rw [hq]
      exact projIcc_of_le_left h01 (by norm_num)
    simp only [e₁, e₂, hLK]
  · show (if ((0 : unitInterval) : ℝ) ≤ 1 / 2 then _ else _) = _
    rw [if_pos (by simp), projIcc_of_le_left h01 (by simp)]
    rfl
  · show (if ((1 : unitInterval) : ℝ) ≤ 1 / 2 then _ else _) = _
    rw [if_neg (by rw [Icc.coe_one]; norm_num), projIcc_of_right_le h01 (by
      rw [Icc.coe_one]; norm_num)]
    rfl
  · rcases hJ t with ⟨s, hs⟩ | ⟨s, hs⟩ <;> rw [hs]
    exacts [⟨(hKp s).1, (hKp s).2.anti (min_le_left _ _)⟩,
      ⟨(hLp s).1, (hLp s).2.anti (min_le_right _ _)⟩]

/-- **A fan is a fan up to homotopy.** -/
theorem hasLooseFan_of_isFan {Θ : EuclideanSpace ℝ (Fin 3) → M} (hF : IsFraming o F) (hδ : 0 < δ)
    (hp : IsSidePinned h σ γ χ δ F)
    (hΘ : IsFan F {p | 0 ≤ σ * h p} {p | σ * h p ≤ 0} γ σ (fun q => χ (!₂[0, σ / 2, 0] + q)) Θ) :
    HasLooseFan o h σ γ χ F :=
  ⟨F, Θ, .refl hF hδ hp, hΘ⟩

end Definitions

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {h : M → ℝ} {σ δ : ℝ} {g : ℕ}
  {γ : Fin g → Circle → M} {χ : EuclideanSpace ℝ (Fin 3) → M}
  {F G : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

omit [IsManifold (𝓡 3) ∞ M] in
/-- A framing carried by a diffeomorphism is the same where the diffeomorphism is the identity. -/
theorem mapFraming_of_eventuallyEq (φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M) {p : M} (hp : φ =ᶠ[𝓝 p] id) :
    mapFraming φ (by simp) F p = F p := by
  refine LinearEquiv.ext fun v => ?_
  have key : ∀ q, φ p = q → (mapFraming φ (by simp) F q v : EuclideanSpace ℝ (Fin 3)) =
      mfderiv (𝓡 3) (𝓡 3) φ p (F p v) := by
    rintro _ rfl
    exact mapFraming_apply ..
  refine (key p hp.eq_of_nhds).trans ?_
  rw [hp.mfderiv_eq, mfderiv_id]
  rfl

omit [IsManifold (𝓡 3) ∞ M] in
/-- The normal of the surface in a framing carried by a diffeomorphism which keeps both sides. -/
theorem exists_frameGradient_mapFraming (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ p, h p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0) (φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M)
    (hφ : ∀ p, (h (φ p) ≤ 0 ↔ h p ≤ 0) ∧ (0 ≤ h (φ p) ↔ 0 ≤ h p)) {p : M} (hp : h p = 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ i, frameGradient (mapFraming φ (by simp) F) h (φ p) i =
      r * frameGradient F h p i := by
  have hφp : h (φ p) = 0 := le_antisymm ((hφ p).1.2 hp.le) ((hφ p).2.2 hp.ge)
  have hd : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (h ∘ φ) p
      ((mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (φ p)).comp (mfderiv (𝓡 3) (𝓡 3) φ p)) :=
    (hh.mdifferentiableAt (by simp)).hasMFDerivAt.comp p
      (φ.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt
  obtain ⟨r, hr, hrL⟩ := exists_pos_smul_of_hasMFDerivAt
    (hh.mdifferentiableAt (x := p) (by simp)).hasMFDerivAt hd
    (Set.ext fun q => (hφ q).1.symm) (Set.ext fun q => (hφ q).2.symm) hp (hreg p hp) fun h0 => by
      refine hreg _ hφp (ContinuousLinearMap.ext fun w => ?_)
      obtain ⟨v, rfl⟩ := (bijective_mfderiv_diffeomorph φ p).2 w
      exact congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L v) h0
  refine ⟨r, hr, fun i => ?_⟩
  rw [frameGradient, mapFraming_apply]
  exact congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L (F p (EuclideanSpace.single i 1)))
    hrL

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The circles stay near their base points for a short time. -/
theorem exists_pos_forall_mem_of_sideZeros {U : Set M} (hU : IsOpen U) (hZ : sideZeros γ χ σ ⊆ U)
    (hγ : ∀ j, Continuous (γ j)) : ∃ δ > 0, ∀ j τ, |τ| < δ → γ j (Circle.exp τ) ∈ U := by
  have key : ∀ᶠ τ : ℝ in 𝓝 0, ∀ j, γ j (Circle.exp τ) ∈ U := eventually_all.2 fun j =>
    ((hγ j).comp Circle.exp.continuous).continuousAt.eventually_mem (hU.mem_nhds
      (hZ (.inl ⟨j, by simp⟩)))
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 key
  exact ⟨δ, hδ, fun j τ hτ => h (by simpa using hτ) j⟩

/-- **An isotopy which keeps the two sides joins a framing to the carried one.** -/
theorem isSideHomotopic_isotopy [T2Space M] (hF : IsFraming o F) (hδ : 0 < δ)
    (hp : IsSidePinned h σ γ χ δ F) (hγ : ∀ j, Continuous (γ j))
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hreg : ∀ p, h p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0)
    {Φ : ℝ → M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M}
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × M => Φ q.1 q.2)
    (h0 : ∀ p, Φ 0 p = p)
    (hside : ∀ t p, (h (Φ t p) ≤ 0 ↔ h p ≤ 0) ∧ (0 ≤ h (Φ t p) ↔ 0 ≤ h p))
    (hfix : ∀ᶠ p in 𝓝ˢ (sideZeros γ χ σ), ∀ t, Φ t p = p) :
    IsSideHomotopic o h σ γ χ F (mapFraming (Φ 1) (by simp) F) := by
  have h0' : Φ 0 = Diffeomorph.refl (𝓡 3) M ∞ := Diffeomorph.ext h0
  obtain ⟨U, hU, hZU, hfixU⟩ := eventually_nhdsSet_iff_exists.1 hfix
  obtain ⟨δ', hδ', hγU⟩ := exists_pos_forall_mem_of_sideZeros hU hZU hγ
  have hmap : ∀ t, ∀ p ∈ U, mapFraming (Φ t) (by simp) F p = F p := fun t p hp =>
    mapFraming_of_eventuallyEq _ ((hU.eventually_mem hp).mono fun q hq => hfixU q hq t)
  refine ⟨min δ δ', lt_min hδ hδ', fun t => mapFraming (Φ t) (by simp) F, ?_, ?_, rfl,
    fun t => ⟨hF.map_diffeomorph (Φ t)
      (o.preserves_of_diffeomorph_family Φ hΦ h0' t) fun p v => mapFraming_apply ..,
      hp.congr hδ' (fun j τ hτ => ⟨rfl, hmap t _ (hγU j τ hτ)⟩)
        (fun v hv => hmap t _ (hZU (.inr (mem_image_of_mem _ hv))))
        fun p hp' hz hpos => ?_⟩⟩
  · have hsymm : Continuous fun q : ℝ × M => (Φ q.1).symm q.2 := continuous_iff_continuousAt.2
      fun q => (contMDiffAt_symm_family hΦ BoundarylessManifold.isInteriorPoint).continuousAt
    have hc : Continuous fun q : (unitInterval × M) × EuclideanSpace ℝ (Fin 3) =>
        tangentMap (𝓡 3) (𝓡 3) (Φ q.1.1) (⟨(Φ q.1.1).symm q.1.2,
          F ((Φ q.1.1).symm q.1.2) q.2⟩ : TangentBundle (𝓡 3) M) :=
      (continuous_tangentMap_family (θ := fun t => Φ t) hΦ).comp
        (f := fun q : (unitInterval × M) × EuclideanSpace ℝ (Fin 3) => ((q.1.1 : ℝ),
          (⟨(Φ q.1.1).symm q.1.2, F ((Φ q.1.1).symm q.1.2) q.2⟩ : TangentBundle (𝓡 3) M)))
        ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk (hF.1.comp
          ((hsymm.comp ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
            (continuous_snd.comp continuous_fst))).prodMk continuous_snd)))
    refine hc.congr fun ⟨⟨t, q⟩, v⟩ => ?_
    obtain ⟨p, rfl⟩ := (Φ t).surjective q
    have hp : (Φ t).symm (Φ t p) = p := (Φ t).symm_apply_apply p
    change tangentMap (𝓡 3) (𝓡 3) (Φ t) (⟨(Φ t).symm (Φ t p), F ((Φ t).symm (Φ t p)) v⟩ :
      TangentBundle (𝓡 3) M) = ⟨Φ t p, mapFraming (Φ t) (by simp) F (Φ t p) v⟩
    rw [hp, tangentMap, mapFraming_apply]
  · exact funext fun p => mapFraming_of_eventuallyEq _ (Eventually.of_forall h0)
  · obtain ⟨p, rfl⟩ : ∃ y, Φ t y = p := (Φ t).surjective p
    have hp0 : h p = 0 := le_antisymm ((hside t p).1.1 hp'.le) ((hside t p).2.1 hp'.ge)
    obtain ⟨r, hr, hrF⟩ := exists_frameGradient_mapFraming (F := F) hh hreg (Φ t) (hside t) hp0
    simp only [IsCombingZero, hrF] at hz
    simp only [hrF, mul_left_comm σ] at hpos
    have hpZ := hp.mem p hp0 ⟨(mul_eq_zero.1 hz.1).resolve_left hr.ne',
      (mul_eq_zero.1 hz.2).resolve_left hr.ne'⟩ ((mul_pos_iff_of_pos_left hr).1 hpos)
    rwa [hfixU p (hZU hpZ) t]

/-- Far from the origin a fan runs in the ball in which it starts. -/
theorem add_fanInversion_mem_startBall {v : EuclideanSpace ℝ (Fin 3)} (hv : 2 ≤ ‖v‖) :
    !₂[0, σ / 2, 0] + fanInversion v ∈ startBall σ := by
  have h : ‖(!₂[-v 0, v 1, v 2] : EuclideanSpace ℝ (Fin 3))‖ = ‖v‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    simp
  rw [startBall, Metric.mem_closedBall, dist_self_add_left, fanInversion, norm_smul, norm_inv,
    norm_pow, norm_norm, h, sq, mul_inv, mul_assoc, inv_mul_cancel₀ (by linarith), mul_one, one_div]
  exact inv_anti₀ two_pos hv

/-- **The same framing has a fan up to homotopy for the circles moved by an isotopy** of the
manifold which keeps the two sides and does not move the base points and the ball around the
singular point. -/
theorem HasLooseFan.isotopy [T2Space M] (hF : HasLooseFan o h σ γ χ F) (hσ : σ = 1 ∨ σ = -1)
    (hγ : ∀ j, Continuous (γ j)) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ p, h p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0) {Φ : ℝ → M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M}
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × M => Φ q.1 q.2)
    (h0 : ∀ p, Φ 0 p = p)
    (hside : ∀ t p, (h (Φ t p) ≤ 0 ↔ h p ≤ 0) ∧ (0 ≤ h (Φ t p) ↔ 0 ≤ h p))
    (hfix : ∀ᶠ p in 𝓝ˢ (sideZeros γ χ σ), ∀ t, Φ t p = p) :
    HasLooseFan o h σ (fun j z => Φ 1 (γ j z)) χ F := by
  obtain ⟨G, Θ, hFG, hΘ⟩ := hF
  obtain ⟨U, hU, hZU, hfixU⟩ := eventually_nhdsSet_iff_exists.1 hfix
  obtain ⟨δ', hδ', hγU⟩ := exists_pos_forall_mem_of_sideZeros hU hZU hγ
  obtain ⟨δ, hδ, hG, hp⟩ : ∃ δ > 0, IsFraming o G ∧ IsSidePinned h σ γ χ δ G := by
    obtain ⟨δ, hδ, K, -, -, rfl, hK⟩ := hFG
    exact ⟨δ, hδ, hK 1⟩
  have himage : ∀ {ε : ℝ}, ε = 1 ∨ ε = -1 → Φ 1 '' {p | 0 ≤ ε * h p} = {p | 0 ≤ ε * h p} :=
    fun {ε} hε => by
      have key : ∀ p, 0 ≤ ε * h (Φ 1 p) ↔ 0 ≤ ε * h p := fun p => by
        rcases hε with rfl | rfl
        · simpa using (hside 1 p).2
        · simpa using (hside 1 p).1
      refine subset_antisymm (image_subset_iff.2 fun p hp => (key p).2 hp) fun p hp => ?_
      obtain ⟨y, rfl⟩ : ∃ y, Φ 1 y = p := (Φ 1).surjective p
      exact ⟨y, (key y).1 hp, rfl⟩
  refine ⟨mapFraming (Φ 1) (by simp) G, Φ 1 ∘ Θ, (hFG.trans (isSideHomotopic_isotopy hG hδ hp hγ hh
    hreg hΦ h0 hside hfix)).congr hδ' fun j τ hτ => hfixU _ (hγU j τ hτ) 1, ?_⟩
  have hfan := hΘ.map_diffeomorph (Φ 1) (G := mapFraming (Φ 1) (by simp) G)
    fun p v => mapFraming_apply ..
  have himage' : Φ 1 '' {p | σ * h p ≤ 0} = {p | σ * h p ≤ 0} := by
    have := himage (ε := -σ) (by rcases hσ with rfl | rfl <;> simp)
    simpa using this
  rw [himage hσ, himage'] at hfan
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hfan
  refine ⟨h1, h2, h3, h4, h5, fun v hv hv2 => (h6 v hv hv2).trans ?_, h7⟩
  exact hfix.self_of_nhdsSet _ (.inr (mem_image_of_mem _ (add_fanInversion_mem_startBall hv2))) 1

end FurtherProofs.KuperbergFramed
