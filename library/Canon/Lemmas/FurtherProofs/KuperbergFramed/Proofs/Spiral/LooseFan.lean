/-
The fans up to homotopy of a framing with a spiral at a base point.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.LooseFanSide
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Spiral.Fan

/-!
# Loose fans of a framing with a spiral

If a framing has fans up to homotopy on the two sides of the surface, so has the framing with a
small spiral at a base point of an upper circle.  On the upper side the spiral is pushed across the
surface, on the lower side it is undone by turning back about the normal.

## Main results

* `FurtherProofs.KuperbergFramed.HasLooseFan.spiral_upper`: the upper side.
* `FurtherProofs.KuperbergFramed.HasLooseFan.spiral_lower`: the lower side.
-/

open Set Filter Module Topology Kuperberg Manifold Manifold3.KKT TranslationFilling
open scoped Manifold ContDiff Topology Quaternion Real

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- The nearest point of a multiple of a point on the cylinder. -/
theorem cylinderPoint_cylinderStretch {ρ : ℝ} (hρ : 1 ≤ ρ) {x : VecThree} (hx : ‖planeCoord x‖ = 1)
    (hx2 : |x 2| ≤ 1) : cylinderPoint (cylinderStretch ρ x) = x := by
  have h1 : ‖planeCoord (cylinderStretch ρ x)‖ = ρ := by
    rw [planeCoord_cylinderStretch, norm_mul, hx, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith)]
  have h2 : ρ ≠ 0 := by positivity
  obtain ⟨h3, h4⟩ := abs_le.1 hx2
  ext i
  fin_cases i
  · simp [cylinderPoint, h1, max_eq_right hρ]
    simp [cylinderStretch, mul_div_cancel_left₀ _ h2]
  · simp [cylinderPoint, h1, max_eq_right hρ]
    simp [cylinderStretch, mul_div_cancel_left₀ _ h2]
  · simp [cylinderPoint, cylinderStretch, h3, h4]

variable {M : Type} {χ χ' : VecThree → M} {N : VecThree → VecThree} {r δ : ℝ} {σ : ℤ} {t : ℝ}

/-- The spiral on its way across the surface. -/
def spiralPush (χ : VecThree → M) (N : VecThree → VecThree) (r δ : ℝ) (σ : ℤ) (t : ℝ) : M → ℍ[ℝ] :=
  Function.extend (fun x => χ (bowl r x)) (fun x => screw (σ * spiralAngle (x 2))
    (spiralAxis N r δ (cylinderStretch (1 + t * δ) x))) fun _ => 1

/-- At the beginning the spiral is in its place. -/
theorem spiralPush_zero : spiralPush χ N r δ σ 0 = spiralQuat χ N r δ σ := by
  simp only [spiralPush, zero_mul, add_zero, cylinderStretch_one, spiralQuat]

variable [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {F G : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {h : M → ℝ} {p : M}

/-- After a turn the first vector of the frame is normal to the surface and points to the upper side
only if it is turned to the normal. -/
theorem rotor_eq_unitNormal {q : ℍ[ℝ]} (hq : Quaternion.normSq q = 1)
    (hG : ∀ v, G p v = F p (rotor q v)) (hz : IsCombingZero G h p)
    (hpos : 0 < frameGradient G h p 0) :
    rotor q (EuclideanSpace.single 0 1) = unitNormal F h p := by
  have h1 : gradVec G h p = frameGradient G h p 0 • EuclideanSpace.single 0 1 := by
    ext i
    fin_cases i
    · simp [gradVec_apply]
    · simp [gradVec_apply, hz.1]
    · simp [gradVec_apply, hz.2]
  have h2 := congrArg (rotor q) (gradVec_of_rotor hq hG (h := h))
  rw [← rotor_mul_apply, Quaternion.self_mul_star, hq, Quaternion.coe_one, rotor_one, h1,
    map_smul] at h2
  have h3 : gradVec F h p = frameGradient G h p 0 • rotor q (EuclideanSpace.single 0 1) := h2.symm
  rw [unitNormal, h3, norm_smul, norm_rotor hq, Real.norm_of_nonneg hpos.le, smul_smul]
  simp [hpos.ne']

variable [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The values in the coordinates of the bowls. -/
theorem spiralPush_apply (hχ : IsSurfaceChart o h χ) (hr : 0 < r) (N : VecThree → VecThree) (δ : ℝ)
    (σ : ℤ) (t : ℝ) (x : VecThree) : spiralPush χ N r δ σ t (χ (bowl r x)) =
      screw (σ * spiralAngle (x 2)) (spiralAxis N r δ (cylinderStretch (1 + t * δ) x)) :=
  (injective_comp_bowl hχ hr).extend_apply _ _ x

/-- Points do not come nearer to the axis. -/
theorem norm_planeCoord_le_cylinderStretch (hδ : 0 < δ) (ht : 0 ≤ t) (x : VecThree) :
    ‖planeCoord x‖ ≤ ‖planeCoord (cylinderStretch (1 + t * δ) x)‖ := by
  have h1 : 0 ≤ t * δ := mul_nonneg ht hδ.le
  rw [planeCoord_cylinderStretch, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  nlinarith [norm_nonneg (planeCoord x)]

/-- The turn is trivial off the points of the shell. -/
theorem screw_push_eq_one (hN : IsNormalField N r) (hδ : 0 < δ) (ht : 0 ≤ t) {x : VecThree}
    (hx : x ∉ shellPoints δ) : screw (σ * spiralAngle (x 2))
      (spiralAxis N r δ (cylinderStretch (1 + t * δ) x)) = 1 :=
  screw_spiral_eq_one_of_notMem_shellPoints (x := cylinderStretch (1 + t * δ) x) hN hδ fun h1 =>
    hx ⟨(norm_planeCoord_le_cylinderStretch hδ ht x).trans h1.1, h1.2⟩

/-- On its way the spiral stays in the shell. -/
theorem spiralPush_eq_one (hχ : IsSurfaceChart o h χ) (hN : IsNormalField N r) (hδ : 0 < δ)
    (ht : 0 ≤ t) (hp : p ∉ spiralShell χ r δ) : spiralPush χ N r δ σ t p = 1 := by
  by_cases h1 : ∃ x, χ (bowl r x) = p
  · obtain ⟨x, rfl⟩ := h1
    rw [spiralPush_apply hχ hN.pos]
    exact screw_push_eq_one hN hδ ht fun hx => hp ⟨x, hx, rfl⟩
  · exact Function.extend_apply' _ _ _ h1

/-- The spiral consists of unit quaternions. -/
theorem normSq_spiralPush (hχ : IsSurfaceChart o h χ) (hN : IsNormalField N r) (hδ : 0 < δ)
    (p : M) : Quaternion.normSq (spiralPush χ N r δ σ t p) = 1 := by
  by_cases hp : ∃ x, χ (bowl r x) = p
  · obtain ⟨x, rfl⟩ := hp
    rw [spiralPush_apply hχ hN.pos]
    exact normSq_screw (hN.norm_spiralAxis hδ _) _
  · rw [spiralPush, Function.extend_apply' _ _ _ hp, map_one]

/-- **The spiral moves continuously.** -/
theorem continuous_spiralPush [T2Space M] (hχ : IsSurfaceChart o h χ) (hN : IsNormalField N r)
    (hδ : 0 < δ) (σ : ℤ) :
    Continuous fun q : unitInterval × M => spiralPush χ N r δ σ q.1 q.2 := by
  refine continuous_extend_const_family (T := unitInterval)
    (isOpenEmbedding_of_preserves (contMDiff_comp_bowl hχ r) (injective_comp_bowl hχ hN.pos)
      (preserves_comp_bowl hχ hN.pos)) (f := fun q => screw (σ * spiralAngle (q.2 2))
      (spiralAxis N r δ (cylinderStretch (1 + q.1 * δ) q.2))) ?_ (isCompact_shellPoints hδ.le)
    fun t x hx => screw_push_eq_one hN hδ t.2.1 hx
  have h1 : Continuous fun q : unitInterval × VecThree => cylinderStretch (1 + q.1 * δ) q.2 :=
    continuous_cylinderStretch.comp ((continuous_const.add ((continuous_subtype_val.comp
      continuous_fst).mul continuous_const)).prodMk continuous_snd)
  exact continuous_screw (continuous_const.mul (continuous_spiralAngle.comp
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_snd)))
    ((hN.continuous_spiralAxis hδ).comp h1)

/-- **At the end the spiral is below the surface.** -/
theorem spiralPush_one (hχ : IsSurfaceChart o h χ) (hN : IsNormalField N r) (hδ : 0 < δ)
    (hp : 0 ≤ h p) : spiralPush χ N r δ σ 1 p = 1 := by
  by_cases h1 : ∃ x, χ (bowl r x) = p
  · obtain ⟨x, rfl⟩ := h1
    have h2 : 0 ≤ bowl r x 2 := by
      rw [← sign_nonneg_iff, ← hχ.2.2.2, sign_nonneg_iff]
      exact hp
    have h3 : 1 ≤ ‖planeCoord x‖ := by
      have hr := hN.pos
      rw [bowl_apply_two] at h2
      nlinarith [norm_nonneg (planeCoord x), (mul_nonneg_iff_of_pos_left (by positivity)).1 h2]
    rw [spiralPush_apply hχ hN.pos, hN.spiralAxis_of_ge hδ, screw_neg_single]
    rw [planeCoord_cylinderStretch, norm_mul, Complex.norm_real, one_mul,
      Real.norm_of_nonneg (by linarith)]
    nlinarith
  · exact Function.extend_apply' _ _ _ h1

variable {δ₀ : ℝ} {g : ℕ} {γ : Fin g → Circle → M}

/-- **The spiral can be pushed across the surface** without new points at which the first vector is
normal to the surface and points to the upper side. -/
theorem isSideHomotopic_spiralPush [T2Space M] (hF : IsFraming o F) (hδ₀ : 0 < δ₀)
    (hp : IsSidePinned h 1 γ χ' δ₀ F) (hγ : ∀ j, Continuous (γ j)) (hχ : IsSurfaceChart o h χ)
    (hN : IsNormalField (fun y => unitNormal F h (χ y)) r) (hδ : 0 < δ)
    (hz : ∀ p ∈ sideZeros γ χ' 1, p ∉ spiralShell χ r δ) :
    IsSideHomotopic o h 1 γ χ' (spiralFrame F h χ r δ σ)
      (frameMul F fun p => rotor (spiralPush χ (fun y => unitNormal F h (χ y)) r δ σ 1 p)) := by
  set N : VecThree → VecThree := fun y => unitNormal F h (χ y) with hNdef
  have hk : Continuous fun q : unitInterval × M => rotor (spiralPush χ N r δ σ q.1 q.2) :=
    continuous_rotor.comp (continuous_spiralPush hχ hN hδ σ)
  have hdet : ∀ (t : unitInterval) p, 0 < (rotor (spiralPush χ N r δ σ t p)).det := fun t p => by
    rw [det_rotor, normSq_spiralPush hχ hN hδ, one_pow]
    exact one_pos
  let K : unitInterval → (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p := fun t =>
    frameMul F fun p => rotor (spiralPush χ N r δ σ t p)
  have hKc : Continuous fun q : (unitInterval × M) × VecThree =>
      (⟨q.1.2, K q.1.1 q.1.2 q.2⟩ : TangentBundle (𝓡 3) M) :=
    continuous_frameMul_family (T := unitInterval)
      (k := fun t p => rotor (spiralPush χ N r δ σ t p)) hF hk hdet
  have hKf : ∀ t, IsFraming o (K t) := fun t => by
    have h1 := hk.comp (Continuous.prodMk_right t)
    exact isFraming_frameMul hF h1 (hdet t)
  have hout : ∀ p ∉ spiralShell χ r δ, ∀ t, K t p = F p := fun p hp t =>
    frameMul_eq_self (by rw [spiralPush_eq_one hχ hN hδ t.2.1 hp, rotor_one])
  have hmem : ∀ t p, h p = 0 → IsCombingZero (K t) h p → 0 < 1 * frameGradient (K t) h p 0 →
      p ∈ sideZeros γ χ' 1 := fun t p hp0 hpz hpos => by
    by_cases hps : p ∈ spiralShell χ r δ
    · obtain ⟨x, hx, rfl⟩ := hps
      have hr := hN.pos
      have h1 : ‖planeCoord x‖ = 1 := by
        have h2 : bowl r x 2 = 0 := by
          rw [← sign_eq_zero_iff, ← hχ.2.2.2, hp0, sign_zero]
        rw [bowl_apply_two] at h2
        have h3 := (mul_eq_zero.1 h2).resolve_left (by positivity)
        exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (sub_eq_zero.1 h3)
      have hρ : 1 ≤ 1 + (t : ℝ) * δ := by linarith [mul_nonneg t.2.1 hδ.le]
      have h2 := rotor_eq_unitNormal (normSq_spiralPush hχ hN hδ _) (frameMul_apply F _
        (bijective_of_det_pos (hdet t _))) hpz (by rwa [one_mul] at hpos)
      obtain ⟨c, hc, hgap⟩ := hN.exists_gap
      have h3 := hgap δ (cylinderStretch (1 + t * δ) x)
        (h1.ge.trans (norm_planeCoord_le_cylinderStretch hδ t.2.1 x))
      rw [cylinderNormal, cylinderPoint_cylinderStretch hρ h1
        (abs_le.2 ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩)] at h3
      have h4 := inner_rotor_screw_self (hN.norm_spiralAxis hδ (cylinderStretch (1 + t * δ) x))
        (σ * spiralAngle (x 2))
      rw [spiralPush_apply hχ hr] at h2
      rw [h2] at h4
      linarith
    · have h2 := hout p hps t
      simp only [IsCombingZero, frameGradient, h2] at hpz hpos
      exact hp.mem p hp0 hpz hpos
  obtain ⟨δ', hδ', hnear⟩ := exists_pos_forall_mem_of_sideZeros
    (isCompact_spiralShell hχ.1.continuous hδ.le).isClosed.isOpen_compl hz hγ
  have hpin : ∀ t, IsSidePinned h 1 γ χ' (min δ₀ δ') (K t) := fun t =>
    hp.congr hδ' (fun j τ hτ => ⟨rfl, hout _ (hnear j τ hτ) t⟩) (fun v hv => hout _ (hz _ (.inr
      (mem_image_of_mem _ hv))) t) (hmem t)
  refine ⟨min δ₀ δ', lt_min hδ₀ hδ', K, hKc, ?_, rfl, fun t => ⟨hKf t, hpin t⟩⟩
  simp only [K, Icc.coe_zero, spiralPush_zero]
  rfl

/-- **A loose fan of the upper side** stays one when a small spiral is made at a base point. -/
theorem HasLooseFan.spiral_upper [T2Space M] (hF : HasLooseFan o h 1 γ χ' F)
    (hγ : ∀ j, Continuous (γ j)) (hχ : IsSurfaceChart o h χ)
    (hN : IsNormalField (fun y => unitNormal F h (χ y)) r) (hδ : 0 < δ)
    (hz : ∀ p ∈ sideZeros γ χ' 1, p ∉ spiralShell χ r δ) :
    HasLooseFan o h 1 γ χ' (spiralFrame F h χ r δ σ) := by
  obtain ⟨-, -, ⟨δ₀, hδ₀, K, -, rfl, -, hp⟩, -⟩ := id hF
  have h1 := isSideHomotopic_spiralPush (σ := σ) (hp 0).1 hδ₀ (hp 0).2 hγ hχ hN hδ hz
  obtain ⟨δ₁, -, L, -, -, hL, hLp⟩ := id h1
  have hL1 := (hLp 1).1
  rw [hL] at hL1
  obtain ⟨G, Θ, h2, h3⟩ := hF.congr_side one_ne_zero hL1
    (fun p hp => frameMul_eq_self (by
      rw [spiralPush_one hχ hN hδ (by simpa using hp), rotor_one]))
    (fun v hv => frameMul_eq_self (by
      rw [spiralPush_eq_one hχ hN hδ zero_le_one (hz _ (.inr (mem_image_of_mem _ hv))), rotor_one]))
  exact ⟨G, Θ, h1.trans h2, h3⟩

/-- **A loose fan of the lower side** stays one when a small spiral is made at a base point. -/
theorem HasLooseFan.spiral_lower [T2Space M] (hF : HasLooseFan o h (-1) γ χ' F)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hγ : ∀ j, Continuous (γ j)) (hχ : IsSurfaceChart o h χ)
    (hN : IsNormalField (fun y => unitNormal F h (χ y)) r) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hz : ∀ p ∈ sideZeros γ χ' (-1), p ∉ χ '' Metric.closedBall 0 (12 * r)) :
    HasLooseFan o h (-1) γ χ' (spiralFrame F h χ r δ σ) := by
  obtain ⟨G, Θ, ⟨δ₀, hδ₀, K, hK, rfl, hK1, hp⟩, hΘ⟩ := id hF
  have hr := hN.pos
  have hsupp : tsupport (fun p => (σ : ℝ) * spiralAmount χ r p) ⊆
      χ '' Metric.closedBall 0 (3 * r) :=
    tsupport_mul_subset_right.trans (tsupport_spiralAmount_subset hχ hr)
  have h3 : χ '' Metric.closedBall 0 (3 * r) ⊆ χ '' Metric.closedBall 0 (12 * r) :=
    image_mono (Metric.closedBall_subset_closedBall (by linarith))
  have hg : ∀ p ∈ tsupport (fun p => (σ : ℝ) * spiralAmount χ r p), gradVec (K 0) h p ≠ 0 :=
    fun p hp h0 => by
      obtain ⟨y, hy, rfl⟩ := hsupp hp
      have h2 := hN.norm_eq y hy
      rw [unitNormal, h0, smul_zero, norm_zero] at h2
      exact zero_ne_one h2
  have hzero : ∀ p ∉ χ '' Metric.closedBall 0 (12 * r), (σ : ℝ) * spiralAmount χ r p = 0 :=
    fun p hp => image_eq_zero_of_notMem_tsupport (f := fun p => (σ : ℝ) * spiralAmount χ r p)
      fun h1 => hp (h3 (hsupp h1))
  have hdet : ∀ p, gradVec (K 0) h p ≠ 0 ∨ (σ : ℝ) * spiralAmount χ r p = 0 := fun p =>
    (em (p ∈ tsupport fun p => (σ : ℝ) * spiralAmount χ r p)).imp (hg p) fun h1 =>
      image_eq_zero_of_notMem_tsupport (f := fun p => (σ : ℝ) * spiralAmount χ r p) h1
  have h1 := isSideHomotopic_normalTurn (a := fun p => σ * spiralAmount χ r p) (hp 0).1 hδ₀ (hp 0).2
    hh hγ (continuous_const.mul (continuous_spiralAmount hχ hr)) hg
    fun p hp hps => hz p hp (h3 (hsupp hps))
  have h2 : HasLooseFan o h (-1) γ χ' _ := ⟨G, Θ, h1.trans ⟨δ₀, hδ₀, K, hK, rfl, hK1, hp⟩, hΘ⟩
  refine h2.congr_side (by norm_num) (isFraming_spiralFrame hχ hN hδ (hp 0).1 hδ1)
    (fun p hp => LinearEquiv.ext fun w => ?_) fun v hv => ?_
  · rw [spiralFrame_apply hχ hN hδ, spiralQuat_eq_screw hχ hN hδ (by linarith), ← normalTurn]
    exact (frameMul_apply (K 0) (fun p => normalTurn (K 0) h (σ * spiralAmount χ r p) p)
      (bijective_of_det_pos (det_normalTurn_pos (hdet p))) w).symm
  · have h4 := hz _ (.inr (mem_image_of_mem χ' hv))
    rw [spiralFrame_eq_self hχ hN hδ fun h5 => h4 (spiralShell_subset hr hδ1 h5)]
    exact (frameMul_eq_self (by rw [hzero _ h4, normalTurn_zero])).symm

end FurtherProofs.KuperbergFramed

end
