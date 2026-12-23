/-
Frames near the covectors of a disc.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Chord
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Unique

/-!
# Frames near covectors

The classes of a disc are read with frames that are nowhere opposite to the covectors.  When the
frames of the chords at its ends are exact, these frames can be moved towards the nearest frames
over the covectors, until they are as near to the covectors as one wants.  The coordinates of the
boundary do not change.

## Main results

* `KnotContact.re_le_re_nearestFrame`: the frames between a frame and the nearest one.
* `KnotContact.LinkCoordinates.HasClasses.exists_near`: frames near the covectors.
-/

open Set Filter Topology Metric Quaternion
open scoped Quaternion RealInnerProductSpace

noncomputable section

namespace KnotContact

/-- The conjugate of a unit quaternion times the quaternion is `1`. -/
private theorem star_mul_sphere (p : sphere (0 : ℍ[ℝ]) 1) :
    star (p : ℍ[ℝ]) * (p : ℍ[ℝ]) = 1 := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self]
  simp

/-- The quaternion `i` is a square root of `-1`. -/
private theorem imI_mul_imI : (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) * ⟨0, 1, 0, 0⟩ = -1 := by
  ext <;> simp

/-- A frame is not opposite to its first vector. -/
theorem adPair_ne_neg (g : sphere (0 : ℍ[ℝ]) 1) : (adPair g).1 ≠ -(adPair g).1 := fun h => by
  have h2 := norm_adPair_add g g
  rw [eq_neg_iff_add_eq_zero.1 h, star_mul_sphere] at h2
  simp at h2

/-- The part of a frame over a shorter vector. -/
theorem framePart_smul (s : ℝ) (P : ℍ[ℝ]) (g : sphere (0 : ℍ[ℝ]) 1) :
    framePart (s • P) g = (1 - s) • (g : ℍ[ℝ]) + s • framePart P g := by
  have key (i : ℍ[ℝ]) : (g : ℍ[ℝ]) - s • P * g * i =
      (1 - s) • (g : ℍ[ℝ]) + s • ((g : ℍ[ℝ]) - P * g * i) := by
    rw [smul_mul_assoc, smul_mul_assoc]
    module
  exact key _

theorem nearestFrame_zero (g : sphere (0 : ℍ[ℝ]) 1) : nearestFrame 0 g = g := by
  have h : framePart 0 g = g := by
    have := framePart_smul 0 0 g
    simpa using this
  refine Subtype.ext ?_
  have h1 := norm_smul_nearestFrame (P := 0) (g := g) (h ▸ ne_zero_of_mem_unit_sphere g)
  rwa [h, norm_eq_of_mem_sphere, one_smul] at h1

/-- Square roots of minus one are unit quaternions. -/
theorem norm_eq_one_of_mul_self {i : ℍ[ℝ]} (hi : i * i = -1) : ‖i‖ = 1 :=
  (pow_eq_one_iff_of_nonneg (norm_nonneg i) two_ne_zero).1 (by
    rw [← norm_pow, sq, hi, norm_neg, norm_one])

/-- Between a frame and the nearest one over a vector all frames have the same nearest one, and they
are nearer to it. -/
theorem re_le_re_nearestFrame {T g : sphere (0 : ℍ[ℝ]) 1} {s : ℝ} (hs : 0 ≤ s)
    (h : 0 < (star (T : ℍ[ℝ]) * g).re ∧ (star (T : ℍ[ℝ]) * g).imI = 0) :
    (star (T : ℍ[ℝ]) * g).re ≤
        (star (T : ℍ[ℝ]) * (nearestFrame (s • (adPair T).1) g : ℍ[ℝ])).re ∧
      (star (T : ℍ[ℝ]) * (nearestFrame (s • (adPair T).1) g : ℍ[ℝ])).imI = 0 := by
  obtain ⟨w, hw⟩ : ∃ w, framePart (s • (adPair T).1) g = w := ⟨_, rfl⟩
  have h1 : (star (T : ℍ[ℝ]) * w).re = (1 + s) * (star (T : ℍ[ℝ]) * g).re ∧
      (star (T : ℍ[ℝ]) * w).imI = 0 := by
    have key (r : ℍ[ℝ]) (hr : framePart (adPair T).1 g = T * r)
        (h₀ : r.re = 2 * (star (T : ℍ[ℝ]) * g).re) (h₁ : r.imI = 2 * (star (T : ℍ[ℝ]) * g).imI) :
        (star (T : ℍ[ℝ]) * w).re = (1 + s) * (star (T : ℍ[ℝ]) * g).re ∧
          (star (T : ℍ[ℝ]) * w).imI = 0 := by
      rw [← hw, framePart_smul, hr, mul_add, mul_smul_comm, mul_smul_comm, ← mul_assoc,
        star_mul_sphere, one_mul, Quaternion.re_add, Quaternion.imI_add, Quaternion.re_smul,
        Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imI_smul, h₀, h₁, h.2, smul_eq_mul,
        smul_eq_mul, smul_zero, mul_zero, smul_zero, add_zero]
      exact ⟨by ring, rfl⟩
    exact key _ (framePart_adPair g T) rfl rfl
  have h2 : ‖w‖ ≤ 1 + s := by
    have key (i : ℍ[ℝ]) (hi : i * i = -1) : ‖(g : ℍ[ℝ]) - s • (adPair T).1 * g * i‖ ≤ 1 + s := by
      refine (norm_sub_le _ _).trans_eq ?_
      rw [norm_mul, norm_mul, norm_smul, norm_eq_one_of_mul_self hi,
        norm_eq_one_of_mul_self (adPair_mem T).1, norm_eq_of_mem_sphere, Real.norm_of_nonneg hs]
      ring
    exact hw ▸ key _ imI_mul_imI
  have h3 : w ≠ 0 := fun h0 => by
    have := mul_pos (by linarith : 0 < 1 + s) h.1
    rw [← h1.1, h0, mul_zero] at this
    exact lt_irrefl _ this
  have h4 := norm_smul_nearestFrame (hw ▸ h3)
  rw [hw] at h4
  rw [← h4, mul_smul_comm, Quaternion.re_smul, Quaternion.imI_smul, smul_eq_mul, smul_eq_mul] at h1
  have h5 := norm_pos_iff.2 h3
  refine ⟨?_, (mul_eq_zero.1 h1.2).resolve_left h5.ne'⟩
  refine le_of_mul_le_mul_left ?_ h5
  rw [h1.1]
  exact mul_le_mul_of_nonneg_right h2 h.1.le

/-- The distance of the first vectors of two frames. -/
theorem dist_adPair_sq (T f : sphere (0 : ℍ[ℝ]) 1) : dist (adPair f).1 (adPair T).1 ^ 2 =
    4 - 4 * ((star (T : ℍ[ℝ]) * f).re ^ 2 + (star (T : ℍ[ℝ]) * f).imI ^ 2) := by
  have h1 := parallelogram_law_with_norm ℝ (adPair f).1 (adPair T).1
  rw [norm_eq_one_of_mul_self (adPair_mem f).1, norm_eq_one_of_mul_self (adPair_mem T).1,
    norm_adPair_add] at h1
  rw [dist_eq_norm]
  linarith

/-- These frames have first vectors between those of the two. -/
theorem dist_adPair_nearestFrame_le {T g : sphere (0 : ℍ[ℝ]) 1} {s : ℝ} (hs : 0 ≤ s)
    (h : 0 < (star (T : ℍ[ℝ]) * g).re ∧ (star (T : ℍ[ℝ]) * g).imI = 0) :
    dist (adPair (nearestFrame (s • (adPair T).1) g)).1 (adPair T).1 ≤
      dist (adPair g).1 (adPair T).1 := by
  obtain ⟨h1, h2⟩ := re_le_re_nearestFrame hs h
  refine (sq_le_sq₀ dist_nonneg dist_nonneg).1 ?_
  rw [dist_adPair_sq, dist_adPair_sq, h2, h.2]
  linarith [pow_le_pow_left₀ h.1.le h1 2]

/-- The nearest frame is at most as far away as its first vector. -/
theorem dist_le_dist_adPair {T g : sphere (0 : ℍ[ℝ]) 1}
    (h : 0 < (star (T : ℍ[ℝ]) * g).re ∧ (star (T : ℍ[ℝ]) * g).imI = 0) :
    dist g T ≤ dist (adPair g).1 (adPair T).1 := by
  have h1 : dist g T ^ 2 = 2 - 2 * (star (T : ℍ[ℝ]) * g).re := by
    have h2 : ⟪(g : ℍ[ℝ]), (T : ℍ[ℝ])⟫ = (star (T : ℍ[ℝ]) * g).re := by
      rw [Quaternion.inner_def]
      simp
      ring
    rw [Subtype.dist_eq, dist_eq_norm, norm_sub_sq_real, norm_eq_of_mem_sphere,
      norm_eq_of_mem_sphere, h2]
    ring
  refine (sq_le_sq₀ dist_nonneg dist_nonneg).1 ?_
  have h2 := sq_nonneg (dist g T)
  rw [h1] at h2 ⊢
  rw [dist_adPair_sq, h.2]
  nlinarith [h.1]

namespace LinkCoordinates

variable {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p}

/-- Where a map tends to an exact framed chord, the frame of the chord is near its covectors. -/
theorem FramedChord.IsExact.eventually_dist_le {e : S.FramedChord} (he : e.IsExact) {u : ℂ → Phase}
    {G : ℂ → sphere (0 : ℍ[ℝ]) 1} {a : ℂ → ℝ} {F : Filter ℂ} (ha : ∀ᶠ z in F, a z ∈ Icc 0 Real.pi)
    (hu : Tendsto (fun z => dist (unitCovector (u z)) (e.curve (a z))) F (𝓝 0))
    (hG : ∀ᶠ z in F, G z = e.frame) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ z in F, dist (adPair (G z)).1 (imQuat (direction (u z))) ≤ η := by
  filter_upwards [ha, hG, hu.eventually_le_const hη] with z hz hGz h
  rw [hGz, he _ hz, isometry_imQuat.dist_eq, dist_comm]
  exact (le_max_right _ _).trans h

/-- The frames between a frame and the nearest one over a covector have its coordinates. -/
theorem HasCoordinates.nearestFrame_smul {x : Phase} {g : sphere (0 : ℍ[ℝ]) 1} {v : Fin 3 → ℝ}
    (h : S.HasCoordinates x g v) {s : ℝ} (hs : 0 ≤ s) :
    S.HasCoordinates x (nearestFrame (s • imQuat (direction x)) g) v := by
  obtain h | ⟨h1, h2⟩ := h
  · exact .inl h
  · have h3 : (adPair (S.frameAt v)).1 = imQuat (direction x) := by
      rw [adPair_frameAt, h1]
      rfl
    have h4 := re_le_re_nearestFrame hs h2
    rw [h3] at h4
    exact .inr ⟨h1, h2.1.trans_le h4.1, h4.2⟩

/-- When the frames of its ends are exact, a disc has frames near its covectors. -/
theorem HasClasses.exists_near {u : ℂ → Phase}
    {k : ℕ} {x : Fin k → ℝ} {e : Fin k → S.FramedChord} {c : S.FramedChord}
    {A : Fin (k + 1) → Fin 3 → ℤ} (hu : S.IsFramedDisc u x e c) (hA : S.HasClasses u x e c A)
    (he : ∀ i, (e i).IsExact) (hc : c.IsExact) {η : ℝ} (hη : 0 < η) :
    ∃ (G : ℂ → sphere (0 : ℍ[ℝ]) 1) (lift : ℝ → Fin 3 → ℝ), Continuous G ∧
      (∀ z ∈ upperHalf, (∀ i, z ≠ x i) → dist (adPair (G z)).1 (imQuat (direction (u z))) ≤ η) ∧
      (∀ᶠ z in cocompact ℂ, G z = c.frame) ∧ (∀ i, ∀ᶠ z in 𝓝 (x i : ℂ), G z = (e i).frame) ∧
      (∀ t : ℝ, (∀ i, t ≠ x i) → ContinuousAt lift t ∧ S.HasCoordinates (u t) (G t) (lift t)) ∧
      Tendsto lift atBot (𝓝 c.left) ∧ Tendsto lift atTop (𝓝 (c.right + turns (A (Fin.last k)))) ∧
      ∀ i, Tendsto lift (𝓝[<] x i) (𝓝 ((e i).left + turns (A i.castSucc))) ∧
        Tendsto lift (𝓝[>] x i) (𝓝 (e i).right) := by
  classical
  obtain ⟨G, lift, hG, hne, hGc, hGe, hlift, hbot, htop, hlr⟩ := hA
  let P : ℂ → ℍ[ℝ] := fun z => imQuat (direction (u z))
  let s : ℂ → ℝ := fun z => max 0 (min 1 (2 * dist (adPair (G z)).1 (P z) / η - 1))
  let Q : ℂ → ℍ[ℝ] := fun z => if ∃ i, z = x i then 0 else s z • P z
  let ρ : ℂ → ℂ := fun z => ⟨z.re, |z.im|⟩
  have hρ : Continuous ρ := Complex.equivRealProdCLM.symm.continuous.comp
    (f := fun z : ℂ => (z.re, |z.im|)) (by fun_prop)
  have hρ' : ∀ z, ρ z ∈ upperHalf := fun z => abs_nonneg z.im
  have hρ₀ : ∀ z ∈ upperHalf, ρ z = z := fun z hz => Complex.ext rfl (abs_of_nonneg hz)
  have hQ0 : ∀ z, dist (adPair (G z)).1 (P z) ≤ η / 2 → Q z = 0 := fun z hz => by
    have h1 : 2 * dist (adPair (G z)).1 (P z) / η - 1 ≤ 0 := by
      rw [sub_nonpos, div_le_one hη]
      linarith
    have h2 : s z = 0 := max_eq_left ((min_le_right _ _).trans h1)
    simp only [Q, h2, zero_smul, ite_self]
  have hP1 : ∀ z ∈ upperHalf, (∀ i, z ≠ x i) → P z * P z = -1 := fun z hz hzx =>
    mul_self_imQuat_direction (hu.fibre_ne_zero z hz hzx)
  have hs0 : ∀ z, 0 ≤ s z := fun z => le_max_left _ _
  have harg : ∀ z ∈ upperHalf, z.arg ∈ Icc 0 Real.pi := fun z hz =>
    ⟨Complex.arg_nonneg_iff.2 hz, Complex.arg_le_pi z⟩
  have hQx : ∀ i, ∀ᶠ z in 𝓝[upperHalf] (x i : ℂ), Q z = 0 := fun i => by
    have h1 := (he i).eventually_dist_le (a := fun z => (z - x i).arg)
      (F := 𝓝[upperHalf \ {(x i : ℂ)}] x i) (eventually_mem_nhdsWithin.mono fun z hz =>
        harg _ (by simpa [upperHalf] using hz.1)) (hu.tendsto i)
      ((hGe i).filter_mono nhdsWithin_le_nhds) (half_pos hη)
    rw [eventually_nhdsWithin_iff] at h1 ⊢
    filter_upwards [h1] with z hz hzU
    by_cases h2 : z = x i
    · exact if_pos ⟨i, h2⟩
    · exact hQ0 z (hz ⟨hzU, h2⟩)
  have hQc : ∀ᶠ z in cocompact ℂ ⊓ 𝓟 upperHalf, Q z = 0 :=
    (hc.eventually_dist_le (a := Complex.arg) (eventually_inf_principal.2 (.of_forall harg))
      hu.tendsto_top (hGc.filter_mono inf_le_left) (half_pos hη)).mono hQ0
  have hQ : ∀ z ∈ upperHalf, ContinuousWithinAt Q upperHalf z := fun z hz => by
    by_cases hzx : ∃ i, z = x i
    · obtain ⟨i, rfl⟩ := hzx
      exact continuousWithinAt_const.congr_of_eventuallyEq (hQx i) (if_pos ⟨i, rfl⟩)
    · have h0 : ∀ᶠ w : ℂ in 𝓝 z, ∀ i, w ≠ x i :=
        eventually_all.2 fun i => eventually_ne_nhds fun h => hzx ⟨i, h⟩
      have h1 : ContinuousWithinAt P upperHalf z := by
        rw [not_exists] at hzx
        have h2 := (continuousAt_unitCovector (hu.fibre_ne_zero z hz hzx)).comp_continuousWithinAt
          (hu.continuousOn z ⟨hz, hzx⟩)
        exact (continuousWithinAt_inter h0).1
          (continuous_imQuat.continuousAt.comp_continuousWithinAt h2.snd)
      have h2 : ContinuousWithinAt s upperHalf z := continuousWithinAt_const.max
        (continuousWithinAt_const.min (((continuousWithinAt_const.mul
          ((continuous_adPair.comp hG).fst.continuousWithinAt.dist h1)).div_const η).sub
            continuousWithinAt_const))
      exact (h2.smul h1).congr_of_eventuallyEq (nhdsWithin_le_nhds (h0.mono fun w hw =>
        if_neg (not_exists.2 hw))) (if_neg hzx)
  have hQn : ∀ z ∈ upperHalf, (adPair (G z)).1 ≠ -Q z := fun z hz h => by
    by_cases hzx : ∃ i, z = x i
    · have h1 := norm_eq_one_of_mul_self (adPair_mem (G z)).1
      rw [h, show Q z = 0 from if_pos hzx, neg_zero, norm_zero] at h1
      exact zero_ne_one h1
    · have h1 := norm_eq_one_of_mul_self (adPair_mem (G z)).1
      have h2 : Q z = s z • P z := if_neg hzx
      rw [not_exists] at hzx
      rw [h, h2, norm_neg, norm_smul, norm_eq_one_of_mul_self (hP1 z hz hzx), mul_one,
        Real.norm_of_nonneg (hs0 z)] at h1
      rw [h2, h1, one_smul] at h
      exact hne z hz hzx h
  refine ⟨fun z => nearestFrame (Q (ρ z)) (G (ρ z)), lift, ?_, fun z hz hzx => ?_, ?_, fun i => ?_,
    fun t ht => ⟨(hlift t ht).1, ?_⟩, hbot, htop, hlr⟩
  · exact continuous_iff_continuousAt.2 fun z => tendsto_nearestFrame
      ((hQ _ (hρ' z)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hρ.tendsto z, .of_forall hρ'⟩))
      (hG.comp hρ).continuousAt (hQn _ (hρ' z))
  · have h1 : Q z = s z • P z := if_neg (not_exists.2 hzx)
    have h2 : (adPair (nearestFrame (P z) (G z))).1 = P z :=
      adPair_nearestFrame (hP1 z hz hzx) (hne z hz hzx)
    simp only [hρ₀ z hz, h1]
    by_cases h3 : dist (adPair (G z)).1 (P z) ≤ η
    · have h4 := dist_adPair_nearestFrame_le (hs0 z) ((eq_nearestFrame_iff
        (T := nearestFrame (P z) (G z)) (g := G z) (by rw [h2]; exact hne z hz hzx)).1 (by rw [h2]))
      rw [h2] at h4
      exact h4.trans h3
    · have h4 : s z = 1 := by
        have h5 : 1 ≤ 2 * dist (adPair (G z)).1 (P z) / η - 1 := by
          rw [le_sub_iff_add_le, le_div_iff₀ hη]
          linarith
        simp only [s, min_eq_left h5, max_eq_right zero_le_one]
      rw [h4, one_smul, h2]
      exact (dist_self _).trans_le hη.le
  · have h1 : Tendsto ρ (cocompact ℂ) (cocompact ℂ) := by
      have h2 : ∀ z, ‖ρ z‖ = ‖z‖ := fun z => by
        rw [Complex.norm_def, Complex.norm_def, Complex.normSq_apply, Complex.normSq_apply,
          abs_mul_abs_self]
      rw [← cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
      simpa only [h2] using tendsto_norm_cobounded_atTop
    filter_upwards [(tendsto_inf.2 ⟨h1, tendsto_principal.2 (.of_forall hρ')⟩).eventually hQc,
      h1.eventually hGc] with z h2 h3
    rw [h2, nearestFrame_zero, h3]
  · have h1 : Tendsto ρ (𝓝 (x i : ℂ)) (𝓝[upperHalf] (x i : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall hρ'⟩
      have := hρ.tendsto (x i : ℂ)
      rwa [hρ₀ _ (by simp [upperHalf])] at this
    filter_upwards [h1.eventually (hQx i),
      (tendsto_nhds_of_tendsto_nhdsWithin h1).eventually (hGe i)] with z h2 h3
    rw [h2, nearestFrame_zero, h3]
  · have ht' : ∀ i, (t : ℂ) ≠ x i := fun i h => ht i (Complex.ofReal_injective h)
    have h1 : Q t = s t • P t := if_neg (not_exists.2 ht')
    simp only [hρ₀ t (by simp [upperHalf]), h1]
    exact (hlift t ht).2.nearestFrame_smul (hs0 t)

end LinkCoordinates

end KnotContact
