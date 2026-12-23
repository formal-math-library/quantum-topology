/-
The height function of a surface with marked points, negative near the points.
-/
import Canon.Lemmas.Analysis.SmoothTransition
import Canon.Lemmas.Bordism.StableInvariance.Profile
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.FurtherNotions.ColouredCylinder.PlaneSpread
import Canon.Manifold.Morse
import Mathlib.Analysis.Normed.Module.Connected

/-!
# A height function round marked points

On a closed surface with planes round finitely many marked points there is a smooth function with
regular value `0`, positive off the discs of radius `1 / 2`, and the surface without the marked
points is pushed onto the part where it is positive.  Both are respected by the maps which permute
the discs of radius `2`.

## Main definitions

* `FurtherNotions.ColouredCylinder.PlaneSystem.height D`: the function.
* `FurtherNotions.ColouredCylinder.PlaneSystem.IsAdapted D f`: the map `f` permutes the discs of radius
  `2` by the identity.

## Main results

* `FurtherNotions.ColouredCylinder.PlaneSystem.exists_shrink`: the push.
-/

open scoped Manifold ContDiff Topology
open BordismB Manifold Set Filter Metric

noncomputable section

namespace FurtherNotions.ColouredCylinder

/-- The height near a marked point as a function of the squared radius. -/
def rim (s : ℝ) : ℝ := 2 * Real.smoothTransition (1 / 2 + (s - 1 / 4) * (2 / 15)) - 1

/-- The height near a marked point is smooth. -/
theorem contDiff_rim : ContDiff ℝ ∞ rim :=
  (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    (contDiff_const.add ((contDiff_id.sub contDiff_const).mul contDiff_const)))).sub contDiff_const

/-- The height near a marked point is at most one. -/
theorem rim_le_one (s : ℝ) : rim s ≤ 1 := by
  have := Real.smoothTransition.le_one (1 / 2 + (s - 1 / 4) * (2 / 15))
  rw [rim]
  linarith

/-- The height is one from the radius `2` on. -/
theorem rim_eq_one {s : ℝ} (hs : 4 ≤ s) : rim s = 1 := by
  rw [rim, Real.smoothTransition.one_of_one_le (by linarith)]
  norm_num

/-- The height is positive beyond the radius `1 / 2`. -/
theorem rim_pos_iff {s : ℝ} : 0 < rim s ↔ 1 / 4 < s := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hs
    rw [rim] at h
    rcases (not_lt.1 hs).lt_or_eq with h1 | rfl
    · have := Real.smoothTransition_lt_half (x := 1 / 2 + (s - 1 / 4) * (2 / 15)) (by linarith)
      linarith
    · rw [sub_self, zero_mul, add_zero, Real.smoothTransition_half] at h
      linarith
  · have := Real.half_lt_smoothTransition (x := 1 / 2 + (s - 1 / 4) * (2 / 15)) (by linarith)
    rw [rim]
    linarith

/-- The height vanishes at the radius `1 / 2` only. -/
theorem rim_eq_zero_iff {s : ℝ} : rim s = 0 ↔ s = 1 / 4 := by
  rw [rim, sub_eq_zero, show (2 * Real.smoothTransition (1 / 2 + (s - 1 / 4) * (2 / 15)) = 1 ↔
    Real.smoothTransition (1 / 2 + (s - 1 / 4) * (2 / 15)) = 1 / 2) by
      constructor <;> intro h <;> linarith, Real.smoothTransition_eq_half_iff]
  constructor <;> intro h <;> linarith

/-- The height crosses zero with positive speed. -/
theorem hasDerivAt_rim : HasDerivAt rim (8 / 15) (1 / 4) := by
  have h1 : HasDerivAt (fun s : ℝ => 1 / 2 + (s - 1 / 4) * (2 / 15)) (2 / 15) (1 / 4) :=
    ((((hasDerivAt_id (1 / 4 : ℝ)).sub_const (1 / 4)).mul_const (2 / 15)).const_add
      (1 / 2)).congr_deriv (by norm_num)
  have h2 : HasDerivAt Real.smoothTransition 2 (1 / 2 + ((1 : ℝ) / 4 - 1 / 4) * (2 / 15)) := by
    simpa using Real.smoothTransition_hasDerivAt_half
  have h3 := ((h2.comp (1 / 4) h1).const_mul 2).sub_const 1
  exact h3.congr_deriv (by norm_num)

namespace PlaneSystem

variable {S : ClosedOrientedManifold 2} {M : Set S.carrier} (D : PlaneSystem S M)

/-- The height function: negative near the marked points and one off the discs. -/
def height : S.carrier → ℝ := D.spread (fun _ v => rim (‖v‖ ^ 2)) fun _ => 1

/-- The height in the planes. -/
theorem height_disc {p : S.carrier} (hp : p ∈ M) (v : EuclideanSpace ℝ (Fin 2)) :
    D.height (D.disc p v) = rim (‖v‖ ^ 2) := D.spread_disc hp v

/-- The two formulas for the height agree off the discs. -/
theorem rim_norm_sq {v : EuclideanSpace ℝ (Fin 2)} (hv : 2 ≤ ‖v‖) : rim (‖v‖ ^ 2) = 1 :=
  rim_eq_one (by nlinarith)

/-- The height off the discs. -/
theorem height_of_notMem {x : S.carrier} (hx : x ∉ D.discs 2) : D.height x = 1 :=
  D.spread_of_notMem (fun _ _ _ hv => rim_norm_sq hv) hx

/-- The height is at most one. -/
theorem height_le_one (x : S.carrier) : D.height x ≤ 1 := by
  by_cases hx : x ∈ D.discs 2
  · obtain ⟨p, hp, v, -, rfl⟩ := D.exists_of_mem_discs hx
    rw [D.height_disc hp]
    exact rim_le_one _
  · exact (D.height_of_notMem hx).le

/-- The height is smooth. -/
theorem contMDiff_height (hM : M.Finite) : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ D.height := fun x => by
  by_cases hx : x ∈ D.discs 2
  · obtain ⟨p, hp, v, -, rfl⟩ := D.exists_of_mem_discs hx
    exact D.contMDiffAt_spread hp (contDiff_rim.comp (contDiff_norm_sq ℝ)).contMDiff.contMDiffAt
  · exact contMDiffAt_const.congr_of_eventuallyEq
      (D.spread_eventuallyEq hM (fun _ _ _ hv => rim_norm_sq hv) hx).symm

/-- Zero is a regular value of the height. -/
theorem not_isCriticalPoint_height {x : S.carrier} (hx : D.height x = 0) :
    ¬ IsCriticalPoint (𝓡 2) D.height x := by
  rintro ⟨hd, hc⟩
  have hx2 : x ∈ D.discs 2 := by
    by_contra h
    rw [D.height_of_notMem h] at hx
    exact one_ne_zero hx
  obtain ⟨p, hp, v, -, rfl⟩ := D.exists_of_mem_discs hx2
  rw [D.height_disc hp, rim_eq_zero_iff] at hx
  -- along the ray through the point
  have h1 : HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℝ) D.height (D.disc p ((1 : ℝ) • v)) 0 := by
    rw [one_smul]
    exact hc ▸ hd.hasMFDerivAt
  have h2 : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ fun s : ℝ => D.disc p (s • v) :=
    (D.isLocalDiffeomorph_disc p).contMDiff.comp (contDiff_id.smul contDiff_const).contMDiff
  have h3 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => D.height (D.disc p (s • v))) 1
      (0 : ℝ →L[ℝ] ℝ) := by
    have h := HasMFDerivAt.comp (1 : ℝ) h1 (h2.mdifferentiableAt (by simp)).hasMFDerivAt
    rwa [ContinuousLinearMap.zero_comp] at h
  have h4 : HasFDerivAt (fun s : ℝ => D.height (D.disc p (s • v))) (0 : ℝ →L[ℝ] ℝ) 1 :=
    hasMFDerivAt_iff_hasFDerivAt.1 h3
  have h5 : HasDerivAt (fun s : ℝ => s ^ 2 * (1 / 4)) (1 / 2) 1 :=
    ((hasDerivAt_pow 2 (1 : ℝ)).mul_const (1 / 4)).congr_deriv (by norm_num)
  have h6 : HasDerivAt (fun s : ℝ => rim (s ^ 2 * (1 / 4))) (8 / 15 * (1 / 2)) 1 := by
    refine HasDerivAt.comp (h₂ := rim) (1 : ℝ) ?_ h5
    simpa using hasDerivAt_rim
  have h7 : (fun s : ℝ => D.height (D.disc p (s • v))) = fun s : ℝ => rim (s ^ 2 * (1 / 4)) := by
    funext s
    rw [D.height_disc hp, norm_smul, mul_pow, hx, Real.norm_eq_abs, sq_abs]
  rw [h7] at h4
  have h8 := h4.hasDerivAt.unique h6
  norm_num at h8

/-- The map `f` permutes the marked points, and the discs of radius `2` by the identity of the
planes. -/
structure IsAdapted (f : S.carrier → S.carrier) : Prop where
  injective : Function.Injective f
  image_eq : f '' M = M
  apply_disc : ∀ p ∈ M, ∀ v, ‖v‖ ≤ 2 → f (D.disc p v) = D.disc (f p) v

variable {D}

/-- An adapted map keeps the marked points. -/
theorem IsAdapted.mem {f : S.carrier → S.carrier} (h : D.IsAdapted f) {p : S.carrier}
    (hp : p ∈ M) : f p ∈ M := h.image_eq.le (mem_image_of_mem f hp)

/-- An adapted map keeps the complement of the discs. -/
theorem IsAdapted.notMem_discs {f : S.carrier → S.carrier} (h : D.IsAdapted f) {x : S.carrier}
    (hx : x ∉ D.discs 2) : f x ∉ D.discs 2 := fun hf => by
  obtain ⟨q, hq, v, hv, e⟩ := D.exists_of_mem_discs hf
  obtain ⟨p, hp, rfl⟩ := h.image_eq.ge hq
  rw [← h.apply_disc p hp v hv] at e
  exact hx (h.injective e ▸ (D.disc_mem_discs_iff hp).2 hv)

/-- An adapted map keeps the height. -/
theorem IsAdapted.height_apply {f : S.carrier → S.carrier} (h : D.IsAdapted f) (x : S.carrier) :
    D.height (f x) = D.height x := by
  by_cases hx : x ∈ D.discs 2
  · obtain ⟨p, hp, v, hv, rfl⟩ := D.exists_of_mem_discs hx
    rw [h.apply_disc p hp v hv, D.height_disc (h.mem hp), D.height_disc hp]
  · rw [D.height_of_notMem hx, D.height_of_notMem (h.notMem_discs hx)]

variable (D)

/-- **The push away from the marked points.**  The surface without the marked points is carried onto
the part of positive height by a map that commutes with the adapted maps. -/
theorem exists_shrink (hM : M.Finite) :
    ∃ r : S.carrier → S.carrier,
      (∀ x ∉ M, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ r x) ∧
      (∀ x ∉ M, S.orientation.PreservesAt S.orientation r x) ∧
      InjOn r Mᶜ ∧ r '' Mᶜ = {x | 0 < D.height x} ∧ (∀ x ∉ D.discs 2, r x = x) ∧
      ∀ f, D.IsAdapted f → ∀ x ∉ M, r (f x) = f (r x) := by
  obtain ⟨σ, ρ, -, -, hσ0, hσr, -, hρd, -, hρi, hρr, hρ2, -, hρσ, -⟩ :=
    exists_neckShrink (n := 1) one_pos
  let r : S.carrier → S.carrier := D.spread (fun p v => D.disc p (ρ v)) id
  have hAB : ∀ p ∈ M, ∀ v : EuclideanSpace ℝ (Fin 2), 2 ≤ ‖v‖ →
      D.disc p (ρ v) = id (D.disc p v) := fun p _ v hv => by rw [hρ2 v hv, id]
  have hrd : ∀ p ∈ M, ∀ v, r (D.disc p v) = D.disc p (ρ v) := fun p hp v => D.spread_disc hp v
  have hrn : ∀ x ∉ D.discs 2, r x = x := fun x hx => D.spread_of_notMem hAB hx
  have hcases : ∀ x, (∃ p ∈ M, ∃ v, ‖v‖ ≤ 2 ∧ D.disc p v = x) ∨ x ∉ D.discs 2 := fun x =>
    (em (x ∈ D.discs 2)).imp_left D.exists_of_mem_discs
  have hne : ∀ p ∈ M, ∀ v, D.disc p v ∉ M → v ≠ 0 := fun p hp v h hv =>
    h ((D.disc_mem_iff hp).2 hv)
  have hMd : ∀ x ∉ D.discs 2, x ∉ M := fun x hx h => hx (by
    rw [← D.disc_zero h]
    exact (D.disc_mem_discs_iff h).2 (by simp))
  have hρle : ∀ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 → ‖v‖ ≤ 2 → ‖ρ v‖ ≤ 2 := fun v h0 hv => by
    rcases hv.lt_or_eq with hv | hv
    · obtain ⟨w, rfl⟩ : v ∈ range σ := hσr.ge (by simpa using hv)
      have hw : w ≠ 0 := fun h => h0 (by rw [h, hσ0])
      have h1 := hρσ.le ⟨σ w, ⟨w, hw, rfl⟩, rfl⟩
      exact (mem_ball_zero_iff.1 h1.1).le
    · rw [hρ2 v hv.ge, hv]
  have hid : ∀ x ∉ D.discs 2, id =ᶠ[𝓝 x] r := fun x hx => D.spread_eventuallyEq hM hAB hx
  have hd : ∀ x ∉ M, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ r x := fun x hx => by
    rcases hcases x with ⟨p, hp, v, -, rfl⟩ | hx'
    · exact D.isLocalDiffeomorphAt_spread hp (IsLocalDiffeomorphAt.comp (𝓡 2) S.carrier
        (hρd v (hne p hp v hx)) (D.isLocalDiffeomorph_disc p _))
    · exact isLocalDiffeomorphAt_congr_of_eventuallyEq
        ((Diffeomorph.refl (𝓡 2) S.carrier ∞).isLocalDiffeomorph x) (hid x hx')
  have ho : ∀ x ∉ D.discs 2, S.orientation.PreservesAt S.orientation r x := fun x hx =>
    (Manifold.Orientation.preservesAt_id S.orientation x).congr_of_eventuallyEq (hid x hx)
  refine ⟨r, hd, fun x hx => ?_, fun x hx y hy e => ?_, Subset.antisymm ?_ fun y hy => ?_, hrn,
    fun f hf x hx => ?_⟩
  · rcases hcases x with ⟨p, hp, v, -, rfl⟩ | hx'
    · have hU : IsPreconnected (D.disc p '' {0}ᶜ) :=
        (isConnected_compl_singleton_of_one_lt_rank (by
          rw [rank_eq_card_basis (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis]
          simp) 0).isPreconnected.image _
            (D.isLocalDiffeomorph_disc p).contMDiff.continuous.continuousOn
      let v₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 3
      have hv₀ : ‖v₀‖ = 3 := by simp [v₀]
      refine Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞)
        (by simp) hU ?_ (x₀ := D.disc p v₀) ⟨v₀, fun h => ?_, rfl⟩ (ho _ fun h => ?_)
        ⟨v, hne p hp v hx, rfl⟩
      · rintro _ ⟨w, hw, rfl⟩
        exact hd _ fun h => hw ((D.disc_mem_iff hp).1 h)
      · rw [mem_singleton_iff.1 h, norm_zero] at hv₀
        norm_num at hv₀
      · have := (D.disc_mem_discs_iff hp).1 h
        rw [hv₀] at this
        norm_num at this
    · exact ho x hx'
  · rcases hcases x with ⟨p, hp, v, hv, rfl⟩ | hx' <;>
      rcases hcases y with ⟨q, hq, w, hw, rfl⟩ | hy'
    · rw [hrd p hp, hrd q hq] at e
      obtain ⟨rfl, e'⟩ := disc_inj hp hq e
      rw [hρi (hne p hp v hx) (hne p hp w hy) e']
    · rw [hrd p hp, hrn y hy'] at e
      exact absurd ((D.disc_mem_discs_iff hp).2 (hρle v (hne p hp v hx) hv)) (e ▸ hy')
    · rw [hrd q hq, hrn x hx'] at e
      exact absurd ((D.disc_mem_discs_iff hq).2 (hρle w (hne q hq w hy) hw)) (e ▸ hx')
    · rwa [hrn x hx', hrn y hy'] at e
  · rintro _ ⟨x, hx, rfl⟩
    rcases hcases x with ⟨p, hp, v, -, rfl⟩ | hx'
    · have h1 : ρ v ∈ (closedBall 0 (1 / 2))ᶜ := hρr.le ⟨v, hne p hp v hx, rfl⟩
      have h2 : 1 / 2 < ‖ρ v‖ := by simpa using h1
      rw [mem_ofPred_eq, hrd p hp, D.height_disc hp, rim_pos_iff]
      nlinarith
    · rw [mem_ofPred_eq, hrn x hx', D.height_of_notMem hx']
      exact one_pos
  · rcases hcases y with ⟨p, hp, w, -, rfl⟩ | hy'
    · rw [mem_ofPred_eq, D.height_disc hp, rim_pos_iff] at hy
      have h2 : w ∈ (closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2))ᶜ := by
        simp only [mem_compl_iff, mem_closedBall_zero_iff, not_le]
        nlinarith [norm_nonneg w]
      obtain ⟨v, hv, rfl⟩ := hρr.ge h2
      exact ⟨D.disc p v, fun h => hv ((D.disc_mem_iff hp).1 h), hrd p hp v⟩
    · exact ⟨y, hMd y hy', hrn y hy'⟩
  · rcases hcases x with ⟨p, hp, v, hv, rfl⟩ | hx'
    · rw [hf.apply_disc p hp v hv, hrd _ (hf.mem hp), hrd p hp,
        hf.apply_disc p hp _ (hρle v (hne p hp v hx) hv)]
    · rw [hrn x hx', hrn _ (hf.notMem_discs hx')]

end PlaneSystem

end FurtherNotions.ColouredCylinder
