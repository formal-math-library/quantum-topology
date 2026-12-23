/-
The fields near the base point of a disc of a handlebody.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.BasePointChart
import Canon.Lemmas.FurtherProofs.KuperbergFramed.FieldOverDiscs
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Chords.DiscPlane
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Chords.DiscReading
import Canon.Lemmas.FurtherProofs.KuperbergFramed.PushOffTurn

/-!
# The fields near the base point of a disc

Polar coordinates in the middle plane of a meridian chart are coordinates about a point of the rim
of the disc. In them the fields near the base point of the disc are found.

## Main results

* `FurtherProofs.KuperbergFramed.exists_fields_at_rim`.
-/

open Set Metric Filter Function Topology Manifold Canon.Chartwise Manifold3.KKT
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- Polar coordinates about a point `u` of the unit circle, and a height: the first coordinate is
the angle from `u`, the second one the distance from the circle. -/
def rimPolar (u : Circle) : OpenPartialHomeomorph (ℝ × ℝ × ℝ) (ℂ × ℝ) :=
  ((((Homeomorph.prodAssoc ℝ ℝ ℝ).symm.trans ((Homeomorph.prodComm ℝ ℝ).prodCongr
    (Homeomorph.refl ℝ))).trans (((Homeomorph.subLeft (1 : ℝ)).prodCongr
      (Homeomorph.refl ℝ)).prodCongr (Homeomorph.refl ℝ))).toOpenPartialHomeomorph.trans
    (Complex.polarCoord.symm.prod (OpenPartialHomeomorph.refl ℝ))).transHomeomorph
      ((Homeomorph.mulLeft₀ (u : ℂ) u.coe_ne_zero).prodCongr (Homeomorph.refl ℝ))

/-- The point with given polar coordinates. -/
theorem rimPolar_apply (u : Circle) (x : ℝ × ℝ × ℝ) :
    rimPolar u x = (u * (((1 - x.2.1 : ℝ) : ℂ) * Complex.exp (x.1 * Complex.I)), x.2.2) := by
  have h1 : rimPolar u x = (u * Complex.polarCoord.symm (1 - x.2.1, x.1), x.2.2) := rfl
  rw [h1, Complex.polarCoord_symm_apply, Complex.exp_mul_I]
  simp

/-- The range of the coordinates. -/
theorem mem_rimPolar_source {u : Circle} {x : ℝ × ℝ × ℝ} :
    x ∈ (rimPolar u).source ↔ x.2.1 < 1 ∧ x.1 ∈ Ioo (-Real.pi) Real.pi := by
  have h1 : x ∈ (rimPolar u).source ↔
      True ∧ (1 - x.2.1, x.1) ∈ Complex.polarCoord.target ∧ True := by rfl
  rw [h1]
  simp [Complex.polarCoord_target]

/-- The distance from the axis. -/
theorem norm_rimPolar {u : Circle} {x : ℝ × ℝ × ℝ} (hx : x ∈ (rimPolar u).source) :
    ‖(rimPolar u x).1‖ = 1 - x.2.1 := by
  rw [rimPolar_apply, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, u.norm_coe, one_mul,
    mul_one, Complex.norm_real, Real.norm_of_nonneg]
  linarith [(mem_rimPolar_source.1 hx).1]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M} {k : M → ℝ}
  {E : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {e : OpenPartialHomeomorph (ℂ × ℝ) M} {U : Set M} {u : Circle}

/-- **The fields near the base point** `e (u, 0)` **of a disc.** A homotopy `b` of vector fields is
given, and a field `V` over the side `U` of a surface, cut along the disc; on the surface `V` has
the direction of its normal `N`. At both ends `b` is never a non-negative multiple of `V`. Both are
changed near the base point such that there, too, `b` is no such multiple on the surface, while `V`
still points away from the disc on both sides. -/
theorem exists_fields_at_rim (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k) (he : IsMeridianChart k e)
    (hE : IsFraming o E)
    (hU : ∀ᶠ q in 𝓝 (e (u, 0)), q ∈ U ↔ 0 < k q ∧ (e.symm q).2 ≠ 0)
    {b N a V : unitInterval × M → VecThree} (hb : Continuous b) (hN : Continuous N)
    (ha : Continuous a) (hN0 : ∀ t, 0 < inner ℝ (gradVec E k (e (u, 0))) (N (t, e (u, 0))))
    (hND : ∀ t z, ‖z‖ ≤ 1 →
      inner ℝ (gradVec E (fun q => (e.symm q).2) (e (z, 0))) (N (t, e (z, 0))) = 0)
    (hbu : ∀ t, ∃ c : ℝ, 0 < c ∧ b (t, e (u, 0)) = c • N (t, e (u, 0)))
    (hbS : ∀ᶠ p in 𝓝 (e (u, 0)), k p = 0 → p ≠ e (u, 0) → ∀ t, ∀ c : ℝ, 0 ≤ c →
      b (t, p) ≠ c • N (t, p))
    (hba : ∀ᶠ p in 𝓝 (e (u, 0)), ∀ t,
      0 < inner ℝ (gradVec E (fun q => (e.symm q).2) p) (a (t, p)) ∧
      (p ∈ e '' (sphere 0 1 ×ˢ {0}) → p ≠ e (u, 0) → ∀ c d : ℝ,
        b (t, p) ≠ c • N (t, p) + d • a (t, p)))
    (hV : ContinuousOn V (univ ×ˢ U)) (hV1 : ∀ t, ∀ q ∈ U, ‖V (t, q)‖ = 1)
    (hVS : ∀ᶠ p in 𝓝 (e (u, 0)), k p = 0 → p ≠ e (u, 0) → ∀ t,
      Tendsto V (𝓝[univ ×ˢ U] (t, p)) (𝓝 (N (t, p))))
    (hVD : ∀ t z, ‖z‖ < 1 → ∀ ε : ℝ, ε = 1 ∨ ε = -1 → ∃ v,
      Tendsto V (𝓝[{q | q.2 ∈ U ∧ 0 < ε * (e.symm q.2).2}] (t, e (z, 0))) (𝓝 v) ∧
        0 < ε * inner ℝ (gradVec E (fun q => (e.symm q).2) (e (z, 0))) v ∧
        (t = 0 ∨ t = 1 → ∀ c : ℝ, 0 ≤ c → b (t, e (z, 0)) ≠ c • v))
    (hVu : ∀ c > 0, ∀ᶠ q in 𝓝 (e (u, 0)), q ∈ U → ∀ t, -c * |(e.symm q).2| ≤
      (e.symm q).2 * inner ℝ (gradVec E (fun q => (e.symm q).2) q) (V (t, q)))
    (h01 : ∀ᶠ q in 𝓝 (e (u, 0)), q ∈ U → ∀ t, t = 0 ∨ t = 1 → ∀ c d : ℝ, 0 ≤ c →
      0 ≤ d * (e.symm q).2 → b (t, q) ≠ c • V (t, q) + d • a (t, q))
    {O : Set M} (hO : O ∈ 𝓝 (e (u, 0))) :
    ∃ (K B : Set M) (b' V' : unitInterval × M → VecThree), IsClosed K ∧ IsOpen B ∧ K ⊆ B ∧ B ⊆ O ∧
      e (u, 0) ∈ B ∧ (∀ t, ∀ q ∉ K, b' (t, q) = b (t, q) ∧ V' (t, q) = V (t, q)) ∧
      (∀ t, t = 0 ∨ t = 1 → ∀ q, b' (t, q) = b (t, q)) ∧ Continuous b' ∧
      ContinuousOn V' (univ ×ˢ U) ∧ (∀ t, ∀ q ∈ B, q ∈ U → V' (t, q) ≠ 0) ∧
      (∀ t, t = 0 ∨ t = 1 → ∀ q ∈ B, q ∈ U → ∀ c : ℝ, 0 ≤ c → b (t, q) ≠ c • V' (t, q)) ∧
      (∀ t, ∀ q ∈ B, k q ≤ 0 → IsOffRays U V' (t, q) (b' (t, q))) ∧
      ∀ t z, ‖z‖ < 1 → e (z, 0) ∈ B → ∀ ε : ℝ, ε = 1 ∨ ε = -1 → ∃ v,
        Tendsto V' (𝓝[{q | q.2 ∈ U ∧ 0 < ε * (e.symm q.2).2}] (t, e (z, 0))) (𝓝 v) ∧
          0 < ε * inner ℝ (gradVec E (fun q => (e.symm q).2) (e (z, 0))) v ∧
          (t = 0 ∨ t = 1 → ∀ c : ℝ, 0 ≤ c → b (t, e (z, 0)) ≠ c • v) := by
  -- the coordinates of tangent vectors
  obtain ⟨R, hR, hRs, hRk⟩ := exists_discReading hk he hE
  let s : M → ℝ := fun q => (e.symm q).2
  let ψ : OpenPartialHomeomorph (ℝ × ℝ × ℝ) M := (rimPolar u).trans e
  have hr0 : rimPolar u 0 = ((u : ℂ), 0) := by simp [rimPolar_apply]
  have hψ0 : ψ 0 = e (u, 0) := congrArg e hr0
  have hue : ((u : ℂ), (0 : ℝ)) ∈ e.source :=
    he.disc_subset ⟨mem_closedBall_zero_iff.2 u.norm_coe.le, rfl⟩
  have hψx : ∀ x ∈ ψ.source, x ∈ (rimPolar u).source ∧ rimPolar u x ∈ e.source := fun x hx => by
    rwa [OpenPartialHomeomorph.trans_source] at hx
  have hψs : 0 ∈ ψ.source := by
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨mem_rimPolar_source.2 ⟨by simp, by simp [Real.pi_pos]⟩, ?_⟩
    rw [mem_preimage, hr0]
    exact hue
  have hψe : ∀ x ∈ ψ.source, e.symm (ψ x) = rimPolar u x := fun x hx => e.left_inv (hψx x hx).2
  have hse : ∀ x ∈ ψ.source, (e.symm (ψ x)).2 = x.2.2 := fun x hx => by
    rw [hψe x hx, rimPolar_apply]
  have hks : ∀ x ∈ ψ.source, (0 < k (ψ x) ↔ 0 < x.2.1) ∧ (k (ψ x) = 0 ↔ x.2.1 = 0) :=
      fun x hx => by
    have h1 : ψ x = e (rimPolar u x) := rfl
    rw [h1, he.pos_iff _ (hψx x hx).2, he.eq_zero_iff _ (hψx x hx).2, norm_rimPolar (hψx x hx).1]
    constructor <;> constructor <;> intro h <;> linarith
  have hψu : Tendsto ψ (𝓝 0) (𝓝 (e (u, 0))) := hψ0 ▸ ψ.continuousAt hψs
  have hsrc : ∀ᶠ x in 𝓝 (0 : ℝ × ℝ × ℝ), x ∈ ψ.source := ψ.open_source.mem_nhds hψs
  -- points of the surface and of the disc near the base point
  have hsurf : ∀ x ∈ ψ.source, x.2.1 = 0 → x ≠ 0 → k (ψ x) = 0 ∧ ψ x ≠ e (u, 0) :=
    fun x hx hx0 hxn => ⟨(hks x hx).2.2 hx0, fun h => hxn (ψ.injOn hx hψs (h.trans hψ0.symm))⟩
  have hdisc : ∀ x ∈ ψ.source, x.2.2 = 0 → ∃ z : ℂ, ‖z‖ = 1 - x.2.1 ∧ ψ x = e (z, 0) :=
    fun x hx hx2 => ⟨(rimPolar u x).1, norm_rimPolar (hψx x hx).1, congrArg e (Prod.ext rfl (by
      rw [rimPolar_apply]
      exact hx2))⟩
  -- the direction of the circle
  have hT : ψ 0 ∈ e.target := hψ0 ▸ e.map_source hue
  have hTn : ∀ᶠ q in 𝓝 (ψ 0), q ∈ e.target := e.open_target.mem_nhds hT
  have hk0 : k (ψ 0) = 0 := (hks 0 hψs).2.2 rfl
  let w : M → VecThree := fun q => (R q).symm (Complex.I * (e.symm q).1, 0)
  have hwc : ∀ q ∈ e.target, ContinuousAt w q := fun q hq => by
    have h1 : ContinuousAt (fun q => ContinuousLinearMap.inverse (R q : VecThree →L[ℝ] ℂ × ℝ)) q :=
      ContinuousAt.comp (g := ContinuousLinearMap.inverse)
        (f := fun q => (R q : VecThree →L[ℝ] ℂ × ℝ))
        (contDiffAt_map_inverse (n := 0) (R q)).continuousAt
        (hR.continuousAt (e.open_target.mem_nhds hq))
    have h2 : ContinuousAt (fun q => (Complex.I * (e.symm q).1, (0 : ℝ))) q :=
      (continuousAt_const.mul (continuous_fst.continuousAt.comp (e.symm.continuousAt hq))).prodMk
        continuousAt_const
    refine (h1.clm_apply h2).congr (Eventually.of_forall fun q => ?_)
    simp only [ContinuousLinearMap.inverse_equiv]
    rfl
  have hξw : ∀ q ∈ e.target, inner ℝ (gradVec E s q) (w q) = 0 := fun q hq => by
    rw [← hRs q hq, ContinuousLinearEquiv.apply_symm_apply]
  have key := exists_basePoint_fields_chart (E := VecThree) (ψ := ψ) (U := U) (w := w) (O := O)
    (ξ := fun q => innerSL ℝ (gradVec E s q)) (b := b) (N := N) (a := a) (V := V) (by simp) hψs ?_
    hb hN ha (hTn.mono hwc) ?_ (fun t => ?_) ?_ (hTn.mono hξw) ?_ ?_ ?_ ?_ hV hV1 ?_ ?_ ?_ ?_
    (hψ0 ▸ hO)
  · obtain ⟨r, hr, hrs, hrO, b', V', h1, h2, h3, h4, h5, h6, h7, h8⟩ := key
    have hsub : closedBall (0 : ℝ × ℝ × ℝ) (r / 2) ⊆ ball 0 r :=
      closedBall_subset_ball (half_lt_self hr)
    refine ⟨ψ '' closedBall 0 (r / 2), ψ '' ball 0 r, b', V',
      ((isCompact_closedBall _ _).image_of_continuousOn (ψ.continuousOn.mono
        (hsub.trans hrs))).isClosed, ψ.isOpen_image_of_subset_source isOpen_ball hrs,
      image_mono hsub, hrO, ⟨0, mem_ball_self hr, hψ0⟩,
      fun t q hq => h1 t q fun h => hq (image_mono ball_subset_closedBall h), h2, h3, h4, ?_, ?_,
      ?_, ?_⟩
    · rintro t _ ⟨x, hx, rfl⟩ hxU
      exact h5 t x hx hxU
    · rintro t ht _ ⟨x, hx, rfl⟩ hxU
      exact h6 t ht x hx hxU
    · rintro t _ ⟨x, hx, rfl⟩ hxk
      exact h7 t x hx (not_lt.1 fun h => hxk.not_gt ((hks x (hrs hx)).1.2 h))
    · rintro t z hz ⟨x, hx, hxz⟩ ε hε
      have h9 : e.symm (ψ x) = (z, 0) := by
        rw [hxz]
        exact e.left_inv (he.disc_subset ⟨mem_closedBall_zero_iff.2 hz.le, rfl⟩)
      have h10 : x.2.2 = 0 := by rw [← hse x (hrs hx), h9]
      have h11 : 0 < x.2.1 := by
        have h12 := norm_rimPolar (hψx x (hrs hx)).1
        rw [← hψe x (hrs hx), h9] at h12
        linarith
      rw [← hxz]
      exact h8 t x hx h11 h10 ε hε
  · -- the side near the base point
    filter_upwards [hsrc, hψu.eventually hU] with x hx hxU
    rw [hxU, (hks x hx).1, hse x hx]
  · exact (innerSL ℝ).continuous.continuousAt.comp
      (continuousAt_gradVec hE ((contMDiffAt_symm_snd he hT).of_le (by simp)))
  · -- the three vectors are independent
    have h1 := (hba.self_of_nhds t).1
    have h2 := hND t u u.norm_coe.le
    have h3 := hN0 t
    have h4 := hRk (ψ 0) hT hk0
    have h5 : w (ψ 0) ≠ 0 := fun h => by
      have h6 : (Complex.I * (e.symm (ψ 0)).1, (0 : ℝ)) = 0 := by
        rw [← map_eq_zero_iff _ (R (ψ 0)).symm.injective]
        exact h
      rw [hψe 0 hψs, hr0] at h6
      simpa using congrArg Prod.fst h6
    rw [← hψ0] at h1 h2 h3
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_three] at hc
    have h6 := congrArg (inner ℝ (gradVec E s (ψ 0))) hc
    have h7 := congrArg (inner ℝ (gradVec E k (ψ 0))) hc
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, inner_add_right,
      real_inner_smul_right, inner_zero_right] at h6 h7
    have h8 : c 2 = 0 := by
      rw [h2, hξw _ hT, mul_zero, mul_zero, zero_add, zero_add] at h6
      exact (mul_eq_zero.1 h6).resolve_right h1.ne'
    have h9 : c 0 = 0 := by
      have h10 : inner ℝ (gradVec E k (ψ 0)) (w (ψ 0)) = 0 := h4
      rw [h8, zero_mul, add_zero, h10, mul_zero, add_zero] at h7
      exact (mul_eq_zero.1 h7).resolve_right h3.ne'
    have h10 : c 1 = 0 := by
      simp only [h8, h9, Matrix.cons_val_one, Matrix.cons_val_zero, zero_smul, zero_add,
        add_zero] at hc
      exact (smul_eq_zero.1 hc).resolve_right h5
    intro i
    fin_cases i
    exacts [h9, h10, h8]
  · filter_upwards [hsrc] with x hx hx1 hx2 t
    obtain ⟨z, hz, hxz⟩ := hdisc x hx hx2
    rw [hxz]
    exact hND t z (by linarith)
  · rw [hψ0]
    exact hba.mono fun q hq t => (hq t).1
  · rw [hψ0]
    exact hbu
  · filter_upwards [hsrc, hψu.eventually hbS] with x hx hxS hx1 hx2
    exact hxS (hsurf x hx hx1 hx2).1 (hsurf x hx hx1 hx2).2
  · filter_upwards [hsrc, hψu.eventually hba] with x hx hxa hx1 hx2 hx3 t
    obtain ⟨z, hz, hxz⟩ := hdisc x hx hx2
    refine (hxa t).2 (hxz ▸ mem_image_of_mem _ ⟨mem_sphere_zero_iff_norm.2 ?_, rfl⟩)
      (hsurf x hx hx1 hx3).2
    rw [hz, hx1, sub_zero]
  · intro η hη
    filter_upwards [hsrc, hψu.eventually (hVu η hη)] with x hx hxV hxU t
    have h1 := hxV hxU t
    rwa [hse x hx] at h1
  · filter_upwards [hsrc, hψu.eventually hVS] with x hx hxS hx1 hx2
    exact hxS (hsurf x hx hx1 hx2).1 (hsurf x hx hx1 hx2).2
  · filter_upwards [hsrc] with x hx hx1 hx2 t ε hε
    obtain ⟨z, hz, hxz⟩ := hdisc x hx hx2
    rw [hxz]
    exact hVD t z (by linarith) ε hε
  · filter_upwards [hsrc, hψu.eventually h01] with x hx hxV hxU t ht c d hc hd
    refine hxV hxU t ht c d hc ?_
    rwa [hse x hx]

end FurtherProofs.KuperbergFramed
