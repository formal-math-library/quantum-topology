/-
Planar levels under motions of the plane and changes of the function.
-/
import Canon.Lemmas.Lasagna.Twist.Saddle.Basic
import Canon.Lemmas.Lasagna.Twist.Winding.SameSigns
import Canon.Lemmas.Manifold.SupportedFamily
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Real.Sign
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.Tangent

/-!
# Planar levels, moved

Two regular functions with the same signs give the same planar level, orientation included, and a
diffeomorphism of the sphere which is in the chart the product of a motion of the plane with the
identity carries the level of `f` to that of `f` composed with the motion back.

## Main results

* `Lasagna.SphereLink.IsPlanarLevel.congr`: the function may be changed.
* `Lasagna.SphereLink.IsPlanarLevel.map`: the level may be moved.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function
open Lasagna.LevelSheet (Slice)

noncomputable section

namespace Lasagna

namespace Winding

/-- A map of the plane of positive determinant keeps the left of a direction, up to a multiple of
the direction. -/
theorem exists_turn_of_det_pos {M : ℂ →L[ℝ] ℂ} (hM : 0 < M.det) {u X : ℂ} (hu : u ≠ 0)
    (hX : M X = Complex.I * M u) :
    ∃ a b : ℝ, 0 < a ∧ X = (a : ℂ) * (Complex.I * u) + (b : ℂ) * u := by
  have hdet : M.det = (M 1).re * (M Complex.I).im - (M 1).im * (M Complex.I).re := by
    have h := (LinearMap.det_toMatrix Complex.basisOneI (M : ℂ →ₗ[ℝ] ℂ)).symm
    rw [Matrix.det_fin_two] at h
    simp [LinearMap.toMatrix_apply] at h
    rw [ContinuousLinearMap.det]
    linarith
  set a : ℝ := (X / u).im
  set b : ℝ := (X / u).re
  have hXab : X = (a : ℂ) * (Complex.I * u) + (b : ℂ) * u := by
    conv_lhs => rw [← div_mul_cancel₀ X hu, ← Complex.re_add_im (X / u)]
    ring
  refine ⟨a, b, ?_, hXab⟩
  have hlin : ∀ z : ℂ, M z = (z.re : ℂ) * M 1 + (z.im : ℂ) * M Complex.I := fun z => by
    conv_lhs => rw [show z = z.re • (1 : ℂ) + z.im • Complex.I from by
      simp [Complex.real_smul]]
    rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  have e1 := congrArg Complex.re hX
  have e2 := congrArg Complex.im hX
  rw [hlin X, hlin u] at e1 e2
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, zero_add, sub_zero, zero_sub,
    one_mul, add_zero] at e1 e2
  have er := congrArg Complex.re hXab
  have ei := congrArg Complex.im hXab
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, zero_add, sub_zero, zero_sub,
    one_mul, add_zero] at er ei
  set P := u.re * (M 1).re + u.im * (M Complex.I).re with hP
  set Q := u.re * (M 1).im + u.im * (M Complex.I).im with hQ
  have hnorm : 0 < u.re ^ 2 + u.im ^ 2 := by
    have := Complex.normSq_pos.2 hu
    rw [Complex.normSq_apply] at this
    linarith
  have key : a * (u.re ^ 2 + u.im ^ 2) * M.det = P ^ 2 + Q ^ 2 := by
    rw [hdet, hP, hQ]
    rw [er, ei] at e1 e2
    linear_combination -Q * e1 + P * e2
  have hne : 0 < P ^ 2 + Q ^ 2 := by
    rcases eq_or_ne (P ^ 2 + Q ^ 2) 0 with h0 | h0
    · exfalso
      have hP0 : P = 0 := by nlinarith [sq_nonneg Q]
      have hQ0 : Q = 0 := by nlinarith [sq_nonneg P]
      have h1 : u.re * M.det = P * (M Complex.I).im - Q * (M Complex.I).re := by
        rw [hdet, hP, hQ]; ring
      have h2 : u.im * M.det = Q * (M 1).re - P * (M 1).im := by
        rw [hdet, hP, hQ]; ring
      rw [hP0, hQ0] at h1 h2
      simp only [zero_mul, sub_zero, mul_eq_zero] at h1 h2
      nlinarith [h1.resolve_right hM.ne', h2.resolve_right hM.ne']
    · exact lt_of_le_of_ne (by positivity) (Ne.symm h0)
  rw [← key] at hne
  exact pos_of_mul_pos_left (pos_of_mul_pos_left hne hM.le) hnorm.le

end Winding

namespace SphereLink

variable {q : Slice → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {V : Set Slice}
  {f g : ℂ → ℝ} {K K' : SphereLink}

/-- **The same level by another function** with the same signs. -/
theorem IsPlanarLevel.congr (h : K.IsPlanarLevel q V f) (hV : IsOpen V) (hq : InjOn q V)
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hs : ∀ w, ((w, 0) : Slice) ∈ V → Real.sign (g w) = Real.sign (f w))
    (hdg : ∀ w, ((w, 0) : Slice) ∈ V → g w = 0 → fderiv ℝ g w ≠ 0) :
    K.IsPlanarLevel q V g := by
  have h0 : ∀ w, ((w, 0) : Slice) ∈ V → (g w = 0 ↔ f w = 0) := fun w hw => by
    rw [← Real.sign_eq_zero_iff, hs w hw, Real.sign_eq_zero_iff]
  have hd : ∀ w, ((w, 0) : Slice) ∈ V → f w = 0 →
      ∃ c : ℝ, 0 < c ∧ ∀ u, fderiv ℝ g w u = c * fderiv ℝ f w u := fun w hw hw0 =>
    Winding.exists_pos_smul_fderiv (hf w) (hg w) hw0
      (eventually_of_mem (((hV.preimage (continuous_id.prodMk continuous_const))).mem_nhds hw)
        fun x hx => hs x hx)
      (h.fderiv_ne_zero hq hw hw0) (hdg w hw ((h0 w hw).2 hw0))
  refine ⟨fun p hp => ?_, fun v hv => ?_, fun v hv => ?_⟩
  · rw [h.mem_carrier p hp]
    refine and_congr_right fun hp2 => (h0 p.1 ?_).symm
    rwa [← hp2]
  · rw [h.mem_tangents v hv]
    refine exists_congr fun w => exists_congr fun u => ?_
    constructor
    · rintro ⟨hw, hw0, hu, hl, e⟩
      obtain ⟨c, hc, hcd⟩ := hd w hw hw0
      exact ⟨hw, (h0 w hw).2 hw0, by simp [hcd, hu], by rw [hcd]; positivity, e⟩
    · rintro ⟨hw, hw0, hu, hl, e⟩
      obtain ⟨c, hc, hcd⟩ := hd w hw ((h0 w hw).1 hw0)
      rw [hcd, mul_eq_zero] at hu
      rw [hcd] at hl
      exact ⟨hw, (h0 w hw).1 hw0, hu.resolve_left hc.ne', pos_of_mul_pos_right hl hc.le, e⟩
  · rw [h.mem_framing v hv]
    refine exists_congr fun w => and_congr_right fun hw => and_congr_left fun _ => ?_
    exact (h0 w hw).symm

/-- **A level moved by a motion of the plane.**  The diffeomorphism `d` reads in the chart as `Φ`,
which near the plane is `φ` times the identity. -/
theorem IsPlanarLevel.map (h : K.IsPlanarLevel q V f) (hV : IsOpen V)
    (hq : ContMDiffOn 𝓘(ℝ, Slice) (𝓡 3) ∞ q V)
    {d : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hmap : K.IsMappedTo d K') {Φ Φ' : Slice → Slice} {φ φ' : ℂ → ℂ}
    (hΦ : Differentiable ℝ Φ) (hinv : ∀ p, Φ' (Φ p) = p ∧ Φ (Φ' p) = p)
    (hΦV : MapsTo Φ V V) (hΦV' : MapsTo Φ' V V) (hd : ∀ p ∈ V, d (q p) = q (Φ p))
    (hφ : ∀ w, φ' (φ w) = w ∧ φ (φ' w) = w) (hφd : Differentiable ℝ φ)
    (hφd' : Differentiable ℝ φ') (hdet : ∀ w, 0 < (fderiv ℝ φ w).det)
    (hplane : ∀ w, Φ (w, 0) = (φ w, 0))
    (hplaned : ∀ w v, fderiv ℝ Φ (w, 0) v = (fderiv ℝ φ w v.1, v.2))
    (hf : Differentiable ℝ f) :
    K'.IsPlanarLevel q V (f ∘ φ') := by
  have hmove : ∀ p ∈ V, ∀ v : Slice, tangentMap (𝓡 3) (𝓡 3) d
      (tangentMap 𝓘(ℝ, Slice) (𝓡 3) q (⟨p, v⟩ : TangentBundle 𝓘(ℝ, Slice) Slice)) =
      tangentMap 𝓘(ℝ, Slice) (𝓡 3) q
        (⟨Φ p, fderiv ℝ Φ p v⟩ : TangentBundle 𝓘(ℝ, Slice) Slice) := fun p hp v => by
    have hqp := (hq.contMDiffAt (hV.mem_nhds hp)).mdifferentiableAt (by simp)
    have hqΦ := (hq.contMDiffAt (hV.mem_nhds (hΦV hp))).mdifferentiableAt (by simp)
    have hΦp : MDifferentiableAt 𝓘(ℝ, Slice) 𝓘(ℝ, Slice) Φ p := (hΦ p).mdifferentiableAt
    rw [← tangentMap_comp_at (I := 𝓘(ℝ, Slice)) (⟨p, v⟩ : TangentBundle 𝓘(ℝ, Slice) Slice)
      (d.mdifferentiable (by simp) _) hqp]
    have he : (d : _ → _) ∘ q =ᶠ[𝓝 p] q ∘ Φ := by
      filter_upwards [hV.mem_nhds hp] with x hx using hd x hx
    refine Eq.trans ?_ (Eq.trans (tangentMap_comp_at (I := 𝓘(ℝ, Slice))
      (⟨p, v⟩ : TangentBundle 𝓘(ℝ, Slice) Slice) hqΦ hΦp) ?_)
    · refine Bundle.TotalSpace.ext (hd p hp) (heq_of_eq ?_)
      exact congrArg (fun L => L v) (he.mfderiv_eq (I := 𝓘(ℝ, Slice)) (I' := 𝓡 3))
    · refine congrArg _ (Bundle.TotalSpace.ext rfl (heq_of_eq ?_))
      show mfderiv 𝓘(ℝ, Slice) 𝓘(ℝ, Slice) Φ p v = _
      rw [mfderiv_eq_fderiv]
      rfl
  have hback : ∀ {v : TangentBundle (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)},
      (tangentMap (𝓡 3) (𝓡 3) d v).proj ∈ q '' V → v.proj ∈ q '' V := by
    rintro v ⟨p, hp, e⟩
    refine ⟨Φ' p, hΦV' hp, d.injective ?_⟩
    show d (q (Φ' p)) = d v.proj
    rw [hd _ (hΦV' hp), (hinv p).2]
    exact e
  have hdcomp : ∀ w, (fderiv ℝ φ' (φ w)).comp (fderiv ℝ φ w) = ContinuousLinearMap.id ℝ ℂ :=
    fun w => by
    rw [← fderiv_comp w (hφd' _) (hφd w), show φ' ∘ φ = id from funext fun x => (hφ x).1,
      fderiv_id]
  have hdcomp' : ∀ w, (fderiv ℝ φ w).comp (fderiv ℝ φ' (φ w)) = ContinuousLinearMap.id ℝ ℂ :=
    fun w => by
    conv_lhs => rw [show fderiv ℝ φ w = fderiv ℝ φ (φ' (φ w)) by rw [(hφ w).1]]
    rw [← fderiv_comp (φ w) (hφd _) (hφd' _), show φ ∘ φ' = id from funext fun x => (hφ x).2,
      fderiv_id]
  have hplane' : ∀ w, Φ' (w, 0) = (φ' w, 0) := fun w => by
    rw [← (hinv (φ' w, 0)).1, hplane, (hφ w).2]
  -- the positive directions correspond
  have hside : ∀ {w u : ℂ}, f w = 0 → fderiv ℝ f w u = 0 → u ≠ 0 →
      ∃ a : ℝ, 0 < a ∧ fderiv ℝ (f ∘ φ') (φ w) (Complex.I * fderiv ℝ φ w u) =
        a * fderiv ℝ f w (Complex.I * u) := fun {w u} _ hu hu0 => by
    obtain ⟨a, b, ha, hX⟩ := Winding.exists_turn_of_det_pos (hdet w) hu0
      (X := fderiv ℝ φ' (φ w) (Complex.I * fderiv ℝ φ w u))
      (congrArg (fun L : ℂ →L[ℝ] ℂ => L (Complex.I * fderiv ℝ φ w u)) (hdcomp' w))
    refine ⟨a, ha, ?_⟩
    rw [fderiv_comp (φ w) (hf _) (hφd' _), ContinuousLinearMap.comp_apply, (hφ w).1, hX]
    rw [← Complex.real_smul, ← Complex.real_smul, map_add, map_smul, map_smul, hu]
    simp
  refine ⟨fun p hp => ?_, fun v hv => ?_, fun v hv => ?_⟩
  · have hc : q p ∈ K'.carrier ↔ q (Φ' p) ∈ K.carrier := by
      constructor
      · rintro ⟨v, hv, e⟩
        rw [← hmap.1] at hv
        obtain ⟨v', hv', rfl⟩ := hv
        refine ⟨v', hv', d.injective ?_⟩
        show d v'.proj = d (q (Φ' p))
        rw [hd _ (hΦV' hp), (hinv p).2]
        exact e
      · rintro ⟨v, hv, e⟩
        refine ⟨tangentMap (𝓡 3) (𝓡 3) d v, hmap.1 ▸ mem_image_of_mem _ hv, ?_⟩
        show d v.proj = q p
        rw [e, hd _ (hΦV' hp), (hinv p).2]
    rw [hc, h.mem_carrier _ (hΦV' hp)]
    constructor
    · rintro ⟨h2, h1⟩
      have e : p = (φ (Φ' p).1, 0) := by
        rw [← hplane, ← h2]
        exact (hinv p).2.symm
      rw [e]
      exact ⟨rfl, by simp [(hφ _).1, h1]⟩
    · rintro ⟨h2, h1⟩
      have e : Φ' p = (φ' p.1, 0) := by rw [← hplane', ← h2]
      rw [e]
      exact ⟨rfl, h1⟩
  · constructor
    · intro hv'
      rw [← hmap.1] at hv'
      obtain ⟨v', hv', rfl⟩ := hv'
      obtain ⟨w, u, hw, hw0, hu, hl, rfl⟩ := (h.mem_tangents v' (hback hv)).1 hv'
      have hu0 : u ≠ 0 := fun e => by simp [e] at hl
      obtain ⟨a, ha, hda⟩ := hside hw0 hu hu0
      refine ⟨φ w, fderiv ℝ φ w u, ?_, ?_, ?_, ?_, ?_⟩
      · rw [← hplane]; exact hΦV hw
      · simp [(hφ w).1, hw0]
      · rw [fderiv_comp (φ w) (hf _) (hφd' _), ContinuousLinearMap.comp_apply, (hφ w).1,
          show fderiv ℝ φ' (φ w) (fderiv ℝ φ w u) = u from congrArg (fun L => L u) (hdcomp w), hu]
      · rw [hda]; positivity
      · rw [hmove _ hw, hplaned, hplane]
    · rintro ⟨w', u', hw', hw0', hu', hl', rfl⟩
      obtain ⟨w, rfl⟩ : ∃ w, φ w = w' := ⟨φ' w', (hφ w').2⟩
      have hw : ((w, 0) : Slice) ∈ V := by
        have := hΦV' hw'
        rwa [hplane', (hφ w).1] at this
      obtain ⟨u, rfl⟩ : ∃ u, fderiv ℝ φ w u = u' :=
        ⟨_, congrArg (fun L : ℂ →L[ℝ] ℂ => L u') (hdcomp' w)⟩
      have hw0 : f w = 0 := by simpa [(hφ w).1] using hw0'
      rw [fderiv_comp (φ w) (hf _) (hφd' _), ContinuousLinearMap.comp_apply, (hφ w).1,
        show fderiv ℝ φ' (φ w) (fderiv ℝ φ w u) = u from congrArg (fun L => L u) (hdcomp w)] at hu'
      have hu0 : u ≠ 0 := fun e => by simp [e] at hl'
      obtain ⟨a, ha, hda⟩ := hside hw0 hu' hu0
      rw [hda] at hl'
      rw [← hmap.1]
      refine ⟨_, (h.mem_tangents (tangentMap 𝓘(ℝ, Slice) (𝓡 3) q
        (⟨(w, (0 : ℝ)), (u, (0 : ℝ))⟩ : TangentBundle 𝓘(ℝ, Slice) Slice)) ⟨_, hw, rfl⟩).2
          ⟨w, u, hw, hw0, hu', pos_of_mul_pos_right hl' ha.le, rfl⟩, ?_⟩
      rw [hmove _ hw, hplaned, hplane]
  · constructor
    · intro hv'
      rw [← hmap.2] at hv'
      obtain ⟨v', hv', rfl⟩ := hv'
      obtain ⟨w, hw, hw0, rfl⟩ := (h.mem_framing v' (hback hv)).1 hv'
      refine ⟨φ w, ?_, by simp [(hφ w).1, hw0], ?_⟩
      · rw [← hplane]; exact hΦV hw
      · rw [hmove _ hw, hplaned, hplane, map_zero]
    · rintro ⟨w', hw', hw0', rfl⟩
      obtain ⟨w, rfl⟩ : ∃ w, φ w = w' := ⟨φ' w', (hφ w').2⟩
      have hw : ((w, 0) : Slice) ∈ V := by
        have := hΦV' hw'
        rwa [hplane', (hφ w).1] at this
      have hw0 : f w = 0 := by simpa [(hφ w).1] using hw0'
      rw [← hmap.2]
      refine ⟨_, (h.mem_framing (tangentMap 𝓘(ℝ, Slice) (𝓡 3) q
        (⟨(w, (0 : ℝ)), ((0 : ℂ), (1 : ℝ))⟩ : TangentBundle 𝓘(ℝ, Slice) Slice))
          ⟨_, hw, rfl⟩).2 ⟨w, hw, hw0, rfl⟩, ?_⟩
      rw [hmove _ hw, hplaned, hplane, map_zero]

end SphereLink

end Lasagna

end
