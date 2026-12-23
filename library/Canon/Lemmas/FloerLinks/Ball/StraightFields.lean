/-
Vectors along a cone that are kept by the radial maps of flat profiles.
-/
import Canon.Lemmas.FloerLinks.Ball.FlatProfile
import Mathlib.Geometry.Manifold.MFDeriv.Tangent

/-!
# Straight vectors near the unit sphere

A set of tangent vectors of an inner product space is *straight* in a shell around the unit sphere
if there its vectors are tangent to the spheres around the origin and it is kept by scaling.  The
radial map of a flat profile keeps such a set, because it scales the vectors that are orthogonal to
the ray.

## Main definitions and results

* `FloerLinks.LinkedBall.IsStraight`: straight sets of vectors.
* `FloerLinks.LinkedBall.IsStraight.tangentMap_radial_mem`: radial maps keep them.
-/

open Set Filter Function Manifold
open scoped ContDiff Topology RealInnerProductSpace Manifold

noncomputable section

namespace FloerLinks.LinkedBall

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- In the shell of width `a` around the unit sphere the vectors of `M` are tangent to the spheres
around the origin, and `M` is kept by scaling. -/
def IsStraight (M : Set (TangentBundle 𝓘(ℝ, E) E)) (a : ℝ) : Prop :=
  ∀ v ∈ M, |‖v.proj‖ - 1| < a → ⟪v.proj, (v.2 : E)⟫ = 0 ∧
    ∀ r : ℝ, 0 < r → |r * ‖v.proj‖ - 1| < a →
      (⟨r • v.proj, r • (v.2 : E)⟩ : TangentBundle 𝓘(ℝ, E) E) ∈ M

/-- A straight set is straight in a smaller shell. -/
theorem IsStraight.mono {M : Set (TangentBundle 𝓘(ℝ, E) E)} {a b : ℝ} (hM : IsStraight M a)
    (hba : b ≤ a) : IsStraight M b := fun v hv hx =>
  ⟨(hM v hv (hx.trans_le hba)).1, fun r hr hr1 =>
    (hM v hv (hx.trans_le hba)).2 r hr (hr1.trans_le hba)⟩

namespace Flatten

/-- The radial map of a function scales the vectors that are orthogonal to the ray. -/
theorem fderiv_radial {θ : ℝ → ℝ} {x v : E} (hx : x ≠ 0) (h : DifferentiableAt ℝ θ (‖x‖ - 1))
    (hv : ⟪x, v⟫ = 0) : fderiv ℝ (radial θ) x v = ((1 + θ (‖x‖ - 1)) * ‖x‖⁻¹) • v := by
  have hn : DifferentiableAt ℝ (fun y : E => ‖y‖) x :=
    (contDiffAt_norm ℝ hx (n := 1)).differentiableAt one_ne_zero
  have hnv : fderiv ℝ (fun y : E => ‖y‖) x v = 0 := by
    have h1 := DFunLike.congr_fun ((hn.hasFDerivAt.pow 2).unique
      (hasStrictFDerivAt_norm_sq (F := E) x).hasFDerivAt) v
    simpa [hv, norm_ne_zero_iff.2 hx] using h1
  have hg : DifferentiableAt ℝ (fun r : ℝ => (1 + θ (r - 1)) * r⁻¹) ‖x‖ :=
    ((h.comp ‖x‖ (differentiableAt_id.sub_const 1)).const_add 1).mul
      (differentiableAt_inv (norm_ne_zero_iff.2 hx))
  have key : HasFDerivAt (radial θ) _ x :=
    ((hg.hasFDerivAt.comp x hn.hasFDerivAt).smul (hasFDerivAt_id x)).congr_of_eventuallyEq
      (.of_forall fun y => smul_smul _ _ _)
  rw [key.fderiv]
  simp [hnv]

namespace IsProfile

variable {δ : ℝ} {θ θ' : ℝ → ℝ}

/-- The inverse of a profile keeps the inside of its width. -/
theorem abs_inv_lt (h : IsProfile δ θ θ') {r : ℝ} (hr : |r| < δ) : |θ' r| < δ := by
  by_contra hle
  rw [← h.right_inv r, h.eq_self _ (not_lt.1 hle)] at hr
  exact hle hr

/-- The radial map of a profile sends no other point to the unit sphere. -/
theorem norm_radial_eq_one_iff (h : IsProfile δ θ θ') (hδ : δ ≤ 1) {x : E} :
    ‖radial θ x‖ = 1 ↔ ‖x‖ = 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [radial]
  rw [norm_radial hx (h.neg_one_lt hδ (by linarith [norm_pos_iff.2 hx])), add_eq_left,
    ← h.map_zero, h.strictMono.injective.eq_iff, sub_eq_zero]

end IsProfile

end Flatten

open Flatten

/-- A map that moves the points of a shell along their rays keeps a straight set. -/
theorem IsStraight.tangentMap_radial_mem {M : Set (TangentBundle 𝓘(ℝ, E) E)} {a δ : ℝ}
    (hM : IsStraight M a) (ha : a ≤ 1) (hδa : δ < a) {θ : ℝ → ℝ} (hθ : ∀ r, δ ≤ |r| → θ r = r)
    (hθδ : ∀ r, |r| < δ → |θ r| < δ) {v : TangentBundle 𝓘(ℝ, E) E} (hv : v ∈ M)
    (hd : DifferentiableAt ℝ θ (‖v.proj‖ - 1)) :
    tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) (radial θ) v ∈ M := by
  obtain ⟨x, w⟩ := v
  change E at w
  have e : tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) (radial θ) ⟨x, w⟩ =
      ⟨radial θ x, fderiv ℝ (radial θ) x w⟩ := by
    rw [tangentMap, mfderiv_eq_fderiv]
    rfl
  rw [e]
  rcases lt_or_ge |‖x‖ - 1| a with hx | hx
  · have hx0 : x ≠ 0 := fun h => by
      rw [h, norm_zero, zero_sub, abs_neg, abs_one] at hx
      exact hx.not_ge ha
    obtain ⟨h1, h2⟩ := hM _ hv hx
    have hθa : |θ (‖x‖ - 1)| < a := by
      rcases lt_or_ge |‖x‖ - 1| δ with h | h
      · exact (hθδ _ h).trans hδa
      · rwa [hθ _ h]
    rw [fderiv_radial hx0 hd h1, show radial θ x = ((1 + θ (‖x‖ - 1)) * ‖x‖⁻¹) • x from
      smul_smul _ _ _]
    have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
    refine h2 _ (mul_pos (by linarith [(abs_lt.1 hθa).1]) (inv_pos.2 hn)) ?_
    show |(1 + θ (‖x‖ - 1)) * ‖x‖⁻¹ * ‖x‖ - 1| < a
    rwa [mul_assoc, inv_mul_cancel₀ hn.ne', mul_one, add_sub_cancel_left]
  · have hev : radial θ =ᶠ[𝓝 x] id := by
      filter_upwards [(isOpen_lt continuous_const
        (continuous_norm.sub continuous_const).abs).mem_nhds
        (show δ < |‖x‖ - 1| from hδa.trans_le hx)] with y hy
      exact radial_eq_self (hθ _ hy.le)
    rw [hev.fderiv_eq, hev.eq_of_nhds, fderiv_id]
    exact hv

/-- The map on tangent vectors depends on the map near the point alone. -/
theorem tangentMap_congr {f g : E → E} {v : TangentBundle 𝓘(ℝ, E) E} (h : f =ᶠ[𝓝 v.proj] g) :
    tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) f v = tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) g v :=
  Bundle.TotalSpace.ext h.eq_of_nhds
    (heq_of_eq (DFunLike.congr_fun (h.mfderiv_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E))) v.2))

/-- The map on tangent vectors of a composite. -/
theorem tangentMap_tangentMap {f g : E → E} {v : TangentBundle 𝓘(ℝ, E) E}
    (hg : DifferentiableAt ℝ g (f v.proj)) (hf : DifferentiableAt ℝ f v.proj) :
    tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) g (tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) f v) =
      tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) (fun x => g (f x)) v :=
  (tangentMap_comp_at _ hg.mdifferentiableAt hf.mdifferentiableAt).symm

/-- A map with a corner along the unit sphere carries the vectors of one union to those of another,
if its two parts carry the pieces. -/
theorem tangentMap_ite_mem {A B a b a' b' : E → E} (hA : Differentiable ℝ A)
    (hB : Differentiable ℝ B) (ha : Differentiable ℝ a) (hb : Differentiable ℝ b)
    (haa : ∀ x, A (a x) = a' x) (hbb : ∀ x, B (b x) = b' x) {Ng Nf : Set (TangentBundle 𝓘(ℝ, E) E)}
    (hg : ∀ v ∈ Ng, 1 ≤ ‖a v.proj‖) (hf : ∀ v ∈ Nf, ‖b v.proj‖ ≤ 1) {v : TangentBundle 𝓘(ℝ, E) E}
    (hv : v ∈ tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) a '' Ng ∪ tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) b '' Nf)
    (hv1 : ‖v.proj‖ ≠ 1) :
    DifferentiableAt ℝ (fun y => if ‖y‖ ≤ 1 then B y else A y) v.proj ∧
    tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) (fun y => if ‖y‖ ≤ 1 then B y else A y) v ∈
      tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) a' '' Ng ∪ tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) b' '' Nf := by
  obtain rfl : (fun x => A (a x)) = a' := funext haa
  obtain rfl : (fun x => B (b x)) = b' := funext hbb
  obtain ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩ := hv
  · have h : (fun y => if ‖y‖ ≤ 1 then B y else A y) =ᶠ[𝓝 (a w.proj)] A := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
        (show 1 < ‖a w.proj‖ from (hg w hw).lt_of_ne' hv1)] with z hz
      exact if_neg (not_le.2 hz)
    exact ⟨(hA _).congr_of_eventuallyEq h, Or.inl ⟨w, hw,
      ((tangentMap_congr h).trans (tangentMap_tangentMap (hA _) (ha _))).symm⟩⟩
  · have h : (fun y => if ‖y‖ ≤ 1 then B y else A y) =ᶠ[𝓝 (b w.proj)] B := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
        (show ‖b w.proj‖ < 1 from (hf w hw).lt_of_ne hv1)] with z hz
      exact if_pos (le_of_lt hz)
    exact ⟨(hB _).congr_of_eventuallyEq h, Or.inr ⟨w, hw,
      ((tangentMap_congr h).trans (tangentMap_tangentMap (hB _) (hb _))).symm⟩⟩

/-- The conjugate of a map by the radial map of a profile carries one straight set to another if the
map does, off the sphere. -/
theorem IsStraight.tangentMap_conj_mem {M M' : Set (TangentBundle 𝓘(ℝ, E) E)} {a δ : ℝ}
    (hM : IsStraight M a) (hM' : IsStraight M' a) (ha : a ≤ 1) (hδa : δ < a) {θ θ' : ℝ → ℝ}
    (hθ : IsProfile δ θ θ') {G : E → E}
    (hG : ∀ v ∈ M, ‖v.proj‖ ≠ 1 → DifferentiableAt ℝ G v.proj ∧ ‖G v.proj‖ ≠ 1 ∧
      tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) G v ∈ M') {v : TangentBundle 𝓘(ℝ, E) E} (hv : v ∈ M)
    (hv1 : ‖v.proj‖ ≠ 1) :
    tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) (fun x => radial θ' (G (radial θ x))) v ∈ M' := by
  have hδ1 : δ < 1 := hδa.trans_le ha
  have hr : DifferentiableAt ℝ (radial θ) v.proj :=
    (hθ.contDiff_radial hδ1).differentiable (by simp) _
  obtain ⟨hd, hn, hGv⟩ := hG _ (hM.tangentMap_radial_mem ha hδa hθ.eq_self
    (fun r hr => hθ.abs_lt ((abs_nonneg r).trans_lt hr) hr) hv
    (hθ.contDiff.differentiable (by simp) _)) ((hθ.norm_radial_eq_one_iff hδ1.le).not.2 hv1)
  change DifferentiableAt ℝ G (radial θ v.proj) at hd
  have h := hM'.tangentMap_radial_mem ha hδa (θ := θ') (fun r hr => hθ.inv_eq_self hr)
    (fun r hr => hθ.abs_inv_lt hr) hGv
    ((hθ.contDiffAt_inv _ (sub_ne_zero.2 hn)).differentiableAt (by simp))
  rwa [tangentMap_tangentMap hd hr, tangentMap_tangentMap (f := fun x => G (radial θ x))
    ((hθ.contDiffAt_radial_inv hδ1 hn).differentiableAt (by simp)) (hd.comp _ hr)] at h

end FloerLinks.LinkedBall

end
