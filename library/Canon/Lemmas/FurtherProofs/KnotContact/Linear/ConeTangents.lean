/-
Tangent vectors of the cones over a knot and a point, and cobordisms.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.CobordismCone
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.FrameAlgebra

/-!
# Tangent vectors of cones

The global frame spans the tangent spaces of the cone over a knot and a point.  The cotangent lift
of the diffeomorphism of a cobordism carries the cones to each other, so it carries the tangent
spaces to each other.

## Main results

* `KnotContact.LinkField.mem_range_frame_iff`: the tangent vectors of the conormal cone.
* `KnotContact.Cobordism.inverse_frame_mem`: tangent spaces of the upper cone, carried back.
-/

open Set
open scoped RealInnerProductSpace ContDiff Manifold

noncomputable section

namespace KnotContact

/-- Frames of three-dimensional spaces, one of which contains the other. -/
theorem range_eq_of_forall_mem {f g : (Fin 3 → ℝ) →L[ℝ] Phase} (hf : Function.Injective f)
    (hg : Function.Injective g) (h : ∀ e, f e ∈ range g) : range f = range g := by
  have h1 : LinearMap.range f.toLinearMap = LinearMap.range g.toLinearMap := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨e, rfl⟩
      exact h e
    · rw [LinearMap.finrank_range_of_inj hf, LinearMap.finrank_range_of_inj hg]
  exact congrArg SetLike.coe h1

section Lift

variable (φ : Space ≃ₘ⟮𝓘(ℝ, Space), 𝓘(ℝ, Space)⟯ Space) (x : Phase)

/-- The cotangent lift covers the diffeomorphism. -/
theorem fderiv_cotangentLift_fst (v : Phase) :
    (fderiv ℝ (cotangentLift φ) x v).1 = fderiv ℝ φ x.1 v.1 := by
  have h2 : HasFDerivAt (fun y => (cotangentLift φ y).1)
      ((ContinuousLinearMap.fst ℝ Space Space).comp (fderiv ℝ (cotangentLift φ) x)) x :=
    ((contDiff_cotangentLift φ).differentiable (by simp) x).hasFDerivAt.fst
  have h3 : HasFDerivAt (fun y : Phase => φ y.1)
      ((fderiv ℝ φ x.1).comp (ContinuousLinearMap.fst ℝ Space Space)) x :=
    ((contDiff_diffeomorph φ).differentiable (by simp) x.1).hasFDerivAt.comp x hasFDerivAt_fst
  exact DFunLike.congr_fun (h2.unique h3) v

/-- The cotangent lift is linear on covectors. -/
theorem fderiv_cotangentLift_adjoint (w : Space) : fderiv ℝ (cotangentLift φ) x
    (0, ContinuousLinearMap.adjoint (fderiv ℝ φ x.1) w) = (0, w) := by
  refine Prod.ext ?_ (ext_inner_right ℝ fun u => ?_)
  · rw [fderiv_cotangentLift_fst, map_zero]
  · obtain ⟨v, rfl⟩ := (isInvertible_fderiv φ x.1).bijective.surjective u
    have h := liouvillePairing_fderiv_cotangentLift φ x
      (0, ContinuousLinearMap.adjoint (fderiv ℝ φ x.1) w) (v, 0)
    simp only [liouvillePairing, fderiv_cotangentLift_fst, map_zero, inner_zero_right, sub_zero,
      ContinuousLinearMap.adjoint_inner_left] at h
    exact h

end Lift

namespace LinkField

variable {K : SpaceKnot} {p : Space} (V : LinkField K p) {x v : Phase}

include V in
/-- The point is not on the knot. -/
theorem knot_ne (s : ℝ) : K 0 s ≠ p := fun h => by
  have h1 := V.tangent_knot s
  rw [h, V.tangent_point] at h1
  exact smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 (K.deriv_ne_zero 0 s)))
    (K.deriv_ne_zero 0 s) h1.symm

theorem direction_eq_zero (hx : x.1 = p) : V.direction x = 0 := by
  simp [direction, hx, V.tangent_point]

/-- The tangent vectors of the cone over the point are vertical. -/
theorem mem_range_frame_iff_of_fibreCone (hx : x ∈ fibreCone p) :
    v ∈ range (V.frame x) ↔ v.1 = 0 := by
  have h := V.direction_eq_zero hx.1
  constructor
  · rintro ⟨e, rfl⟩
    rw [frame_apply, h, smul_zero]
  · intro hv
    refine ⟨fun i => ‖x.2‖⁻¹ * v.2 i, ?_⟩
    rw [frame_apply, h]
    refine Prod.ext (by simp [hv]) ?_
    ext i
    simp [toSpace_apply, norm_ne_zero_iff.2 hx.2]

/-- The direction of the frame on the conormal cone. -/
theorem direction_eq {s : ℝ} (hs : K 0 s = x.1) (h : ⟪x.2, deriv (K 0) s⟫ = 0) :
    V.direction x = ‖deriv (K 0) s‖⁻¹ • deriv (K 0) s := by
  rw [direction, ← hs, V.tangent_knot, real_inner_smul_right, h]
  simp

/-- **Tangent vectors of the conormal cone.** -/
theorem mem_range_frame_iff {s : ℝ} (hx : x.2 ≠ 0) (hs : K 0 s = x.1)
    (h : ⟪x.2, deriv (K 0) s⟫ = 0) : v ∈ range (V.frame x) ↔ ∃ a : ℝ, v.1 = a • deriv (K 0) s ∧
      ⟪v.2, deriv (K 0) s⟫ + a * ⟪x.2, deriv (deriv (K 0)) s⟫ = 0 := by
  have hn : ‖deriv (K 0) s‖ ≠ 0 := norm_ne_zero_iff.2 (K.deriv_ne_zero 0 s)
  have hy := norm_ne_zero_iff.2 hx
  have hd := V.direction_eq hs h
  have hb : ⟪x.2, V.bend x.1⟫ = (‖deriv (K 0) s‖ ^ 2)⁻¹ * ⟪x.2, deriv (deriv (K 0)) s⟫ := by
    rw [← hs, V.bend_knot, real_inner_smul_right]
  have hK : deriv (K 0) s = ‖deriv (K 0) s‖ • V.direction x := by rw [hd, smul_inv_smul₀ hn]
  have ht : ⟪V.direction x, V.direction x⟫ = 1 := by
    rw [hd, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  generalize ‖deriv (K 0) s‖ = κ at hn hb hK
  rw [hK]
  constructor
  · rintro ⟨e, rfl⟩
    refine ⟨⟪V.direction x, toSpace e⟫ * κ⁻¹, ?_, ?_⟩
    · rw [smul_smul, inv_mul_cancel_right₀ hn]
      rfl
    · rw [frame_apply, hb]
      simp only [inner_sub_left, real_inner_smul_left, real_inner_smul_right, ht,
        real_inner_comm (V.direction x) (toSpace e)]
      field_simp
      ring
  · rintro ⟨a, ha, h1⟩
    rw [real_inner_smul_right, real_inner_comm] at h1
    have h2 : ⟪V.direction x, v.2⟫ = -(κ⁻¹ * (a * ⟪x.2, deriv (deriv (K 0)) s⟫)) := by
      field_simp
      linarith
    let e : Space := ‖x.2‖⁻¹ • (v.2 + (a * κ) • (‖x.2‖ + ⟪x.2, V.bend x.1⟫) • V.direction x)
    have he : ⟪V.direction x, e⟫ = a * κ := by
      simp only [e, hb, inner_add_right, real_inner_smul_right, h2, ht]
      field_simp
      ring
    refine ⟨e.ofLp, ?_⟩
    rw [frame_apply, show toSpace e.ofLp = e from rfl, he]
    exact Prod.ext ((smul_smul a κ _).symm.trans ha.symm)
      (by rw [smul_inv_smul₀ hy, add_sub_cancel_right])

end LinkField

namespace Cobordism

variable {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space} {J₀ J₁ : Phase → Phase →L[ℝ] Phase}
  (C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁) (V₀ : LinkField K₀ p₀) (V₁ : LinkField K₁ p₁) {x v : Phase}

/-- The diffeomorphism carries the velocity of the lower knot to that of the upper one. -/
theorem deriv_knot (s : ℝ) : deriv (K₁ 0) s = fderiv ℝ C.map (K₀ 0 s) (deriv (K₀ 0) s) := by
  rw [show K₁ 0 = C.map ∘ K₀ 0 from funext fun s => (C.map_knot s).symm]
  exact (((contDiff_diffeomorph C.map).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
    (((K₀.contDiff 0).differentiable (by simp)) s).hasDerivAt).deriv

/-- The lift carries tangent vectors of the lower cone to those of the upper one. -/
theorem fderiv_mem_range_frame (hx : x ∈ conormalCone K₀ ∪ fibreCone p₀)
    (hv : v ∈ range (V₀.frame x)) :
    fderiv ℝ (cotangentLift C.map) x v ∈ range (V₁.frame (cotangentLift C.map x)) := by
  rcases hx with hx | hx
  · obtain ⟨hy, s, hs, h⟩ := id hx
    have h1 := (Set.ext_iff.1 C.preimage_conormalCone x).2 hx
    obtain ⟨a, ha, h2⟩ := (V₀.mem_range_frame_iff hy hs h).1 hv
    have h3 : K₁ 0 s = (cotangentLift C.map x).1 := by
      rw [← C.map_knot, hs]
      rfl
    have h4 : ∀ (y : Phase) (t : ℝ), K₀ 0 t = y.1 →
        ⟪(cotangentLift C.map y).2, deriv (K₁ 0) t⟫ = ⟪y.2, deriv (K₀ 0) t⟫ := fun y t ht => by
      rw [C.deriv_knot, ht, inner_cotangentLift_fderiv]
    refine (V₁.mem_range_frame_iff h1.1 h3 (by rw [h4 x s hs, h])).2 ⟨a, ?_, ?_⟩
    · rw [fderiv_cotangentLift_fst, ha, map_smul, C.deriv_knot, hs]
    · have hl : HasDerivAt (fun r : ℝ => s + r * a) a 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const a).const_add s
      have hk : ∀ {K : SpaceKnot}, HasDerivAt (fun r : ℝ => deriv (K 0) (s + r * a))
          (a • deriv (deriv (K 0)) s) 0 := fun {K} => by
        have h5 := ((contDiff_infty_iff_deriv.1 (K.contDiff 0)).2.differentiable (by simp)
          (s + 0 * a)).hasDerivAt.scomp 0 hl
        rwa [zero_mul, add_zero] at h5
      have hγ : HasDerivAt (fun r : ℝ => (K₀ 0 (s + r * a), x.2 + r • v.2)) v 0 := by
        have h5 := (((K₀.contDiff 0).differentiable (by simp) (s + 0 * a)).hasDerivAt.scomp 0 hl)
        have h6 := ((hasDerivAt_id (0 : ℝ)).smul_const v.2).const_add x.2
        have h7 := h5.prodMk h6
        rwa [zero_mul, add_zero, one_smul, ← ha] at h7
      have h0 : x = (K₀ 0 (s + 0 * a), x.2 + (0 : ℝ) • v.2) :=
        Prod.ext (by rw [zero_mul, add_zero, hs]) (by rw [zero_smul, add_zero])
      have hsnd {f : ℝ → Phase} {f' : Phase} (h : HasDerivAt f f' 0) :
          HasDerivAt (fun r => (f r).2) f'.2 0 :=
        (hasFDerivAt_snd (𝕜 := ℝ) (E := Space) (F := Space)).comp_hasDerivAt 0 h
      have h5 := (hsnd (((contDiff_cotangentLift C.map).differentiable (by simp)
        x).hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ h0)).inner ℝ (hk (K := K₁))
      have h6 := ((hsnd hγ).inner ℝ (hk (K := K₀))).congr_of_eventuallyEq
        (.of_forall fun r => h4 _ _ rfl)
      have h7 := h5.unique h6
      simp only [zero_mul, add_zero, zero_smul, real_inner_smul_right] at h7
      rw [Function.comp_apply, ← h0] at h7
      linarith
  · have h1 := (Set.ext_iff.1 C.preimage_fibreCone x).2 hx
    rw [V₀.mem_range_frame_iff_of_fibreCone hx] at hv
    rw [V₁.mem_range_frame_iff_of_fibreCone h1, fderiv_cotangentLift_fst, hv, map_zero]

/-- The tangent spaces of the upper cone, carried back. -/
theorem inverse_frame_mem (hx : x ∈ conormalCone K₀ ∪ fibreCone p₀) (e : Fin 3 → ℝ) :
    (fderiv ℝ (cotangentLift C.map) x).inverse (V₁.frame (cotangentLift C.map x) e) ∈
      range (V₀.frame x) := by
  have hx2 : x.2 ≠ 0 := hx.elim (fun h => h.1) fun h => h.2
  have hL := isInvertible_fderiv_cotangentLift C.map x
  obtain ⟨e', he⟩ := (range_eq_of_forall_mem
    (f := (fderiv ℝ (cotangentLift C.map) x).comp (V₀.frame x))
    (hL.bijective.injective.comp (V₀.injective_frame hx2))
    (V₁.injective_frame (cotangentLift_snd_ne_zero C.map hx2)) fun e' =>
      C.fderiv_mem_range_frame V₀ V₁ hx ⟨e', rfl⟩).ge ⟨e, rfl⟩
  exact ⟨e', (hL.inverse_apply_eq.2 he.symm).symm⟩

end Cobordism

end KnotContact

end
