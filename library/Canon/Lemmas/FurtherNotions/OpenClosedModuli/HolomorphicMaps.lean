/-
Holomorphic functions as maps between open parts of the half-plane.
-/
import Canon.Lemmas.Manifold.BoundaryInverse
import Canon.Lemmas.StatementNotions.OpenModuli.OpenClosed.ThinAnnulus
import Canon.Lemmas.StatementNotions.OpenModuli.TurnAnnulus

/-!
# Holomorphic functions as maps between open parts of the half-plane

The collars of closed boundaries are round annuli about the point `9 i` of the half-plane.  Points
of the half-plane are therefore described by the complex numbers that lead there from `9 i`, and an
injective holomorphic function without critical points is an embedding of Riemann surfaces.

## Main definitions

* `FurtherNotions.OpenClosedModuli.centred`: the position of a point relative to `9 i`.

## Main results

* `FurtherNotions.OpenClosedModuli.isEmbeddingFamily_of_analyticAt`
* `FurtherNotions.OpenClosedModuli.isCollar_of_analyticAt`
* `FurtherNotions.OpenClosedModuli.isEmbedding_of_isEmpty`
-/

open Set Filter Topology TopologicalSpace Manifold Function StatementNotions.OpenModuli
open StatementNotions.OpenModuli.ThinAnnulus (fullAnnulus isEmpty_boundary)
open scoped Manifold ContDiff

universe u

noncomputable section

namespace FurtherNotions.OpenClosedModuli

/-- The position of a point of the half-plane relative to `9 i`, as a complex number. -/
def centred (x : EuclideanHalfSpace 2) : ℂ := toComplex x.1 - 9 * Complex.I

/-- The point of the half-plane with a given position relative to `9 i`. -/
def ofCentred (w : ℂ) : EuclideanHalfSpace 2 :=
  (𝓡∂ 2).symm (toComplex.symm (w + 9 * Complex.I))

theorem centred_injective : Injective centred := fun _ _ h =>
  Subtype.ext (toComplex.injective (sub_left_injective h))

theorem continuous_centred : Continuous centred := by
  unfold centred
  fun_prop

theorem norm_centred (x : EuclideanHalfSpace 2) : ‖centred x‖ = ‖x.1 - !₂[9, 0]‖ := by
  have h : toComplex !₂[9, 0] = 9 * Complex.I := by
    apply Complex.ext <;> simp [toComplex_apply]
  rw [centred, ← h, ← map_sub, norm_toComplex]

theorem continuous_ofCentred : Continuous ofCentred :=
  (𝓡∂ 2).continuous_symm.comp (by fun_prop)

theorem centred_ofCentred {w : ℂ} (hw : ‖w‖ ≤ 9) : centred (ofCentred w) = w := by
  have h : 0 ≤ (w + 9 * Complex.I).im := by
    have h1 := (abs_le.1 ((Complex.abs_im_le_norm w).trans hw)).1
    have h2 : (w + 9 * Complex.I).im = w.im + 9 := by simp
    linarith
  rw [centred, ofCentred, HalfSpace.val_symm h, ContinuousLinearEquiv.apply_symm_apply,
    add_sub_cancel_right]

theorem ofCentred_centred (x : EuclideanHalfSpace 2) : ofCentred (centred x) = x := by
  rw [ofCentred, centred, sub_add_cancel, ContinuousLinearEquiv.symm_apply_apply]
  exact (𝓡∂ 2).left_inv x

theorem one_lt_norm_centred (z : fullAnnulus) : 1 < ‖centred z.1‖ := by
  rw [norm_centred]
  exact z.2.1

theorem norm_centred_lt (z : fullAnnulus) : ‖centred z.1‖ < 8 := by
  rw [norm_centred]
  exact z.2.2

theorem exists_centred_eq {w : ℂ} (h1 : 1 < ‖w‖) (h8 : ‖w‖ < 8) :
    ∃ z : fullAnnulus, centred z.1 = w := by
  have hc : centred (ofCentred w) = w := centred_ofCentred (h8.le.trans (by norm_num))
  rw [← hc, norm_centred] at h1 h8
  exact ⟨⟨ofCentred w, h1, h8⟩, hc⟩

section Maps

variable {U V : Opens (EuclideanHalfSpace 2)} {f : U → V} {G : ℂ → ℂ}

/-- An injective holomorphic function without critical points as an embedding. -/
theorem isEmbeddingFamily_of_analyticAt (hU : IsEmpty ((𝓡∂ 2).boundary U))
    (hf : ∀ z, centred (f z).1 = G (centred z.1)) (hG : ∀ z : U, AnalyticAt ℂ G (centred z.1))
    (h0 : ∀ z : U, deriv G (centred z.1) ≠ 0) (hi : Injective f) (n : ℕ) :
    IsEmbeddingFamily (n := n) (fun _ => f) ∧ ∀ z (v : Plane),
      mfderiv (𝓡∂ 2) (𝓡∂ 2) f z (planeI v) = planeI (mfderiv (𝓡∂ 2) (𝓡∂ 2) f z v) := by
  let F (v : ℂ) : ℂ := G (v - 9 * Complex.I) + 9 * Complex.I
  have hF (z : U) : HasDerivAt F (deriv G (centred z.1)) (toComplex z.1.1) := by
    have h := (hG z).differentiableAt.hasDerivAt.comp (toComplex z.1.1)
      ((hasDerivAt_id _).sub_const (9 * Complex.I))
    rw [mul_one] at h
    exact h.add_const _
  have hs (z : U) : ContDiffAt ℝ ∞ F (toComplex z.1.1) := by
    have h : ContDiffAt ℝ ∞ G (centred z.1) := (hG z).contDiffAt.restrict_scalars ℝ
    exact (h.comp (toComplex z.1.1) (contDiffAt_id.sub contDiffAt_const)).add contDiffAt_const
  have hf (z : U) : toComplex (f z).1.1 = F (toComplex z.1.1) := eq_add_of_sub_eq (hf z)
  let m (y : EuclideanHalfSpace 2) : EuclideanHalfSpace 2 :=
    (𝓡∂ 2).symm (toComplex.symm (F (toComplex y.1)))
  have hm (z : U) : m z.1 = (f z).1 := by
    rw [show m z.1 = (𝓡∂ 2).symm (toComplex.symm (F (toComplex z.1.1))) from rfl, ← hf,
      ContinuousLinearEquiv.symm_apply_apply]
    exact (𝓡∂ 2).left_inv (f z).1
  have hmd (z : U) : HasMFDerivAt (𝓡∂ 2) (𝓡∂ 2) m z.1 ((toComplex.symm : ℂ →L[ℝ] Plane) ∘L
      (deriv G (centred z.1) • ContinuousLinearMap.id ℝ ℂ) ∘L (toComplex : Plane →L[ℝ] ℂ)) :=
    hasMFDerivAt_of_hasDerivAt (F := F) (hF z) <| by
      filter_upwards [U.isOpen.mem_nhds z.2] with y hy
      rw [hm ⟨y, hy⟩, hf]
  have hsm : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ fun z : U => m z.1 := by
    refine HalfSpace.contMDiff_symm_comp (p := fun z : U =>
      toComplex.symm (F (toComplex z.1.1))) (fun z => ?_) fun z => ?_
    · have h : ContDiffAt ℝ ∞ (fun v : Plane => toComplex.symm (F (toComplex v))) z.1.1 :=
        toComplex.symm.contDiff.contDiffAt.comp z.1.1
          ((hs z).comp z.1.1 toComplex.contDiff.contDiffAt)
      exact ContMDiffAt.comp (g := fun v : Plane => toComplex.symm (F (toComplex v)))
        (f := fun z : U => (𝓡∂ 2) z.1) z h.contMDiffAt
        (((𝓡∂ 2).contMDiff.comp contMDiff_subtype_val) z)
    · rw [← hf, ContinuousLinearEquiv.symm_apply_apply]
      exact (f z).1.2
  have hlm : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ fun z : U => m z.1 := fun z => by
    refine isLocalDiffeomorphAt_of_bijective_mfderiv_of_boundary hsm ?_
      (Eventually.of_forall fun y hy => hU.elim ⟨y, hy⟩)
    have hv := ((contMDiff_subtype_val (I := 𝓡∂ 2) (U := U) (n := 1)).mdifferentiable
      one_ne_zero z).hasMFDerivAt
    rw [mfderiv_opens_subtype_val] at hv
    have h' : HasMFDerivAt (𝓡∂ 2) (𝓡∂ 2) (fun z : U => m z.1) z _ := (hmd z).comp z hv
    rw [h'.mfderiv]
    exact toComplex.symm.bijective.comp ((Equiv.mulLeft₀ _ (h0 z)).bijective.comp
      toComplex.bijective)
  have hl : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ f :=
    (funext fun z => Subtype.ext (hm z) : (fun z => ⟨m z.1, hm z ▸ (f z).2⟩) = f) ▸
      isLocalDiffeomorph_codRestrict_opens hlm V fun z => hm z ▸ (f z).2
  refine ⟨isEmbeddingFamily_const hl hi n, fun z v => ?_⟩
  have h := mfderiv_timesI_of_hasMFDerivAt (hl.mdifferentiable (by simp) z)
    (fun y => (hm y).symm) (hmd z) v
  rwa [← planeI_eq_timesI] at h

/-- An injective holomorphic function without critical points as a collar. -/
theorem isCollar_of_analyticAt {f : fullAnnulus → V}
    (hf : ∀ z, centred (f z).1 = G (centred z.1))
    (hG : ∀ z : fullAnnulus, AnalyticAt ℂ G (centred z.1))
    (h0 : ∀ z : fullAnnulus, deriv G (centred z.1) ≠ 0) (hi : Injective f) (n : ℕ)
    (E : Set fullAnnulus) : IsCollar (n := n)
      (fun _ (x : V) => (planeI : TangentSpace (𝓡∂ 2) x →L[ℝ] _)) (fun _ => f) E :=
  have h := isEmbeddingFamily_of_analyticAt isEmpty_boundary hf hG h0 hi n
  ⟨h.1, fun _ => h.2, fun _ _ _ _ => rfl⟩

end Maps

/-- An embedding of Riemann surfaces without free boundaries. -/
theorem isEmbedding_of_isEmpty {L : Type u} {α β α' β' : OpenClosedBoundary L} {n : ℕ}
    {X : OpenClosedFamily α β n} {Y : OpenClosedFamily α' β' n} {f : X.carrier → Y.carrier}
    (hf : IsEmbeddingFamily (n := n) fun _ => f) (hX : IsEmpty ((𝓡∂ 2).boundary X.carrier))
    (h : ∀ b x v, mfderiv (𝓡∂ 2) (𝓡∂ 2) f x (X.J b x v) =
      Y.J b (f x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) f x v)) : OpenClosedFamily.IsEmbedding X Y fun _ => f :=
  ⟨⟨hf, fun b x v => ⟨0, 1, one_pos, by rw [zero_smul, one_smul, zero_add, h]⟩,
    fun _ x => hX.elim x⟩, h⟩

end FurtherNotions.OpenClosedModuli

end
