/-
The tangent lines at the marks, as bundles over the moduli spaces of stable curves.
-/
import Canon.Lemmas.GromovWitten.Tangent.MarkConvergence
import Canon.Lemmas.StableMappingClass.Recon.Framed.Basic
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# The tangent lines at the marks

The tangent lines of the stable curves at the mark `i` form a curve bundle: over a model family the
coordinate of the disc round the mark gives a frame.

## Main definitions

* `GromovWitten.tangentBundle`: the tangent lines at a mark.

## Main results

* `GromovWitten.markFrame_markDeriv`: isomorphisms act by the derivative at the mark.
-/

open Set Metric Filter Topology StableMappingClass.Moduli StableMappingClass.Recon
open scoped Manifold ContDiff

noncomputable section

namespace GromovWitten

variable {g n : ℕ} {C C' : StableNodalCurve g n} {F : CoverDiscs C} {F' : CoverDiscs C'}
  {hN : ∃ f P r, F.Normalises f P r} {hN' : ∃ f P r, F'.Normalises f P r}

/-- The differential of a composite at a point. -/
theorem curveDeriv_comp_at {X Y Z : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [TopologicalSpace Z] [ChartedSpace ℂ Z]
    {f : X → Y} {f' : Y → Z} {x : X} (hf' : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f' (f x))
    (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x) (v : ℂ) :
    curveDeriv (f' ∘ f) x v = curveDeriv f' (f x) (curveDeriv f x v) :=
  DFunLike.congr_fun (mfderiv_comp x hf' hf) v

/-- The derivative of an isomorphism at a mark. -/
def markDeriv (i : Fin n) (e : RiemannSurface.Biholomorph C.carrier C'.carrier) :
    ℂ ≃ₗ[ℂ] ℂ :=
  .ofInjectiveEndo (curveDeriv e.toEquiv (C.mark i) : ℂ →ₗ[ℂ] ℂ) <|
    (injective_iff_map_eq_zero _).2 fun _ h => by_contra fun hv =>
      curveDeriv_biholomorph_ne_zero e _ hv h

/-- The coordinate of the disc round a mark undoes its derivative. -/
theorem curveDeriv_familyCoord (hN : ∃ f P r, F.Normalises f P r) (i : Fin n)
    (a : Fin F.paramDim → ℂ) (v : ℂ) : curveDeriv (familyCoord F hN i a) (familyPatch F hN i a 0)
      (curveDeriv (familyPatch F hN i a) 0 v) = v := by
  have h0 : ‖(0 : ℂ)‖ < 1 := by simp
  rw [← curveDeriv_comp_at (mdifferentiableAt_familyCoord h0) (mdifferentiableAt_familyPatch h0)]
  have h : familyCoord F hN i a ∘ familyPatch F hN i a =ᶠ[𝓝 0] id := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
    exact familyCoord_familyPatch (mem_ball_zero_iff.1 hz)
  rw [curveDeriv, h.mfderiv_eq]
  exact DFunLike.congr_fun (curveDeriv_id 0) v

/-- The frame of the tangent line at a mark given by the coordinate of the disc round it. -/
def markFrame (F : CoverDiscs C) (hN : ∃ f P r, F.Normalises f P r) (i : Fin n)
    (a : Fin F.paramDim → ℂ) : ℂ ≃ₗ[ℂ] ℂ :=
  (LinearEquiv.ofInjectiveEndo (curveDeriv (familyPatch F hN i a) 0 : ℂ →ₗ[ℂ] ℂ) <|
    Function.LeftInverse.injective (curveDeriv_familyCoord hN i a)).symm

/-- **Isomorphisms act on the tangent lines** by the derivative of the map read in the discs. -/
theorem markFrame_markDeriv (i : Fin n) {a : Fin F.paramDim → ℂ} {a' : Fin F'.paramDim → ℂ}
    {e : RiemannSurface.Biholomorph (F.curveFamily hN a).carrier (F'.curveFamily hN' a').carrier}
    (he : IsNodalIso _ _ e) (v : ℂ) :
    markFrame F' hN' i a' (markDeriv i e ((markFrame F hN i a).symm v)) =
      deriv (familyMap i a a' e.toEquiv) 0 * v := by
  have h0 : ‖(0 : ℂ)‖ < 1 := by simp
  have hed : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e.toEquiv := e.mdifferentiable_toFun
  have hem : e.toEquiv (familyPatch F hN i a 0) = familyPatch F' hN' i a' 0 := by
    rw [familyPatch_zero, familyPatch_zero, he.2]
  set u := markFrame F' hN' i a' (markDeriv i e ((markFrame F hN i a).symm v)) with hu
  have h₁ : curveDeriv (familyPatch F' hN' i a') 0 u =
      curveDeriv e.toEquiv (familyPatch F hN i a 0) (curveDeriv (familyPatch F hN i a) 0 v) := by
    rw [familyPatch_zero]
    exact (markFrame F' hN' i a').symm_apply_apply _
  have hp := mdifferentiableAt_familyPatch (F := F) (hN := hN) (i := i) (a := a) h0
  have hc : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (familyCoord F' hN' i a')
      (e.toEquiv (familyPatch F hN i a 0)) := hem ▸ mdifferentiableAt_familyCoord h0
  rw [← curveDeriv_familyCoord hN' i a' u, h₁, ← hem, ← curveDeriv_comp_at (hed _) hp]
  refine (curveDeriv_comp_at (f := e.toEquiv ∘ familyPatch F hN i a) hc
    ((hed _).comp 0 hp) v).symm.trans ?_
  rw [curveDeriv, mfderiv_eq_fderiv]
  exact (fderiv_eq_smul_deriv v).trans (mul_comm _ _)

/-- Derivatives at a mark of isomorphisms of converging curves converge. -/
theorem TendsToIsoBy.tendsto_deriv_familyMap {a : Fin F.paramDim → ℂ} {p : ℕ → Fin F.paramDim → ℂ}
    {h : ∀ k, (F.curveFamily hN a).carrier → (F.curveFamily hN (p k)).carrier}
    (H : IsModelLimit F hN a p h) {a' : Fin F'.paramDim → ℂ} {p' : ℕ → Fin F'.paramDim → ℂ}
    {h' : ∀ k, (F'.curveFamily hN' a').carrier → (F'.curveFamily hN' (p' k)).carrier}
    (H' : IsModelLimit F' hN' a' p' h') {e : ∀ k, RiemannSurface.Biholomorph
      (F.curveFamily hN (p k)).carrier (F'.curveFamily hN' (p' k)).carrier}
    (he : ∀ k, IsNodalIso _ _ (e k)) {γ : RiemannSurface.Biholomorph
      (F.curveFamily hN a).carrier (F'.curveFamily hN' a').carrier} (hγ : IsNodalIso _ _ γ)
    (hl : TendsToIsoBy h h' (fun k => ⇑(e k).toEquiv) ⇑γ.toEquiv) (i : Fin n) :
    Tendsto (fun k => deriv (familyMap i (p k) (p' k) (e k).toEquiv) 0) atTop
      (𝓝 (deriv (familyMap i a a' γ.toEquiv) 0)) := by
  obtain ⟨r, hr, hr1, hev, -, hu⟩ := hl.exists_tendstoUniformlyOn_familyMap H H' he hγ (i := i)
  refine (((hu.mono ball_subset_closedBall).tendstoLocallyUniformlyOn).deriv (hev.mono
    fun k hk z hz => ?_) isOpen_ball).tendsto_at (mem_ball_self hr)
  obtain ⟨v, hv, hvz⟩ := hk z (mem_ball_zero_iff.1 hz).le
  exact (differentiableAt_familyMap ((mem_ball_zero_iff.1 hz).trans hr1)
    ((e k).mdifferentiable_toFun _) (mem_ball_zero_iff.1 hv) hvz.symm).differentiableWithinAt

/-- **The tangent lines at the mark `i`**, a curve bundle of rank one. -/
def tangentBundle (i : Fin n) : CurveBundle g n (fun _ : Unit => 1) where
  fibre C := TangentSpace 𝓘(ℂ) (C.mark i)
  addCommGroup C := inferInstanceAs (AddCommGroup ℂ)
  module C := inferInstanceAs (Module ℂ ℂ)
  dilate C t := t • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
  map e _ := markDeriv i e
  map_trans {C _ _} e e' he _ v := by
    refine (curveDeriv_comp_at (e'.mdifferentiable_toFun _) (e.mdifferentiable_toFun _) v).trans ?_
    change curveDeriv e'.toEquiv (e.toEquiv (C.mark i)) _ = _
    rw [← he.2]
    rfl
  map_dilate e he t v := (markDeriv i e).map_smul t v
  domain F _ := {a | ‖F.paramEquiv a‖ < 1 / 8}
  isOpen_domain F _ := isOpen_lt F.paramEquiv.continuous.norm continuous_const
  zero_mem_domain F _ := by simp
  frame F hN a := markFrame F hN i a ≪≫ₗ (LinearEquiv.funUnique Unit ℂ ℂ).symm
  frame_dilate F hN a t v j := by
    rw [pow_one]
    exact (markFrame F hN i a).map_smul t v
  tendsto_frame F hN F' hN' a _ a' _ p p' h h' H H' e he γ hγ hl y := by
    refine tendsto_pi_nhds.2 fun _ => ?_
    have := (hl.tendsto_deriv_familyMap H H' he hγ i).mul_const (y ())
    simp only [← markFrame_markDeriv i hγ, ← markFrame_markDeriv i (he _)] at this
    exact this

end GromovWitten
