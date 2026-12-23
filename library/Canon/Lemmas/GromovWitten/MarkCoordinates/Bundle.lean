/-
The bundle of jets at a mark.
-/
import Canon.Lemmas.GromovWitten.CurveBundle.Operations
import Canon.Lemmas.GromovWitten.MarkCoordinates.Jet
import Canon.Lemmas.GromovWitten.Tangent.Basic

/-!
# Jets at a mark

The jets of functions at the mark `i` of the stable curves form a curve bundle.  An isomorphism of
curves carries jets along and multiplies them by its derivative at the mark, so that the jets of
derivative one in the preferred charts are carried to each other.

## Main definitions

* `GromovWitten.jetFrame`: the coordinates of the jets at a mark over a model family.
* `GromovWitten.jetBundle`: the bundle of jets.
-/

open Set Metric Filter Topology StableMappingClass StableMappingClass.Moduli
open scoped Manifold

noncomputable section

namespace GromovWitten

/-- Holomorphic functions that converge uniformly do so with all derivatives. -/
theorem tendsto_iteratedDeriv {α : Type*} {l : Filter α} {E : α → ℂ → ℂ} {E₀ : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (h : TendstoLocallyUniformlyOn E E₀ l U)
    (hd : ∀ᶠ k in l, DifferentiableOn ℂ (E k) U) (j : ℕ) {x : ℂ} (hx : x ∈ U) :
    Tendsto (fun k => iteratedDeriv j (E k) x) l (𝓝 (iteratedDeriv j E₀ x)) := by
  have key : TendstoLocallyUniformlyOn (fun k => iteratedDeriv j (E k)) (iteratedDeriv j E₀) l U ∧
      ∀ᶠ k in l, DifferentiableOn ℂ (iteratedDeriv j (E k)) U := by
    induction j with
    | zero => simpa [iteratedDeriv_zero] using ⟨h, hd⟩
    | succ j ih =>
      simp only [iteratedDeriv_succ]
      exact ⟨ih.1.deriv ih.2 hU, ih.2.mono fun k hk => hk.deriv hU⟩
  exact key.1.tendsto_at hx

variable {g n : ℕ} {C C' : StableNodalCurve g n}

/-- The derivative at a mark is multiplication by a number. -/
theorem markDeriv_eq_mul (i : Fin n) (e : RiemannSurface.Biholomorph C.carrier C'.carrier) (v : ℂ) :
    markDeriv i e v = Recon.curveDeriv e.toEquiv (C.mark i) 1 * v := by
  rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  rfl

variable (F : CoverDiscs C) (hN : ∃ f P r, F.Normalises f P r) (i : Fin n)
  (a : Fin F.paramDim → ℂ)

variable {F hN i a} in
/-- Near the mark the points of a member of a model family are points of the disc. -/
theorem eventually_familyPatch :
    ∀ᶠ v in 𝓝 ((F.curveFamily hN a).mark i), ∃ z, ‖z‖ < 1 ∧ familyPatch F hN i a z = v := by
  filter_upwards [((disc_spec (p := familyPatch F hN i a) (isOpenEmbedding_familyPatch
    le_rfl)).2.2 _ subset_rfl isOpen_ball).mem_nhds
      ⟨0, mem_ball_self one_pos, familyPatch_zero F hN i a⟩] with v ⟨z, hz, hv⟩
  exact ⟨z, mem_ball_zero_iff.1 hz, hv⟩

/-- The Taylor coefficients of a function in the disc centred at a mark. -/
theorem iteratedDeriv_comp_familyPatch (f : (F.curveFamily hN a).carrier → ℂ) (j : ℕ) :
    iteratedDeriv j (f ∘ familyPatch F hN i a) 0 = iteratedDeriv j (fun ζ => f
      (discPoint F (F.familyParam a) (F.norm_familyParam_lt a) i ζ)) ((F.familyParam a).2.2 i) := by
  have h := congrFun (iteratedDeriv_comp_const_add j (fun ζ => f
    (discPoint F (F.familyParam a) (F.norm_familyParam_lt a) i ζ)) ((F.familyParam a).2.2 i)) 0
  rwa [add_zero] at h

/-- The coordinate of the disc round the mark `i` is a germ. -/
def coordGerm : germs ((F.curveFamily hN a).mark i) where
  val := familyCoord F hN i a
  property := by
    refine ⟨?_, ?_⟩
    · filter_upwards [eventually_familyPatch] with v ⟨z, hz, hv⟩
      exact hv ▸ mdifferentiableAt_familyCoord hz
    · rw [← familyPatch_zero, familyCoord_familyPatch (by simp)]

/-- The disc at the mark with its coordinate. -/
theorem isPatch_familyPatch :
    IsPatch ((F.curveFamily hN a).mark i) (familyPatch F hN i a) (coordGerm F hN i a) where
  apply_zero := familyPatch_zero F hN i a
  mdifferentiableAt := by
    filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with z hz
      using mdifferentiableAt_familyPatch (mem_ball_zero_iff.1 hz)
  left_inv := by
    filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with z hz
      using familyCoord_familyPatch (mem_ball_zero_iff.1 hz)
  right_inv := by
    filter_upwards [eventually_familyPatch] with v ⟨z, hz, hv⟩
    rw [← hv]
    exact congrArg (familyPatch F hN i a) (familyCoord_familyPatch hz)

/-- The coordinates of the jets at a mark of a member of a model family: the Taylor coefficients in
the disc round it, read as vectors of the tangent line in its frame. -/
def jetFrame (N : ℕ) : Jet N ((F.curveFamily hN a).mark i) ≃ₗ[ℂ] (Fin N → ℂ) :=
  ((isPatch_familyPatch F hN i a).coeff N).trans (.piCongrRight fun _ => markFrame F hN i a)

@[simp]
theorem jetFrame_mk {N : ℕ} (f : germs ((F.curveFamily hN a).mark i)) (j : Fin N) :
    jetFrame F hN i a N (Submodule.Quotient.mk f) j = markFrame F hN i a
      (iteratedDeriv (j.1 + 1) (f.1 ∘ familyPatch F hN i a) 0 / (j.1 + 1).factorial) :=
  rfl

/-- The frame of the tangent line is the derivative of the coordinate. -/
theorem markFrame_apply (v : ℂ) : markFrame F hN i a v =
    Recon.curveDeriv (familyCoord F hN i a) ((F.curveFamily hN a).mark i) v := by
  obtain ⟨v, rfl⟩ := (markFrame F hN i a).symm.surjective v
  rw [LinearEquiv.apply_symm_apply, ← familyPatch_zero]
  exact (curveDeriv_familyCoord hN i a v).symm

/-- The first coordinate of a jet is its derivative in the preferred chart. -/
theorem jetFrame_zero {N : ℕ} (b : Jet (N + 1) ((F.curveFamily hN a).mark i)) :
    jetFrame F hN i a (N + 1) b 0 = jetDeriv N _ b := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  rw [jetFrame_mk, jetDeriv_mk, (isPatch_familyPatch F hN i a).curveDeriv_eq]
  change _ = _ * Recon.curveDeriv (familyCoord F hN i a) _ 1
  rw [← markFrame_apply, ← smul_eq_mul, ← map_smul]
  simp [iteratedDeriv_one]

variable {F hN i a} {F' : CoverDiscs C'} {hN' : ∃ f P r, F'.Normalises f P r}
  {a' : Fin F'.paramDim → ℂ}

section Iso

variable {e : RiemannSurface.Biholomorph (F.curveFamily hN a).carrier
    (F'.curveFamily hN' a').carrier} (he : IsNodalIso _ _ e)
include he

/-- The derivative of an isomorphism in the discs is not zero. -/
theorem deriv_familyMap_ne_zero : deriv (familyMap i a a' e.toEquiv) 0 ≠ 0 := fun h0 => by
  have h := markFrame_markDeriv i he 1
  rw [h0, zero_mul, LinearEquiv.map_eq_zero_iff, LinearEquiv.map_eq_zero_iff,
    LinearEquiv.map_eq_zero_iff] at h
  exact one_ne_zero h

/-- The inverse of the map of jets in the frames. -/
theorem jetFrame_jetMap_symm {N : ℕ} (y : Fin N → ℂ) (j : Fin N) :
    jetFrame F hN i a N ((jetMap N e (he.2 i).symm).symm ((jetFrame F' hN' i a' N).symm y)) j =
      (deriv (familyMap i a a' e.toEquiv) 0)⁻¹ * (iteratedDeriv (j.1 + 1)
        (fun z => ∑ k : Fin N, y k * familyMap i a a' e.toEquiv z ^ (k.1 + 1)) 0 /
          (j.1 + 1).factorial) := by
  set κ' := (markFrame F' hN' i a').symm 1
  set c := Recon.curveDeriv e.toEquiv ((F.curveFamily hN a).mark i) 1
  have h3 : (jetFrame F' hN' i a' N).symm y =
      Submodule.Quotient.mk (κ' • germPolynomial (coordGerm F' hN' i a') y) := by
    refine (LinearEquiv.symm_apply_eq _).2 (funext fun k => ?_)
    change y k = markFrame F' hN' i a' ((isPatch_familyPatch F' hN' i a').taylor N
      (κ' • germPolynomial _ y) k)
    rw [map_smul, IsPatch.taylor_germPolynomial, Pi.smul_apply, smul_eq_mul, mul_comm,
      ← smul_eq_mul, map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  have h4 : iteratedDeriv (j.1 + 1) (fun z => c⁻¹ * (κ' * ∑ k : Fin N, y k *
      familyMap i a a' e.toEquiv z ^ (k.1 + 1))) 0 = c⁻¹ * (κ' * iteratedDeriv (j.1 + 1)
        (fun z => ∑ k : Fin N, y k * familyMap i a a' e.toEquiv z ^ (k.1 + 1)) 0) := by
    simp only [iteratedDeriv_const_mul_field]
  rw [h3]
  refine (congrArg (fun t => markFrame F hN i a (t / (j.1 + 1).factorial)) h4).trans ?_
  rw [eq_inv_mul_iff_mul_eq₀ (deriv_familyMap_ne_zero he), ← markFrame_markDeriv i he,
    LinearEquiv.symm_apply_apply, mul_div_assoc, mul_div_assoc]
  have h5 : ∀ t, markDeriv i e (c⁻¹ * t) = t := fun t => by
    rw [markDeriv_eq_mul,
      mul_inv_cancel_left₀ (Recon.curveDeriv_biholomorph_ne_zero e _ one_ne_zero)]
  rw [h5, mul_comm, ← smul_eq_mul, map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]

end Iso

/-- Converging isomorphisms have converging maps of jets. -/
theorem tendsto_jetFrame {N : ℕ} {p : ℕ → Fin F.paramDim → ℂ} {p' : ℕ → Fin F'.paramDim → ℂ}
    {h h'} (H : IsModelLimit F hN a p h) (H' : IsModelLimit F' hN' a' p' h')
    {e : ∀ k, RiemannSurface.Biholomorph (F.curveFamily hN (p k)).carrier
      (F'.curveFamily hN' (p' k)).carrier} (he : ∀ k, IsNodalIso _ _ (e k))
    {γ : RiemannSurface.Biholomorph (F.curveFamily hN a).carrier
      (F'.curveFamily hN' a').carrier} (hγ : IsNodalIso _ _ γ)
    (hl : TendsToIsoBy h h' (fun k => ⇑(e k).toEquiv) ⇑γ.toEquiv) (y : Fin N → ℂ) :
    Tendsto (fun k => jetFrame F' hN' i (p' k) N (jetMap N (e k) ((he k).2 i).symm
      ((jetFrame F hN i (p k) N).symm y))) atTop
      (𝓝 (jetFrame F' hN' i a' N (jetMap N γ (hγ.2 i).symm ((jetFrame F hN i a N).symm y)))) := by
  obtain ⟨r, hr, hr1, hev, hγr, hunif⟩ := hl.exists_tendstoUniformlyOn_familyMap H H' he hγ (i := i)
  have hD : ∀ᶠ k in atTop, ∀ z ∈ ball (0 : ℂ) r,
      DifferentiableAt ℂ (familyMap i (p k) (p' k) (e k).toEquiv) z ∧
        familyMap i (p k) (p' k) (e k).toEquiv z ∈ closedBall (0 : ℂ) 1 := by
    filter_upwards [hev] with k hk z hz
    obtain ⟨v, hv, hvz⟩ := hk z (mem_ball_zero_iff.1 hz).le
    rw [mem_ball_zero_iff] at hv
    refine ⟨differentiableAt_familyMap ((mem_ball_zero_iff.1 hz).trans hr1)
      ((e k).mdifferentiable_toFun _) hv hvz.symm, mem_closedBall_zero_iff.2 ?_⟩
    rw [familyMap_eq hv hvz.symm]
    exact hv.le
  have hDγ : ∀ z ∈ ball (0 : ℂ) r, familyMap i a a' γ.toEquiv z ∈ closedBall (0 : ℂ) 1 := by
    intro z hz
    obtain ⟨v, hv, hvz⟩ := hγr z (mem_ball_zero_iff.1 hz).le
    rw [mem_ball_zero_iff] at hv
    rw [familyMap_eq hv hvz.symm]
    exact mem_closedBall_zero_iff.2 hv.le
  refine tendsto_symm_apply (A := fun k => (jetFrame F' hN' i (p' k) N).symm.trans
    ((jetMap N (e k) ((he k).2 i).symm).symm.trans (jetFrame F hN i (p k) N)))
    (B := (jetFrame F' hN' i a' N).symm.trans
      ((jetMap N γ (hγ.2 i).symm).symm.trans (jetFrame F hN i a N))) (fun y => ?_) y
  refine tendsto_pi_nhds.2 fun j => ?_
  simp only [LinearEquiv.trans_apply, jetFrame_jetMap_symm (he _), jetFrame_jetMap_symm hγ]
  have hb := hunif.mono (ball_subset_closedBall (x := (0 : ℂ)) (ε := r))
  have hT : Differentiable ℂ fun v : ℂ => ∑ l : Fin N, y l * v ^ (l.1 + 1) := by fun_prop
  have h2 := (isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous
    hT.continuous.continuousOn |>.comp_tendstoUniformlyOn_eventually
      (hD.mono fun k hk z hz => (hk z hz).2) hDγ hb
  have h3 := tendsto_iteratedDeriv isOpen_ball h2.tendstoLocallyUniformlyOn
    (hD.mono fun k hk z hz => (hT.differentiableAt.comp z (hk z hz).1).differentiableWithinAt)
    (j.1 + 1) (mem_ball_self hr)
  exact ((hl.tendsto_deriv_familyMap H H' he hγ i).inv₀ (deriv_familyMap_ne_zero hγ)).mul
    (h3.div_const _)

/-- **The jets of order `N` at the mark `i`**, a curve bundle. -/
def jetBundle (N : ℕ) (i : Fin n) : CurveBundle g n (fun _ : Fin N => 0) where
  fibre C := Jet N (C.mark i)
  dilate _ _ := LinearMap.id
  map e he := jetMap N e (he.2 i).symm
  map_trans _ _ he he' v := jetMap_trans (he.2 i).symm (he'.2 i).symm v
  map_dilate _ _ _ _ := rfl
  domain _ _ := univ
  isOpen_domain _ _ := isOpen_univ
  zero_mem_domain _ _ := mem_univ _
  frame F hN a := jetFrame F hN i a N
  frame_dilate _ _ _ _ _ _ := by rw [pow_zero, one_mul, LinearMap.id_apply]
  tendsto_frame _ _ _ _ _ _ _ _ _ _ _ _ H H' _ he _ hγ hl y := tendsto_jetFrame H H' he hγ hl y

end GromovWitten
