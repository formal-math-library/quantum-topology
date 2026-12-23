/-
The linearised equations of curves and structures that converge.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.MovingCoordinates
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.FrameExtension
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.PieceProblem
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.Star
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.ScaledData

/-!
# The linearised equations of curves that converge

In the complex frames of the structures, the linearised equation of a curve depends at each point on
the value of the curve and on its first derivatives.  It does not change when the covectors are
scaled.  So if structures converge at all scales, and curves converge at all points with their
derivatives, the boundary conditions and the terms of order zero converge uniformly on the half
plane, at the scale of the distance to the punctures.

## Main results

* `KnotContact.eventually_isClose_linkTarget`: the linearised equations converge uniformly.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

open Compactness (Target IsFamily TendstoTarget punctured isOpen_punctured IsCurve)
open ScaledHalfPlane (scale)

variable {𝒯 : Set Target} {L : Set Phase} {K : SpaceKnot} {p : Space}
  {N B : Phase → (Fin 3 → ℝ) →L[ℝ] Phase} {J : Phase → Phase →L[ℝ] Phase}

/-- The complex frame of a structure of a family. -/
private theorem isComplex_of_mem (h𝒯 : IsFamily 𝒯) {T : Target} (hT : T ∈ 𝒯) :
    (FramedTarget.mk T.acs (complexFrame T.acs) B).IsComplex :=
  FramedTarget.isComplex_standard (F := ⟨T.acs, complexFrame T.acs, B⟩) (h𝒯.contDiffOn_acs T hT)
    fun x hx => ⟨h𝒯.apply_apply T hT x hx, h𝒯.liouvillePairing_pos T hT x hx⟩

/-- A frame of the boundary in the complex frame. -/
private def edgeFrame (N : Phase → (Fin 3 → ℝ) →L[ℝ] Phase) (J : Phase → Phase →L[ℝ] Phase)
    (x : Phase) : (Fin 3 → ℝ) →L[ℝ] Vec :=
  (complexFrame J x).inverse.comp (N x)

/-- The term of order zero at `x`, for a complex linear derivative that takes `I` to `Y`. -/
private def termAt (J : Phase → Phase →L[ℝ] Phase) (x Y : Phase) : Vec →L[ℝ] Vec :=
  (complexFrame J x).inverse.comp (fderiv ℝ (complexFrame J) x (-J x Y) +
    (J x).comp (fderiv ℝ (complexFrame J) x Y) + ((fderiv ℝ J x).comp (complexFrame J x)).flip Y)

/-- What the linearised equation depends on at a point where the curve has the jet `q`: the frame of
the boundary with its derivative along the first partial derivative, and the term of order zero. -/
private def problemData (N : Phase → (Fin 3 → ℝ) →L[ℝ] Phase) (J : Phase → Phase →L[ℝ] Phase)
    (q : Phase × Phase × Phase) :
    ((Fin 3 → ℝ) →L[ℝ] Vec) × ((Fin 3 → ℝ) →L[ℝ] Vec) × (Vec →L[ℝ] Vec) :=
  (edgeFrame N J q.1, fderiv ℝ (edgeFrame N J) q.1 q.2.1, termAt J q.1 q.2.2)

private theorem termAt_eq {x : Phase} {A : ℂ →L[ℝ] Phase} (hA : A 1 + J x (A Complex.I) = 0) :
    termAt J x (A Complex.I) =
      (FramedTarget.mk J (complexFrame J) B).zeroTerm x A (A Complex.I) := by
  rw [termAt, ← eq_neg_of_add_eq_zero_left hA]
  rfl

/-- These data do not change when the covectors are scaled. -/
private theorem problemData_scaleFibre (h𝒯 : IsFamily 𝒯)
    (hN : ∀ c : ℝ, 0 < c → ∀ x e, N (scaleFibre c x) e = scaleFibre c (N x e)) {T : Target}
    (hT : T ∈ 𝒯) {c : ℝ} (hc : 0 < c) {x X Y : Phase} (hx : x.2 ≠ 0) :
    problemData N T.acs (scaleFibre c x, scaleFibre c X, scaleFibre c Y) =
      problemData N (T.scale c).acs (x, X, Y) := by
  obtain ⟨e, he, he'⟩ := exists_equiv_scaleFibre hc.ne'
  have he0 : (e : Phase → Phase) = scaleFibre c := funext he
  have h0 (y : Phase) : complexFrame T.acs (scaleFibre c y) =
      (e : Phase →L[ℝ] Phase).comp (complexFrame (T.scale c).acs y) := by
    ext1 v
    exact (complexFrame_scaleFibre hc.ne' y v).trans (he _).symm
  have hi : (e : Phase →L[ℝ] Phase).IsInvertible := ⟨e, rfl⟩
  have h1 (y : Phase) : edgeFrame N T.acs (scaleFibre c y) = edgeFrame N (T.scale c).acs y := by
    ext1 v
    rw [edgeFrame, h0, hi.inverse_comp_of_left, ContinuousLinearMap.comp_apply, hN c hc, ← he,
      ContinuousLinearMap.comp_apply, ← ContinuousLinearEquiv.coe_coe e, hi.inverse_apply_self]
    rfl
  have h2 : fderiv ℝ (edgeFrame N T.acs) (scaleFibre c x) (scaleFibre c X) =
      fderiv ℝ (edgeFrame N (T.scale c).acs) x X := by
    have h3 := congrArg (fun A : Phase →L[ℝ] (Fin 3 → ℝ) →L[ℝ] Vec => A X)
      (congrArg (fun f => fderiv ℝ f x) (funext h1 : (edgeFrame N T.acs) ∘ scaleFibre c = _))
    rw [← he0, e.comp_right_fderiv] at h3
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, he] using h3
  refine Prod.ext (h1 x) (Prod.ext h2 ?_)
  -- the term of order zero
  set A : ℂ →L[ℝ] Phase :=
    Complex.reCLM.smulRight (-(T.scale c).acs x Y) + Complex.imCLM.smulRight Y
  have hA1 : A 1 = -(T.scale c).acs x Y := by simp [A]
  have hAI : A Complex.I = Y := by simp [A]
  have hA : A 1 + (T.scale c).acs x (A Complex.I) = 0 := by rw [hA1, hAI, neg_add_cancel]
  have hD (y : Phase) : fderiv ℝ (scaleFibre c) y = e := by
    rw [← he0]
    exact e.fderiv
  have hJ (y : Phase) : (T.acs (scaleFibre c y)).comp (e : Phase →L[ℝ] Phase) =
      (e : Phase →L[ℝ] Phase).comp ((T.scale c).acs y) := by
    refine ContinuousLinearMap.ext fun v => ?_
    have h3 : (T.scale c).acs y v = e.symm (T.acs (scaleFibre c y) (scaleFibre c v)) := (he' _).symm
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h3]
    simp only [ContinuousLinearEquiv.coe_coe, e.apply_symm_apply, he]
  have h3 := FramedTarget.zeroTerm_comp (L := scaleFibre c)
    (isComplex_of_mem (B := N) h𝒯 (h𝒯.scale_mem T hT c hc)) (isComplex_of_mem (B := N) h𝒯 hT) hx
    (smul_ne_zero hc.ne' hx) (he0 ▸ e.contDiff.contDiffAt) (.of_forall fun y => by rw [hD, hJ])
    (.of_forall fun y => by rw [hD]; exact h0 y) hA
  rw [hD] at h3
  have h4 : ((e : Phase →L[ℝ] Phase).comp A) 1 + T.acs (scaleFibre c x)
      (((e : Phase →L[ℝ] Phase).comp A) Complex.I) = 0 := by
    have h5 := DFunLike.congr_fun (hJ x) (A Complex.I)
    simp only [ContinuousLinearMap.comp_apply] at h5 ⊢
    rw [h5, ← map_add, hA, map_zero]
  have h5 := (termAt_eq (B := N) h4).trans (h3.trans (termAt_eq hA).symm)
  rw [ContinuousLinearMap.comp_apply, hAI] at h5
  simp only [ContinuousLinearEquiv.coe_coe, he] at h5
  exact h5

/-- These data converge along structures and jets that converge. -/
private theorem tendsto_problemData (h𝒯 : IsFamily 𝒯) (hN : ContDiffOn ℝ ∞ N {x | x.2 ≠ 0})
    {T : ℕ → Target} {T' : Target} (hT : ∀ n, T n ∈ 𝒯) (hT' : T' ∈ 𝒯) (hlim : TendstoTarget T T')
    {q : ℕ → Phase × Phase × Phase} {q' : Phase × Phase × Phase} (hq' : ‖q'.1.2‖ = 1)
    (hq : Tendsto q atTop (𝓝 q')) :
    Tendsto (fun n => problemData N (T n).acs (q n)) atTop (𝓝 (problemData N T'.acs q')) := by
  have hx := (continuous_fst.tendsto q').comp hq
  have hX := (continuous_fst.comp continuous_snd).tendsto q' |>.comp hq
  have hY := (continuous_snd.comp continuous_snd).tendsto q' |>.comp hq
  have hq0 : q'.1 ∈ punctured := norm_ne_zero_iff.1 (hq'.trans_ne one_ne_zero)
  have hJ : IsSmoothLimit punctured (fun n => (T n).acs) T'.acs :=
    ⟨isOpen_punctured, fun n => h𝒯.contDiffOn_acs _ (hT n), h𝒯.contDiffOn_acs _ hT', hlim.1⟩
  have hF : IsSmoothLimit punctured (fun n => complexFrame (T n).acs) (complexFrame T'.acs) :=
    hJ.comp_left (g := fun A : Phase →L[ℝ] Phase => horizontalRe + A.comp horizontalIm)
      (contDiff_const.add (contDiff_id.clm_comp contDiff_const))
  have hF' := hF.inverse (fun n x => isInvertible_complexFrame h𝒯 (hT n))
    fun x => isInvertible_complexFrame h𝒯 hT'
  have hE : IsSmoothLimit punctured (fun n => edgeFrame N (T n).acs) (edgeFrame N T'.acs) :=
    hF'.clm_comp (.const isOpen_punctured hN)
  have hlim' {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℕ → Phase → E}
      {f' : Phase → E} (h : IsSmoothLimit punctured f f') :
      Tendsto (fun n => f n (q n).1) atTop (𝓝 (f' q'.1)) :=
    (h.tendsto_prod hq0).comp (tendsto_id.prodMk hx)
  have hA {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
      [NormedSpace ℝ F] {A : ℕ → E →L[ℝ] F} {A' : E →L[ℝ] F} {v : ℕ → E} {v' : E}
      (h : Tendsto A atTop (𝓝 A')) (hv : Tendsto v atTop (𝓝 v')) :
      Tendsto (fun n => A n (v n)) atTop (𝓝 (A' v')) :=
    ((continuous_fst.clm_apply continuous_snd).tendsto (A', v')).comp (h.prodMk_nhds hv)
  refine (hlim' hE).prodMk_nhds ((hA (hlim' hE.fderiv) hX).prodMk_nhds ?_)
  have hc : Continuous fun a : (Phase →L[ℝ] Vec) × (Phase →L[ℝ] Phase) ×
      ((Vec →L[ℝ] Phase) × (Vec →L[ℝ] Phase)) × (Vec →L[ℝ] Phase) =>
      a.1.comp (a.2.2.1.1 + a.2.1.comp a.2.2.1.2 + a.2.2.2) := by fun_prop
  have hc' : Continuous fun a : (Phase →L[ℝ] Phase →L[ℝ] Phase) × (Vec →L[ℝ] Phase) × Phase =>
      (a.1.comp a.2.1).flip a.2.2 :=
    ((ContinuousLinearMap.flipₗᵢ ℝ Vec Phase Phase).continuous.comp
      (continuous_fst.clm_comp continuous_snd.fst)).clm_apply continuous_snd.snd
  have h1 := hA (hlim' hF.fderiv) (hA (hlim' hJ) hY).neg
  have h2 := hA (hlim' hF.fderiv) hY
  have h3 := (hc'.tendsto (_, _, _)).comp
    ((hlim' hJ.fderiv).prodMk_nhds ((hlim' hF).prodMk_nhds hY))
  exact (hc.tendsto (_, _, (_, _), _)).comp ((hlim' hF').prodMk_nhds ((hlim' hJ).prodMk_nhds
    ((h1.prodMk_nhds h2).prodMk_nhds h3)))

/-- The linearised equation of a curve in terms of these data. -/
private theorem problemData_eq (h𝒯 : IsFamily 𝒯) (hN : ContDiffOn ℝ ∞ N {x | x.2 ≠ 0})
    (hNL : ∀ x ∈ L, N x = linkFrame K p x) {T : Target} (hT : T ∈ 𝒯) {u : ℂ → Phase} {D : Set ℂ}
    (hu : IsCurve T.acs L upperHalf D u) {z : ℂ} (hz : z ∈ D ∩ upperHalf) (r : ℝ) :
    termAt T.acs (u z) (r • fderivWithin ℝ u upperHalf z Complex.I) =
        r • (linkTarget K p T.acs).potential u z ∧
      ∀ s : ℝ, z = s → edgeFrame N T.acs (u s) = (linkTarget K p T.acs).boundaryFrame u s ∧
        fderiv ℝ (edgeFrame N T.acs) (u s) (r • fderivWithin ℝ u upperHalf z 1) =
          r • deriv ((linkTarget K p T.acs).boundaryFrame u) s := by
  have hF := isComplex_of_mem (B := linkFrame K p) h𝒯 hT
  have hd : DifferentiableWithinAt ℝ u upperHalf z :=
    ((hu.contDiffOn z hz).differentiableWithinAt (by simp)).mono_of_mem_nhdsWithin
      (inter_mem (mem_nhdsWithin_of_mem_nhds (hu.isOpen.mem_nhds hz.1)) self_mem_nhdsWithin)
  refine ⟨?_, ?_⟩
  · have h1 : (r • fderivWithin ℝ u upperHalf z) 1 +
        T.acs (u z) ((r • fderivWithin ℝ u upperHalf z) Complex.I) = 0 := by
      rw [smul_apply, smul_apply, map_smul, ← smul_add, hu.holomorphic z hz, smul_zero]
    refine (termAt_eq (B := linkFrame K p) h1).trans ?_
    rw [FramedTarget.potential_eq]
    refine Eq.trans ?_ (congrArg _
      (hF.termOn_eq (uniqueDiffOn_upperHalf z hz.2) hd (hu.mapsTo hz)).symm)
    ext ζ : 1
    simp only [FramedTarget.zeroTerm, smul_apply, map_smul, ContinuousLinearMap.comp_apply,
      add_apply, map_add, smul_add, ContinuousLinearMap.flip_apply]
  · rintro s rfl
    have h1 {t : ℝ} (ht : (t : ℂ) ∈ D) :
        (linkTarget K p T.acs).boundaryFrame u t = edgeFrame N T.acs (u t) := by
      have h2 : (t : ℂ) ∈ frontier upperHalf := by
        rw [upperHalf, Complex.frontier_setOfPred_le_im]
        exact Complex.ofReal_im t
      rw [FramedTarget.boundaryFrame, edgeFrame, hNL _ (hu.boundary ⟨ht, h2⟩)]
      rfl
    refine ⟨(h1 hz.1).symm, ?_⟩
    have h3 : (linkTarget K p T.acs).boundaryFrame u =ᶠ[𝓝 s] fun t => edgeFrame N T.acs (u t) := by
      filter_upwards [Complex.continuous_ofReal.continuousAt.preimage_mem_nhds
        (hu.isOpen.mem_nhds hz.1)] with t ht using h1 ht
    have h4 : HasDerivAt (fun t : ℝ => u t)
        (fderivWithin ℝ u upperHalf s (Complex.ofRealCLM 1)) s :=
      hasDerivWithinAt_univ.1 <| HasFDerivWithinAt.comp_hasDerivWithinAt (t := upperHalf) s
        hd.hasFDerivWithinAt Complex.ofRealCLM.hasDerivAt.hasDerivWithinAt
          fun t _ => (Complex.ofReal_im t).ge
    rw [Complex.ofRealCLM_apply, Complex.ofReal_one] at h4
    have hE : ContDiffOn ℝ ∞ (edgeFrame N T.acs) {x | x.2 ≠ 0} :=
      (hF.contDiffOn_inverse contDiffOn_id fun _ hz => hz).clm_comp hN
    rw [h3.deriv_eq, map_smul]
    exact congrArg _ (((hE.contDiffAt (isOpen_punctured.mem_nhds (hu.mapsTo hz))).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt s h4).deriv.symm

/-- **The linearised equations converge uniformly**, if structures converge at all scales and
curves, up to the scalings of the covectors, at all points with their derivatives. -/
theorem eventually_isClose_linkTarget (h𝒯 : IsFamily 𝒯) (hp : ∀ s, K 0 s ≠ p) {T : ℕ → Target}
    {T' : Target} (hT : ∀ n, T n ∈ 𝒯) (hT' : T' ∈ 𝒯)
    (hlim : ∀ s : ℕ → ℝ, (∀ n, 0 < s n) → TendstoTarget (fun n => (T n).scale (s n)) T')
    {X : Finset ℂ} {C : ℝ} {u : ℕ → ℂ → Phase} {u' : ℂ → Phase}
    (hu' : IsBoundedMap (conormalCone K ∪ fibreCone p) X C u')
    (hc' : IsCurve T'.acs (conormalCone K ∪ fibreCone p) upperHalf (X : Set ℂ)ᶜ u')
    (hc : ∀ n, IsCurve (T n).acs (conormalCone K ∪ fibreCone p) upperHalf (X : Set ℂ)ᶜ (u n))
    (hu : ∀ η > 0, ∀ᶠ n in atTop, ∀ z ∈ upperHalf \ X, ∃ s : ℝ, 0 < s ∧
      Gluing.jetDist (scale X z) (fun y => scaleFibre s (u' y)) (u n) z ≤ η) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, IsClose X univ ε ((linkTarget K p T'.acs).boundaryFrame u')
      ((linkTarget K p (T n).acs).boundaryFrame (u n)) ((linkTarget K p T'.acs).potential u')
      ((linkTarget K p (T n).acs).potential (u n)) := by
  obtain ⟨N, hN, hNs, hNL⟩ := exists_linkFrame_extension hp
  have hr (z) : 0 ≤ scale X z := inv_nonneg.2 (Real.sqrt_nonneg _)
  filter_upwards [eventually_le_of_scaled (D := fun T => problemData N T.acs) continuous_dist
    dist_self h𝒯 (fun T hT c hc x X Y => problemData_scaleFibre h𝒯 hNs hT hc)
    (fun T T' hT hT' h q q' => tendsto_problemData h𝒯 hN hT hT' h) hT hT' hlim hu' hu hε]
    with n hn
  have h1 {z : ℂ} (hz : z ∈ upperHalf \ X) :=
    problemData_eq h𝒯 hN hNL hT' hc' ⟨hz.2, hz.1⟩ (scale X z)
  have h2 {z : ℂ} (hz : z ∈ upperHalf \ X) :=
    problemData_eq h𝒯 hN hNL (hT n) (hc n) ⟨hz.2, hz.1⟩ (scale X z)
  have h3 {z : ℂ} (hz : z ∈ upperHalf \ X) := max_le_iff.1 (hn z hz)
  refine ⟨fun s hs => ?_, fun s hs => ?_, fun z hz => ?_⟩
  · have hs' : (s : ℂ) ∈ upperHalf \ (X : Set ℂ) := ⟨(Complex.ofReal_im s).ge, hs.2⟩
    rw [← ((h1 hs').2 s rfl).1, ← ((h2 hs').2 s rfl).1, ← dist_eq_norm, dist_comm]
    exact (h3 hs').1
  · have hs' : (s : ℂ) ∈ upperHalf \ (X : Set ℂ) := ⟨(Complex.ofReal_im s).ge, hs.2⟩
    rw [← norm_smul_of_nonneg (hr s), smul_sub, ← ((h1 hs').2 s rfl).2, ← ((h2 hs').2 s rfl).2,
      ← dist_eq_norm, dist_comm]
    exact (max_le_iff.1 (h3 hs').2).1
  · have hz' : z ∈ upperHalf \ (X : Set ℂ) := ⟨hz.1.2, hz.2⟩
    rw [← norm_smul_of_nonneg (hr z), smul_sub, ← (h1 hz').1, ← (h2 hz').1, ← dist_eq_norm,
      dist_comm]
    exact (max_le_iff.1 (h3 hz').2).2

end KnotContact

end
