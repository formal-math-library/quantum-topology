/-
The 0-trace along isotopies and reversals of the knot.
-/
import Canon.Lemmas.Kirby.ZeroTrace.Gluing
import Canon.Lemmas.Knot.SliceIsotopy
import Canon.Lemmas.Knot.SliceIsotopy.Core
import Canon.Lemmas.Knot.TubeCone
import Canon.Lemmas.Knot.TubeFlip
import Canon.Lemmas.Manifold.SmoothDomain

/-!
# Transport of 0-traces

A diffeomorphism of `ℝ⁴` that keeps the norms and carries one tube onto another, the handle
coordinates moved by a linear isometry, carries the maps of a 0-trace to those of the other.

## Main results

* `Kirby.IsZeroTraceData.exists_transfer`: this transfer.
* `Kirby.IsZeroTrace.of_isotopicB`: a 0-trace of a knot is one of every isotopic knot.
* `Kirby.IsZeroTrace.reverse`: a 0-trace of a knot is one of the knot reversed.
-/

open Metric Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Kirby

/-- A homeomorphism of the ball that carries the attaching maps `t` to the maps `t'`, with a
homeomorphism `d` of the disc on the first handle coordinate, gives one of the traces. -/
theorem exists_traceHomeomorph {m : ℕ}
    {t t' : Fin m → Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (e : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ
      closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (d : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1) (c : Circle ≃ Circle)
    (hd : ∀ a : Circle, d ⟨a, mem_closedBall_zero_iff.2 a.norm_coe.le⟩ =
      ⟨c a, mem_closedBall_zero_iff.2 (c a).norm_coe.le⟩)
    (he : ∀ i a b, e ⟨t i (a, b), sphere_subset_closedBall (t i (a, b)).2⟩ =
      ⟨t' i (c a, b), sphere_subset_closedBall (t' i (c a, b)).2⟩) :
    ∃ φ : Trace t ≃ₜ Trace t', (∀ p, φ (Trace.ball t p) = Trace.ball t' (e p)) ∧
      ∀ i q, φ (Trace.handle t i q) = Trace.handle t' i (d q.1, q.2) := by
  let E := e.sumCongr ((Homeomorph.refl (Fin m)).prodCongr
    (d.prodCongr (Homeomorph.refl (closedBall (0 : ℂ) 1))))
  have h1 : ∀ x y, traceRel t x y → traceRel t' (E x) (E y) := by
    rintro _ _ ⟨i, a, b, rfl, rfl⟩
    exact ⟨i, c a, b, congrArg Sum.inl (he i a b),
      congrArg (fun z => Sum.inr (i, z, b)) (hd a)⟩
  have h2 : ∀ x y, traceRel t' x y → traceRel t (E.symm x) (E.symm y) := by
    rintro _ _ ⟨i, a, b, rfl, rfl⟩
    refine ⟨i, c.symm a, b, ?_, ?_⟩
    · refine congrArg Sum.inl (e.injective ((e.apply_symm_apply _).trans ?_))
      exact ((he i (c.symm a) b).trans (Subtype.ext (by rw [c.apply_symm_apply]))).symm
    · refine congrArg (fun z => Sum.inr (i, z, b)) (d.injective ((d.apply_symm_apply _).trans ?_))
      exact ((hd (c.symm a)).trans (Subtype.ext (by rw [c.apply_symm_apply]))).symm
  refine ⟨{ toFun := Quot.map E h1
            invFun := Quot.map E.symm h2
            left_inv := fun x => Quot.inductionOn x fun y =>
              congrArg (Quot.mk _) (E.symm_apply_apply y)
            right_inv := fun x => Quot.inductionOn x fun y =>
              congrArg (Quot.mk _) (E.apply_symm_apply y)
            continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp E.continuous)
            continuous_invFun :=
              continuous_quot_lift _ (continuous_quot_mk.comp E.symm.continuous) },
    fun p => rfl, fun i q => rfl⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]

/-- A smooth change of the source with bijective differential keeps being a local diffeomorphism
up to the boundary. -/
theorem IsLocalDiffeomorphWithinAt.comp_source {V V' : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] {g : V → W} {s : Set V}
    {s' : Set V'} {F : V' → V} {p : V'} (h : IsLocalDiffeomorphWithinAt I g s (F p))
    (hF : ContDiff ℝ ∞ F) (hb : Bijective (fderiv ℝ F p)) (hs : MapsTo F s' s) :
    IsLocalDiffeomorphWithinAt I (g ∘ F) s' p := by
  obtain ⟨hsm, A, hA, hAb⟩ := h
  refine ⟨hsm.comp p hF.contMDiff.contMDiffAt.contMDiffWithinAt hs, A ∘L fderiv ℝ F p, ?_,
    hAb.comp hb⟩
  exact hA.comp p
    (hF.differentiable (by simp) p).hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt hs

/-- The differential of a smooth map with a smooth inverse is bijective. -/
theorem bijective_fderiv_of_inverse {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup V'] [NormedSpace ℝ V'] {F : V → V'} {G : V' → V} (hF : ContDiff ℝ ∞ F)
    (hG : ContDiff ℝ ∞ G) (hl : LeftInverse G F) (hr : RightInverse G F) (x : V) :
    Bijective (fderiv ℝ F x) := by
  have hF' := (hF.differentiable (by simp) x).hasFDerivAt
  have hG' := (hG.differentiable (by simp) (F x)).hasFDerivAt
  have h1 : (fderiv ℝ G (F x)).comp (fderiv ℝ F x) = ContinuousLinearMap.id ℝ V := by
    refine ((hG'.comp x hF').congr_of_eventuallyEq ?_).unique (hasFDerivAt_id x)
    exact .of_eq (funext fun y => (hl y).symm)
  have h2 : (fderiv ℝ F x).comp (fderiv ℝ G (F x)) = ContinuousLinearMap.id ℝ V' := by
    have h3 : HasFDerivAt F (fderiv ℝ F x) (G (F x)) := by rw [hl x]; exact hF'
    refine ((h3.comp (F x) hG').congr_of_eventuallyEq ?_).unique (hasFDerivAt_id (F x))
    exact .of_eq (funext fun y => (hr y).symm)
  exact bijective_iff_has_inverse.2 ⟨fderiv ℝ G (F x),
    fun v => congrArg (fun L : V →L[ℝ] V => L v) h1,
    fun v => congrArg (fun L : V' →L[ℝ] V' => L v) h2⟩

variable [IsManifold I 1 W] {o : Manifold.Orientation I W}
  {K K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- **Transfer of the data of a 0-trace.**  A smooth norm-preserving bijection `Ψ` of `ℝ⁴` with
smooth inverse `Ψ'` of positive determinant, carrying the tube `T` to the tube `T'` with the
circle coordinate moved by the linear isometry `α`, gives data for `T'`. -/
theorem IsZeroTraceData.exists_transfer {T : Knot.Tube K} {φ : Trace (attachingMap T) ≃ₜ W}
    {g : EuclideanSpace ℝ (Fin 4) → W} {η : ℂ × ℂ → W} (h : IsZeroTraceData o T φ g η)
    (T' : Knot.Tube K') {Ψ Ψ' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    (hΨ : ContDiff ℝ ∞ Ψ) (hΨ' : ContDiff ℝ ∞ Ψ') (hl : LeftInverse Ψ' Ψ)
    (hr : RightInverse Ψ' Ψ) (hn : ∀ x, ‖Ψ x‖ = ‖x‖)
    (hdet : ∀ x, 0 < (fderiv ℝ Ψ' x).det) (α : ℂ ≃ₗᵢ[ℝ] ℂ) (c : Circle ≃ Circle)
    (hc : ∀ a : Circle, α (a : ℂ) = c a)
    (hT : ∀ a b, Ψ (tubePoint T (a, b)) = tubePoint T' (c a, b)) :
    ∃ φ' g' η', IsZeroTraceData o T' φ' g' η' := by
  obtain ⟨hg, hη, hgd, hηd, hor⟩ := h
  have hn' : ∀ x, ‖Ψ' x‖ = ‖x‖ := fun x => by conv_rhs => rw [← hr x, hn]
  let e : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ
      closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    { toFun := fun p => ⟨Ψ p,
        mem_closedBall_zero_iff.2 ((hn p).trans_le (mem_closedBall_zero_iff.1 p.2))⟩
      invFun := fun p => ⟨Ψ' p,
        mem_closedBall_zero_iff.2 ((hn' p).trans_le (mem_closedBall_zero_iff.1 p.2))⟩
      left_inv := fun p => Subtype.ext (hl p)
      right_inv := fun p => Subtype.ext (hr p)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let d : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 :=
    α.toHomeomorph.subtype fun z => by simp
  obtain ⟨χ, hχb, hχh⟩ := exists_traceHomeomorph (t := attachingMap T) (t' := attachingMap T')
    e d c (fun a => Subtype.ext (hc a)) fun i a b => Subtype.ext (by
      obtain rfl := Subsingleton.elim i 0
      exact hT a b)
  refine ⟨χ.symm.trans φ, g ∘ Ψ', fun q => η (α.symm q.1, q.2), fun p => ?_, fun q => ?_,
    fun p hp => ?_, fun q hq => ?_, fun p hp => ?_⟩
  · show g (Ψ' p) = φ (χ.symm _)
    rw [show χ.symm (Trace.ball (attachingMap T') p) = Trace.ball (attachingMap T) (e.symm p) from
      χ.injective (by rw [χ.apply_symm_apply, hχb, e.apply_symm_apply])]
    exact hg (e.symm p)
  · show η (α.symm q.1, q.2) = φ (χ.symm _)
    rw [show χ.symm (Trace.handle (attachingMap T') 0 q) =
      Trace.handle (attachingMap T) 0 (d.symm q.1, q.2) from
      χ.injective (by rw [χ.apply_symm_apply, hχh, d.apply_symm_apply])]
    exact hη (d.symm q.1, q.2)
  · refine (hgd (Ψ' p) ⟨by simpa [hn'] using hp.1, ?_⟩).comp_source hΨ'
      (bijective_fderiv_of_inverse hΨ' hΨ hr hl p) fun x hx => by simpa [hn'] using hx
    rintro ⟨_, ⟨⟨s, w⟩, ⟨-, hw⟩, rfl⟩, hx⟩
    refine hp.2 ?_
    rw [show p = tubePoint T' (c (Circle.exp s), w) by
      rw [← hT, tubePoint_exp, hx, hr], tubePoint_mem_boundaryTorus_iff]
    exact mem_sphere_zero_iff_norm.1 hw
  · refine (hηd (α.symm q.1, q.2) ?_).comp_source (F := fun q : ℂ × ℂ => (α.symm q.1, q.2))
      (by fun_prop) ?_ fun x hx => by simpa using hx
    · simpa using hq
    · let A : (ℂ × ℂ) ≃L[ℝ] ℂ × ℂ :=
        α.symm.toContinuousLinearEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ ℂ)
      show Bijective (fderiv ℝ (A : ℂ × ℂ → ℂ × ℂ) q)
      rw [A.fderiv]
      exact A.bijective
  · have hp' : Ψ' p ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1 := by simpa [hn'] using hp
    have hg' : MDifferentiableAt (𝓡 4) I g (Ψ' p) := by
      refine ((hgd (Ψ' p) ⟨ball_subset_closedBall hp', ?_⟩).1.contMDiffAt
        (Filter.mem_of_superset (isOpen_ball.mem_nhds hp') ball_subset_closedBall)
        ).mdifferentiableAt (by simp)
      rintro ⟨x, -, hx⟩
      rw [mem_ball_zero_iff, ← hx, mem_sphere_zero_iff_norm.1 x.2] at hp'
      exact lt_irrefl _ hp'
    exact (hor _ hp').comp (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ (hdet p)) hg'
      (hΨ'.contMDiff.mdifferentiableAt (by simp))

/-- **A 0-trace of a knot is a 0-trace of every isotopic knot.** -/
theorem IsZeroTrace.of_isotopicB (h : IsZeroTrace K W o) (hK : K.IsotopicB K') :
    IsZeroTrace K' W o := by
  obtain ⟨hW, T, hlk, φ, g, η, hd⟩ := h
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨ψ, hψ, hψ0, hψ1⟩ := hK.exists_diffeomorph_family_sphere
  obtain rfl : K.mapDiffeo (ψ 1) = K' := Knot.Link.ext hψ1
  have h0 : ∀ y, ψ 0 y = y := fun y => by rw [hψ0]; rfl
  have hinv : ∀ s y, (ψ s).symm (ψ s y) = y := fun s y => (ψ s).symm_apply_apply y
  have hinv' : ∀ s y, ψ s ((ψ s).symm y) = y := fun s y => (ψ s).apply_symm_apply y
  have h0' : ∀ y, (ψ 0).symm y = y := fun y => by rw [hψ0]; rfl
  set v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := K 0 0
  have hs : ∀ s, ContMDiff (𝓡 3) (𝓡 3) ∞ ((ψ s).symm : _ → _) := fun s => (ψ s).symm.contMDiff
  set Ψ := Knot.radialExtension v (fun s => ψ s)
  set Ψ' := Knot.radialExtension v (fun s => (ψ s).symm)
  have hsm : ContDiff ℝ ∞ Ψ := Knot.contDiff_radialExtension _ _ hψ h0
  have hsm' : ContDiff ℝ ∞ Ψ' :=
    Knot.contDiff_radialExtension_symm _ _ (fun s => (ψ s).symm) hψ h0 hs hinv hinv'
  have hl : LeftInverse Ψ' Ψ := Knot.radialExtension_leftInverse _ _ _ hinv
  have hr : RightInverse Ψ' Ψ := Knot.radialExtension_leftInverse _ _ _ hinv'
  -- the determinant is `1` near the origin and never vanishes
  have hdet : ∀ x, 0 < (fderiv ℝ Ψ' x).det := by
    have hc : Continuous fun x => (fderiv ℝ Ψ' x).det :=
      ContinuousLinearMap.continuous_det.comp (hsm'.continuous_fderiv (by simp))
    have hne : ∀ x, (fderiv ℝ Ψ' x).det ≠ 0 := fun x =>
      (LinearEquiv.isUnit_det' (LinearEquiv.ofBijective
        (fderiv ℝ Ψ' x : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4))
        (bijective_fderiv_of_inverse hsm' hsm hr hl x))).ne_zero
    have h1 : (fderiv ℝ Ψ' 0).det = 1 := by
      have : Ψ' =ᶠ[nhds 0] id := by
        filter_upwards [closedBall_mem_nhds (0 : EuclideanSpace ℝ (Fin 4))
          (show (0 : ℝ) < 1 / 4 by norm_num)] with y hy
        exact Knot.radialExtension_of_norm_le _ _ h0' (mem_closedBall_zero_iff.1 hy)
      rw [this.fderiv_eq, fderiv_id]
      exact LinearMap.det_id
    intro x
    by_contra hx
    obtain ⟨y, -, hy⟩ := isPreconnected_univ.intermediate_value (mem_univ x) (mem_univ 0)
      hc.continuousOn (show (0 : ℝ) ∈ Icc _ _ from ⟨not_lt.1 hx, by rw [h1]; exact zero_le_one⟩)
    exact hne y hy
  obtain ⟨φ', g', η', hd'⟩ := hd.exists_transfer (T.mapDiffeo (ψ 1)) hsm hsm' hl hr
    (Knot.norm_radialExtension _ _) hdet (LinearIsometryEquiv.refl ℝ ℂ) (Equiv.refl _)
    (fun a => rfl) fun a b => Knot.radialExtension_coe v (fun s => ψ s) _
  refine ⟨hW, T.mapDiffeo (ψ 1), ?_, φ', g', η', hd'⟩
  rw [← hlk]
  refine (Knot.Link.IsotopicB.sphereLinkingNumber_eq ?_ 0 1).symm
  have e : (T.mapDiffeo (ψ 1)).corePair 0 = (T.corePair 0).mapDiffeo (ψ 1) :=
    Knot.Link.ext fun i t => rfl
  rw [e]
  exact Knot.Link.isotopic_of_smoothAmbientIsotopic
    ⟨inferInstance, inferInstance, ψ, hψ, hψ0, rfl⟩

/-- **A 0-trace of a knot is a 0-trace of the knot reversed.** -/
theorem IsZeroTrace.reverse (h : IsZeroTrace K W o) : IsZeroTrace K.reverse W o := by
  obtain ⟨hW, T, hlk, φ, g, η, hd⟩ := h
  obtain ⟨φ', g', η', hd'⟩ := hd.exists_transfer T.conj.rev contDiff_id contDiff_id (fun x => rfl)
    (fun x => rfl) (fun x => rfl)
    (fun x => by rw [fderiv_id]; exact zero_lt_one.trans_eq LinearMap.det_id.symm)
    Complex.conjLIE (Equiv.inv Circle) (fun a => (Circle.coe_inv_eq_conj a).symm) fun a b => by
      rw [show (Equiv.inv Circle) a = Circle.exp (-Complex.arg (a : ℂ)) by
        rw [Circle.exp_neg, Circle.exp_arg]; rfl, tubePoint_exp, Knot.Tube.rev_apply,
        Knot.Tube.conj_apply, neg_neg, Complex.conj_conj]
      rfl
  refine ⟨hW, T.conj.rev, ?_, φ', g', η', hd'⟩
  rw [show T.conj.rev.corePair 0 = (T.corePair 0).reverse from Knot.Link.ext fun i t => by
      show T 0 (-t, _) = T 0 (-t, _)
      simp]
  exact (Knot.Link.sphereLinkingNumber_reorient_of_eq _ (i := 0) (j := 1) rfl).trans hlk

end Kirby
