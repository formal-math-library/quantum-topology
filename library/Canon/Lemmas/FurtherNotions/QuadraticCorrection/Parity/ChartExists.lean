/-
Charts of the 3-sphere about the components of a framed link.
-/
import Canon.Lemmas.Knot.SatelliteFramedTube
import Canon.Lemmas.Knot.LinkFilling
import Canon.Lemmas.Lasagna.CableBraid.Model.EveryTube
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.Parity.SpaceChart
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.SeifertFrame
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.SeifertNormal

/-!
# The frames of a framed component

Every component of a framed link of the 3-sphere is the image of a framed closed curve of `ℝ³`
under a chart of the sphere.  A tube along a Seifert normal field of a knot has linking number zero,
and its frames are not null-homotopic; each turn of the tube changes both.  So the frames of a
component are null-homotopic exactly when its framing is odd.

## Main results

* `FurtherNotions.QuadraticCorrection.exists_seifertTube`: the tube along a Seifert normal field.
* `FurtherNotions.QuadraticCorrection.not_nullhomotopic_of_isSeifertNormal`: its frames.
* `FurtherNotions.QuadraticCorrection.exists_spaceChart`: the chart about a component.
-/

open Set Metric Module Function Gauge Manifold3.KKT KnotContact
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FurtherNotions.QuadraticCorrection

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

private abbrev V₃ : Type := ℝ × ℂ

/-- **The tube along a Seifert normal field** of a knot of space. -/
theorem exists_seifertTube {M : SpaceKnot} {N : ℝ → Space} (hN : IsSeifertNormal M N) :
    ∃ (R : ℝ) (A : Knot.Tube M), 0 < R ∧
      (∀ θ w, A 0 (θ, w) = M 0 θ + (OpenPartialHomeomorph.univBall (0 : ℂ) R w).re • N θ +
        (OpenPartialHomeomorph.univBall (0 : ℂ) R w).im •
          Knot.normalQuarter (deriv (M 0) θ) (N θ)) ∧
      A.toSphere.PreservesOrientation (Manifold.sphereOrientation 3) ∧
      (A.toSphere.corePair 0).sphereLinkingNumber 0 1 = 0 := by
  have hM : ∀ s, deriv (M 0) s ≠ 0 := M.deriv_ne_zero 0
  obtain ⟨R, A, hR, hA, hz, ho⟩ := Knot.Tube.exists_of_frame M hN.contDiff
    (v := fun s => Knot.normalQuarter (deriv (M 0) s) (N s))
    (Knot.contDiff_normalQuarter (contDiff_infty_iff_deriv.1 (M.contDiff 0)).2 hN.contDiff hM)
    hN.periodic
    (fun s => by
      show Knot.normalQuarter (deriv (M 0) (s + 2 * π)) (N (s + 2 * π)) = _
      rw [hN.periodic, periodic_velocity M])
    (fun s => by
      rw [Knot.det3_coords3, Knot.tripleProduct_normalQuarter (hM s) (hN.inner_deriv s),
        real_inner_self_eq_norm_sq, hN.norm_eq_one]
      have := norm_pos_iff.2 (hM s)
      positivity)
    (k := 0) (by
      obtain ⟨ε₀, h0, h⟩ := hN.exists_linkingIntegral_eq_zero
      exact ⟨ε₀, h0, fun ε h1 h2 => (h ε h1 h2).trans (by simp)⟩)
  have h0 : (fun _ : Fin 1 => -(0 : ℤ)) = 0 := funext fun _ => neg_zero
  rw [h0] at hz ho
  have e : ∀ i p, (A.toSphere.twist 0) i p = A.toSphere i p := fun i p => by
    show A.toSphere i (Knot.Tube.twistMap 0 p) = _
    simp [Knot.Tube.twistMap]
  have ho' : A.toSphere.PreservesOrientation (Manifold.sphereOrientation 3) := fun i =>
    funext (e i) ▸ ho i
  refine ⟨R, A, hR, hA, ho', ?_⟩
  have h1 := Knot.Tube.sphereLinkingNumber_corePair_twist_of_preservesOrientation ho' 0 0
  rw [Pi.zero_apply, add_zero] at h1
  rw [← h1, ← (A.toSphere.twist 0).abelianization_parallel_eq_one_iff 0
    ((A.toSphere.twist 0).parallelLoop 0) fun _ => rfl]
  exact hz 0

open Manifold.ClosedBall in
/-- The pair of quaternions of a positive frame with orthogonal vectors. -/
theorem toImPairs_eq_of_orthogonal (w : PositiveFrames 3)
    (h : Pairwise fun i j => inner ℝ ((w : Fin 3 → E3) i) ((w : Fin 3 → E3) j) = 0) :
    (PositiveFrames.toImPairs w : Quaternion ℝ × Quaternion ℝ) =
      (imQuat (‖(w : Fin 3 → E3) 0‖⁻¹ • (w : Fin 3 → E3) 0),
        imQuat (‖(w : Fin 3 → E3) 1‖⁻¹ • (w : Fin 3 → E3) 1)) := by
  have h1 : ∀ i, InnerProductSpace.gramSchmidtNormed ℝ (w : Fin 3 → E3) i =
      ‖(w : Fin 3 → E3) i‖⁻¹ • (w : Fin 3 → E3) i := fun i => by
    rw [InnerProductSpace.gramSchmidtNormed, InnerProductSpace.gramSchmidt_of_orthogonal _ h]
    rfl
  exact Prod.ext (congrArg imQuat (h1 0)) (congrArg imQuat (h1 1))

/-- **The frames along a Seifert normal field** are not null-homotopic. -/
theorem not_nullhomotopic_of_isSeifertNormal {M : SpaceKnot} {N : ℝ → Space}
    (hN : IsSeifertNormal M N) {G : C(Circle, posEndo)} {R : ℝ} (hR : 0 < R)
    (hG : ∀ θ : ℝ, coefficientFrames (G (Circle.exp θ) : V₃ →L[ℝ] V₃) =
      ![deriv (M 0) θ, R • N θ, R • Knot.normalQuarter (deriv (M 0) θ) (N θ)]) :
    ¬G.Nullhomotopic := by
  have hM : ∀ s, deriv (M 0) s ≠ 0 := M.deriv_ne_zero 0
  obtain ⟨Q, hQc, hQ, hQs⟩ := hN.isOddFrame
  rw [← nullhomotopic_frameLoop_iff, Manifold.ClosedBall.PositiveFrames.nullhomotopic_iff_toImPairs]
  intro h
  let f : C(Quaternion.ImPairs, Quaternion.ImPairs) :=
    ⟨fun r => ⟨(r.1.2, r.1.1), r.2.2.1, r.2.1, by rw [r.2.2.2, neg_neg]⟩, by fun_prop⟩
  let s : C(unitInterval, sphere (0 : Quaternion ℝ) 1) := ⟨fun t => Q (2 * π * t), by fun_prop⟩
  have h1 := (Quaternion.nullhomotopic_imPairs_iff _ s fun t => ?_).1 (h.comp_right f)
  · have h2 : Q (2 * π) = Q 0 := by simpa [s] using h1
    have h3 := hQs 0
    rw [zero_add, h2] at h3
    exact ne_neg_of_mem_unit_sphere ℝ (Q 0) h3
  · set θ : ℝ := 2 * π * t with hθ
    have h2 := toImPairs_eq_of_orthogonal (frameLoop G (Circle.exp θ)) (by
      show Pairwise fun i j : Fin 3 =>
        inner ℝ (coefficientFrames (G (Circle.exp θ) : V₃ →L[ℝ] V₃) i)
          (coefficientFrames (G (Circle.exp θ) : V₃ →L[ℝ] V₃) j) = 0
      rw [hG]
      have e1 := hN.inner_deriv θ
      have e2 := Knot.inner_normalQuarter_left (deriv (M 0) θ) (N θ)
      have e3 := Knot.inner_normalQuarter_right (deriv (M 0) θ) (N θ)
      have e1' := (real_inner_comm _ _).trans e1
      have e2' := (real_inner_comm _ _).trans e2
      have e3' := (real_inner_comm _ _).trans e3
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp [inner_smul_left, inner_smul_right, e1, e2, e3, e1', e2', e3'] at hij ⊢)
    refine Subtype.ext ((hQ θ).trans
      ((framePair_eq (hN.norm_eq_one θ) (hN.inner_deriv θ) (hM θ)).trans
        (Prod.ext (Eq.trans ?_ (congrArg Prod.snd h2).symm)
          (Eq.trans ?_ (congrArg Prod.fst h2).symm))))
    · show imQuat _ = imQuat (‖coefficientFrames (G (Circle.exp θ) : V₃ →L[ℝ] V₃) 1‖⁻¹ •
        coefficientFrames (G (Circle.exp θ) : V₃ →L[ℝ] V₃) 1)
      rw [hG]
      simp [norm_smul, hN.norm_eq_one, abs_of_pos hR, smul_smul, hR.ne']
    · show imQuat _ = imQuat (‖coefficientFrames (G (Circle.exp θ) : V₃ →L[ℝ] V₃) 0‖⁻¹ •
        coefficientFrames (G (Circle.exp θ) : V₃ →L[ℝ] V₃) 0)
      rw [hG]
      simp

/-- The frame of a twisted tube on its core. -/
theorem fderiv_twist_apply {M : SpaceKnot} {A : Knot.Tube M} {R : ℝ} (hR : 0 < R) {u v : ℝ → E3}
    (hu : Differentiable ℝ u) (hv : Differentiable ℝ v)
    (hA : ∀ θ w, A 0 (θ, w) = M 0 θ + (OpenPartialHomeomorph.univBall (0 : ℂ) R w).re • u θ +
      (OpenPartialHomeomorph.univBall (0 : ℂ) R w).im • v θ) (f : ℤ) (θ a : ℝ) (c : ℂ) :
    fderiv ℝ ((A.twist fun _ => f) 0) (θ, 0) (a, c) = a • deriv (M 0) θ +
      (R * (Complex.exp (f * θ * Complex.I) * c).re) • u θ +
        (R * (Complex.exp (f * θ * Complex.I) * c).im) • v θ := by
  have hθ : HasDerivAt (fun x : ℝ => θ + x * a) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const a).const_add θ
  have hc : HasDerivAt (fun x : ℝ => (x : ℂ) * c) c 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const c
  let g : ℝ → ℂ := fun x => OpenPartialHomeomorph.univBall (0 : ℂ) R
    (Complex.exp (f * ((θ + x * a : ℝ) : ℂ) * Complex.I) * (x * c))
  have hg0 : g 0 = 0 := by simp [g]
  have hg : HasDerivAt g (R • (Complex.exp (f * θ * Complex.I) * c)) 0 := by
    have h1 : HasDerivAt
        (fun x : ℝ => Complex.exp (f * ((θ + x * a : ℝ) : ℂ) * Complex.I) * (x * c))
        (Complex.exp (f * θ * Complex.I) * c) 0 := by
      refine ((((hθ.ofReal_comp.const_mul (f : ℂ)).mul_const Complex.I).cexp).mul hc).congr_deriv ?_
      simp
    exact (Knot.hasFDerivAt_univBall_zero hR).comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)
  have hk : DifferentiableAt ℝ ((A.twist fun _ => f) 0) (θ, 0) :=
    (contMDiff_iff_contDiff.1 ((A.twist fun _ => f).contMDiff_self 0)).differentiable (by simp) _
  have h1 := hk.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hθ.prodMk hc) (by simp)
  have h2 : ∀ {w : ℝ → E3}, Differentiable ℝ w →
      HasDerivAt (fun x : ℝ => w (θ + x * a)) (a • deriv w θ) 0 := fun hw =>
    (hw θ).hasDerivAt.scomp_of_eq (0 : ℝ) hθ (by simp)
  have hre : HasDerivAt (fun x => (g x).re) (R * (Complex.exp (f * θ * Complex.I) * c).re) 0 := by
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hg).congr_deriv (Complex.smul_re _ _)
  have him : HasDerivAt (fun x => (g x).im) (R * (Complex.exp (f * θ * Complex.I) * c).im) 0 := by
    exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hg).congr_deriv (Complex.smul_im _ _)
  have h3 := ((h2 ((M.contDiff 0).differentiable (by simp))).add (hre.smul (h2 hu))).add
    (him.smul (h2 hv))
  refine (h1.unique (h3.congr_of_eventuallyEq (.of_forall fun x => ?_))).trans ?_
  · exact hA _ _
  · simp [hg0]

/-- A tube of a knot of space that preserves orientation in the 3-sphere has positive frames. -/
theorem det_pos_of_preservesOrientation {M : SpaceKnot} {B : Knot.Tube M}
    (hB : B.toSphere.PreservesOrientation (Manifold.sphereOrientation 3)) (p : V₃) :
    0 < ((tubeCoord : E3 →L[ℝ] V₃).comp (fderiv ℝ (B 0) p)).det := by
  have hG : ContDiff ℝ ∞ fun p => (B.toSphere 0 p : E4) := B.toSphere.contDiff_coe 0
  have h3 : ∀ q, (B.toSphere 0 q : E4) 3 ≠ 1 := fun q =>
    Knot.apply_three_ne_one_of_ne_spherePole (Knot.stereoInv_ne_spherePole (B 0 q))
  have key := Knot.det3_fderiv_stereoProj_comp hG (fun q => norm_eq_of_mem_sphere _) h3 p
  rw [show (fun q => Knot.stereoProj (B.toSphere 0 q : E4)) = B 0 from
    funext fun q => Knot.stereoProj_stereoInv (B 0 q)] at key
  have hlt : (B.toSphere 0 p : E4) 3 < 1 := by
    refine lt_of_le_of_ne ((le_abs_self _).trans ?_) (h3 _)
    have h := PiLp.norm_apply_le (B.toSphere 0 p : E4) 3
    rwa [norm_eq_of_mem_sphere] at h
  have hpos := div_pos ((Knot.Tube.preservesOrientation_sphere_iff _).1 hB 0 p)
    (pow_pos (sub_pos.2 hlt) 3)
  have h4 : ∀ i, coefficientFrames ((tubeCoord : E3 →L[ℝ] V₃).comp (fderiv ℝ (B 0) p)) i =
      fderiv ℝ (B 0) p ((![(1, 0), (0, 1), (0, Complex.I)] : Fin 3 → V₃) i) := fun i => by
    rw [coefficientFrames_apply, tubeCoord_single]
    simp
  rw [← det_coefficientFrames]
  refine (hpos.trans_eq key.symm).trans_eq ?_
  rw [Basis.det_apply, Matrix.det_fin_three]
  simp [Basis.toMatrix_apply, GaussLinking.det3, Knot.coords3_apply, h4]
  ring

/-- **Every component has a chart**, whose frames are null-homotopic for odd framings. -/
theorem exists_spaceChart {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} {T : Knot.Tube L}
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) (j : Fin m) :
    ∃ C : SpaceChart T j,
      (C.frames 0).Nullhomotopic ↔ Odd ((T.corePair j).sphereLinkingNumber 0 1) := by
  set f := (T.corePair j).sphereLinkingNumber 0 1 with hf
  obtain ⟨M, hM⟩ := Knot.Link.exists_isotopic_toSphere (L.component j)
  obtain ⟨N, hN⟩ := exists_isSeifertNormal M
  obtain ⟨R, A, hR, hA, hAo, hA0⟩ := exists_seifertTube hN
  let B := A.twist fun _ => f
  have hBo : B.toSphere.PreservesOrientation (Manifold.sphereOrientation 3) :=
    A.toSphere.preservesOrientation_twist_sphere hAo fun _ => f
  have hBf : (B.toSphere.corePair 0).sphereLinkingNumber 0 1 = f := by
    have h := Knot.Tube.sphereLinkingNumber_corePair_twist_of_preservesOrientation hAo
      (fun _ => f) 0
    rw [hA0, zero_add] at h
    exact h
  obtain ⟨ψ, hψ, hψ0, hψ1⟩ := hM.exists_diffeomorph_family_sphere
  obtain ⟨Ξ, hΞ, hΞv⟩ := Lasagna.CableBraid.exists_carried_of_family (T.componentTube j) B.toSphere
    (fun _ => false) (fun i => hT j) (fun i => hBo i) (fun i => by
      obtain rfl := Subsingleton.elim 0 i
      exact hBf) hψ hψ0 fun i t => (hψ1 i t).symm
  have hΞo : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Ξ := by
    obtain ⟨Ψ, hΨ, h0, h1⟩ := hΞ.exists_family
    exact (show Ψ 1 = Ξ from Diffeomorph.ext h1) ▸
      (Manifold.sphereOrientation 3).preserves_of_diffeomorph_family Ψ hΨ (Diffeomorph.ext h0) 1
  let C : SpaceChart T j :=
    { chart := Ξ.symm ∘ Knot.stereoInv
      curve := B 0
      contMDiff_chart := Ξ.symm.contMDiff.comp Knot.contMDiff_stereoInv
      preserves_chart := hΞo.diffeomorph_symm.comp Knot.preserves_stereoInv
        (Ξ.symm.contMDiff.mdifferentiable (by simp))
        (Knot.contMDiff_stereoInv.mdifferentiable (by simp))
      contDiff_curve := contMDiff_iff_contDiff.1 (B.contMDiff_self 0)
      curve_add_two_pi := B.periodic 0
      chart_curve := fun t w hw => (congrArg Ξ.symm (hΞv 0 t w hw.le).symm).trans
        (Ξ.symm_apply_apply _)
      det_pos := det_pos_of_preservesOrientation hBo }
  refine ⟨C, ?_⟩
  let u : C(Circle, Circle) := ⟨fun z => z ^ (-f), continuous_zpow _⟩
  have h1 : ¬(C.frames 0 * turnMap u).Nullhomotopic :=
    not_nullhomotopic_of_isSeifertNormal hN hR fun θ => funext fun i => by
      have e1 : C.frames 0 (Circle.exp θ) = C.frame (θ, 0) :=
        Knot.apply_arg_exp_eq (c := fun t => C.frame (t, 0)) (fun t => C.frame_add_two_pi t 0) θ
      have e2 : Complex.exp (f * θ * Complex.I) * ((Circle.exp θ ^ (-f) : Circle) : ℂ) = 1 := by
        rw [Circle.coe_zpow, Circle.coe_exp, ← Complex.exp_int_mul, ← Complex.exp_add]
        simp [mul_assoc]
      have e3 : ∀ v : V₃, ((C.frames 0 * turnMap u) (Circle.exp θ) : V₃ →L[ℝ] V₃) v =
          tubeCoord (v.1 • deriv (M 0) θ + (R * v.2.re) • N θ +
            (R * v.2.im) • Knot.normalQuarter (deriv (M 0) θ) (N θ)) := fun v => by
        show (C.frames 0 (Circle.exp θ) : V₃ →L[ℝ] V₃)
          (v.1, ((Circle.exp θ ^ (-f) : Circle) : ℂ) * v.2) = _
        rw [e1]
        refine congrArg tubeCoord ((fderiv_twist_apply hR (hN.contDiff.differentiable (by simp))
          ((Knot.contDiff_normalQuarter (contDiff_infty_iff_deriv.1 (M.contDiff 0)).2 hN.contDiff
            (M.deriv_ne_zero 0)).differentiable (by simp)) hA f θ _ _).trans ?_)
        rw [← mul_assoc, e2, one_mul]
      rw [coefficientFrames_apply, tubeCoord_single, e3, ContinuousLinearEquiv.symm_apply_apply]
      fin_cases i <;> simp
  rw [nullhomotopic_mul_turnMap_iff, Circle.degree_zpow, even_neg] at h1
  rw [← Int.not_even_iff_odd]
  tauto

end FurtherNotions.QuadraticCorrection
end
