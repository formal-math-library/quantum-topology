/-
The connections in the configuration space of a singular model are irreducible.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Model.Monodromy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Model.PeriodicFrames
import Canon.Lemmas.FurtherProofs.InstantonKnot.Model.ThinMeridian
import Canon.Lemmas.FurtherProofs.InstantonKnot.Model.ThinTorus

/-!
# Singular connections are irreducible

The arc of a link with an arc runs between two components.  So a thin torus around one of them meets
the arc in one point.  The singular model is flat near the torus, and the monodromy round the arc,
which is `-1`, is a commutator of its holonomies on the torus.  The other connections are close to
the model along the short meridians of the torus, and so they have no parallel functions either.

## Main results

* `FurtherProofs.InstantonKnot.Model.isIntertwiner_radialForm`: parallel functions on the cone.
* `FurtherProofs.InstantonKnot.Model.eq_zero_of_parallel`: there are no parallel functions.
* `FurtherProofs.InstantonKnot.Model.isIrreducible_of_mem_configurationSpace`: the stabilisers of
  the connections are `±1`.
-/

open scoped ContDiff Manifold Quaternion Topology
open Metric Set SingularInstanton GaugeAnalysis.HopfFlat FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.InstantonKnot.Model

/-- A local diffeomorphism to the three-sphere parametrises a piece of it. -/
theorem exists_isPatch_of_isLocalDiffeomorphAt
    {F : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hF : IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ F 0)
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : U ∈ 𝓝 0) :
    ∃ P Φ O, ∃ r > 0, IsPatch P Φ O r ∧ ball 0 r ⊆ U ∧
      EqOn P (fun v => toQuaternion (F v)) (ball 0 r) := by
  obtain ⟨Ψ, h0, hΨ⟩ := hF
  let φ := Ψ.symm.toOpenPartialHomeomorph
  have hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ _ :=
    φ.mem_maximalAtlas_of_contMDiffOn Ψ.symm.contMDiffOn_toFun Ψ.symm.contMDiffOn_invFun
  have hq : F 0 ∈ φ.source := by
    rw [hΨ h0]
    exact Ψ.map_source' h0
  have hφ0 : φ (F 0) = 0 := by
    rw [hΨ h0]
    exact Ψ.left_inv' h0
  obtain ⟨P, Φ, O, r, hr, hP, h⟩ := exists_isPatch hφ hq
    ((φ.continuousAt hq).preimage_mem_nhds (hφ0.symm ▸ hU))
  refine ⟨P, Φ, O, r, hr, hP, fun v hv => ?_, fun v hv => ?_⟩ <;>
    obtain ⟨y, hy, hPy, hyv⟩ := h v hv <;> rw [hφ0, zero_add] at hyv
  · exact hyv ▸ hy.2
  · have h1 : v ∈ Ψ.source := hyv ▸ φ.map_source hy.1
    change P v = toQuaternion (F v)
    rw [hPy, hΨ h1, ← hyv]
    exact congrArg (fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => toQuaternion y)
      (φ.left_inv hy.1).symm

variable {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {A₀ B : Form} {G : Gram}
  {ξ : ℍ[ℝ] → ℍ[ℝ]}

/-- The cone over the complement is open. -/
theorem isOpen_cone : IsOpen (cone Γ) := by
  have h := isOpen_cone_inter Γ isOpen_univ
  simp only [inter_univ] at h
  exact h

/-- **Parallel functions** on the complement are intertwiners on the cone. -/
theorem isIntertwiner_radialForm (hξ : SmoothOn ξ Γ.complement)
    (hpar : ∀ a, ∀ x ∈ Γ.complement, frameDeriv a ξ x + (B a x * ξ x - ξ x * B a x) = 0) :
    IsIntertwiner (radialForm B) (radialForm B) (cone Γ) fun y => ξ (‖y‖⁻¹ • y) := by
  refine ⟨hξ, fun y w hy => ?_⟩
  have h0 (z : ℍ[ℝ]) (hz : z ∈ cone Γ) : z ≠ 0 := ne_zero_of_mem_cone (fun _ hx => hx.1) hz
  obtain ⟨Q, rfl⟩ : ∃ Q, w = y * Q := ⟨y⁻¹ * w, (mul_inv_cancel_left₀ (h0 y hy) w).symm⟩
  rw [fderiv_component (B := fun _ => ξ) (fun _ => hξ) isOpen_cone (fun z hz => ⟨h0 z hz, hz⟩) hy 0,
    radialForm_apply, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [coframe_mul a (h0 y hy), eq_neg_of_add_eq_zero_left (hpar a _ hy), neg_sub, smul_sub,
    mul_smul_comm, smul_mul_assoc]

/-- The monodromy depends only on the connection in the ball. -/
theorem IsLineMonodromy.congr
    {α β : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℍ[ℝ]} {b : Prop} {r : ℝ}
    {g₀ : EuclideanSpace ℝ (Fin 3) → ℍ[ℝ]} {g : ℝ → EuclideanSpace ℝ (Fin 3) → ℍ[ℝ]} {k : ℝ → ℍ[ℝ]}
    (h : IsLineMonodromy α b r g₀ g k) (hβ : EqOn β α (ball 0 r)) : IsLineMonodromy β b r g₀ g k :=
  have key {W : Set (EuclideanSpace ℝ (Fin 3))} {f : EuclideanSpace ℝ (Fin 3) → ℍ[ℝ]}
      (hW : W ⊆ ball 0 r) (hf : IsFrameAlong (.id ℝ _) α W f) : IsFrameAlong (.id ℝ _) β W f :=
    ⟨hf.contDiffOn, hf.norm_eq_one, fun x s hx => by rw [hβ (hW hx), hf.fderiv_eq x s hx]⟩
  ⟨key inter_subset_left h.slit, fun s => key inter_subset_left (h.side s), h.norm_eq_one, h.above,
    h.below⟩

/-- The connections in the configuration space take values in the imaginary quaternions. -/
private theorem re_eq_zero (hA₀ : IsSingularModel Γ A₀)
    (hB : B ∈ configurationSpace Γ.complement G A₀) (a : Fin 3) (x : ℍ[ℝ]) (hx : x ∈ Γ.complement) :
    (B a x).re = 0 := by
  rw [← sub_add_cancel (B a x) (A₀ a x), Quaternion.re_add, hA₀.2.1 a x hx, add_zero]
  exact (hB.2.2.1 x hx).2 a

/-- **Singular connections have no parallel functions**, since the arc runs between two components
of the link. -/
theorem eq_zero_of_parallel (hA₀ : IsSingularModel Γ A₀) (hG : IsOrbifoldMetric Γ G)
    (hB : B ∈ configurationSpace Γ.complement G A₀) (hξ : SmoothOn ξ Γ.complement)
    (hre : ∀ x ∈ Γ.complement, (ξ x).re = 0) (hpar : ∀ a, ∀ x ∈ Γ.complement,
      frameDeriv a ξ x + (B a x * ξ x - ξ x * B a x) = 0) {x : ℍ[ℝ]} (hx : x ∈ Γ.complement) :
    ξ x = 0 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hBre := re_eq_zero hA₀ hB
  have h1 : ∀ x ∈ Γ.complement, ‖x‖ = 1 := fun _ hx => hx.1
  -- a tube near the link, and coordinates near a thin torus in it
  obtain ⟨ε, hε, hmon⟩ := exists_isLineMonodromy_arc hA₀
  obtain ⟨ε', hε', hflat, -⟩ := hA₀.2.2
  have hτ : Continuous fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => toQuaternion p :=
    contDiff_toQuaternion.continuous.comp continuous_subtype_val
  obtain ⟨N, hN⟩ := Knot.Tube.exists_closedTube_subset_sphere Γ.link
    (U := (fun p => toQuaternion p) ⁻¹' thickening (min ε ε') Γ.singularSet)
    (isOpen_thickening.preimage hτ) (iUnion_subset fun i => by
      rintro _ ⟨t, rfl⟩
      exact self_subset_thickening (lt_min hε hε') _ (.inl ⟨i, t, rfl⟩))
  obtain ⟨i, hi⟩ := Γ.exists_torusCoordinates N
  obtain ⟨K, hK⟩ := exists_norm_alongCurve_meridian_le hG hB N i
  obtain ⟨F, hF, hF0, hper, hΓ, hmer⟩ := hi (min 1 ((8 * (|K| + 1))⁻¹ ^ 2)) (by positivity)
  let f (v : EuclideanSpace ℝ (Fin 3)) : ℍ[ℝ] := toQuaternion (F v)
  have hf : ContDiffOn ℝ ∞ f (ball 0 2) := contDiff_toQuaternion.comp_contDiffOn
    (contMDiffOn_iff_contDiffOn.1 (contMDiff_coe_sphere.comp_contMDiffOn hF))
  have hinj {p q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} :
      toQuaternion p = toQuaternion q ↔ q = p := by
    rw [toQuaternion_eq_symm, toQuaternion_eq_symm, EmbeddingLike.apply_eq_iff_eq, Subtype.coe_inj,
      eq_comm]
  have harc : IsArcPatch Γ f 2 :=
    ⟨fun i t hv h => (hΓ _ hv).1 (mem_iUnion.2 ⟨i, t, hinj.1 h⟩), fun hv =>
      (exists_congr fun s => and_congr_right fun _ => hinj).trans (hΓ _ hv).2⟩
  have hmaps : MapsTo f (ball 0 2 \ corner False) Γ.complement := fun v hv =>
    ⟨by simp [f, norm_toQuaternion], fun h => hv.2 ((harc.mem_iff hv.1).1 h)⟩
  have hth {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ ball 0 2) :
      f v ∈ thickening (min ε ε') Γ.singularSet := by
    obtain ⟨θ, w, -, hw, h⟩ := hmer v hv
    refine hN (mem_iUnion.2 ⟨i, (θ, w), ⟨trivial, mem_closedBall_zero_iff.2
      (hw.le.trans (min_le_left _ _))⟩, ?_⟩)
    simpa using (h 0).symm
  have hU : IsOpen (ball 0 2 \ corner False) := isOpen_ball_diff_corner
  have hfU : ContDiffOn ℝ ∞ f (ball 0 2 \ corner False) := hf.mono sdiff_subset
  have hfper {w : EuclideanSpace ℝ (Fin 3)} (hw : ∀ v, f (v + w) = f v)
      (v : EuclideanSpace ℝ (Fin 3)) : pullForm A₀ f (v + w) = pullForm A₀ f v := by
    rw [pullForm, pullForm, hw, ← fderiv_comp_add_right, funext hw]
  have hper₁ (v : EuclideanSpace ℝ (Fin 3)) : f (v + EuclideanSpace.single 1 2) = f v := by
    simp only [f, (hper v).1]
  have hper₂ (v : EuclideanSpace ℝ (Fin 3)) : f (v + EuclideanSpace.single 2 2) = f v := by
    simp only [f, (hper v).2]
  -- the two connections are close along the meridians
  have hclose {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ ball 0 2 \ corner False) :
      ‖pullForm B f v (EuclideanSpace.single 2 2) - pullForm A₀ f v (EuclideanSpace.single 2 2)‖ ≤
        1 / 4 := by
    obtain ⟨θ, w, hw0, hw, h⟩ := hmer v hv.1
    have hv' := hmaps hv
    have e0 : v + (0 : ℝ) • EuclideanSpace.single 2 2 = v := by simp
    have hℓ := ((hasDerivAt_id (0 : ℝ)).smul_const
      (EuclideanSpace.single (2 : Fin 3) (2 : ℝ))).const_add v
    have key (A : Form) := pullForm_curve (P := f) A hℓ (by
      rw [id, e0]
      exact (hfU.contDiffAt (hU.mem_nhds hv)).differentiableAt (by simp)) (by rw [id, e0, h1 _ hv'])
    simp only [id, one_smul, e0, Function.comp_def, f, h] at key
    have h2 := hK θ w hw0 (hw.le.trans (min_le_left _ _)) (by
      rwa [show N i (θ, w) = F v by simpa using (h 0).symm])
    have h3 : √‖w‖ ≤ (8 * (|K| + 1))⁻¹ :=
      Real.sqrt_le_iff.2 ⟨by positivity, hw.le.trans (min_le_right _ _)⟩
    have h4 : K * √‖w‖ ≤ 1 / 4 := by
      have h5 := mul_le_mul (le_abs_self K) h3 (Real.sqrt_nonneg _) (abs_nonneg K)
      refine h5.trans ?_
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      linarith [abs_nonneg K]
    refine (congrArg norm ?_).trans_le (h2.trans h4)
    rw [key, key]
    simp only [alongCurve, Pi.sub_apply, smul_sub]
    abel
  -- a small ball
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ ball 0 2 := mem_ball_self two_pos
  obtain ⟨P, Φ, O, r, hr, hP, hrU, hPf⟩ := exists_isPatch_of_isLocalDiffeomorphAt hF0
    (isOpen_ball.mem_nhds h0)
  obtain ⟨-, g₀, g, k, hg, hk⟩ := hmon hP hr ⟨fun i t hv => by
      rw [hPf hv]
      exact harc.link i t (hrU hv), fun hv => by
      rw [hPf hv]
      exact harc.arc (hrU hv)⟩ fun v hv => by
    rw [hPf hv]
    exact thickening_mono (min_le_left _ _) _ (hth (hrU hv))
  have hint := isIntertwiner_radialForm hξ hpar
  obtain ⟨v, hv, hv0⟩ := exists_eq_zero_of_periodic
    (isConnectionOn_pullForm isOpen_cone h1 hA₀.1 hU hfU hmaps hA₀.2.1)
    (fun v hv w w' => formCurvature_pullForm (isOpen_cone_inter Γ isOpen_thickening)
      (fun x hx => h1 x hx.1) (fun a => (hA₀.1 a).mono inter_subset_left) hU hfU
        (fun v hv => ⟨hmaps hv, thickening_mono (min_le_right _ _) _ (hth hv.1)⟩) hflat hv w w')
    (hfper hper₁) (hfper hper₂) hr hrU (hg.congr fun v hv => by
      rw [pullForm, pullForm, hPf hv,
        (hPf.eventuallyEq_of_mem (isOpen_ball.mem_nhds hv)).fderiv_eq]) hk
    (fun v hv w => re_radialForm hBre (mem_cone h1 (hmaps hv)) _) (fun v => hclose)
    (hint.comp isOpen_cone hU hfU (fun v hv => mem_cone h1 (hmaps hv)) (fun _ _ => rfl)
      fun _ _ => rfl)
    (fun v => by simp only [Function.comp_apply, hper₁])
    (fun v => by simp only [Function.comp_apply, hper₂])
    fun v hv => hre _ (mem_cone h1 (hmaps hv))
  -- the norm is constant
  have hb {y : ℍ[ℝ]} (hy : y ∈ Γ.complement) : y ∈ conePart Γ 0 2 :=
    mem_conePart hy (mem_ball_zero_iff.2 (hy.1.trans_lt one_lt_two))
  have hint' := hint.mono (W' := conePart Γ 0 2) inter_subset_right
  obtain ⟨c, hc⟩ := exists_inner_eq hint' hint' isOpen_conePart isPreconnected_conePart
    (fun y hy w => re_radialForm hBre hy.2 w) fun y hy w => re_radialForm hBre hy.2 w
  have h2 := (hc _ (hb hx)).trans (hc _ (hb (hmaps hv))).symm
  rw [Function.comp_apply] at hv0
  rw [hv0, inner_zero_left, inner_self_eq_zero, hx.1, inv_one, one_smul] at h2
  exact h2

/-- **There are no reducible connections** in the configuration space of a singular model. -/
theorem isIrreducible_of_mem_configurationSpace (hA₀ : IsSingularModel Γ A₀)
    (hG : IsOrbifoldMetric Γ G) (hB : B ∈ configurationSpace Γ.complement G A₀) :
    IsIrreducible Γ.complement B := by
  intro g hg hfix
  have hpar (a : Fin 3) (x : ℍ[ℝ]) (hx : x ∈ Γ.complement) :
      frameDeriv a g x + (B a x * g x - g x * B a x) = 0 := by
    rw [frameDeriv_eq_of_gaugeTransform_eq (norm_ne_zero_iff.1 (by simp [hg.2 x hx])) (hfix a x hx)]
    abel
  -- the real part is constant
  obtain ⟨c, hc⟩ := exists_inner_eq ((isIntertwiner_radialForm hg.1 hpar).mono inter_subset_right)
    (v := fun _ => 1) ⟨contDiffOn_const, fun x w _ => by simp⟩ isOpen_conePart
    (isPreconnected_conePart (R := 2)) (fun y hy w => re_radialForm (re_eq_zero hA₀ hB) hy.2 w)
    fun y hy w => re_radialForm (re_eq_zero hA₀ hB) hy.2 w
  have hgc (x : ℍ[ℝ]) (hx : x ∈ Γ.complement) : g x = c := by
    have hgr (x : ℍ[ℝ]) (hx : x ∈ Γ.complement) : (g x).re = c := by
      simpa [Quaternion.inner_def, hx.1] using hc x (mem_conePart hx
        (mem_ball_zero_iff.2 (hx.1.trans_lt one_lt_two)))
    refine sub_eq_zero.1 (eq_zero_of_parallel hA₀ hG hB (ξ := fun x => g x - c)
      (ContDiffOn.sub hg.1 contDiffOn_const) (fun x hx => by simp [hgr x hx]) (fun a x hx => ?_) hx)
    rw [← hpar a x hx, frameDeriv, deriv_sub_const, frameDeriv]
    simp [mul_sub, sub_mul, Quaternion.coe_commutes]
  rcases eq_or_ne c 1 with rfl | h1
  · exact .inl fun x hx => by simp [hgc x hx]
  · refine .inr fun x hx => ?_
    have h2 := hg.2 x hx
    rw [hgc x hx, Quaternion.norm_coe] at h2
    simp [hgc x hx, ((abs_eq zero_le_one).1 h2).resolve_left h1]

end FurtherProofs.InstantonKnot.Model
