/-
Flat connections on a shell about a circle.
-/
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.Density
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.CirclePath
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.TubeSections
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.TubeForm
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.RadialGauge
import Canon.Lemmas.FurtherProofs.PropertyP.Parallel.SimplyConnected

/-!
# Flat connections on a shell about a circle

The space of the coordinates of a flat tube is simply connected, also if the part near the axis is
missing.  So a flat connection has a parallel frame in the coordinates, which changes by the
holonomy along the period.  Two flat connections are isomorphic over the tube if their holonomies
around one circle are conjugate.

## Main results

* `FurtherProofs.InstantonKnot.isSimplyConnected_tubeDomain`: the space of the coordinates.
* `FurtherProofs.InstantonKnot.FlatTube.exists_gaugeTransform_eq_of_holonomy`: flat connections
  over a part of the tube.
* `FurtherProofs.InstantonKnot.FlatTube.exists_gaugeTransform_eq`: connections on the manifold
  which are flat over the tube.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Metric Manifold FurtherProofs.PropertyP FurtherProofs.PropertyP.Local

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- **The space of the coordinates of a tube** is simply connected. -/
theorem isSimplyConnected_tubeDomain {σ ρ : ℝ} (h : (tubeDomain σ ρ).Nonempty) :
    IsSimplyConnected (tubeDomain σ ρ) := by
  obtain ⟨v, hv⟩ := h
  rcases lt_or_ge σ 0 with hσ | hσ
  · have h1 : tubeDomain σ ρ = univ ×ˢ ball 0 ρ := by
      ext w
      simpa [tubeDomain] using fun _ => hσ.trans_le (norm_nonneg _)
    have h2 : Convex ℝ (tubeDomain σ ρ) := h1 ▸ convex_univ.prod (convex_ball 0 ρ)
    have := h2.contractibleSpace ⟨v, hv⟩
    exact SimplyConnectedSpace.ofContractible _
  · have h0 (w : tubeDomain σ ρ) : ‖w.1.2‖ ≠ 0 := (hσ.trans_lt w.2.1).ne'
    have h1 (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Ioo σ ρ × ℝ) :
        ‖(p.2.1 : ℝ) • (p.1 : EuclideanSpace ℝ (Fin 3))‖ = p.2.1 := by
      rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (hσ.trans p.2.1.2.1.le)]
    let e : tubeDomain σ ρ ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Ioo σ ρ × ℝ :=
      { toFun := fun w => (⟨‖w.1.2‖⁻¹ • w.1.2, by simp [norm_smul, h0]⟩, ⟨‖w.1.2‖, w.2⟩, w.1.1)
        invFun := fun p => ⟨(p.2.2, (p.2.1 : ℝ) • (p.1 : EuclideanSpace ℝ (Fin 3))), by
          rw [tubeDomain, mem_ofPred_eq, h1]
          exact p.2.1.2⟩
        left_inv := fun w => Subtype.ext (Prod.ext rfl (smul_inv_smul₀ (h0 w) _))
        right_inv := fun p => by
          refine Prod.ext (Subtype.ext ?_) (Prod.ext (Subtype.ext (h1 p)) rfl)
          show ‖(p.2.1 : ℝ) • (p.1 : EuclideanSpace ℝ (Fin 3))‖⁻¹ • _ = _
          rw [h1, inv_smul_smul₀ (hσ.trans_lt p.2.1.2.1).ne']
        continuous_toFun := by fun_prop (disch := exact h0)
        continuous_invFun := by fun_prop }
    have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
    have := (convex_Ioo σ ρ).contractibleSpace ⟨_, hv⟩
    have : SimplyConnectedSpace (Ioo σ ρ × ℝ) := SimplyConnectedSpace.prod
    have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Ioo σ ρ × ℝ) :=
      SimplyConnectedSpace.prod
    exact e.toHomotopyEquiv.simplyConnectedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- A connection near a point extends to the manifold. -/
theorem QuaternionBundle.exists_isConnection_eventuallyEq [T2Space M] {n : ℕ}
    {T : MetricFrame I M n} {F : QuaternionBundle T} {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {x : M}
    (hA : ∀ᶠ y in 𝓝 x, F.forms.IsSmoothAt A y ∧ ∀ i, (A y i).re = 0) :
    ∃ A', F.IsConnection A' ∧ A' =ᶠ[𝓝 x] A := by
  obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.1 hA
  refine ⟨fun y => f y • A y, ⟨MetricBundle.isSmooth_iff.2 fun y => ?_, fun y i => ?_⟩, ?_⟩
  · by_cases hy : y ∈ tsupport f
    · exact (hf hy).1.smul f.contMDiff.contMDiffAt
    · refine (MetricBundle.isSmooth_zero.isSmoothAt y).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hy] with z hz
      rw [hz, Pi.zero_apply, zero_smul, Pi.zero_apply]
  · by_cases hy : y ∈ tsupport f
    · simp [(hf hy).2 i]
    · simp [image_eq_zero_of_notMem_tsupport hy]
  · filter_upwards [f.eventuallyEq_one] with y hy
    rw [hy, Pi.one_apply, one_smul]

/-- A form without curvature on the coordinate vectors is flat. -/
theorem formCurvature_eq_zero {α : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ]}
    {x : EuclideanSpace ℝ (Fin 4)} (h : curvatureSq α x = 0) (s s' : EuclideanSpace ℝ (Fin 4)) :
    formCurvature α x s s' = 0 := by
  have h1 (i j) : ‖formCurvature α x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖ ≤ 0 :=
    (pow_eq_zero_iff two_ne_zero).1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _).1 h i
        (Finset.mem_univ i)) j (Finset.mem_univ j)) |>.le
  have h2 (j) : ‖formCurvature α x s (EuclideanSpace.single j 1)‖ ≤ 0 := by
    simpa using norm_formCurvature_le (fun i => h1 i j) s
  have h3 := norm_formCurvature_le (A := α) (y := x) (w := s) (C := 0)
    (fun j => by rw [formCurvature_swap, norm_neg]; exact h2 j) s'
  rw [formCurvature_swap, neg_eq_zero]
  simpa using h3

namespace FlatTube

variable {T : MetricFrame I M 4} {ℓ c σ ρ σ' ρ' : ℝ} (U : FlatTube T ℓ c σ ρ)
  {F : QuaternionBundle T} {A B : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]}
  {v : ℝ × EuclideanSpace ℝ (Fin 3)}
  {x : EuclideanSpace ℝ (Fin 4)} {q : ℍ[ℝ]}

omit [FiniteDimensional ℝ E] in
/-- The form depends on the connection near a point only. -/
theorem form_eventuallyEq (hx : tubePoint x ∈ tubeDomain σ ρ)
    (h : A =ᶠ[𝓝 (U.map (tubePoint x))] B) : U.form F A =ᶠ[𝓝 x] U.form F B := by
  filter_upwards [(U.contMDiffAt_map_tubePoint hx).continuousAt.eventually h] with y hy
  simp only [form, hy]

/-- **The form of a flat connection** on a part of the tube. -/
theorem isFlat_form [BoundarylessManifold I M] [T2Space M] (hℓ : 0 < ℓ)
    (hs : tubeDomain σ' ρ' ⊆ tubeDomain σ ρ)
    (hA : ∀ v ∈ tubeDomain σ' ρ', F.forms.IsSmoothAt A (U.map v) ∧
      ∀ i, (A (U.map v) i).re = 0 ∧ ∀ j, F.curvature A i j (U.map v) = 0) :
    IsConnectionOn (U.form F A) (tubePoint ⁻¹' tubeDomain σ' ρ') ∧
      ∀ x ∈ tubePoint ⁻¹' tubeDomain σ' ρ', ∀ s s', formCurvature (U.form F A) x s s' = 0 := by
  have key (x) (hx : tubePoint x ∈ tubeDomain σ' ρ') : ContDiffAt ℝ ∞ (U.form F A) x ∧
      (∀ s, (U.form F A x s).re = 0) ∧ ∀ s s', formCurvature (U.form F A) x s s' = 0 := by
    have h1 : Filter.map U.map (𝓝 (tubePoint x)) = 𝓝 (U.map (tubePoint x)) :=
      (IsLocalDiffeomorphOn.isLocalHomeomorphOn (s := tubeDomain σ ρ)
        fun v => U.isLocalDiffeomorphAt_map hℓ v.2).map_nhds_eq (hs hx)
    obtain ⟨A', hA', h2⟩ := F.exists_isConnection_eventuallyEq (A := A) (x := U.map (tubePoint x))
      (by
        rw [← h1, Filter.eventually_map]
        filter_upwards [(isOpen_tubeDomain σ' ρ').mem_nhds hx] with v hv
        exact ⟨(hA v hv).1, fun i => ((hA v hv).2 i).1⟩)
    have h3 := U.form_eventuallyEq (F := F) (hs hx) h2
    have h4 := U.isConnectionOn_form hA'
    refine ⟨(h4.contDiffOn.contDiffAt ((isOpen_preimage_tubeDomain σ ρ).mem_nhds
      (hs hx))).congr_of_eventuallyEq h3.symm, fun s => h3.eq_of_nhds ▸ h4.re x s (hs hx), ?_⟩
    have h5 : curvatureSq (U.form F A') x = 0 := by
      have h6 := F.two_mul_energyDensity A' (U.map (tubePoint x))
      simp only [QuaternionBundle.curvature_congr h2, ((hA _ hx).2 _).2, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero] at h6
      rw [U.curvatureSq_form hA' (hs hx), mul_right_comm, h6, zero_mul]
    intro s s'
    rw [formCurvature, h3.symm.fderiv_eq, h3.symm.eq_of_nhds]
    exact formCurvature_eq_zero h5 s s'
  exact ⟨⟨fun x hx => (key x hx).1.contDiffWithinAt, fun x s hx => (key x hx).2.1 s⟩,
    fun x hx => (key x hx).2.2⟩

/-- **Parallel frames and the holonomy.** -/
theorem frame_add_period (hs : tubeDomain σ' ρ' ⊆ tubeDomain σ ρ)
    (hα : IsConnectionOn (U.form F A) (tubePoint ⁻¹' tubeDomain σ' ρ'))
    {u : EuclideanSpace ℝ (Fin 4) → ℍ[ℝ]}
    (hu : IsFrameAlong (.id ℝ _) (U.form F A) (tubePoint ⁻¹' tubeDomain σ' ρ') u)
    (hx : tubePoint x ∈ tubeDomain σ' ρ') :
    u (x + EuclideanSpace.single 0 ℓ) = U.holonomy F A (U.map (tubePoint x)) * u x := by
  have hO := isOpen_preimage_tubeDomain σ' ρ'
  have hl (s : ℝ) : x + EuclideanSpace.single 0 s ∈ tubePoint ⁻¹' tubeDomain σ' ρ' := by
    rw [mem_preimage, tubePoint_add_single]
    exact hx
  let b (s : ℝ) := U.form F A (x + EuclideanSpace.single 0 s) (EuclideanSpace.single 0 1)
  have hb : F.alongCurve U.gauge A (fun s => U.map ((tubePoint x).1 + s, (tubePoint x).2)) = b := by
    funext s
    rw [U.alongCurve_eq (hs hx)]
    show _ = U.form F A _ _
    rw [U.form_single (hs (hl s)), QuaternionBundle.localForm_eq]
    simp only [tubePoint_add_single]
  have hd (s : ℝ) : HasDerivAt (fun s : ℝ => x + EuclideanSpace.single 0 s)
      (EuclideanSpace.single 0 1) s := by
    have h1 (s : ℝ) : EuclideanSpace.single (0 : Fin 4) s = s • EuclideanSpace.single 0 1 := by
      ext i
      simp
    simpa [← h1] using
      ((hasDerivAt_id s).smul_const (EuclideanSpace.single (0 : Fin 4) (1 : ℝ))).const_add x
  have hbi : IsImaginaryPath b := ⟨(hα.contDiffOn.continuousOn.comp_continuous
    (continuous_iff_continuousAt.2 fun s => (hd s).continuousAt) hl).clm_apply continuous_const,
      fun s => hα.re _ _ (hl s)⟩
  have h1 := hbi.eq_transport_mul (u := fun s => u (x + EuclideanSpace.single 0 s))
    (fun s => ?_) ℓ
  · have h2 : EuclideanSpace.single (0 : Fin 4) (0 : ℝ) = 0 := by
      ext i
      simp
    rw [U.holonomy_map (hs hx), hb]
    simpa [h2] using h1
  · have h2 := ((hu.contDiffOn.contDiffAt (hO.mem_nhds (hl s))).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt s (hd s)
    exact h2.congr_deriv (hu.fderiv_eq _ _ (hl s))

/-- A parallel frame over a part of the tube is periodic up to a constant. -/
theorem frame_add_period_eq_mul (hs : tubeDomain σ' ρ' ⊆ tubeDomain σ ρ)
    (hα : IsConnectionOn (U.form F A) (tubePoint ⁻¹' tubeDomain σ' ρ'))
    {u : EuclideanSpace ℝ (Fin 4) → ℍ[ℝ]}
    (hu : IsFrameAlong (.id ℝ _) (U.form F A) (tubePoint ⁻¹' tubeDomain σ' ρ') u)
    (hx : tubePoint x ∈ tubeDomain σ' ρ') {y : EuclideanSpace ℝ (Fin 4)}
    (hy : tubePoint y ∈ tubeDomain σ' ρ') : u (y + EuclideanSpace.single 0 ℓ) =
      u y * (star (u x) * (U.holonomy F A (U.map (tubePoint x)) * u x)) := by
  have hO := isOpen_preimage_tubeDomain σ' ρ'
  have hl {y} (hy : y ∈ tubePoint ⁻¹' tubeDomain σ' ρ') :
      y + EuclideanSpace.single 0 ℓ ∈ tubePoint ⁻¹' tubeDomain σ' ρ' := by
    rw [mem_preimage, tubePoint_add_single]
    exact hy
  have h1 : IsFrameAlong (.id ℝ _) (U.form F A) (tubePoint ⁻¹' tubeDomain σ' ρ')
      fun y => u (y + EuclideanSpace.single 0 ℓ) := by
    refine ⟨hu.contDiffOn.comp (contDiff_id.add contDiff_const).contDiffOn fun y => hl,
      fun y hy => hu.norm_eq_one _ (hl hy), fun y s hy => ?_⟩
    rw [fderiv_comp_add_right, hu.fderiv_eq _ s (hl hy), U.form_add_period (hs hy)]
  have h2 := hu.eq_mul_of_isPreconnected hα hO h1 (x := 0) hO
    (tubeEquiv.toHomeomorph.isSimplyConnected_preimage.2
      (isSimplyConnected_tubeDomain ⟨_, hx⟩)).isPathConnected.isConnected.isPreconnected
    (fun s hs => by simpa using hs) hx hy
  simpa [U.frame_add_period hs hα hu hx] using h2

/-- **Flat forms with conjugate holonomies** around one circle are transforms of each other. -/
theorem exists_gaugeForm_eq [BoundarylessManifold I M] [T2Space M] (hℓ : 0 < ℓ)
    (hs : tubeDomain σ' ρ' ⊆ tubeDomain σ ρ)
    (hA : ∀ v ∈ tubeDomain σ' ρ', F.forms.IsSmoothAt A (U.map v) ∧
      ∀ i, (A (U.map v) i).re = 0 ∧ ∀ j, F.curvature A i j (U.map v) = 0)
    (hB : ∀ v ∈ tubeDomain σ' ρ', F.forms.IsSmoothAt B (U.map v) ∧
      ∀ i, (B (U.map v) i).re = 0 ∧ ∀ j, F.curvature B i j (U.map v) = 0)
    (hx : tubePoint x ∈ tubeDomain σ' ρ') (hq : ‖q‖ = 1)
    (h : q * U.holonomy F B (U.map (tubePoint x)) = U.holonomy F A (U.map (tubePoint x)) * q) :
    ∃ w : EuclideanSpace ℝ (Fin 4) → ℍ[ℝ], w x = q ∧
      ∀ y ∈ tubePoint ⁻¹' tubeDomain σ' ρ', ContDiffAt ℝ ∞ w y ∧ ‖w y‖ = 1 ∧
        gaugeForm w (U.form F A) y = U.form F B y ∧ w (y + EuclideanSpace.single 0 ℓ) = w y := by
  obtain ⟨hα, hα0⟩ := U.isFlat_form hℓ hs hA
  obtain ⟨hβ, hβ0⟩ := U.isFlat_form hℓ hs hB
  have hO := isOpen_preimage_tubeDomain σ' ρ'
  have hc := tubeEquiv.toHomeomorph.isSimplyConnected_preimage.2
    (isSimplyConnected_tubeDomain ⟨_, hx⟩)
  obtain ⟨a, ha⟩ := exists_isFrameAlong_of_isSimplyConnected hα hO hc hα0
  obtain ⟨b, hb⟩ := exists_isFrameAlong_of_isSimplyConnected hβ hO hc hβ0
  have h1 {u : ℍ[ℝ]} (hu : ‖u‖ = 1) : u * star u = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hu, one_mul,
      Quaternion.coe_one]
  have ha1 := h1 (ha.norm_eq_one x hx)
  have hb1 := h1 (hb.norm_eq_one x hx)
  refine ⟨fun y => a y * (star (a x) * q * b x) * star (b y), ?_, fun y hy => ⟨?_, ?_, ?_, ?_⟩⟩
  · simp only [mul_assoc, hb1, mul_one]
    rw [← mul_assoc, ha1, one_mul]
  · exact ((ha.contDiffOn.contDiffAt (hO.mem_nhds hy)).mul contDiffAt_const).mul
      (conjugation.contDiff.contDiffAt.comp y (hb.contDiffOn.contDiffAt (hO.mem_nhds hy)))
  · simp [ha.norm_eq_one x hx, hb.norm_eq_one x hx, ha.norm_eq_one y hy, hb.norm_eq_one y hy, hq]
  · have hw1 : a y * (star (a x) * q * b x) * star (b y) ≠ 0 := norm_ne_zero_iff.1 (by
      simp [ha.norm_eq_one x hx, hb.norm_eq_one x hx, ha.norm_eq_one y hy, hb.norm_eq_one y hy, hq])
    ext1 s
    have h2 {u : EuclideanSpace ℝ (Fin 4) → ℍ[ℝ]} (hu : ContDiffOn ℝ ∞ u _) :=
      ((hu.contDiffAt (hO.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
    have h3 : fderiv ℝ (fun y => a y * (star (a x) * q * b x) * star (b y)) y = _ :=
      (((h2 ha.contDiffOn).mul_const' (star (a x) * q * b x)).mul'
        (conjugation.hasFDerivAt.comp y (h2 hb.contDiffOn))).fderiv
    have h4 : fderiv ℝ a y s = -(U.form F A y s * a y) := ha.fderiv_eq y s hy
    have h5 : fderiv ℝ b y s = -(U.form F B y s * b y) := hb.fderiv_eq y s hy
    have h6 (z : ℍ[ℝ]) : conjugation z = star z := rfl
    rw [gaugeForm_apply, h3]
    simp only [add_apply, smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op, ContinuousLinearMap.comp_apply, Function.comp_apply, h4, h5, h6]
    rw [star_neg, star_mul, Quaternion.star_eq_neg.2 (hβ.re y s hy)]
    generalize star (a x) * q * b x = k at hw1 ⊢
    have h7 : a y * k * -(star (b y) * -U.form F B y s) + -(U.form F A y s * a y) * k * star (b y) =
        a y * k * star (b y) * U.form F B y s - U.form F A y s * (a y * k * star (b y)) := by
      noncomm_ring
    rw [h7, mul_assoc, ← mul_add, add_sub_cancel, inv_mul_cancel_left₀ hw1]
  · have h2 := U.frame_add_period_eq_mul hs hα ha hx hy
    have h3 := U.frame_add_period_eq_mul hs hβ hb hx hy
    have h4 := congrArg norm (U.frame_add_period hs hβ hb hx)
    rw [norm_mul, hb.norm_eq_one x hx, mul_one, hb.norm_eq_one _ (by
      rw [mem_preimage, tubePoint_add_single]
      exact hx)] at h4
    dsimp only
    rw [h2, h3]
    set p := U.holonomy F A (U.map (tubePoint x))
    set p' := U.holonomy F B (U.map (tubePoint x))
    have e1 (z) : a x * (star (a x) * z) = z := by rw [← mul_assoc, ha1, one_mul]
    have e2 (z) : b x * (star (b x) * z) = z := by rw [← mul_assoc, hb1, one_mul]
    have e3 (z) : p * (q * (star p' * z)) = q * z := by
      rw [← mul_assoc p, ← h, mul_assoc, ← mul_assoc p', h1 h4.symm, one_mul]
    simp only [star_mul, star_star, mul_assoc, e1, e2, e3]

/-- A connection is determined by its form. -/
theorem eq_of_form_eq (hc : c ≠ 0) (hx : tubePoint x ∈ tubeDomain σ ρ)
    (h : U.form F A x = U.form F B x) : A (U.map (tubePoint x)) = B (U.map (tubePoint x)) := by
  let p : T.piece U.gauge := ⟨U.map (tubePoint x), U.map_mem hx⟩
  have h1 (i) : F.localForm U.gauge A i p = F.localForm U.gauge B i p := by
    refine smul_right_injective _ hc ?_
    show c • _ = c • _
    rw [← U.form_single hx i, h, U.form_single hx i]
  rw [← QuaternionBundle.ofLocalForm_localForm (F := F) (A := A) p,
    ← QuaternionBundle.ofLocalForm_localForm (F := F) (A := B) p]
  simp only [QuaternionBundle.ofLocalForm, dif_pos p.2, h1]

/-- **Flat connections on a shell about a circle** are isomorphic if their holonomies around one
parallel circle are conjugate. -/
theorem exists_gaugeTransform_eq_of_holonomy [BoundarylessManifold I M] [T2Space M] (hℓ : 0 < ℓ)
    (hs : tubeDomain σ' ρ' ⊆ tubeDomain σ ρ)
    (hA : ∀ v ∈ tubeDomain σ' ρ', F.forms.IsSmoothAt A (U.map v) ∧
      ∀ i, (A (U.map v) i).re = 0 ∧ ∀ j, F.curvature A i j (U.map v) = 0)
    (hB : ∀ v ∈ tubeDomain σ' ρ', F.forms.IsSmoothAt B (U.map v) ∧
      ∀ i, (B (U.map v) i).re = 0 ∧ ∀ j, F.curvature B i j (U.map v) = 0)
    (hv : v ∈ tubeDomain σ' ρ') (hq : ‖q‖ = 1)
    (h : q * U.holonomy F B (U.map v) = U.holonomy F A (U.map v) * q) :
    ∃ w : M → ℍ[ℝ], F.read U.gauge w (U.map v) = q ∧ ∀ v ∈ tubeDomain σ' ρ',
      F.IsSmoothAt w (U.map v) ∧ ‖w (U.map v)‖ = 1 ∧
        F.gaugeTransform w A (U.map v) = B (U.map v) := by
  have hO := isOpen_tubeDomain σ' ρ'
  obtain ⟨W, hW0, hW⟩ := U.exists_gaugeForm_eq hℓ hs hA hB (x := tubeEquiv.symm v)
    (by rwa [tubePoint_tubeEquiv_symm]) hq (by rwa [tubePoint_tubeEquiv_symm])
  have hW' (v) (hv : v ∈ tubeDomain σ' ρ') := hW (tubeEquiv.symm v) (by
    rwa [mem_preimage, tubePoint_tubeEquiv_symm])
  let g (y : M) : ℍ[ℝ] := W (tubeEquiv.symm (U.coord y))
  have hg (v) (hv : v ∈ tubeDomain σ' ρ') : g (U.map v) = W (tubeEquiv.symm v) := by
    obtain ⟨-, -, h1, n, h2⟩ := U.coord_map (hs hv)
    have h3 : Function.Periodic (fun s => W (tubeEquiv.symm (v.1 + s, v.2))) ℓ := fun s => by
      have h4 := (hW' (v.1 + s, v.2) hv).2.2.2
      rwa [← tubeEquiv_symm_add, add_assoc] at h4
    have h4 := h3.int_mul n 0
    rw [zero_add, add_zero] at h4
    show W (tubeEquiv.symm (U.coord (U.map v))) = _
    rw [← h4, ← h1, ← h2]
  obtain ⟨w, hw⟩ : ∃ w, F.read U.gauge w = g :=
    ⟨F.ofGauge U.gauge univ g, funext fun y => F.read_ofGauge fun h => (h (mem_univ y)).elim⟩
  refine ⟨w, by rw [hw, hg v hv, hW0], fun v hv => ?_⟩
  obtain ⟨h1, h2, h3, -⟩ := hW' v hv
  have h4 : F.IsSmoothAt w (U.map v) := by
    rw [MetricBundle.isSmoothAt_iff (U.map_mem (hs hv)), hw]
    refine U.contMDiffAt_of_comp_map hℓ (hs hv) ((h1.comp v
      tubeEquiv.symm.contDiff.contDiffAt).congr_of_eventuallyEq ?_)
    filter_upwards [hO.mem_nhds hv] with z hz using hg z hz
  have h5 : ‖w (U.map v)‖ = 1 := ((F.turn U.gauge (U.map v)).norm_map _).symm.trans
    ((congrArg norm ((congrFun hw _).trans (hg v hv))).trans h2)
  have hv' : tubePoint (tubeEquiv.symm v) ∈ tubeDomain σ ρ := by
    rw [tubePoint_tubeEquiv_symm]
    exact hs hv
  have h6 := U.eq_of_form_eq (F := F) (A := F.gaugeTransform w A) (B := B)
    (U.scale_ne_zero hℓ (hs hv)) hv' (by
      rw [U.form_gaugeTransform hv' (by rwa [tubePoint_tubeEquiv_symm])
        (norm_ne_zero_iff.1 (by rw [tubePoint_tubeEquiv_symm, h5]; simp)), ← h3]
      have h6 : (fun y => F.read U.gauge w (U.map (tubePoint y))) =ᶠ[𝓝 (tubeEquiv.symm v)] W := by
        filter_upwards [(isOpen_preimage_tubeDomain σ' ρ').mem_nhds (by
          rwa [mem_preimage, tubePoint_tubeEquiv_symm])] with y hy
        rw [hw, hg _ hy, ← tubeEquiv_apply, tubeEquiv.symm_apply_apply]
      ext1 s
      rw [gaugeForm_apply, gaugeForm_apply, h6.fderiv_eq, h6.eq_of_nhds])
  rw [tubePoint_tubeEquiv_symm] at h6
  exact ⟨h4, h5, h6⟩

/-- **Connections which are flat on a shell about a circle** are isomorphic there if their
holonomies around one parallel circle are conjugate. -/
theorem exists_gaugeTransform_eq [BoundarylessManifold I M] [T2Space M] (hℓ : 0 < ℓ)
    (hA : F.IsConnection A) (hB : F.IsConnection B)
    (hA0 : ∀ v ∈ tubeDomain σ ρ, ∀ i j, F.curvature A i j (U.map v) = 0)
    (hB0 : ∀ v ∈ tubeDomain σ ρ, ∀ i j, F.curvature B i j (U.map v) = 0)
    (hv : v ∈ tubeDomain σ ρ) (hq : ‖q‖ = 1)
    (h : q * U.holonomy F B (U.map v) = U.holonomy F A (U.map v) * q) :
    ∃ w : M → ℍ[ℝ], F.read U.gauge w (U.map v) = q ∧ ∀ v ∈ tubeDomain σ ρ,
      F.IsSmoothAt w (U.map v) ∧ ‖w (U.map v)‖ = 1 ∧ F.gaugeTransform w A (U.map v) = B (U.map v) :=
  U.exists_gaugeTransform_eq_of_holonomy hℓ subset_rfl
    (fun v hv => ⟨hA.1.isSmoothAt _, fun i => ⟨hA.2 _ i, hA0 v hv i⟩⟩)
    (fun v hv => ⟨hB.1.isSmoothAt _, fun i => ⟨hB.2 _ i, hB0 v hv i⟩⟩) hv hq h

end FlatTube

end FurtherProofs.InstantonKnot
