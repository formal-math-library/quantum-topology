/-
Fields on an open book with known orbits: the turn of the pages and a pull to the binding.
-/
import Canon.Lemmas.Analysis.SmoothFlow
import Canon.Lemmas.Knot.CoreGeneralPosition
import Canon.Lemmas.FurtherProofs.ContactClass.PageFunction.Proofs.SmoothTurn

/-!
# Fields with known orbits

The velocity of a smooth turn of the pages of an open book and a radial field in a tube about the
binding commute.  So the orbits of their combinations are known: they turn with the pages, and in
the tube the distance to the binding changes by a factor with a bound.

## Main results

* `FurtherProofs.ContactClass.exists_discField`: fields along the discs of a tube.
* `FurtherProofs.ContactClass.IsSmoothTurn.exists_controlFields`: the two fields and the orbits.
-/

noncomputable section

open Set Function Filter Metric
open scoped Manifold ContDiff Topology

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- A curve in a disc of a tube has the image of its velocity as velocity. -/
theorem hasMFDerivAt_disc {n : ℕ} {L : Knot.Link (𝓡 3) M n} (T : Knot.Tube L) (i : Fin n)
    (s : ℝ) {v : ℝ → ℂ} {v' w : ℂ} {t : ℝ} (hv : HasDerivAt v v' t) (hw : v t = w) :
    HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (fun u => T i (s, v u)) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (s, w) ((0 : ℝ), v'))) := by
  subst hw
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℂ) (fun u => (s, v u)) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight ((0 : ℝ), v')) :=
    ((hasDerivAt_const t s).prodMk hv).hasFDerivAt.hasMFDerivAt
  exact ((((T.contMDiff_self i).mdifferentiableAt (by simp)).hasMFDerivAt).comp t
    h1).congr_mfderiv (ContinuousLinearMap.ext_ring
      (map_smul (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (s, v t)) (1 : ℝ) ((0 : ℝ), v')))

/-- **Fields along the discs of a tube.**  A field on the plane that vanishes off the unit disc
gives a smooth field on the manifold, along the discs of the tube. -/
theorem exists_discField [IsManifold (𝓡 3) ∞ M] [T2Space M] {L : Knot.Link (𝓡 3) M 1}
    (T : Knot.Tube L) {V : ℂ → ℂ} (hV : ContDiff ℝ ∞ V) (h0 : ∀ w, 1 ≤ ‖w‖ → V w = 0) :
    ∃ E : (x : M) → TangentSpace (𝓡 3) x,
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, E x⟩ : TangentBundle (𝓡 3) M)) ∧
        (∀ p : ℝ × ℂ, E (T 0 p) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) p ((0 : ℝ), V p.2)) ∧
          ∀ x ∉ T.openTube, E x = 0 := by
  let f : ℝ × ℂ → EuclideanSpace ℝ (Fin 3) := fun p =>
    mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) p ((0 : ℝ), V p.2)
  have hf : FactorsThrough f (T 0) := fun p q hpq => by
    obtain ⟨-, hw, k, hk⟩ := T.injective (s := p.1) (w := p.2) (t := q.1) (w' := q.2) hpq
    have hd : ∀ p : ℝ × ℂ, HasDerivAt (fun u : ℝ => p.2 + u * V p.2) (V p.2) 0 := fun p => by
      have := (((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const (V p.2)).const_add p.2
      simpa using this
    have h1 := hasMFDerivAt_disc T 0 p.1 (hd p) (w := p.2) (by simp)
    have h2 := hasMFDerivAt_disc T 0 q.1 (hd q) (w := q.2) (by simp)
    have h3 : (fun u : ℝ => T 0 (p.1, p.2 + u * V p.2)) = fun u : ℝ => T 0 (q.1, q.2 + u * V q.2) :=
      funext fun u => T.apply_eq_iff.2 ⟨rfl, by rw [hw], k, hk⟩
    rw [h3] at h1
    have h4 : (1 : ℝ) • f p = (1 : ℝ) • f q :=
      DFunLike.congr_fun (hasMFDerivAt_unique h1 h2) (1 : ℝ)
    rwa [one_smul, one_smul] at h4
  let E : (x : M) → TangentSpace (𝓡 3) x := fun x => extend (T 0) f 0 x
  have hE : ∀ p, E (T 0 p) = f p := fun p => hf.extend_apply _ _
  have hE0 : ∀ x ∉ T.openTube, E x = 0 := fun x hx => by
    by_cases hx' : x ∈ range (T 0)
    · obtain ⟨p, rfl⟩ := hx'
      have h1 : V p.2 = 0 := h0 _ (not_lt.1 fun h => hx (T.apply_mem_openTube_iff.2 h))
      refine (hE p).trans ?_
      show mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) p ((0 : ℝ), V p.2) = 0
      rw [h1]
      exact map_zero _
    · exact extend_apply' _ _ _ hx'
  refine ⟨E, fun x => ?_, hE, hE0⟩
  by_cases hx : x ∈ T.closedTube
  · obtain ⟨i, p, -, rfl⟩ := mem_iUnion.1 hx
    obtain rfl := Subsingleton.elim i 0
    have hp := T.isLocalDiffeomorphAt_self 0 p
    have hW : ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ).tangent ∞ fun p : ℝ × ℂ =>
        (⟨p, ((0 : ℝ), V p.2)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ)) :=
      contMDiff_vectorSpace_iff_contDiff.2 (contDiff_const.prodMk (hV.comp contDiff_snd))
    have h1 := ((T.contMDiff_self 0).contMDiff_tangentMap (m := ∞) le_rfl).comp hW
    refine (h1.contMDiffAt.comp (T 0 p) hp.localInverse_contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [hp.localInverse.open_source.mem_nhds hp.localInverse_mem_source] with y hy
    conv_lhs => rw [← hp.localInverse_right_inv hy]
    exact congrArg (Bundle.TotalSpace.mk (F := EuclideanSpace ℝ (Fin 3)) _) (hE _)
  · refine ((Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 3))) x).congr_of_eventuallyEq ?_
    filter_upwards [T.isCompact_closedTube.isClosed.isOpen_compl.mem_nhds hx] with y hy
    exact congrArg (Bundle.TotalSpace.mk (F := EuclideanSpace ℝ (Fin 3)) _)
      (hE0 y fun h => hy (T.closedTube_eq ▸ Or.inl h))

/-- A weight on the squares of the radii in the unit disc, and the flow of the field which shrinks
the radii with this weight. -/
theorem exists_radialFlow {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ (∀ t, 1 ≤ t → β t = 0) ∧ β (r ^ 2) = 1 ∧
      ∀ ρ ∈ Ioo (0 : ℝ) 1, ∃ u : ℝ → ℝ, u 0 = 0 ∧ (∀ a, |u a| ≤ |a|) ∧
        (∀ a, Real.exp (u a) * ρ < 1) ∧
          ∀ a, HasDerivAt u (-β ((Real.exp (u a) * ρ) ^ 2)) a := by
  have hr2 : 0 < r ^ 2 := by positivity
  have hr3 : r ^ 2 < 1 := by nlinarith
  set δ := min (r ^ 2) (1 - r ^ 2) with hδ
  have hδ0 : 0 < δ := lt_min hr2 (by linarith)
  let β : ContDiffBump (r ^ 2) := ⟨δ / 3, δ / 2, by linarith, by linarith⟩
  have hβ0 : ∀ t, δ / 2 ≤ |t - r ^ 2| → β t = 0 := fun t ht => β.zero_of_le_dist ht
  have hβ1 : ∀ t, 1 ≤ t → β t = 0 := fun t ht =>
    hβ0 t (le_trans (by linarith [min_le_right (r ^ 2) (1 - r ^ 2)]) (le_abs_self _))
  let W : ℝ → ℝ := fun u => -β (Real.exp u ^ 2)
  have hW : ContDiff ℝ ∞ W := (β.contDiff.comp (Real.contDiff_exp.pow 2)).neg
  have hWs : HasCompactSupport W := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := Real.log (δ / 2)) (b := 0)) fun u hu => ?_
    have h1 : ¬ δ / 2 ≤ |Real.exp u ^ 2 - r ^ 2| := fun h => hu (by
      show -β (Real.exp u ^ 2) = 0
      rw [hβ0 _ h, neg_zero])
    have h2 := abs_lt.1 (not_le.1 h1)
    have h3 := min_le_left (r ^ 2) (1 - r ^ 2)
    have h4 := min_le_right (r ^ 2) (1 - r ^ 2)
    have h5 : Real.exp u ^ 2 < 1 := by linarith
    have h6 : Real.exp u < 1 := by nlinarith [Real.exp_pos u]
    refine ⟨(Real.log_le_iff_le_exp (by linarith)).2 ?_, (Real.exp_lt_one_iff.1 h6).le⟩
    nlinarith [Real.exp_pos u]
  obtain ⟨Θ, -, hΘ0, hΘ, hΘa, hΘz⟩ := SmoothFlow.exists_contDiff_flow hW hWs
  refine ⟨β, β.contDiff, hβ1, β.one_of_mem_closedBall (mem_closedBall_self β.rIn_pos.le),
    fun ρ hρ => ⟨fun a => Θ a (Real.log ρ) - Real.log ρ, sub_eq_zero.2 (hΘ0 _), ?_, ?_, ?_⟩⟩
  · intro a
    have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := univ) (C := 1)
      (f := fun a => Θ a (Real.log ρ)) (fun x _ => (hΘ x (Real.log ρ)).hasDerivWithinAt)
      (fun x _ => by
        rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg β.nonneg]
        exact β.le_one) convex_univ (mem_univ 0) (mem_univ a)
    simpa [hΘ0] using h1
  · intro a
    have hlog : Real.log ρ < 0 := Real.log_neg hρ.1 hρ.2
    have h1 : Θ a (Real.log ρ) < 0 := by
      by_contra! h
      have hc : Continuous fun a => Θ a (Real.log ρ) :=
        continuous_iff_continuousAt.2 fun t => (hΘ t _).continuousAt
      obtain ⟨b, hb⟩ := mem_range_of_exists_le_of_exists_ge hc
        ⟨0, by rw [hΘ0]; exact hlog.le⟩ ⟨a, h⟩
      have h2 := hΘa (-b) b (Real.log ρ)
      rw [neg_add_cancel, hΘ0, show Θ b (Real.log ρ) = 0 from hb, hΘz _ _ (by
        show -β (Real.exp 0 ^ 2) = 0
        rw [hβ1 _ (by simp), neg_zero])] at h2
      linarith
    rw [Real.exp_sub, Real.exp_log hρ.1, div_mul_cancel₀ _ hρ.1.ne']
    exact Real.exp_lt_one_iff.2 h1
  · intro a
    rw [Real.exp_sub, Real.exp_log hρ.1, div_mul_cancel₀ _ hρ.1.ne']
    exact (hΘ a (Real.log ρ)).sub_const _

variable {L : Knot.Link (𝓡 3) M 1} {π : M → ℂ} {T : Knot.Tube L} {H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}

/-- The velocity of a smooth turn of the pages is a smooth field, whose integral curves are the
orbits. -/
theorem IsSmoothTurn.exists_velocity [IsManifold (𝓡 3) ∞ M] (h : IsSmoothTurn π T H) :
    ∃ Y : (x : M) → TangentSpace (𝓡 3) x,
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 3) M)) ∧
        ∀ x, IsMIntegralCurve (fun s => H s x) Y := by
  let F : ℝ × M → M := fun p => H p.1 p.2
  let Y : (x : M) → TangentSpace (𝓡 3) x := fun x =>
    mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) F (0, x) ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 3)))
  refine ⟨Y, ?_, fun x t => ?_⟩
  · have h1 : ContMDiff (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)).tangent ∞
        (fun x : M => (equivTangentBundleProd 𝓘(ℝ, ℝ) ℝ (𝓡 3) M).symm
          ((⟨0, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ), (⟨x, 0⟩ : TangentBundle (𝓡 3) M))) :=
      contMDiff_equivTangentBundleProd_symm.comp
        (contMDiff_const.prodMk (Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 3))))
    refine ((h.contMDiff.contMDiff_tangentMap (m := ∞) le_rfl).comp h1).congr fun x => ?_
    exact Bundle.TotalSpace.ext (h.turn_zero x).symm HEq.rfl
  · have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun s : ℝ => (s - t, H t x)) t
        ((1 : ℝ →L[ℝ] ℝ).prod 0) :=
      (((hasDerivAt_id t).sub_const t).hasFDerivAt.hasMFDerivAt.congr_mfderiv
        (ContinuousLinearMap.ext_ring (by simp))).prodMk (hasMFDerivAt_const _ _)
    have h2 : HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) F (t - t, H t x)
        (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) F (0, H t x)) := by
      rw [sub_self]
      exact (h.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt
    have h3 : (fun s => H s x) = F ∘ fun s : ℝ => (s - t, H t x) := funext fun s => by
      rw [comp_apply]
      show H s x = H (s - t) (H t x)
      rw [← h.add, sub_add_cancel]
    have h4 := h2.comp t h1
    rw [← h3] at h4
    exact h4.congr_mfderiv (ContinuousLinearMap.ext_ring
      (one_smul ℝ (Y (H t x) : EuclideanSpace ℝ (Fin 3))).symm)

/-- **Fields with known orbits.**  The velocity `Y` of a smooth turn of the pages and a radial field
`E` in the tube, which points inward at radius `r`, are smooth.  The orbits of `ε E - Y` turn back
with the pages; in the tube they change the distance to the binding by a factor whose logarithm is
at most `ε` times the time. -/
theorem IsSmoothTurn.exists_controlFields [IsManifold (𝓡 3) ∞ M] [T2Space M]
    (h : IsSmoothTurn π T H) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ∃ Y E : (x : M) → TangentSpace (𝓡 3) x,
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 3) M)) ∧
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, E x⟩ : TangentBundle (𝓡 3) M)) ∧
      (∀ x, IsMIntegralCurve (fun s => H s x) Y) ∧
      (∀ s w, ‖w‖ = r → ∃ b > (0 : ℝ), E (T 0 (s, w)) =
        b • mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) (s, w) ((0 : ℝ), -w)) ∧
      ∀ ε : ℝ, ∀ x ∉ ⋃ i, range (L i), ∃ γ : ℝ → M, γ 0 = x ∧
        IsMIntegralCurve γ (fun y => -Y y + ε • E y) ∧ (x ∉ T.openTube → ∀ a, γ a = H (-a) x) ∧
          ∀ s w, ‖w‖ < 1 → T 0 (s, w) = x → ∀ a, ∃ l : ℝ, 0 < l ∧ l * ‖w‖ < 1 ∧
            |Real.log l| ≤ |ε * a| ∧ γ a = H (-a) (T 0 (s, l * w)) := by
  obtain ⟨Y, hYs, hY⟩ := h.exists_velocity
  obtain ⟨β, hβ, hβ1, hβr, hu⟩ := exists_radialFlow hr hr1
  obtain ⟨E, hEs, hE, hE0⟩ := exists_discField T (V := fun w => -((β (‖w‖ ^ 2) : ℝ) : ℂ) * w)
    (((Complex.ofRealCLM.contDiff.comp (hβ.comp (contDiff_norm_sq ℝ))).neg).mul contDiff_id)
    fun w hw => by
      rw [hβ1 _ (one_le_pow₀ hw), Complex.ofReal_zero, neg_zero, zero_mul]
  -- the turn in the tube
  have hYT : ∀ s w, ‖w‖ ≤ 1 → Y (T 0 (s, w)) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) (s, w) ((0 : ℝ), Complex.I * w) := fun s w hw => by
    have h1 := hY (T 0 (s, w)) 0
    have h2 : HasDerivAt (fun u : ℝ => (Circle.exp u : ℂ) * w) (Complex.I * w) 0 := by
      have := ((((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const Complex.I).cexp).mul_const w
      simpa [Circle.coe_exp] using this
    have h3 := hasMFDerivAt_disc T 0 s h2 (w := w) (by simp)
    have h4 : (fun u => H u (T 0 (s, w))) = fun u : ℝ => T 0 (s, (Circle.exp u : ℂ) * w) :=
      funext fun u => h.rotation 0 (s, w) hw u
    rw [← h4] at h3
    have h5 := DFunLike.congr_fun (hasMFDerivAt_unique h1 h3) (1 : ℝ)
    have h6 : (1 : ℝ) • (Y (H 0 (T 0 (s, w))) : EuclideanSpace ℝ (Fin 3)) = (1 : ℝ) •
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) (s, w) ((0 : ℝ), Complex.I * w) :
        EuclideanSpace ℝ (Fin 3)) := h5
    rwa [one_smul, one_smul, h.turn_zero] at h6
  refine ⟨Y, E, hYs, hEs, hY, fun s w hw => ⟨1, one_pos, ?_⟩, fun ε x hx => ?_⟩
  · rw [hE, one_smul]
    simp only [hw, hβr, Complex.ofReal_one, neg_one_mul]
  by_cases hxT : x ∈ T.openTube
  · obtain ⟨i, ⟨s, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hxT
    obtain rfl := Subsingleton.elim i 0
    have hw1 : ‖w‖ < 1 := by simpa using hw
    have hw0 : w ≠ 0 := fun h0 => hx (mem_iUnion.2 ⟨0, s, by rw [h0]; exact (T.core 0 s).symm⟩)
    obtain ⟨u, hu0, hu1, hu2, hu3⟩ := hu ‖w‖ ⟨norm_pos_iff.2 hw0, hw1⟩
    let v : ℝ → ℂ := fun a => (Circle.exp (-a) : ℂ) * ((Real.exp (u (ε * a)) : ℝ) * w)
    have hvn : ∀ a, ‖v a‖ = Real.exp (u (ε * a)) * ‖w‖ := fun a => by
      rw [norm_mul, Circle.norm_coe, one_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Real.abs_exp]
    have hγ : ∀ a, T 0 (s, v a) = H (-a) (T 0 (s, (Real.exp (u (ε * a)) : ℝ) * w)) := fun a => by
      rw [h.rotation 0 _ (by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
        exact (hu2 _).le)]
    refine ⟨fun a => T 0 (s, v a), by simp [v, hu0], fun a => ?_, fun h' => absurd hxT h',
      fun s' w' _ he a => ?_⟩
    · have h1 : HasDerivAt (fun a : ℝ => (Circle.exp (-a) : ℂ))
          (-Complex.I * Circle.exp (-a)) a := by
        have := (((hasDerivAt_neg a).ofReal_comp).mul_const Complex.I).cexp
        simpa [Circle.coe_exp, mul_comm, Complex.exp_neg] using this
      have h2 := (((hu3 (ε * a)).comp a
        ((hasDerivAt_id a).const_mul ε)).exp.ofReal_comp).mul_const w
      have h3 : HasDerivAt v (-(Complex.I * v a) + ε • (-((β (‖v a‖ ^ 2) : ℝ) : ℂ) * v a)) a := by
        refine (h1.mul h2).congr_deriv ?_
        rw [hvn, Complex.real_smul]
        simp only [v, comp_apply, mul_one]
        push_cast
        ring
      refine (hasMFDerivAt_disc T 0 s h3 rfl).congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
      set D : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) (s, v a)
      have h4 : D ((0 : ℝ), -(Complex.I * v a) + ε • (-((β (‖v a‖ ^ 2) : ℝ) : ℂ) * v a)) =
          -D ((0 : ℝ), Complex.I * v a) + ε • D ((0 : ℝ), -((β (‖v a‖ ^ 2) : ℝ) : ℂ) * v a) := by
        rw [← map_neg, ← map_smul, ← map_add]
        simp
      refine congrArg (fun z : EuclideanSpace ℝ (Fin 3) => (1 : ℝ) • z) (h4.trans ?_)
      refine congrArg₂ (fun y e : EuclideanSpace ℝ (Fin 3) => -y + ε • e) (hYT s (v a) ?_).symm
        (hE (s, v a)).symm
      rw [hvn]
      exact (hu2 _).le
    · obtain ⟨-, rfl, k, hk⟩ := T.injective he
      refine ⟨Real.exp (u (ε * a)), Real.exp_pos _, hu2 _, by rw [Real.log_exp]; exact hu1 _, ?_⟩
      rw [T.apply_eq_iff.2 ⟨rfl, rfl, k, hk⟩]
      exact hγ a
  · have hT : ∀ a, H a x ∉ T.openTube := fun a ha => hxT <| by
      obtain ⟨i, p, ⟨-, hp⟩, e⟩ := mem_iUnion.1 ha
      have hp1 : ‖p.2‖ < 1 := by simpa using hp
      have e' := h.rotation i p hp1.le (-a)
      rw [e, ← h.add, neg_add_cancel, h.turn_zero] at e'
      rw [e', T.apply_mem_openTube_iff, norm_mul, Circle.norm_coe, one_mul]
      exact hp1
    refine ⟨fun a => H (-a) x, by simp only [neg_zero, h.turn_zero], fun a => ?_, fun _ _ => rfl,
      fun s w hw he => absurd (he ▸ T.apply_mem_openTube_iff.2 hw) hxT⟩
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun a : ℝ => -a) a
        ((1 : ℝ →L[ℝ] ℝ).smulRight (-1 : ℝ)) := (hasDerivAt_neg a).hasFDerivAt.hasMFDerivAt
    refine ((hY x (-a)).comp a h1).congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
    show ((1 : ℝ) • (-1 : ℝ)) • (Y (H (-a) x) : EuclideanSpace ℝ (Fin 3)) =
      (1 : ℝ) • (-(Y (H (-a) x)) + ε • (E (H (-a) x) : EuclideanSpace ℝ (Fin 3)))
    rw [hE0 _ (hT _), smul_zero, add_zero, one_smul, one_smul, neg_one_smul]

end FurtherProofs.ContactClass

end
