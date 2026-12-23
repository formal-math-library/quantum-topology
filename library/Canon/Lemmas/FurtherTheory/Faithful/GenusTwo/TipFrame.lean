/-
Frames of the prequantum line bundle near the reducible points.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.PotentialFrame
import Canon.Lemmas.FurtherProofs.LaszloCone.Phases

/-!
# Frames near the reducible points

A one-form on the irreducible locus that is locally the connection form of a frame, and continuous
along smooth curves of representations, reducible ones included, is the connection form of a frame
near every point of the moduli space, when all these points have conical charts.

## Main results

* `FurtherTheory.Faithful.IsPotentialFrame.div_eq`: such a frame along a horizontal curve is the
  exponential of the integral of the one-form.
* `FurtherTheory.Faithful.HasConeCharts.exists_isPotentialFrame`: frames near every point of the
  moduli space.
-/

open FlatConnection QuantumRep.SUn Filter Topology Set
open scoped Manifold ContDiff MatrixGroups Real

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d}

/-- The derivative of a section along a horizontal curve is its covariant derivative. -/
theorem hasDerivAt_of_isHorizontalAt {q : ℝ → IrrTotal Q} {t : ℝ}
    (hq : IsHorizontalAt (𝓡 (moduliDim g n + 1)) Q.θ q t) {s : IrrTotal Q → ℂ}
    (hs : MDifferentiableAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) s (q t)) :
    HasDerivAt (fun t => s (q t)) (Q.cov 1 s (q t)
      (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n + 1)) q t (1 : ℝ))) t := by
  obtain ⟨L, h1, h2⟩ : ∃ L : ℝ →L[ℝ] ℂ, HasFDerivAt (fun t => s (q t)) L t ∧ L 1 =
      (id (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) s (q t)
        (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n + 1)) q t (1 : ℝ))) : ℂ) :=
    ⟨_, (hs.hasMFDerivAt.comp t hq.1.hasMFDerivAt).hasFDerivAt, rfl⟩
  refine h1.hasDerivAt.congr_deriv ?_
  have h3 : Q.θ (q t) (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n + 1)) q t (1 : ℝ)) = 0 := hq.2
  rw [h2]
  unfold QuantumModuli.cov covDeriv
  erw [h3]
  simp

/-- The curve `c` in the circle bundle is a horizontal lift of the curve `γ` of representations, and
`f` is the value of the one-form `β` on the velocities of `γ`, at the irreducible times. -/
structure IsHorizontalLift (Q : QuantumModuli g n d)
    (β : irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n)) → ℂ)
    (γ : ℝ → centralHolonomyVariety g _ (specialUnitaryCentre n d)) (c : ℝ → Q.Total)
    (f : ℝ → ℂ) : Prop extends IsParallelLift Q γ c where
  continuous_form : Continuous f
  form_eq : letI := Q.charted
    ∀ (γ' : ℝ → IrreducibleRep g n d) t, (∀ᶠ s in 𝓝 t, (γ' s).1 = γ s) →
      f t = β (γ' t).toModuli
        (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n)) (fun s => (γ' s).toModuli) t (1 : ℝ) :
          EuclideanSpace ℝ (Fin (moduliDim g n)))

/-- The derivative of a frame along a horizontal curve. -/
theorem IsPotentialFrame.hasDerivAt {O : Set (SpecialUnitaryModuli g n d)}
    {β : irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n)) → ℂ} {s : Q.Total → ℂ}
    (hs : IsPotentialFrame Q O β s) {γ : ℝ → centralHolonomyVariety g _ (specialUnitaryCentre n d)}
    {c : ℝ → Q.Total} {f : ℝ → ℂ} (h : IsHorizontalLift Q β γ c f) {t : ℝ}
    (ht : Q.proj (c t) ∈ O ∩ irreducibleModuli g n d) :
    HasDerivAt (fun u => s (c u)) (f t * s (c t)) t := by
  classical
  let := Q.charted
  have := Q.isManifold
  have hπ : Continuous fun u => Q.proj (c u) :=
    Q.isQuotientMap_proj.continuous.comp h.continuous
  have hirr : ∀ᶠ u in 𝓝 t, Q.proj (c u) ∈ irreducibleModuli g n d :=
    hπ.continuousAt.eventually (isOpen_irreducibleModuli.mem_nhds ht.2)
  have hirr' {u} (hu : Q.proj (c u) ∈ irreducibleModuli g n d) : IsIrreducible (γ u).1 :=
    isIrreducible_of_mk_mem (h.proj_eq u ▸ hu)
  let q : ℝ → IrrTotal Q := fun u =>
    if hu : Q.proj (c u) ∈ irreducibleModuli g n d then ⟨c u, hu⟩ else ⟨c t, ht.2⟩
  let γ' : ℝ → IrreducibleRep g n d := fun u =>
    if hu : Q.proj (c u) ∈ irreducibleModuli g n d then ⟨γ u, hirr' hu⟩ else ⟨γ t, hirr' ht.2⟩
  have hq : ∀ᶠ u in 𝓝 t, (q u).1 = c u := hirr.mono fun u hu => by simp only [q, dif_pos hu]
  have hγ' : ∀ᶠ u in 𝓝 t, (γ' u).1 = γ u := hirr.mono fun u hu => by simp only [γ', dif_pos hu]
  have hqt : (q t).1 = c t := hq.self_of_nhds
  have hqh := h.isHorizontalAt t q hq
  have h1 := hasDerivAt_of_isHorizontalAt hqh
    ((hs.contMDiffAt (q t) (hqt ▸ ht.1)).mdifferentiableAt (by simp))
  have h2 : (fun u => (γ' u).toModuli) =ᶠ[𝓝 t] fun u => Q.projIrr (q u) := by
    filter_upwards [hq, hγ'] with u hu hu'
    refine Subtype.ext ?_
    show (Quotient.mk'' (γ' u).1 : SpecialUnitaryModuli g n d) = Q.proj (q u).1
    rw [hu, hu', h.proj_eq]
  have h3 : f t = β (Q.projIrr (q t)) (Q.dproj (q t)
      (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n + 1)) q t (1 : ℝ))) := by
    have h4 := ((Q.contMDiff_proj.mdifferentiableAt (by simp)).hasMFDerivAt.comp t
      hqh.1.hasMFDerivAt).congr_of_eventuallyEq h2
    rw [h.form_eq γ' t hγ', h4.mfderiv, show (γ' t).toModuli = Q.projIrr (q t) from h2.self_of_nhds]
    rfl
  refine (h1.congr_of_eventuallyEq (hq.mono fun u hu => congrArg s hu.symm)).congr_deriv
    ((hs.cov_eq (q t) (hqt ▸ ht.1) _).trans ?_)
  rw [h3, hqt]

/-- Along a horizontal curve a frame is, up to a constant factor, the exponential of the integral of
its connection form, as long as the curve is over the irreducible locus. -/
theorem IsPotentialFrame.div_eq {O : Set (SpecialUnitaryModuli g n d)}
    {β : irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n)) → ℂ} {s : Q.Total → ℂ}
    (hs : IsPotentialFrame Q O β s) {γ : ℝ → centralHolonomyVariety g _ (specialUnitaryCentre n d)}
    {c : ℝ → Q.Total} {f : ℝ → ℂ} (h : IsHorizontalLift Q β γ c f) {J : Set ℝ} (hJ : IsOpen J)
    (hJc : IsPreconnected J) (hJO : ∀ t ∈ J, Q.proj (c t) ∈ O ∩ irreducibleModuli g n d) {t u : ℝ}
    (ht : t ∈ J) (hu : u ∈ J) : Complex.exp (∫ x in (0 : ℝ)..u, f x) / s (c u) =
      Complex.exp (∫ x in (0 : ℝ)..t, f x) / s (c t) := by
  have hd : ∀ u ∈ J,
      HasDerivAt (fun u => Complex.exp (∫ x in (0 : ℝ)..u, f x) / s (c u)) 0 u := fun u hu => by
    have h1 := (intervalIntegral.integral_hasDerivAt_right
      (h.continuous_form.intervalIntegrable 0 u)
      (h.continuous_form.stronglyMeasurableAtFilter _ _) h.continuous_form.continuousAt).cexp
    have h2 := h1.div (hs.hasDerivAt h (hJO u hu)) (hs.ne_zero _ (hJO u hu).1)
    refine h2.congr_deriv ?_
    rw [div_eq_zero_iff]
    left
    ring
  exact hJ.is_const_of_deriv_eq_zero hJc
    (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt) (fun x hx => (hd x hx).deriv)
    hu ht

/-- A frame is one over smaller sets. -/
theorem IsPotentialFrame.mono {O O' : Set (SpecialUnitaryModuli g n d)}
    {β : irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n)) → ℂ} {s : Q.Total → ℂ}
    (hs : IsPotentialFrame Q O β s) (hO : O' ⊆ O) : IsPotentialFrame Q O' β s where
  continuousOn := hs.continuousOn.mono (preimage_mono hO)
  ne_zero := fun p hp => hs.ne_zero p (hO hp)
  smul_mul := fun c p hp => hs.smul_mul c p (hO hp)
  contMDiffAt := fun p hp => hs.contMDiffAt p (hO hp)
  cov_eq := fun p hp => hs.cov_eq p (hO hp)

/-- A function that is near a point a constant multiple of a frame has its properties there. -/
theorem IsPotentialFrame.of_eventuallyEq {O : Set (SpecialUnitaryModuli g n d)}
    {β : irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n)) → ℂ} {s s' : Q.Total → ℂ}
    (hs : IsPotentialFrame Q O β s) {p : IrrTotal Q} (hp : Q.proj p.1 ∈ O) {a : ℂ}
    (h : ∀ᶠ q : IrrTotal Q in 𝓝 p, s' q.1 = a * s q.1) :
    ContMDiffAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) ∞ (fun q : IrrTotal Q => s' q.1) p ∧
      ∀ v, Q.cov 1 (fun q : IrrTotal Q => s' q.1) p v =
        β (Q.projIrr p) (Q.dproj p v) * s' p.1 := by
  have h0 : (fun q : IrrTotal Q => s' q.1) =ᶠ[𝓝 p]
      (ContinuousLinearMap.mul ℝ ℂ a) ∘ fun q : IrrTotal Q => s q.1 := h
  have h1 := hs.contMDiffAt p hp
  refine ⟨((ContinuousLinearMap.mul ℝ ℂ a).contMDiff.contMDiffAt.comp p
    h1).congr_of_eventuallyEq h0, fun v => ?_⟩
  have h2 := ((ContinuousLinearMap.mul ℝ ℂ a).hasMFDerivAt.comp p
    (h1.mdifferentiableAt (by simp)).hasMFDerivAt).congr_of_eventuallyEq h0
  have h3 : Q.cov 1 (fun q : IrrTotal Q => s' q.1) p v =
      a * Q.cov 1 (fun q : IrrTotal Q => s q.1) p v := by
    simp only [QuantumModuli.cov, covDeriv, h2.mfderiv, h.self_of_nhds]
    change a * (id (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ)
      (fun q : IrrTotal Q => s q.1) p v) : ℂ) + _ = _
    ring
  rw [h3, hs.cov_eq p hp v, h.self_of_nhds, mul_left_comm]

/-- The quotient of two functions on the circle bundle, as a function of the class. -/
def fibreRatio (Q : QuantumModuli g n d) (s φ : Q.Total → ℂ) (m : SpecialUnitaryModuli g n d) :
    ℂˣ :=
  open Classical in
  let p := Function.surjInv Q.isQuotientMap_proj.surjective m
  if h : s p / φ p ≠ 0 then Units.mk0 _ h else 1

/-- At the class of a point without zeros the quotient is that of the values. -/
theorem fibreRatio_proj {s φ : Q.Total → ℂ} {p : Q.Total}
    (hs : ∀ c : Circle, s (c • p) * c = s p) (hφ : ∀ c : Circle, φ (c • p) * c = φ p)
    (hs0 : s p ≠ 0) (hφ0 : φ p ≠ 0) : (fibreRatio Q s φ (Q.proj p) : ℂ) = s p / φ p := by
  obtain ⟨c, hc⟩ := (Q.proj_eq_iff p _).1
    (Function.surjInv_eq Q.isQuotientMap_proj.surjective (Q.proj p)).symm
  have h1 : s (Function.surjInv Q.isQuotientMap_proj.surjective (Q.proj p)) /
      φ (Function.surjInv Q.isQuotientMap_proj.surjective (Q.proj p)) = s p / φ p := by
    rw [← hc, ← hs c, ← hφ c, mul_div_mul_right _ _ (Circle.coe_ne_zero c)]
  rw [fibreRatio]
  simp only [h1]
  rw [dif_pos (div_ne_zero hs0 hφ0), Units.val_mk0]

/-- **Frames extend over the reducible representations**, when all classes have conical charts. -/
theorem HasConeCharts.exists_isPotentialFrame (hS : HasConeCharts g n d)
    (Q : QuantumModuli g n d) {O : Set (SpecialUnitaryModuli g n d)} (hO : IsOpen O)
    {β : irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n)) → ℂ}
    (h1 : ∀ m : irreducibleModuli g n d, m.1 ∈ O →
      ∃ O₁, IsOpen O₁ ∧ m.1 ∈ O₁ ∧ ∃ s, IsPotentialFrame Q O₁ β s)
    (h2 : letI := Q.charted
      ∀ γ : ℝ → centralHolonomyVariety g _ (specialUnitaryCentre n d), IsSmoothCurve γ →
      (∀ t, (Quotient.mk'' (γ t) : SpecialUnitaryModuli g n d) ∈ O) →
      ∃ f : ℝ → ℂ, Continuous f ∧ ∀ (γ' : ℝ → IrreducibleRep g n d) (t : ℝ),
        (∀ᶠ s in 𝓝 t, (γ' s).1 = γ s) → f t = β (γ' t).toModuli
          (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n)) (fun s => (γ' s).toModuli) t (1 : ℝ) :
            EuclideanSpace ℝ (Fin (moduliDim g n))))
    {m₀ : SpecialUnitaryModuli g n d} (hm₀ : m₀ ∈ O) :
    ∃ O', IsOpen O' ∧ m₀ ∈ O' ∧ ∃ s, IsPotentialFrame Q O' β s := by
  have := t2Space_moduli (g := g) (n := n) (d := d)
  have hI := isOpen_irreducibleModuli (g := g) (n := n) (d := d)
  have hπ := Q.isQuotientMap_proj
  obtain ⟨N, hN, hmN, φ, hφ, hφc, hNφ⟩ := exists_localPhase Q.proj_eq_iff Q.free hπ m₀
  have hp₀ : m₀ ∈ O ∩ N := ⟨hm₀, hmN⟩
  have hON := hO.inter hN
  let Ph : (ℝ → centralHolonomyVariety g _ (specialUnitaryCentre n d)) → (ℝ → ℂˣ) → Prop :=
    fun γ e => (∀ t, Quotient.mk'' (γ t) ∈ O ∩ N) ∧ ∃ c f, IsHorizontalLift Q β γ c f ∧
      ∀ t, (e t : ℂ) = Complex.exp (∫ x in (0 : ℝ)..t, f x) / φ (c t)
  -- near an irreducible class the phases are the quotient of a frame and `φ`
  have hloc : ∀ m ∈ (O ∩ N) ∩ irreducibleModuli g n d, ∃ (O₁ : Set (SpecialUnitaryModuli g n d))
      (s : Q.Total → ℂ), IsOpen O₁ ∧ m ∈ O₁ ∧ O₁ ⊆ (O ∩ N) ∩ irreducibleModuli g n d ∧
        IsPotentialFrame Q O₁ β s ∧ Tip.GivesPhases Quotient.mk'' Ph O₁ (fibreRatio Q s φ) := by
    intro m hm
    obtain ⟨O₁, hO₁, hmO₁, s, hs⟩ := h1 ⟨m, hm.2⟩ hm.1.1
    refine ⟨O₁ ∩ ((O ∩ N) ∩ irreducibleModuli g n d), s, hO₁.inter (hON.inter hI), ⟨hmO₁, hm⟩,
      inter_subset_right, hs.mono inter_subset_left, ?_⟩
    rintro γ e ⟨hγ, c, f, hcf, he⟩ t ht
    rw [← hcf.proj_eq t] at ht
    have key {u} (hu : Q.proj (c u) ∈ O₁ ∩ ((O ∩ N) ∩ irreducibleModuli g n d)) :
        (e u / fibreRatio Q s φ (Quotient.mk'' (γ u)) : ℂ) =
          Complex.exp (∫ x in (0 : ℝ)..u, f x) / s (c u) := by
      rw [← hcf.proj_eq u, fibreRatio_proj (fun a => hs.smul_mul a _ hu.1) (hφc · _)
        (hs.ne_zero _ hu.1) (hNφ hu.2.1.2), he, div_div_div_cancel_right₀ (hNφ hu.2.1.2)]
    obtain ⟨ε, hε, hεO⟩ := Metric.eventually_nhds_iff_ball.1
      ((hπ.continuous.comp hcf.continuous).continuousAt.eventually
        ((hO₁.inter (hON.inter hI)).mem_nhds ht))
    filter_upwards [Metric.ball_mem_nhds t hε] with u hu
    refine Units.ext ?_
    rw [Units.val_div_eq_div_val, Units.val_div_eq_div_val, key (hεO u hu), key ht]
    exact hs.div_eq hcf Metric.isOpen_ball (convex_ball t ε).isPreconnected
      (fun x hx => ⟨(hεO x hx).1, (hεO x hx).2.2⟩) (Metric.mem_ball_self hε) hu
  have hP : Tip.IsLocalPhase Quotient.mk'' IsSmoothCurve (irreducibleModuli g n d) (O ∩ N)
      Ph := by
    refine ⟨fun γ hγ hγO => ?_, fun m hm => ?_⟩
    · obtain ⟨f, hf, hfβ⟩ := h2 γ hγ fun t => (hγO t).1
      obtain ⟨c, hc⟩ := exists_isParallelLift Q hγ
      have h0 (t) : Complex.exp (∫ x in (0 : ℝ)..t, f x) / φ (c t) ≠ 0 :=
        div_ne_zero (Complex.exp_ne_zero _) (hNφ (by rw [hc.proj_eq]; exact (hγO t).2))
      have hcont : Continuous fun t => Complex.exp (∫ x in (0 : ℝ)..t, f x) / φ (c t) :=
        (Complex.continuous_exp.comp (intervalIntegral.continuous_primitive
          (fun _ _ => hf.intervalIntegrable _ _) 0)).div (hφ.comp hc.continuous) fun t =>
            (div_ne_zero_iff.1 (h0 t)).2
      exact ⟨fun t => Units.mk0 _ (h0 t), Units.continuous_iff.2 ⟨hcont, hcont.inv₀ h0⟩, hγO, c, f,
        ⟨hc, hf, hfβ⟩, fun t => rfl⟩
    · obtain ⟨O₁, s, hO₁, hmO₁, -, -, hg⟩ := hloc m hm
      exact ⟨O₁, hO₁.mem_nhds hmO₁, _, hg⟩
  obtain ⟨V, hV, G, hG, hVG⟩ := hP.exists_function hI hS (hON.mem_nhds hp₀)
  have hO' : interior V ∩ (O ∩ N) ⊆ V := inter_subset_left.trans interior_subset
  refine ⟨interior V ∩ (O ∩ N), isOpen_interior.inter hON, ⟨mem_interior_iff_mem_nhds.2 hV, hp₀⟩,
    fun p => G (Q.proj p) * φ p, ?_⟩
  have key : ∀ p : IrrTotal Q, Q.proj p.1 ∈ interior V ∩ (O ∩ N) → ∃ (O₁ : Set _) (s : Q.Total → ℂ),
      IsPotentialFrame Q O₁ β s ∧ Q.proj p.1 ∈ O₁ ∧ ∃ a : ℂ, ∀ᶠ q : IrrTotal Q in 𝓝 p,
        G (Q.proj q.1) * φ q.1 = a * s q.1 := by
    intro p hp
    obtain ⟨O₁, s, hO₁, hmO₁, hO₁N, hs, hg⟩ := hloc _ ⟨hp.2, p.2⟩
    refine ⟨O₁, s, hs, hmO₁, G (Q.proj p.1) / fibreRatio Q s φ (Q.proj p.1), ?_⟩
    have h3 := hVG _ ⟨hO' hp, p.2⟩ O₁ (hO₁.mem_nhds hmO₁) _ hg
    have h4 : Tendsto (fun q : IrrTotal Q => Q.proj q.1) (𝓝 p) (𝓝 (Q.proj p.1)) :=
      (hπ.continuous.comp continuous_subtype_val).tendsto p
    filter_upwards [h4.eventually h3, h4.eventually (hO₁.mem_nhds hmO₁)] with q hq hqO
    have h5 := congrArg Units.val hq
    have hqφ := hNφ (hO₁N hqO).1.2
    have hqs := hs.ne_zero _ hqO
    rw [Units.val_div_eq_div_val, Units.val_div_eq_div_val,
      fibreRatio_proj (fun a => hs.smul_mul a _ hqO) (hφc · _) hqs hqφ] at h5
    rw [← h5]
    field_simp
  refine ⟨?_, fun p hp => mul_ne_zero (Units.ne_zero _) (hNφ hp.2.2), fun c p hp => ?_,
    fun p hp => ?_, fun p hp => ?_⟩
  · exact (Units.continuous_val.comp_continuousOn (hG.comp hπ.continuous.continuousOn
      fun p hp => hO' hp)).mul hφ.continuousOn
  · rw [(Q.proj_eq_iff (c • p) p).2 ⟨c⁻¹, inv_smul_smul c p⟩, mul_assoc, hφc]
  · obtain ⟨O₁, s, hs, hpO, a, ha⟩ := key p hp
    exact (hs.of_eventuallyEq (s' := fun p => G (Q.proj p) * φ p) hpO ha).1
  · obtain ⟨O₁, s, hs, hpO, a, ha⟩ := key p hp
    exact (hs.of_eventuallyEq (s' := fun p => G (Q.proj p) * φ p) hpO ha).2

end FurtherTheory.Faithful

end
