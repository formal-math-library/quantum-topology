/-
Families of frames of the prequantum line bundle near the reducible points.
-/
import Canon.Lemmas.Analysis.ParametricInterval
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.SmoothUnitGroup
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.TipFrame

/-!
# Families of frames near the reducible points

A family of one-forms on the irreducible locus, depending smoothly on a parameter, that are locally
the connection forms of a smooth family of frames, and smooth along smooth curves of
representations, reducible ones included, are the connection forms of a family of frames near every
point of the moduli space, when all these points have conical charts.

## Main result

* `FurtherTheory.Faithful.HasConeCharts.exists_isFrameFamily`
-/

open FlatConnection QuantumRep.SUn Filter Topology Set TopologicalSpace
open scoped Manifold ContDiff MatrixGroups Real

noncomputable section

namespace FurtherTheory.Faithful

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]

/-- The integral of a smooth function from a fixed time is smooth. -/
theorem contDiffOn_primitive {U : Set T} (hU : IsOpen U) {f : T × ℝ → ℂ}
    (hf : ContDiffOn ℝ ∞ f (U ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun y : T × ℝ => ∫ x in (0 : ℝ)..y.2, f (y.1, x)) (U ×ˢ univ) := by
  have h1 : ContDiffOn ℝ ∞ (fun y : (T × ℝ) × ℝ => f (y.1.1, y.1.2 * y.2))
      ((U ×ˢ univ) ×ˢ univ) := hf.comp (by fun_prop) fun y hy => ⟨hy.1.1, mem_univ _⟩
  refine (contDiff_snd.contDiffOn.smul (ParametricInterval.contDiffOn_integral (a := 0) (b := 1)
    (hU.prod isOpen_univ) h1)).congr fun y _ => ?_
  have h2 := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
    (fun x => f (y.1, x)) y.2
  rw [mul_zero, mul_one] at h2
  exact h2.symm

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d}

omit [FiniteDimensional ℝ T] in
/-- The quotient of two families of functions on the circle bundle, as a function of the class with
values in the smooth functions of the parameter. -/
def familyRatio (Q : QuantumModuli g n d) (U : Opens T) (s : T → Q.Total → ℂ) (φ : Q.Total → ℂ)
    (m : SpecialUnitaryModuli g n d) : smoothUnitGroup U :=
  open Classical in
  let p := Function.surjInv Q.isQuotientMap_proj.surjective m
  if h : ContDiffOn ℝ ∞ (fun z => s z p / φ p) U ∧ ∀ z ∈ U, s z p / φ p ≠ 0 then
    smoothUnitGroup.mk _ h.1 h.2 else 1

omit [FiniteDimensional ℝ T] in
/-- At the class of a point without zeros the quotient is that of the values. -/
theorem eval_familyRatio {U : Opens T} {s : T → Q.Total → ℂ} {φ : Q.Total → ℂ} {p : Q.Total}
    (hs : ∀ z ∈ U, ∀ c : Circle, s z (c • p) * c = s z p)
    (hφ : ∀ c : Circle, φ (c • p) * c = φ p) (hsm : ContDiffOn ℝ ∞ (fun z => s z p) U)
    (hs0 : ∀ z ∈ U, s z p ≠ 0) (hφ0 : φ p ≠ 0) {z : T} (hz : z ∈ U) :
    smoothUnitGroup.eval (familyRatio Q U s φ (Q.proj p)) z = s z p / φ p := by
  let q := Function.surjInv Q.isQuotientMap_proj.surjective (Q.proj p)
  obtain ⟨c, hc⟩ : ∃ c : Circle, c • p = q :=
    (Q.proj_eq_iff p q).1 (Function.surjInv_eq Q.isQuotientMap_proj.surjective (Q.proj p)).symm
  have h1 : ∀ z ∈ U, s z q / φ q = s z p / φ p := fun z hz => by
    rw [← hc, ← hs z hz c, ← hφ c, mul_div_mul_right _ _ (Circle.coe_ne_zero c)]
  have h2 : ∀ z ∈ U, s z q / φ q ≠ 0 := fun z hz => h1 z hz ▸ div_ne_zero (hs0 z hz) hφ0
  rw [familyRatio, dif_pos ⟨(hsm.div_const _).congr h1, h2⟩, smoothUnitGroup.eval_mk _ _ hz,
    h1 z hz]

omit [FiniteDimensional ℝ T] in
/-- A family of frames is one over smaller sets. -/
theorem IsFrameFamily.mono {U : Set T} {O O' : Set (SpecialUnitaryModuli g n d)}
    {β : T → irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n)) → ℂ}
    {s : T → Q.Total → ℂ} (hs : IsFrameFamily Q U O β s) (hO : O' ⊆ O) :
    IsFrameFamily Q U O' β s :=
  ⟨fun z hz => (hs.isPotentialFrame z hz).mono hO, fun z hz p hp => hs.contMDiffAt z hz p (hO hp)⟩

omit [FiniteDimensional ℝ T] in
/-- The value of a family of frames at an irreducible point is smooth in the parameter. -/
theorem IsFrameFamily.contDiffOn {U : Set T} {O : Set (SpecialUnitaryModuli g n d)}
    {β : T → irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n)) → ℂ}
    {s : T → Q.Total → ℂ} (hs : IsFrameFamily Q U O β s) {p : Q.Total}
    (hp : Q.proj p ∈ O ∩ irreducibleModuli g n d) : ContDiffOn ℝ ∞ (fun z => s z p) U := by
  intro z hz
  have h1 : ContMDiffAt 𝓘(ℝ, T) (𝓘(ℝ, T).prod (𝓡 (moduliDim g n + 1))) ∞
      (fun z : T => (z, (⟨p, hp.2⟩ : IrrTotal Q))) z := contMDiffAt_id.prodMk contMDiffAt_const
  exact ((hs.contMDiffAt z hz ⟨p, hp.2⟩ hp.1).comp z h1).contDiffAt.contDiffWithinAt

/-- **Families of frames extend over the reducible representations**, when all classes have conical
charts. -/
theorem HasConeCharts.exists_isFrameFamily (hS : HasConeCharts g n d) (Q : QuantumModuli g n d)
    {U : Set T} (hU : IsOpen U) {O : Set (SpecialUnitaryModuli g n d)} (hO : IsOpen O)
    {β : T → irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n)) → ℂ}
    (h1 : ∀ m : irreducibleModuli g n d, m.1 ∈ O →
      ∃ O₁, IsOpen O₁ ∧ m.1 ∈ O₁ ∧ ∃ s, IsFrameFamily Q U O₁ β s)
    (h2 : letI := Q.charted
      ∀ γ : ℝ → centralHolonomyVariety g _ (specialUnitaryCentre n d), IsSmoothCurve γ →
      (∀ t, (Quotient.mk'' (γ t) : SpecialUnitaryModuli g n d) ∈ O) →
      ∃ f : T × ℝ → ℂ, ContDiffOn ℝ ∞ f (U ×ˢ univ) ∧
        ∀ z ∈ U, ∀ (γ' : ℝ → IrreducibleRep g n d) (t : ℝ), (∀ᶠ s in 𝓝 t, (γ' s).1 = γ s) →
          f (z, t) = β z (γ' t).toModuli
            (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n)) (fun s => (γ' s).toModuli) t (1 : ℝ) :
              EuclideanSpace ℝ (Fin (moduliDim g n))))
    {m₀ : SpecialUnitaryModuli g n d} (hm₀ : m₀ ∈ O) :
    ∃ O', IsOpen O' ∧ m₀ ∈ O' ∧ ∃ s, IsFrameFamily Q U O' β s ∧
      (∀ p, Q.proj p ∈ O' → ContDiffOn ℝ ∞ (fun z => s z p) U) ∧
      ContinuousOn (fun y : T × Q.Total => s y.1 y.2) (U ×ˢ (Q.proj ⁻¹' O')) ∧
      ContinuousOn (fun y : T × Q.Total => fderiv ℝ (fun z => s z y.2) y.1)
        (U ×ˢ (Q.proj ⁻¹' O')) := by
  have := t2Space_moduli (g := g) (n := n) (d := d)
  have hI := isOpen_irreducibleModuli (g := g) (n := n) (d := d)
  have hπ := Q.isQuotientMap_proj
  obtain ⟨N, hN, hmN, φ, hφ, hφc, hNφ⟩ := exists_localPhase Q.proj_eq_iff Q.free hπ m₀
  have hp₀ : m₀ ∈ O ∩ N := ⟨hm₀, hmN⟩
  have hON := hO.inter hN
  lift U to Opens T using hU
  let Ph : (ℝ → centralHolonomyVariety g _ (specialUnitaryCentre n d)) →
      (ℝ → smoothUnitGroup U) → Prop := fun γ e =>
    (∀ t, Quotient.mk'' (γ t) ∈ O ∩ N) ∧ ∃ (c : ℝ → Q.Total) (f : T × ℝ → ℂ),
      IsParallelLift Q γ c ∧ (∀ z ∈ U, IsHorizontalLift Q (β z) γ c fun t => f (z, t)) ∧
      ∀ t, ∀ z ∈ U, smoothUnitGroup.eval (e t) z =
        Complex.exp (∫ x in (0 : ℝ)..t, f (z, x)) / φ (c t)
  -- near an irreducible class the phases are the quotient of a family of frames and `φ`
  have hloc : ∀ m ∈ (O ∩ N) ∩ irreducibleModuli g n d, ∃ (O₁ : Set (SpecialUnitaryModuli g n d))
      (s : T → Q.Total → ℂ), IsOpen O₁ ∧ m ∈ O₁ ∧ O₁ ⊆ (O ∩ N) ∩ irreducibleModuli g n d ∧
        IsFrameFamily Q U O₁ β s ∧
        Tip.GivesPhases Quotient.mk'' Ph O₁ (familyRatio Q U s φ) := by
    intro m hm
    obtain ⟨O₁, hO₁, hmO₁, s, hs⟩ := h1 ⟨m, hm.2⟩ hm.1.1
    refine ⟨O₁ ∩ ((O ∩ N) ∩ irreducibleModuli g n d), s, hO₁.inter (hON.inter hI), ⟨hmO₁, hm⟩,
      inter_subset_right, hs.mono inter_subset_left, ?_⟩
    rintro γ e ⟨hγ, c, f, hc, hcf, he⟩ t ht
    rw [← hc.proj_eq t] at ht
    have key {u} (hu : Q.proj (c u) ∈ O₁ ∩ ((O ∩ N) ∩ irreducibleModuli g n d)) {z} (hz : z ∈ U) :
        smoothUnitGroup.eval (e u / familyRatio Q U s φ (Quotient.mk'' (γ u))) z =
          Complex.exp (∫ x in (0 : ℝ)..u, f (z, x)) / s z (c u) := by
      rw [smoothUnitGroup.eval_div, ← hc.proj_eq u, eval_familyRatio
        (fun z hz a => (hs.isPotentialFrame z hz).smul_mul a _ hu.1) (hφc · _)
        (hs.contDiffOn ⟨hu.1, hu.2.2⟩) (fun z hz => (hs.isPotentialFrame z hz).ne_zero _ hu.1)
        (hNφ hu.2.1.2) hz, he u z hz, div_div_div_cancel_right₀ (hNφ hu.2.1.2)]
    obtain ⟨ε, hε, hεO⟩ := Metric.eventually_nhds_iff_ball.1
      ((hπ.continuous.comp hc.continuous).continuousAt.eventually
        ((hO₁.inter (hON.inter hI)).mem_nhds ht))
    filter_upwards [Metric.ball_mem_nhds t hε] with u hu
    refine smoothUnitGroup.ext fun z hz => ?_
    rw [key (hεO u hu) hz, key ht hz]
    exact (hs.isPotentialFrame z hz).div_eq (hcf z hz) Metric.isOpen_ball
      (convex_ball t ε).isPreconnected (fun x hx => ⟨(hεO x hx).1, (hεO x hx).2.2⟩)
      (Metric.mem_ball_self hε) hu
  have hP : Tip.IsLocalPhase Quotient.mk'' IsSmoothCurve (irreducibleModuli g n d) (O ∩ N)
      Ph := by
    refine ⟨fun γ hγ hγO => ?_, fun m hm => ?_⟩
    · obtain ⟨f, hf, hfβ⟩ := h2 γ hγ fun t => (hγO t).1
      obtain ⟨c, hc⟩ := exists_isParallelLift Q hγ
      have hφc0 (t) : φ (c t) ≠ 0 := hNφ (by rw [hc.proj_eq]; exact (hγO t).2)
      have hK : ContDiffOn ℝ ∞ (fun y : T × ℝ => Complex.exp (∫ x in (0 : ℝ)..y.2, f (y.1, x)))
        ((U : Set T) ×ˢ univ) := (contDiffOn_primitive U.isOpen hf).cexp
      have hsm (t) : ContDiffOn ℝ ∞ (fun z => Complex.exp (∫ x in (0 : ℝ)..t, f (z, x)) / φ (c t))
        U := (hK.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun z hz =>
          ⟨hz, mem_univ _⟩).div_const _
      have h0 (t) (z) (_ : z ∈ U) : Complex.exp (∫ x in (0 : ℝ)..t, f (z, x)) / φ (c t) ≠ 0 :=
        div_ne_zero (Complex.exp_ne_zero _) (hφc0 t)
      have hmap : Continuous fun y : ℝ × U => ((y.2 : T), y.1) := by fun_prop
      have hmem (y : ℝ × U) : ((y.2 : T), y.1) ∈ (U : Set T) ×ˢ univ := ⟨y.2.2, mem_univ _⟩
      have hφc' : Continuous fun y : ℝ × U => φ (c y.1) :=
        hφ.comp (hc.continuous.comp continuous_fst)
      refine ⟨fun t => smoothUnitGroup.mk _ (hsm t) (h0 t), smoothUnitGroup.continuous_mk hsm h0
        ((hK.continuousOn.comp_continuous hmap hmem).div hφc' fun y => hφc0 _) ?_, hγO, c, f, hc,
        fun z hz => ⟨hc, ?_, hfβ z hz⟩, fun t z hz => smoothUnitGroup.eval_mk _ _ hz⟩
      · have hK' := hK.continuousOn_fderiv_of_isOpen (U.isOpen.prod isOpen_univ) (by simp)
        refine ((hφc'.inv₀ fun y => hφc0 _).smul
          ((hK'.comp_continuous hmap hmem).clm_comp_const (ContinuousLinearMap.inl ℝ T ℝ))).congr
            fun y => ?_
        have h3 := ((hK.differentiableOn (by simp)).differentiableAt
          ((U.isOpen.prod isOpen_univ).mem_nhds (hmem y))).hasFDerivAt.comp (y.2 : T)
            (hasFDerivAt_prodMk_left (𝕜 := ℝ) (y.2 : T) y.1)
        exact (h3.mul_const (φ (c y.1))⁻¹).fderiv.symm
      · exact hf.continuousOn.comp_continuous (by fun_prop) fun t => ⟨hz, mem_univ _⟩
    · obtain ⟨O₁, s, hO₁, hmO₁, -, -, hg⟩ := hloc m hm
      exact ⟨O₁, hO₁.mem_nhds hmO₁, _, hg⟩
  obtain ⟨V, hV, G, hG, hVG⟩ := hP.exists_function hI hS (hON.mem_nhds hp₀)
  have hO' : interior V ∩ (O ∩ N) ⊆ V := inter_subset_left.trans interior_subset
  have key : ∀ p : IrrTotal Q, Q.proj p.1 ∈ interior V ∩ (O ∩ N) →
      ∃ (O₁ : Set (SpecialUnitaryModuli g n d)) (s : T → Q.Total → ℂ) (a : smoothUnitGroup U),
        IsFrameFamily Q U O₁ β s ∧ Q.proj p.1 ∈ O₁ ∧ ∀ᶠ q : IrrTotal Q in 𝓝 p, ∀ z ∈ U,
          smoothUnitGroup.eval (G (Q.proj q.1)) z * φ q.1 = smoothUnitGroup.eval a z * s z q.1 := by
    intro p hp
    obtain ⟨O₁, s, hO₁, hmO₁, hO₁N, hs, hg⟩ := hloc _ ⟨hp.2, p.2⟩
    refine ⟨O₁, s, G (Q.proj p.1) / familyRatio Q U s φ (Q.proj p.1), hs, hmO₁, ?_⟩
    have h3 := hVG _ ⟨hO' hp, p.2⟩ O₁ (hO₁.mem_nhds hmO₁) _ hg
    have h4 : Tendsto (fun q : IrrTotal Q => Q.proj q.1) (𝓝 p) (𝓝 (Q.proj p.1)) :=
      (hπ.continuous.comp continuous_subtype_val).tendsto p
    filter_upwards [h4.eventually h3, h4.eventually (hO₁.mem_nhds hmO₁)] with q hq hqO z hz
    have hqφ := hNφ (hO₁N hqO).1.2
    have hqs := fun z hz => (hs.isPotentialFrame z hz).ne_zero _ hqO
    rw [← hq, smoothUnitGroup.eval_div, eval_familyRatio
        (fun z hz a => (hs.isPotentialFrame z hz).smul_mul a _ hqO) (hφc · _)
        (hs.contDiffOn ⟨hqO, q.2⟩) hqs hqφ hz]
    have := hqs z hz
    field_simp
  have hG' := hG.comp (s := Q.proj ⁻¹' (interior V ∩ (O ∩ N))) hπ.continuous.continuousOn
    fun p hp => hO' hp
  have hc := (smoothUnitGroup.continuousOn_eval hG').mul (hφ.comp continuous_snd).continuousOn
  refine ⟨interior V ∩ (O ∩ N), isOpen_interior.inter hON, ⟨mem_interior_iff_mem_nhds.2 hV, hp₀⟩,
    fun z p => smoothUnitGroup.eval (G (Q.proj p)) z * φ p, ⟨fun z hz => ?_, fun z hz p hp => ?_⟩,
    fun p _ => (smoothUnitGroup.contDiffOn_eval _).mul contDiffOn_const, hc, ?_⟩
  · have hz1 : Continuous fun p : Q.Total => (z, p) := by fun_prop
    refine ⟨hc.comp hz1.continuousOn fun p hp => ⟨hz, hp⟩,
      fun p hp => mul_ne_zero (smoothUnitGroup.eval_ne_zero _ _) (hNφ hp.2.2), fun c p hp => ?_,
      fun p hp => ?_, fun p hp => ?_⟩
    · rw [(Q.proj_eq_iff (c • p) p).2 ⟨c⁻¹, inv_smul_smul c p⟩, mul_assoc, hφc]
    · obtain ⟨O₁, s, a, hs, hpO, ha⟩ := key p hp
      exact ((hs.isPotentialFrame z hz).of_eventuallyEq
        (s' := fun p => smoothUnitGroup.eval (G (Q.proj p)) z * φ p) hpO
        (ha.mono fun q h => h z hz)).1
    · obtain ⟨O₁, s, a, hs, hpO, ha⟩ := key p hp
      exact ((hs.isPotentialFrame z hz).of_eventuallyEq
        (s' := fun p => smoothUnitGroup.eval (G (Q.proj p)) z * φ p) hpO
        (ha.mono fun q h => h z hz)).2
  · obtain ⟨O₁, s, a, hs, hpO, ha⟩ := key p hp
    have h3 : ContMDiffAt (𝓘(ℝ, T).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, ℂ) ∞
        (fun y : T × IrrTotal Q => smoothUnitGroup.eval a y.1) (z, p) :=
      ((smoothUnitGroup.contDiffOn_eval a).contDiffAt (U.isOpen.mem_nhds hz)).contMDiffAt.comp
        (z, p) contMDiffAt_fst
    refine (contDiff_mul.contMDiff.contMDiffAt.comp (z, p)
      (h3.prodMk_space (hs.contMDiffAt z hz p hpO))).congr_of_eventuallyEq ?_
    filter_upwards [prod_mem_nhds (U.isOpen.mem_nhds hz) ha] with y hy using hy.2 y.1 hy.1
  · exact ((hφ.comp continuous_snd).continuousOn.smul
      (smoothUnitGroup.continuousOn_fderiv_eval hG')).congr fun y hy => fderiv_mul_const
        (((smoothUnitGroup.contDiffOn_eval _).contDiffAt
          (U.isOpen.mem_nhds hy.1)).differentiableAt (by simp)) _

end FurtherTheory.Faithful

end
