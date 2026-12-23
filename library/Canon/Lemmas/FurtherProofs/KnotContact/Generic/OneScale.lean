/-
Holomorphic maps that repeat their values up to translations in the symplectisation.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.ContactPart
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# Repeated values up to translation

If a holomorphic map repeats all its values over an open set, each up to a translation in the
symplectisation, then over a smaller one the translation does not depend on the value.  By the
category theorem the partner of a point and the translation may be taken differentiable over an open
set, and then both sides of the equation between the derivatives are complex linear.

## Main results

* `KnotContact.exists_repeat_with_one_scale`: repeated values with one translation.
-/

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KnotContact

/-- An immersion has a differentiable left inverse near a point. -/
theorem exists_leftInverse_of_injective {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : F → E} {a : F} (hf : ContDiffAt ℝ 1 f a) (h : Function.Injective (fderiv ℝ f a)) :
    ∃ g : E → F, ∀ᶠ x in 𝓝 a, g (f x) = x ∧ DifferentiableAt ℝ g (f x) := by
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective (fderiv ℝ f a : F →ₗ[ℝ] E)
    (LinearMap.ker_eq_bot.2 h)
  set R := r.toContinuousLinearMap
  have hc : ContDiffAt ℝ 1 (fun x => R (f x)) a := R.contDiff.contDiffAt.comp a hf
  have hd : HasFDerivAt (fun x => R (f x)) (ContinuousLinearEquiv.refl ℝ F : F →L[ℝ] F) a :=
    (R.hasFDerivAt.comp a (hf.differentiableAt one_ne_zero).hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun v => LinearMap.congr_fun hr v)
  set e := hc.toOpenPartialHomeomorph _ hd one_ne_zero
  refine ⟨fun y => e.symm (R y), ?_⟩
  have h1 : ∀ᶠ w in 𝓝 (R (f a)), ContDiffAt ℝ 1 e.symm w :=
    (hc.to_localInverse hd one_ne_zero).eventually (by simp)
  filter_upwards [e.open_source.mem_nhds (hc.mem_toOpenPartialHomeomorph_source hd one_ne_zero),
    hc.continuousAt.eventually h1] with x h1 h2
  exact ⟨e.left_inv h1, (h2.differentiableAt one_ne_zero).comp _ R.differentiableAt⟩

variable {J : Phase → Phase →L[ℝ] Phase} {u : ℂ → Phase} {Ω : Set ℂ}

/-- Where a holomorphic map is not tangent to the plane over the Reeb line, no vector is sent to
this plane. -/
theorem IsCylindrical.eq_zero_of_fderiv_mem (hJ : IsCylindrical J)
    (hu : HolomorphicCurve.IsHolomorphicOn J u Ω) {z : ℂ} (hz : z ∈ Ω) (hne : (u z).2 ≠ 0)
    (hreg : fderiv ℝ u z Complex.I ∉ reebPlane (u z)) {ζ : ℂ}
    (hζ : fderiv ℝ u z ζ ∈ reebPlane (u z)) : ζ = 0 := by
  by_contra h0
  refine hreg ?_
  have h1 : Complex.I = (Complex.I / ζ).re • ζ + (Complex.I / ζ).im • (Complex.I * ζ) := by
    rw [Complex.real_smul, Complex.real_smul, ← mul_assoc, ← add_mul, Complex.re_add_im,
      div_mul_cancel₀ _ h0]
  rw [h1, map_add, map_smul, map_smul, hu.fderiv_mul_I hz (hJ.apply_apply _ hne)]
  exact add_mem (Submodule.smul_mem _ _ hζ)
    (Submodule.smul_mem _ _ (hJ.apply_mem_reebPlane hne hζ))

/-- A differentiable scale between two parts of a holomorphic map is constant. -/
theorem IsCylindrical.fderiv_scale_eq_zero (hJ : IsCylindrical J) (hΩ : IsOpen Ω)
    (hu : HolomorphicCurve.IsHolomorphicOn J u Ω) (hne : ∀ z ∈ Ω, (u z).2 ≠ 0) {φ : ℂ → ℂ}
    {s : ℂ → ℝ} {z : ℂ} (hz : z ∈ Ω) (hφz : φ z ∈ Ω) (hφ : DifferentiableAt ℝ φ z)
    (hs : DifferentiableAt ℝ s z) (hs0 : 0 < s z)
    (heq : ∀ᶠ y in 𝓝 z, scaleFibre (s y) (u (φ y)) = u y)
    (hreg : fderiv ℝ u (φ z) Complex.I ∉ reebPlane (u (φ z))) : fderiv ℝ s z = 0 := by
  set A := fderiv ℝ u (φ z)
  set F := fderiv ℝ φ z
  set d := fderiv ℝ s z
  set p := (u (φ z)).2
  have hx : (u z).2 = s z • p := (congrArg Prod.snd heq.self_of_nhds).symm
  have h1 : HasFDerivAt (fun y => u (φ y)) (A.comp F) z :=
    ((hu.1.differentiableOn (by simp)).hasFDerivAt (hΩ.mem_nhds hφz)).comp z hφ.hasFDerivAt
  have h2 : HasFDerivAt (fun y => scaleFibre (s y) (u (φ y))) _ z :=
    h1.fst.prodMk (hs.hasFDerivAt.smul h1.snd)
  have h3 (ζ : ℂ) : fderiv ℝ u z ζ = ((A (F ζ)).1, s z • (A (F ζ)).2) + d ζ • (0, p) := by
    rw [← EventuallyEq.fderiv_eq heq, h2.fderiv]
    simp [p, d]
  have h4 (v : Phase) : J (u z) (v.1, s z • v.2) =
      ((J (u (φ z)) v).1, s z • (J (u (φ z)) v).2) := by
    rw [← hJ.apply_scale _ _ (hne _ hφz) hs0]
    exact congrArg (fun x => J x (v.1, s z • v.2)) heq.self_of_nhds.symm
  have h5 : J (u z) (0, p) = (‖(u z).2‖⁻¹ • p, 0) := by
    have h := hJ.apply_radial (u z) (hne z hz)
    have h0 : ((0, (u z).2) : Phase) = s z • (0, p) := by simp [hx]
    rw [h0, map_smul] at h
    refine smul_right_injective Phase hs0.ne' (h.trans ?_)
    simp [hx, smul_comm (s z)]
  ext1 ζ
  have h6 := hu.fderiv_mul_I hz (hJ.apply_apply _ (hne z hz)) ζ
  rw [h3, h3, map_add, map_smul, h4, h5, ← hu.fderiv_mul_I hφz (hJ.apply_apply _ (hne _ hφz))] at h6
  have h7 : (A (F (Complex.I * ζ))).1 =
      (A (Complex.I * F ζ)).1 + (d ζ * ‖(u z).2‖⁻¹) • p := by
    simpa [smul_smul, A] using congrArg Prod.fst h6
  have h8 : s z • (A (F (Complex.I * ζ))).2 + d (Complex.I * ζ) • p =
      s z • (A (Complex.I * F ζ)).2 := by
    simpa [A] using congrArg Prod.snd h6
  have h9 : F (Complex.I * ζ) - Complex.I * F ζ = 0 := by
    refine hJ.eq_zero_of_fderiv_mem hu hφz (hne _ hφz) hreg
      (mem_reebPlane.2 ⟨d ζ * ‖(u z).2‖⁻¹, -((s z)⁻¹ * d (Complex.I * ζ)), ?_⟩)
    rw [map_sub]
    ext1
    · rw [Prod.fst_sub, h7, add_sub_cancel_left]
    · refine smul_right_injective Space hs0.ne' ?_
      simp only [Prod.snd_sub, smul_sub]
      rw [← h8, sub_add_cancel_left, smul_smul, mul_neg, mul_inv_cancel_left₀ hs0.ne', neg_smul]
  rw [sub_eq_zero.1 h9, left_eq_add, smul_eq_zero_iff_left (hne _ hφz)] at h7
  exact (mul_eq_zero_iff_right (by simpa using hne z hz)).1 h7

/-- The family of all translates of a holomorphic map is an immersion where the map is not tangent
to the planes over the Reeb lines. -/
theorem IsCylindrical.exists_leftInverse (hJ : IsCylindrical J) (hΩ : IsOpen Ω)
    (hu : HolomorphicCurve.IsHolomorphicOn J u Ω) (hne : ∀ z ∈ Ω, (u z).2 ≠ 0) {q : ℂ × ℝ}
    (hq : q.1 ∈ Ω) (hq0 : 0 < q.2) (hreg : fderiv ℝ u q.1 Complex.I ∉ reebPlane (u q.1)) :
    ∃ K ∈ 𝓝 q, IsCompact K ∧ ∃ g : Phase → ℂ × ℝ, ∀ p ∈ K, p.1 ∈ Ω ∧ 0 < p.2 ∧
      fderiv ℝ u p.1 Complex.I ∉ reebPlane (u p.1) ∧ g (scaleFibre p.2 (u p.1)) = p ∧
      DifferentiableAt ℝ g (scaleFibre p.2 (u p.1)) := by
  have hu1 := hu.1.contDiffAt (hΩ.mem_nhds hq)
  have h1 : ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => u p.1) q := hu1.comp q contDiffAt_fst
  have h2 : ContDiffAt ℝ 1 (fun p : ℂ × ℝ => scaleFibre p.2 (u p.1)) q :=
    (h1.fst.prodMk (contDiffAt_snd.smul h1.snd)).of_le (by simp)
  have h3 : HasFDerivAt (fun p : ℂ × ℝ => u p.1)
      ((fderiv ℝ u q.1).comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) q :=
    (hu1.differentiableAt (by simp)).hasFDerivAt.comp q hasFDerivAt_fst
  have h4 : HasFDerivAt (fun p : ℂ × ℝ => scaleFibre p.2 (u p.1)) _ q :=
    h3.fst.prodMk (hasFDerivAt_snd.smul h3.snd)
  obtain ⟨g, hg⟩ := exists_leftInverse_of_injective h2 ((injective_iff_map_eq_zero _).2
    fun v hv => by
      rw [h4.fderiv] at hv
      have h5 := congrArg Prod.fst hv
      have h6 := congrArg Prod.snd hv
      simp only [ContinuousLinearMap.prod_apply] at h5 h6
      simp at h5 h6
      have h7 : v.1 = 0 := by
        refine hJ.eq_zero_of_fderiv_mem hu hq (hne _ hq) hreg
          (mem_reebPlane.2 ⟨0, -(q.2⁻¹ * v.2), ?_⟩)
        ext1
        · simpa using h5
        · refine smul_right_injective Space hq0.ne' ((eq_neg_of_add_eq_zero_left h6).trans ?_)
          simp [smul_smul, hq0.ne']
      rw [h7, map_zero, Prod.snd_zero, smul_zero, zero_add, smul_eq_zero_iff_left (hne _ hq)] at h6
      exact Prod.ext h7 h6)
  have h5 : ∀ᶠ y in 𝓝 q.1, fderiv ℝ u y Complex.I ∉ reebPlane (u y) := by
    rcases eventually_mem_reebPlane_or hJ hΩ hu hne hq with h | h
    · exact absurd h.self_of_nhds hreg
    · filter_upwards [eventually_nhdsWithin_iff.1 h] with y hy
      rcases eq_or_ne y q.1 with rfl | h0
      exacts [hreg, hy h0]
  obtain ⟨K, ⟨hK, hKc⟩, hKs⟩ := (compact_basis_nhds q).mem_iff.1
    ((continuousAt_fst.eventually (hΩ.mem_nhds hq)).and ((continuousAt_snd.eventually
      (eventually_gt_nhds hq0)).and ((continuousAt_fst.eventually h5).and hg)))
  exact ⟨K, hK, hKc, g, fun p hp => hKs hp⟩

/-- If a holomorphic map repeats all its values over an open set, up to translations in the
symplectisation, it does so over a smaller one with one translation. -/
theorem exists_repeat_with_one_scale (hJ : IsCylindrical J) (hΩ : IsOpen Ω)
    (hu : HolomorphicCurve.IsHolomorphicOn J u Ω) (hne : ∀ z ∈ Ω, (u z).2 ≠ 0)
    (hc : ∀ z ∈ Ω, ∃ᶠ y in 𝓝 z, fderiv ℝ u y Complex.I ∉ reebPlane (u y))
    {O : Set ℂ} (hO : IsOpen O) (hOne : O.Nonempty) (hOΩ : O ⊆ Ω)
    (hrep : ∀ z ∈ O, ∃ z' ∈ Ω, z' ≠ z ∧ ∃ c > 0, u z' = scaleFibre c (u z)) :
    ∃ O' ⊆ O, IsOpen O' ∧ O'.Nonempty ∧ ∃ c > 0, ∀ z ∈ O', ∃ z' ∈ Ω, z' ≠ z ∧
      u z' = scaleFibre c (u z) := by
  set R : Set ℂ := {z ∈ Ω | fderiv ℝ u z Complex.I ∉ reebPlane (u z)}
  -- the other points are isolated
  have hcrit : (Ω \ R).Countable := by
    obtain ⟨t, -, htc, ht⟩ := TopologicalSpace.countable_cover_nhdsWithin
      (f := fun z => {y | y ≠ z → fderiv ℝ u y Complex.I ∉ reebPlane (u y)}) (s := Ω) fun z hz =>
        mem_nhdsWithin_of_mem_nhds (eventually_nhdsWithin_iff.1
          ((eventually_mem_reebPlane_or hJ hΩ hu hne hz).resolve_left fun h => hc z hz
            (h.mono fun y hy h => h hy)))
    refine htc.mono fun z hz => ?_
    obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 (ht hz.1)
    by_contra h
    exact hz.2 ⟨hz.1, hzy (by rintro rfl; exact h hy)⟩
  choose! K hK hKc g hg using fun (q : ℂ × ℝ) (hq : q ∈ R ×ˢ Ioi (0 : ℝ)) =>
    hJ.exists_leftInverse hΩ hu hne hq.1.1 hq.2 hq.1.2
  obtain ⟨t, htR, htc, ht⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (fun q hq => mem_nhdsWithin_of_mem_nhds (hK q hq))
  -- each value is taken countably many times
  have hfib (x : Phase) : {z ∈ Ω | ∃ c > 0, scaleFibre c (u z) = x}.Countable := by
    refine (hcrit.union (htc.image fun q => (g q x).1)).mono ?_
    rintro z ⟨hz, c, hc0, rfl⟩
    refine or_iff_not_imp_left.2 fun h => ?_
    obtain ⟨q, hq, hzq⟩ := mem_iUnion₂.1 (ht (show (z, c) ∈ R ×ˢ Ioi 0 from
      ⟨by_contra fun h0 => h ⟨hz, h0⟩, hc0⟩))
    exact ⟨q, hq, congrArg Prod.fst (hg q (htR hq) _ hzq).2.2.2.1⟩
  have hE : {z ∈ Ω | ∃ a ∈ Ω \ R, ∃ c > 0, scaleFibre c (u z) = u a}.Countable := by
    refine (hcrit.biUnion fun a _ => hfib (u a)).mono ?_
    rintro z ⟨hz, a, ha, h⟩
    exact mem_biUnion ha ⟨hz, h⟩
  -- the points of a disc with a partner in one of the compact sets
  obtain ⟨z₀, hz₀⟩ := hOne
  obtain ⟨r, hr, hrO⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hO.mem_nhds hz₀)
  set F : (ℂ × ℝ) × ℂ → ℝ × Phase := fun w =>
    (dist w.1.1 w.2, scaleFibre w.1.2 (u w.1.1) - u w.2)
  set A : ℂ × ℝ → ℕ → Set ℂ := fun q n => Prod.snd '' ((K q ×ˢ Metric.closedBall z₀ r) ∩
    F ⁻¹' (Ici ((n : ℝ) + 1)⁻¹ ×ˢ {0}))
  have hA : ∀ q ∈ t, ∀ n, IsClosed (A q n) := fun q hq n => by
    have hS : IsCompact (K q ×ˢ Metric.closedBall z₀ r) :=
      (hKc q (htR hq)).prod (isCompact_closedBall _ _)
    have hF : ContinuousOn F (K q ×ˢ Metric.closedBall z₀ r) := by
      have h1 : ContinuousOn (fun w : (ℂ × ℝ) × ℂ => u w.1.1) (K q ×ˢ Metric.closedBall z₀ r) :=
        hu.1.continuousOn.comp (by fun_prop) fun w hw => (hg q (htR hq) _ hw.1).1
      have h2 : ContinuousOn (fun w : (ℂ × ℝ) × ℂ => u w.2) (K q ×ˢ Metric.closedBall z₀ r) :=
        hu.1.continuousOn.comp (by fun_prop) fun w hw => hOΩ (hrO hw.2)
      have h3 : Continuous fun w : (ℂ × ℝ) × ℂ => w.1.2 := by fun_prop
      have h4 : Continuous fun w : (ℂ × ℝ) × ℂ => dist w.1.1 w.2 := by fun_prop
      exact h4.continuousOn.prodMk ((h1.fst.prodMk (h3.continuousOn.smul h1.snd)).sub h2)
    exact ((hS.of_isClosed_subset (hF.preimage_isClosed_of_isClosed hS.isClosed
      (isClosed_Ici.prod isClosed_singleton)) inter_subset_left).image continuous_snd).isClosed
  obtain ⟨q, hq, n, z₁, hz₁⟩ : ∃ q ∈ t, ∃ n, (interior (A q n)).Nonempty := by
    by_contra! h
    have hm (s : Set ℂ) (hs : IsClosed s) (hi : interior s = ∅) : IsMeagre s :=
      (hs.isNowhereDense_iff.2 hi).isMeagre
    have := hE.to_subtype
    have := htc.to_subtype
    refine not_isMeagre_of_isOpen Metric.isOpen_ball ⟨z₀, Metric.mem_ball_self hr⟩
      (((isMeagre_iUnion fun x : {z ∈ Ω | ∃ a ∈ Ω \ R, ∃ c > 0, scaleFibre c (u z) = u a} =>
        hm _ isClosed_singleton (interior_singleton x.1)).union
      (isMeagre_iUnion fun q : t => isMeagre_iUnion fun n => hm _ (hA q q.2 n) (h q q.2 n))).mono
        fun z hz => ?_)
    have hzO : z ∈ O := hrO (Metric.ball_subset_closedBall hz)
    obtain ⟨z', hz', hne', c, hc0, hzc⟩ := hrep z hzO
    by_cases hz'R : z' ∈ R
    · obtain ⟨q, hq, hzq⟩ := mem_iUnion₂.1 (ht (show (z', c⁻¹) ∈ R ×ˢ Ioi (0 : ℝ) from
        ⟨hz'R, inv_pos.2 hc0⟩))
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (dist_pos.2 hne')
      refine Or.inr (mem_iUnion₂.2 ⟨⟨q, hq⟩, n, ((z', c⁻¹), z), ⟨⟨hzq,
        Metric.ball_subset_closedBall hz⟩, ?_, ?_⟩, rfl⟩)
      · simpa using hn.le
      · simp [F, hzc, scaleFibre, smul_smul, hc0.ne']
    · exact Or.inl (mem_iUnion.2 ⟨⟨z, hOΩ hzO, z', ⟨hz', hz'R⟩, c, hc0, hzc.symm⟩, rfl⟩)
  -- on a disc the partner and the translation are differentiable
  obtain ⟨ε, hε, hεA⟩ := Metric.isOpen_iff.1 isOpen_interior z₁ hz₁
  have hA1 : ∀ z ∈ Metric.ball z₁ ε, z ∈ O ∧ g q (u z) ∈ K q ∧ (g q (u z)).1 ≠ z ∧
      scaleFibre (g q (u z)).2 (u (g q (u z)).1) = u z ∧ DifferentiableAt ℝ (g q) (u z) := by
    intro z hz
    obtain ⟨⟨p, y⟩, ⟨⟨hp, hy⟩, hd, he⟩, rfl⟩ := interior_subset (hεA hz)
    have he1 : scaleFibre p.2 (u p.1) = u y := sub_eq_zero.1 he
    obtain ⟨-, -, -, h1, h2⟩ := hg q (htR hq) p hp
    rw [he1] at h1 h2
    dsimp only
    rw [h1]
    exact ⟨hrO hy, hp, fun h => absurd hd (by simp [F, h]; positivity), he1, h2⟩
  have hd : ∀ z ∈ Metric.ball z₁ ε, DifferentiableAt ℝ (fun y => g q (u y)) z := fun z hz =>
    (hA1 z hz).2.2.2.2.comp z ((hu.1.differentiableOn (by simp)).differentiableAt
      (hΩ.mem_nhds (hOΩ (hA1 z hz).1)))
  have hK1 : ∀ z ∈ Metric.ball z₁ ε, _ := fun z hz => hg q (htR hq) _ (hA1 z hz).2.1
  have hz₁' : z₁ ∈ Metric.ball z₁ ε := Metric.mem_ball_self hε
  have hconst : ∀ z ∈ Metric.ball z₁ ε, (g q (u z)).2 = (g q (u z₁)).2 := fun z hz =>
    Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball z₁ ε).isPreconnected
      (fun y hy => (hd y hy).snd.differentiableWithinAt)
      (fun y hy => hJ.fderiv_scale_eq_zero hΩ hu hne (hOΩ (hA1 y hy).1) (hK1 y hy).1
        (hd y hy).fst (hd y hy).snd (hK1 y hy).2.1
        (mem_of_superset (Metric.isOpen_ball.mem_nhds hy) fun x hx => (hA1 x hx).2.2.2.1)
        (hK1 y hy).2.2.1) hz hz₁'
  refine ⟨Metric.ball z₁ ε, fun z hz => (hA1 z hz).1, Metric.isOpen_ball, ⟨z₁, hz₁'⟩,
    (g q (u z₁)).2⁻¹, inv_pos.2 (hK1 z₁ hz₁').2.1, fun z hz =>
      ⟨(g q (u z)).1, (hK1 z hz).1, (hA1 z hz).2.2.1, ?_⟩⟩
  conv_rhs => rw [← (hA1 z hz).2.2.2.1]
  rw [scaleFibre_scaleFibre, hconst z hz, inv_mul_cancel₀ (hK1 z₁ hz₁').2.1.ne']
  simp [scaleFibre]

end KnotContact
