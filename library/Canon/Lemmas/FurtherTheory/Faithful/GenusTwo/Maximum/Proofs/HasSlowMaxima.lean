/-
The largest values of flat sections with two weights move slowly.
-/
import Canon.Lemmas.FurtherTheory.Faithful.FlatSections.ParameterDerivative
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Maximum.Comparison
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Maximum.DiscGenusTwo
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Maximum.Exclusion
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Maximum.Growth
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Maximum.SlowMaxima
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Maximum.TensorBound
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Peaks
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Tip

/-!
# The largest values of flat sections with two weights

On the moduli space of genus two the maxima of the norms of flat sections with small weights lie off
the reducible classes, and there the sections grow at almost the same rate.  So the quotient of the
largest values with two weights hardly moves.

## Main result

* `FurtherTheory.Faithful.hasSlowMaxima`
-/

open FlatConnection Filter Matrix QuantumRep.SUn Set Topology
open scoped Manifold ContDiff MatrixGroups

namespace FurtherTheory.Faithful

variable {Q : QuantumModuli 2 2 0}

/-- The norm of a section with a weight has its largest values at irreducible classes, if it has no
maxima near the reducible ones. -/
theorem exists_isPeak {F : Q.Total → ℂ} (hF : Continuous F) (h0 : ∃ p, F p ≠ 0) {k : ℕ}
    {ψ : SpecialUnitaryModuli 2 2 0 → ℝ} (hψ : Continuous ψ)
    {O : Set (SpecialUnitaryModuli 2 2 0)} (hO : (irreducibleModuli 2 2 0)ᶜ ⊆ O)
    (h : ∀ p, Q.proj p ∈ O → (∀ p', ‖F p'‖ * Real.exp (k * ψ (Q.proj p')) ≤
      ‖F p‖ * Real.exp (k * ψ (Q.proj p))) → F p = 0) :
    (∃ p, IsPeak k (fun m => ψ m) (fun p : IrrTotal Q => F p.1) p) ∧
      ∀ p, IsPeak k (fun m => ψ m) (fun p : IrrTotal Q => F p.1) p → Q.proj p.1 ∉ O := by
  have hc : Continuous fun p => ‖F p‖ * Real.exp (k * ψ (Q.proj p)) := by
    have := Q.isQuotientMap_proj.continuous
    fun_prop
  constructor
  · obtain ⟨p₀, hp₀⟩ := h0
    obtain ⟨p, -, hp⟩ := isCompact_univ.exists_isMaxOn ⟨p₀, mem_univ _⟩ hc.continuousOn
    have hFp : F p ≠ 0 := fun h1 => by
      have h2 := hp (mem_univ p₀)
      simp only [mem_ofPred_eq, h1, norm_zero, zero_mul] at h2
      exact (mul_pos (norm_pos_iff.2 hp₀) (Real.exp_pos _)).not_ge h2
    have hpO : Q.proj p ∉ O := fun h1 => hFp (h p h1 fun p' => hp (mem_univ p'))
    exact ⟨⟨p, not_not.1 fun h1 => hpO (hO h1)⟩, hFp, fun p' => hp (mem_univ p'.1)⟩
  · rintro p ⟨hp, hmax⟩ hpO
    refine hp (h p.1 hpO ?_)
    exact (Tip.dense_irreducibleModuli.preimage (isOpenMap_proj Q)).induction
      (fun p' hp' => hmax ⟨p', hp'⟩) (isClosed_le hc continuous_const)

variable {N : ℕ} {C : TeichmullerCoordinates 2 N}

open TopologicalSpace in
/-- Near every time the maxima of the norms of flat sections with two weights lie in a compact set,
and the sections grow there at almost the same rate. -/
theorem exists_compacts_growth
    {ψ : Fin 2 → SpecialUnitaryModuli 2 2 0 → ℝ} (hψc : ∀ j, Continuous (ψ j))
    (hψ : ∀ j, Q.IsSmoothFunction fun m => ψ j m) {ζ : ℝ} (hζ : 0 < ζ)
    (hψζ : ∀ j, ∀ m ∉ irreducibleModuli 2 2 0, ∀ᶠ m' in 𝓝 m, ψ j m' = ζ * Tip.kink m')
    {y v : EuclideanSpace ℝ (Fin N)} {t₀ τ : ℝ}
    (hτ : ∀ j, ∀ᶠ y in 𝓝 (y + t₀ • v), ∀ i m X,
      (∀ Y, Q.curvatureForm m X Y = Q.dFunction (fun m => ψ j m) m Y) →
        ‖hitchinTensorValue (Q.curvatureForm m)
          (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m)
          (coordVariation Q C y i m) X‖ ≤ τ) :
    ∃ a : Compacts (IrrTotal Q) × ℝ, ∀ᶠ t in 𝓝 t₀, ∀ (k : ℕ+) (T : _), IsFlatAlong Q C y v k T →
      (∀ j, ∃ p, IsPeak k (fun m => ψ j m) (T t) p) ∧
      ∀ p : Fin 2 → IrrTotal Q, (∀ j, IsPeak k (fun m => ψ j m) (T t) (p j)) →
        (∀ j, p j ∈ a.1) ∧
        ‖deriv (fun t => T t (p 0)) t / T t (p 0) - deriv (fun t => T t (p 1)) t / T t (p 1)‖ ≤
          k * (2 * (∑ i, |v i|) * τ) + a.2 := by
  have := nonempty_irrTotal Q
  have hy : Continuous fun t : ℝ => y + t • v := by fun_prop
  obtain ⟨W, hW, Z, q, hF⟩ := exists_isHitchinFrame_genusTwo Q C (y + t₀ • v)
  choose O hO hirr hO' using fun j => hF.exists_isOpen_of_hasDisc
    (fun h hh => (hasProjectiveFrames_genusTwo Q).nonempty h hh) hW
      (fun _ hp => hasDisc_genusTwo (C.isTeichmullerPoint_lift _) (hF.continuous_frame _ hW)
        (hF.mem_verlindeFibre _ hW) (hF.ne_zero _ hW) hp) (hψc j) hζ (hψζ j)
  have hK : IsCompact {p : IrrTotal Q | Q.proj p.1 ∉ ⋂ j, O j} :=
    (IsInducing.subtypeVal.isCompact_preimage_iff (K := (Q.proj ⁻¹' ⋂ j, O j)ᶜ) fun p hp =>
      ⟨⟨p, not_not.1 fun h => hp (mem_iInter.2 fun j => hirr j h)⟩, rfl⟩).2
        ((isOpen_iInter_of_finite hO).preimage
          Q.isQuotientMap_proj.continuous).isClosed_compl.isCompact
  obtain ⟨A, hA⟩ := hF.exists_growth_sub_le hψ hW hτ hK
  refine ⟨(⟨_, hK⟩, A), ?_⟩
  filter_upwards [hy.continuousAt.eventually (hF.isOpen.mem_nhds hW), hA,
    hy.continuousAt.eventually (eventually_all.2 hO')] with t ht hA hO' k T hT
  obtain ⟨-, u, hu, S, hS, hTS⟩ := id hT
  have h0 := hS.1 _ (C.isTeichmullerPoint_lift (y + t • v))
  rw [← hTS] at h0
  obtain ⟨P, hP, hTP⟩ := hF.exists_isHomogeneous _ ht k _ h0.1
  obtain ⟨p₀, hp₀⟩ := Function.ne_iff.1 h0.2
  have h1 := fun j => exists_isPeak (Q := Q)
    ((MvPolynomial.continuous_eval P).comp (hF.continuous_frame _ ht))
    ⟨p₀.1, by rwa [Function.comp_apply, ← hTP]⟩ (hψc j) (hirr j) (hO' j k P hP)
  simp only [Function.comp_apply, ← hTP] at h1
  have h2 : ∀ p : Fin 2 → IrrTotal Q, (∀ j, IsPeak k (fun m => ψ j m) (T t) (p j)) →
      ∀ j, Q.proj (p j).1 ∉ ⋂ j, O j := fun p hp j h => (h1 j).2 _ (hp j) (mem_iInter.1 h j)
  exact ⟨fun j => (h1 j).1, fun p hp => ⟨h2 p hp, hA k T hT p fun j => ⟨h2 p hp j, hp j⟩⟩⟩

/-- The maxima of the norm with a weight are those of its square. -/
theorem isPeak_iff {k : ℕ} {ψ : irreducibleModuli 2 2 0 → ℝ} {s : IrrTotal Q → ℂ} {p : IrrTotal Q} :
    IsPeak k ψ s p ↔ s p ≠ 0 ∧ ∀ p', ‖s p'‖ ^ 2 * Real.exp (k * (2 * ψ (Q.projIrr p'))) ≤
      ‖s p‖ ^ 2 * Real.exp (k * (2 * ψ (Q.projIrr p))) := by
  have h : ∀ p, ‖s p‖ ^ 2 * Real.exp (k * (2 * ψ (Q.projIrr p))) =
      (‖s p‖ * Real.exp (k * ψ (Q.projIrr p))) ^ 2 := fun p => by
    rw [mul_pow, ← Real.exp_nat_mul]
    ring_nf
  refine and_congr_right fun _ => forall_congr' fun p' => ?_
  rw [h, h, pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero]

/-- The largest value over the whole moduli space of the square of a norm with a weight. -/
theorem IsPeak.isGreatest {k : ℕ} {ψ : SpecialUnitaryModuli 2 2 0 → ℝ} (hψ : Continuous ψ)
    {s : IrrTotal Q → ℂ} {p : IrrTotal Q} (hp : IsPeak k (fun m => ψ m) s p)
    {n : SpecialUnitaryModuli 2 2 0 → ℝ} (hn : Continuous n)
    (hns : ∀ p : IrrTotal Q, n (Q.proj p.1) = ‖s p‖ ^ 2) :
    IsGreatest (range fun x => n x * Real.exp (k * (2 * ψ x)))
      (‖s p‖ ^ 2 * Real.exp (k * (2 * ψ (Q.projIrr p)))) := by
  refine ⟨⟨Q.proj p.1, congrArg (· * _) (hns p)⟩, forall_mem_range.2 ?_⟩
  refine Tip.dense_irreducibleModuli.induction (fun x hx => ?_)
    (isClosed_le (by fun_prop) continuous_const)
  obtain ⟨p', rfl⟩ := Q.isQuotientMap_proj.surjective x
  rw [hns ⟨p', hx⟩]
  exact (isPeak_iff.1 hp).2 ⟨p', hx⟩

/-- The kink is smooth at the irreducible classes. -/
theorem isSmoothFunction_kink (Q : QuantumModuli 2 2 0) :
    Q.IsSmoothFunction fun m => Tip.kink m := fun x => by
  let := Q.charted
  obtain ⟨ρ, rfl⟩ := isOpenQuotientMap_toModuli.surjective x
  exact ((Tip.isEntrySmoothAt_kink (0 : ℝ) ρ.toModuli.2).contMDiffAt
    (G := fun _ => Tip.kink) Q.smooth_iff two_pos).comp ρ.toModuli
      (contMDiffAt_const.prodMk contMDiffAt_id)

/-- The quotients of the largest values of flat sections with two weights move slowly. -/
theorem hasSlowMaxima (Q : QuantumModuli 2 2 0) {N : ℕ} (C : TeichmullerCoordinates 2 N) :
    HasSlowMaxima Q C := by
  have := nonempty_irrTotal Q
  let := Q.charted
  intro y v f L hfL hfs hf0
  -- the tensor is bounded along the path
  obtain ⟨B, hB⟩ := exists_eventually_nhdsSet
    (isCompact_Icc.image (f := fun t : ℝ => y + t • v) (s := Icc 0 1) (by fun_prop))
    (fun y₀ _ => exists_bound_hitchinTensorValue Q C y₀)
    fun y a b hab h i L f hf hL m X hX => (h i L f hf hL m X hX).trans (by gcongr)
  refine ⟨4 * (∑ i, |v i|) * (|B| * (L ^ 2 + 400)), fun ε hε ζ hζ => ?_⟩
  -- the weights
  let e : Fin 2 → ℝ := ![ε, 0]
  let ψ : Fin 2 → SpecialUnitaryModuli 2 2 0 → ℝ := fun j x => 2⁻¹ * (e j * f x + ζ * Tip.kink x)
  have hfc : Continuous f := isOpenQuotientMap_mk.isQuotientMap.continuous_iff.2 <|
    continuous_iff_continuousAt.2 fun ρ => tendsto_iff_norm_sub_tendsto_zero.2 <|
      squeeze_zero (fun _ => norm_nonneg _) (fun ρ' => hfL ρ' ρ) (by
        have h1 : Continuous fun ρ' : Tip.Rep => L * ‖Tip.quad ρ' - Tip.quad ρ‖ := by
          have := Tip.continuous_quad
          fun_prop
        simpa using h1.tendsto ρ)
  have hψc : ∀ j, Continuous (ψ j) := fun j => by
    have := Tip.continuous_kink
    fun_prop
  have hψs : ∀ j, Q.IsSmoothFunction fun m => ψ j m := fun j =>
    contMDiff_const.mul ((contMDiff_const.mul hfs).add
      (contMDiff_const.mul (isSmoothFunction_kink Q)))
  have hψL : ∀ j, ∀ ρ ρ' : IrreducibleRep 2 2 0, |ψ j ρ.toModuli - ψ j ρ'.toModuli| ≤
      (ε * |L| + 20 * ζ) * ‖Tip.quad ρ.1 - Tip.quad ρ'.1‖ := fun j ρ ρ' => by
    set r := ‖Tip.quad ρ.1 - Tip.quad ρ'.1‖ with hr
    have hr0 : 0 ≤ r := norm_nonneg _
    have h1 : |e j| * |f (Quotient.mk'' ρ.1) - f (Quotient.mk'' ρ'.1)| ≤ ε * (|L| * r) :=
      mul_le_mul (by fin_cases j; exacts [(abs_of_pos hε.1).le, abs_zero.trans_le hε.1.le])
        ((hfL ρ.1 ρ'.1).trans (mul_le_mul_of_nonneg_right (le_abs_self L) hr0)) (abs_nonneg _)
          hε.1.le
    have h2 := mul_le_mul_of_nonneg_left (Tip.abs_kink_sub_le ρ.1 ρ'.1) hζ.1.le
    have h3 := abs_add_le (e j * (f (Quotient.mk'' ρ.1) - f (Quotient.mk'' ρ'.1)))
      (ζ * (Tip.kink (Quotient.mk'' ρ.1) - Tip.kink (Quotient.mk'' ρ'.1)))
    rw [abs_mul, abs_mul, abs_of_pos hζ.1] at h3
    have h4 : ψ j ρ.toModuli - ψ j ρ'.toModuli =
        2⁻¹ * (e j * (f (Quotient.mk'' ρ.1) - f (Quotient.mk'' ρ'.1)) +
          ζ * (Tip.kink (Quotient.mk'' ρ.1) - Tip.kink (Quotient.mk'' ρ'.1))) := by
      change 2⁻¹ * (e j * f (Quotient.mk'' ρ.1) + ζ * Tip.kink (Quotient.mk'' ρ.1)) -
        2⁻¹ * (e j * f (Quotient.mk'' ρ'.1) + ζ * Tip.kink (Quotient.mk'' ρ'.1)) = _
      ring
    rw [h4, abs_mul, abs_of_pos (by norm_num)]
    nlinarith [mul_nonneg hε.1.le (mul_nonneg (abs_nonneg L) hr0), mul_nonneg hζ.1.le hr0]
  have hψζ : ∀ j, ∀ m ∉ irreducibleModuli 2 2 0,
      ∀ᶠ m' in 𝓝 m, ψ j m' = ζ / 2 * Tip.kink m' := fun j m hm => by
    filter_upwards [hf0 m hm] with m' hm'
    simp only [ψ, hm']
    ring
  obtain ⟨⟨K, A⟩, hKA⟩ := exists_eventually_nhdsSet (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    (fun t ht => exists_compacts_growth hψc hψs (half_pos hζ.1) hψζ (y := y) (v := v)
      (t₀ := t) (τ := B * (ε * |L| + 20 * ζ) ^ 2) fun j =>
        (hB.filter_mono (nhds_le_nhdsSet (mem_image_of_mem _ ht))).mono fun _ h i m X hX =>
          h i _ _ (hψs j) (hψL j) m X hX)
    fun t a b hab h k T hT => (h k T hT).imp_right fun h p hp =>
      ⟨fun j => (Prod.le_def.1 hab).1 ((h p hp).1 j),
        (h p hp).2.trans (add_le_add_right (Prod.le_def.1 hab).2 _)⟩
  refine ⟨2 * A, fun k u hu S hS hSs n₀ n₁ hn₀ hn₁ hn₀S hn₁S M₀ M₀' M₁ M₁' h₀ h₀' h₁ h₁' => ?_⟩
  -- the maxima along the path
  set T : ℝ → IrrTotal Q → ℂ := fun t => S (C.lift (y + t • v)) with hT
  have hTf : IsFlatAlong Q C y v k T := ⟨hSs, u, hu, S, hS, fun _ => rfl⟩
  have hTK := fun t ht => hKA.self_of_nhdsSet t ht k T hTf
  choose! p hp using fun t ht => (hTK t ht).1
  have hd : ∀ t x, HasDerivAt (fun t => T t x) (deriv (fun t => T t x) t) t := fun t x =>
    ((ContMDiff.comp (g := fun q : ℝ × IrrTotal Q => T q.1 q.2) hSs
      (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable (by simp) t).hasDerivAt
  have hc : Continuous fun q : ℝ × IrrTotal Q => T q.1 q.2 := hSs.continuous
  have hc' : Continuous fun q : ℝ × IrrTotal Q => deriv (fun t => T t q.2) q.1 :=
    (contMDiff_fderiv_param hSs (1 : ℝ)).continuous
  have hn : Continuous fun q : ℝ × IrrTotal Q => ‖T q.1 q.2‖ ^ 2 := by fun_prop
  have hn' : Continuous fun q : ℝ × IrrTotal Q =>
      2 * inner ℝ (T q.1 q.2) (deriv (fun t => T t q.2) q.1) := by fun_prop
  have hw : ∀ j, Continuous fun x : IrrTotal Q => Real.exp (k * (2 * ψ j (Q.projIrr x))) :=
    fun j => Real.continuous_exp.comp (continuous_const.mul (continuous_const.mul
      ((hψc j).comp (Q.isQuotientMap_proj.continuous.comp continuous_subtype_val))))
  have hM : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
      0 < ‖T t (p t j)‖ ^ 2 * Real.exp (k * (2 * ψ j (Q.projIrr (p t j)))) ∧
      IsGreatest ((fun x => ‖T t x‖ ^ 2 * Real.exp (k * (2 * ψ j (Q.projIrr x)))) '' K)
        (‖T t (p t j)‖ ^ 2 * Real.exp (k * (2 * ψ j (Q.projIrr (p t j))))) := fun j t ht =>
    ⟨mul_pos (pow_pos (norm_pos_iff.2 (hp t ht j).1) 2) (Real.exp_pos _),
      ⟨p t j, ((hTK t ht).2 (p t) (hp t ht)).1 j, rfl⟩,
      forall_mem_image.2 fun x _ => (isPeak_iff.1 (hp t ht j)).2 x⟩
  have hpeak : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ‖T t x‖ ^ 2 * Real.exp (k * (2 * ψ j (Q.projIrr x))) =
      ‖T t (p t j)‖ ^ 2 * Real.exp (k * (2 * ψ j (Q.projIrr (p t j)))) →
        IsPeak k (fun m => ψ j m) (T t) x := fun j t ht x hx =>
    isPeak_iff.2 ⟨fun h0 => by simpa [h0] using hx.trans_ne (hM j t ht).1.ne',
      fun p' => ((isPeak_iff.1 (hp t ht j)).2 p').trans_eq hx.symm⟩
  have hre : ∀ z w : ℂ, 2 * inner ℝ z w / ‖z‖ ^ 2 = 2 * (w / z).re := fun z w => by
    rw [mul_div_assoc, Complex.inner, ← Complex.normSq_eq_norm_sq, Complex.div_re]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have key := abs_log_sub_log_le_of_maxima (n := fun t x => ‖T t x‖ ^ 2)
    (n' := fun t x => 2 * inner ℝ (T t x) (deriv (fun t => T t x) t)) K.isCompact zero_le_one
    hn.continuousOn hn'.continuousOn (fun t _ x _ => (hd t x).norm_sq) (hw 0).continuousOn
    (hw 1).continuousOn (fun _ _ => Real.exp_pos _) (fun _ _ => Real.exp_pos _) (hM 0) (hM 1)
    (B := 2 * (k * (2 * (∑ i, |v i|) * (B * (ε * |L| + 20 * ζ) ^ 2)) + A))
    fun t ht x₁ _ x₂ _ hx₁ hx₂ => by
      have h1 := ((hTK t ht).2 ![x₁, x₂] (Fin.forall_fin_two.2
        ⟨hpeak 0 t ht x₁ hx₁, hpeak 1 t ht x₂ hx₂⟩)).2
      rw [hre, hre, ← mul_sub, ← Complex.sub_re, abs_mul, abs_two]
      exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans h1) two_pos.le
  -- the largest values at the ends of the path
  have hψ0 : ∀ x, 2 * ψ 0 x = ε * f x + ζ * Tip.kink x := fun x => by simp [ψ, e]
  have hψ1 : ∀ x, 2 * ψ 1 x = ζ * Tip.kink x := fun x => by simp [ψ, e]
  have hT0 : T 0 = S (C.lift y) := by simp [hT]
  have hT1 : T 1 = S (C.lift (y + v)) := by simp [hT]
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have e₀ := fun j => (hp 0 h0 j).isGreatest (hψc j) hn₀ (by rwa [hT0])
  have e₁ := fun j => (hp 1 h1 j).isGreatest (hψc j) hn₁ (by rwa [hT1])
  simp only [← hψ0] at h₀ h₁
  simp only [← hψ1] at h₀' h₁'
  have h2 : (ε * |L| + 20 * ζ) ^ 2 ≤ (L ^ 2 + 400) * (ε ^ 2 + ζ ^ 2) := by
    rw [← sq_abs L]
    linarith [sq_nonneg (|L| * ζ - 20 * ε)]
  have h3 := mul_le_mul_of_nonneg_left (mul_le_mul (le_abs_self B) h2 (sq_nonneg _) (abs_nonneg _))
    (show 0 ≤ k * (4 * ∑ i, |v i|) by positivity)
  rw [← (e₀ 0).unique h₀, ← (e₀ 1).unique h₀', ← (e₁ 0).unique h₁, ← (e₁ 1).unique h₁']
  exact key.trans (by linarith)

end FurtherTheory.Faithful
