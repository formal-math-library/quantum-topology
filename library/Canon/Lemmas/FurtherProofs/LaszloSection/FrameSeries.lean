/-
Families of frames of flat bundles in Laurent series.
-/
import Canon.Lemmas.FurtherProofs.LaszloGluing.Families
import Canon.Lemmas.FurtherProofs.LaszloHitchin.Residue.GluingFamily
import Canon.Lemmas.FurtherProofs.LaszloSection.TaylorFamily
import Canon.Lemmas.FurtherProofs.LaszloSection.VacuumForm

/-!
# Families of frames in Laurent series

The bundles of a smooth family of representations are glued by words with smooth coefficients, and
the expansions of the frames at the marked point are smooth too.

## Main definition

* `FurtherProofs.LaszloSection.IsFrameSeries`: words that glue the bundles of a family of
  representations, with the expansions of the frames.

## Main result

* `FurtherProofs.LaszloSection.exists_isFrameSeries`: their existence.
-/

open FarTopology.ConformalBlocks FlatConnection LaszloHitchin LaszloLoops LaszloRoute Matrix
open QuantumRep.SUn Filter Topology
open scoped ContDiff MatrixGroups Matrix.Norms.L2Operator

namespace FurtherProofs.LaszloSection

variable {g N : ℕ} {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- Over the open set `J` of parameters the words `L` glue the bundles of the representations `ρ t`
on the conjugates of the curves of `h t`; the words and the expansions `P t` of the frames at the
marked point are of class `C^n`. -/
structure IsFrameSeries (h : T → SurfaceGroupExtension g →* SL(2, ℝ)) (ρ : T → Rep g N)
    (n : WithTop ℕ∞) (J : Set T) (L : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (T → ℂ)))
    (P : T → SpecialLinearGroup (Fin N) (LaurentSeries ℂ)) : Prop where
  isOpen : IsOpen J
  contDiffOn : ∀ f ∈ L, ContDiffOn ℝ n f.2.2 J
  isMatrixFamily : IsMatrixFamily n J fun t => (P t).1
  isFrameExpansion : ∀ t ∈ J, IsFrameExpansion (h t) (ρ t).value (wordAt L t) (P t)

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- A power of the coordinate clears the poles of the inverses of the matrices of a word. -/
theorem exists_loopMatrix_mul_eq (L : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (T → ℂ))) :
    ∃ (m : ℕ) (G : T → ℂ → Matrix (Fin N) (Fin N) ℂ),
      (∀ t, (∀ f ∈ L, ContDiffAt ℝ ∞ f.2.2 t) → ∀ s i j,
        ContDiffAt ℝ ∞ (fun q : T × ℂ => G q.1 q.2 i j) (t, s)) ∧
      (∀ t i j, Differentiable ℂ fun s => G t s i j) ∧
      ∀ t s, s ≠ 0 →
        loopMatrix (wordAt L t) s * G t s = s ^ m • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  induction L with
  | nil =>
    exact ⟨0, fun _ _ => 1, fun t _ s i j => contDiffAt_const, fun t i j => differentiable_const _,
      fun t s _ => by simp [wordAt, loopMatrix]⟩
  | cons f L ih =>
    obtain ⟨m, G, hG, hd, he⟩ := ih
    obtain ⟨⟨⟨a, b⟩, hab⟩, k, x⟩ := f
    refine ⟨m + k.natAbs, fun t s => G t s * (s ^ k.natAbs • (1 : Matrix (Fin N) (Fin N) ℂ) -
      Matrix.single a b (x t * s ^ (k + k.natAbs).toNat)), fun t ht s i j => ?_, fun t i j => ?_,
        fun t s hs => ?_⟩
    · have h1 : ∀ l, ContDiffAt ℝ ∞ (fun q : T × ℂ => (q.2 ^ k.natAbs •
          (1 : Matrix (Fin N) (Fin N) ℂ) - Matrix.single a b
            (x q.1 * q.2 ^ (k + k.natAbs).toNat)) l j) (t, s) := fun l => by
        have h2 : ContDiffAt ℝ ∞ (fun q : T × ℂ => x q.1) (t, s) :=
          ContDiffAt.comp (t, s) (ht _ List.mem_cons_self) contDiffAt_fst
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
        refine ((contDiffAt_snd.pow _).mul contDiffAt_const).sub ?_
        split_ifs
        · exact h2.mul (contDiffAt_snd.pow _)
        · exact contDiffAt_const
      simp only [Matrix.mul_apply]
      exact ContDiffAt.sum fun l _ =>
        (hG t (fun f hf => ht f (List.mem_cons_of_mem _ hf)) s i l).mul (h1 l)
    · simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.single_apply,
        smul_eq_mul]
      refine Differentiable.fun_sum fun l _ => (hd t i l).mul (.sub (by fun_prop) ?_)
      split_ifs <;> fun_prop
    · have h1 : s ^ (k + k.natAbs).toNat = s ^ k * s ^ k.natAbs := by
        rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_add₀ hs, zpow_natCast]
      have h2 : loopMatrix (wordAt (⟨⟨(a, b), hab⟩, k, x⟩ :: L) t) s =
          (1 + Matrix.single a b (x t * s ^ k)) * loopMatrix (wordAt L t) s := rfl
      have h3 : Matrix.single a b (x t * (s ^ k * s ^ k.natAbs)) =
          s ^ k.natAbs • Matrix.single a b (x t * s ^ k) := by
        rw [Matrix.smul_single, smul_eq_mul]
        congr 1
        ring
      have h4 : Matrix.single a b (x t * s ^ k) * Matrix.single a b (x t * s ^ k) = 0 :=
        Matrix.single_mul_single_of_ne (h := hab.symm) ..
      rw [h2, mul_assoc, ← mul_assoc (loopMatrix _ s), he t s hs, h1, h3, ← smul_sub, smul_mul_smul,
        one_mul, ← pow_add, mul_smul_comm, add_mul, one_mul, mul_sub, h4, mul_one, sub_zero,
        sub_add_cancel]

/-- The matrices of a word have determinant one. -/
theorem det_loopMatrix (w : List (RootFactor N)) (s : ℂ) : (loopMatrix w s).det = 1 := by
  induction w with
  | nil => exact Matrix.det_one
  | cons f w ih =>
    rw [loopMatrix, Matrix.det_mul, ih, mul_one]
    exact Matrix.det_transvection_of_ne _ _ f.1.2 _

/-- The frame of a gluing has determinant one next to the marked point. -/
theorem det_frame_eq_one {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    {R : Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ} {w : List (RootFactor N)} {r : ℝ}
    {A B : ℂ → Matrix (Fin N) (Fin N) ℂ} (hAB : IsGluingData h R w r A B) {s : ℂ}
    (hs : s ∈ Metric.ball (0 : ℂ) r) (hs0 : s ≠ 0) : (A (Complex.I + s)).det = 1 := by
  have h1 := hAB.det_disc s hs
  rwa [hAB.eq_mul s hs hs0, Matrix.det_mul, det_loopMatrix, mul_one] at h1

section

variable [FiniteDimensional ℝ T] {h : T → SurfaceGroupExtension g →* SL(2, ℝ)} {ρ : T → Rep g N}
  {t₀ : T} {L : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (T → ℂ))} {r : ℝ}
  {A B : T → ℂ → Matrix (Fin N) (Fin N) ℂ} (hr : 0 < r) (hL : ∀ f ∈ L, ContDiffAt ℝ ∞ f.2.2 t₀)
  (hAB : ∀ᶠ t in 𝓝 t₀, IsGluingData (mirrorMarking (h t)) (ρ t).value (wordAt L t) r (A t) (B t))
  (hB : ∀ s ∈ Metric.ball (0 : ℂ) r, ∀ i j,
    ContDiffAt ℝ ∞ (fun q : T × ℂ => B q.1 q.2 i j) (t₀, s))

include hr hL hAB hB

/-- The expansions at the marked point of the frames of a smooth family of gluings, and those of the
derivatives of the frames in the parameter. -/
theorem exists_frameFamily (n : ℕ) :
    ∃ J P, t₀ ∈ J ∧ IsFrameSeries h ρ (n + 1) J L P ∧
      (∀ t ∈ J, IsGluingData (mirrorMarking (h t)) (ρ t).value (wordAt L t) r (A t) (B t) ∧
        IsMatrixExpansion (P t).1 fun s => A t (Complex.I + s)) ∧
      (∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ i j, DifferentiableAt ℝ (fun t => A t (Complex.I + s) i j) t₀) ∧
      ∀ e P', HasMatrixDerivAt (fun t => (P t).1) P' t₀ e → ∀ i j,
        (P' i j).IsExpansionAtZero fun s => fderiv ℝ (fun t => A t (Complex.I + s) i j) t₀ e := by
  obtain ⟨m, G, hG, hGd, hGe⟩ := exists_loopMatrix_mul_eq L
  have hf : ∀ i j, ∀ s ∈ Metric.ball (0 : ℂ) r,
      ContDiffAt ℝ ∞ (fun q : T × ℂ => (B q.1 q.2 * G q.1 q.2) i j) (t₀, s) := fun i j s hs => by
    simp only [Matrix.mul_apply]
    exact ContDiffAt.sum fun l _ => (hB s hs i l).mul (hG t₀ hL s l j)
  have hd : ∀ i j, ∀ᶠ t in 𝓝 t₀,
      DifferentiableOn ℂ (fun s => (B t s * G t s) i j) (Metric.ball 0 r) := fun i j => by
    filter_upwards [hAB] with t ht
    simp only [Matrix.mul_apply]
    exact DifferentiableOn.fun_sum fun l _ =>
      (ht.differentiableOn_disc i l).mul (hGd t l j).differentiableOn
  choose J hJ ht₀ c hc _ hce hc' using fun i j => exists_taylorFamily hr (hf i j) (hd i j) n
  have hL' : ∀ᶠ t in 𝓝 t₀, ∀ f ∈ L, ContDiffAt ℝ (n + 1) f.2.2 t := by
    refine (eventually_all_finite (List.finite_toSet L)).2 fun f hf => ?_
    exact ((hL f hf).of_le (by exact_mod_cast le_top)).eventually
      (by exact_mod_cast WithTop.coe_ne_top)
  obtain ⟨J₀, hJ₀, hJ₀o, ht₀'⟩ := eventually_nhds_iff.1 (hAB.and hL')
  -- the expansions of the frames
  have hfr : ∀ t ∈ J₀, ∀ s ∈ Metric.ball (0 : ℂ) r, s ≠ 0 →
      A t (Complex.I + s) = s ^ (-m : ℤ) • (B t s * G t s) := fun t ht s hs hs0 => by
    rw [(hJ₀ t ht).1.eq_mul s hs hs0, mul_assoc, hGe t s hs0, mul_smul_comm, mul_one, smul_smul,
      _root_.zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero m hs0), one_smul]
  have hpunct : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ Metric.ball (0 : ℂ) r ∧ s ≠ 0 :=
    Eventually.and (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 hr)) self_mem_nhdsWithin
  let M : T → Matrix (Fin N) (Fin N) (LaurentSeries ℂ) := fun t =>
    Matrix.of fun i j => HahnSeries.single (-m : ℤ) 1 * c i j t
  let J' : Set T := J₀ ∩ ⋂ i, ⋂ j, J i j
  have hJ'o : IsOpen J' := hJ₀o.inter (isOpen_iInter_of_finite fun i =>
    isOpen_iInter_of_finite fun j => hJ i j)
  have ht₁ : t₀ ∈ J' := ⟨ht₀', Set.mem_iInter₂.2 ht₀⟩
  have hM : ∀ t ∈ J', IsMatrixExpansion (M t) fun s => A t (Complex.I + s) := fun t ht i j => by
    refine ((LaurentSeries.isExpansionAtZero_monomial (-m) 1).mul_series (hce i j t
      (Set.mem_iInter₂.1 ht.2 i j))).of_eventuallyEq ?_
    filter_upwards [hpunct] with s hs
    rw [Pi.mul_apply, one_mul, hfr t ht.1 s hs.1 hs.2, Matrix.smul_apply, smul_eq_mul]
  have hM1 : ∀ t ∈ J', (M t).det = 1 := fun t ht => by
    refine (hM t ht).det.eq_series (LaurentSeries.IsExpansionAtZero.of_eventuallyEq
      (LaurentSeries.isExpansionAtZero_monomial 0 1) ?_)
    filter_upwards [hpunct] with s hs
    rw [det_frame_eq_one (hJ₀ t ht.1).1 hs.1 hs.2, zpow_zero, mul_one]
  have hM2 : IsMatrixFamily (n + 1) J' M := fun i j => (IsSeriesFamily.const _).mul
    ⟨fun k => ((hc i j).1 k).mono fun t ht => Set.mem_iInter₂.1 ht.2 i j, (hc i j).2⟩
  have hex : ∀ t, ∃ Q : SpecialLinearGroup (Fin N) (LaurentSeries ℂ),
      (t ∈ J' → Q.1 = M t) ∧ (t ∉ J' → Q.1 = 1) := fun t => by
    by_cases ht : t ∈ J'
    · exact ⟨⟨M t, hM1 t ht⟩, fun _ => rfl, fun h => absurd ht h⟩
    · exact ⟨1, fun h => absurd h ht, fun _ => rfl⟩
  choose P hP hP1 using hex
  have hP2 : ∀ t ∈ J', IsMatrixExpansion (P t).1 fun s => A t (Complex.I + s) := fun t ht => by
    rw [hP t ht]
    exact hM t ht
  -- the derivatives in the parameter
  have hder : ∀ s ∈ Metric.ball (0 : ℂ) r, s ≠ 0 → ∀ i j,
      HasFDerivAt (fun t => A t (Complex.I + s) i j)
        (s ^ (-m : ℤ) • fderiv ℝ (fun t => (B t s * G t s) i j) t₀) t₀ := fun s hs hs0 i j => by
    refine ((hasFDerivAt_param (f := fun t s => (B t s * G t s) i j) ((hf i j s hs).differentiableAt
      (by simp))).differentiableAt.hasFDerivAt.const_smul _).congr_of_eventuallyEq ?_
    filter_upwards [hJ₀o.mem_nhds ht₀'] with t ht
    exact congrFun (congrFun (hfr t ht s hs hs0) i) j
  refine ⟨J', P, ht₁, ⟨hJ'o, fun f hf t ht => ((hJ₀ t ht.1).2 f hf).contDiffWithinAt, fun i j =>
    ⟨fun k => ((hM2 i j).1 k).congr fun t ht => congrArg (fun X => (X i j).coeff k) (hP t ht), ?_⟩,
      fun t ht => ⟨r, A t, B t, hr, (hJ₀ t ht.1).1, hP2 t ht⟩⟩, fun t ht =>
        ⟨(hJ₀ t ht.1).1, hP2 t ht⟩, ?_, fun e P' hP' i j => ?_⟩
  · obtain ⟨b, hb⟩ := (hM2 i j).2
    refine ⟨min b 0, fun t k hk => ?_⟩
    by_cases ht : t ∈ J'
    · exact (congrArg (fun X => (X i j).coeff k) (hP t ht)).trans
        (hb t k (hk.trans_le (min_le_left _ _)))
    · refine (congrArg (fun X => (X i j).coeff k) (hP1 t ht)).trans ?_
      rw [Matrix.one_apply]
      split_ifs
      · exact HahnSeries.coeff_single_of_ne (hk.trans_le (min_le_right _ _)).ne
      · rfl
  · filter_upwards [hpunct] with s hs i j using (hder s hs.1 hs.2 i j).differentiableAt
  · choose c' hc' hce' using fun i j => hc' i j e
    have h1 : HasMatrixDerivAt M (Matrix.of fun i j => HahnSeries.single (-m : ℤ) 1 * c' i j) t₀
        e := fun i j k => by
      simp only [M, Matrix.of_apply, HahnSeries.coeff_single_mul, one_mul]
      exact hc' i j _
    have h2 : (fun t => (P t).1) =ᶠ[𝓝 t₀] M := by
      filter_upwards [hJ'o.mem_nhds ht₁] with t ht using hP t ht
    rw [hP'.unique (h1.congr_of_eventuallyEq h2)]
    refine ((LaurentSeries.isExpansionAtZero_monomial (-m) 1).mul_series
      (hce' i j)).of_eventuallyEq ?_
    filter_upwards [hpunct] with s hs
    rw [(hder s hs.1 hs.2 i j).fderiv, Pi.mul_apply, one_mul]
    rfl

/-- The expansions at the marked point of the frames of a smooth family of gluings, and the periods
of their logarithmic derivatives along lines over one curve. -/
theorem exists_isFrameSeries_of_isGluingData (hg : 2 ≤ g) (hh : IsTeichmullerPoint (h t₀))
    (hA : ∀ z : ℂ, 0 < z.im → z ∉ markedOrbit (mirrorMarking (h t₀)) → ∀ i j,
      ContDiffAt ℝ ∞ (fun q : T × ℂ => A q.1 q.2 i j) (t₀, z)) (n : ℕ) :
    ∃ J P, t₀ ∈ J ∧ IsFrameSeries h ρ (n + 1) J L P ∧
      ∀ e P', HasMatrixDerivAt (fun t => (P t).1) P' t₀ e →
        (∀ᶠ τ : ℝ in 𝓝 0, h (t₀ + τ • e) = h t₀) →
          ∀ c : Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ,
            (∀ x i j, HasLineDerivAt ℝ (fun t => (ρ t).value x i j)
              ((c x * (ρ t₀).value x) i j) t₀ e) →
              IsPeriodExpansion (h t₀) (ρ t₀).value c (P' * ((P t₀)⁻¹).1) := by
  obtain ⟨J, P, ht, hP, hJ, hd, hP'⟩ := exists_frameFamily hr hL hAB hB n
  refine ⟨J, P, ht, hP, fun e P' h' he k hk => ?_⟩
  have h0 : t₀ + (0 : ℝ) • e = t₀ := by simp
  have hline : Tendsto (fun τ : ℝ => t₀ + τ • e) (𝓝 0) (𝓝 t₀) := by
    have h1 : Continuous fun τ : ℝ => t₀ + τ • e := by fun_prop
    simpa using h1.tendsto 0
  refine ⟨paramLogDeriv (fun τ : ℝ => A (t₀ + τ • e)) 0, ?_, IsMatrixExpansion.mul (fun i j =>
    (hP' e P' h' i j).of_eventuallyEq ?_) fun i j => ((hJ t₀ ht).2.adjugate i j).of_eventuallyEq ?_⟩
  · have h1 := hasPeriods_paramLogDeriv_of_unitary (t := 0) (h := h t₀)
      (R := fun τ => (ρ (t₀ + τ • e)).value) (w := fun τ => wordAt L (t₀ + τ • e))
      (A := fun τ => A (t₀ + τ • e)) (B := fun τ => B (t₀ + τ • e)) (r := r) (c := k) hg hh
      (by filter_upwards [hline.eventually hAB, he] with τ hτ hτ'; rwa [← hτ'])
      (fun z hz hz' i j => ?_) (fun x => ?_) fun x => hasDerivAt_pi.2 fun i =>
        hasDerivAt_pi.2 fun j => ?_
    · simpa only [h0] using h1
    · exact ContDiffAt.comp₂ (g := fun q : T × ℂ => A q.1 q.2 i j) (f₁ := fun q : ℝ × ℂ =>
        t₀ + q.1 • e) (x := (0, z)) (by
          simpa only [h0] using (hA z hz hz' i j).of_le (m := 2) (WithTop.coe_le_coe.2 le_top))
        (by fun_prop) contDiffAt_snd
    · exact Matrix.mem_unitaryGroup_iff.1 ((ρ (t₀ + (0 : ℝ) • e)).1 (some x)).2.1
    · simp only [h0]
      exact hk x i j
  · filter_upwards [hd] with s hs
    have h1 : HasDerivAt (fun τ : ℝ => A (t₀ + τ • e) (Complex.I + s)) (Matrix.of fun i j =>
        fderiv ℝ (fun t => A t (Complex.I + s) i j) t₀ e) 0 :=
      hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => (hs i j).hasFDerivAt.hasLineDerivAt e
    rw [h1.deriv, Matrix.of_apply]
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 hr), self_mem_nhdsWithin]
      with s hs hs0
    simp only [h0, Matrix.inv_def, det_frame_eq_one (hJ t₀ ht).1 hs hs0, Ring.inverse_one, one_smul]

end

/-- **Frames of smooth families of flat bundles**: words that glue the bundles, with the expansions
of the frames at the marked point.  Along lines over one curve the logarithmic derivative of the
expansions has the periods of the tangent cocycle of the representations. -/
theorem exists_isFrameSeries [FiniteDimensional ℝ T] (hg : 2 ≤ g) (hN : 2 ≤ N)
    {h : T → SurfaceGroupExtension g →* SL(2, ℝ)} {ρ : T → Rep g N} {t₀ : T}
    (hh : ∀ᶠ t in 𝓝 t₀, IsTeichmullerPoint (h t))
    (hs : ∀ x i j, ContDiffAt ℝ ∞ (fun t => (markedGenerator (h t) x).1 i j) t₀)
    (hρ : ∀ x i j, ContDiffAt ℝ ∞ (fun t => (ρ t).value x i j) t₀) (n : ℕ) :
    ∃ J L P, t₀ ∈ J ∧ IsFrameSeries h ρ (n + 1) J L P ∧
      ∀ e P', HasMatrixDerivAt (fun t => (P t).1) P' t₀ e →
        (∀ᶠ τ : ℝ in 𝓝 0, h (t₀ + τ • e) = h t₀) →
          ∀ c : Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ,
            (∀ x i j, HasLineDerivAt ℝ (fun t => (ρ t).value x i j)
              ((c x * (ρ t₀).value x) i j) t₀ e) →
              IsPeriodExpansion (h t₀) (ρ t₀).value c (P' * ((P t₀)⁻¹).1) := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨L, r, A, B, hr, hL, hAB, hA, hB⟩ := exists_isGluingData_family hg hh hs hρ
  obtain ⟨J, P, h1, h2, h3⟩ :=
    exists_isFrameSeries_of_isGluingData hr hL hAB hB hg hh.self_of_nhds hA n
  exact ⟨J, L, P, h1, h2, h3⟩

end FurtherProofs.LaszloSection
