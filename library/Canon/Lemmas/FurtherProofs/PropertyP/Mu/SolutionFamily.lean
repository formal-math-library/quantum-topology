/-
Families of solutions of the equation of anti-self-duality near a regular one.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.ZeroCoordinates
import Canon.Lemmas.FurtherProofs.PropertyP.Interior.SliceFamily
import Canon.Lemmas.FurtherProofs.PropertyP.Invariance.BoundedZeros
import Canon.Lemmas.FurtherProofs.PropertyP.Invariance.ZeroChart
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.Insertion

/-!
# Families of solutions

Near a solution at which the linearised equation is onto, the solutions in the slice form a family
over the kernel.  Where the perturbation vanishes, such families are smooth in the parameter and the
point.

## Main results

* `FurtherProofs.PropertyP.SolutionSpace.contMDiffAt_form`: families of solutions are smooth.
* `FurtherProofs.PropertyP.SolutionSpace.fderiv_form_eq`: their derivative.
* `FurtherProofs.PropertyP.SolutionSpace.exists_family`: the family over the kernel.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- **Derivatives of families of classes** of square integrable functions are the derivatives at the
points. -/
theorem ae_eq_of_hasFDerivAt {M V Z : Type*} [MeasurableSpace M] {μ : Measure M}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : Z → Lp V 2 μ} {D : Z →L[ℝ] Lp V 2 μ} {z v : Z} (hf : HasFDerivAt f D z) {O : Set M}
    {w : Z → M → V} (hw : ∀ᶠ y in 𝓝 z, ∀ᵐ x ∂μ, x ∈ O → f y x = w y x) {w' : M → V}
    (hd : ∀ x ∈ O, HasDerivAt (fun t : ℝ => w (z + t • v) x) (w' x) 0) :
    ∀ᵐ x ∂μ, x ∈ O → D v x = w' x := by
  have hline : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have hz : z + (0 : ℝ) • v = z := by simp
  have h1 : HasDerivAt (fun t : ℝ => f (z + t • v)) (D v) 0 :=
    HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by rwa [hz]) hline
  obtain ⟨t, ht, hta⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hasDerivAt_iff_tendsto_slope_zero.1 h1)).exists_seq_tendsto_ae'
  have h2 : ∀ᶠ n in atTop, ∀ᵐ x ∂μ, x ∈ O → f (z + t n • v) x = w (z + t n • v) x := by
    refine (ht.mono_right nhdsWithin_le_nhds).eventually
      (hline.continuousAt.eventually (p := fun y => ∀ᵐ x ∂μ, x ∈ O → f y x = w y x) ?_)
    simpa only [hz] using hw
  obtain ⟨N, hN⟩ := eventually_atTop.1 h2
  have h3 : ∀ᵐ x ∂μ, ∀ n, N ≤ n → x ∈ O → f (z + t n • v) x = w (z + t n • v) x :=
    ae_all_iff.2 fun n => ae_all_iff.2 fun hn => hN n hn
  have h4 : ∀ᵐ x ∂μ, ∀ n, ((t n)⁻¹ • (f (z + (0 + t n) • v) - f (z + (0 : ℝ) • v)) : Lp V 2 μ) x =
      (t n)⁻¹ • (f (z + t n • v) x - f z x) := ae_all_iff.2 fun n => by
    rw [zero_add, hz]
    filter_upwards [Lp.coeFn_smul (t n)⁻¹ (f (z + t n • v) - f z),
      Lp.coeFn_sub (f (z + t n • v)) (f z)] with x h5 h6
    rw [h5, Pi.smul_apply, h6, Pi.sub_apply]
  filter_upwards [hta, h3, h4, hw.self_of_nhds] with x h5 h6 h7 h8 hx
  refine tendsto_nhds_unique h5
    (((hasDerivAt_iff_tendsto_slope_zero.1 (hd x hx)).comp ht).congr' ?_)
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [h7, h6 n hn hx, h8 hx, Function.comp_apply, zero_add, hz]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Derivatives in a parameter are continuous in the parameter and the point. -/
theorem continuousAt_fderiv_param {Z V : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {w : Z → M → V} {z : Z} {x : M}
    (h : ContMDiffAt (𝓘(ℝ, Z).prod I) 𝓘(ℝ, V) 1 (fun y => w y.1 y.2) (z, x)) :
    ContinuousAt (fun y : Z × M => fderiv ℝ (fun z => w z y.2) y.1) (z, x) := by
  have h1 : ContMDiffAt ((𝓘(ℝ, Z).prod I).prod 𝓘(ℝ, Z)) 𝓘(ℝ, V) 1
      (Function.uncurry fun (y : Z × M) z => w z y.2) ((z, x), z) :=
    ContMDiffAt.comp ((z, x), z) (f := fun y : (Z × M) × Z => (y.2, y.1.2)) h
      (contMDiffAt_snd.prodMk contMDiffAt_fst.snd)
  have h2 := (h1.mfderiv (m := 0) (fun (y : Z × M) z => w z y.2) Prod.fst contMDiffAt_fst
    (by simp)).continuousAt
  have h3 := inTangentCoordinates_model_space (𝕜 := ℝ) (I := 𝓘(ℝ, Z)) (I' := 𝓘(ℝ, V))
    (Prod.fst : Z × M → Z) (fun y => w y.1 y.2)
    (fun y => mfderiv 𝓘(ℝ, Z) 𝓘(ℝ, V) (fun z => w z y.2) y.1) (z, x)
  refine (h3 ▸ h2).congr (Eventually.of_forall fun x => ?_)
  exact mfderiv_eq_fderiv

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {G : Type*} [Group G] [MulAction G M] [Fintype G] {q : G → ℍ[ℝ]} {A₀ : Fin 4 → M → ℍ[ℝ]}
  {κ Λ : Type*} [Fintype κ] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  {P : Λ → Perturbation (I := I) e q} {Q : κ → Perturbation (I := I) e q} {c : κ → Λ → ℝ}

namespace SolutionSpace

variable (hP : IsPerturbationPath P Q c)
  (hN : ∃ N, ∀ x i j k, |structureFunction he i j k x| ≤ N) (hA₀ : ∃ K, ∀ i x, ‖A₀ i x‖ ≤ K)
  (z : SolutionSpace he P A₀) {C : ℝ≥0} [ht : Fact (IsTwist e q)] (hC : IsEmbedded he q C)
  (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))

section Family

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {f : Z → Λ × TwistedJets (twistForm q) imaginaryForms he} {Y : Z → SolutionSpace he P A₀} {k₀ : Z}
  {n : ℕ} {O : Set M} {x : M} (hf : ContDiffAt ℝ n f k₀)
  (hY : ∀ᶠ k in 𝓝 k₀, z.equation hP hN hA₀ ht.out hC hd (f k) = 0 ∧ z.IsTranslate (f k) (Y k))
  (hO : IsOpen O) (hPO : ∀ᶠ k in 𝓝 k₀, Disjoint O (P (Y k).time).support) (hx : x ∈ O)

include hf hY hO hPO hx

private theorem contMDiffAt_difference : ContMDiffAt (𝓘(ℝ, Z).prod I) 𝓘(ℝ, FormSpace) n
    (fun y => toForm ((Y y.1).form - z.form) y.2) (k₀, x) := by
  obtain ⟨Ω, hΩ, hΩo, h0Ω⟩ := mem_nhds_iff.1 ((hf.eventually (by simp)).and (hY.and hPO))
  refine (contMDiffOn_sliceSolutions z.isSolution.isConnection hC hO hΩo
    (J := fun k => (f k).2) (w := fun k => toForm ((Y k).form - z.form))
    (fun k hk => (hΩ hk).1.snd.contDiffWithinAt) (fun k hk => (hΩ hk).2.1.2.isSmoothJet)
    fun k hk x hx => ?_).contMDiffAt ((hΩo.prod hO).mem_nhds ⟨h0Ω, hx⟩)
  have h1 := (hΩ hk).2.1.2
  have h2 := (hΩ hk).2.2
  rw [h1.time_eq] at h2
  rw [← sliceEquation_of_notMem _ (disjoint_left.1 h2 hx)]
  exact congrFun (z.sliceEquation_eq_zero hP hN hA₀ ht.out hC hd h1.isSmoothJet (hΩ hk).2.1.1) x

/-- **Families of solutions are smooth** where the perturbation vanishes. -/
theorem contMDiffAt_form (i : Fin 4) : ContMDiffAt (𝓘(ℝ, Z).prod I) 𝓘(ℝ, ℍ[ℝ]) n
    (fun y => (Y y.1).form i y.2) (k₀, x) := by
  have h1 := z.contMDiffAt_difference hP hN hA₀ hC hd hf hY hO hPO hx
  have h2 := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) i).contDiff.comp_contMDiffAt h1
  have h3 : ContMDiffAt (𝓘(ℝ, Z).prod I) 𝓘(ℝ, ℍ[ℝ]) n (fun y => z.form i y.2) (k₀, x) :=
    ContMDiffAt.comp (k₀, x) ((z.isSolution.isConnection i).1.contMDiffAt.of_le (mod_cast le_top))
      contMDiffAt_snd
  refine (h3.add h2).congr_of_eventuallyEq (.of_forall fun y => ?_)
  exact (add_sub_cancel _ _).symm

/-- **The derivative of a family of solutions** is the value of the derivative of the jets. -/
theorem fderiv_form_eq (hn : n ≠ 0) {v : Z} {w : M → FormSpace}
    (hw : HasValueOn (fderiv ℝ f k₀ v).2 O w) (i : Fin 4) :
    fderiv ℝ (fun k => (Y k).form i x) k₀ v = w x i := by
  have := isOpenPosMeasure_frameVolume he
  have hn' : (1 : WithTop ℕ∞) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
  set u : Z → M → FormSpace := fun k => toForm ((Y k).form - z.form)
  have h1 : ∀ x ∈ O, ContMDiffAt (𝓘(ℝ, Z).prod I) 𝓘(ℝ, FormSpace) 1 (fun y => u y.1 y.2)
      (k₀, x) := fun x hx =>
    (z.contMDiffAt_difference hP hN hA₀ hC hd hf hY hO hPO hx).of_le hn'
  have h2 : ∀ x ∈ O, HasFDerivAt (fun k => u k x) (fderiv ℝ (fun k => u k x) k₀) k₀ := fun x hx =>
    (ContMDiffAt.comp k₀ (h1 x hx) (f := fun k : Z => (k, x)) (contMDiffAt_id.prodMk
      contMDiffAt_const)).contDiffAt.differentiableAt one_ne_zero |>.hasFDerivAt
  -- the two derivatives agree almost everywhere
  have h3 : HasFDerivAt (fun k => formValue q he (f k).2)
      (formValue q he ∘L .snd ℝ _ _ ∘L fderiv ℝ f k₀) k₀ :=
    (formValue q he).hasFDerivAt.comp k₀
      (hasFDerivAt_snd.comp k₀ (hf.differentiableAt (by exact_mod_cast hn)).hasFDerivAt)
  have h4 := ae_eq_of_hasFDerivAt (v := v) h3 (O := O) (w := u)
    (hY.mono fun k hk => hk.2.isSmoothJet.coeFn_formValue.mono fun x h _ => h)
    (w' := fun x => fderiv ℝ (fun k => u k x) k₀ v) fun x hx => by
      have h5 : HasDerivAt (fun t : ℝ => k₀ + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add k₀
      exact HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using h2 x hx) h5
  have h5 : (fun x => fderiv ℝ (fun k => u k x) k₀ v) =ᵐ[(frameVolume e).restrict O]
      fun x => ((fderiv ℝ f k₀ v).2.1.1 x).1 := by
    refine (ae_restrict_iff' hO.measurableSet).2 ?_
    filter_upwards [h4, coeFn_formValue (fderiv ℝ f k₀ v).2] with x h6 h7 hx
    exact (h6 hx).symm.trans h7
  have h5 : EqOn (fun x => fderiv ℝ (fun k => u k x) k₀ v) w O :=
    Measure.eqOn_open_of_ae_eq (h5.trans hw.2) hO (fun x hx =>
      (((continuousAt_fderiv_param (h1 x hx)).comp_of_eq (f := fun x => (k₀, x)) (by fun_prop)
        rfl).clm_apply continuousAt_const).continuousWithinAt) hw.1
  have h6 : HasFDerivAt (fun k => (Y k).form i x)
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) i ∘L fderiv ℝ (fun k => u k x) k₀) k₀ := by
    refine (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) i).hasFDerivAt.comp k₀
      (h2 x hx)).const_add (z.form i x)).congr_of_eventuallyEq (.of_forall fun k => ?_)
    exact (add_sub_cancel _ _).symm
  rw [h6.fderiv]
  exact congrArg (fun a : FormSpace => a i) (h5 hx)

end Family

/-- **The solutions near a regular one** form a family over the kernel of the linearised equation;
`κ` gives the parameters of the zeros of the equation. -/
theorem exists_family [CompleteSpace Λ] {n : ℕ} (hn : n ≠ 0)
    (hE : ContDiffAt ℝ n (z.equation hP hN hA₀ ht.out hC hd) 0)
    (hsurj : Function.Surjective (z.linearisation hP hN hA₀ ht.out hC hd))
    [FiniteDimensional ℝ (z.linearisation hP hN hA₀ ht.out hC hd).ker]
    (hs : ∀ᶠ x in 𝓝 0, z.equation hP hN hA₀ ht.out hC hd x = 0 → ∃ y, z.IsTranslate x y) :
    ∃ (f : (z.linearisation hP hN hA₀ ht.out hC hd).ker →
          Λ × TwistedJets (twistForm q) imaginaryForms he)
      (Y : (z.linearisation hP hN hA₀ ht.out hC hd).ker → SolutionSpace he P A₀)
      (κ : Λ × TwistedJets (twistForm q) imaginaryForms he →
        (z.linearisation hP hN hA₀ ht.out hC hd).ker),
      (ContDiffAt ℝ n f 0 ∧ f 0 = 0 ∧ Y 0 = z ∧
        ∀ᶠ k in 𝓝 0, z.equation hP hN hA₀ ht.out hC hd (f k) = 0 ∧ z.IsTranslate (f k) (Y k)) ∧
      ContDiffAt ℝ n κ 0 ∧ κ 0 = 0 ∧
      (∀ᶠ x in 𝓝 0, z.equation hP hN hA₀ ht.out hC hd x = 0 → z.IsTranslate x (Y (κ x))) ∧
      ∀ v, z.linearisation hP hN hA₀ ht.out hC hd v = 0 →
        fderiv ℝ f 0 (fderiv ℝ κ 0 v) = v := by
  classical
  have h0 := z.equation_zero hP hN hA₀ hC hd
  have hL : HasFDerivAt (z.equation hP hN hA₀ ht.out hC hd)
      (z.linearisation hP hN hA₀ ht.out hC hd) 0 := hasFDerivAt_pathMap hP ht.out _ hC hd _ _
  obtain ⟨f, κ, hf, hκ, hκ0, hfg, hfκ, hfd⟩ := exists_zeroCoordinates hn hE h0 hL hsurj
    (Submodule.ClosedComplemented.of_finiteDimensional _)
  have hf0 : f 0 = 0 := by
    have h1 := hfκ.self_of_nhds h0
    rwa [hκ0] at h1
  set Y : (z.linearisation hP hN hA₀ ht.out hC hd).ker → SolutionSpace he P A₀ := fun k =>
    if h : ∃ y, z.IsTranslate (f k) y then h.choose else z with hY
  have hYz : ∀ {k y}, z.IsTranslate (f k) y → Y k = y := fun {k y} h => by
    have h1 : ∃ y, z.IsTranslate (f k) y := ⟨y, h⟩
    simp only [hY, dif_pos h1]
    exact h1.choose_spec.eq h
  have hY' : ∀ᶠ k in 𝓝 0, z.IsTranslate (f k) (Y k) := by
    have h1 := hf.continuousAt.eventually (hf0.symm ▸ hs)
    filter_upwards [hfg, h1] with k h2 h3
    obtain ⟨y, hy⟩ := h3 h2
    rwa [hYz hy]
  refine ⟨f, Y, κ, ⟨hf, hf0, hYz (hf0.symm ▸ z.isTranslate_zero), hfg.and hY'⟩, hκ, hκ0, ?_, hfd⟩
  filter_upwards [hfκ, hκ.continuousAt.eventually (hκ0.symm ▸ hY')] with x h1 h2 h3
  rwa [h1 h3] at h2

end SolutionSpace

end FurtherProofs.PropertyP
