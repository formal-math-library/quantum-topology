/-
Families of solutions of a quadratic system of Dirac type which depend on parameters.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Interior.Difference

/-!
# Families of solutions

Let `f z` be solutions on an open set of dimension four of a quadratic system of Dirac type, where
`z` runs through an open set of a finite dimensional space.  If `f` is of class `C^n` as a function
of `z` with values in `L²`, then the solutions and all their derivatives are of class `C^n` in `z`
and the point together.

## Main definitions

* `FurtherProofs.PropertyP.Interior.IsSolutionFamily`: such a family.

## Main results

* `FurtherProofs.PropertyP.Interior.IsSolutionFamily.contDiffOn_iteratedFDeriv`: the solutions
  and their derivatives are of class `C^n`.
-/

open MeasureTheory Module Filter Topology Metric Set DiracSystem
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace FurtherProofs.PropertyP.Interior

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {ι κ : Type*} [Fintype ι] [Fintype κ] {b : Basis ι ℝ E} {a : ι → E → F →L[ℝ] F}
  {g : ι → ι → E → ℝ} {U : Set E} {c₀ : E → F} {c₁ : E → F →L[ℝ] F}
  {c₂ : E → F →L[ℝ] F →L[ℝ] F}
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- To have a limit it is enough to have it along the sequences in a set of the filter. -/
theorem tendsto_of_seq_mem {α β : Type*} {l : Filter α} [l.IsCountablyGenerated] {l' : Filter β}
    {f : α → β} {s : Set α} (hs : s ∈ l)
    (h : ∀ x : ℕ → α, (∀ n, x n ∈ s) → Tendsto x atTop l → Tendsto (fun n => f (x n)) atTop l') :
    Tendsto f l l' := by
  refine tendsto_of_seq_tendsto fun x hx => ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hx.eventually hs)
  exact (tendsto_add_atTop_iff_nat N).1 (h (fun n => x (n + N)) (fun n => hN _ (by omega))
    ((tendsto_add_atTop_iff_nat N).2 hx))

/-- The definition of the derivative along a sequence. -/
theorem tendsto_smul_of_hasFDerivAt {X G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {φ : X → G} {φ' : X →L[ℝ] G} {x : X}
    (h : HasFDerivAt φ φ' x) {p : ℕ → X} (hp : Tendsto p atTop (𝓝 x)) :
    Tendsto (fun n => ‖p n - x‖⁻¹ • (φ (p n) - φ x - φ' (p n - x))) atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.2 <| by
    simpa only [norm_smul, norm_inv, norm_norm, Function.comp_def] using
      (hasFDerivAt_iff_tendsto.1 h).comp hp

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [Fintype ι] in
/-- Combinations of smooth functions with bounded coefficients are bounded in every order. -/
theorem isBddSobolev_sum_smul (hU : IsOpen U) {l : κ → E → F} (hl : ∀ j, ContDiffOn ℝ ∞ (l j) U)
    {t : ℕ → κ → ℝ} {C : ℝ} (ht : ∀ n j, |t n j| ≤ C) (k : ℕ) :
    IsBddSobolev μ b U k fun n x => ∑ j, t n j • l j x := by
  have hs : ∀ (l : κ → E → F), (∀ j, ContDiffOn ℝ ∞ (l j) U) → ∀ n,
      ContDiffOn ℝ ∞ (fun x => ∑ j, t n j • l j x) U := fun l hl n =>
    ContDiffOn.sum fun j _ => contDiffOn_const.smul (hl j)
  have h0 : ∀ (l : κ → E → F), (∀ j, ContDiffOn ℝ ∞ (l j) U) →
      IsBddSobolev μ b U 0 fun n x => ∑ j, t n j • l j x := fun l hl => by
    refine ⟨hs l hl, isLocBdd_of_bound (fun n => (hs l hl n).continuousOn) fun K hK hKU => ?_⟩
    choose D hD using fun j => hK.exists_bound_of_continuousOn ((hl j).continuousOn.mono hKU)
    refine ⟨∑ j, C * D j, fun n x hx => (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)⟩
    rw [norm_smul]
    exact mul_le_mul (ht n j) (hD j x hx) (norm_nonneg _) ((abs_nonneg _).trans (ht n j))
  induction k generalizing l with
  | zero => exact h0 l hl
  | succ k ih =>
    refine ⟨h0 l hl, fun i => ?_⟩
    refine (ih (l := fun j x => fderiv ℝ (l j) x (b i))
      fun j => contDiffOn_fderiv_apply hU (hl j) _).congr hU fun n x hx => ?_
    have hd := fun j => ((hl j).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    have h1 := HasFDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      (hd j).hasFDerivAt.fun_const_smul (t n j)
    rw [h1.fderiv]
    simp

/-- A locally bounded family of smooth solutions on `U` with parameters in `Ω`, where `f` is the
same family with values in `L²`. -/
structure IsSolutionFamily (μ : Measure E) (b : Basis ι ℝ E) (a : ι → E → F →L[ℝ] F) (U : Set E)
    (c₀ : E → F) (c₁ : E → F →L[ℝ] F) (c₂ : E → F →L[ℝ] F →L[ℝ] F) (Ω : Set Z)
    (f : Z → Lp F 2 (μ.restrict U)) (u : Z → E → F) : Prop where
  isSolution : ∀ z ∈ Ω, IsQuadraticSolution b a U c₀ c₁ c₂ (u z)
  ae_eq : ∀ z ∈ Ω, f z =ᵐ[μ.restrict U] u z
  bounded : ∀ y : ℕ → Z, (∀ n, y n ∈ Ω) → ∀ z ∈ Ω, Tendsto y atTop (𝓝 z) →
    ∀ K, IsCompact K → K ⊆ U → ∃ C, ∀ᶠ n in atTop, ∀ x ∈ K, ‖u (y n) x‖ ≤ C

namespace IsSolutionFamily

variable {Ω : Set Z} {f : Z → Lp F 2 (μ.restrict U)} {u : Z → E → F}

omit [NormedSpace ℝ Z] in
theorem isBddSobolev (hu : IsSolutionFamily μ b a U c₀ c₁ c₂ Ω f u)
    (h : IsQuadraticSystem b a g U c₀ c₁ c₂) (hE : finrank ℝ E = 4) {y : ℕ → Z}
    (hy : ∀ n, y n ∈ Ω) {z : Z} (hz : z ∈ Ω) (hyz : Tendsto y atTop (𝓝 z)) (k : ℕ) :
    IsBddSobolev μ b U k fun n => u (y n) :=
  h.isBddSobolev hE (fun n => hu.isSolution _ (hy n)) (hu.bounded y hy z hz hyz) k

omit [NormedSpace ℝ Z] in
/-- **Differences to first order.** -/
theorem tendsto_sub (hu : IsSolutionFamily μ b a U c₀ c₁ c₂ Ω f u)
    (h : IsQuadraticSystem b a g U c₀ c₁ c₂) (hE : finrank ℝ E = 4) {y : ℕ → Z}
    (hy : ∀ n, y n ∈ Ω) {z : Z} (hz : z ∈ Ω) (hyz : Tendsto y atTop (𝓝 z)) {l : κ → E → F}
    (hl : ∀ j, IsLinearisedSolution b a U c₁ c₂ (u z) (l j)) {L : κ → Lp F 2 (μ.restrict U)}
    (hL : ∀ j, L j =ᵐ[μ.restrict U] l j) {s : ℕ → ℝ} {t : ℕ → κ → ℝ} {C : ℝ}
    (ht : ∀ n j, |t n j| ≤ C)
    (hst : Tendsto (fun n => s n • (f (y n) - f z) - ∑ j, t n j • L j) atTop (𝓝 0))
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) {x : ℕ → E} (hx : ∀ n, x n ∈ K) (k : ℕ) :
    Tendsto (fun n => s n • (iteratedFDeriv ℝ k (u (y n)) (x n) - iteratedFDeriv ℝ k (u z) (x n)) -
      ∑ j, t n j • iteratedFDeriv ℝ k (l j) (x n)) atTop (𝓝 0) := by
  have h1 := h.tendsto_iteratedFDeriv_sub (μ := μ) hE (fun n => hu.isSolution _ (hy n))
    (hu.isSolution z hz) (hu.isBddSobolev h hE hy hz hyz) (s := s)
    (isBddSobolev_sum_smul h.isOpen (fun j => (hl j).contDiffOn) ht)
    (fun n => IsLinearisedSolution.sum_smul h.isOpen hl (t n)) (fun K hK hKU => ?_) hK hKU hx k
  · refine h1.congr fun n => ?_
    have hd : ∀ j, ContDiffAt ℝ k (l j) (x n) := fun j =>
      ((hl j).contDiffOn.contDiffAt (h.isOpen.mem_nhds (hKU (hx n)))).of_le
        (by exact_mod_cast le_top)
    rw [iteratedFDeriv_fun_sum_apply (f := fun j x => t n j • l j x)
      fun j _ => contDiffAt_const.smul (hd j)]
    simp only [iteratedFDeriv_const_smul_apply' (hd _)]
  · refine squeeze_zero (fun n => integral_nonneg fun x => sq_nonneg _)
      (fun n => setIntegral_norm_sq_le _ ?_ hKU) (by simpa using hst.norm.pow 2)
    have h2 : (∑ j, t n j • L j : Lp F 2 (μ.restrict U)) =ᵐ[μ.restrict U]
        fun x => ∑ j, t n j • l j x := by
      have h3 := ae_all_iff.2 fun j => Lp.coeFn_smul (t n j) (L j)
      filter_upwards [Lp.coeFn_finsetSum Finset.univ fun j => t n j • L j, h3,
        ae_all_iff.2 hL] with x h4 h5 h6
      rw [h4]
      simp [h5, h6]
    filter_upwards [Lp.coeFn_sub (s n • (f (y n) - f z)) (∑ j, t n j • L j),
      Lp.coeFn_smul (s n) (f (y n) - f z), Lp.coeFn_sub (f (y n)) (f z), h2, hu.ae_eq _ (hy n),
      hu.ae_eq _ hz] with x h3 h4 h5 h6 h7 h8
    rw [h3, Pi.sub_apply, h4, Pi.smul_apply, h5, Pi.sub_apply, h6, h7, h8]

/-- The derivatives of the family in `L²` are smooth and solve the linearised equation. -/
theorem exists_linearised (hu : IsSolutionFamily μ b a U c₀ c₁ c₂ Ω f u)
    (h : IsQuadraticSystem b a g U c₀ c₁ c₂) (hE : finrank ℝ E = 4) (hUc : Convex ℝ U)
    (hΩ : IsOpen Ω) {z : Z} (hz : z ∈ Ω) (hf : DifferentiableAt ℝ f z) (v : Z) :
    ∃ l : E → F, IsLinearisedSolution b a U c₁ c₂ (u z) l ∧ fderiv ℝ f z v =ᵐ[μ.restrict U] l := by
  have hs : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hy : Tendsto (fun n : ℕ => z + ((n : ℝ) + 1)⁻¹ • v) atTop (𝓝 z) := by
    simpa using (hs.smul_const v).const_add z
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hy.eventually (hΩ.mem_nhds hz))
  have hs0 : ∀ n : ℕ, ((n : ℝ) + 1) ≠ 0 := fun n => by positivity
  refine h.exists_linearised (μ := μ) hE hUc (u := fun n => u (z + (((n + N : ℕ) : ℝ) + 1)⁻¹ • v))
    (fun n => hu.isSolution _ (hN _ (by omega))) (hu.isSolution z hz)
    (hu.isBddSobolev h hE (fun n => hN _ (by omega)) hz
      (hy.comp (tendsto_add_atTop_nat N))) (s := fun n => ((n + N : ℕ) : ℝ) + 1)
    (hs.comp (tendsto_add_atTop_nat N)) (fun n => hs0 _)
    (q := fun n => (((n + N : ℕ) : ℝ) + 1) • (f (z + (((n + N : ℕ) : ℝ) + 1)⁻¹ • v) - f z))
    ?_ fun n => ?_
  · have h1 := (hf.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero.comp
      (tendsto_nhdsWithin_iff.2 ⟨hs, Eventually.of_forall fun n => inv_ne_zero (hs0 n)⟩)
    simpa only [Function.comp_def, inv_inv] using h1.comp (tendsto_add_atTop_nat N)
  · filter_upwards [Lp.coeFn_smul (((n + N : ℕ) : ℝ) + 1)
      (f (z + (((n + N : ℕ) : ℝ) + 1)⁻¹ • v) - f z),
      Lp.coeFn_sub (f (z + (((n + N : ℕ) : ℝ) + 1)⁻¹ • v)) (f z),
      hu.ae_eq _ (hN (n + N) (by omega)), hu.ae_eq _ hz] with x h1 h2 h3 h4
    rw [h1, Pi.smul_apply, h2, Pi.sub_apply, h3, h4]

/-- **The family of the derivatives** in one direction, together with the solutions. -/
theorem tangent (hu : IsSolutionFamily μ b a U c₀ c₁ c₂ Ω f u)
    (h : IsQuadraticSystem b a g U c₀ c₁ c₂) (hE : finrank ℝ E = 4) {v : Z}
    (hf : ContinuousOn (fun z => fderiv ℝ f z v) Ω) {l : Z → E → F}
    (hl : ∀ z ∈ Ω, IsLinearisedSolution b a U c₁ c₂ (u z) (l z))
    (hL : ∀ z ∈ Ω, fderiv ℝ f z v =ᵐ[μ.restrict U] l z) :
    IsSolutionFamily μ b (fun i x => pairMap (a i x) 0 (a i x)) U (fun x => pairInl F (c₀ x))
      (fun x => pairMap (c₁ x) 0 (c₁ x)) (fun x => pairTwo (c₂ x)) Ω
      (fun z => (pairInl F).compLp (f z) + (pairInr F).compLp (fderiv ℝ f z v))
      fun z x => WithLp.toLp 2 (u z x, l z x) where
  isSolution z hz := (hu.isSolution z hz).tangent h.isOpen (hl z hz)
  ae_eq z hz := by
    filter_upwards [Lp.coeFn_add ((pairInl F).compLp (f z)) ((pairInr F).compLp (fderiv ℝ f z v)),
      (pairInl F).coeFn_compLp (f z), (pairInr F).coeFn_compLp (fderiv ℝ f z v), hu.ae_eq z hz,
      hL z hz] with x h1 h2 h3 h4 h5
    rw [h1, Pi.add_apply, h2, h3, h4, h5, pairInl_apply, pairInr_apply, ← WithLp.toLp_add]
    simp
  bounded y hy z hz hyz K hK hKU := by
    have hb := hu.isBddSobolev h hE hy hz hyz
    have hl0 : IsBddSobolev μ b U 0 fun n => l (y n) := by
      refine ⟨fun n => (hl _ (hy n)).contDiffOn, fun n => (hl _ (hy n)).contDiffOn.continuousOn,
        fun K hK hKU => ?_⟩
      obtain ⟨C, hC⟩ := (((hf z hz).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨hyz, Eventually.of_forall hy⟩)).norm.pow 2).bddAbove_range
      exact ⟨C, fun n => (setIntegral_norm_sq_le _ (hL _ (hy n)) hKU).trans (hC ⟨n, rfl⟩)⟩
    have hlk : ∀ k, IsBddSobolev μ b U k fun n => l (y n) :=
      isBddSobolev_of_linear h.toIsDiracSystemOn hE (v := fun n x => u (y n) x + u (y n) x)
        (R := fun _ _ => 0) (fun k => (hb k).add h.isOpen (hb k))
        (fun k => isBddSobolev_const h.isOpen k contDiffOn_const) hl0 h.contDiffOn_one
        h.contDiffOn_polar fun n x hx => by
          rw [(hl _ (hy n)).eq x hx, ← two_smul ℝ (u (y n) x), map_smul, _root_.smul_apply,
            two_smul_polar, zero_add, add_assoc]
    obtain ⟨C, hC⟩ := exists_norm_iteratedFDeriv_le h.isOpen hb hK hKU 0
    obtain ⟨D, hD⟩ := exists_norm_iteratedFDeriv_le h.isOpen hlk hK hKU 0
    refine ⟨C + D, Eventually.of_forall fun n x hx => ?_⟩
    have h1 : WithLp.toLp 2 (u (y n) x, l (y n) x) =
        WithLp.toLp 2 (u (y n) x, 0) + WithLp.toLp 2 (0, l (y n) x) := by
      rw [← WithLp.toLp_add]
      simp
    rw [h1]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [WithLp.norm_toLp_fst]
      exact norm_iteratedFDeriv_zero.symm.trans_le (hC n x hx)
    · rw [WithLp.norm_toLp_snd]
      exact norm_iteratedFDeriv_zero.symm.trans_le (hD n x hx)

omit [NormedSpace ℝ Z] in
/-- The solutions and their derivatives are continuous in the parameter and the point. -/
theorem continuousOn_iteratedFDeriv (hu : IsSolutionFamily μ b a U c₀ c₁ c₂ Ω f u)
    (h : IsQuadraticSystem b a g U c₀ c₁ c₂) (hE : finrank ℝ E = 4) (hΩ : IsOpen Ω)
    (hf : ContinuousOn f Ω) (k : ℕ) :
    ContinuousOn (fun p : Z × E => iteratedFDeriv ℝ k (u p.1) p.2) (Ω ×ˢ U) := by
  rintro ⟨z, x⟩ ⟨hz, hx⟩
  refine ContinuousAt.continuousWithinAt ?_
  obtain ⟨K, hKx, hKU, hK⟩ := local_compact_nhds (h.isOpen.mem_nhds hx)
  refine tendsto_of_seq_mem (prod_mem_nhds (hΩ.mem_nhds hz) hKx) fun p hp hpl => ?_
  have hpz : Tendsto (fun n => (p n).1) atTop (𝓝 z) := (continuous_fst.tendsto _).comp hpl
  have hpx : Tendsto (fun n => (p n).2) atTop (𝓝 x) := (continuous_snd.tendsto _).comp hpl
  have h1 := hu.tendsto_sub h hE (fun n => (hp n).1) hz hpz (κ := Fin 0) (l := fun _ _ => 0)
    (L := fun _ => 0) (fun j => j.elim0) (fun j => j.elim0) (s := fun _ => 1) (t := fun _ _ => 0)
    (C := 0) (fun _ j => j.elim0) (by
      simpa using (((hf.continuousAt (hΩ.mem_nhds hz)).tendsto.comp hpz).sub_const (f z)))
    hK hKU (fun n => (hp n).2) k
  have h2 : Tendsto (fun n => iteratedFDeriv ℝ k (u z) (p n).2) atTop
      (𝓝 (iteratedFDeriv ℝ k (u z) x)) :=
    (((hu.isSolution z hz).contDiffOn.contDiffAt (h.isOpen.mem_nhds hx)).continuousAt_iteratedFDeriv
      (by exact_mod_cast le_top)).tendsto.comp hpx
  simpa using h1.add h2

variable [FiniteDimensional ℝ Z]

/-- The derivative of the solutions and their derivatives in the parameter and the point. -/
theorem hasFDerivAt_iteratedFDeriv (hu : IsSolutionFamily μ b a U c₀ c₁ c₂ Ω f u)
    (h : IsQuadraticSystem b a g U c₀ c₁ c₂) (hE : finrank ℝ E = 4) (hΩ : IsOpen Ω) {z : Z}
    (hz : z ∈ Ω) {x : E} (hx : x ∈ U) (hf : DifferentiableAt ℝ f z) (β : Basis κ ℝ Z)
    {l : κ → E → F} (hl : ∀ j, IsLinearisedSolution b a U c₁ c₂ (u z) (l j))
    (hL : ∀ j, fderiv ℝ f z (β j) =ᵐ[μ.restrict U] l j) (k : ℕ) :
    HasFDerivAt (fun p : Z × E => iteratedFDeriv ℝ k (u p.1) p.2)
      ((∑ j, (LinearMap.toContinuousLinearMap (β.coord j)).smulRight
          (iteratedFDeriv ℝ k (l j) x)) ∘L ContinuousLinearMap.fst ℝ Z E +
        (fderiv ℝ (iteratedFDeriv ℝ k (u z)) x) ∘L ContinuousLinearMap.snd ℝ Z E) (z, x) := by
  obtain ⟨K, hKx, hKU, hK⟩ := local_compact_nhds (h.isOpen.mem_nhds hx)
  refine hasFDerivAt_iff_tendsto.2 (tendsto_of_seq_mem (prod_mem_nhds (hΩ.mem_nhds hz) hKx)
    fun p hp hpl => ?_)
  have hpz : Tendsto (fun n => (p n).1) atTop (𝓝 z) := (continuous_fst.tendsto _).comp hpl
  have hpx : Tendsto (fun n => (p n).2) atTop (𝓝 x) := (continuous_snd.tendsto _).comp hpl
  set s : ℕ → ℝ := fun n => ‖p n - (z, x)‖⁻¹ with hs
  set t : ℕ → κ → ℝ := fun n j => s n * β.coord j ((p n).1 - z) with ht
  have hs0 : ∀ n, 0 ≤ s n := fun n => by positivity
  have htb : ∀ n j, |t n j| ≤ ∑ i, ‖LinearMap.toContinuousLinearMap (β.coord i)‖ := fun n j => by
    refine le_trans ?_ (Finset.single_le_sum (f := fun i =>
      ‖LinearMap.toContinuousLinearMap (β.coord i)‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ j))
    have h1 : |β.coord j ((p n).1 - z)| ≤
        ‖LinearMap.toContinuousLinearMap (β.coord j)‖ * ‖p n - (z, x)‖ :=
      ((LinearMap.toContinuousLinearMap (β.coord j)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (norm_fst_le (p n - (z, x))) (norm_nonneg _))
    rw [ht, abs_mul, abs_of_nonneg (hs0 n)]
    refine (mul_le_mul_of_nonneg_left h1 (hs0 n)).trans ?_
    rcases eq_or_ne ‖p n - (z, x)‖ 0 with h2 | h2
    · simp [hs, h2]
    · rw [hs, mul_comm, mul_assoc, mul_inv_cancel₀ h2, mul_one]
  have hsum : ∀ (w : Z) {G : Type _} [AddCommGroup G] [Module ℝ G] (r : Z →ₗ[ℝ] G),
      ∑ j, β.coord j w • r (β j) = r w := fun w _ _ _ r => by
    conv_rhs => rw [← β.sum_repr w, map_sum]
    simp
  have h1 := hu.tendsto_sub h hE (fun n => (hp n).1) hz hpz hl hL (s := s) htb ?_ hK hKU
    (fun n => (hp n).2) k
  · have h2 : Tendsto (fun n => ∑ j, t n j • (iteratedFDeriv ℝ k (l j) (p n).2 -
        iteratedFDeriv ℝ k (l j) x)) atTop (𝓝 0) := by
      rw [← Finset.sum_const_zero (s := (Finset.univ : Finset κ))]
      refine tendsto_finsetSum _ fun j _ => ?_
      have h3 : Tendsto (fun n => iteratedFDeriv ℝ k (l j) (p n).2 - iteratedFDeriv ℝ k (l j) x)
          atTop (𝓝 0) := by
        refine tendsto_sub_nhds_zero_iff.2 (Tendsto.comp (ContinuousAt.tendsto ?_) hpx)
        exact ((hl j).contDiffOn.contDiffAt (h.isOpen.mem_nhds hx)).continuousAt_iteratedFDeriv
          (by exact_mod_cast le_top)
      have h4 := h3.norm.const_mul (∑ i, ‖LinearMap.toContinuousLinearMap (β.coord i)‖)
      rw [norm_zero, mul_zero] at h4
      refine squeeze_zero_norm (fun n => ?_) h4
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (htb n j) (norm_nonneg _)
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ k (u z)) x :=
      ContDiffAt.differentiableAt_iteratedFDeriv
        ((hu.isSolution z hz).contDiffOn.contDiffAt (h.isOpen.mem_nhds hx))
        (by exact_mod_cast WithTop.coe_lt_top _)
    have h4 := tendsto_smul_of_hasFDerivAt (φ := fun q : Z × E => iteratedFDeriv ℝ k (u z) q.2)
      (hd.hasFDerivAt.comp (z, x) hasFDerivAt_snd) hpl
    have h5 := ((h1.add h2).add h4).norm
    simp only [add_zero, norm_zero] at h5
    refine h5.congr fun n => ?_
    refine Eq.trans (congrArg norm ?_)
      ((norm_smul (s n) _).trans (congrArg (· * _) (Real.norm_of_nonneg (hs0 n))))
    simp only [ht, hs, smul_sub, Finset.sum_sub_distrib, _root_.add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      Prod.fst_sub, Prod.snd_sub, _root_.sum_apply, ContinuousLinearMap.smulRight_apply,
      LinearMap.coe_toContinuousLinearMap', smul_add, Finset.smul_sum, smul_smul]
    abel
  · refine (tendsto_smul_of_hasFDerivAt (φ := fun q : Z × E => f q.1)
      (hf.hasFDerivAt.comp (z, x) hasFDerivAt_fst) hpl).congr fun n => ?_
    have h2 := hsum ((p n).1 - z) (fderiv ℝ f z : Z →ₗ[ℝ] Lp F 2 (μ.restrict U))
    simp only [ContinuousLinearMap.coe_coe] at h2
    rw [smul_sub, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', Prod.fst_sub, ← h2,
      Finset.smul_sum]
    simp only [ht, hs, smul_smul]

/-- **The regularity of families.**  If a family of solutions is of class `C^n` as a function of the
parameter with values in `L²`, then the solutions and all their derivatives are of class `C^n` in
the parameter and the point. -/
theorem contDiffOn_iteratedFDeriv (n : ℕ) (hu : IsSolutionFamily μ b a U c₀ c₁ c₂ Ω f u)
    (h : IsQuadraticSystem b a g U c₀ c₁ c₂) (hE : finrank ℝ E = 4) (hUc : Convex ℝ U)
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ n f Ω) (k : ℕ) :
    ContDiffOn ℝ n (fun p : Z × E => iteratedFDeriv ℝ k (u p.1) p.2) (Ω ×ˢ U) := by
  induction n generalizing F k with
  | zero =>
    exact contDiffOn_zero.2 (hu.continuousOn_iteratedFDeriv h hE hΩ hf.continuousOn k)
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one] at hf ⊢
    have hf' := (contDiffOn_succ_iff_fderiv_of_isOpen hΩ).1 hf
    have hfd : ∀ z ∈ Ω, DifferentiableAt ℝ f z := fun z hz =>
      hf'.1.differentiableAt (hΩ.mem_nhds hz)
    have hfv : ∀ v, ContDiffOn ℝ n (fun z => fderiv ℝ f z v) Ω := fun v =>
      hf'.2.2.clm_apply contDiffOn_const
    let β := finBasis ℝ Z
    have hex : ∀ j, ∀ z ∈ Ω, ∃ l : E → F, IsLinearisedSolution b a U c₁ c₂ (u z) l ∧
        fderiv ℝ f z (β j) =ᵐ[μ.restrict U] l := fun j z hz =>
      hu.exists_linearised h hE hUc hΩ hz (hfd z hz) (β j)
    choose! l hl hL using hex
    have hlk : ∀ j, ContDiffOn ℝ n (fun p : Z × E => iteratedFDeriv ℝ k (l j p.1) p.2) (Ω ×ˢ U) :=
      fun j => by
      have h1 := ih (hu.tangent h hE (hfv (β j)).continuousOn (hl j) (hL j)) h.tangent
        (((pairInl F).compLpL 2 (μ.restrict U)).contDiff.comp_contDiffOn (hf.of_le (by simp)) |>.add
          (((pairInr F).compLpL 2 (μ.restrict U)).contDiff.comp_contDiffOn (hfv (β j)))) k
      refine ((ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin k => E)
        (WithLp 2 (F × F)) F (WithLp.sndL 2 ℝ F F)).contDiff.comp_contDiffOn h1).congr
          fun p hp => ?_
      exact (WithLp.sndL 2 ℝ F F).iteratedFDeriv_comp_left
        (((hu.isSolution p.1 hp.1).tangent h.isOpen (hl j p.1 hp.1)).contDiffOn.contDiffAt
          (h.isOpen.mem_nhds hp.2)) (by exact_mod_cast le_top)
    refine (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn
      (hΩ.prod h.isOpen).uniqueDiffOn).2 ⟨by simp, fun p =>
      (∑ j, (LinearMap.toContinuousLinearMap (β.coord j)).smulRight
        (iteratedFDeriv ℝ k (l j p.1) p.2)) ∘L ContinuousLinearMap.fst ℝ Z E +
        (fderiv ℝ (iteratedFDeriv ℝ k (u p.1)) p.2) ∘L ContinuousLinearMap.snd ℝ Z E, ?_,
        fun p hp => ?_⟩
    · refine ContDiffOn.add (ContDiffOn.clm_comp (ContDiffOn.sum fun j _ => ?_) contDiffOn_const)
        (ContDiffOn.clm_comp ?_ contDiffOn_const)
      · exact ContDiffOn.continuousLinearMap_comp (G := Z →L[ℝ] E [×k]→L[ℝ] F)
          (ContinuousLinearMap.smulRightL ℝ Z _ (LinearMap.toContinuousLinearMap (β.coord j)))
          (hlk j)
      · exact ContDiffOn.continuousLinearMap_comp (G := E →L[ℝ] E [×k]→L[ℝ] F)
          (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) F)
          (ih hu h (hf.of_le (by simp)) (k + 1))
    · exact (hu.hasFDerivAt_iteratedFDeriv h hE hΩ hp.1 hp.2 (hfd _ hp.1) β
        (fun j => hl j _ hp.1) (fun j => hL j _ hp.1) k).hasFDerivWithinAt

end IsSolutionFamily

end FurtherProofs.PropertyP.Interior
