/-
The dimension of the space of closed and coclosed one-forms of slow growth.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.CobordismDegree.AdjointForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.CobordismDegree.ClosedForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.CobordismDegree.FluxComplement
import Canon.Lemmas.FurtherProofs.InstantonKnot.CobordismDegree.FormEnergy
import Canon.Lemmas.FurtherProofs.InstantonKnot.CobordismDegree.FunctionEnergy
import Canon.Lemmas.FurtherProofs.InstantonKnot.CobordismDegree.LocallyConstant
import Canon.Lemmas.FurtherProofs.InstantonKnot.CobordismDegree.SlowSolutions

/-!
# Closed and coclosed one-forms of slow growth

On a four-manifold `M` with cylindrical ends the solutions of the equation `(d*, d⁺) a = 0` of slow
growth are closed and coclosed.  The solutions without flux through the slices of the ends represent
each class of the first cohomology once, and the fluxes of the solutions are the families of numbers
which are orthogonal to the locally constant functions.

## Main results

* `FurtherProofs.InstantonKnot.IsEndSystem.exists_forall_extDeriv_eq_zero`: solutions are closed
  and coclosed.
* `FurtherProofs.InstantonKnot.IsEndSystem.exists_sub_gradient_mem_slowForms`: solutions in the
  classes of bounded closed forms.
* `FurtherProofs.InstantonKnot.IsEndSystem.exists_finrank_slowForms`: the number of solutions.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Manifold MeasureTheory Module AlgebraicTopology
open FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.InstantonKnot

open MetricBundle

/-- A function is orthogonal to a finite dimensional space of square integrable functions up to a
member of this space. -/
private theorem exists_integral_inner_sub_eq_zero {X V : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (S : Submodule ℝ (X → V)) [FiniteDimensional ℝ S]
    (hS : ∀ a ∈ S, MemLp a 2 μ) (h0 : ∀ a ∈ S, a =ᵐ[μ] 0 → a = 0) {θ : X → V}
    (hθ : ∀ a ∈ S, Integrable (fun x => ⟪θ x, a x⟫) μ) :
    ∃ k ∈ S, ∀ a ∈ S, ∫ x, ⟪θ x - k x, a x⟫ ∂μ = 0 := by
  let j : S →ₗ[ℝ] Lp V 2 μ :=
    { toFun a := (hS a a.2).toLp a.1
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  let L : S →ₗ[ℝ] ℝ :=
    { toFun a := ∫ x, ⟪θ x, a.1 x⟫ ∂μ
      map_add' a b := by
        rw [← integral_add (hθ a a.2) (hθ b b.2)]
        exact congrArg (integral μ) (funext fun x => inner_add_right _ _ _)
      map_smul' c a := by
        rw [← integral_smul]
        exact congrArg (integral μ) (funext fun x => real_inner_smul_right _ _ _) }
  have hj (a b : S) : (fun x => ⟪j a x, j b x⟫) =ᵐ[μ] fun x => ⟪a.1 x, b.1 x⟫ := by
    filter_upwards [(hS a a.2).coeFn_toLp, (hS b b.2).coeFn_toLp] with x h1 h2
    exact congrArg₂ _ h1 h2
  let B : S →ₗ[ℝ] Dual ℝ S := (innerₛₗ ℝ).compl₁₂ j j
  have hB : Function.Injective B := (injective_iff_map_eq_zero B).2 fun a ha => Subtype.ext <|
    h0 a a.2 ((hS a a.2).coeFn_toLp.symm.trans
      (Lp.eq_zero_iff_ae_eq_zero.1 (inner_self_eq_zero (𝕜 := ℝ).1 (LinearMap.congr_fun ha a))))
  obtain ⟨k, hk⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).1 hB L
  refine ⟨k, k.2, fun a ha => ?_⟩
  simp only [inner_sub_left]
  rw [integral_sub (hθ a ha) ((L2.integrable_inner (j k) (j ⟨a, ha⟩)).congr (hj k ⟨a, ha⟩)),
    ← integral_congr_ae (hj k ⟨a, ha⟩), sub_eq_zero]
  exact (LinearMap.congr_fun hk ⟨a, ha⟩).symm

/-- The count of dimensions. -/
private theorem finrank_add_eq {K Z κ : Type*} [Fintype κ] [AddCommGroup K] [Module ℝ K]
    [FiniteDimensional ℝ K] [AddCommGroup Z] [Module ℝ Z] {f : K →ₗ[ℝ] EuclideanSpace ℝ κ}
    {g : Z →ₗ[ℝ] EuclideanSpace ℝ κ} (hg : Function.Injective g)
    (h : (LinearMap.range f)ᗮ = LinearMap.range g) {m : ℕ} {p : (Fin m → ℝ) →ₗ[ℝ] K}
    (hp : Function.Injective p) (hfp : LinearMap.ker f = LinearMap.range p) :
    finrank ℝ K + finrank ℝ Z = m + Fintype.card κ := by
  have h1 := f.finrank_range_add_finrank_ker
  have h2 := (LinearMap.range f).finrank_add_finrank_orthogonal
  rw [h, LinearMap.finrank_range_of_inj hg, finrank_euclideanSpace] at h2
  rw [hfp, LinearMap.finrank_range_of_inj hp, finrank_fin_fun] at h1
  omega

section Slow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}

/-- A form which is closed and coclosed solves the equation `(d*, d⁺) a = 0`. -/
private theorem sum_valueSymbol_eq_zero {a : M → PiLp 2 fun _ : Fin 4 => ℝ} {x : M}
    (h0 : (trivial T ℝ).divergence a x = 0) (h1 : ∀ i j, (trivial T ℝ).extDeriv a i j x = 0) :
    ∑ k, valueSymbol ℝ k ((trivial T ℝ).forms.deriv k a x) = 0 := by
  refine PiLp.ext fun j => Fin.cases ?_ (fun i => ?_) j
  · rw [sum_valueSymbol_deriv_zero, h0]
    rfl
  · rw [sum_valueSymbol_deriv_succ, h1, h1, add_zero]
    rfl

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Finite κ] {τ : M → ℝ}
  {Φ : κ → T.End J}

/-- **Solutions of slow growth** are closed and coclosed. -/
theorem IsEndSystem.exists_forall_extDeriv_eq_zero (h : IsEndSystem τ Φ) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ → ∀ a ∈ slowForms T τ δ,
      (∀ x, (trivial T ℝ).divergence a x = 0) ∧ ∀ i j x, (trivial T ℝ).extDeriv a i j x = 0 := by
  obtain ⟨δ₀, hδ₀, h1⟩ := h.exists_integral_square_nonneg le_rfl
  refine ⟨δ₀, hδ₀, fun δ hδ hδ' a ha => ?_⟩
  obtain ⟨hs, hd, -⟩ := mem_slowForms_iff.1 ha
  have h2 (x) (i : Fin 3) : (trivial T ℝ).extDeriv a (i + 1).succ (i + 2).succ x =
      -(trivial T ℝ).extDeriv a 0 i.succ x := by
    rw [eq_neg_iff_add_eq_zero, add_comm, ← sum_valueSymbol_deriv_succ, hd]
    rfl
  have h3 := (h1 δ hδ.le hδ' (-1) (by norm_num) 0
    (fun x => ⟨_, isSmooth_gradient (isSmooth_trivial.2 (contMDiff_const (c := 0))),
      .of_forall fun y i j => extDeriv_gradient_trivial contMDiffAt_const i j⟩)
    (fun _ _ => rfl) a hs (fun x i => by simp [h2]) fun i => ?_).2 (by simp)
  · have h4 (x) (i : Fin 3) : (trivial T ℝ).extDeriv a (i + 1).succ (i + 2).succ x = 0 := by
      rw [h2, h3]
      exact neg_zero
    have h5 {i j x} (h : (trivial T ℝ).extDeriv a i j x = 0) :
        (trivial T ℝ).extDeriv a j i x = 0 := by
      rw [← neg_eq_zero, ← h]
      exact neg_sub _ _
    refine ⟨fun x => by rw [← sum_valueSymbol_deriv_zero, hd]; rfl, fun i j x => ?_⟩
    refine Fin.cases (Fin.cases (sub_self _) (h3 x) j)
      (fun i => Fin.cases (h5 (h3 x i)) (fun j => ?_) j) i
    fin_cases i <;> fin_cases j
    exacts [sub_self _, h4 x 2, h5 (h4 x 1), h5 (h4 x 2), sub_self _, h4 x 0, h4 x 1, h5 (h4 x 0),
      sub_self _]
  · have h6 := h.memLp_gradient_of_mem_slowForms ha
    refine (((h6.eval_piLp 0).eval_piLp i.succ).sub
      ((h6.eval_piLp i.succ).eval_piLp 0)).ae_eq (ae_of_all _ fun x => ?_)
    simp [MetricBundle.extDeriv, mul_sub]

/-- **A bounded closed one-form** is, up to the gradient of a function, a solution of slow growth
without flux. -/
theorem IsEndSystem.exists_sub_gradient_mem_slowForms (h : IsEndSystem τ Φ)
    (hE : finrank ℝ E = 4) : ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ → ∀ θ, (trivial T ℝ).forms.IsSmooth θ →
      (∀ i j x, (trivial T ℝ).extDeriv θ i j x = 0) → (∃ C, ∀ x, ‖θ x‖ ≤ C) →
      ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧
        (fun x => θ x - (trivial T ℝ).gradient f x) ∈ slowForms T τ δ ∧
        ∀ k t, 0 < (Φ k).sign * t → ∫ y, (θ ((Φ k).map (t, y)) -
          (trivial T ℝ).gradient f ((Φ k).map (t, y))) 0 ∂(Φ k).frame.volume = 0 := by
  obtain ⟨δ₀, hδ₀, h1⟩ := h.exists_hasAlternative hE
  refine ⟨δ₀, hδ₀, fun δ hδ hδ' θ hθ hd ⟨C, hC⟩ => ?_⟩
  obtain ⟨h2, -, -, h3⟩ := (h1 (-δ) (neg_ne_zero.2 hδ.ne') (by rwa [abs_neg, abs_of_pos hδ])).1
  rw [neg_neg] at h3
  have hφ (x : M) : 0 ≤ δ * (lateTime (τ x - 1) + 1) :=
    mul_nonneg hδ.le (neg_le_iff_add_nonneg.1 ((lateTime_of_nonpos (min_le_right _ 0)).ge.trans
      (monotone_lateTime (min_le_left _ 0))))
  have hφ0 (δ x) : ‖decay τ δ x‖ = decay τ δ x := Real.norm_of_nonneg (Real.exp_nonneg _)
  have hφ1 (x : M) : decay τ δ x ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hφ x])
  have hφ2 (x : M) : 1 ≤ decay τ (-δ) x := Real.one_le_exp (by linarith [hφ x])
  have hφL := h.memLp_decay hδ
  have hS (a) (ha : a ∈ slowForms T τ (-δ)) : MemLp a 2 T.volume := by
    refine (mem_slowForms_iff.1 ha).2.2.of_le
      (mem_slowForms_iff.1 ha).1.stronglyMeasurable.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [norm_smul, hφ0]
    exact le_mul_of_one_le_left (norm_nonneg _) (hφ2 x)
  have hθL : MemLp (fun x => decay τ δ x • θ x) 2 T.volume := by
    refine hφL.of_le_mul (c := C)
      (hφL.1.smul hθ.stronglyMeasurable.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)
  obtain ⟨k₀, hk₀S, hk₀'⟩ := exists_integral_inner_sub_eq_zero (slowForms T τ (-δ)) hS
    (fun a ha h0 => funext fun x => eqOn_of_ae_eq isOpen_univ
      (fun x _ => (mem_slowForms_iff.1 ha).1.isSmoothAt x)
      (fun x _ => isSmooth_zero.isSmoothAt x) (h0.mono fun x hx _ => hx) (mem_univ x))
    (θ := θ) fun a ha => by
      have h4 := (mem_slowForms_iff.1 ha).2.2
      refine (L2.integrable_inner (𝕜 := ℝ) hθL.toLp h4.toLp).congr ?_
      filter_upwards [hθL.coeFn_toLp, h4.coeFn_toLp] with x h5 h6
      rw [h5, h6, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, decay, decay,
        ← Real.exp_add, ← add_mul, add_neg_cancel, zero_mul, Real.exp_zero, one_mul]
  obtain ⟨hk₀, hk₀s, -⟩ := mem_slowForms_iff.1 hk₀S
  have hk₀L : MemLp (fun x => decay τ δ x • k₀ x) 2 T.volume := by
    refine (hS k₀ hk₀S).of_le (hφL.1.smul hk₀.stronglyMeasurable.aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    rw [norm_smul, hφ0]
    exact mul_le_of_le_one_left (norm_nonneg _) (hφ1 x)
  obtain ⟨b, hb, hbw, -, hbg⟩ := h3 (fun x => θ x - k₀ x) (hθ.sub hk₀)
    ((hθL.sub hk₀L).ae_eq (ae_of_all _ fun x => (smul_sub _ _ _).symm)) hk₀'
  have hf : (trivial T ℝ).IsSmooth fun x => b x 0 :=
    (trivial T ℝ).isParallel_values_proj.isSmooth hb
  have hg := isSmooth_gradient hf
  have hgL : MemLp (fun x => decay τ δ x • (trivial T ℝ).gradient (fun x => b x 0) x) 2
      T.volume := MemLp.of_eval_piLp fun i => ((hbg.eval_piLp i).eval_piLp 0).ae_eq
    (ae_of_all _ fun x => congrArg (_ * ·)
      ((trivial T ℝ).isParallel_values_proj.deriv (hb.isDiffAt x) i).symm)
  have hsub {u v : M → PiLp 2 fun _ : Fin 4 => ℝ} (hu : (trivial T ℝ).forms.IsSmooth u)
      (hv : (trivial T ℝ).forms.IsSmooth v) (x : M) :
      (trivial T ℝ).divergence (fun x => u x - v x) x =
        (trivial T ℝ).divergence u x - (trivial T ℝ).divergence v x := by
    simp only [divergence, deriv_sub (hu.isDiffAt x) (hv.isDiffAt x), PiLp.sub_apply,
      Finset.sum_sub_distrib]
  have hk₀d (x : M) : (trivial T ℝ).divergence k₀ x = 0 := by
    rw [← sum_valueSymbol_deriv_zero, hk₀s]
    rfl
  refine ⟨fun x => b x 0, isSmooth_trivial.1 hf, mem_slowForms_iff.2 ⟨hθ.sub hg, fun x =>
    sum_valueSymbol_eq_zero ?_ fun i j => ?_, ?_⟩, fun k t ht => ?_⟩
  · have h4 := congrFun (divergence_eq_of_sum_adjoint hb hbw (hθ.sub hk₀)) x
    rw [hsub hθ hk₀, hk₀d, sub_zero] at h4
    rw [hsub hθ hg, h4, sub_self]
  · have h4 := extDeriv_gradient_trivial (T := T) (isSmooth_trivial.1 hf x) i j
    have h5 := hd i j x
    simp only [MetricBundle.extDeriv, deriv_sub (hθ.isDiffAt x) (hg.isDiffAt x),
      PiLp.sub_apply] at h4 h5 ⊢
    linarith
  · exact (hθL.sub hgL).ae_eq (ae_of_all _ fun x => (smul_sub _ _ _).symm)
  · obtain ⟨c, hc⟩ := h.exists_flux hk₀ hk₀d k
    have h4 := h.integral_sub_gradient_eq_zero hb hbw ht
    have hi {u : M → PiLp 2 fun _ : Fin 4 => ℝ} (hu : (trivial T ℝ).forms.IsSmooth u) :
        Integrable (fun y => u ((Φ k).map (t, y)) 0) (Φ k).frame.volume :=
      (continuous_iff_continuousAt.2 fun y => (MetricFrame.End.contMDiffAt_zero (p := (t, y)) hu ht
        ).continuousAt.comp (by fun_prop)).integrable_of_hasCompactSupport (.of_compactSpace _)
    have h5 := integral_add (hi hk₀) (hi ((hθ.sub hk₀).sub hg))
    rw [hc t ht, MetricFrame.End.flux_eq_zero hk₀ (hS k₀ hk₀S) (fun _ _ => le_rfl) hc] at h5
    refine (integral_congr_ae (ae_of_all _ fun z => ?_)).trans (h5.trans ((zero_add _).trans h4))
    simp only [PiLp.sub_apply]
    ring

end Slow

section Count

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [SigmaCompactSpace M]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I M 4} {κ : Type*} [Finite κ]
  {τ : M → ℝ} {Φ : κ → T.End J}

/-- **The number of solutions of slow growth** on a manifold each of whose components has an end: it
is the sum of the first Betti number and of the number of ends, minus the number of components. -/
theorem IsEndSystem.exists_finrank_slowForms (h : IsEndSystem τ Φ) (hE : finrank ℝ E = 4)
    (hc : ∀ k, ConnectedSpace (Φ k).Slice) (he : ∀ x, ∃ y ∈ connectedComponent x, 0 < τ y) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ → finrank ℝ (slowForms T τ δ) + (bettiNumber 0 M).toNat =
      (bettiNumber 1 M).toNat + Nat.card κ := by
  have := Fintype.ofFinite κ
  obtain ⟨δ₁, hδ₁, h1⟩ := h.exists_forall_extDeriv_eq_zero
  obtain ⟨δ₂, hδ₂, h2⟩ := h.exists_gradient_eq_zero_of_flux hc
  obtain ⟨δ₃, hδ₃, h3⟩ := h.exists_sub_gradient_mem_slowForms hE
  obtain ⟨δ₄, hδ₄, h4⟩ := h.exists_hasAlternative hE
  obtain ⟨θ, hθ, hθ'⟩ := h.exists_closedForms
  refine ⟨min (min δ₁ δ₂) (min δ₃ δ₄), by positivity, fun δ hδ0 hδ => ?_⟩
  simp only [lt_min_iff] at hδ
  obtain ⟨⟨hδ1, hδ2⟩, hδ3, hδ4⟩ := hδ
  have h4 := (h4 δ hδ0.ne' (by rwa [abs_of_pos hδ0])).1
  have := h4.finite_forms
  replace h1 := h1 δ hδ0 hδ1
  replace h2 := h2 δ hδ0.le hδ2
  replace h3 := h3 δ hδ0 hδ3
  set K := slowForms T τ δ
  have hKs (a : K) : (trivial T ℝ).forms.IsSmooth a.1 := (mem_slowForms_iff.1 a.2).1
  -- the fluxes
  have ht (k : κ) : 0 < (Φ k).sign * (Φ k).sign := (Φ k).sign_mul_self.symm ▸ one_pos
  have hK (a : K) (k : κ) : Integrable (fun y => a.1 ((Φ k).map ((Φ k).sign, y)) 0)
      (Φ k).frame.volume := (continuous_iff_continuousAt.2 fun y =>
    (MetricFrame.End.contMDiffAt_zero (p := ((Φ k).sign, y)) (hKs a) (ht k)).continuousAt.comp
      (by fun_prop)).integrable_of_hasCompactSupport (.of_compactSpace _)
  let F : K →ₗ[ℝ] EuclideanSpace ℝ κ :=
    { toFun a := WithLp.toLp 2 fun k =>
        (Φ k).sign * ∫ y, a.1 ((Φ k).map ((Φ k).sign, y)) 0 ∂(Φ k).frame.volume
      map_add' a b := PiLp.ext fun k => by
        show (Φ k).sign * _ = (Φ k).sign * _ + (Φ k).sign * _
        rw [← mul_add, ← integral_add (hK a k) (hK b k)]
        rfl
      map_smul' c a := PiLp.ext fun k =>
        (congrArg ((Φ k).sign * ·) (integral_const_mul c _)).trans (mul_left_comm _ _ _) }
  have hF (a : K) (ha : F a = 0) (k : κ) (t : ℝ) (ht' : 0 < (Φ k).sign * t) :
      ∫ y, a.1 ((Φ k).map (t, y)) 0 ∂(Φ k).frame.volume = 0 := by
    obtain ⟨c, hc⟩ := h.exists_flux (hKs a) (h1 a a.2).1 k
    have h6 : (Φ k).sign * ∫ y, a.1 ((Φ k).map ((Φ k).sign, y)) 0 ∂(Φ k).frame.volume = 0 :=
      congrArg (fun v : EuclideanSpace ℝ κ => v k) ha
    rw [hc t ht', ← hc _ (ht k)]
    exact (mul_eq_zero.1 h6).resolve_left (left_ne_zero_of_mul_eq_one (Φ k).sign_mul_self)
  -- locally constant functions on the ends
  let y (k : κ) : (Φ k).Slice := (hc k).toNonempty.some
  have hy (k : κ) {p : ℝ × (Φ k).Slice} (hp : p ∈ (Φ k).map.source) {q : M → ℝ}
      (hq : q ∈ T.locallyConstant) : q ((Φ k).map p) = q ((Φ k).map ((Φ k).sign, y k)) := by
    have := hc k
    have h6 : (Φ k).map.source = {t | 0 < (Φ k).sign * t} ×ˢ univ := by
      ext p
      simp [(Φ k).mem_source_map]
    have h7 : IsPreconnected (Φ k).map.source := h6 ▸ (convex_halfSpace_gt
      (IsLinearMap.isLinearMap_smul (Φ k).sign) 0).isPreconnected.prod isPreconnected_univ
    exact mem_locallyConstant_iff.1 hq _ _ ((h7.image _ (Φ k).map.continuousOn
      ).subset_connectedComponent (mem_image_of_mem _ (((Φ k).mem_source_map _).2 (ht k)))
        (mem_image_of_mem _ hp))
  let ev : T.locallyConstant →ₗ[ℝ] EuclideanSpace ℝ κ :=
    { toFun q := WithLp.toLp 2 fun k => q.1 ((Φ k).map ((Φ k).sign, y k))
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  -- gradients
  let G : Submodule ℝ (M → PiLp 2 fun _ : Fin 4 => ℝ) :=
    { carrier := {a | ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧ a = (trivial T ℝ).gradient f}
      add_mem' := by
        rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
        exact ⟨fun x => f x + g x, hf.add hg, funext fun x => (gradient_add
          ((isSmooth_trivial.2 hf).isDiffAt x) ((isSmooth_trivial.2 hg).isDiffAt x)).symm⟩
      zero_mem' := ⟨0, T.locallyConstant.zero_mem.1, T.locallyConstant.zero_mem.2.symm⟩
      smul_mem' := by
        rintro c _ ⟨f, hf, rfl⟩
        have hf' := isSmooth_trivial (T := T).2 hf
        exact ⟨fun x => c • f x, isSmooth_trivial.1 (hf'.const_smul c), funext fun x =>
          (gradient_const_smul (hf'.isDiffAt x) c).symm⟩ }
  choose f hf hfK hf0 using fun l => h3 (θ l) (hθ l).1 (hθ l).2.1 (hθ l).2.2
  let k (l : Fin (bettiNumber 1 M).toNat) : K := ⟨_, hfK l⟩
  let p : (Fin (bettiNumber 1 M).toNat → ℝ) →ₗ[ℝ] K := Fintype.linearCombination ℝ k
  have hFp (c : Fin (bettiNumber 1 M).toNat → ℝ) : F (p c) = 0 := by
    have h6 (l) : F (k l) = 0 := PiLp.ext fun i => mul_eq_zero_of_right _ (hf0 l i _ (ht i))
    rw [Fintype.linearCombination_apply, map_sum]
    exact Finset.sum_eq_zero fun l _ => by rw [map_smul, h6, smul_zero]
  have hpθ (c : Fin (bettiNumber 1 M).toNat → ℝ) : ∑ l, c l • θ l - (p c).1 ∈ G := by
    have h6 : ∑ l, c l • θ l - (p c).1 = ∑ l, c l • (trivial T ℝ).gradient (f l) := by
      rw [Fintype.linearCombination_apply, Submodule.coe_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Submodule.coe_smul, ← smul_sub]
      exact congrArg (c l • ·) (funext fun x => sub_sub_cancel _ _)
    rw [h6]
    exact G.sum_mem fun l _ => G.smul_mem _ ⟨f l, hf l, rfl⟩
  have hcl (a : K) : ∃! c : Fin (bettiNumber 1 M).toNat → ℝ, a.1 - (p c).1 ∈ G := by
    obtain ⟨c, ⟨f, hf, hcf⟩, hcu⟩ := hθ' a.1 (hKs a) (h1 a a.2).2
    have h6 (c : Fin (bettiNumber 1 M).toNat → ℝ) : a.1 - (p c).1 ∈ G ↔ ∃ f : M → ℝ,
        ContMDiff I 𝓘(ℝ) ∞ f ∧ a.1 = ∑ l, c l • θ l + (trivial T ℝ).gradient f := by
      rw [← sub_add_sub_cancel a.1 (∑ l, c l • θ l), G.add_mem_iff_left (hpθ c)]
      exact exists_congr fun f => and_congr_right fun _ => sub_eq_iff_eq_add'
    exact ⟨c, (h6 c).2 ⟨f, hf, hcf⟩, fun c' hc' => hcu c' ((h6 c').1 hc')⟩
  rw [← finrank_locallyConstant (T := T), Nat.card_eq_fintype_card]
  refine finrank_add_eq (f := F) (g := ev) (p := p) ?_ ?_ ?_ ?_
  · refine (injective_iff_map_eq_zero ev).2 fun q hq => Subtype.ext (funext fun x => ?_)
    obtain ⟨z, hz, hz0⟩ := he x
    obtain ⟨k, P, hP, rfl⟩ := h.exists_map_eq hz0
    rw [← mem_locallyConstant_iff.1 q.2 x _ hz, hy k hP q.2]
    exact congrArg (fun v : EuclideanSpace ℝ κ => v k) hq
  · ext s
    rw [Submodule.mem_orthogonal]
    constructor
    · intro hs
      obtain ⟨q, hq, hqs⟩ := h.exists_mem_locallyConstant hc hδ0 h4 (s := s) fun a ha => by
        have h6 := hs _ ⟨⟨a, ha⟩, rfl⟩
        rw [PiLp.inner_apply] at h6
        exact (Finset.sum_congr rfl fun k _ => by rfl).trans h6
      exact ⟨⟨q, hq⟩, PiLp.ext fun k => hqs k _ (((Φ k).mem_source_map _).2 (ht k))⟩
    · rintro ⟨q, rfl⟩ _ ⟨a, rfl⟩
      obtain ⟨hq, hq'⟩ := q.2
      have h6 := h.sum_flux_eq_zero (a := fun x => q.1 x • a.1 x) ((hKs a).smul hq)
        (fun x => ?_) (c := fun k => q.1 ((Φ k).map ((Φ k).sign, y k)) *
          ∫ y, a.1 ((Φ k).map ((Φ k).sign, y)) 0 ∂(Φ k).frame.volume) fun k t ht' => ?_
      · rw [PiLp.inner_apply]
        refine (Finset.sum_congr rfl fun k _ => ?_).trans h6
        exact (mul_left_comm _ _ _)
      · rw [divergence_smul _ (hq.mdifferentiableAt (by simp)) ((hKs a).isDiffAt x),
          (h1 a a.2).1, smul_zero, zero_add]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [← deriv_trivial i q.1 x]
        exact smul_eq_zero_of_left
          (congrArg (fun v : PiLp 2 fun _ : Fin 4 => ℝ => v i) (congrFun hq' x)) _
      · obtain ⟨c, hc⟩ := h.exists_flux (hKs a) (h1 a a.2).1 k
        rw [hc _ (ht k), ← hc t ht', ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        exact congrArg (· * _) (hy k (((Φ k).mem_source_map (t, z)).2 ht') q.2)
  · refine (injective_iff_map_eq_zero p).2 fun c hc => ?_
    refine (hcl 0).unique ?_ ?_
    · rw [hc, sub_self]
      exact G.zero_mem
    · rw [map_zero, sub_self]
      exact G.zero_mem
  · ext a
    rw [LinearMap.mem_ker]
    constructor
    · intro ha
      obtain ⟨c, ⟨g, hg, hcg⟩, -⟩ := hcl a
      have h8 : (trivial T ℝ).gradient g = (a - p c : K).1 := hcg.symm
      have h7 : (trivial T ℝ).gradient g = 0 := by
        refine h2 g hg (funext fun x => ?_) (fun k t ht => ?_) ?_
        · rw [h8]
          exact (h1 _ (a - p c).2).1 x
        · rw [h8]
          exact hF _ (by rw [map_sub, ha, hFp, sub_zero]) k t ht
        · rw [h8]
          exact (mem_slowForms_iff.1 (a - p c).2).2.2
      exact ⟨c, Subtype.ext (sub_eq_zero.1 (hcg.trans h7)).symm⟩
    · rintro ⟨c, rfl⟩
      exact hFp c

end Count

end FurtherProofs.InstantonKnot
