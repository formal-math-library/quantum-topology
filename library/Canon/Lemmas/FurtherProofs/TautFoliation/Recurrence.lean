/-
Recurrence of flows that preserve a volume form.
-/
import Canon.Lemmas.GaugeAnalysis.ContactExistence.Perturbation
import Canon.Lemmas.Manifold.DifferentialForm.Constant
import Canon.Lemmas.Manifold.Integral.CylinderStokes
import Canon.Lemmas.Manifold.Integral.Positive
import Canon.Lemmas.Manifold.Integral.ProductStokes
import Canon.Lemmas.Manifold.OneFormBracket

/-!
# Recurrence

A flow on a closed manifold that preserves a volume form brings points of every nonempty open set
back to it, at arbitrarily late times.  This applies to a flow along the kernel of an exact
two-form on a three-manifold: the form and the time together give the volume.

## Main results

* `FurtherProofs.TautFoliation.exists_return`: recurrence of a flow that preserves a volume form;
* `FurtherProofs.TautFoliation.exists_return_of_extDeriv`: recurrence along the kernel of an exact
  two-form.
-/

open Set Filter Module MeasureTheory
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.TautFoliation

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ}

omit [FiniteDimensional ℝ E] in
/-- A closed form whose contraction with the velocity of a flow is closed is preserved. -/
theorem pullback_eq_of_contraction {Ψ : M × ℝ → M} (hΨ : ContMDiff (I.prod 𝓘(ℝ)) I ∞ Ψ)
    {μ : (x : M) → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] ℝ} (hμ : Manifold.IsSmoothForm I μ)
    (hdμ : Manifold.extDeriv I μ = 0) {ν : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ}
    (hν : Manifold.IsSmoothForm I ν) (hdν : Manifold.extDeriv I ν = 0)
    (h : ∀ x t v, μ (Ψ (x, t)) (Fin.cons (mfderiv 𝓘(ℝ) I (fun s => Ψ (x, s)) t (1 : ℝ)) v) =
      ν (Ψ (x, t)) v) (t : ℝ) :
    Manifold.pullback I I (fun x => Ψ (x, t)) μ = Manifold.pullback I I (fun x => Ψ (x, 0)) μ := by
  set σ := Manifold.pullback (I.prod 𝓘(ℝ)) I Ψ μ with hσ
  have hσs : Manifold.IsSmoothForm (I.prod 𝓘(ℝ)) σ := hμ.pullback hΨ
  have hσd : Manifold.extDeriv (I.prod 𝓘(ℝ)) σ = 0 := by
    rw [hσ, Manifold.extDeriv_pullback hμ hΨ, hdμ, Manifold.pullback_zero]
  have hmd : MDifferentiable (I.prod 𝓘(ℝ)) I Ψ := hΨ.mdifferentiable (by simp)
  have hslice : ∀ s, Manifold.pullback I (I.prod 𝓘(ℝ)) (fun y : M => (y, s)) σ =
      Manifold.pullback I I (fun x => Ψ (x, s)) μ := fun s => by
    rw [hσ, ← Manifold.pullback_comp hmd ((Manifold.contMDiff_slice s).mdifferentiable (by simp))]
    rfl
  have hins : ∀ s, Manifold.cylinderInsertion σ s = Manifold.pullback I I (fun x => Ψ (x, s)) ν :=
    fun s => by
      funext x
      ext v
      rw [Manifold.pullback_apply, ← h]
      refine congrArg (μ (Ψ (x, s))) (funext fun i => ?_)
      refine Fin.cases ?_ (fun j => ?_) i
      · have h1 := mfderiv_comp s (I' := I.prod 𝓘(ℝ)) (hmd (x, s))
          (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
        have h2 := mfderiv_prod_right (I := I) (I' := 𝓘(ℝ)) (x₀ := x) (y₀ := s)
        exact (congrArg (fun L : ℝ →L[ℝ] E => L 1) (h1.trans (congrArg
          (fun L : ℝ →L[ℝ] E × ℝ => ContinuousLinearMap.comp (M₂ := E × ℝ) (M₃ := E)
            (mfderiv (I.prod 𝓘(ℝ)) I Ψ (x, s)) L) h2))).symm
      · have h1 := mfderiv_comp x (I' := I.prod 𝓘(ℝ)) (hmd (x, s))
          (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
        have h2 := mfderiv_prod_left (I := I) (I' := 𝓘(ℝ)) (x₀ := x) (y₀ := s)
        exact (congrArg (fun L : E →L[ℝ] E => L (v j)) (h1.trans (congrArg
          (fun L : E →L[ℝ] E × ℝ => ContinuousLinearMap.comp (M₂ := E × ℝ) (M₃ := E)
            (mfderiv (I.prod 𝓘(ℝ)) I Ψ (x, s)) L) h2))).symm
  have hd : ∀ x v s, HasDerivAt (fun s => Manifold.pullback I I (fun x => Ψ (x, s)) μ x v) 0 s := by
    intro x v s
    have h1 := Manifold.hasDerivAt_slice hσs x (mem_extChartAt_target x) s v
    have h2 : Manifold.extDeriv I (Manifold.cylinderInsertion σ s) = 0 := by
      rw [hins, Manifold.extDeriv_pullback hν (f := fun x => Ψ (x, s))
        (hΨ.comp (Manifold.contMDiff_slice s)), hdν, Manifold.pullback_zero]
    have h3 : Manifold.cylinderInsertion (0 : (p : M × ℝ) →
        TangentSpace (I.prod 𝓘(ℝ)) p [⋀^Fin (k + 1 + 1)]→L[ℝ] ℝ) s = 0 := by
      funext x
      exact map_zero (Manifold.timeInsertion E (k + 1))
    rw [hσd, h2, h3] at h1
    refine (h1.congr_of_eventuallyEq (.of_forall fun s => ?_)).congr_deriv ?_
    · exact (congrArg (fun η : (x : M) → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] ℝ => η x v)
        (hslice s)).symm.trans (Manifold.formInChart_self x
          (Manifold.pullback I (I.prod 𝓘(ℝ)) (fun y : M => (y, s)) σ) v).symm
    · exact add_zero (0 : ℝ)
  funext x
  ext v
  exact is_const_of_deriv_eq_zero (𝕜 := ℝ) (G := ℝ) (fun s => (hd x v s).differentiableAt)
    (fun s => (hd x v s).deriv) t 0

variable [MeasurableSpace E] [BorelSpace E] [T2Space M] [CompactSpace M]

/-- A flow that preserves a form of top degree preserves the integral against it. -/
theorem integral_comp_flow (o : Manifold.Orientation I M) (hk : k + 1 = finrank ℝ E)
    {Φ : ℝ → M → M} (hΦ : ContMDiff (I.prod 𝓘(ℝ)) I ∞ fun p : M × ℝ => Φ p.2 p.1)
    (h0 : ∀ x, Φ 0 x = x) {μ : (x : M) → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] ℝ}
    (hμ : Manifold.IsSmoothForm I μ) (hμΦ : ∀ t, Manifold.pullback I I (Φ t) μ = μ) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (t : ℝ) :
    Manifold.integral I o (fun x => f (Φ t x) • μ x) =
      Manifold.integral I o (fun x => f x • μ x) := by
  set σ := Manifold.pullback (I.prod 𝓘(ℝ)) I (fun p : M × ℝ => Φ p.2 p.1) (fun x => f x • μ x)
    with hσ
  have hfμ : Manifold.IsSmoothForm I fun x => f x • μ x := .fun_smul hf hμ
  have hd : Manifold.extDeriv (I.prod 𝓘(ℝ)) σ = 0 := by
    rw [hσ, Manifold.extDeriv_pullback hfμ hΦ, Manifold.eq_zero_of_finrank_lt (by lia)
      (Manifold.extDeriv I fun x => f x • μ x), Manifold.pullback_zero]
  have hs : ∀ s, Manifold.pullback I (I.prod 𝓘(ℝ)) (fun y : M => (y, s)) σ =
      fun x => f (Φ s x) • μ x := fun s => by
    rw [hσ, ← Manifold.pullback_comp (hΦ.mdifferentiable (by simp))
      ((Manifold.contMDiff_slice s).mdifferentiable (by simp))]
    funext x
    ext v
    exact congrArg (fun η : (x : M) → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] ℝ =>
      f (Φ s x) * η x v) (hμΦ s)
  have h := Manifold.intervalIntegral_integral_extDeriv_cylinder o hk (hfμ.pullback hΦ) 0 t
  have h3 : ∀ s, Manifold.integral I o (Manifold.cylinderInsertion (0 : (p : M × ℝ) →
      TangentSpace (I.prod 𝓘(ℝ)) p [⋀^Fin (k + 1 + 1)]→L[ℝ] ℝ) s) = 0 := fun s => by
    have h4 : Manifold.cylinderInsertion (0 : (p : M × ℝ) →
        TangentSpace (I.prod 𝓘(ℝ)) p [⋀^Fin (k + 1 + 1)]→L[ℝ] ℝ) s =
          (0 : ℝ) • (0 : (x : M) → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] ℝ) := by
      rw [zero_smul]
      exact funext fun x => map_zero (Manifold.timeInsertion E (k + 1))
    rw [h4, Manifold.integral_smul_top o hk, zero_smul]
  rw [hd, hs, hs] at h
  simp only [h3, h0, intervalIntegral.integral_zero] at h
  linarith

/-- **Recurrence.**  A flow that preserves a positive form of top degree on a closed manifold brings
points of every nonempty open set back to it, at arbitrarily late times. -/
theorem exists_return (o : Manifold.Orientation I M) (hk : k + 1 = finrank ℝ E)
    {Φ : ℝ → M → M} (hΦ : ContMDiff (I.prod 𝓘(ℝ)) I ∞ fun p : M × ℝ => Φ p.2 p.1)
    (h0 : ∀ x, Φ 0 x = x) (hadd : ∀ s t x, Φ (s + t) x = Φ s (Φ t x))
    {μ : (x : M) → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] ℝ} (hμ : Manifold.IsSmoothForm I μ)
    (hμp : ∀ (x : M) (v : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x)),
      v.orientation = o.toFun x → 0 < μ x fun i => v (Fin.cast hk i))
    (hμΦ : ∀ t, Manifold.pullback I I (Φ t) μ = μ) {V : Set M} (hV : IsOpen V) (hne : V.Nonempty)
    (T : ℝ) : ∃ x ∈ V, ∃ t ≥ T, Φ t x ∈ V := by
  by_contra! hret
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨f, hf0, hf1, hf⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := (⊤ : ℕ∞)) I
    hV.isClosed_compl (isClosed_singleton (x := x₀)) (by simpa using hx₀)
  have hfV : ∀ x, f x ≠ 0 → x ∈ V := fun x hx => by_contra fun h => hx (hf0 h)
  set L : (M → ℝ) → ℝ := fun g => Manifold.integral I o fun x => g x • μ x with hL
  have hLadd : ∀ g g' : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ g → ContMDiff I 𝓘(ℝ, ℝ) ∞ g' →
      L (fun x => g x + g' x) = L g + L g' := fun g g' hg hg' => by
    simp only [hL, add_smul]
    exact Manifold.integral_add_of_continuousInCharts I o
      (Manifold.IsSmoothForm.fun_smul hg hμ).continuousInCharts
      (Manifold.IsSmoothForm.fun_smul hg' hμ).continuousInCharts hk
  have hnn : ∀ g : M → ℝ, (∀ x, 0 ≤ g x) → ∀ (x : M)
      (v : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x)), v.orientation = o.toFun x →
        0 ≤ (g x • μ x) fun i => v (Fin.cast hk i) := fun g hg x v hv =>
    mul_nonneg (hg x) (hμp x v hv).le
  have hLnn : ∀ g : M → ℝ, (∀ x, 0 ≤ g x) → 0 ≤ L g := fun g hg =>
    Manifold.integral_nonneg_of_nonneg o (by lia) hk (hnn g hg)
  set S : ℝ := max T 1 with hS
  set F : ℕ → M → ℝ := fun N x => ∑ n ∈ Finset.range N, f (Φ (n * S) x) with hF
  have hfs : ∀ t, ContMDiff I 𝓘(ℝ, ℝ) ∞ fun x => f (Φ t x) := fun t =>
    f.contMDiff.comp (hΦ.comp (Manifold.contMDiff_slice t))
  have hFs : ∀ N, ContMDiff I 𝓘(ℝ, ℝ) ∞ (F N) := fun N =>
    contMDiff_finsetSum fun n _ => hfs (n * S)
  have hFL : ∀ N : ℕ, L (F N) = N * L f := fun N => by
    induction N with
    | zero =>
      have h := hLadd (fun _ => 0) (fun _ => 0) contMDiff_const contMDiff_const
      simp only [add_zero] at h
      simp only [hF, Finset.range_zero, Finset.sum_empty]
      rw [Nat.cast_zero, zero_mul]
      linarith
    | succ N ih =>
      simp only [hF, Finset.sum_range_succ]
      rw [hLadd _ _ (hFs N) (hfs _), ih, Nat.cast_succ, add_mul, one_mul]
      exact congrArg _ (integral_comp_flow o hk hΦ h0 hμ hμΦ f.contMDiff _)
  have hF1 : ∀ N x, F N x ≤ 1 := fun N x => by
    by_cases h : ∃ n ∈ Finset.range N, f (Φ (n * S) x) ≠ 0
    · obtain ⟨n, hn, hx⟩ := h
      refine (Finset.sum_eq_single_of_mem n hn fun m _ hmn => ?_).trans_le (hf _).2
      by_contra hx'
      have key : ∀ i j : ℕ, i < j → f (Φ (i * S) x) ≠ 0 → f (Φ (j * S) x) ≠ 0 → False :=
        fun i j hij hi hj => by
          refine hret _ (hfV _ hi) ((j - i) * S) ?_ ?_
          · have h1 : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
            nlinarith [le_max_left T 1, le_max_right T 1]
          · rw [← hadd, ← add_mul, sub_add_cancel]
            exact hfV _ hj
      rcases lt_or_gt_of_ne hmn with h | h
      · exact key m n h hx' hx
      · exact key n m h hx hx'
    · push Not at h
      exact (Finset.sum_eq_zero h).trans_le zero_le_one
  have hpos : 0 < L f := by
    refine lt_of_le_of_ne (hLnn f fun x => (hf x).1) fun h => ?_
    have h1 := Manifold.eq_zero_of_integral_eq_zero o (by lia) hk (hnn f fun x => (hf x).1)
      (Manifold.IsSmoothForm.fun_smul f.contMDiff hμ).continuousInCharts h.symm
    have : Nonempty (Fin (finrank ℝ E)) := ⟨⟨0, by lia⟩⟩
    have : FiniteDimensional ℝ (TangentSpace I x₀) := inferInstanceAs (FiniteDimensional ℝ E)
    let b := (o.toFun x₀).someBasis (by simp; rfl)
    have h2 := hμp x₀ b ((o.toFun x₀).someBasis_orientation _)
    have h3 := congrArg (fun η : (x : M) → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] ℝ =>
      η x₀ fun i => b (Fin.cast hk i)) h1
    have h4 : f x₀ * μ x₀ (fun i => b (Fin.cast hk i)) = 0 := h3
    rw [show f x₀ = 1 from hf1 rfl, one_mul] at h4
    exact h2.ne' h4
  obtain ⟨N, hN⟩ := exists_nat_gt (L (fun _ => 1) / L f)
  rw [div_lt_iff₀ hpos, ← hFL] at hN
  have h := hLadd (F N) (fun x => 1 - F N x) (hFs N) (contMDiff_const.sub (hFs N))
  simp only [add_sub_cancel] at h
  linarith [hLnn (fun x => 1 - F N x) fun x => sub_nonneg.2 (hF1 N x)]

section Kernel

open GaugeAnalysis.ContactExistence

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace Space3 M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {β α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- **The flow along the kernel of an exact two-form is recurrent**, if the form is positive on the
kernel of a one-form that is positive on the flow. -/
theorem exists_return_of_extDeriv (hβ : Manifold.IsSmoothForm (𝓡 3) β)
    (hα : Manifold.IsSmoothForm (𝓡 3) α) (hp : ∀ x, IsPositiveAt o
      (Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) α (Manifold.extDeriv (𝓡 3) β)) x)
    {X : (x : M) → TangentSpace (𝓡 3) x}
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M))
    (hXβ : ∀ x v, Manifold.extDeriv (𝓡 3) β x ![X x, v] = 0) (hXα : ∀ x, 0 < α x ![X x])
    {Φ : ℝ → M → M} (hΦ : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => Φ p.1 p.2)
    (h0 : ∀ x, Φ 0 x = x) (hadd : ∀ s t x, Φ (s + t) x = Φ s (Φ t x))
    (hΦX : ∀ x, IsMIntegralCurve (I := 𝓡 3) (fun t => Φ t x) X) {V : Set M} (hV : IsOpen V)
    (hne : V.Nonempty) (T : ℝ) : ∃ x ∈ V, ∃ t ≥ T, Φ t x ∈ V := by
  set θ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ := fun x => (α x ![X x])⁻¹ • α x with hθ
  have hθs : Manifold.IsSmoothForm (𝓡 3) θ := .fun_smul
    ((hα.contMDiff_apply_vectorField hX).inv₀ fun x => (hXα x).ne') hα
  set μ := Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) θ (Manifold.extDeriv (𝓡 3) β)
    with hμ
  have hμs : Manifold.IsSmoothForm (𝓡 3) μ := .wedgeOne _ hθs hβ.extDeriv
  have hΨ : ContMDiff ((𝓡 3).prod 𝓘(ℝ)) (𝓡 3) ∞ fun p : M × ℝ => Φ p.2 p.1 :=
    hΦ.comp (contMDiff_snd.prodMk contMDiff_fst)
  have hfin : finrank ℝ Space3 = 3 := finrank_euclideanSpace_fin
  refine exists_return (k := 2) o hfin.symm hΨ h0 hadd hμs (fun x v hv => ?_) (fun t => ?_) hV hne T
  · have h1 := hp x v hv
    have h2 : ∀ w, μ x w = (α x ![X x])⁻¹ * Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) α
        (Manifold.extDeriv (𝓡 3) β) x w := fun w => by
      rw [hμ, Manifold.wedgeOne_apply, Manifold.wedgeOne_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [hθ]
      ring
    rw [h2]
    exact mul_pos (inv_pos.2 (hXα x)) h1
  · have h := pullback_eq_of_contraction hΨ hμs (Manifold.eq_zero_of_finrank_lt
      (by rw [finrank_euclideanSpace_fin]; norm_num) _) hβ.extDeriv
      (Manifold.extDeriv_extDeriv hβ) (fun x t v => ?_) t
    · simp only [h0] at h
      exact h.trans (Manifold.pullback_id μ)
    · have h1 : mfderiv 𝓘(ℝ) (𝓡 3) (fun s => Φ s x) t (1 : ℝ) = X (Φ t x) := by
        rw [(hΦX x t).mfderiv]
        exact one_smul ℝ (X (Φ t x))
      have h2 : (Fin.cons (X (Φ t x)) v : Fin 3 → TangentSpace (𝓡 3) (Φ t x)) =
          ![X (Φ t x), v 0, v 1] := by
        funext i
        fin_cases i <;> rfl
      have h3 : v = ![v 0, v 1] := by
        funext i
        fin_cases i <;> rfl
      show μ (Φ t x) (Fin.cons (mfderiv 𝓘(ℝ) (𝓡 3) (fun s => Φ s x) t (1 : ℝ)) v) = _
      have h4 : θ (Φ t x) ![X (Φ t x)] = 1 := inv_mul_cancel₀ (hXα (Φ t x)).ne'
      rw [h1, h2, hμ, Manifold.wedgeOne_apply_two, hXβ, hXβ, map_zero, map_zero, sub_zero, add_zero,
        h4, ← h3]
      exact one_mul _

end Kernel

end FurtherProofs.TautFoliation
