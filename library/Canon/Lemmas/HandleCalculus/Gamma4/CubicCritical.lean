/-
Critical points whose Hessian is nonzero and whose third derivative is nonzero along its kernel,
their invariance under changes of parameter, and their coordinate forms.
-/
import Canon.Lemmas.HandleCalculus.Gamma4.GenericCubic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Cubic critical points

A critical point is at worst cubic if the Hessian is nonzero and the third derivative is nonzero
on every nonzero vector of its kernel. The notion does not depend on parameters or affine changes
of the values. It is what a generic height gives on every slice.

## Main results

* `HandleCalculus.Gamma4.IsCubicCritical.of_comp`: invariance.
* `HandleCalculus.Gamma4.isCubicCritical_slice`: from the generic equations.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace HandleCalculus.Gamma4

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {f g : E → ℝ} {x : E} {n : WithTop ℕ∞}

/-- A critical point with nonzero Hessian and nonzero third derivative along its kernel. -/
def IsCubicCritical (f : E → ℝ) (x : E) : Prop :=
  fderiv ℝ f x = 0 ∧ fderiv ℝ (fderiv ℝ f) x ≠ 0 ∧
    ∀ w, w ≠ 0 → fderiv ℝ (fderiv ℝ f) x w = 0 →
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x w w w ≠ 0

/-- Two is at most infinity among smoothness classes. -/
theorem two_le_infty : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top

/-- The second differential of a smooth function is symmetric. -/
theorem fderiv_fderiv_symm (hf : ContDiffAt ℝ ∞ f x) (v w : E) :
    fderiv ℝ (fderiv ℝ f) x v w = fderiv ℝ (fderiv ℝ f) x w v :=
  (hf.isSymmSndFDerivAt (by simpa using two_le_infty)).eq v w

/-- Near a point of a germ of a smooth map the differentials are smooth. -/
theorem contDiffAt_fderiv_infty {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : V → F} {y : V} (hk : ContDiffAt ℝ ∞ k y) :
    ContDiffAt ℝ ∞ (fderiv ℝ k) y :=
  hk.fderiv_right (by simp)

/-- A smooth germ is differentiable nearby. -/
theorem eventually_hasFDerivAt {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : V → F} {y : V} (hk : ContDiffAt ℝ ∞ k y) :
    ∀ᶠ z in 𝓝 y, HasFDerivAt k (fderiv ℝ k z) z :=
  ((hk.of_le (m := 1) (by simp)).eventually (by simp)).mono fun _ h =>
    (h.differentiableAt (by simp)).hasFDerivAt

/-- The derivative of a smooth curve germ is smooth. -/
theorem contDiffAt_deriv_infty {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℝ → F}
    {s : ℝ} (hk : ContDiffAt ℝ ∞ k s) : ContDiffAt ℝ ∞ (deriv k) s :=
  ((contDiffAt_fderiv_infty hk).clm_apply (contDiffAt_const (c := (1 : ℝ)))).congr_of_eventuallyEq
    (.of_forall fun u => by simp)

/-- A smooth curve germ has a derivative nearby. -/
theorem eventually_hasDerivAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℝ → F}
    {s : ℝ} (hk : ContDiffAt ℝ ∞ k s) : ∀ᶠ u in 𝓝 s, HasDerivAt k (deriv k u) u :=
  ((hk.of_le (m := 1) (by simp)).eventually (by simp)).mono fun _ h =>
    (h.differentiableAt (by simp)).hasDerivAt

/-- The germ determines the notion. -/
theorem IsCubicCritical.congr (h : IsCubicCritical f x) (he : g =ᶠ[𝓝 x] f) :
    IsCubicCritical g x := by
  have h1 : fderiv ℝ g =ᶠ[𝓝 x] fderiv ℝ f := he.fderiv
  unfold IsCubicCritical
  rwa [he.fderiv_eq, h1.fderiv_eq, h1.fderiv.fderiv_eq]

/-- The third derivative along a curve through a critical point whose velocity is in the kernel of
the Hessian. -/
theorem deriv_thrice_comp {γ : ℝ → E} {r : ℝ} (hf : ContDiffAt ℝ ∞ f (γ r))
    (hγ : ContDiffAt ℝ ∞ γ r) (h0 : fderiv ℝ f (γ r) = 0)
    (hw : fderiv ℝ (fderiv ℝ f) (γ r) (deriv γ r) = 0) :
    deriv (deriv (deriv (f ∘ γ))) r =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (γ r) (deriv γ r) (deriv γ r) (deriv γ r) := by
  have hγ1 := contDiffAt_deriv_infty hγ
  have hγ2 := contDiffAt_deriv_infty hγ1
  set f₁ := fderiv ℝ f
  set f₂ := fderiv ℝ f₁
  have hf1 : ContDiffAt ℝ ∞ f₁ (γ r) := contDiffAt_fderiv_infty hf
  have hf2 : ContDiffAt ℝ ∞ f₂ (γ r) := contDiffAt_fderiv_infty hf1
  have c0 := hγ.continuousAt.eventually (eventually_hasFDerivAt hf)
  have c1 := hγ.continuousAt.eventually (eventually_hasFDerivAt hf1)
  have c2 := hγ.continuousAt.eventually (eventually_hasFDerivAt hf2)
  have d0 := eventually_hasDerivAt hγ
  have d1 := eventually_hasDerivAt hγ1
  have d2 := eventually_hasDerivAt hγ2
  have e1 : ∀ᶠ s in 𝓝 r, HasDerivAt (f ∘ γ) (f₁ (γ s) (deriv γ s)) s :=
    (c0.and d0).mono fun s hs => hs.1.comp_hasDerivAt s hs.2
  have e2 : ∀ᶠ s in 𝓝 r, HasDerivAt (fun s => f₁ (γ s) (deriv γ s))
      (f₂ (γ s) (deriv γ s) (deriv γ s) + f₁ (γ s) (deriv (deriv γ) s)) s :=
    ((c1.and d0).and d1).mono fun s hs =>
      (hs.1.1.comp_hasDerivAt s hs.1.2).clm_apply hs.2
  have e2' : deriv (deriv (f ∘ γ)) =ᶠ[𝓝 r]
      fun s => f₂ (γ s) (deriv γ s) (deriv γ s) + f₁ (γ s) (deriv (deriv γ) s) := by
    have e1' : deriv (f ∘ γ) =ᶠ[𝓝 r] fun s => f₁ (γ s) (deriv γ s) := e1.mono fun s hs => hs.deriv
    filter_upwards [e1'.deriv, e2] with s h1 h2
    exact h1.trans h2.deriv
  have e3 := (((c2.self_of_nhds.comp_hasDerivAt r d0.self_of_nhds).clm_apply
    d1.self_of_nhds).clm_apply d1.self_of_nhds).fun_add
    ((c1.self_of_nhds.comp_hasDerivAt r d0.self_of_nhds).clm_apply d2.self_of_nhds)
  simp only [Function.comp_def] at e3
  rw [e2'.deriv_eq, e3.deriv]
  have hsym : f₂ (γ r) (deriv (deriv γ) r) (deriv γ r) = 0 := by
    rw [show f₂ (γ r) (deriv (deriv γ) r) (deriv γ r) =
      f₂ (γ r) (deriv γ r) (deriv (deriv γ) r) from fderiv_fderiv_symm hf _ _, hw]
    rfl
  have hw' : fderiv ℝ f₁ (γ r) (deriv γ r) = 0 := hw
  simp [hw, hw', hsym, h0]

/-- The third derivative along a line. -/
theorem deriv_thrice_line (hf : ContDiffAt ℝ ∞ f x) (h0 : fderiv ℝ f x = 0) {w : E}
    (hw : fderiv ℝ (fderiv ℝ f) x w = 0) :
    deriv (deriv (deriv (fun s : ℝ => f (x + s • w)))) 0 =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x w w w := by
  have hd : deriv (fun s : ℝ => x + s • w) 0 = w := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x).deriv
  have h := deriv_thrice_comp (f := f) (γ := fun s : ℝ => x + s • w) (r := 0) (by simpa using hf)
    (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)) (by simpa using h0)
    (by simpa [hd] using hw)
  simpa [hd, Function.comp_def] using h

/-- The Hessian of a composition at a critical point. -/
theorem fderiv_fderiv_comp {ψ : E' → E} {u : E'} (hf : ContDiffAt ℝ ∞ f (ψ u))
    (hψ : ContDiffAt ℝ ∞ ψ u) (h0 : fderiv ℝ f (ψ u) = 0) (a b : E') :
    fderiv ℝ (fderiv ℝ (f ∘ ψ)) u a b =
      fderiv ℝ (fderiv ℝ f) (ψ u) (fderiv ℝ ψ u a) (fderiv ℝ ψ u b) := by
  have h1 : fderiv ℝ (f ∘ ψ) =ᶠ[𝓝 u] fun y => (fderiv ℝ f (ψ y)).comp (fderiv ℝ ψ y) := by
    filter_upwards [hψ.continuousAt.eventually
        ((hf.of_le (m := 1) (by simp)).eventually (by simp)),
      (hψ.of_le (m := 1) (by simp)).eventually (by simp)] with y h h'
    exact fderiv_comp y (h.differentiableAt (by simp)) (h'.differentiableAt (by simp))
  have hd := (((hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt.comp u
    (hψ.differentiableAt (by simp)).hasFDerivAt).clm_comp
    ((hψ.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  simp only [Function.comp_def] at hd
  rw [h1.fderiv_eq, hd.fderiv]
  simp [h0]

/-- **Invariance.** If a function pulled back by a map with surjective differential has a cubic
critical point, so has the function. -/
theorem IsCubicCritical.of_comp {ψ : E' → E} {u : E'} (hf : ContDiffAt ℝ ∞ f (ψ u))
    (hψ : ContDiffAt ℝ ∞ ψ u) (hsurj : Function.Surjective (fderiv ℝ ψ u))
    (h : IsCubicCritical (f ∘ ψ) u) : IsCubicCritical f (ψ u) := by
  obtain ⟨h0, hne, h3⟩ := h
  have hd : fderiv ℝ (f ∘ ψ) u = (fderiv ℝ f (ψ u)).comp (fderiv ℝ ψ u) :=
    fderiv_comp u (hf.differentiableAt (by simp)) (hψ.differentiableAt (by simp))
  have hf0 : fderiv ℝ f (ψ u) = 0 := by
    ext v
    obtain ⟨a, rfl⟩ := hsurj v
    simpa [hd] using DFunLike.congr_fun h0 a
  refine ⟨hf0, fun hz => hne ?_, fun w hw hw0 hz => ?_⟩
  · ext a b
    simp [fderiv_fderiv_comp hf hψ hf0, hz]
  · obtain ⟨a, rfl⟩ := hsurj w
    have ha0 : fderiv ℝ (fderiv ℝ (f ∘ ψ)) u a = 0 := by
      ext b
      simp [fderiv_fderiv_comp hf hψ hf0, hw0]
    have hne' := h3 a (fun h => hw (by simp [h])) ha0
    rw [← deriv_thrice_line (hf.comp u hψ) h0 ha0] at hne'
    have hline : ContDiffAt ℝ ∞ (fun s : ℝ => u + s • a) 0 :=
      contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
    have hdγ : deriv (fun s : ℝ => ψ (u + s • a)) 0 = fderiv ℝ ψ u a :=
      ((hψ.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
        (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add u) (by simp)).deriv
    have hcurve := deriv_thrice_comp (f := f) (γ := fun s : ℝ => ψ (u + s • a)) (r := 0)
      (by simpa using hf) ((show ContDiffAt ℝ ∞ ψ (u + (0 : ℝ) • a) by simpa using hψ).comp (0 : ℝ)
          hline) (by simpa using hf0)
      (by simpa [hdγ] using hw0)
    simp only [Function.comp_def] at hcurve hne'
    exact hne' (hcurve.trans (by simpa [hdγ] using hz))

/-- A directional derivative is an applied differential. -/
theorem dirDeriv_dirDeriv_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : F → ℝ} {y : F} (hk : ContDiffAt ℝ ∞ k y) (a b : F) :
    dirDeriv (dirDeriv k a) b y = fderiv ℝ (fderiv ℝ k) y b a := by
  have h := (ContinuousLinearMap.apply ℝ ℝ a).hasFDerivAt.comp y
    ((hk.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  simp only [Function.comp_def, ContinuousLinearMap.apply_apply] at h
  change fderiv ℝ (fun x => fderiv ℝ k x a) y b = _
  simp [h.fderiv]

/-- Three directional derivatives are the applied third differential. -/
theorem dirDeriv_thrice_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : F → ℝ} {y : F} (hk : ContDiffAt ℝ ∞ k y) (a b c : F) :
    dirDeriv (dirDeriv (dirDeriv k a) b) c y = fderiv ℝ (fderiv ℝ (fderiv ℝ k)) y c b a := by
  have hev : dirDeriv (dirDeriv k a) b =ᶠ[𝓝 y] fun z => fderiv ℝ (fderiv ℝ k) z b a := by
    have h2 : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ 2 k z :=
      (hk.of_le two_le_infty).eventually (by simp)
    filter_upwards [h2] with z hz
    have h := (ContinuousLinearMap.apply ℝ ℝ a).hasFDerivAt.comp z
      ((hz.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
    simp only [Function.comp_def, ContinuousLinearMap.apply_apply] at h
    change fderiv ℝ (fun x => fderiv ℝ k x a) z b = _
    simp [h.fderiv]
  have hk2 : ContDiffAt ℝ ∞ (fderiv ℝ (fderiv ℝ k)) y :=
    (hk.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)
  have h := ((hk2.differentiableAt (by simp)).hasFDerivAt.clm_apply
    (hasFDerivAt_const b y)).clm_apply (hasFDerivAt_const a y)
  rw [dirDeriv, hev.fderiv_eq, h.fderiv]
  simp

/-- The slice of a family and its directional derivative. -/
theorem dirDeriv_slice {k : Param → ℝ} {q : Param} (hk : DifferentiableAt ℝ k q)
    (v : EuclideanSpace ℝ (Fin 2)) :
    dirDeriv (fun u => k (q.1, u)) v q.2 = dirDeriv k (0, v) q := by
  have h := hk.hasFDerivAt.comp (f := fun u => (q.1, u)) q.2
    ((hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2))
  simp only [Function.comp_def] at h
  simp [dirDeriv, h.fderiv]

/-- **The generic equations give cubic critical points on every slice.** -/
theorem isCubicCritical_slice {k : Param → ℝ} {O : Set Param} (hO : IsOpen O)
    (hk : ContDiffOn ℝ ∞ k O) {q : Param} (hq : q ∈ O)
    (hcrit : fderiv ℝ (fun u => k (q.1, u)) q.2 = 0)
    (h2 : (∀ i, dirDeriv k (sliceDir i) q = 0) →
      ∃ i j, dirDeriv (dirDeriv k (sliceDir i)) (sliceDir j) q ≠ 0)
    (h3 : ∀ i, ∀ m : ℝ, cubicJet i k (q, m) ≠ 0) :
    IsCubicCritical (fun u => k (q.1, u)) q.2 := by
  set κ : EuclideanSpace ℝ (Fin 2) → ℝ := fun u => k (q.1, u)
  have hOs : IsOpen {u : EuclideanSpace ℝ (Fin 2) | (q.1, u) ∈ O} :=
    hO.preimage (continuous_const.prodMk continuous_id)
  have hκ : ContDiffAt ℝ ∞ κ q.2 :=
    ((hk.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun u hu => hu).contDiffAt
      (hOs.mem_nhds hq))
  have dk : ∀ {l : Param → ℝ}, ContDiffOn ℝ ∞ l O → ∀ y ∈ O, DifferentiableAt ℝ l y :=
    fun hl y hy => (hl.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hy)
  have sm := fun {l : Param → ℝ} (hl : ContDiffOn ℝ ∞ l O) v => contDiffOn_dirDeriv_infty hO hl v
  have e1 : ∀ i, ∀ u ∈ {u : EuclideanSpace ℝ (Fin 2) | (q.1, u) ∈ O},
      dirDeriv κ (EuclideanSpace.single i 1) u = dirDeriv k (sliceDir i) (q.1, u) :=
    fun i u hu => dirDeriv_slice (dk hk _ hu) _
  have e2 : ∀ i j, ∀ u ∈ {u : EuclideanSpace ℝ (Fin 2) | (q.1, u) ∈ O},
      dirDeriv (dirDeriv κ (EuclideanSpace.single i 1)) (EuclideanSpace.single j 1) u =
        dirDeriv (dirDeriv k (sliceDir i)) (sliceDir j) (q.1, u) := fun i j u hu => by
    exact (congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => T (EuclideanSpace.single j 1))
      (EventuallyEq.fderiv_eq (eventually_of_mem (hOs.mem_nhds hu) (e1 i)))).trans
      (dirDeriv_slice (dk (sm hk _) _ hu) _)
  have e3 : ∀ i j l, dirDeriv (dirDeriv (dirDeriv κ (EuclideanSpace.single i 1))
      (EuclideanSpace.single j 1)) (EuclideanSpace.single l 1) q.2 =
        dirDeriv (dirDeriv (dirDeriv k (sliceDir i)) (sliceDir j)) (sliceDir l) q := fun i j l =>
    (congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => T (EuclideanSpace.single l 1))
      (EventuallyEq.fderiv_eq (eventually_of_mem (hOs.mem_nhds hq) (e2 i j)))).trans
      (dirDeriv_slice (dk (sm (sm hk _) _) _ hq) _)
  have hd1 : ∀ i, dirDeriv k (sliceDir i) q = 0 := fun i => by
    have := e1 i q.2 hq
    simp only [dirDeriv, hcrit] at this
    simpa [dirDeriv] using this.symm
  refine ⟨hcrit, fun hz => ?_, fun w hw hw0 hT => ?_⟩
  · obtain ⟨i, j, hij⟩ := h2 hd1
    have := e2 i j q.2 hq
    rw [dirDeriv_dirDeriv_eq hκ, hz] at this
    exact hij this.symm
  · obtain ⟨i, c, hc, m, hwm⟩ : ∃ (i : Fin 2) (c : ℝ), c ≠ 0 ∧ ∃ m : ℝ,
        w = c • ∑ a, kernelCoeff i m a • EuclideanSpace.single a (1 : ℝ) := by
      by_cases h0 : w 0 = 0
      · refine ⟨1, w 1, fun h1 => hw ?_, 0, ?_⟩
        · ext k; fin_cases k <;> simp [h0, h1]
        · ext k; fin_cases k <;> simp [kernelCoeff, h0]
      · refine ⟨0, w 0, h0, w 1 / w 0, ?_⟩
        ext k
        fin_cases k <;> simp [Fin.sum_univ_two, kernelCoeff]
        field_simp
    set v := ∑ a, kernelCoeff i m a • EuclideanSpace.single a (1 : ℝ)
    have hv0 : fderiv ℝ (fderiv ℝ κ) q.2 v = 0 := by
      rw [hwm, map_smul] at hw0
      exact (smul_eq_zero.1 hw0).resolve_left hc
    have hvT : fderiv ℝ (fderiv ℝ (fderiv ℝ κ)) q.2 v v v = 0 := by
      rw [hwm] at hT
      simpa [hc] using hT
    refine h3 i m (Prod.ext (funext hd1) (Prod.ext (funext fun l => ?_) ?_))
    · have h := DFunLike.congr_fun hv0 (EuclideanSpace.single l 1)
      change ∑ a, kernelCoeff i m a * dirDeriv (dirDeriv k (sliceDir a)) (sliceDir l) q = 0
      have hs : ∀ a, dirDeriv (dirDeriv k (sliceDir a)) (sliceDir l) q =
          fderiv ℝ (fderiv ℝ κ) q.2 (EuclideanSpace.single a 1) (EuclideanSpace.single l 1) :=
        fun a => (e2 a l q.2 hq).symm.trans
          ((dirDeriv_dirDeriv_eq hκ _ _).trans (fderiv_fderiv_symm hκ _ _))
      simpa [hs, v] using h
    · change ∑ a, ∑ b, ∑ l, kernelCoeff i m a * kernelCoeff i m b * kernelCoeff i m l *
        dirDeriv (dirDeriv (dirDeriv k (sliceDir a)) (sliceDir b)) (sliceDir l) q = 0
      simp only [← e3, dirDeriv_thrice_eq hκ]
      simp only [v, Fin.sum_univ_two, map_add, map_smul, _root_.add_apply, _root_.smul_apply,
        smul_eq_mul] at hvT
      simp only [Fin.sum_univ_two]
      linear_combination hvT

end HandleCalculus.Gamma4
