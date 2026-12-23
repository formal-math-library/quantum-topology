/-
Sections annihilated by the Laplacian of the constant connection on the torus vanish.
-/
import Canon.Lemmas.InstantonFloer.Admissible.TorusModel
import Canon.Lemmas.InstantonFloer.Admissible.TorusPeriodic

/-!
# The Laplacian of the constant connection has no kernel

A periodic solution of the Laplace equation of the connection has covariant derivative zero, by
integration over a period, and a parallel section commutes with the curvature, so it is zero.
-/

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory
open InstantonWeb

noncomputable section

namespace InstantonFloer.Admissible.TorusModel

/-- The three equations of a periodic section annihilated by the Laplacian have no solution but
zero. -/
theorem eq_zero_of_equations {a b c : Coord 3 → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hc : ContDiff ℝ ∞ c) (pa : IsPeriodic a) (pb : IsPeriodic b) (pc : IsPeriodic c)
    (h₁ : ∀ z, pderiv 0 (pderiv 0 a) z + pderiv 1 (fun w => pderiv 1 a w + c w) z +
      pderiv 2 (pderiv 2 a) z + (pderiv 1 c z - a z) = 0)
    (h₂ : ∀ z, pderiv 0 (fun w => pderiv 0 b w + -c w) z + pderiv 1 (pderiv 1 b) z +
      pderiv 2 (pderiv 2 b) z + -(pderiv 0 c z + b z) = 0)
    (h₃ : ∀ z, pderiv 0 (fun w => pderiv 0 c w + b w) z +
      pderiv 1 (fun w => pderiv 1 c w + -a w) z + pderiv 2 (pderiv 2 c) z +
      ((pderiv 0 b z - c z) - (pderiv 1 a z + c z)) = 0)
    (z : Coord 3) : a z = 0 ∧ b z = 0 ∧ c z = 0 := by
  have A := fun μ => contDiff_pderiv ha μ
  have B := fun μ => contDiff_pderiv hb μ
  have C := fun μ => contDiff_pderiv hc μ
  set P₀ : Coord 3 → ℝ := fun w =>
    a w * pderiv 0 a w + b w * (pderiv 0 b w + -c w) + c w * (pderiv 0 c w + b w) with hP₀
  set P₁ : Coord 3 → ℝ := fun w =>
    a w * (pderiv 1 a w + c w) + b w * pderiv 1 b w + c w * (pderiv 1 c w + -a w) with hP₁
  set P₂ : Coord 3 → ℝ := fun w =>
    a w * pderiv 2 a w + b w * pderiv 2 b w + c w * pderiv 2 c w with hP₂
  set S : Coord 3 → ℝ := fun w =>
    pderiv 0 a w ^ 2 + (pderiv 0 b w + -c w) ^ 2 + (pderiv 0 c w + b w) ^ 2 +
    ((pderiv 1 a w + c w) ^ 2 + pderiv 1 b w ^ 2 + (pderiv 1 c w + -a w) ^ 2) +
    (pderiv 2 a w ^ 2 + pderiv 2 b w ^ 2 + pderiv 2 c w ^ 2) with hS
  have hdiv : ∀ w, S w = pderiv 0 P₀ w + pderiv 1 P₁ w + pderiv 2 P₂ w := by
    intro w
    simp (disch := fun_prop) only [hP₀, hP₁, hP₂, hS, pderiv_add', pderiv_mul', pderiv_neg']
    have e₁ := h₁ w
    have e₂ := h₂ w
    have e₃ := h₃ w
    simp (disch := fun_prop) only [pderiv_add', pderiv_neg'] at e₁ e₂ e₃
    linear_combination -(a w) * e₁ - b w * e₂ - c w * e₃
  have hP : ∀ (μ : Fin 3) (P : Coord 3 → ℝ), (P = P₀ ∨ P = P₁ ∨ P = P₂) → ∀ v,
      IntegrableOn (fun z => pderiv μ P (z + v)) {z : Coord 3 | ∀ i, z i ∈ Ico (0 : ℝ) 1} ∧
      ∫ z in {z : Coord 3 | ∀ i, z i ∈ Ico (0 : ℝ) 1}, pderiv μ P (z + v) = 0 := by
    intro μ P hP v
    have hd : ContDiff ℝ ∞ P ∧ IsPeriodic P := by
      refine ⟨?_, fun w j => ?_⟩
      · rcases hP with rfl | rfl | rfl <;> fun_prop
      · rcases hP with rfl | rfl | rfl <;>
          simp [hP₀, hP₁, hP₂, pa w j, pb w j, pc w j, pa.pderiv _ w j, pb.pderiv _ w j,
            pc.pderiv _ w j]
    exact ⟨Manifold.integrableOn_unitCube ((contDiff_pderiv hd.1 μ).continuous.comp (by fun_prop)),
      integral_pderiv_comp_add hd.1 hd.2 μ v⟩
  have hS0 : ∀ w, S w = 0 := by
    refine eq_zero_of_integral_cube (by fun_prop) (fun w => by positivity) fun v => ?_
    obtain ⟨i₀, e₀⟩ := hP 0 P₀ (.inl rfl) v
    obtain ⟨i₁, e₁⟩ := hP 1 P₁ (.inr (.inl rfl)) v
    obtain ⟨i₂, e₂⟩ := hP 2 P₂ (.inr (.inr rfl)) v
    simp only [hdiv]
    rw [integral_add ?_ i₂, integral_add i₀ i₁, e₀, e₁, e₂]
    · simp
    · exact i₀.add i₁
  have hpar : ∀ w, pderiv 0 a w = 0 ∧ pderiv 0 b w = c w ∧ pderiv 0 c w = -b w ∧
      pderiv 1 a w = -c w ∧ pderiv 1 c w = a w := by
    intro w
    have hs := hS0 w
    simp only [hS] at hs
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      nlinarith [sq_nonneg (pderiv 0 a w), sq_nonneg (pderiv 0 b w + -c w),
        sq_nonneg (pderiv 0 c w + b w), sq_nonneg (pderiv 1 a w + c w),
        sq_nonneg (pderiv 1 b w), sq_nonneg (pderiv 1 c w + -a w), sq_nonneg (pderiv 2 a w),
        sq_nonneg (pderiv 2 b w), sq_nonneg (pderiv 2 c w)]
  have hb0 : ∀ w, b w = 0 := by
    intro w
    have hsym : pderiv 1 (pderiv 0 a) w = pderiv 0 (pderiv 1 a) w := by
      have hd : DifferentiableAt ℝ (fderiv ℝ a) w :=
        (ha.fderiv_right (m := ∞) (by simp)).differentiable (by simp) w
      unfold pderiv
      rw [fderiv_clm_apply hd (differentiableAt_const _),
        fderiv_clm_apply hd (differentiableAt_const _)]
      simpa using ha.contDiffAt.isSymmSndFDerivAt
        (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top) _ _
    have e0 : pderiv 0 a = fun _ => (0 : ℝ) := funext fun u => (hpar u).1
    have e1 : pderiv 1 a = fun u => -c u := funext fun u => (hpar u).2.2.2.1
    rw [e0, e1, pderiv_neg', (hpar w).2.2.1] at hsym
    simpa [pderiv] using hsym.symm
  have hc0 : ∀ w, c w = 0 := fun w => by
    have := (hpar w).2.1
    rw [show b = fun _ => (0 : ℝ) from funext hb0] at this
    simpa [pderiv] using this.symm
  refine ⟨?_, hb0 z, hc0 z⟩
  have := (hpar z).2.2.2.2
  rw [show c = fun _ => (0 : ℝ) from funext hc0] at this
  simpa [pderiv] using this.symm

theorem entry_so3 (a b c : ℝ) :
    entry 2 1 (so3 a b c) = a ∧ entry 0 2 (so3 a b c) = b ∧ entry 1 0 (so3 a b c) = c := by
  simp [entry, so3, FlatModel.ofMatrix_apply]

theorem so3_eq_sum (a b c : ℝ) :
    so3 a b c = a • so3 1 0 0 + b • so3 0 1 0 + c • so3 0 0 1 := by
  simp [smul_so3, add_so3]

/-- The derivative of a family in `so(3)` is taken in the three entries. -/
theorem pderiv_so3 {f g h : Coord 3 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hh : ContDiff ℝ ∞ h) (μ : Fin 3) (z : Coord 3) :
    pderiv μ (fun w => so3 (f w) (g w) (h w)) z =
      so3 (pderiv μ f z) (pderiv μ g z) (pderiv μ h z) := by
  have d := fun (k : Coord 3 → ℝ) (hk : ContDiff ℝ ∞ k) (v : End3) =>
    ((hk.differentiable (by simp) z).hasFDerivAt.smul_const v)
  rw [show (fun w => so3 (f w) (g w) (h w)) = fun w =>
      f w • so3 1 0 0 + g w • so3 0 1 0 + h w • so3 0 0 1 from funext fun w => so3_eq_sum _ _ _,
    so3_eq_sum (pderiv μ f z), pderiv,
    (((d f hf (so3 1 0 0)).fun_add (d g hg (so3 0 1 0))).fun_add (d h hh (so3 0 0 1))).fderiv]
  rfl

variable {θ : FrameZeroForm atlas} (hθ : bundle.IsZeroForm θ)
include hθ

theorem zeroForm_eq_unfold {i : atlas.Index} {x : Coord 3} (hx : x ∈ atlas.domain i) :
    θ i x = unfold₀ θ x := by
  have h := hθ.2.2.2 i x (atlas.domain i ∩ atlas.domain x) id
    ⟨(atlas.isOpen_domain i).inter (atlas.isOpen_domain x), inter_subset_left, fun _ h => h.2,
      contDiffOn_id, fun _ _ => rfl⟩ x ⟨hx, self_mem_domain x⟩ (FlatModel.isFree_empty x)
  simpa [bundle, unfold₀] using h.symm

theorem contDiff_unfold : ContDiff ℝ ∞ (unfold₀ θ) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  have hn := (atlas.isOpen_domain z).mem_nhds (self_mem_domain z)
  refine ((hθ.1 z).contDiffAt hn).congr_of_eventuallyEq ?_
  filter_upwards [hn] with w hw
  exact (zeroForm_eq_unfold hθ hw).symm

theorem periodic_unfold (z : Coord 3) (j : Fin 3) :
    unfold₀ θ (z + EuclideanSpace.single j 1) = unfold₀ θ z := by
  set e := EuclideanSpace.single j (1 : ℝ)
  have hl : atlas.IsLift z (z + e : Coord 3) (Metric.ball z (1 / 2)) fun w => w + e :=
    ⟨Metric.isOpen_ball, subset_rfl, fun w hw => by
      show w + e ∈ Metric.ball (z + e) (1 / 2)
      simpa using hw,
      by fun_prop, fun w _ => Manifold.FlatTorus.proj_add_single_one w j⟩
  have h := hθ.2.2.2 z (z + e : Coord 3) _ _ hl z (self_mem_domain z) (FlatModel.isFree_empty z)
  simpa [bundle, unfold₀] using h

/-- A section annihilated by the Laplacian of the constant connection is zero. -/
theorem eq_zero_of_covAdjoint_covDeriv
    (h : ∀ i, ∀ x ∈ atlas.domain i, covAdjoint metric connection (covDeriv connection θ) i x = 0) :
    θ = 0 := by
  set T := unfold₀ θ with hT
  have hTs : ContDiff ℝ ∞ T := contDiff_unfold hθ
  set a := fun w => entry 2 1 (T w) with ha
  set b := fun w => entry 0 2 (T w) with hb
  set c := fun w => entry 1 0 (T w) with hc
  have hskew : ∀ w, T w = so3 (a w) (b w) (c w) := fun w => eq_so3_of_star (hθ.2.2.1 w w)
  have dT : ∀ w, DifferentiableAt ℝ T w := hTs.differentiable (by simp)
  have dT₂ : ∀ μ w, DifferentiableAt ℝ (pderiv μ T) w := fun μ =>
    ((hTs.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).differentiable (by simp)
  have hcov : ∀ (i : atlas.Index) (μ : Fin 3), ∀ y ∈ atlas.domain i, covDeriv connection θ i y μ =
      pderiv μ T y + (components μ * T y - T y * components μ) := by
    intro i μ y hy
    have e : θ i =ᶠ[𝓝 y] T := by
      filter_upwards [(atlas.isOpen_domain i).mem_nhds hy] with w hw
      exact zeroForm_eq_unfold hθ hw
    simp [covDeriv, connection_apply hy, e.eq_of_nhds, pderiv, e.fderiv_eq]
  have sa : ContDiff ℝ ∞ a := (entry 2 1).contDiff.comp hTs
  have sb : ContDiff ℝ ∞ b := (entry 0 2).contDiff.comp hTs
  have sc : ContDiff ℝ ∞ c := (entry 1 0).contDiff.comp hTs
  have A := fun μ => contDiff_pderiv sa μ
  have B := fun μ => contDiff_pderiv sb μ
  have C := fun μ => contDiff_pderiv sc μ
  have eT : T = fun w => so3 (a w) (b w) (c w) := funext hskew
  have hp : ∀ μ w, pderiv μ T w = so3 (pderiv μ a w) (pderiv μ b w) (pderiv μ c w) := fun μ w => by
    rw [eT]
    exact pderiv_so3 sa sb sc μ w
  have hp₂ : ∀ ν μ w, pderiv ν (pderiv μ T) w = so3 (pderiv ν (pderiv μ a) w)
      (pderiv ν (pderiv μ b) w) (pderiv ν (pderiv μ c) w) := fun ν μ w => by
    rw [show pderiv μ T = _ from funext (hp μ)]
    exact pderiv_so3 (A μ) (B μ) (C μ) ν w
  have hder : ∀ μ w,
      pderiv μ (fun u => pderiv μ T u + (components μ * T u - T u * components μ)) w =
      pderiv μ (pderiv μ T) w + (components μ * pderiv μ T w - pderiv μ T w * components μ) := by
    intro μ w
    have h₁ := (dT₂ μ w).hasFDerivAt
    have h₂ := (dT w).hasFDerivAt
    rw [pderiv, (h₁.fun_add ((h₂.const_mul (components μ)).fun_sub
      (h₂.mul_const' (components μ)))).fderiv]
    simp [pderiv]
  have heq : ∀ w, ∑ μ, (pderiv μ (pderiv μ T) w +
      (components μ * pderiv μ T w - pderiv μ T w * components μ) +
      (components μ * (pderiv μ T w + (components μ * T w - T w * components μ)) -
        (pderiv μ T w + (components μ * T w - T w * components μ)) * components μ)) = 0 := by
    intro w
    have hn := (atlas.isOpen_domain w).mem_nhds (self_mem_domain w)
    have e : ∀ μ, raised metric (covDeriv connection θ) w μ =ᶠ[𝓝 w]
        fun u => pderiv μ T u + (components μ * T u - T u * components μ) := by
      intro μ
      filter_upwards [hn] with u hu
      exact (raised_metric _ w μ u).trans (hcov w μ u hu)
    have h0 := h w w (self_mem_domain w)
    have hd : ∀ μ, pderiv μ (raised metric (covDeriv connection θ) w μ) w =
        pderiv μ (pderiv μ T) w + (components μ * pderiv μ T w - pderiv μ T w * components μ) :=
      fun μ => by rw [pderiv, (e μ).fderiv_eq, ← hder μ w]; rfl
    have hr : ∀ μ, raised metric (covDeriv connection θ) w μ w =
        pderiv μ T w + (components μ * T w - T w * components μ) :=
      fun μ => (raised_metric _ w μ w).trans (hcov w μ w (self_mem_domain w))
    have hg : metric.gram w w = 1 := rfl
    simpa [covAdjoint, hd, hr, hg, connection_apply (self_mem_domain w)] using h0
  have he : ∀ w, so3 _ _ _ = so3 0 0 0 := fun w => by
    have h0 := heq w
    simp only [Fin.sum_univ_three, components, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, hp₂, hp, hskew w, bracket_so3, add_so3] at h0
    exact h0.trans so3_zero.symm
  have key := eq_zero_of_equations sa sb sc (fun z j => by simp [ha, periodic_unfold hθ z j, hT])
    (fun z j => by simp [hb, periodic_unfold hθ z j, hT])
    (fun z j => by simp [hc, periodic_unfold hθ z j, hT])
    (fun w => by
      simp (disch := fun_prop) only [pderiv_add']
      linarith [(so3_injective (he w)).1])
    (fun w => by
      simp (disch := fun_prop) only [pderiv_add', pderiv_neg']
      linarith [(so3_injective (he w)).2.1])
    (fun w => by
      simp (disch := fun_prop) only [pderiv_add', pderiv_neg']
      linarith [(so3_injective (he w)).2.2])
  funext i x
  by_cases hx : x ∈ atlas.domain i
  · rw [zeroForm_eq_unfold hθ hx, ← hT, hskew x, (key x).1, (key x).2.1, (key x).2.2, so3_zero]
    rfl
  · exact hθ.2.1 i x hx

omit hθ

/-- The adjoint is additive on forms smooth in a chart. -/
theorem covAdjoint_eq_sub {b b' d : FrameOneForm atlas} {i : atlas.Index} {x : Coord 3}
    (hx : x ∈ atlas.domain i)
    (hb : ∀ μ, ContDiffOn ℝ ∞ (fun y => b i y μ) (atlas.domain i))
    (hb' : ∀ μ, ContDiffOn ℝ ∞ (fun y => b' i y μ) (atlas.domain i))
    (hd : ∀ y ∈ atlas.domain i, ∀ μ, d i y μ = b i y μ - b' i y μ) :
    covAdjoint metric connection d i x =
      covAdjoint metric connection b i x - covAdjoint metric connection b' i x := by
  have hn := (atlas.isOpen_domain i).mem_nhds hx
  have key : ∀ μ, pderiv μ (raised metric d i μ) x =
      pderiv μ (raised metric b i μ) x - pderiv μ (raised metric b' i μ) x := by
    intro μ
    have er : ∀ c : FrameOneForm atlas, raised metric c i μ = fun y => c i y μ :=
      fun c => funext fun y => raised_metric c i μ y
    have e : (fun y => d i y μ) =ᶠ[𝓝 x] fun y => b i y μ - b' i y μ := by
      filter_upwards [hn] with y hy
      exact hd y hy μ
    rw [er, er, er, pderiv, e.fderiv_eq,
      fderiv_fun_sub (((hb μ).contDiffAt hn).differentiableAt (by simp))
        (((hb' μ).contDiffAt hn).differentiableAt (by simp))]
    rfl
  simp only [covAdjoint, gram_metric, raised_metric, Matrix.det_one, Real.sqrt_one, inv_one,
    one_smul, key, hd x hx, Fin.sum_univ_three, mul_sub, sub_mul]
  abel

/-- The difference of two sections is a section. -/
theorem isZeroForm_sub {θ θ' : FrameZeroForm atlas} (h : bundle.IsZeroForm θ)
    (h' : bundle.IsZeroForm θ') : bundle.IsZeroForm fun i x => θ i x - θ' i x :=
  ⟨fun i => (h.1 i).sub (h'.1 i), fun i x hx => by
      show θ i x - θ' i x = 0
      rw [h.2.1 i x hx, h'.2.1 i x hx, sub_zero],
    fun i x => by
      show star (θ i x - θ' i x) = -(θ i x - θ' i x)
      refine (star_sub (R := End3) (θ i x) (θ' i x)).trans ?_
      rw [h.2.2.1, h'.2.2.1]
      abel,
    fun i j U ψ hl r hr hf => by
      show (θ j (ψ r) - θ' j (ψ r)) * _ = _ * (θ i r - θ' i r)
      rw [sub_mul, mul_sub, h.2.2.2 i j U ψ hl r hr hf, h'.2.2.2 i j U ψ hl r hr hf]⟩

theorem covDeriv_sub {θ θ' : FrameZeroForm atlas} (h : bundle.IsZeroForm θ)
    (h' : bundle.IsZeroForm θ') {i : atlas.Index} {x : Coord 3} (hx : x ∈ atlas.domain i)
    (μ : Fin 3) :
    covDeriv connection (fun i x => θ i x - θ' i x) i x μ =
      covDeriv connection θ i x μ - covDeriv connection θ' i x μ := by
  have hn := (atlas.isOpen_domain i).mem_nhds hx
  simp only [covDeriv, pderiv, mul_sub, sub_mul,
    fderiv_fun_sub (((h.1 i).contDiffAt hn).differentiableAt (by simp))
      (((h'.1 i).contDiffAt hn).differentiableAt (by simp)), sub_apply]
  abel

theorem contDiffOn_covDeriv {θ : FrameZeroForm atlas} (h : bundle.IsZeroForm θ) (i : atlas.Index)
    (μ : Fin 3) : ContDiffOn ℝ ∞ (fun y => covDeriv connection θ i y μ) (atlas.domain i) := by
  have hc := isConnection_connection.1 i μ
  exact (((h.1 i).fderiv_of_isOpen (atlas.isOpen_domain i) (by simp)).clm_apply
    contDiffOn_const).add ((hc.mul (h.1 i)).sub ((h.1 i).mul hc))

/-- The Laplacian determines a section. -/
theorem eq_of_laplacian_eq {θ θ' : FrameZeroForm atlas} (h : bundle.IsZeroForm θ)
    (h' : bundle.IsZeroForm θ')
    (he : ∀ i, ∀ x ∈ atlas.domain i, covAdjoint metric connection (covDeriv connection θ) i x =
      covAdjoint metric connection (covDeriv connection θ') i x) : θ = θ' := by
  have h0 := eq_zero_of_covAdjoint_covDeriv (isZeroForm_sub h h') fun i x hx => by
    rw [covAdjoint_eq_sub hx (contDiffOn_covDeriv h i) (contDiffOn_covDeriv h' i)
      (fun y hy μ => covDeriv_sub h h' hy μ), he i x hx, sub_self]
  funext i x
  exact sub_eq_zero.1 (congrFun (congrFun h0 i) x)

/-- A form has one part annihilated by the adjoint that differs from it by an exact form. -/
theorem eq_of_exact_difference {b c c' : FrameOneForm atlas} {θ θ' : FrameZeroForm atlas}
    (hc : bundle.IsOneForm c) (hc' : bundle.IsOneForm c') (hθ : bundle.IsZeroForm θ)
    (hθ' : bundle.IsZeroForm θ')
    (h : ∀ i, ∀ x ∈ atlas.domain i, (∀ μ, c i x μ = b i x μ - covDeriv connection θ i x μ) ∧
      covAdjoint metric connection c i x = 0)
    (h' : ∀ i, ∀ x ∈ atlas.domain i, (∀ μ, c' i x μ = b i x μ - covDeriv connection θ' i x μ) ∧
      covAdjoint metric connection c' i x = 0) : c = c' := by
  have e := eq_of_laplacian_eq hθ hθ' fun i x hx => by
    have hd : ∀ y ∈ atlas.domain i, ∀ μ,
        covDeriv connection (fun i x => θ i x - θ' i x) i y μ = c' i y μ - c i y μ :=
      fun y hy μ => by
      rw [covDeriv_sub hθ hθ' hy, (h i y hy).1, (h' i y hy).1]
      abel
    have h1 := covAdjoint_eq_sub hx (hc'.1 i) (hc.1 i) hd
    rw [(h i x hx).2, (h' i x hx).2, covAdjoint_eq_sub hx (contDiffOn_covDeriv hθ i)
      (contDiffOn_covDeriv hθ' i) (fun y hy μ => covDeriv_sub hθ hθ' hy μ), sub_zero] at h1
    exact sub_eq_zero.1 h1
  subst e
  funext i x μ
  by_cases hx : x ∈ atlas.domain i
  · rw [(h i x hx).1, (h' i x hx).1]
  · rw [hc.2.1 i x hx, hc'.2.1 i x hx]

end InstantonFloer.Admissible.TorusModel
