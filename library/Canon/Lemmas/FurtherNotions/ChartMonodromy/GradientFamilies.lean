/-
Automorphisms of a holomorphic function which move the points along its gradient.
-/
import Canon.FurtherTheory.LagrangianFloer.LagrangianChart
import Canon.Lemmas.TopologicalTheories.SkeinFloer.HolomorphicTools
import Canon.Lemmas.TopologicalTheories.SkeinFloer.MorseBottNormalForm
import Canon.Lemmas.FurtherNotions.ChartMonodromy.DegenerateIsometries
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.SpecialFunctions.Bernstein

/-!
# Automorphisms of a function along its gradient

Near a critical point two automorphisms of a holomorphic function which move the points along its
gradient are joined by such automorphisms if they have the same determinant.
-/

noncomputable section

namespace FurtherNotions.ChartMonodromy

/-!
### Polynomial paths in open sets

Two points of an open subset of a complex normed space which are joined by a path in it are joined
by a polynomial path: Bernstein's polynomials approximate the path and have the same end points.

#### Main results

* `FurtherNotions.ChartMonodromy.exists_analytic_path`.
-/

section AnalyticPaths

open Set Filter Topology unitInterval

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {W : Set V} {x y : V}

/-- Points joined in an open set are joined in it by the restriction of an entire function. -/
theorem exists_analytic_path (hW : IsOpen W) (h : JoinedIn W x y) :
    ∃ γ : ℂ → V, (∀ s, AnalyticAt ℂ γ s) ∧ γ 0 = x ∧ γ 1 = y ∧
      ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ W := by
  let p : C(I, V) := h.somePath.toContinuousMap
  have hev : ∀ᶠ m : ℕ in atTop, MapsTo (bernsteinApproximation m p) univ W :=
    (bernsteinApproximation_uniform p).eventually
      ((ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ hW).mem_nhds
        fun t _ => h.somePath_mem t)
  obtain ⟨m, hm, hm0⟩ := (hev.and (eventually_ne_atTop 0)).exists
  let γ : ℂ → V := fun s => ∑ k : Fin (m + 1),
    ((m.choose k : ℂ) * s ^ (k : ℕ) * (1 - s) ^ (m - k)) • p (bernstein.z k)
  have hγ : ∀ t : I, γ (t : ℝ) = bernsteinApproximation m p t := fun t => by
    rw [bernsteinApproximation.apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [bernstein_apply, ← Complex.coe_smul]
    push_cast
    rfl
  refine ⟨γ, fun s => ?_, ?_, ?_, fun t ht => hγ ⟨t, ht⟩ ▸ hm (mem_univ _)⟩
  · exact Finset.analyticAt_fun_sum _ fun k _ => by fun_prop
  · simpa [p] using hγ 0
  · simpa [p, hm0] using hγ 1

end AnalyticPaths

/-!
### The implicit function theorem along a compact set

Let `Ψ` be a holomorphic function of two variables with `Ψ (z, 0) = 0` for the points `z` of a
compact set `K`, whose derivative in the second variable is invertible there.  Then the equation
`Ψ (z, u z) = 0` has a holomorphic solution `u` near `K` which vanishes on `K`, and it has no other
small solutions.

#### Main results

* `FurtherNotions.ChartMonodromy.exists_implicit`.
-/

section CompactImplicit

open Set Filter Topology

variable {Z F : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- The implicit function theorem along a compact set `K`. -/
theorem exists_implicit {Ψ : Z × F → F} {K : Set Z} (hK : IsCompact K)
    (hΨ : ∀ z ∈ K, AnalyticAt ℂ Ψ (z, 0)) (h0 : ∀ z ∈ K, Ψ (z, 0) = 0)
    (hd : ∀ z ∈ K, ∃ L : F ≃L[ℂ] F, HasFDerivAt (fun σ => Ψ (z, σ)) (L : F →L[ℂ] F) 0) :
    ∃ u : Z → F, ∀ z ∈ K, AnalyticAt ℂ u z ∧ (∀ᶠ y in 𝓝 z, Ψ (y, u y) = 0) ∧
      ∀ᶠ w in 𝓝 (z, 0), Ψ w = 0 → u w.1 = w.2 := by
  let Θ : Z × F → Z × F := fun w => (w.1, Ψ w)
  have hΘ : ∀ z ∈ K, AnalyticAt ℂ Θ (z, 0) := fun z hz => analyticAt_fst.prod (hΨ z hz)
  have hder : ∀ z ∈ K, ∃ i : (Z × F) ≃L[ℂ] Z × F,
      HasFDerivAt Θ (i : Z × F →L[ℂ] Z × F) (z, 0) := fun z hz => by
    obtain ⟨L, hL⟩ := hd z hz
    have hD := (hΨ z hz).differentiableAt.hasFDerivAt
    have hDL : (fderiv ℂ Ψ (z, 0)).comp (ContinuousLinearMap.inr ℂ Z F) = L :=
      (hD.comp (0 : F) (hasFDerivAt_prodMk_right z 0)).unique hL
    refine ⟨(ContinuousLinearEquiv.refl ℂ Z).skewProd L
      ((fderiv ℂ Ψ (z, 0)).comp (ContinuousLinearMap.inl ℂ Z F)),
      (hasFDerivAt_fst.prodMk hD).congr_fderiv ?_⟩
    refine ContinuousLinearMap.ext fun w => Prod.ext rfl ?_
    have h1 : fderiv ℂ Ψ (z, 0) w = fderiv ℂ Ψ (z, 0) (w.1, 0) + fderiv ℂ Ψ (z, 0) (0, w.2) := by
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    have h2 : fderiv ℂ Ψ (z, 0) (0, w.2) = L w.2 := DFunLike.congr_fun hDL w.2
    rw [h2, add_comm] at h1
    exact h1
  have hloc : ∀ z ∈ K, ∀ V ∈ 𝓝 (z, (0 : F)), ∃ e : OpenPartialHomeomorph (Z × F) (Z × F),
      (z, 0) ∈ e.source ∧ e.source ⊆ V ∧ (e : Z × F → Z × F) = Θ ∧
        AnalyticOnNhd ℂ e.symm e.target := fun z hz V hV => by
    obtain ⟨i, hi⟩ := hder z hz
    obtain ⟨e, h₁, h₂, h₃, -, h₄, -⟩ :=
      FarTopology.SkeinFloer.exists_biholomorphism (hΘ z hz) hi hV
    exact ⟨e, h₁, h₂, h₃, h₄⟩
  obtain ⟨V, hV, hinj⟩ := Set.InjOn.exists_mem_nhdsSet (f := Θ) (s := (fun z => (z, (0 : F))) '' K)
    (by
      rintro _ ⟨z, -, rfl⟩ _ ⟨z', -, rfl⟩ h
      exact congrArg (fun z => (z, (0 : F))) (congrArg Prod.fst h))
    (hK.image (by fun_prop)) (by rintro _ ⟨z, hz, rfl⟩; exact (hΘ z hz).continuousAt) (by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨e, h₁, -, h₃, -⟩ := hloc z hz univ univ_mem
      exact ⟨e.source, e.open_source.mem_nhds h₁, h₃ ▸ e.injOn⟩)
  have hVz : ∀ z ∈ K, V ∈ 𝓝 (z, (0 : F)) := fun z hz =>
    mem_nhdsSet_iff_forall.1 hV _ (mem_image_of_mem _ hz)
  have huniq : ∀ z σ σ', (z, σ) ∈ V → Ψ (z, σ) = 0 → (z, σ') ∈ V → Ψ (z, σ') = 0 → σ = σ' :=
    fun z σ σ' h₁ h₂ h₃ h₄ =>
      congrArg Prod.snd (hinj h₁ h₃ (Prod.ext rfl (h₂.trans h₄.symm)))
  classical
  let u : Z → F := fun z => if h : ∃ σ, (z, σ) ∈ V ∧ Ψ (z, σ) = 0 then h.choose else 0
  have hu : ∀ z σ, (z, σ) ∈ V → Ψ (z, σ) = 0 → u z = σ := fun z σ h₁ h₂ => by
    have h : ∃ σ, (z, σ) ∈ V ∧ Ψ (z, σ) = 0 := ⟨σ, h₁, h₂⟩
    rw [show u z = h.choose from dif_pos h]
    exact huniq z _ _ h.choose_spec.1 h.choose_spec.2 h₁ h₂
  refine ⟨u, fun z hz => ?_⟩
  obtain ⟨e, h₁, h₂, h₃, h₄⟩ := hloc z hz V (hVz z hz)
  have hez : e (z, 0) = (z, 0) := by rw [h₃]; exact Prod.ext rfl (h0 z hz)
  have htar : (z, (0 : F)) ∈ e.target := hez ▸ e.map_source h₁
  have hev : ∀ᶠ y in 𝓝 z, (y, (0 : F)) ∈ e.target :=
    (Continuous.prodMk_left (0 : F)).continuousAt.eventually (e.open_target.eventually_mem htar)
  have hsol : ∀ᶠ y in 𝓝 z, u y = (e.symm (y, 0)).2 ∧ Ψ (y, u y) = 0 := hev.mono fun y hy => by
    have h5 : Θ (e.symm (y, 0)) = (y, 0) := h₃ ▸ e.right_inv hy
    have h6 : (e.symm (y, 0)).1 = y := congrArg Prod.fst h5
    have h7 : e.symm (y, 0) = (y, (e.symm (y, 0)).2) := Prod.ext h6 rfl
    have h8 : Ψ (y, (e.symm (y, 0)).2) = 0 := h7 ▸ congrArg Prod.snd h5
    have h9 : u y = (e.symm (y, 0)).2 := hu y _ (h7 ▸ h₂ (e.map_target hy)) h8
    exact ⟨h9, h9 ▸ h8⟩
  refine ⟨?_, hsol.mono fun _ h => h.2, ?_⟩
  · refine AnalyticAt.congr ?_ (hsol.mono fun _ h => h.1.symm)
    exact analyticAt_snd.comp (AnalyticAt.comp (f := fun y : Z => (y, (0 : F))) (h₄ _ htar)
      (analyticAt_id.prod analyticAt_const))
  · filter_upwards [hVz z hz] with w hw h
    exact hu w.1 w.2 hw h

end CompactImplicit

/-!
### The remainder of order two

#### Main definitions

* `FurtherNotions.ChartMonodromy.hessian f x`: the matrix of the second partial derivatives.

#### Main results

* `FurtherNotions.ChartMonodromy.hasFDerivAt_differential`: it is the derivative of the gradient.
* `FurtherNotions.ChartMonodromy.exists_taylor`: Taylor's formula with a remainder of order two, a
  quadratic form which depends holomorphically on both points.
-/

section TaylorRemainder

open Set Filter Topology Metric Matrix FurtherTheory.LagrangianFloer

open scoped Matrix.Norms.Operator

variable {n : ℕ} {f : Coord n → ℂ} {x : Coord n}

/-- The second partial derivatives of a function. -/
def hessian (f : Coord n → ℂ) (x : Coord n) : Matrix (Fin n) (Fin n) ℂ :=
  of fun i j => fderiv ℂ (fderiv ℂ f) x (Pi.single i 1) (Pi.single j 1)

/-- A linear form is the scalar product with the vector of its values at the standard basis. -/
theorem apply_eq_dotProduct (l : Coord n →L[ℂ] ℂ) (v : Coord n) :
    l v = (fun i => l (Pi.single i 1)) ⬝ᵥ v := by
  refine (l.toLinearMap.pi_apply_eq_sum_univ v).trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [smul_eq_mul, mul_comm, show (fun j => if i = j then (1 : ℂ) else 0) = Pi.single i 1 from
    funext fun j => by simp [Pi.single_apply, eq_comm]]
  rfl

/-- The matrix of the second partial derivatives is symmetric. -/
theorem transpose_hessian (hf : AnalyticAt ℂ f x) : (hessian f x)ᵀ = hessian f x := by
  ext i j
  exact ((hf.contDiffAt (n := 2)).isSymmSndFDerivAt (by simp)).eq _ _

/-- The second derivative is the bilinear form of the matrix of the second partial derivatives. -/
theorem fderiv_fderiv_apply (hf : AnalyticAt ℂ f x) (v w : Coord n) :
    fderiv ℂ (fderiv ℂ f) x v w = (hessian f x *ᵥ v) ⬝ᵥ w := by
  rw [apply_eq_dotProduct]
  congr 1
  funext i
  rw [((hf.contDiffAt (n := 2)).isSymmSndFDerivAt (by simp)).eq, apply_eq_dotProduct]
  rfl

/-- The derivative of the differential is the matrix of the second partial derivatives. -/
theorem hasFDerivAt_differential (hf : AnalyticAt ℂ f x) :
    HasFDerivAt (differential f) (LinearMap.toContinuousLinearMap (hessian f x).toLin') x := by
  refine hasFDerivAt_pi'' fun i => ?_
  have h := (ContinuousLinearMap.apply ℂ ℂ (Pi.single i 1 : Coord n)).hasFDerivAt.comp x
    hf.fderiv.differentiableAt.hasFDerivAt
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  change fderiv ℂ (fderiv ℂ f) x v (Pi.single i 1) = (hessian f x *ᵥ v) i
  rw [fderiv_fderiv_apply hf, dotProduct_single_one]

/-- The differential of an analytic function is analytic. -/
theorem analyticAt_differential (hf : AnalyticAt ℂ f x) : AnalyticAt ℂ (differential f) x :=
  analyticAt_pi_iff.2 fun i =>
    ((ContinuousLinearMap.apply ℂ ℂ (Pi.single i 1 : Coord n)).analyticAt _).comp hf.fderiv

/-- A matrix which depends analytically on a point, for the operator norm. -/
theorem analyticAt_of {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {A : X → Fin n → Fin n → ℂ} {z : X} (hA : AnalyticAt ℂ A z) :
    AnalyticAt ℂ (fun p => of (A p)) z := by
  let l : (Fin n → Fin n → ℂ) →L[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    LinearMap.toContinuousLinearMap (ofLinearEquiv ℂ).toLinearMap
  exact (l.analyticAt _).comp hA

/-- **Taylor's formula** with a remainder of order two. -/
theorem exists_taylor (hf : AnalyticAt ℂ f x) :
    ∃ R : Coord n × Coord n → Matrix (Fin n) (Fin n) ℂ, AnalyticAt ℂ R (x, 0) ∧
      (2 : ℂ) • R (x, 0) = hessian f x ∧ ∀ᶠ w in 𝓝 (x, 0), (R w)ᵀ = R w ∧
        f (w.1 + w.2) = f w.1 + differential f w.1 ⬝ᵥ w.2 + w.2 ⬝ᵥ R w *ᵥ w.2 := by
  let F : Coord n × Coord n → ℂ := fun p =>
    f (x + p.1 + p.2) - f (x + p.1) - fderiv ℂ f (x + p.1) p.2
  let l₁ := ContinuousLinearMap.fst ℂ (Coord n) (Coord n)
  let l₂ := ContinuousLinearMap.snd ℂ (Coord n) (Coord n)
  let L : Coord n × Coord n → Coord n × Coord n →L[ℂ] ℂ := fun p =>
    (fderiv ℂ f (x + p.1 + p.2)).comp (l₁ + l₂) - (fderiv ℂ f (x + p.1)).comp l₁ -
      ((fderiv ℂ f (x + p.1)).comp l₂ + ((fderiv ℂ (fderiv ℂ f) (x + p.1)).comp l₁).flip p.2)
  have hd₁ : ∀ p, HasFDerivAt (fun p : Coord n × Coord n => x + p.1) l₁ p := fun p =>
    hasFDerivAt_fst.const_add x
  have hd₂ : ∀ p, HasFDerivAt (fun p : Coord n × Coord n => x + p.1 + p.2) (l₁ + l₂) p := fun p =>
    (hd₁ p).add hasFDerivAt_snd
  have hev : ∀ᶠ p : Coord n × Coord n in 𝓝 0,
      AnalyticAt ℂ f (x + p.1) ∧ AnalyticAt ℂ f (x + p.1 + p.2) := by
    have h := hf.eventually_analyticAt
    refine Filter.Eventually.and ?_ ?_
    · exact (hd₁ 0).continuousAt.eventually (by simpa using h)
    · exact (hd₂ 0).continuousAt.eventually (by simpa using h)
  have hFL : ∀ p : Coord n × Coord n, AnalyticAt ℂ f (x + p.1) → AnalyticAt ℂ f (x + p.1 + p.2) →
      AnalyticAt ℂ F p ∧ HasFDerivAt F (L p) p := fun p h₁ h₂ => by
    have ha₁ : AnalyticAt ℂ (fun p : Coord n × Coord n => x + p.1) p :=
      analyticAt_const.add analyticAt_fst
    have ha₂ : AnalyticAt ℂ (fun p : Coord n × Coord n => x + p.1 + p.2) p :=
      ha₁.add analyticAt_snd
    refine ⟨((h₂.comp_of_eq ha₂ rfl).sub (h₁.comp_of_eq ha₁ rfl)).sub
      (((ContinuousLinearMap.id ℂ (Coord n →L[ℂ] ℂ)).analyticAt_bilinear _).comp
        ((h₁.fderiv.comp_of_eq ha₁ rfl).prod analyticAt_snd)), ?_⟩
    exact ((h₂.differentiableAt.hasFDerivAt.comp p (hd₂ p)).sub
      (h₁.differentiableAt.hasFDerivAt.comp p (hd₁ p))).sub
        ((h₁.fderiv.differentiableAt.hasFDerivAt.comp p (hd₁ p)).clm_apply hasFDerivAt_snd)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hL0 : ∀ p : Coord n × Coord n, p.2 = 0 → L p = 0 := fun p hp => by
    ext v <;> simp [L, l₁, l₂, hp]
  obtain ⟨M, hM, hMs, hM0, hMF⟩ := FarTopology.SkeinFloer.MorseBott.exists_quadratic_form
    (F := F) (r := r) (c := 0) (fun p hp => (hFL p (hball p hp).1 (hball p hp).2).1)
    fun p hp h0 => ⟨by simp [F, h0], by
      rw [(hFL p (hball p hp).1 (hball p hp).2).2.fderiv, hL0 p h0]⟩
  -- the second derivatives of `F` in the second variable are those of `f`
  have hFf : ∀ a b : Coord n, fderiv ℂ (fderiv ℂ F) 0 (0, a) (0, b) =
      fderiv ℂ (fderiv ℂ f) x a b := fun a b => by
    have hF0 : AnalyticAt ℂ F 0 := (hFL 0 (by simpa using hf) (by simpa using hf)).1
    have h₁ := (ContinuousLinearMap.apply ℂ ℂ ((0, b) : Coord n × Coord n)).hasFDerivAt.comp
      (0 : Coord n × Coord n) hF0.fderiv.differentiableAt.hasFDerivAt
    have hx₁ : HasFDerivAt (fderiv ℂ f) (fderiv ℂ (fderiv ℂ f) x)
        (x + (0 : Coord n × Coord n).1) := by
      simpa using hf.fderiv.differentiableAt.hasFDerivAt
    have hx₂ : HasFDerivAt (fderiv ℂ f) (fderiv ℂ (fderiv ℂ f) x)
        (x + (0 : Coord n × Coord n).1 + (0 : Coord n × Coord n).2) := by
      simpa using hf.fderiv.differentiableAt.hasFDerivAt
    have h₂ := ((ContinuousLinearMap.apply ℂ ℂ b).hasFDerivAt.comp (0 : Coord n × Coord n)
      (hx₂.comp (0 : Coord n × Coord n) (hd₂ 0))).sub
        ((ContinuousLinearMap.apply ℂ ℂ b).hasFDerivAt.comp (0 : Coord n × Coord n)
          (hx₁.comp (0 : Coord n × Coord n) (hd₁ 0)))
    have h₃ := h₁.unique (h₂.congr_of_eventuallyEq (hev.mono fun p hp => by
      change fderiv ℂ F p (0, b) = fderiv ℂ f (x + p.1 + p.2) b - fderiv ℂ f (x + p.1) b
      rw [(hFL p hp.1 hp.2).2.fderiv]
      simp [L, l₁, l₂]))
    simpa [l₁, l₂] using DFunLike.congr_fun h₃ (0, a)
  have hshift : AnalyticAt ℂ (fun w : Coord n × Coord n => (w.1 - x, w.2)) (x, 0) :=
    (analyticAt_fst.sub analyticAt_const).prod analyticAt_snd
  have h0 : ((x, 0) : Coord n × Coord n).1 - x = 0 := sub_self x
  refine ⟨fun w => of fun i j => M i j (w.1 - x, w.2), ?_, ?_, ?_⟩
  · exact analyticAt_of (analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 fun j =>
      (hM i j 0 (mem_ball_self hr)).comp_of_eq hshift (Prod.ext h0 rfl))
  · ext i j
    change 2 * M i j (x - x, 0) = fderiv ℂ (fderiv ℂ f) x (Pi.single i 1) (Pi.single j 1)
    rw [sub_self, Prod.mk_zero_zero, hM0, hFf, mul_div_cancel₀ _ two_ne_zero]
  · have hw : ∀ᶠ w : Coord n × Coord n in 𝓝 (x, 0), (w.1 - x, w.2) ∈ ball 0 r :=
      hshift.continuousAt.eventually (isOpen_ball.mem_nhds (by simpa using hr))
    filter_upwards [hw] with w hw
    refine ⟨ext fun i j => hMs j i _ hw, ?_⟩
    have h := hMF _ hw
    simp only [F, add_sub_cancel] at h
    rw [show fderiv ℂ f w.1 w.2 = differential f w.1 ⬝ᵥ w.2 from apply_eq_dotProduct _ _] at h
    have h' : w.2 ⬝ᵥ (of fun i j => M i j (w.1 - x, w.2)) *ᵥ w.2 =
        ∑ i, ∑ j, w.2 i * w.2 j * M i j (w.1 - x, w.2) := by
      simp only [dotProduct, mulVec, of_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h']
    linear_combination h

end TaylorRemainder

/-!
### Automorphisms of a function along its gradient

Let `f` be a holomorphic function with a critical point `x`.  The maps `q ↦ q + A q ∇f(q)` near `x`,
for a holomorphic matrix `A`, fix the critical points.  If such a map preserves `f`, then its
derivative at `x` has the determinant `1` or `-1`, and two of them with the same determinant are
joined by a holomorphic family of such automorphisms.

Proof: the derivatives at `x` are isometries of the Hessian, and are joined as such.  With a
remainder `R` in Taylor's formula the matrix `C + Cᵀ + 2 Cᵀ R C` describes the change of `f` by
`q ↦ q + C ∇f(q)`; the equation which says that this matrix is a combination of those at the ends is
solved near the path by the implicit function theorem.

#### Main definitions

* `FurtherNotions.ChartMonodromy.moveDefect`: the matrix which describes the change of the function.

#### Main results

* `FurtherNotions.ChartMonodromy.hasFDerivAt_add_mulVec`: the derivative `1 + A x * hessian f x`.
* `FurtherNotions.ChartMonodromy.det_fderiv_eq_one_or_neg_one`: the determinant of an automorphism.
* `FurtherNotions.ChartMonodromy.exists_family`: the families of automorphisms.
-/

section GradientFamilies

open Set Filter Topology Matrix FurtherTheory.LagrangianFloer

open scoped Matrix.Norms.Operator

variable {n : ℕ} {f : Coord n → ℂ} {x : Coord n}

section Analytic

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {z : X}
  {A : X → Matrix (Fin n) (Fin n) ℂ}

/-- The product of a matrix and a vector, as a continuous bilinear map. -/
def mulVecL (n : ℕ) : Matrix (Fin n) (Fin n) ℂ →L[ℂ] Coord n →L[ℂ] Coord n :=
  LinearMap.toContinuousLinearMap ((LinearMap.toContinuousLinearMap :
    (Coord n →ₗ[ℂ] Coord n) ≃ₗ[ℂ] Coord n →L[ℂ] Coord n).toLinearMap ∘ₗ toLin'.toLinearMap)

/-- The product of an analytic matrix and an analytic vector is analytic. -/
theorem analyticAt_mulVec {v : X → Coord n} (hA : AnalyticAt ℂ A z) (hv : AnalyticAt ℂ v z) :
    AnalyticAt ℂ (fun p => A p *ᵥ v p) z :=
  ((mulVecL n).analyticAt_bilinear (A z, v z)).comp (f := fun p => (A p, v p)) (hA.prod hv)

/-- The transpose of an analytic matrix is analytic. -/
theorem analyticAt_transpose (hA : AnalyticAt ℂ A z) : AnalyticAt ℂ (fun p => (A p)ᵀ) z := by
  let l : Matrix (Fin n) (Fin n) ℂ →L[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    LinearMap.toContinuousLinearMap (transposeLinearEquiv (Fin n) (Fin n) ℂ ℂ).toLinearMap
  exact (l.analyticAt _).comp hA

end Analytic

/-- The derivative of a map which moves the points along the gradient, at a critical point. -/
theorem hasFDerivAt_add_mulVec {A : Coord n → Matrix (Fin n) (Fin n) ℂ} (hf : AnalyticAt ℂ f x)
    (hx : differential f x = 0) (hA : AnalyticAt ℂ A x) :
    HasFDerivAt (fun q => q + A q *ᵥ differential f q)
      (LinearMap.toContinuousLinearMap (1 + A x * hessian f x).toLin') x := by
  have h := ((mulVecL n).hasFDerivAt.comp x hA.differentiableAt.hasFDerivAt).clm_apply
    (hasFDerivAt_differential hf)
  refine ((hasFDerivAt_id x).add h).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp [hx, mulVecL, toLin'_apply]

/-- A map that moves the points along the gradient by an analytic matrix is analytic. -/
theorem analyticAt_add_mulVec {A : Coord n → Matrix (Fin n) (Fin n) ℂ} (hf : AnalyticAt ℂ f x)
    (hA : AnalyticAt ℂ A x) : AnalyticAt ℂ (fun q => q + A q *ᵥ differential f q) x :=
  analyticAt_id.add (analyticAt_mulVec hA (analyticAt_differential hf))

/-- At a point where all partial derivatives vanish the derivative is zero. -/
theorem fderiv_eq_zero (hx : differential f x = 0) : fderiv ℂ f x = 0 :=
  ContinuousLinearMap.ext fun v => by
    rw [apply_eq_dotProduct, show (fun i => fderiv ℂ f x (Pi.single i 1)) = 0 from hx,
      zero_dotProduct]
    rfl

/-- A map which takes a function to another one takes the second derivative at a critical point to
that of the other one. -/
theorem transpose_mul_hessian_mul {g : Coord n → ℂ} {y : Coord n} {φ : Coord n → Coord n}
    {M : Matrix (Fin n) (Fin n) ℂ} (hf : AnalyticAt ℂ f y) (hy : differential f y = 0)
    (hφ : AnalyticAt ℂ φ x) (hφx : φ x = y)
    (hM : HasFDerivAt φ (LinearMap.toContinuousLinearMap M.toLin') x)
    (h : ∀ᶠ q in 𝓝 x, f (φ q) = g q) : Mᵀ * hessian f y * M = hessian g x := by
  subst hφx
  have hg : AnalyticAt ℂ g x := (hf.comp hφ).congr h
  have h₁ : fderiv ℂ g =ᶠ[𝓝 x] fun q => (fderiv ℂ f (φ q)).comp (fderiv ℂ φ q) := by
    have h₂ : (fun q => f (φ q)) =ᶠ[𝓝 x] g := h
    filter_upwards [h₂.fderiv (𝕜 := ℂ), hφ.continuousAt.eventually hf.eventually_analyticAt,
      hφ.eventually_analyticAt] with q h₄ h₅ h₆
    rw [← h₄]
    exact fderiv_comp q h₅.differentiableAt h₆.differentiableAt
  have h₂ := (hg.fderiv.differentiableAt.hasFDerivAt.congr_of_eventuallyEq h₁.symm).unique
    ((hf.fderiv.differentiableAt.hasFDerivAt.comp x hM).clm_comp
      hφ.fderiv.differentiableAt.hasFDerivAt)
  have h₃ : ∀ a b, (hessian g x *ᵥ a) ⬝ᵥ b = (hessian f (φ x) *ᵥ M *ᵥ a) ⬝ᵥ M *ᵥ b := fun a b => by
    have h₄ := DFunLike.congr_fun (DFunLike.congr_fun h₂ a) b
    rw [← fderiv_fderiv_apply hg, ← fderiv_fderiv_apply hf, h₄]
    simp [fderiv_eq_zero hy, hM.fderiv]
  refine ext_of_mulVec_single fun i => funext fun j => ?_
  have h₅ := h₃ (Pi.single i 1) (Pi.single j 1)
  rw [dotProduct_single_one] at h₅
  rw [h₅, dotProduct_mulVec, ← mulVec_transpose, dotProduct_single_one, ← mulVec_mulVec,
    ← mulVec_mulVec]

section Families

variable {R : Coord n × Coord n → Matrix (Fin n) (Fin n) ℂ}

/-- The symmetric matrix whose form has at the gradient twice the value by which `f` changes when
the point `q` moves by `C ∇f`, for a remainder `R` in Taylor's formula. -/
def moveDefect (f : Coord n → ℂ) (R : Coord n × Coord n → Matrix (Fin n) (Fin n) ℂ) (q : Coord n)
    (C : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  C + Cᵀ + (2 : ℂ) • (Cᵀ * R (q, C *ᵥ differential f q) * C)

/-- Near the critical point the matrix `moveDefect` is symmetric, and the value of its form at the
gradient is twice the change of `f` under the move. -/
theorem eventually_moveDefect (hf : AnalyticAt ℂ f x) (hx : differential f x = 0)
    (hR : ∀ᶠ w in 𝓝 (x, 0), (R w)ᵀ = R w ∧
      f (w.1 + w.2) = f w.1 + differential f w.1 ⬝ᵥ w.2 + w.2 ⬝ᵥ R w *ᵥ w.2)
    {X : Type*} [TopologicalSpace X] {z : X} {C : X → Matrix (Fin n) (Fin n) ℂ} {q : X → Coord n}
    (hC : ContinuousAt C z) (hq : ContinuousAt q z) (hqz : q z = x) :
    ∀ᶠ p in 𝓝 z, (moveDefect f R (q p) (C p))ᵀ = moveDefect f R (q p) (C p) ∧
      2 * (f (q p + C p *ᵥ differential f (q p)) - f (q p)) =
        differential f (q p) ⬝ᵥ moveDefect f R (q p) (C p) *ᵥ differential f (q p) := by
  have hg : ContinuousAt (fun p => differential f (q p)) z :=
    (analyticAt_differential hf).continuousAt.comp_of_eq hq hqz
  have hcont : ContinuousAt (fun p => (q p, C p *ᵥ differential f (q p))) z :=
    hq.prodMk ((mulVecL n).continuous₂.continuousAt.comp (hC.prodMk hg))
  have hz : (q z, C z *ᵥ differential f (q z)) = (x, 0) := by rw [hqz, hx, mulVec_zero]
  filter_upwards [hcont.eventually (hz ▸ hR)] with p hp
  refine ⟨?_, ?_⟩
  · simp only [moveDefect, transpose_add, transpose_smul, transpose_mul, transpose_transpose, hp.1,
      Matrix.mul_assoc, add_comm (C p)ᵀ]
  · set g := differential f (q p)
    have h₁ : g ⬝ᵥ (C p)ᵀ *ᵥ g = g ⬝ᵥ C p *ᵥ g := by
      rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
    have h₂ : g ⬝ᵥ ((C p)ᵀ * R (q p, C p *ᵥ g) * C p) *ᵥ g =
        (C p *ᵥ g) ⬝ᵥ R (q p, C p *ᵥ g) *ᵥ C p *ᵥ g := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    rw [hp.2, moveDefect, add_mulVec, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_add,
      dotProduct_smul, h₁, h₂, smul_eq_mul]
    ring

/-- At the critical point the matrix `moveDefect` is `defect` for twice the remainder `R`. -/
theorem moveDefect_self (hx : differential f x = 0) (C : Matrix (Fin n) (Fin n) ℂ) :
    moveDefect f R x C = defect ((2 : ℂ) • R (x, 0)) C := by
  rw [moveDefect, hx, mulVec_zero, defect, Matrix.mul_smul, Matrix.smul_mul]

/-- The matrix `moveDefect` depends analytically on the point and on the matrix of the move. -/
theorem analyticAt_moveDefect (hf : AnalyticAt ℂ f x) (hx : differential f x = 0)
    (hR : AnalyticAt ℂ R (x, 0)) {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {z : X}
    {C : X → Matrix (Fin n) (Fin n) ℂ} {q : X → Coord n} (hC : AnalyticAt ℂ C z)
    (hq : AnalyticAt ℂ q z) (hqz : q z = x) :
    AnalyticAt ℂ (fun p => moveDefect f R (q p) (C p)) z := by
  have hg : AnalyticAt ℂ (fun p => differential f (q p)) z :=
    (analyticAt_differential hf).comp_of_eq hq hqz
  have hR' : AnalyticAt ℂ (fun p => R (q p, C p *ᵥ differential f (q p))) z :=
    hR.comp_of_eq (hq.prod (analyticAt_mulVec hC hg)) (by rw [hqz, hx, mulVec_zero])
  exact (hC.add (analyticAt_transpose hC)).add
    ((((analyticAt_transpose hC).mul hR').mul hC).const_smul (c := (2 : ℂ)))

/-- The derivative of a quadratic map of matrices, at a point where it is invertible. -/
theorem exists_hasFDerivAt_equiv {N : Matrix (Fin n) (Fin n) ℂ} (hN : IsUnit N.det)
    (H c : Matrix (Fin n) (Fin n) ℂ) :
    ∃ L : Matrix (Fin n) (Fin n) ℂ ≃L[ℂ] Matrix (Fin n) (Fin n) ℂ,
      HasFDerivAt (fun δ => c + ((2 : ℂ) • (N * δ) + δᵀ * H * δ)) (L : _ →L[ℂ] _) 0 := by
  let L := ContinuousLinearEquiv.equivOfInverse
    ((2 : ℂ) • ContinuousLinearMap.mul ℂ (Matrix (Fin n) (Fin n) ℂ) N)
    ((2 : ℂ)⁻¹ • ContinuousLinearMap.mul ℂ (Matrix (Fin n) (Fin n) ℂ) N⁻¹)
    (fun δ => by
      change (2 : ℂ)⁻¹ • (N⁻¹ * ((2 : ℂ) • (N * δ))) = δ
      rw [Matrix.mul_smul, nonsing_inv_mul_cancel_left _ _ hN, inv_smul_smul₀ two_ne_zero])
    (fun δ => by
      change (2 : ℂ) • (N * ((2 : ℂ)⁻¹ • (N⁻¹ * δ))) = δ
      rw [Matrix.mul_smul, mul_nonsing_inv_cancel_left _ _ hN, smul_inv_smul₀ two_ne_zero])
  let l : Matrix (Fin n) (Fin n) ℂ →L[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    LinearMap.toContinuousLinearMap (transposeLinearEquiv (Fin n) (Fin n) ℂ ℂ).toLinearMap
  have h₁ : HasFDerivAt (fun δ : Matrix (Fin n) (Fin n) ℂ => δᵀ * H * δ)
      (0 : Matrix (Fin n) (Fin n) ℂ →L[ℂ] Matrix (Fin n) (Fin n) ℂ) 0 := by
    refine ((l.hasFDerivAt.mul_const' H).mul' (hasFDerivAt_id 0)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun δ => ?_
    simp
    rfl
  exact ⟨L, ((L.hasFDerivAt.add h₁).const_add c).congr_fderiv (add_zero _)⟩

/-- A symmetric matrix that differs from a combination of two symmetric matrices by an antisymmetric
one is this combination. -/
theorem eq_add_of_add_antisymm {X X₀ X₁ Y : Matrix (Fin n) (Fin n) ℂ} {a b : ℂ} (hX : Xᵀ = X)
    (h₀ : X₀ᵀ = X₀) (h₁ : X₁ᵀ = X₁) (h : X - a • X₀ - b • X₁ + (Y - Yᵀ) = 0) :
    X = a • X₀ + b • X₁ := by
  have ht := congrArg transpose h
  simp only [transpose_add, transpose_sub, transpose_smul, transpose_transpose, hX, h₀, h₁,
    transpose_zero] at ht
  have h2 : (2 : ℂ) • (X - (a • X₀ + b • X₁)) = 0 := by
    rw [← add_zero (0 : Matrix (Fin n) (Fin n) ℂ)]
    nth_rw 1 [← h]
    rw [← ht]
    module
  exact sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_left two_ne_zero)

/-- Two analytic automorphisms of `f` near a critical point that move the points along the gradient
and have the same determinant there are joined by an analytic family of such automorphisms. -/
theorem exists_family_matrix (hf : AnalyticAt ℂ f x) (hx : differential f x = 0)
    {A₀ A₁ : Coord n → Matrix (Fin n) (Fin n) ℂ} (h₀ : AnalyticAt ℂ A₀ x) (h₁ : AnalyticAt ℂ A₁ x)
    (hf₀ : ∀ᶠ q in 𝓝 x, f (q + A₀ q *ᵥ differential f q) = f q)
    (hf₁ : ∀ᶠ q in 𝓝 x, f (q + A₁ q *ᵥ differential f q) = f q)
    (hdet : (1 + A₀ x * hessian f x).det = (1 + A₁ x * hessian f x).det) :
    ∃ A : ℂ × Coord n → Matrix (Fin n) (Fin n) ℂ,
      (∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ A ((t : ℂ), x) ∧
        ∀ᶠ w in 𝓝 ((t : ℂ), x), f (w.2 + A w *ᵥ differential f w.2) = f w.2) ∧
      (∀ᶠ q in 𝓝 x, A (0, q) = A₀ q) ∧ ∀ᶠ q in 𝓝 x, A (1, q) = A₁ q := by
  set H := hessian f x with hH
  have hHt : Hᵀ = H := transpose_hessian hf
  have := FiniteDimensional.complete ℂ (Matrix (Fin n) (Fin n) ℂ)
  obtain ⟨R, hRan, hR0, hR⟩ := exists_taylor hf
  have hiso : ∀ A : Coord n → Matrix (Fin n) (Fin n) ℂ, AnalyticAt ℂ A x →
      (∀ᶠ q in 𝓝 x, f (q + A q *ᵥ differential f q) = f q) →
        (1 + A x * H)ᵀ * H * (1 + A x * H) = H := fun A hA h =>
    transpose_mul_hessian_mul hf hx (analyticAt_add_mulVec hf hA) (by simp [hx])
      (hasFDerivAt_add_mulVec hf hx hA) h
  have hjoin := joinedIn_defect hHt (hiso A₀ h₀ hf₀) (hiso A₁ h₁ hf₁) hdet
  let C : ((Matrix (Fin n) (Fin n) ℂ × ℂ × ℂ) × Coord n) × Matrix (Fin n) (Fin n) ℂ →
      Matrix (Fin n) (Fin n) ℂ := fun w =>
    w.1.1.1 + w.1.1.2.1 • (A₀ w.1.2 - A₀ x) + w.1.1.2.2 • (A₁ w.1.2 - A₁ x) + w.2
  let Ψ : ((Matrix (Fin n) (Fin n) ℂ × ℂ × ℂ) × Coord n) × Matrix (Fin n) (Fin n) ℂ →
      Matrix (Fin n) (Fin n) ℂ := fun w =>
    moveDefect f R w.1.2 (C w) - w.1.1.2.1 • moveDefect f R w.1.2 (A₀ w.1.2) -
      w.1.1.2.2 • moveDefect f R w.1.2 (A₁ w.1.2) +
        ((1 + w.1.1.1ᵀ * H) * w.2 - ((1 + w.1.1.1ᵀ * H) * w.2)ᵀ)
  -- the coordinates of the space of the parameters, the points and the corrections
  have ha : ∀ w, AnalyticAt ℂ (fun w : ((Matrix (Fin n) (Fin n) ℂ × ℂ × ℂ) × Coord n) ×
      Matrix (Fin n) (Fin n) ℂ => w.1.1) w := fun w => analyticAt_fst.comp analyticAt_fst
  have hq : ∀ w, AnalyticAt ℂ (fun w : ((Matrix (Fin n) (Fin n) ℂ × ℂ × ℂ) × Coord n) ×
      Matrix (Fin n) (Fin n) ℂ => w.1.2) w := fun w => analyticAt_snd.comp analyticAt_fst
  have ha₁ := fun w => analyticAt_fst.comp (ha w)
  have ha₂ := fun w => analyticAt_fst.comp (analyticAt_snd.comp (ha w))
  have ha₃ := fun w => analyticAt_snd.comp (analyticAt_snd.comp (ha w))
  have hCan : ∀ p δ, AnalyticAt ℂ C ((p, x), δ) := fun p δ =>
    (((ha₁ _).add ((ha₂ _).smul ((h₀.comp_of_eq (hq _) rfl).sub analyticAt_const))).add
      ((ha₃ _).smul ((h₁.comp_of_eq (hq _) rfl).sub analyticAt_const))).add analyticAt_snd
  have hΨan : ∀ p δ, AnalyticAt ℂ Ψ ((p, x), δ) := fun p δ => by
    have hN : AnalyticAt ℂ (fun w : ((Matrix (Fin n) (Fin n) ℂ × ℂ × ℂ) × Coord n) ×
        Matrix (Fin n) (Fin n) ℂ => (1 + w.1.1.1ᵀ * H) * w.2) ((p, x), δ) :=
      (analyticAt_const.add ((analyticAt_transpose (ha₁ _)).mul analyticAt_const)).mul
        analyticAt_snd
    exact (((analyticAt_moveDefect hf hx hRan (hCan p δ) (hq _) rfl).sub
      ((ha₂ _).smul (analyticAt_moveDefect hf hx hRan (h₀.comp_of_eq (hq _) rfl) (hq _) rfl))).sub
        ((ha₃ _).smul (analyticAt_moveDefect hf hx hRan (h₁.comp_of_eq (hq _) rfl) (hq _)
          rfl))).add (hN.sub (analyticAt_transpose hN))
  have hΨx : ∀ a ρ₀ ρ₁ δ, Ψ (((a, ρ₀, ρ₁), x), δ) =
      defect H a - ρ₀ • defect H (A₀ x) - ρ₁ • defect H (A₁ x) +
        ((2 : ℂ) • ((1 + aᵀ * H) * δ) + δᵀ * H * δ) := fun a ρ₀ ρ₁ δ => by
    have hC : C (((a, ρ₀, ρ₁), x), δ) = a + δ := by simp [C]
    change moveDefect f R x (C _) - ρ₀ • moveDefect f R x (A₀ x) - ρ₁ • moveDefect f R x (A₁ x) +
      ((1 + aᵀ * H) * δ - ((1 + aᵀ * H) * δ)ᵀ) = _
    rw [hC, moveDefect_self hx, moveDefect_self hx, moveDefect_self hx, hR0]
    simp only [defect, transpose_add, transpose_mul, transpose_transpose, hHt, Matrix.add_mul,
      Matrix.mul_add, Matrix.one_mul, Matrix.mul_assoc]
    module
  have hd : ∀ a : Matrix (Fin n) (Fin n) ℂ, (1 + a * H).det ≠ 0 → ∀ ρ : ℂ × ℂ,
      ∃ L : Matrix (Fin n) (Fin n) ℂ ≃L[ℂ] Matrix (Fin n) (Fin n) ℂ,
        HasFDerivAt (fun δ => Ψ (((a, ρ), x), δ)) (L : _ →L[ℂ] _) 0 := fun a hdet ρ => by
    have hu : IsUnit (1 + aᵀ * H).det := by
      rw [isUnit_iff_ne_zero, ← det_transpose, transpose_add, transpose_one, transpose_mul,
        transpose_transpose, hHt, det_one_add_mul_comm]
      exact hdet
    obtain ⟨ρ₀, ρ₁⟩ := ρ
    simp only [hΨx]
    exact exists_hasFDerivAt_equiv hu H _
  obtain ⟨c, hc⟩ := hjoin
  have hK : IsCompact ((fun p => (p, x)) '' range c) :=
    (isCompact_range c.continuous).image (by fun_prop)
  obtain ⟨u, hu⟩ := exists_implicit (Ψ := Ψ) hK
    (by rintro _ ⟨p, -, rfl⟩; exact hΨan p 0)
    (by
      rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
      obtain ⟨h, -⟩ := hc t
      have := hΨx (c t).1 (c t).2.1 (c t).2.2 0
      rw [h] at this
      refine this.trans ?_
      simp)
    (by
      rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
      exact hd _ (hc t).2 _)
  -- the family exists for all parameters near the path
  let W : Set (Matrix (Fin n) (Fin n) ℂ × ℂ × ℂ) :=
    {p | ∀ᶠ y in 𝓝 (p, x), AnalyticAt ℂ u y ∧ Ψ (y, u y) = 0}
  have hW : IsOpen W := isOpen_setOfPred_eventually_nhds.preimage (Continuous.prodMk_left x)
  have hcW : JoinedIn W (A₀ x, 1, 0) (A₁ x, 0, 1) := ⟨c, fun t => by
    have h := hu _ ⟨c t, mem_range_self t, rfl⟩
    exact h.1.eventually_analyticAt.and h.2.1⟩
  obtain ⟨γ, hγ, hγ0, hγ1, hγW⟩ := exists_analytic_path hW hcW
  let ι : ℂ × Coord n → (Matrix (Fin n) (Fin n) ℂ × ℂ × ℂ) × Coord n := fun w => (γ w.1, w.2)
  have hι : ∀ w, AnalyticAt ℂ ι w := fun w =>
    ((hγ _).comp analyticAt_fst).prod analyticAt_snd
  have hAan : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ (fun w => C (ι w, u (ι w))) ((t : ℂ), x) :=
    fun t ht => (hCan _ _).comp_of_eq
      ((hι _).prod ((hγW t ht).self_of_nhds.1.comp_of_eq (hι _) rfl)) rfl
  have hend : ∀ p ∈ range c, ∀ A : Coord n → Matrix (Fin n) (Fin n) ℂ,
      (∀ q, C ((p, q), 0) = A q) → (∀ q, Ψ ((p, q), 0) = 0) →
        ∀ᶠ q in 𝓝 x, C ((p, q), u (p, q)) = A q := fun p hp A hA h0 => by
    have hcont : Continuous fun q : Coord n => ((p, q), (0 : Matrix (Fin n) (Fin n) ℂ)) := by
      fun_prop
    filter_upwards [(hcont.tendsto x).eventually (hu _ ⟨p, hp, rfl⟩).2.2] with q hq
    rw [hq (h0 q), hA q]
  refine ⟨fun w => C (ι w, u (ι w)), fun t ht => ⟨hAan t ht, ?_⟩, ?_, ?_⟩
  · have hz : Tendsto (fun w : ℂ × Coord n => w.2) (𝓝 ((t : ℂ), x)) (𝓝 x) := continuousAt_snd
    filter_upwards [(hι ((t : ℂ), x)).continuousAt.eventually (hγW t ht),
      eventually_moveDefect hf hx hR (hAan t ht).continuousAt continuousAt_snd rfl,
      hz.eventually (eventually_moveDefect hf hx hR h₀.continuousAt continuousAt_id rfl),
      hz.eventually (eventually_moveDefect hf hx hR h₁.continuousAt continuousAt_id rfl),
      hz.eventually hf₀, hz.eventually hf₁] with w h₂ h₃ h₄ h₅ h₆ h₇
    have h₈ : moveDefect f R w.2 (C (ι w, u (ι w))) = (γ w.1).2.1 • moveDefect f R w.2 (A₀ w.2) +
        (γ w.1).2.2 • moveDefect f R w.2 (A₁ w.2) :=
      eq_add_of_add_antisymm h₃.1 h₄.1 h₅.1 h₂.2
    have h₉ := h₄.2
    have h₁₀ := h₅.2
    rw [id_eq, h₆, sub_self, mul_zero] at h₉
    rw [id_eq, h₇, sub_self, mul_zero] at h₁₀
    have h₁₁ : differential f w.2 ⬝ᵥ moveDefect f R w.2 (C (ι w, u (ι w))) *ᵥ
        differential f w.2 = 0 := by
      rw [h₈, add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
        dotProduct_smul, ← h₉, ← h₁₀, smul_zero, smul_zero, add_zero]
    exact sub_eq_zero.1 ((mul_eq_zero.1 (h₃.2.trans h₁₁)).resolve_left two_ne_zero)
  · have h := hend (A₀ x, 1, 0) ⟨0, c.source⟩ A₀ (fun q => by simp [C]) fun q => by simp [C, Ψ]
    exact h.mono fun q hq => by simpa [ι, hγ0] using hq
  · have h := hend (A₁ x, 0, 1) ⟨1, c.target⟩ A₁ (fun q => by simp [C]) fun q => by simp [C, Ψ]
    exact h.mono fun q hq => by simpa [ι, hγ1] using hq

end Families

section Determinant

variable {A : Coord n → Fin n → Fin n → ℂ}

/-- The determinant of the derivative, at a critical point, of a map that moves the points along the
gradient. -/
theorem det_fderiv_add_mulVec (hf : AnalyticAt ℂ f x) (hx : differential f x = 0)
    (hA : AnalyticAt ℂ A x) :
    (fderiv ℂ (fun q => q + of (A q) *ᵥ differential f q) x).det =
      (1 + of (A x) * hessian f x).det := by
  rw [(hasFDerivAt_add_mulVec hf hx (analyticAt_of hA)).fderiv]
  exact LinearMap.det_toLin' _

/-- **The determinant of an automorphism along the gradient** at a critical point is a sign. -/
theorem det_fderiv_eq_one_or_neg_one (hf : AnalyticAt ℂ f x) (hx : differential f x = 0)
    (hA : AnalyticAt ℂ A x) (h : ∀ᶠ q in 𝓝 x, f (q + of (A q) *ᵥ differential f q) = f q) :
    (fderiv ℂ (fun q => q + of (A q) *ᵥ differential f q) x).det = 1 ∨
      (fderiv ℂ (fun q => q + of (A q) *ᵥ differential f q) x).det = -1 := by
  rw [det_fderiv_add_mulVec hf hx hA]
  exact det_eq_one_or_neg_one (transpose_hessian hf) (transpose_mul_hessian_mul hf hx
    (analyticAt_add_mulVec hf (analyticAt_of hA)) (by simp [hx])
      (hasFDerivAt_add_mulVec hf hx (analyticAt_of hA)) h)

/-- **Automorphisms along the gradient with the same determinant are joined** by a holomorphic
family of such automorphisms. -/
theorem exists_family (hf : AnalyticAt ℂ f x) (hx : differential f x = 0)
    {A₀ A₁ : Coord n → Fin n → Fin n → ℂ} (h₀ : AnalyticAt ℂ A₀ x) (h₁ : AnalyticAt ℂ A₁ x)
    (hf₀ : ∀ᶠ q in 𝓝 x, f (q + of (A₀ q) *ᵥ differential f q) = f q)
    (hf₁ : ∀ᶠ q in 𝓝 x, f (q + of (A₁ q) *ᵥ differential f q) = f q)
    (hdet : (fderiv ℂ (fun q => q + of (A₀ q) *ᵥ differential f q) x).det =
      (fderiv ℂ (fun q => q + of (A₁ q) *ᵥ differential f q) x).det) :
    ∃ A : ℂ × Coord n → Fin n → Fin n → ℂ,
      (∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ A ((t : ℂ), x) ∧
        ∀ᶠ w in 𝓝 ((t : ℂ), x), f (w.2 + of (A w) *ᵥ differential f w.2) = f w.2) ∧
      (∀ᶠ q in 𝓝 x, A (0, q) = A₀ q) ∧ ∀ᶠ q in 𝓝 x, A (1, q) = A₁ q := by
  rw [det_fderiv_add_mulVec hf hx h₀, det_fderiv_add_mulVec hf hx h₁] at hdet
  obtain ⟨A, hA, hA₀, hA₁⟩ := exists_family_matrix hf hx (analyticAt_of h₀) (analyticAt_of h₁)
    hf₀ hf₁ hdet
  let l : Matrix (Fin n) (Fin n) ℂ →L[ℂ] Fin n → Fin n → ℂ :=
    LinearMap.toContinuousLinearMap (ofLinearEquiv ℂ).symm.toLinearMap
  exact ⟨fun w => of.symm (A w), fun t ht => ⟨(l.analyticAt _).comp (hA t ht).1, (hA t ht).2⟩,
    hA₀, hA₁⟩

end Determinant

end GradientFamilies

/-!
### Homotopies of automorphisms of a function along its gradient

#### Main results

* `FurtherNotions.ChartMonodromy.exists_homotopy`
-/

section GradientHomotopy

open Set Filter Topology Matrix Metric FurtherTheory.LagrangianFloer

variable {n : ℕ} {f : Coord n → ℂ} {x : Coord n} {A : ℂ × Coord n → Fin n → Fin n → ℂ}

/-- **A family of automorphisms along the gradient is a homotopy** on small balls. -/
theorem exists_homotopy (hf : AnalyticAt ℂ f x) (hx : differential f x = 0)
    (hA : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ A ((t : ℂ), x) ∧
      ∀ᶠ w in 𝓝 ((t : ℂ), x), f (w.2 + of (A w) *ᵥ differential f w.2) = f w.2)
    {V : Set (Coord n)} (hV : V ∈ 𝓝 x) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ H : C(unitInterval × ball x ε, V),
      (∀ t (q : ball x ε), (H (t, q) : Coord n) = q + of (A ((t : ℝ), q)) *ᵥ differential f q) ∧
      ∀ t (q : ball x ε), f (H (t, q)) = f q := by
  let Φ (w : ℂ × Coord n) : Coord n := w.2 + of (A w) *ᵥ differential f w.2
  have key : ∀ᶠ q in 𝓝 x, ∀ t ∈ (univ : Set unitInterval), ContinuousAt Φ (((t : ℝ) : ℂ), q) ∧
      Φ (((t : ℝ) : ℂ), q) ∈ V ∧ f (Φ (((t : ℝ) : ℂ), q)) = f q := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun t _ => ?_
    have hΦ : AnalyticAt ℂ Φ (((t : ℝ) : ℂ), x) := analyticAt_snd.add
      (analyticAt_mulVec (analyticAt_of (hA t t.2).1)
        ((analyticAt_differential hf).comp_of_eq analyticAt_snd rfl))
    have hΦx : Φ (((t : ℝ) : ℂ), x) = x := by simp [Φ, hx]
    have hc : ContinuousAt (fun z : Coord n × unitInterval => (((z.2 : ℝ) : ℂ), z.1)) (x, t) := by
      fun_prop
    refine hc.eventually (p := fun w => ContinuousAt Φ w ∧ Φ w ∈ V ∧ f (Φ w) = f w.2) ?_
    filter_upwards [hΦ.eventually_analyticAt, hΦ.continuousAt.eventually_mem (hΦx.symm ▸ hV),
      (hA t t.2).2] with w hw hw' hw''
    exact ⟨hw.continuousAt, hw', hw''⟩
  obtain ⟨δ, hδ, h⟩ := eventually_nhds_iff_ball.1 key
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
  have h' (t : unitInterval) (q : ball x ε) := h q (ball_subset_ball hε.2.le q.2) t trivial
  refine ⟨⟨fun z => ⟨Φ (((z.1 : ℝ) : ℂ), z.2), (h' z.1 z.2).2.1⟩, Continuous.subtype_mk
    (continuous_iff_continuousAt.2 fun z => ?_) _⟩, fun _ _ => rfl, fun t q => (h' t q).2.2⟩
  exact (h' z.1 z.2).1.comp (f := fun z : unitInterval × ball x ε =>
    (((z.1 : ℝ) : ℂ), (z.2 : Coord n))) (by fun_prop)

end GradientHomotopy

end FurtherNotions.ChartMonodromy

end
