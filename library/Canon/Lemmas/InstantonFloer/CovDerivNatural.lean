/-
Covariant derivatives commute with changes of orbifold chart and of frame.
-/
import Canon.InstantonFloer.ConeSobolev
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Matrix.PosDef

/-!
# Naturality of the covariant derivative

Let `φ` be a smooth map of the coordinate space on an open set `U` which pulls the metric `Gj`
back to the metric `Gi`, and let `h` be a change of frames which carries the connection `Ai` to
the pullback of `Aj`.  If the pullback of a tensor field `b` is `h a`, then the pullback of
`∇b` is `h ∇a`, and so for all the iterates.

## Main results

* `InstantonFloer.christoffel_pullback`: the transformation law of the Christoffel symbols.
* `InstantonFloer.IsChartChange.pullTensor_iterCovDeriv`: the iterated covariant derivatives are
  natural.
* `InstantonFloer.IsChartChange.tensorLengthSq_pullTensor`: the length of a pullback is the
  length.
-/

open Matrix Filter
open scoped ContDiff Topology

noncomputable section

namespace InstantonFloer

/-! ### Partial derivatives -/

section Partial

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {r : Coord} {μ : Fin 4}

/-- A smooth function on an open set has smooth partial derivatives there. -/
theorem contDiffOn_partialDeriv {f : Coord → F} {U : Set Coord} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (μ : Fin 4) : ContDiffOn ℝ ∞ (partialDeriv μ f) U :=
  (hf.fderiv_of_isOpen hU (m := ∞) le_rfl).clm_apply contDiffOn_const

/-- A smooth function on an open set has a derivative at each of its points. -/
theorem differentiableAt_of_contDiffOn {f : Coord → F} {U : Set Coord} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (hr : r ∈ U) : DifferentiableAt ℝ f r :=
  (hf.contDiffAt (hU.mem_nhds hr)).differentiableAt (by simp)

/-- The partial derivative of a sum of functions. -/
theorem partialDeriv_sum {ι : Type*} (t : Finset ι) {f : ι → Coord → F}
    (hf : ∀ i ∈ t, DifferentiableAt ℝ (f i) r) :
    partialDeriv μ (fun x => ∑ i ∈ t, f i x) r = ∑ i ∈ t, partialDeriv μ (f i) r := by
  simp [partialDeriv, fderiv_fun_sum hf]

/-- The product rule for a scalar and a vector. -/
theorem partialDeriv_smul {c : Coord → ℝ} {f : Coord → F} (hc : DifferentiableAt ℝ c r)
    (hf : DifferentiableAt ℝ f r) :
    partialDeriv μ (fun x => c x • f x) r =
      partialDeriv μ c r • f r + c r • partialDeriv μ f r := by
  rw [partialDeriv, fderiv_fun_smul hc hf]
  simp [partialDeriv, add_comm]

/-- The product rule for two scalars. -/
theorem partialDeriv_mul {c d : Coord → ℝ} (hc : DifferentiableAt ℝ c r)
    (hd : DifferentiableAt ℝ d r) :
    partialDeriv μ (fun x => c x * d x) r =
      partialDeriv μ c r * d r + c r * partialDeriv μ d r := by
  simpa using partialDeriv_smul (μ := μ) hc hd

/-- The product rule for a finite product of scalars. -/
theorem partialDeriv_prod {ι : Type*} [DecidableEq ι] (t : Finset ι) {f : ι → Coord → ℝ}
    (hf : ∀ i ∈ t, DifferentiableAt ℝ (f i) r) :
    partialDeriv μ (fun x => ∏ i ∈ t, f i x) r =
      ∑ i ∈ t, partialDeriv μ (f i) r * ∏ j ∈ t.erase i, f j r := by
  simp only [partialDeriv, fderiv_finsetProd hf]
  simp [mul_comm]

/-- A partial derivative of a vector is taken by components. -/
theorem partialDeriv_component {f : Coord → Fin 3 → ℝ} (hf : DifferentiableAt ℝ f r) (s : Fin 3) :
    partialDeriv μ f r s = partialDeriv μ (fun x => f x s) r := by
  rw [partialDeriv, partialDeriv, fderiv_pi fun i => differentiableAt_pi.1 hf i]
  rfl

/-- The chain rule in coordinates. -/
theorem partialDeriv_comp {f : Coord → F} {φ : Coord → Coord} (hφ : DifferentiableAt ℝ φ r)
    (hf : DifferentiableAt ℝ f (φ r)) :
    partialDeriv μ (fun x => f (φ x)) r =
      ∑ α, jacobian φ r α μ • partialDeriv α f (φ r) := by
  change fderiv ℝ (f ∘ φ) r (Pi.single μ 1) = _
  rw [fderiv_comp r hf hφ, ContinuousLinearMap.comp_apply]
  conv_lhs => rw [pi_eq_sum_univ' (fderiv ℝ φ r (Pi.single μ 1)), map_sum]
  simp [jacobian, partialDeriv]

/-- The product rule for a matrix acting on a vector. -/
theorem partialDeriv_mulVec {h : Coord → Matrix (Fin 3) (Fin 3) ℝ} {a : Coord → Fin 3 → ℝ}
    (hh : ∀ s t, DifferentiableAt ℝ (fun x => h x s t) r) (ha : DifferentiableAt ℝ a r) :
    partialDeriv μ (fun x => h x *ᵥ a x) r =
      partialDeriv μ (fun x => h x *ᵥ a r) r + h r *ᵥ partialDeriv μ a r := by
  have ha' := fun t => differentiableAt_pi.1 ha t
  have h1 : ∀ (b : Coord → Fin 3 → ℝ), DifferentiableAt ℝ b r →
      DifferentiableAt ℝ (fun x => h x *ᵥ b x) r := fun b hb =>
    differentiableAt_pi.2 fun s => by
      simp only [mulVec, dotProduct]
      exact DifferentiableAt.fun_sum fun t _ => (hh s t).mul (differentiableAt_pi.1 hb t)
  funext s
  rw [Pi.add_apply, partialDeriv_component (h1 a ha),
    partialDeriv_component (h1 _ (differentiableAt_const _))]
  simp only [mulVec, dotProduct]
  rw [partialDeriv_sum (f := fun t x => h x s t * a x t) _ fun t _ => (hh s t).mul (ha' t),
    partialDeriv_sum (f := fun t x => h x s t * a r t) _
      fun t _ => (hh s t).mul (differentiableAt_const _), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [partialDeriv_mul (hh s t) (ha' t), partialDeriv_mul (hh s t) (differentiableAt_const _),
    partialDeriv_component ha]
  simp [partialDeriv]

/-- The entries of the Jacobian matrix of a smooth map are smooth. -/
theorem contDiffOn_jacobian {φ : Coord → Coord} {U : Set Coord} (hU : IsOpen U)
    (hφ : ContDiffOn ℝ ∞ φ U) (a b : Fin 4) :
    ContDiffOn ℝ ∞ (fun x => jacobian φ x a b) U := by
  simpa [jacobian, partialDeriv] using
    contDiffOn_pi.1 (contDiffOn_partialDeriv hU hφ b) a

/-- The second derivatives of a smooth map are symmetric. -/
theorem partialDeriv_jacobian_comm {φ : Coord → Coord} {U : Set Coord} (hU : IsOpen U)
    (hφ : ContDiffOn ℝ ∞ φ U) (hr : r ∈ U) (a b c : Fin 4) :
    partialDeriv c (fun x => jacobian φ x a b) r = partialDeriv b (fun x => jacobian φ x a c) r := by
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) r :=
    ((hφ.fderiv_of_isOpen hU (m := ∞) le_rfl).contDiffAt (hU.mem_nhds hr)).differentiableAt
      (by simp)
  have e : ∀ i j : Fin 4, partialDeriv j (fun x => jacobian φ x a i) r =
      fderiv ℝ (fderiv ℝ φ) r (Pi.single j 1) (Pi.single i 1) a := by
    intro i j
    have h1 := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single i (1 : ℝ)) r))
    have h2 := (hasFDerivAt_pi'.1 h1) a
    simp only [jacobian, Matrix.of_apply, partialDeriv]
    rw [h2.fderiv]
    simp
  rw [e, e]
  exact congrFun ((hφ.contDiffAt (hU.mem_nhds hr)).isSymmSndFDerivAt (by simpa using WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
    (Pi.single c 1) (Pi.single b 1)) a

end Partial

/-! ### The Christoffel symbols -/

/-- The pullback of the Gram matrix in components. -/
theorem transpose_mul_mul_apply (J G : Matrix (Fin 4) (Fin 4) ℝ) (a b : Fin 4) :
    (Jᵀ * G * J) a b = ∑ σ, ∑ τ, J σ a * G σ τ * J τ b := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- The Christoffel symbols of a pulled back metric: for the Jacobian `J` of the map,
`∑_ρ Γ^ρ_{μν} J_{σρ} = ∂_μ J_{σν} + ∑ Γ'^σ_{αβ} J_{αμ} J_{βν}`. -/
theorem christoffel_pullback {U D : Set Coord} (hU : IsOpen U) (hD : IsOpen D)
    {φ : Coord → Coord} (hφ : ContDiffOn ℝ ∞ φ U) (hm : Set.MapsTo φ U D)
    {Gi Gj : Coord → Matrix (Fin 4) (Fin 4) ℝ}
    (hG : ∀ a b, ContDiffOn ℝ ∞ (fun x => Gj x a b) D) (hsym : ∀ x ∈ D, (Gj x)ᵀ = Gj x)
    (hpull : ∀ x ∈ U, (jacobian φ x)ᵀ * Gj (φ x) * jacobian φ x = Gi x)
    {r : Coord} (hr : r ∈ U) (hJ : (jacobian φ r).det ≠ 0) (hGd : (Gj (φ r)).det ≠ 0)
    (μ ν σ : Fin 4) :
    ∑ ρ, christoffel Gi r μ ν ρ * jacobian φ r σ ρ =
      partialDeriv μ (fun x => jacobian φ x σ ν) r +
        ∑ α, ∑ β, jacobian φ r α μ * jacobian φ r β ν * christoffel Gj (φ r) α β σ := by
  set J := jacobian φ r with hJdef
  set G := Gj (φ r) with hGdef
  set H : Fin 4 → Fin 4 → Fin 4 → ℝ :=
    fun a b c => partialDeriv c (fun x => jacobian φ x a b) r with hH
  set P : Fin 4 → Fin 4 → Fin 4 → ℝ :=
    fun γ a b => partialDeriv γ (fun y => Gj y a b) (φ r) with hP
  have hHs : ∀ a b c, H a b c = H a c b := fun a b c => partialDeriv_jacobian_comm hU hφ hr a b c
  have hGs : ∀ a b, G a b = G b a := fun a b => by
    have := congrFun (congrFun (hsym _ (hm hr)) b) a
    simpa [Matrix.transpose_apply, hGdef] using this
  have hPs : ∀ γ a b, P γ a b = P γ b a := by
    intro γ a b
    refine congrArg (fun L : Coord →L[ℝ] ℝ => L (Pi.single γ 1)) (Filter.EventuallyEq.fderiv_eq ?_)
    filter_upwards [hD.mem_nhds (hm hr)] with y hy
    simpa [Matrix.transpose_apply] using congrFun (congrFun (hsym y hy) b) a
  -- the derivative of the pulled back metric
  have hd : ∀ a b c, partialDeriv c (fun x => Gi x a b) r =
      ∑ σ, ∑ τ, (H σ a c * G σ τ * J τ b + J σ a * (∑ γ, J γ c * P γ σ τ) * J τ b +
        J σ a * G σ τ * H τ b c) := by
    intro a b c
    have hev : (fun x => Gi x a b) =ᶠ[𝓝 r] fun x =>
        ∑ σ, ∑ τ, jacobian φ x σ a * Gj (φ x) σ τ * jacobian φ x τ b := by
      filter_upwards [hU.mem_nhds hr] with x hx
      rw [← hpull x hx, transpose_mul_mul_apply]
    have hj : ∀ p q, DifferentiableAt ℝ (fun x => jacobian φ x p q) r := fun p q =>
      differentiableAt_of_contDiffOn hU (contDiffOn_jacobian hU hφ p q) hr
    have hg : ∀ p q, DifferentiableAt ℝ (fun x => Gj (φ x) p q) r := fun p q =>
      differentiableAt_of_contDiffOn hU ((hG p q).comp hφ hm) hr
    rw [partialDeriv, hev.fderiv_eq, ← partialDeriv]
    rw [partialDeriv_sum (f := fun σ x => ∑ τ, jacobian φ x σ a * Gj (φ x) σ τ * jacobian φ x τ b)
      _ fun σ _ => DifferentiableAt.fun_sum fun τ _ => ((hj σ a).mul (hg σ τ)).mul (hj τ b)]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [partialDeriv_sum (f := fun τ x => jacobian φ x σ a * Gj (φ x) σ τ * jacobian φ x τ b)
      _ fun τ _ => ((hj σ a).mul (hg σ τ)).mul (hj τ b)]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [partialDeriv_mul (c := fun x => jacobian φ x σ a * Gj (φ x) σ τ)
      ((hj σ a).mul (hg σ τ)) (hj τ b), partialDeriv_mul (hj σ a) (hg σ τ),
      partialDeriv_comp (differentiableAt_of_contDiffOn hU hφ hr)
        (differentiableAt_of_contDiffOn hD (hG σ τ) (hm hr))]
    simp only [smul_eq_mul, hH, hP, hJdef, hGdef]
    ring
  -- the lowered symbols of the two metrics
  let lo : Fin 4 → Fin 4 → Fin 4 → ℝ := fun α β γ =>
    (1 / 2) * (P α β γ + P β α γ - P γ α β)
  let v : Fin 4 → ℝ := fun τ =>
    (G *ᵥ fun σ => H σ ν μ) τ + ∑ α, ∑ β, J α μ * J β ν * lo α β τ
  have hlow : (fun c => (1 / 2) * (partialDeriv μ (fun y => Gi y ν c) r +
      partialDeriv ν (fun y => Gi y μ c) r - partialDeriv c (fun y => Gi y μ ν) r)) = Jᵀ *ᵥ v := by
    funext c
    simp only [hd, v, lo, mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_four]
    simp only [hHs _ c μ, hHs _ c ν, hHs _ μ ν, hGs 1 0, hGs 2 0, hGs 3 0, hGs 2 1, hGs 3 1,
      hGs 3 2, hPs _ 1 0, hPs _ 2 0, hPs _ 3 0, hPs _ 2 1, hPs _ 3 1, hPs _ 3 2]
    ring
  -- inverse matrices
  have hJu : IsUnit J.det := isUnit_iff_ne_zero.2 hJ
  have hJt : IsUnit Jᵀ.det := by rw [Matrix.det_transpose]; exact hJu
  have hinv : J * (Gi r)⁻¹ * Jᵀ = G⁻¹ := by
    rw [← hpull r hr, ← hJdef, ← hGdef, Matrix.mul_inv_rev, Matrix.mul_inv_rev]
    calc J * (J⁻¹ * (G⁻¹ * (Jᵀ)⁻¹)) * Jᵀ = (J * J⁻¹) * G⁻¹ * ((Jᵀ)⁻¹ * Jᵀ) := by
          simp only [Matrix.mul_assoc]
      _ = G⁻¹ := by
          rw [Matrix.mul_nonsing_inv _ hJu, Matrix.nonsing_inv_mul _ hJt, Matrix.one_mul,
            Matrix.mul_one]
  have hci : (fun ρ => christoffel Gi r μ ν ρ) = (Gi r)⁻¹ *ᵥ (fun c => (1 / 2) *
      (partialDeriv μ (fun y => Gi y ν c) r + partialDeriv ν (fun y => Gi y μ c) r -
        partialDeriv c (fun y => Gi y μ ν) r)) := by
    funext ρ
    simp only [christoffel, mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  have hcj : ∀ α β, christoffel Gj (φ r) α β σ = (G⁻¹ *ᵥ lo α β) σ := by
    intro α β
    simp only [christoffel, mulVec, dotProduct, Finset.mul_sum, lo, hP, hGdef]
    exact Finset.sum_congr rfl fun c _ => by ring
  calc ∑ ρ, christoffel Gi r μ ν ρ * J σ ρ
      = (J *ᵥ fun ρ => christoffel Gi r μ ν ρ) σ := by
        simp only [mulVec, dotProduct]
        exact Finset.sum_congr rfl fun ρ _ => mul_comm _ _
    _ = ((J * (Gi r)⁻¹ * Jᵀ) *ᵥ v) σ := by
        rw [hci, hlow, mulVec_mulVec, mulVec_mulVec]
    _ = H σ ν μ + ∑ α, ∑ β, J α μ * J β ν * christoffel Gj (φ r) α β σ := by
        have hv : v = G *ᵥ (fun σ => H σ ν μ) + ∑ α, ∑ β, (J α μ * J β ν) • lo α β := by
          funext τ
          simp [v, Finset.sum_apply]
        rw [hinv, hv, mulVec_add, mulVec_mulVec,
          Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hGd), one_mulVec]
        simp [mulVec_sum, mulVec_smul, Finset.sum_apply, hcj]
    _ = _ := rfl

/-! ### Tensor fields -/

/-- The pullback of a tensor field by a map of the coordinate space. -/
def pullTensor {q : ℕ} (φ : Coord → Coord) (b : TensorField q) : TensorField q := fun r idx =>
  ∑ idx' : Fin q → Fin 4, (∏ s, jacobian φ r (idx' s) (idx s)) • b (φ r) idx'

/-- The pullback of a tensor of degree `q + 1`, split at the first index. -/
theorem pullTensor_cons {q : ℕ} (φ : Coord → Coord) (b : TensorField (q + 1)) (r : Coord)
    (idx : Fin (q + 1) → Fin 4) :
    pullTensor φ b r idx = ∑ α, ∑ κ : Fin q → Fin 4, (jacobian φ r α (idx 0) *
      ∏ s, jacobian φ r (κ s) (idx s.succ)) • b (φ r) (Fin.cons α κ) := by
  rw [pullTensor, ← (Fin.consEquiv fun _ => Fin 4).sum_comp, Fintype.sum_prod_type]
  simp [Fin.prod_univ_succ, Fin.consEquiv]

/-! ### Smoothness -/

/-- The entries of the inverse of a smooth nonsingular matrix field are smooth. -/
theorem contDiffOn_inv_entry {D : Set Coord} {G : Coord → Matrix (Fin 4) (Fin 4) ℝ}
    (hG : ∀ a b, ContDiffOn ℝ ∞ (fun x => G x a b) D) (hdet : ∀ x ∈ D, (G x).det ≠ 0)
    (a b : Fin 4) : ContDiffOn ℝ ∞ (fun x => (G x)⁻¹ a b) D := by
  have hd : ∀ M : Coord → Matrix (Fin 4) (Fin 4) ℝ,
      (∀ a b, ContDiffOn ℝ ∞ (fun x => M x a b) D) →
        ContDiffOn ℝ ∞ (fun x => (M x).det) D := fun M hM => by
    simp only [det_apply']
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun i _ => hM _ _)
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
    Matrix.adjugate_apply]
  refine ((hd G hG).inv hdet).mul (hd _ fun c d => ?_)
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact contDiffOn_const
  · exact hG c d

/-- The Christoffel symbols of a smooth positive metric are smooth. -/
theorem contDiffOn_christoffel {D : Set Coord} (hD : IsOpen D)
    {G : Coord → Matrix (Fin 4) (Fin 4) ℝ} (hG : ∀ a b, ContDiffOn ℝ ∞ (fun x => G x a b) D)
    (hpos : ∀ x ∈ D, (G x).PosDef) (μ ν ρ : Fin 4) :
    ContDiffOn ℝ ∞ (fun x => christoffel G x μ ν ρ) D :=
  contDiffOn_const.mul (ContDiffOn.sum fun σ _ =>
    (contDiffOn_inv_entry hG (fun x hx => (hpos x hx).det_pos.ne') ρ σ).mul
      (((contDiffOn_partialDeriv hD (hG ν σ) μ).add
        (contDiffOn_partialDeriv hD (hG μ σ) ν)).sub (contDiffOn_partialDeriv hD (hG μ ν) σ)))

/-- A cross product of smooth vector fields is smooth. -/
theorem contDiffOn_cross {D : Set Coord} {u v : Coord → Fin 3 → ℝ}
    (hu : ∀ s, ContDiffOn ℝ ∞ (fun x => u x s) D) (hv : ∀ s, ContDiffOn ℝ ∞ (fun x => v x s) D)
    (s : Fin 3) : ContDiffOn ℝ ∞ (fun x => crossProduct (u x) (v x) s) D := by
  fin_cases s <;> simp [cross_apply] <;> exact ((hu _).mul (hv _)).sub ((hu _).mul (hv _))

/-- The iterated covariant derivatives of a smooth field are smooth. -/
theorem contDiffOn_iterCovDeriv {D : Set Coord} (hD : IsOpen D)
    {G : Coord → Matrix (Fin 4) (Fin 4) ℝ} (hG : ∀ a b, ContDiffOn ℝ ∞ (fun x => G x a b) D)
    (hpos : ∀ x ∈ D, (G x).PosDef) {A : Coord → Fin 4 → Fin 3 → ℝ}
    (hA : ∀ μ s, ContDiffOn ℝ ∞ (fun x => A x μ s) D) {q : ℕ} {a : TensorField q}
    (ha : ∀ idx, ContDiffOn ℝ ∞ (fun x => a x idx) D) (l : ℕ) :
    ∀ idx, ContDiffOn ℝ ∞ (fun x => iterCovDeriv G A a l x idx) D := by
  induction l with
  | zero => exact ha
  | succ l ih =>
    exact fun idx => ((contDiffOn_partialDeriv hD (ih _) _).add (contDiffOn_pi.2
      (contDiffOn_cross (hA _) fun s => contDiffOn_pi.1 (ih _) s))).sub
      (ContDiffOn.sum fun s _ => ContDiffOn.sum fun ρ _ =>
        (contDiffOn_christoffel hD hG hpos _ _ _).smul (ih _))

/-- The cross product is linear in its first argument. -/
theorem sum_smul_cross {ι : Type*} [Fintype ι] (c : ι → ℝ) (u : ι → Fin 3 → ℝ) (v : Fin 3 → ℝ) :
    crossProduct (∑ i, c i • u i) v = ∑ i, c i • crossProduct (u i) v := by
  simp [map_sum, LinearMap.sum_apply]

variable {q : ℕ} {U D : Set Coord} {φ : Coord → Coord}
  {h : Coord → Matrix (Fin 3) (Fin 3) ℝ} {Gi Gj : Coord → Matrix (Fin 4) (Fin 4) ℝ}
  {Ai Aj : Coord → Fin 4 → Fin 3 → ℝ}

/-- The smooth map `φ` from `U` to `D` carries the metric and connection `(Gi, Ai)` to `(Gj, Aj)`
by the change of frames `h`. -/
structure IsChartChange (U D : Set Coord) (φ : Coord → Coord)
    (h : Coord → Matrix (Fin 3) (Fin 3) ℝ) (Gi Gj : Coord → Matrix (Fin 4) (Fin 4) ℝ)
    (Ai Aj : Coord → Fin 4 → Fin 3 → ℝ) : Prop where
  isOpen_source : IsOpen U
  isOpen_target : IsOpen D
  contDiffOn_map : ContDiffOn ℝ ∞ φ U
  mapsTo : Set.MapsTo φ U D
  contDiffOn_frames : ∀ a b, ContDiffOn ℝ ∞ (fun x => h x a b) U
  contDiffOn_metric : ∀ a b, ContDiffOn ℝ ∞ (fun x => Gj x a b) D
  posDef : ∀ x ∈ D, (Gj x).PosDef
  det_jacobian : ∀ x ∈ U, (jacobian φ x).det ≠ 0
  pull_metric : ∀ x ∈ U, (jacobian φ x)ᵀ * Gj (φ x) * jacobian φ x = Gi x
  pull_connection : ∀ x ∈ U, ∀ μ v,
    crossProduct (∑ ν, jacobian φ x ν μ • Aj (φ x) ν) (h x *ᵥ v) =
      h x *ᵥ crossProduct (Ai x μ) v - partialDeriv μ (fun s => h s *ᵥ v) x

/-- One covariant derivative is natural. -/
theorem IsChartChange.pullTensor_covDeriv (hc : IsChartChange U D φ h Gi Gj Ai Aj)
    {a b : TensorField q} (ha : ∀ idx, ContDiffOn ℝ ∞ (fun x => a x idx) U)
    (hb : ∀ idx, ContDiffOn ℝ ∞ (fun x => b x idx) D)
    (hab : ∀ x ∈ U, ∀ idx, pullTensor φ b x idx = h x *ᵥ a x idx) {r : Coord} (hr : r ∈ U)
    (idx : Fin (q + 1) → Fin 4) :
    pullTensor φ (covDeriv Gj Aj b) r idx = h r *ᵥ covDeriv Gi Ai a r idx := by
  classical
  set μ := idx 0 with hμ
  set ν : Fin q → Fin 4 := Fin.tail idx with hν
  set J := jacobian φ r with hJ
  let P : (Fin q → Fin 4) → (Fin q → Fin 4) → ℝ := fun n κ => ∏ s, J (κ s) (n s)
  let Q : Fin q → (Fin q → Fin 4) → ℝ := fun s κ => ∏ t ∈ Finset.univ.erase s, J (κ t) (ν t)
  let dP : (Fin q → Fin 4) → ℝ := fun κ =>
    ∑ s, partialDeriv μ (fun x => jacobian φ x (κ s) (ν s)) r * Q s κ
  have hU := hc.isOpen_source
  have hφd := differentiableAt_of_contDiffOn hU hc.contDiffOn_map hr
  have hjd : ∀ p p', DifferentiableAt ℝ (fun x => jacobian φ x p p') r := fun p p' =>
    differentiableAt_of_contDiffOn hU (contDiffOn_jacobian hU hc.contDiffOn_map p p') hr
  have hbd : ∀ κ, DifferentiableAt ℝ (fun y => b y κ) (φ r) := fun κ =>
    differentiableAt_of_contDiffOn hc.isOpen_target (hb κ) (hc.mapsTo hr)
  -- the derivative of the relation between `a` and `b`
  have e1 : ∑ κ, dP κ • b (φ r) κ +
      ∑ κ, P ν κ • ∑ α, J α μ • partialDeriv α (fun y => b y κ) (φ r) =
      partialDeriv μ (fun x => h x *ᵥ a r ν) r + h r *ᵥ partialDeriv μ (fun x => a x ν) r := by
    rw [← partialDeriv_mulVec
      (fun s t => differentiableAt_of_contDiffOn hU (hc.contDiffOn_frames s t) hr)
      (differentiableAt_of_contDiffOn hU (ha ν) hr)]
    have hev : (fun x => h x *ᵥ a x ν) =ᶠ[𝓝 r] fun x => pullTensor φ b x ν := by
      filter_upwards [hU.mem_nhds hr] with x hx using (hab x hx ν).symm
    rw [partialDeriv, hev.fderiv_eq, ← partialDeriv]
    have hprod : ∀ κ : Fin q → Fin 4,
        DifferentiableAt ℝ (fun x => ∏ s, jacobian φ x (κ s) (ν s)) r := fun κ =>
      differentiableAt_of_contDiffOn hU
        (contDiffOn_prod fun s _ => contDiffOn_jacobian hU hc.contDiffOn_map _ _) hr
    unfold pullTensor
    rw [partialDeriv_sum (f := fun κ x => (∏ s, jacobian φ x (κ s) (ν s)) • b (φ x) κ) _
      fun κ _ => (hprod κ).smul ((hbd κ).comp r hφd), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [partialDeriv_smul (f := fun x => b (φ x) κ) (hprod κ) ((hbd κ).comp r hφd),
      partialDeriv_comp (f := fun y => b y κ) hφd (hbd κ),
      partialDeriv_prod (f := fun s x => jacobian φ x (κ s) (ν s)) _ fun s _ => hjd _ _]
  -- the connection term
  have e2 : ∑ κ, P ν κ • ∑ α, J α μ • crossProduct (Aj (φ r) α) (b (φ r) κ) =
      h r *ᵥ crossProduct (Ai r μ) (a r ν) - partialDeriv μ (fun x => h x *ᵥ a r ν) r := by
    rw [← hc.pull_connection r hr, ← hab r hr ν, pullTensor, map_sum]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [map_smul, sum_smul_cross]
  -- the Christoffel terms
  have e3 : h r *ᵥ (∑ s, ∑ ρ, christoffel Gi r μ (ν s) ρ • a r (Function.update ν s ρ)) =
      ∑ κ, dP κ • b (φ r) κ + ∑ κ, P ν κ • ∑ α, J α μ •
        ∑ s, ∑ ρ, christoffel Gj (φ r) α (κ s) ρ • b (φ r) (Function.update κ s ρ) := by
    have hP : ∀ s ρ κ, P (Function.update ν s ρ) κ = J (κ s) ρ * Q s κ := fun s ρ κ => by
      simp only [P, Q]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ s), Function.update_self]
      congr 1
      exact Finset.prod_congr rfl fun t ht => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase ht)]
    have hsym : ∀ x ∈ D, (Gj x)ᵀ = Gj x := fun x hx => by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (hc.posDef x hx).isHermitian.eq
    calc h r *ᵥ (∑ s, ∑ ρ, christoffel Gi r μ (ν s) ρ • a r (Function.update ν s ρ))
        = ∑ s, ∑ κ, (∑ ρ, christoffel Gi r μ (ν s) ρ * (J (κ s) ρ)) • Q s κ • b (φ r) κ := by
          simp only [mulVec_sum, mulVec_smul, ← hab r hr, pullTensor, Finset.smul_sum,
            Finset.sum_smul]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun ρ _ => ?_
          rw [smul_smul, smul_smul, ← hJ, show (∏ t, J (κ t) (Function.update ν s ρ t)) =
            J (κ s) ρ * Q s κ from hP s ρ κ, mul_assoc]
      _ = ∑ s, ∑ κ, (partialDeriv μ (fun x => jacobian φ x (κ s) (ν s)) r +
            ∑ α, ∑ β, J α μ * J β (ν s) * christoffel Gj (φ r) α β (κ s)) •
              Q s κ • b (φ r) κ := by
          simp only [hJ, christoffel_pullback hU hc.isOpen_target hc.contDiffOn_map hc.mapsTo
            hc.contDiffOn_metric hsym hc.pull_metric hr (hc.det_jacobian r hr)
            ((hc.posDef _ (hc.mapsTo hr)).det_pos.ne')]
      _ = _ := by
          simp only [add_smul, Finset.sum_add_distrib]
          congr 1
          · rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun κ _ => by
              simp only [dP, Finset.sum_smul, smul_smul]
          · simp only [Finset.smul_sum, Finset.sum_mul, Finset.sum_smul, smul_smul]
            refine ((Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm).trans
              ((Finset.sum_congr rfl fun α _ => ?_).trans Finset.sum_comm)
            refine Eq.trans ?_ Finset.sum_comm
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
            let w : (Fin q → Fin 4) × Fin 4 → (Fin q → Fin 4) × Fin 4 :=
              fun x => (Function.update x.1 s x.2, x.1 s)
            have hw : Function.Involutive w := fun x => by
              simp [w, Function.update_idem, Function.update_eq_self]
            rw [← Equiv.sum_comp (hw.toPerm w) (fun x : (Fin q → Fin 4) × Fin 4 =>
              (P ν x.1 * (J α μ * christoffel Gj (φ r) α (x.1 s) x.2)) •
                b (φ r) (Function.update x.1 s x.2))]
            refine Finset.sum_congr rfl fun x _ => ?_
            simp only [Function.Involutive.coe_toPerm, w, Function.update_self,
              Function.update_idem, Function.update_eq_self]
            congr 1
            have hQ : P ν (Function.update x.1 s x.2) = J x.2 (ν s) * Q s x.1 := by
              simp only [P, Q]
              rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ s), Function.update_self]
              congr 1
              exact Finset.prod_congr rfl fun t ht => by
                rw [Function.update_of_ne (Finset.ne_of_mem_erase ht)]
            rw [hQ]
            ring
  have hR : covDeriv Gi Ai a r idx = partialDeriv μ (fun x => a x ν) r +
      crossProduct (Ai r μ) (a r ν) -
      ∑ s, ∑ ρ, christoffel Gi r μ (ν s) ρ • a r (Function.update ν s ρ) := rfl
  have hL : pullTensor φ (covDeriv Gj Aj b) r idx =
      ∑ κ, P ν κ • ∑ α, J α μ • partialDeriv α (fun y => b y κ) (φ r) +
      ∑ κ, P ν κ • ∑ α, J α μ • crossProduct (Aj (φ r) α) (b (φ r) κ) -
      ∑ κ, P ν κ • ∑ α, J α μ •
        ∑ s, ∑ ρ, christoffel Gj (φ r) α (κ s) ρ • b (φ r) (Function.update κ s ρ) := by
    rw [pullTensor_cons, Finset.sum_comm, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun κ _ => ?_
    simp only [Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [covDeriv, Fin.cons_zero, Fin.tail_cons, Fin.cons_succ, P, hJ, smul_add, smul_sub,
      smul_smul, Finset.smul_sum]
    simp only [← hμ, mul_comm, mul_assoc]
    rfl
  rw [hR, hL, e2, mulVec_sub, mulVec_add, e3]
  linear_combination (norm := abel) e1

/-- The iterated covariant derivatives are natural. -/
theorem IsChartChange.pullTensor_iterCovDeriv (hc : IsChartChange U D φ h Gi Gj Ai Aj)
    (hGi : ∀ a b, ContDiffOn ℝ ∞ (fun x => Gi x a b) U) (hposi : ∀ x ∈ U, (Gi x).PosDef)
    (hAi : ∀ μ s, ContDiffOn ℝ ∞ (fun x => Ai x μ s) U)
    (hAj : ∀ μ s, ContDiffOn ℝ ∞ (fun x => Aj x μ s) D)
    {a b : TensorField q} (ha : ∀ idx, ContDiffOn ℝ ∞ (fun x => a x idx) U)
    (hb : ∀ idx, ContDiffOn ℝ ∞ (fun x => b x idx) D)
    (hab : ∀ x ∈ U, ∀ idx, pullTensor φ b x idx = h x *ᵥ a x idx) (l : ℕ) :
    ∀ r ∈ U, ∀ idx,
      pullTensor φ (iterCovDeriv Gj Aj b l) r idx = h r *ᵥ iterCovDeriv Gi Ai a l r idx := by
  induction l with
  | zero => exact hab
  | succ l ih =>
    exact fun r hr idx => hc.pullTensor_covDeriv
      (contDiffOn_iterCovDeriv hc.isOpen_source hGi hposi hAi ha l)
      (contDiffOn_iterCovDeriv hc.isOpen_target hc.contDiffOn_metric hc.posDef hAj hb l) ih hr idx

/-- An orthogonal matrix keeps the scalar product. -/
theorem dotProduct_mulVec_orthogonal {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (u v : Fin 3 → ℝ) :
    (M *ᵥ u) ⬝ᵥ (M *ᵥ v) = u ⬝ᵥ v := by
  rw [dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul, (mem_orthogonalGroup_iff' _ _).1 hM,
    vecMul_one]

/-- The length of the pullback of a tensor in the pulled back metric is its length. -/
theorem IsChartChange.tensorLengthSq_pullTensor (hc : IsChartChange U D φ h Gi Gj Ai Aj)
    {r : Coord} (hr : r ∈ U) (hh : h r ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    {v w : TensorField q} (hvw : ∀ idx, pullTensor φ w r idx = h r *ᵥ v r idx) :
    tensorLengthSq (Gi r) (v r) = tensorLengthSq (Gj (φ r)) (w (φ r)) := by
  set J := jacobian φ r with hJ
  have hJu : IsUnit J.det := isUnit_iff_ne_zero.2 (hc.det_jacobian r hr)
  have hJt : IsUnit Jᵀ.det := by rw [Matrix.det_transpose]; exact hJu
  have hinv : J * (Gi r)⁻¹ * Jᵀ = (Gj (φ r))⁻¹ := by
    rw [← hc.pull_metric r hr, ← hJ, Matrix.mul_inv_rev, Matrix.mul_inv_rev]
    calc J * (J⁻¹ * ((Gj (φ r))⁻¹ * (Jᵀ)⁻¹)) * Jᵀ =
          (J * J⁻¹) * (Gj (φ r))⁻¹ * ((Jᵀ)⁻¹ * Jᵀ) := by simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [Matrix.mul_nonsing_inv _ hJu, Matrix.nonsing_inv_mul _ hJt, Matrix.one_mul,
            Matrix.mul_one]
  have hentry : ∀ k k', (Gj (φ r))⁻¹ k k' = ∑ a, ∑ b, J k a * (Gi r)⁻¹ a b * J k' b := by
    intro k k'
    rw [← hinv]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  let F : (Fin q → Fin 4) → (Fin q → Fin 4) → (Fin q → Fin 4) → (Fin q → Fin 4) → ℝ :=
    fun i i' k k' => (∏ t, (Gi r)⁻¹ (i t) (i' t)) *
      ((∏ t, J (k t) (i t)) * ((∏ t, J (k' t) (i' t)) * (w (φ r) k ⬝ᵥ w (φ r) k')))
  calc tensorLengthSq (Gi r) (v r) = ∑ i, ∑ i', ∑ k, ∑ k', F i i' k k' := by
        simp only [tensorLengthSq]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
        rw [← dotProduct_mulVec_orthogonal hh, ← hvw, ← hvw]
        simp only [pullTensor, sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul,
          Finset.mul_sum, smul_eq_mul, F, hJ]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ k, ∑ k', ∑ i, ∑ i', F i i' k k' := by
        rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
    _ = _ := by
        simp only [tensorLengthSq]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
        simp only [hentry, Fintype.prod_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
        simp only [F, Finset.prod_mul_distrib]
        ring

end InstantonFloer
