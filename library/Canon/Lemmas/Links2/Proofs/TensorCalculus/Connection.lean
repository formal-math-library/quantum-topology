/-
Levi-Civita data over an algebra of functions, and the connection of a Riemannian manifold.
-/
import Canon.Lemmas.Links2.Proofs.TensorCalculus.CoordinateData
import Canon.Lemmas.Manifold.LeviCivitaChart

/-!
# Levi-Civita data and the connection of Levi-Civita

For a Riemannian metric `g` on a manifold and a point `p`, `TensorCalc.LeviCivita` has one
instance over the smooth functions on the chart at `p` with the partial derivatives and the
components of `g`.  Its symbols are those of the official connection `Manifold.leviCivita`, and its
covariant derivative of tensors is the one that the official connection induces.

## Main statements

* `Published2.Links.TensorCalculus.chartData`: the data of a metric in the chart at a point.
* `Published2.Links.TensorCalculus.leviCivita_apply`: the official `∇_X Y` by the data.
* `Published2.Links.TensorCalculus.ricciTensor_eq`, `curvatureNorm_eq`: the official curvatures.
* `Published2.Links.TensorCalculus.tensorValue_nabla`:
  `(∇T)(X, Y₁, …) = X (T (Y₁, …)) - T (∇_X Y₁, Y₂, …) - …`, with `∇T` that of the data and `∇_X Y`
  the official one.
-/

open scoped ContDiff Manifold Topology
open Bundle Finset Function TensorCalc Riemannian Riemannian.Coord

noncomputable section

namespace Published2.Links.TensorCalculus

section Pointwise

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- A tensor with the components `t` on the vectors `y s`. -/
def contraction (t : (κ → ι) → ℝ) (y : κ → ι → ℝ) : ℝ := ∑ I, (∏ s, y s (I s)) * t I

/-- The tensor on vectors of which one is replaced. -/
theorem contraction_update (t : (κ → ι) → ℝ) (y : κ → ι → ℝ) (s : κ) (w : ι → ℝ) :
    contraction t (update y s w) = ∑ I, w (I s) * (∏ r ∈ univ.erase s, y r (I r)) * t I := by
  refine sum_congr rfl fun I _ => ?_
  rw [← mul_prod_erase univ _ (mem_univ s), update_self]
  refine congrArg (fun c => w (I s) * c * t I) (prod_congr rfl fun r hr => ?_)
  rw [update_of_ne (ne_of_mem_erase hr)]

/-- The Christoffel terms of a covariant derivative on vectors. -/
theorem sum_christoffel (Γ : ι → ι → ι → ℝ) (t : (κ → ι) → ℝ) (x : ι → ℝ) (y : κ → ι → ℝ)
    (s : κ) :
    ∑ i, ∑ I, x i * (∏ r, y r (I r)) * ∑ l, Γ i (I s) l * t (update I s l) =
      contraction t (update y s fun l => ∑ i, ∑ k, x i * y s k * Γ i k l) := by
  rw [contraction_update]
  have h : ∀ i, ∑ I, x i * (∏ r, y r (I r)) * ∑ l, Γ i (I s) l * t (update I s l) =
      ∑ I, ∑ k, x i * y s k * Γ i k (I s) * (∏ r ∈ univ.erase s, y r (I r)) * t I := fun i => by
    simp only [mul_sum]
    rw [← sum_update_swap s]
    refine sum_congr rfl fun I _ => sum_congr rfl fun k _ => ?_
    rw [← mul_prod_erase univ _ (mem_univ s), update_self, update_idem, update_eq_self]
    rw [prod_congr rfl fun r hr => by rw [update_of_ne (ne_of_mem_erase hr)]]
    ring
  simp only [h]
  rw [sum_comm]
  refine sum_congr rfl fun I _ => ?_
  simp only [sum_mul]

end Pointwise

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)) (p : M)

/-- The Levi-Civita data of a Riemannian metric over the smooth functions on the chart at `p`. -/
def chartData : LeviCivita (Fin n) (smoothAlgebra (chartAt (EuclideanSpace ℝ (Fin n)) p).target) :=
  coordinateData (Manifold.leviCivita.isMetricOn_chartMetric g p)

variable {g p} {x : M}

/-- The components of a tangent vector in the chart at `p`. -/
def components (p x : M) (v : TangentSpace (𝓡 n) x) : EuclideanSpace ℝ (Fin n) :=
  tangentCoordChange (𝓡 n) x p x v

/-- The symbols of a metric on two vectors. -/
theorem christoffel_eq_sum (m : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (y v w : Space n)
    (l : Fin n) : christoffel m y v w l =
      ∑ i, ∑ j, v i * w j * christoffel m y (vec i) (vec j) l := by
  simp only [← christoffelCLM_apply]
  conv_lhs => rw [← sum_smul_vec v, ← sum_smul_vec w]
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, WithLp.ofLp_sum,
    Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- **The official connection by the data**: in the chart at `p` the components of `∇_X Y` are
`X(Yˡ) + Γᵢⱼˡ Xⁱ Yʲ`, with `Γ` the symbols of the data. -/
theorem leviCivita_apply (hx : x ∈ (chartAt (EuclideanSpace ℝ (Fin n)) p).source)
    {Y : (y : M) → TangentSpace (𝓡 n) y}
    (hY : ContMDiffAt (𝓡 n) (𝓡 n).tangent ∞ (fun y => (⟨y, Y y⟩ : TangentBundle (𝓡 n) M)) x)
    (X : TangentSpace (𝓡 n) x) (l : Fin n) :
    components p x (Manifold.leviCivita g Y x X) l =
      fderiv ℝ (Manifold.leviCivita.chartField Y p) (chartAt (EuclideanSpace ℝ (Fin n)) p x)
          (components p x X) l +
        ∑ i, ∑ j, components p x X i * components p x (Y x) j *
          evalAt ⟨_, (chartAt (EuclideanSpace ℝ (Fin n)) p).map_source hx⟩
            ((chartData g p).Γ i j l) := by
  have h := congrArg (fun v : Space n => v l)
    (Manifold.leviCivita.chartField_apply_leviCivita (g := g) hx hY X)
  refine h.trans ?_
  rw [WithLp.ofLp_add, Pi.add_apply, christoffel_eq_sum]
  rfl

/-- The derivative of a function on the manifold, read in the chart at `p`. -/
theorem mvfderiv_eq_fderiv (hx : x ∈ (chartAt (EuclideanSpace ℝ (Fin n)) p).source) {F : M → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : DifferentiableAt ℝ f (chartAt (EuclideanSpace ℝ (Fin n)) p x))
    (hF : F =ᶠ[𝓝 x] f ∘ chartAt (EuclideanSpace ℝ (Fin n)) p) (X : TangentSpace (𝓡 n) x) :
    mvfderiv (𝓡 n) F x X =
      fderiv ℝ f (chartAt (EuclideanSpace ℝ (Fin n)) p x) (components p x X) := by
  have h1 := (mdifferentiableAt_atlas (I := 𝓡 n) (chart_mem_atlas _ p) hx).hasMFDerivAt
  rw [mfderiv_chartAt_eq_tangentCoordChange hx] at h1
  have h2 := (hf.hasFDerivAt.hasMFDerivAt.comp x h1).congr_of_eventuallyEq hF
  exact congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => L X) h2.mfderiv

/-- The data in the chart at `p`, by the other name of the coordinate expression of the metric. -/
theorem chartData_eq :
    chartData g p = coordinateData (isMetricOn_chartMetric g (chart_mem_atlas _ p)) :=
  leviCivita_ext rfl <| funext fun a => funext fun b => smoothAlgebra_ext fun z =>
    congrArg (fun B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ =>
      B (vec a) (vec b)) (Manifold.leviCivita.chartMetric_eq g z.2)

/-- **The Ricci tensor of a Riemannian manifold by the data.** -/
theorem ricciTensor_eq (hx : x ∈ (chartAt (EuclideanSpace ℝ (Fin n)) p).source)
    (v w : TangentSpace (𝓡 n) x) : ricciTensor g x v w =
      ∑ j, ∑ k, components p x v j * components p x w k *
        evalAt ⟨_, (chartAt (EuclideanSpace ℝ (Fin n)) p).map_source hx⟩
          ((chartData g p).ric j k) := by
  rw [ricciTensor_eq_ricci g (chart_mem_atlas _ p) hx, chartData_eq,
    mfderiv_chartAt_eq_tangentCoordChange hx]
  exact evalAt_ric (isMetricOn_chartMetric g (chart_mem_atlas _ p))
    ⟨_, (chartAt (EuclideanSpace ℝ (Fin n)) p).map_source hx⟩ _ _

/-- **The norm of the curvature tensor of a Riemannian manifold by the data.** -/
theorem curvatureNorm_eq (hx : x ∈ (chartAt (EuclideanSpace ℝ (Fin n)) p).source) :
    curvatureNorm g x = (chartData g p).curvNorm
      (evalAt ⟨_, (chartAt (EuclideanSpace ℝ (Fin n)) p).map_source hx⟩) 0 := by
  rw [curvatureNorm_eq_sqrt g (chart_mem_atlas _ p) hx, chartData_eq, curvNorm_zero]

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The value at `x` of the covariant tensor with the components `T` in the chart at `p`, on the
tangent vectors `v s` at `x`. -/
def tensorValue (p : M)
    (T : (κ → Fin n) → smoothAlgebra (chartAt (EuclideanSpace ℝ (Fin n)) p).target) (x : M)
    (v : κ → TangentSpace (𝓡 n) x) : ℝ :=
  contraction (fun I => extendZero (T I).1 (chartAt (EuclideanSpace ℝ (Fin n)) p x))
    fun s l => components p x (v s) l

/-- **The covariant derivative of tensors is the one induced by the official connection**: for a
covariant tensor `T` and vector fields, `(∇T)(X, Y₁, …) = X (T (Y₁, …)) - ∑ T (…, ∇_X Yₛ, …)`. -/
theorem tensorValue_nabla (hx : x ∈ (chartAt (EuclideanSpace ℝ (Fin n)) p).source)
    (T : (κ → Fin n) → smoothAlgebra (chartAt (EuclideanSpace ℝ (Fin n)) p).target)
    {Y : κ → (y : M) → TangentSpace (𝓡 n) y}
    (hY : ∀ s, ContMDiffAt (𝓡 n) (𝓡 n).tangent ∞
      (fun y => (⟨y, Y s y⟩ : TangentBundle (𝓡 n) M)) x)
    (X : TangentSpace (𝓡 n) x) :
    tensorValue p ((chartData g p).nabla T) x (fun o => o.elim X fun s => Y s x) =
      mvfderiv (𝓡 n) (fun y => tensorValue p T y fun s => Y s y) x X -
        ∑ s, tensorValue p T x
          (update (fun s => Y s x) s (Manifold.leviCivita g (Y s) x X)) := by
  have hzt := (chartAt (EuclideanSpace ℝ (Fin n)) p).map_source hx
  set z : EuclideanSpace ℝ (Fin n) := chartAt (EuclideanSpace ℝ (Fin n)) p x with hz
  set V : EuclideanSpace ℝ (Fin n) := components p x X with hV
  set y : κ → Fin n → ℝ := fun s l => components p x (Y s x) l with hy
  set t : (κ → Fin n) → ℝ := fun I => extendZero (T I).1 z with ht
  set dY : κ → Fin n → ℝ := fun s l =>
    fderiv ℝ (Manifold.leviCivita.chartField (Y s) p) z V l with hdY
  set Γ : Fin n → Fin n → Fin n → ℝ := fun i j l =>
    evalAt ⟨z, hzt⟩ ((chartData g p).Γ i j l) with hΓ
  -- the fields and the tensor in the chart
  have hYz : ∀ s, DifferentiableAt ℝ (Manifold.leviCivita.chartField (Y s) p) z := fun s =>
    (Manifold.leviCivita.contDiffAt_chartField hx (hY s)).differentiableAt (by simp)
  have hTz : ∀ I, DifferentiableAt ℝ (extendZero (T I).1) z := fun I =>
    ((contDiffOn_extendZero (T I)).contDiffAt
      ((chartAt (EuclideanSpace ℝ (Fin n)) p).open_target.mem_nhds hzt)).differentiableAt (by simp)
  have key : ∀ (s : κ) (q : M) (w : EuclideanSpace ℝ (Fin n)),
      (chartAt (EuclideanSpace ℝ (Fin n)) p).symm w = q →
        Manifold.leviCivita.chartField (Y s) p w = components p q (Y s q) := fun s q w hw => by
    subst hw
    rfl
  have hyz : ∀ s l, Manifold.leviCivita.chartField (Y s) p z l = y s l := fun s l =>
    congrArg (fun v : EuclideanSpace ℝ (Fin n) => v l)
      (key s x z ((chartAt (EuclideanSpace ℝ (Fin n)) p).left_inv hx))
  -- the derivative of the function `T (Y₁, …)`
  have hd := HasFDerivAt.fun_sum (u := univ) fun I (_ : I ∈ univ) =>
    (HasFDerivAt.finsetProd (u := univ) fun s _ =>
      ((EuclideanSpace.proj (𝕜 := ℝ) (I s)).hasFDerivAt.comp z (hYz s).hasFDerivAt)).mul
        (hTz I).hasFDerivAt
  have h1 : mvfderiv (𝓡 n) (fun y => tensorValue p T y fun s => Y s y) x X =
      ∑ I, ((∏ s, y s (I s)) * fderiv ℝ (extendZero (T I).1) z V) +
        ∑ s, contraction t (update y s (dY s)) := by
    rw [mvfderiv_eq_fderiv hx hd.differentiableAt ?_ X, hd.fderiv]
    · simp only [contraction_update]
      rw [sum_comm, ← sum_add_distrib, _root_.sum_apply]
      refine sum_congr rfl fun I _ => ?_
      simp only [add_apply, smul_apply, _root_.sum_apply, comp_apply, ContinuousLinearMap.comp_apply,
        PiLp.proj_apply, hyz, smul_eq_mul, mul_sum]
      refine congrArg₂ (· + ·) rfl (sum_congr rfl fun s _ => ?_)
      rw [mul_comm, mul_comm (dY s (I s))]
    · filter_upwards [(chartAt (EuclideanSpace ℝ (Fin n)) p).open_source.mem_nhds hx] with q hq
      refine sum_congr rfl fun I _ => ?_
      refine congrArg₂ (· * ·) (prod_congr rfl fun s _ => ?_) rfl
      exact congrArg (fun v : EuclideanSpace ℝ (Fin n) => v (I s))
        (key s q _ ((chartAt (EuclideanSpace ℝ (Fin n)) p).left_inv hq)).symm
  -- the terms with the official connection
  have h2 : ∀ s, tensorValue p T x (update (fun s => Y s x) s (Manifold.leviCivita g (Y s) x X)) =
      contraction t (update y s (dY s)) +
        contraction t (update y s fun l => ∑ i, ∑ k, V i * y s k * Γ i k l) := fun s => by
    have e : (fun r l => components p x (update (fun s => Y s x) s
        (Manifold.leviCivita g (Y s) x X) r) l) =
        update y s fun l => dY s l + ∑ i, ∑ k, V i * y s k * Γ i k l := by
      funext r l
      rcases eq_or_ne r s with rfl | hr
      · rw [update_self, update_self]
        exact leviCivita_apply hx (hY r) X l
      · rw [update_of_ne hr, update_of_ne hr]
    rw [tensorValue, e]
    simp only [contraction_update, add_mul, sum_add_distrib]
    rfl
  -- the derivative of the components
  have h3 : tensorValue p ((chartData g p).nabla T) x (fun o => o.elim X fun s => Y s x) =
      ∑ I, ((∏ s, y s (I s)) * fderiv ℝ (extendZero (T I).1) z V) -
        ∑ s, ∑ i, ∑ I, V i * (∏ r, y r (I r)) * ∑ l, Γ i (I s) l * t (update I s l) := by
    have hev : ∀ f : smoothAlgebra (chartAt (EuclideanSpace ℝ (Fin n)) p).target,
        extendZero f.1 z = evalAt ⟨z, hzt⟩ f := fun f => extendZero_of_mem f.1 hzt
    have e : ∀ i I, extendZero ((chartData g p).nabla T (TensorCalc.cons i I)).1 z =
        pd i (extendZero (T I).1) z - ∑ s, ∑ l, Γ i (I s) l * t (update I s l) := fun i I => by
      rw [hev, LeviCivita.nabla, cov_cons, map_sub, map_sum, chartData,
        evalAt_d _ _ fun w => (extendZero_coe (T I).1 w).symm]
      simp only [map_sum, map_mul, ht, hev]
      rfl
    rw [tensorValue, contraction, TensorCalc.sum_cons]
    simp only [Fintype.prod_option, TensorCalc.cons_none, TensorCalc.cons_some]
    refine (sum_congr rfl fun i _ => sum_congr rfl fun I _ =>
      congrArg (V i * (∏ s, y s (I s)) * ·) (e i I)).trans ?_
    simp only [mul_sub, sum_sub_distrib]
    congr 1
    · rw [sum_comm]
      refine sum_congr rfl fun I _ => ?_
      rw [fderiv_apply_eq_sum, mul_sum]
      exact sum_congr rfl fun i _ => by ring
    · rw [sum_comm (γ := κ)]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm (γ := κ)]
      exact sum_congr rfl fun I _ => mul_sum _ _ _
  rw [h1, h3, sum_congr rfl fun s _ => h2 s, sum_congr rfl fun s _ => sum_christoffel Γ t V y s,
    sum_add_distrib]
  ring

end Published2.Links.TensorCalculus
