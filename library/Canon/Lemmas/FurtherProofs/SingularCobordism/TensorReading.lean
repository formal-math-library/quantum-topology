/-
Covariant derivatives of all orders over a cobordism.
-/
import Canon.Lemmas.InstantonFloer.SobolevSections.HigherDerivatives
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationValues
import Canon.Lemmas.FurtherProofs.SingularCobordism.Derivatives
import Canon.Lemmas.FurtherProofs.SingularCobordism.Gradient

/-!
# Covariant derivatives of all orders over a cobordism

On a manifold over the complement of a surface and a sheet in `ℝ × S³` tensors with components in
the frame `(∂/∂t, e₁, e₂, e₃)` are sections of a bundle.  Their covariant derivatives over the
manifold are those over `ℝ × S³`.

## Main definition

* `FurtherProofs.InstantonKnot.IsTensorReading`: tensors as sections.

## Main results

* `FurtherProofs.InstantonKnot.IsCobordismReading.isTensorReading`: tensors of order zero.
* `FurtherProofs.InstantonKnot.IsTensorReading.forms`: tensors of the next order.
* `FurtherProofs.InstantonKnot.IsCobordismReading.orderSize_readPath`: **the derivatives of
  one-forms** of all orders.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace ENNReal Matrix
open SingularInstanton Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N] [BoundarylessManifold I N] {T : MetricFrame I N 4}
  {W : ℝ → Set ℍ[ℝ]} {G R : Gram4} {A₀ : PairPath} {F : QuaternionBundle T} {p : N → ℝ × ℍ[ℝ]}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {Q : MetricBundle T V} {n : ℕ} {L : N → ((Fin n → Fin 4) → ℍ[ℝ]) →ₗ[ℝ] V} {y : N}

section Coframe

/-- The form of the frame that is dual to the vector `ν`. -/
private def dualForm (ν : Fin 4) : PairPath := fun _ =>
  (fun _ => Pi.single (M := fun _ : Fin 4 => ℍ[ℝ]) ν 1 0,
    fun a _ => Pi.single (M := fun _ : Fin 4 => ℍ[ℝ]) ν 1 a.succ)

private theorem component_dualForm (ν σ : Fin 4) :
    component (dualForm ν) σ = fun _ _ => Pi.single (M := fun _ : Fin 4 => ℍ[ℝ]) ν 1 σ :=
  Fin.cases rfl (fun _ => rfl) σ

/-- The covariant derivative of a form of the frame. -/
private theorem gradient_dualForm (ν μ σ : Fin 4) (t : ℝ) (x : ℍ[ℝ]) :
    SobolevData.gradient G A₀ (dualForm ν) μ σ t x =
      (-∑ τ, koszul G μ σ τ t x * (G t x)⁻¹ τ ν) • (1 : ℍ[ℝ]) := by
  have h (σ : Fin 4) : formComponent (dualForm ν) σ =
      fun _ _ => Pi.single (M := fun _ : Fin 4 => ℍ[ℝ]) ν 1 σ := Fin.cases rfl (fun _ => rfl) σ
  have h1 : alongFrame μ (fun _ _ => Pi.single (M := fun _ : Fin 4 => ℍ[ℝ]) ν 1 σ) t x = 0 := by
    refine Fin.cases (deriv_const t _) (fun a => ?_) μ
    exact (frameDeriv_eq_of_hasFDerivAt a (hasFDerivAt_const _ x)).trans (by simp)
  have h2 (q : ℍ[ℝ]) : ⁅q, Pi.single (M := fun _ : Fin 4 => ℍ[ℝ]) ν 1 σ⁆ = 0 := by
    rcases eq_or_ne σ ν with rfl | h
    · simp [Ring.lie_def]
    · simp [Ring.lie_def, h]
  simp only [SobolevData.gradient, h, h1, h2, zero_add, zero_sub]
  rw [Finset.sum_eq_single ν (fun ρ _ hρ => by simp [hρ]) (by simp), Pi.single_eq_same,
    ← Finset.sum_smul, neg_smul]

/-- The forms of the frame `(∂/∂t, e₁, e₂, e₃)` in the orthonormal frame. -/
private def coframe (R : Gram4) (p : N → ℝ × ℍ[ℝ]) (ν : Fin 4) (y : N) :
    PiLp 2 fun _ : Fin 4 => ℝ :=
  WithLp.toLp 2 fun j => R (p y).1 (p y).2 j ν

omit [TopologicalSpace N] in
private theorem mapForm_readPath_dualForm (ν : Fin 4) (y : N) :
    mapForm 4 (innerₗ ℍ[ℝ] 1) (readPath R p (dualForm ν) y) = coframe R p ν y := by
  refine PiLp.ext fun j => ?_
  change (inner ℝ 1 (∑ σ, R (p y).1 (p y).2 j σ • component (dualForm ν) σ (p y).1 (p y).2) : ℝ) = _
  simp only [component_dualForm]
  rw [Finset.sum_eq_single ν (fun ρ _ hρ => by simp [hρ]) (by simp), Pi.single_eq_same,
    real_inner_smul_right, real_inner_self_eq_norm_sq]
  simp [coframe]

/-- **The covariant derivative of the forms of the frame.** -/
private theorem isSmoothAt_coframe_and_deriv_eq (h : IsCobordismReading W G A₀ R F p)
    (hy : (p y).2 ∈ W (p y).1) (ν : Fin 4) :
    (MetricBundle.trivial T ℝ).forms.IsSmoothAt (coframe R p ν) y ∧
      ∀ i j, (MetricBundle.trivial T ℝ).forms.deriv i (coframe R p ν) y j =
        -∑ μ, ∑ σ, R (p y).1 (p y).2 i μ * R (p y).1 (p y).2 j σ *
          ∑ τ, koszul G μ σ τ (p y).1 (p y).2 * (G (p y).1 (p y).2)⁻¹ τ ν := by
  have hs (σ : Fin 4) : IsSmoothOver W (component (dualForm ν) σ) := by
    rw [component_dualForm]
    exact contDiffOn_const
  have h1 := h.isSmoothAt_readPath hs hy
  have h2 : coframe R p ν = fun z => mapForm 4 (innerₗ ℍ[ℝ] 1) (readPath R p (dualForm ν) z) :=
    funext fun z => (mapForm_readPath_dualForm ν z).symm
  refine ⟨h2 ▸ F.isParallel_re.forms.isSmoothAt h1, fun i j => ?_⟩
  rw [h2, F.isParallel_re.forms.deriv h1.isDiffAt, mapForm_apply, h.deriv_readPath hs hy]
  simp only [gradient_dualForm, map_sum, map_smul, innerₗ_apply_apply, real_inner_self_eq_norm_sq,
    norm_one, one_pow, smul_eq_mul, mul_one, mul_neg, Finset.sum_neg_distrib]

end Coframe

/-- Tensors of order `n` with values in the quaternions over the part `{(t, x) | x ∈ W t}` of
`ℝ × S³` are sections of the bundle `Q`: the tensor with the components `X` at the point `p y` is
the vector `L y X` of the fibre at `y`.  The lengths are those of the metric `G`, and the covariant
derivatives those of `G` and the connection `A₀`. -/
structure IsTensorReading (W : ℝ → Set ℍ[ℝ]) (G : Gram4) (A₀ : PairPath) (R : Gram4)
    (p : N → ℝ × ℍ[ℝ]) (Q : MetricBundle T V) (n : ℕ)
    (L : N → ((Fin n → Fin 4) → ℍ[ℝ]) →ₗ[ℝ] V) : Prop where
  inner_eq {y : N} (hy : (p y).2 ∈ W (p y).1) (X Y : (Fin n → Fin 4) → ℍ[ℝ]) :
    ⟪L y X, L y Y⟫ = multiInner (G (p y).1 (p y).2)⁻¹ X Y
  isSmoothAt {y : N} (hy : (p y).2 ∈ W (p y).1) {X : (Fin n → Fin 4) → ℝ → ℍ[ℝ] → ℍ[ℝ]}
    (hX : ∀ k, IsSmoothOver W (X k)) : Q.IsSmoothAt (fun z => L z fun k => X k (p z).1 (p z).2) y
  deriv_eq {y : N} (hy : (p y).2 ∈ W (p y).1) {X : (Fin n → Fin 4) → ℝ → ℍ[ℝ] → ℍ[ℝ]}
    (hX : ∀ k, IsSmoothOver W (X k)) (i : Fin 4) :
    Q.deriv i (fun z => L z fun k => X k (p z).1 (p z).2) y =
      ∑ μ, R (p y).1 (p y).2 i μ • L y fun k => tensorDeriv G A₀ X (Fin.cons μ k) (p y).1 (p y).2

/-- The inner product of tensors through their contractions with the vectors of the frame. -/
theorem _root_.SingularInstanton.multiInner_succ (M : Matrix (Fin 4) (Fin 4) ℝ)
    (X Y : (Fin (n + 1) → Fin 4) → ℍ[ℝ]) : multiInner M X Y = ∑ ν, ∑ σ,
      M ν σ * multiInner M (fun k => X (Fin.cons ν k)) fun k => Y (Fin.cons σ k) := by
  have h (f : (Fin (n + 1) → Fin 4) → ℝ) : ∑ k, f k = ∑ ν, ∑ k, f (Fin.cons ν k) := by
    rw [← (Fin.consEquiv fun _ => Fin 4).sum_comp, Fintype.sum_prod_type]
    rfl
  simp only [multiInner, h, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.mul_sum,
    mul_assoc]
  exact Finset.sum_congr rfl fun ν _ => Finset.sum_comm

/-- The derivatives along the frame as values of the differential. -/
private theorem surfaceDeriv_single (f : ℝ → ℍ[ℝ] → ℍ[ℝ]) (q : ℝ × ℍ[ℝ]) (μ : Fin 4) :
    surfaceDeriv f q (Pi.single μ 1) = alongFrame μ f q.1 q.2 :=
  Fin.cases (surfaceDeriv_single_zero f q) (surfaceDeriv_single_succ f q) μ

omit [FiniteDimensional ℝ E] [BoundarylessManifold I N] in
/-- **Tensors of order zero** are sections of the bundle itself. -/
theorem IsCobordismReading.isTensorReading (h : IsCobordismReading W G A₀ R F p) :
    IsTensorReading W G A₀ R p F.toMetricBundle 0 fun _ => LinearMap.proj Fin.elim0 where
  inner_eq _ X Y := by
    rw [multiInner, Fintype.sum_subsingleton _ Fin.elim0, Fintype.sum_subsingleton _ Fin.elim0,
      Fin.prod_univ_zero, one_mul]
    rfl
  isSmoothAt {y} hy X hX := by
    obtain ⟨k, hk, h1⟩ := h.exists_gauge hy
    refine (MetricBundle.isSmoothAt_iff hk).2
      ((h.contMDiffAt_comp (hX Fin.elim0) hy).congr_of_eventuallyEq ?_)
    filter_upwards [(T.isOpen_source k).mem_nhds hk] with z hz using (h1 z hz).2.2.1 _
  deriv_eq {y} hy X hX i := by
    have hA (μ : Fin 4) : component A₀ μ = formComponent A₀ μ := Fin.cases rfl (fun _ => rfl) μ
    refine ((h.isDiffAt_and_deriv_eq hy ((h.contMDiffAt_comp (hX Fin.elim0) hy).mdifferentiableAt
      (by simp))).2 i).trans ?_
    have h1 (c : Fin 4 → ℝ) (a : Fin 4 → ℍ[ℝ]) (q : ℍ[ℝ]) :
        ⁅∑ μ, c μ • a μ, q⁆ = ∑ μ, c μ • ⁅a μ, q⁆ := by
      simp only [Ring.lie_def, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
        smul_sub, Finset.sum_sub_distrib]
    rw [h.frameDeriv_comp (hX Fin.elim0) hy, surfaceDeriv_eq_sum]
    refine (congrArg (_ + ·) (h1 _ _ _)).trans ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [surfaceDeriv_single, ← smul_add, hA]
    simp [tensorDeriv]

/-- Tensors of the next order as one-forms with values in tensors. -/
def formsReading (R : Gram4) (p : N → ℝ × ℍ[ℝ]) (L : N → ((Fin n → Fin 4) → ℍ[ℝ]) →ₗ[ℝ] V) (y : N) :
    ((Fin (n + 1) → Fin 4) → ℍ[ℝ]) →ₗ[ℝ] PiLp 2 fun _ : Fin 4 => V where
  toFun X := WithLp.toLp 2 fun j => ∑ ν, R (p y).1 (p y).2 j ν • L y fun k => X (Fin.cons ν k)
  map_add' X Y := PiLp.ext fun j => by
    simp only [PiLp.add_apply, ← Finset.sum_add_distrib, ← smul_add, ← map_add]
    rfl
  map_smul' c X := PiLp.ext fun j => by
    simp only [PiLp.smul_apply, Finset.smul_sum, smul_comm c, ← map_smul, RingHom.id_apply]
    rfl

omit [TopologicalSpace N] [FiniteDimensional ℝ V] in
/-- One-forms with values in tensors as sums of products. -/
private theorem formsReading_eq (R : Gram4) (p : N → ℝ × ℍ[ℝ])
    (L : N → ((Fin n → Fin 4) → ℍ[ℝ]) →ₗ[ℝ] V) (X : N → (Fin (n + 1) → Fin 4) → ℍ[ℝ]) :
    (fun y => formsReading R p L y (X y)) = fun y => ∑ ν, (mapForm 4 ∘ₗ (LinearMap.lsmul ℝ V).flip)
      (L y fun k => X y (Fin.cons ν k)) (coframe R p ν y) := by
  refine funext fun y => PiLp.ext fun j => ?_
  simp [formsReading, coframe]

/-- The covariant derivative of a one-form with values in tensors at a point. -/
private theorem sum_smul_sub {U : Type*} [AddCommGroup U] [Module ℝ U] (a b : Fin 4 → ℝ)
    (D : Fin 4 → Fin 4 → U) (Z : Fin 4 → U) (Γ : Fin 4 → Fin 4 → Fin 4 → ℝ) :
    ∑ ν, (b ν • ∑ μ, a μ • D μ ν + (-∑ μ, ∑ σ, a μ * b σ * Γ μ σ ν) • Z ν) =
      ∑ μ, a μ • ∑ ν, b ν • (D μ ν - ∑ ρ, Γ μ ν ρ • Z ρ) := by
  have h1 : ∑ ν, b ν • ∑ μ, a μ • D μ ν = ∑ μ, a μ • ∑ ν, b ν • D μ ν := by
    simp only [Finset.smul_sum, smul_smul, mul_comm (b _)]
    exact Finset.sum_comm
  have h2 : ∑ ν, (∑ μ, ∑ σ, a μ * b σ * Γ μ σ ν) • Z ν =
      ∑ μ, a μ • ∑ ν, b ν • ∑ ρ, Γ μ ν ρ • Z ρ := by
    simp only [Finset.smul_sum, smul_smul, Finset.sum_smul, ← mul_assoc]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun μ _ => Finset.sum_comm
  simp only [neg_smul, ← sub_eq_add_neg, Finset.sum_sub_distrib, smul_sub, h1, h2]

omit [FiniteDimensional ℝ E] [BoundarylessManifold I N] [FiniteDimensional ℝ V] in
private theorem deriv_sum {f : Fin 4 → N → V} (hf : ∀ ν, Q.IsDiffAt (f ν) y) (i : Fin 4) :
    Q.deriv i (fun z => ∑ ν, f ν z) y = ∑ ν, Q.deriv i (f ν) y := by
  simp only [Fin.sum_univ_four]
  rw [MetricBundle.deriv_add (((hf 0).add (hf 1)).add (hf 2)) (hf 3),
    MetricBundle.deriv_add ((hf 0).add (hf 1)) (hf 2), MetricBundle.deriv_add (hf 0) (hf 1)]

/-- **Tensors of the next order** are one-forms with values in the bundle. -/
theorem IsTensorReading.forms (hL : IsTensorReading W G A₀ R p Q n L)
    (h : IsCobordismReading W G A₀ R F p) :
    IsTensorReading W G A₀ R p Q.forms (n + 1) (formsReading R p L) where
  inner_eq {y} hy X Y := by
    have h1 (ν σ : Fin 4) : ∑ j, R (p y).1 (p y).2 j σ * R (p y).1 (p y).2 j ν =
        (G (p y).1 (p y).2)⁻¹ σ ν := congrFun (congrFun (h.transpose_mul_self hy) σ) ν
    rw [multiInner_succ, PiLp.inner_apply]
    simp only [formsReading, LinearMap.coe_mk, AddHom.coe_mk, sum_inner, inner_sum,
      real_inner_smul_left, real_inner_smul_right, hL.inner_eq hy, ← h1, Finset.sum_mul]
    refine Finset.sum_comm.trans ((Finset.sum_congr rfl fun ν _ => Finset.sum_comm).trans
      (Finset.sum_comm.trans (Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ν _ =>
        Finset.sum_congr rfl fun j _ => ?_)))
    ring
  isSmoothAt {y} hy X hX := by
    have h1 (ν : Fin 4) := Q.isParallelPairing_smul.flip.forms.isSmoothAt
      (hL.isSmoothAt hy fun k => hX (Fin.cons ν k)) (isSmoothAt_coframe_and_deriv_eq h hy ν).1
    rw [formsReading_eq]
    simp only [Fin.sum_univ_four]
    exact (((h1 0).add (h1 1)).add (h1 2)).add (h1 3)
  deriv_eq {y} hy X hX i := by
    have h1 (ν : Fin 4) := hL.isSmoothAt hy fun k => hX (Fin.cons ν k)
    have h2 (ν : Fin 4) := isSmoothAt_coframe_and_deriv_eq h hy ν
    rw [formsReading_eq, deriv_sum fun ν => Q.isParallelPairing_smul.flip.forms.isDiffAt
      (h1 ν).isDiffAt (h2 ν).1.isDiffAt]
    refine PiLp.ext fun j => ?_
    have h3 (ν : Fin 4) : Q.forms.deriv i (fun z => (mapForm 4 ∘ₗ (LinearMap.lsmul ℝ V).flip)
        (L z fun k => X (Fin.cons ν k) (p z).1 (p z).2) (coframe R p ν z)) y j =
        R (p y).1 (p y).2 j ν • ∑ μ, R (p y).1 (p y).2 i μ • L y (fun k =>
          tensorDeriv G A₀ (fun k => X (Fin.cons ν k)) (Fin.cons μ k) (p y).1 (p y).2) +
        (-∑ μ, ∑ σ, R (p y).1 (p y).2 i μ * R (p y).1 (p y).2 j σ *
          ∑ τ, koszul G μ σ τ (p y).1 (p y).2 * (G (p y).1 (p y).2)⁻¹ τ ν) •
            L y fun k => X (Fin.cons ν k) (p y).1 (p y).2 := by
      rw [Q.isParallelPairing_smul.flip.forms.deriv (h1 ν).isDiffAt (h2 ν).1.isDiffAt i,
        ← (h2 ν).2, ← hL.deriv_eq hy fun k => hX (Fin.cons ν k)]
      rfl
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [h3]
    rw [sum_smul_sub, WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun μ _ => congrArg (R (p y).1 (p y).2 i μ • ·) ?_
    change _ = ∑ ν, R (p y).1 (p y).2 j ν • L y fun k =>
      tensorDeriv G A₀ X (Fin.cons μ (Fin.cons ν k)) (p y).1 (p y).2
    refine Finset.sum_congr rfl fun ν _ => congrArg (R (p y).1 (p y).2 j ν • ·) ?_
    simp only [← map_smul, ← map_sum, ← map_sub]
    refine congrArg (L y) (funext fun k => ?_)
    rw [tensorDeriv_cons_cons]
    simp

/-- **The derivatives of all orders.** -/
theorem IsTensorReading.orderSize_eq {L : N → ((Fin (n + 1) → Fin 4) → ℍ[ℝ]) →ₗ[ℝ] V}
    (hL : IsTensorReading W G A₀ R p Q (n + 1) L) (h : IsCobordismReading W G A₀ R F p)
    {u : PairPath} (hu : ∀ k i, IsSmoothOver W (higherDeriv G A₀ u k i)) (m : ℕ)
    (hy : (p y).2 ∈ W (p y).1) :
    Q.orderSize m (fun z => L z fun i => higherDeriv G A₀ u n i (p z).1 (p z).2) y =
      ∑ k ∈ Finset.range (m + 1), ENNReal.ofReal √(derivNormSq G A₀ u (n + k) (p y).1 (p y).2) := by
  have h1 : ‖L y fun i => higherDeriv G A₀ u n i (p y).1 (p y).2‖ₑ =
      ENNReal.ofReal √(derivNormSq G A₀ u n (p y).1 (p y).2) := by
    rw [← ofReal_norm, norm_eq_sqrt_real_inner, hL.inner_eq hy]
    rfl
  induction m generalizing n V with
  | zero => simp [MetricBundle.orderSize_zero, h1]
  | succ m ih =>
    have h2 : Q.gradient (fun z => L z fun i => higherDeriv G A₀ u n i (p z).1 (p z).2) =ᶠ[𝓝 y]
        fun z => formsReading R p L z fun i => higherDeriv G A₀ u (n + 1) i (p z).1 (p z).2 := by
      obtain ⟨k, hk, hT⟩ := h.exists_gauge hy
      filter_upwards [(T.isOpen_source k).mem_nhds hk] with z hz
      exact PiLp.ext fun i => hL.deriv_eq (hT z hz).1 (hu n) i
    have h3 := ih (hL.forms h) (by
      rw [← ofReal_norm, norm_eq_sqrt_real_inner, (hL.forms h).inner_eq hy]
      rfl)
    rw [MetricBundle.orderSize_succ, Finset.sum_range_succ', h1, add_comm, add_zero,
      MetricBundle.orderSize_congr_of_eventuallyEq m h2, h3]
    simp only [add_assoc, add_comm 1]

section Smooth

variable {u : PairPath}

private theorem component_eq_formComponent (u : PairPath) (μ : Fin 4) :
    component u μ = formComponent u μ := Fin.cases rfl (fun _ => rfl) μ

omit [FiniteDimensional ℝ E] [BoundarylessManifold I N] in
private theorem isSmoothOver_gram_inv (h : IsCobordismReading W G A₀ R F p) (σ ρ : Fin 4) :
    IsSmoothOver W fun t x => (G t x)⁻¹ σ ρ :=
  (ContDiffOn.sum (s := Finset.univ) fun k _ =>
    (h.isSmoothOver k σ).mul (h.isSmoothOver k ρ)).congr fun _ hq =>
      (congrFun (congrFun (h.transpose_mul_self hq) σ) ρ).symm

omit [FiniteDimensional ℝ E] [BoundarylessManifold I N] in
/-- Covariant derivatives of smooth tensors are smooth. -/
private theorem isSmoothOver_tensorDeriv (h : IsCobordismReading W G A₀ R F p)
    (hW : ∀ t, ∀ x ∈ W t, ‖x‖ = 1) (hA : ∀ μ, IsSmoothOver W (component A₀ μ))
    {X : (Fin n → Fin 4) → ℝ → ℍ[ℝ] → ℍ[ℝ]} (hX : ∀ k, IsSmoothOver W (X k))
    (i : Fin (n + 1) → Fin 4) : IsSmoothOver W (tensorDeriv G A₀ X i) := by
  simp only [component_eq_formComponent] at hA
  have hG := h.isSmoothOver_gram
  have ha {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℝ → ℍ[ℝ] → V}
      (hf : IsSmoothOver W f) (μ : Fin 4) : IsSmoothOver W (alongFrame μ f) := fun q hq =>
    (contDiffAt_alongFrame h.isOpen hW (fun q hq => hf.contDiffAt (h.isOpen.mem_nhds hq)) μ q
      hq).contDiffWithinAt
  have hK (μ ν σ : Fin 4) : IsSmoothOver W (koszul G μ ν σ) :=
    ((((ha (hG ν σ) μ).add (ha (hG μ σ) ν)).sub (ha (hG μ ν) σ)).add (ContDiffOn.sum fun τ _ =>
      ((contDiffOn_const.mul (hG τ σ)).sub (contDiffOn_const.mul (hG τ μ))).add
        (contDiffOn_const.mul (hG τ ν)))).div_const 2
  exact ((ha (hX _) _).add (((hA _).mul (hX _)).sub ((hX _).mul (hA _)))).sub
    (ContDiffOn.sum fun k _ => ContDiffOn.sum fun ρ _ =>
      (ContDiffOn.sum fun σ _ => (hK _ _ σ).mul (isSmoothOver_gram_inv h σ ρ)).smul (hX _))

variable (h : IsCobordismReading W G A₀ R F p) (hW : ∀ t, ∀ x ∈ W t, ‖x‖ = 1)
  (hA : ∀ μ, IsSmoothOver W (component A₀ μ)) (hu : ∀ μ, IsSmoothOver W (component u μ))
include h hW hA hu

omit [FiniteDimensional ℝ E] [BoundarylessManifold I N] in
private theorem isSmoothOver_higherDeriv (k : ℕ) (i : Fin (k + 1) → Fin 4) :
    IsSmoothOver W (higherDeriv G A₀ u k i) := by
  induction k with
  | zero =>
    have h1 := hu (i 0)
    rwa [component_eq_formComponent] at h1
  | succ k ih => exact isSmoothOver_tensorDeriv h hW hA ih i

omit [FiniteDimensional ℝ E] [BoundarylessManifold I N] in
/-- The lengths of the derivatives are smooth. -/
theorem IsCobordismReading.isSmoothOver_derivNormSq (k : ℕ) :
    IsSmoothOver W (derivNormSq G A₀ u k) :=
  ContDiffOn.sum fun _ _ => ContDiffOn.sum fun _ _ =>
    (contDiffOn_prod fun _ _ => isSmoothOver_gram_inv h _ _).mul
      ((isSmoothOver_higherDeriv h hW hA hu k _).inner ℝ (isSmoothOver_higherDeriv h hW hA hu k _))

/-- **The derivatives of a one-form of all orders** in the orthonormal frame. -/
theorem IsCobordismReading.orderSize_readPath (m : ℕ) (hy : (p y).2 ∈ W (p y).1) :
    F.forms.orderSize m (readPath R p u) y =
      ∑ k ∈ Finset.range (m + 1), ENNReal.ofReal √(derivNormSq G A₀ u k (p y).1 (p y).2) := by
  have h1 : readPath R p u = fun z => formsReading R p (fun _ => LinearMap.proj Fin.elim0) z
      fun i => higherDeriv G A₀ u 0 i (p z).1 (p z).2 := by
    refine funext fun z => PiLp.ext fun j => ?_
    change ∑ ν, R (p z).1 (p z).2 j ν • component u ν (p z).1 (p z).2 = _
    simp only [component_eq_formComponent]
    rfl
  rw [h1]
  refine ((h.isTensorReading.forms h).orderSize_eq h (isSmoothOver_higherDeriv h hW hA hu) m
    hy).trans ?_
  simp only [zero_add]

end Smooth

end FurtherProofs.InstantonKnot
