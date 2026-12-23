/-
Relations between the curvature and the gradients of two functions of connections.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.PathRelations
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.Quotients

/-!
# Relations of gradients

Two relations between a one-form `v`, the curvature of a connection and the gradient of a slice term
`R`, with bounded coefficients.  Either `v` is a combination of the curvature and of the gradient,
or the products of `v` with the values of the Hessian of a multiple of `R` are determined by the
gradient.  Along a path of connections which runs against the gradient of the Chern-Simons function,
perturbed by `S`, the gradient of `S` has one of these relations on an interval if all the gradients
are dependent there.

## Main definitions

* `FurtherProofs.Orbifold.SliceTerm.IsSpanned`: a combination of the curvature and the gradient.
* `FurtherProofs.Orbifold.SliceTerm.IsTied`: the products with the values of the Hessian.

## Main results

* `FurtherProofs.Orbifold.SliceTerm.IsSpanned.gaugeTransform`,
  `FurtherProofs.Orbifold.SliceTerm.IsTied.gaugeTransform`: both relations are gauge invariant.
* `FurtherProofs.Orbifold.SliceTerm.exists_Ioo_isSpanned`,
  `FurtherProofs.Orbifold.SliceTerm.exists_Ioo_isTied`: both relations along a path.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.InstantonKnot (pathVelocity)

noncomputable section

namespace FurtherProofs.Orbifold

open QuaternionBundle (conjPair conjPairs)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [OrbifoldSpace I N] [MeasurableSpace N]
  [BorelSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T} {R S : SliceTerm F} {K : ℝ}
  {A v : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {a : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {α β : ℝ}

namespace SliceTerm

variable (R K A v) in
/-- The form `v` is a combination of the curvature of `A` and of the gradient of `R`, with
coefficients of absolute value at most `K`. -/
def IsSpanned : Prop :=
  ∃ p q : ℝ, |p| ≤ K ∧ |q| ≤ K ∧ v = p • F.starCurvature A + q • R.toFun A

/-- **Gauge invariance** of the first relation. -/
theorem IsSpanned.gaugeTransform {u : N → ℍ[ℝ]} (h : R.IsSpanned K A (S.toFun A))
    (hA : F.IsConnection A) (hu : u ∈ F.gaugeGroup) :
    R.IsSpanned K (F.gaugeTransform u A) (S.toFun (F.gaugeTransform u A)) := by
  obtain ⟨p, q, hp, hq, h⟩ := h
  refine ⟨p, q, hp, hq, funext fun x => PiLp.ext fun i => ?_⟩
  have h1 : F.curvature (F.gaugeTransform u A) (i + 1) (i + 2) x =
      (u x)⁻¹ * F.curvature A (i + 1) (i + 2) x * u x :=
    QuaternionBundle.curvature_gaugeTransform (hA.1.isDiffAt x) (hu.1.isSmoothAt x)
      (QuaternionBundle.ne_zero_of_mem_gaugeGroup hu x) ..
  have h2 : S.toFun A x i = p • F.curvature A (i + 1) (i + 2) x + q • R.toFun A x i :=
    congrArg (fun v : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => v i) (congrFun h x)
  rw [S.toFun_gaugeTransform hA hu, h2]
  show _ = p • F.curvature (F.gaugeTransform u A) (i + 1) (i + 2) x +
    q • R.toFun (F.gaugeTransform u A) x i
  rw [h1, R.toFun_gaugeTransform hA hu, mul_add, add_mul, mul_smul_comm, mul_smul_comm,
    smul_mul_assoc, smul_mul_assoc]

/-- **A gradient in the span of the curvature and another gradient** at all times of an interval:
the first relation holds on a smaller one. -/
theorem exists_Ioo_isSpanned (ha : F.IsConnectionPath a) (hαβ : α < β)
    (h : ∀ t ∈ Ioo α β, S.toFun (a t) ∈ Submodule.span ℝ {R.toFun (a t), F.starCurvature (a t)}) :
    ∃ α' β' K, α ≤ α' ∧ α' < β' ∧ β' ≤ β ∧
      ∀ t ∈ Ioo α' β', R.IsSpanned K (a t) (S.toFun (a t)) :=
  exists_Ioo_forall_eq_smul_add_smul ha hαβ fun t ht => pair_comm (R.toFun (a t)) _ ▸ h t ht

variable [CompactSpace N] [T2Space N]

variable (R K) in
/-- The products of the form `v` with the values of the Hessian of the Chern-Simons function,
perturbed by a multiple of `R`, are determined by the gradient of `R`, with coefficients of absolute
value at most `K`. -/
def IsTied (hA : F.IsConnection A) (hv : F.IsConnection v) : Prop :=
  ∃ p q r : ℝ, |p| ≤ K ∧ |q| ≤ K ∧ |r| ≤ K ∧ ∀ u : SmoothSection F.imaginaryPairs,
    ⟪formPair hv, ((-p) • R).hessian hA u⟫ =
      q * ⟪R.gradientPair hA, u⟫ + r * ⟪R.gradientPair hA, ((-p) • R).hessian hA u⟫

/-- Conjugates of gradients. -/
private theorem gradientPair_gaugeTransform (S : SliceTerm F) (hA : F.IsConnection A)
    {u : N → ℍ[ℝ]} (hu : u ∈ F.gaugeGroup) :
    S.gradientPair (hA.gaugeTransform hu) = conjPairs hu (S.gradientPair hA) :=
  DFunLike.ext _ _ fun x => Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext
    (by show (0 : ℍ[ℝ]) = (u x)⁻¹ * 0 * u x; rw [mul_zero, zero_mul])
    (PiLp.ext fun i => S.toFun_gaugeTransform hA hu x i)))

/-- **Gauge invariance** of the second relation. -/
theorem IsTied.gaugeTransform {hA : F.IsConnection A} {u : N → ℍ[ℝ]}
    (h : R.IsTied K hA (S.isConnection hA)) (hu : u ∈ F.gaugeGroup) :
    R.IsTied K (hA.gaugeTransform hu) (S.isConnection (hA.gaugeTransform hu)) := by
  obtain ⟨p, q, r, hp, hq, hr, h⟩ := h
  refine ⟨p, q, r, hp, hq, hr, fun w => ?_⟩
  obtain ⟨w, rfl⟩ := (conjPairs hu).surjective w
  have h1 : ((-p) • R).hessian (hA.gaugeTransform hu) (conjPairs hu w) =
      conjPairs hu (((-p) • R).hessian hA w) := ((-p) • R).hessian_gaugeTransform hA hu w
  rw [h1, R.gradientPair_gaugeTransform hA hu, LinearIsometryEquiv.inner_map_map,
    LinearIsometryEquiv.inner_map_map, ← h]
  exact (congrArg (⟪·, _⟫) (S.gradientPair_gaugeTransform hA hu)).trans
    (LinearIsometryEquiv.inner_map_map _ _ _)

/-- **The curvature as a multiple of a gradient** at all times of an interval, along a path which
runs against the gradient of the Chern-Simons function with another perturbation: the second
relation holds on a smaller one. -/
theorem exists_Ioo_isTied (ha : F.IsConnectionPath a) (hαβ : α < β) {b : ℝ → ℝ}
    (hb : ContinuousOn b (Ioo α β)) (hb0 : ∀ t ∈ Ioo α β, b t ≠ 0)
    (hv : ∀ t ∈ Ioo α β, ∀ x, pathVelocity a t x =
      -(F.starCurvature (a t) x + b t • S.toFun (a t) x))
    (h : ∀ t ∈ Ioo α β, F.starCurvature (a t) ∈ Submodule.span ℝ {R.toFun (a t)}) :
    ∃ α' β' K, α ≤ α' ∧ α' < β' ∧ β' ≤ β ∧ ∀ t ∈ Ioo α' β',
      R.IsTied K (ha.isConnection t) (S.isConnection (ha.isConnection t)) := by
  obtain ⟨α₁, β₁, K, h1, h2, h3, h4⟩ := exists_Ioo_forall_hessian ha hαβ hv h
  have h5 : Ioo α₁ β₁ ⊆ Ioo α β := Ioo_subset_Ioo h1 h3
  obtain ⟨t₀, ht₀⟩ := nonempty_Ioo.2 h2
  have hbt := abs_pos.2 (hb0 t₀ (h5 ht₀))
  have h6 : ∀ᶠ t in 𝓝 t₀, t ∈ Ioo α₁ β₁ ∧ |b t₀| / 2 ≤ |b t| := (isOpen_Ioo.eventually_mem ht₀).and
    ((hb.continuousAt (isOpen_Ioo.mem_nhds (h5 ht₀))).abs.eventually_const_le (half_lt_self hbt))
  obtain ⟨α₂, β₂, h6, h7⟩ := mem_nhds_iff_exists_Ioo_subset.1 h6
  have h8 := h6.1.trans h6.2
  obtain ⟨h9, h10⟩ := (Ioo_subset_Ioo_iff h8).1 fun t ht => (h7 ht).1
  refine ⟨α₂, β₂, max K (K / (|b t₀| / 2)), h1.trans h9, h8, h10.trans h3, fun t ht => ?_⟩
  obtain ⟨h11, h12⟩ := h7 ht
  obtain ⟨p, q, hp, hq, h13⟩ := h4 t h11
  have hK {x : ℝ} (hx : |x| ≤ K) : |x / b t| ≤ max K (K / (|b t₀| / 2)) := by
    rw [abs_div]
    exact (div_le_div₀ ((abs_nonneg _).trans hx) hx (half_pos hbt) h12).trans (le_max_right _ _)
  refine ⟨p, q / b t, -p / b t, hp.trans (le_max_left _ _), hK hq, hK ((abs_neg p).trans_le hp),
    fun u => ?_⟩
  have hA := ha.isConnection t
  set w := ((-p) • R).hessian hA u
  have h14 : formPair (((R.isConnection hA).const_smul p).add
      ((S.isConnection hA).const_smul (b t))) =
        p • R.gradientPair hA + b t • formPair (S.isConnection hA) :=
    DFunLike.ext _ _ fun x => Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext
      (by show (0 : ℍ[ℝ]) = p • 0 + b t • 0; rw [smul_zero, smul_zero, add_zero]) rfl))
  have h15 (v : SmoothSection F.imaginaryPairs) {c : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
      (hc : F.IsConnection c) : ∫ x, ⟪c x, (v x).1.snd⟫ ∂T.volume = ⟪formPair hc, v⟫ := by
    rw [real_inner_comm, inner_formPair]
    exact integral_congr_ae (.of_forall fun x => real_inner_comm _ _)
  have h16 : ⟪p • R.gradientPair hA + b t • formPair (S.isConnection hA), w⟫ =
      q * ⟪R.gradientPair hA, u⟫ := by
    rw [← h14]
    exact (h15 w _).symm.trans ((h13 u).trans (congrArg (q * ·) (h15 u (R.isConnection hA))))
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left] at h16
  have h17 := hb0 t (h5 h11)
  field_simp
  linear_combination h16

end SliceTerm

end FurtherProofs.Orbifold
