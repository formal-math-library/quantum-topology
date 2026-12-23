/-
Gauge transformations between connections unipotent on the boundary.
-/
import Canon.Gauge.CheegerChernSimons
import Canon.Lemmas.Gauge.CheegerChernSimons.CubicIntegral
import Canon.Lemmas.LinearAlgebra.UnitriangularNormalForm
import Canon.Lemmas.Manifold.HalfSpaceBoundaryPaths
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Reduction to gauge transformations constant along the boundary

A gauge transformation between two flat connections unipotent on the boundary has, on the
boundary, a locally constant normal form for upper unitriangular factors.  Extending the factors
changes it to one constant along the boundary, and does not change the cubic integrals.

## Main results

* `Gauge.GaugeTransformation.exists_unitriangular_isConstantAlongBoundary`: the factors.
* `Gauge.exists_cubicIntegral_eq_add_of_carries`: the cubic integrals differ by that of a gauge
  transformation constant along the boundary.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator Topology
open Set Filter Matrix

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

variable {n : ℕ}

/-- A strictly upper triangular matrix times an upper triangular one is strictly upper
triangular. -/
theorem strictUpper_mul_upper {X Y : Matrix (Fin n) (Fin n) ℂ} (hX : ∀ i j, j ≤ i → X i j = 0)
    (hY : Y.BlockTriangular id) {i j : Fin n} (h : j ≤ i) : (X * Y) i j = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rcases le_or_gt k i with hk | hk
  · rw [hX i k hk, zero_mul]
  · rw [hY (show id j < id k from h.trans_lt hk), mul_zero]

/-- An upper triangular matrix times a strictly upper triangular one is strictly upper
triangular. -/
theorem upper_mul_strictUpper {X Y : Matrix (Fin n) (Fin n) ℂ} (hX : X.BlockTriangular id)
    (hY : ∀ i j, j ≤ i → Y i j = 0) {i j : Fin n} (h : j ≤ i) : (X * Y) i j = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rcases lt_or_ge k i with hk | hk
  · rw [hX (show id k < id i from hk), zero_mul]
  · rw [hY k j (h.trans hk), mul_zero]

/-- The trace of a product of strictly upper triangular matrices is zero. -/
theorem trace_mul_strictUpper {X Y : Matrix (Fin n) (Fin n) ℂ} (hX : ∀ i j, j ≤ i → X i j = 0)
    (hY : ∀ i j, j ≤ i → Y i j = 0) : (X * Y).trace = 0 :=
  Finset.sum_eq_zero fun i _ =>
    strictUpper_mul_upper hX (fun i j h => hY i j (le_of_lt h)) (le_refl i)

namespace GaugeTransformation

section Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The action of a product. -/
theorem act_mulSL_apply (g h : GaugeTransformation I M (specialLinearMker n))
    (A : Connection I M (specialLinearMker n)) (x : M) (v : TangentSpace I x) :
    (g.mulSL h).act A x ![v] = h.act (g.act A) x ![v] := by
  rw [act_apply, act_apply, act_apply, differentialForm_mulSL, mulSL_apply,
    Matrix.adjugate_mul_distrib]
  have h1 := g.adjugate_mul_self x
  generalize (g x).adjugate = g' at h1 ⊢
  generalize (h x).adjugate = h'
  generalize g x = c at h1 ⊢
  simp only [mul_add, add_mul, mul_assoc]
  rw [← mul_assoc g' c, h1, one_mul]
  abel

/-- The inverse is undone by the gauge transformation. -/
theorem act_act_invSL_apply (g : GaugeTransformation I M (specialLinearMker n))
    (A : Connection I M (specialLinearMker n)) (x : M) (v : TangentSpace I x) :
    g.act (g.invSL.act A) x ![v] = A x ![v] := by
  have h1 := g.adjugate_mul_self x
  have h2 : (g x).adjugate.adjugate = g x := by
    have h3 : (g x).adjugate.adjugate * (g x).adjugate = 1 := g.invSL.adjugate_mul_self x
    calc (g x).adjugate.adjugate = (g x).adjugate.adjugate * ((g x).adjugate * g x) := by
          rw [h1, mul_one]
      _ = g x := by rw [← mul_assoc, h3, one_mul]
  rw [act_apply, act_apply, differentialForm_invSL, invSL_apply, h2]
  have h4 := g.mul_adjugate_self x
  generalize (g x).adjugate = g' at h1 h4 ⊢
  generalize g x = c at h1 h4 ⊢
  simp only [mul_add, add_mul, mul_assoc, mul_neg, neg_mul, h1, mul_one]
  rw [← mul_assoc g' c, h1, one_mul, ← mul_assoc g' c, h1, one_mul]
  abel

/-- The inverse of a map with upper unitriangular values has such values. -/
theorem invSL_unitriangular (k : GaugeTransformation I M (specialLinearMker n))
    (hk : ∀ x i j, j ≤ i → (k x - 1) i j = 0) (x : M) (i j : Fin n) (h : j ≤ i) :
    (k.invSL x - 1) i j = 0 := by
  have hB : (k x).adjugate.BlockTriangular id := by
    have : Invertible (k x) :=
      ⟨(k x).adjugate, k.adjugate_mul_self x, k.mul_adjugate_self x⟩
    have hk' : (k x).BlockTriangular id := fun a b hab => by
      have := hk x a b (le_of_lt hab)
      rwa [Matrix.sub_apply, Matrix.one_apply_ne (show a ≠ b from ne_of_gt hab), sub_zero] at this
    have h' := Matrix.blockTriangular_inv_of_blockTriangular hk'
    rwa [Matrix.inv_eq_left_inv (k.adjugate_mul_self x)] at h'
  have h' := strictUpper_mul_upper (hk x) hB h
  rw [sub_mul, k.mul_adjugate_self, one_mul, Matrix.sub_apply, sub_eq_zero] at h'
  rw [Matrix.sub_apply, invSL_apply, h', sub_self]

/-- A map with upper unitriangular values is upper triangular. -/
theorem blockTriangular_of_unitriangular (k : GaugeTransformation I M (specialLinearMker n))
    (hk : ∀ x i j, j ≤ i → (k x - 1) i j = 0) (x : M) : (k x).BlockTriangular id := fun a b hab => by
  have := hk x a b (le_of_lt hab)
  rwa [Matrix.sub_apply, Matrix.one_apply_ne (show a ≠ b from ne_of_gt hab), sub_zero] at this

/-- The differential of a map with upper unitriangular values is strictly upper triangular. -/
theorem differentialForm_strictUpper (k : GaugeTransformation I M (specialLinearMker n))
    (hk : ∀ x i j, j ≤ i → (k x - 1) i j = 0) (x : M) (v : TangentSpace I x) (i j : Fin n)
    (h : j ≤ i) : k.differentialForm x ![v] i j = 0 :=
  k.differentialForm_entry_eq_zero (c := (1 : Matrix (Fin n) (Fin n) ℂ) i j)
    (fun y => sub_eq_zero.1 (hk y i j h)) x v

end Calculus

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] (g : GaugeTransformation (𝓡∂ 3) M (specialLinearMker n))

/-- The derivative of a gauge transformation along a segment in a boundary chart. -/
theorem exists_hasDerivWithinAt_segment (c : M) {z₀ v : EuclideanSpace ℝ (Fin 3)} {S : Set ℝ}
    {t : ℝ} (hv : v 0 = 0) (hz : z₀ 0 = 0)
    (hS : ∀ s ∈ S, z₀ + s • v ∈ (extChartAt (𝓡∂ 3) c).target) (ht : t ∈ S) :
    ∃ p ∈ (𝓡∂ 3).boundary M, ∃ w : EuclideanSpace ℝ (Fin 3), w 0 = 0 ∧
      p = (extChartAt (𝓡∂ 3) c).symm (z₀ + t • v) ∧
      HasDerivWithinAt (fun s : ℝ => g ((extChartAt (𝓡∂ 3) c).symm (z₀ + s • v)))
        (g.differentialForm p ![w]) S t := by
  set e := extChartAt (𝓡∂ 3) c
  set p := e.symm (z₀ + t • v) with hp
  have hps : p ∈ e.source := e.map_target (hS t ht)
  have hep : e p = z₀ + t • v := e.right_inv (hS t ht)
  have hpb : (𝓡∂ 3).IsBoundaryPoint p := by
    rw [Manifold.isBoundaryPoint_iff_extChartAt_apply_zero hps, hep]
    simp [hz, hv]
  refine ⟨p, hpb, _, Circle.tangentCoordChange_symm_apply_zero hps hpb hv, hp, ?_⟩
  have hs : p ∈ (chartAt (EuclideanHalfSpace 3) c).source := by
    rwa [← extChartAt_source (𝓡∂ 3) c]
  have h1 := (mdifferentiableWithinAt_extChartAt_symm (I := 𝓡∂ 3) (hS t ht)).hasMFDerivWithinAt
  have h2 := Manifold.mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := 𝓡∂ 3) hs
  rw [hep] at h2
  rw [h2] at h1
  have h3 := (g.smooth'.mdifferentiableAt (by simp) (x := p)).hasMFDerivAt.comp_hasMFDerivWithinAt
    (z₀ + t • v) h1
  have h4 : HasFDerivWithinAt (g.toFun ∘ e.symm) _ (range (𝓡∂ 3)) (z₀ + t • v) :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 h3
  have hline : HasDerivWithinAt (fun s : ℝ => z₀ + s • v) v S t := by
    simpa using (((hasDerivAt_id t).smul_const v).const_add z₀).hasDerivWithinAt
  erw [differentialForm_apply]
  exact h4.comp_hasDerivWithinAt t hline fun s hs => extChartAt_target_subset_range c (hS s hs)

/-- A function of `g` which is constant along paths whose velocity is `γ X + Y γ` with strictly
upper triangular `X` and `Y` is locally constant on the boundary, if the tangential derivative
of `g` has that form. -/
theorem eventually_apply_eq_of_differentialForm_eq {β : Type*}
    {Φ : Matrix (Fin n) (Fin n) ℂ → β}
    (hΦ : ∀ γ X Y : ℝ → Matrix (Fin n) (Fin n) ℂ,
      (∀ u ∈ Icc (0 : ℝ) 1, IsUnit (γ u).det ∧
        HasDerivWithinAt γ (γ u * X u + Y u * γ u) (Icc 0 1) u) →
      (∀ u i j, j ≤ i → X u i j = 0 ∧ Y u i j = 0) → Φ (γ 0) = Φ (γ 1))
    (hg : ∀ x ∈ (𝓡∂ 3).boundary M, ∀ v : EuclideanSpace ℝ (Fin 3), v 0 = 0 →
      ∃ X Y : Matrix (Fin n) (Fin n) ℂ, (∀ i j, j ≤ i → X i j = 0 ∧ Y i j = 0) ∧
        g.differentialForm x ![v] = g x * X + Y * g x)
    {x : M} (hx : x ∈ (𝓡∂ 3).boundary M) :
    ∀ᶠ y in 𝓝[(𝓡∂ 3).boundary M] x, Φ (g y) = Φ (g x) := by
  classical
  set e := extChartAt (𝓡∂ 3) x
  obtain ⟨r, hr, hball⟩ : ∃ r > 0, Metric.ball (e x) r ∩ range (𝓡∂ 3) ⊆ e.target :=
    Metric.mem_nhdsWithin_iff.1 (extChartAt_target_mem_nhdsWithin x)
  have hconv : Convex ℝ (range (𝓡∂ 3)) := (𝓡∂ 3).convex_range
  have hnear : ∀ᶠ y in 𝓝 x, y ∈ e.source ∧ e y ∈ Metric.ball (e x) r :=
    Filter.Eventually.and ((isOpen_extChartAt_source x).mem_nhds (mem_extChartAt_source x))
      ((continuousAt_extChartAt x).preimage_mem_nhds (Metric.ball_mem_nhds _ hr))
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hnear] with y hy hy'
  have hx0 : e x 0 = 0 :=
    (Manifold.isBoundaryPoint_iff_extChartAt_apply_zero (mem_extChartAt_source x)).1 hx
  have hy0 : e y 0 = 0 := (Manifold.isBoundaryPoint_iff_extChartAt_apply_zero hy'.1).1 hy
  set v := e y - e x with hv
  have hv0 : v 0 = 0 := by simp [hv, hx0, hy0]
  have hS : ∀ s ∈ Icc (0 : ℝ) 1, e x + s • v ∈ e.target := fun s hs =>
    hball ((convex_ball _ r).inter hconv |>.add_smul_sub_mem
      ⟨Metric.mem_ball_self hr, extChartAt_target_subset_range x (mem_extChartAt_target x)⟩
      ⟨hy'.2, extChartAt_target_subset_range x (e.map_source hy'.1)⟩ hs)
  set γ : ℝ → Matrix (Fin n) (Fin n) ℂ := fun s => g (e.symm (e x + s • v))
  have key : ∀ s, ∃ XY : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ,
      (∀ i j, j ≤ i → XY.1 i j = 0 ∧ XY.2 i j = 0) ∧ (s ∈ Icc (0 : ℝ) 1 →
        HasDerivWithinAt γ (γ s * XY.1 + XY.2 * γ s) (Icc 0 1) s) := by
    intro s
    by_cases hs : s ∈ Icc (0 : ℝ) 1
    · obtain ⟨p, hp, w, hw, hpe, hd⟩ :=
        g.exists_hasDerivWithinAt_segment x hv0 hx0 hS hs
      obtain ⟨X, Y, hXY, he⟩ := hg p hp w hw
      refine ⟨(X, Y), hXY, fun _ => ?_⟩
      have hγs : γ s = g p := by rw [hpe]
      rw [hγs, ← he]
      exact hd
    · exact ⟨(0, 0), by simp, fun h => absurd h hs⟩
  choose XY hXY hd using key
  have := hΦ γ (fun s => (XY s).1) (fun s => (XY s).2)
    (fun u hu => ⟨by rw [show (γ u).det = 1 from g.det_eq_one _]; exact isUnit_one, hd u hu⟩)
    (fun u => hXY u)
  simp only [γ, v, zero_smul, add_zero, one_smul, add_sub_cancel] at this
  rw [e.left_inv (mem_extChartAt_source x), e.left_inv hy'.1] at this
  exact this.symm

/-- A map which is locally constant on the boundary has derivative zero along it. -/
theorem isConstantAlongBoundary_of_eventually_eq
    (h : ∀ x ∈ (𝓡∂ 3).boundary M, ∀ᶠ y in 𝓝[(𝓡∂ 3).boundary M] x, g y = g x) :
    g.IsConstantAlongBoundary := by
  intro x hx v hv
  erw [differentialForm_apply]
  exact Manifold.HalfSpace.mfderiv_eq_zero_of_const_on_boundary hx
    (g.smooth'.mdifferentiableAt (by simp)) (eventually_nhdsWithin_iff.1 (h x hx)) hv

variable [T2Space M] [CompactSpace M]

/-- **Unitriangular factors make `g` constant along the boundary.** -/
theorem exists_unitriangular_isConstantAlongBoundary
    (hg : ∀ x ∈ (𝓡∂ 3).boundary M, ∀ v : EuclideanSpace ℝ (Fin 3), v 0 = 0 →
      ∃ X Y : Matrix (Fin n) (Fin n) ℂ, (∀ i j, j ≤ i → X i j = 0 ∧ Y i j = 0) ∧
        g.differentialForm x ![v] = g x * X + Y * g x) :
    ∃ k l : GaugeTransformation (𝓡∂ 3) M (specialLinearMker n),
      (∀ x i j, j ≤ i → (k x - 1) i j = 0) ∧ (∀ x i j, j ≤ i → (l x - 1) i j = 0) ∧
        ((k.mulSL g).mulSL l).IsConstantAlongBoundary := by
  classical
  obtain ⟨Φ, P, Q, hPQ, hu, heq, hΦ⟩ := Matrix.exists_unitriangular_normalForm n
  set B := (𝓡∂ 3).boundary M
  have hloc : IsLocallyConstant fun y : B => Φ (g y.1) := by
    refine IsLocallyConstant.iff_eventually_eq _ |>.2 fun y => ?_
    exact (eventually_nhds_subtype_iff _ _ fun z : M => Φ (g z) = Φ (g y.1)).2
      (g.eventually_apply_eq_of_differentialForm_eq hΦ hg y.2)
  have hBc : IsClosed B := (𝓡∂ 3).isClosed_boundary (n := ∞) (by simp)
  have : CompactSpace B := isCompact_iff_compactSpace.1 hBc.isCompact
  set V := hloc.range_finite.toFinset
  have hmem : ∀ y ∈ B, Φ (g y) ∈ V := fun y hy =>
    (Set.Finite.mem_toFinset _).2 ⟨⟨y, hy⟩, rfl⟩
  have hcl : ∀ s : Set (Matrix (Fin n) (Fin n) ℂ),
      IsClosed {y : M | y ∈ B ∧ Φ (g y) ∈ s} := fun s => by
    have h1 : IsClosed ((fun y : B => Φ (g y.1)) ⁻¹' s) :=
      ⟨by rw [← preimage_compl]; exact hloc _⟩
    have h2 := hBc.isClosedEmbedding_subtypeVal.isClosedMap _ h1
    convert h2 using 1
    ext y
    exact ⟨fun h => ⟨⟨y, h.1⟩, h.2, rfl⟩, by rintro ⟨z, hz, rfl⟩; exact ⟨z.2, hz⟩⟩
  have hψ : ∀ C : Matrix (Fin n) (Fin n) ℂ, ∃ ψ : C^∞⟮𝓡∂ 3, M; 𝓘(ℝ), ℝ⟯,
      ∀ y ∈ B, ψ y = if Φ (g y) = C then 1 else 0 := fun C => by
    obtain ⟨ψ, h0, h1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡∂ 3) (n := (⊤ : ℕ∞))
      (hcl {C}ᶜ) (hcl {C}) (Set.disjoint_left.2 fun y h h' => h.2 h'.2)
    refine ⟨ψ, fun y hy => ?_⟩
    split_ifs with hC
    · exact h1 ⟨hy, hC⟩
    · exact h0 ⟨hy, hC⟩
  choose ψ hψ using hψ
  have glue : ∀ R : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ,
      (∀ C, ContDiff ℝ ∞ (R C)) → (∀ C a i j, j ≤ i → (R C a - 1) i j = 0) →
      ∃ k : GaugeTransformation (𝓡∂ 3) M (specialLinearMker n),
        (∀ x i j, j ≤ i → (k x - 1) i j = 0) ∧ ∀ y ∈ B, k y = R (Φ (g y)) (g y) := by
    intro R hR hRu
    let f : M → Matrix (Fin n) (Fin n) ℂ := fun y =>
      1 + ∑ C ∈ V, ψ C y • (R C (g y) - 1)
    have hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) ∞ f :=
      contMDiff_const.add (contMDiff_finsetSum fun C _ =>
        (ψ C).contMDiff.smul (((hR C).contMDiff.comp g.smooth').sub contMDiff_const))
    have hfu : ∀ x i j, j ≤ i → (f x - 1) i j = 0 := fun x i j h => by
      simp only [f, add_sub_cancel_left, Matrix.sum_apply, Matrix.smul_apply]
      exact Finset.sum_eq_zero fun C _ => by rw [hRu C (g x) i j h, smul_zero]
    have hdet : ∀ x, (f x).det = 1 := fun x => by
      rw [Matrix.det_of_isUpperTriangular fun a b hab => by
        have := hfu x a b (le_of_lt hab)
        rwa [Matrix.sub_apply, Matrix.one_apply_ne (show a ≠ b from ne_of_gt hab), sub_zero] at this]
      refine Finset.prod_eq_one fun i _ => ?_
      have := hfu x i i le_rfl
      rwa [Matrix.sub_apply, Matrix.one_apply_eq, sub_eq_zero] at this
    refine ⟨ofDet f hf hdet, hfu, fun y hy => ?_⟩
    show f y = _
    simp only [f]
    rw [Finset.sum_eq_single_of_mem (Φ (g y)) (hmem y hy)
      fun C _ hC => by rw [hψ C y hy, if_neg (Ne.symm hC), zero_smul]]
    rw [hψ _ y hy, if_pos rfl, one_smul, add_sub_cancel]
  obtain ⟨k, hk, hkB⟩ := glue P (fun C => (hPQ C).1) fun C a i j h => (hu C a i j h).1
  obtain ⟨l, hl, hlB⟩ := glue Q (fun C => (hPQ C).2) fun C a i j h => (hu C a i j h).2
  refine ⟨k, l, hk, hl, isConstantAlongBoundary_of_eventually_eq _ fun x hx => ?_⟩
  have hval : ∀ y ∈ B, (k.mulSL g).mulSL l y = Φ (g y) := fun y hy => by
    rw [mulSL_apply, mulSL_apply, hkB y hy, hlB y hy]
    exact heq (g y) (by rw [g.det_eq_one]; exact isUnit_one)
  filter_upwards [g.eventually_apply_eq_of_differentialForm_eq hΦ hg hx, self_mem_nhdsWithin]
    with y hy hyB
  rw [hval y hyB, hval x hx, hy]

end GaugeTransformation

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] (o : Manifold.Orientation (𝓡∂ 3) M)
  {A A' : Connection (𝓡∂ 3) M (specialLinearMker n)}

/-- A unitriangular change of gauge keeps the cubic integral of a connection unipotent on the
boundary. -/
theorem cubicIntegral_act_of_unitriangular (hA : A.IsFlat) (hu : A.IsUnipotentOnBoundary)
    (k : GaugeTransformation (𝓡∂ 3) M (specialLinearMker n))
    (hk : ∀ x i j, j ≤ i → (k x - 1) i j = 0) :
    cubicIntegral o (k.act A) = cubicIntegral o A := by
  rw [cubicIntegral_act o hA k fun x hx u v hu0 _ => ?_,
    cubicIntegral_maurerCartan_of_blockTriangular o Function.injective_id k
      (k.blockTriangular_of_unitriangular hk), add_zero]
  refine trace_mul_strictUpper (hu x hx u hu0) fun i j h => ?_
  erw [GaugeTransformation.maurerCartan_invSL_apply]
  rw [Matrix.neg_apply, neg_eq_zero]
  exact strictUpper_mul_upper (k.differentialForm_strictUpper hk x v)
    (k.invSL.blockTriangular_of_unitriangular (k.invSL_unitriangular hk) x) h

/-- **Flat connections unipotent on the boundary and gauge equivalent differ in the cubic integral
by that of a gauge transformation constant along the boundary.** -/
theorem exists_cubicIntegral_eq_add_of_carries (hA : A.IsFlat) (hA' : A'.IsFlat)
    (hu : A.IsUnipotentOnBoundary) (hu' : A'.IsUnipotentOnBoundary)
    {g : GaugeTransformation (𝓡∂ 3) M (specialLinearMker n)} (hg : g.Carries A A') :
    ∃ g₁ : GaugeTransformation (𝓡∂ 3) M (specialLinearMker n), g₁.IsConstantAlongBoundary ∧
      cubicIntegral o A' = cubicIntegral o A + cubicIntegral o g₁.maurerCartan := by
  have hAA := GaugeTransformation.act_eq_of_carries hg
  have hd : ∀ x (v : TangentSpace (𝓡∂ 3) x),
      g.differentialForm x ![v] = g x * A' x ![v] + -A x ![v] * g x := fun x v => by
    have h := congrArg (fun f : (x : M) → TangentSpace (𝓡∂ 3) x [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ =>
      f x ![v]) hAA
    rw [show A' x ![v] = g.act A x ![v] from h, GaugeTransformation.act_apply, ← mul_assoc,
      g.mul_adjugate_self, one_mul, neg_mul]
    abel
  obtain ⟨k, l, hk, hl, hc⟩ := g.exists_unitriangular_isConstantAlongBoundary fun x hx v hv =>
    ⟨A' x ![v], -A x ![v], fun i j h => ⟨hu' x hx v hv i j h, by
      rw [Matrix.neg_apply, neg_eq_zero]; exact hu x hx v hv i j h⟩, hd x v⟩
  refine ⟨_, hc, ?_⟩
  set g₁ := (k.mulSL g).mulSL l
  have hA₁ := hA.act k.invSL
  have he : (l.act A').toFun = (g₁.act (k.invSL.act A)).toFun := by
    funext x
    refine ContinuousAlternatingMap.ext fun w => ?_
    rw [show w = ![w 0] by funext i; fin_cases i; rfl]
    rw [GaugeTransformation.act_mulSL_apply]
    simp only [GaugeTransformation.act_apply (g := l), GaugeTransformation.act_mulSL_apply]
    rw [GaugeTransformation.act_apply g, GaugeTransformation.act_act_invSL_apply,
      ← GaugeTransformation.act_apply g]
    rw [show A' x ![w 0] = g.act A x ![w 0] from
      congrArg (fun f : (x : M) → TangentSpace (𝓡∂ 3) x [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ =>
      f x ![w 0]) hAA]
  have h1 := cubicIntegral_act o hA₁ g₁ fun x hx u v _ hv => by
    have hz : g₁.invSL.maurerCartan x ![v] = 0 := by
      refine (GaugeTransformation.maurerCartan_apply g₁.invSL x v).trans ?_
      erw [hc.invSL x hx v hv]
      rw [mul_zero]
    erw [hz]
    rw [mul_zero, Matrix.trace_zero]
  rw [← cubicIntegral_congr o he, cubicIntegral_act_of_unitriangular o hA' hu' l hl,
    cubicIntegral_act_of_unitriangular o hA hu k.invSL (k.invSL_unitriangular hk)] at h1
  exact h1

end Gauge

end
