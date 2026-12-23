/-
Metrics on the bifold of a link from functions on the manifold.
-/
import Canon.Lemmas.GaugeAnalysis.TwistedLinkAtlas.Field

/-!
# Metrics from functions on the bifold of a link

Smooth functions that are an immersion together give a metric on a manifold, the sum of the squares
of their derivatives.  In the charts of the boxes around a link it degenerates along the link.  With
a weight that is positive there one adds `|dz|² / (4 |z|) = |dw|²`, where `z = w²` is the complex
number whose parts are the two functions that cut out the link.

## Main definitions

* `FarTopology.Excision.MetricShape`: the functions and the weight.
* `FarTopology.Excision.MetricShape.metric`: the metric on the atlas of boxes.

## Main results

* `FarTopology.Excision.MetricShape.transpose_mul_gram_mul`: maps of boxes over points at which all
  these functions have the same values are isometries, also for boxes in two manifolds.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Filter InstantonWeb GaugeAnalysis GaugeAnalysis.TwistedLinkAtlas

noncomputable section

namespace FarTopology.Excision

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord 3) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {K : Set Y} {f g : Y → ℝ} {ι : Type}

/-- The derivatives of some functions, as the rows of a matrix. -/
def diffRows (h : ι → Coord 3 → ℝ) (x : Coord 3) : Matrix ι (Fin 3) ℝ :=
  Matrix.of fun a μ => fderiv ℝ (h a) x (EuclideanSpace.single μ 1)

theorem diffRows_mulVec (h : ι → Coord 3 → ℝ) (x v : Coord 3) :
    diffRows h x *ᵥ ⇑v = fun a => fderiv ℝ (h a) x v := by
  funext a
  conv_rhs => rw [show v = ∑ b, v b • EuclideanSpace.single b (1 : ℝ) by
    ext k; simp [Pi.single_apply]]
  simp [Matrix.mulVec, dotProduct, diffRows, mul_comm]

/-- The chain rule. -/
theorem diffRows_mul_jacobian {h h' : ι → Coord 3 → ℝ} {ψ : Coord 3 → Coord 3} {x : Coord 3}
    (hψ : DifferentiableAt ℝ ψ x) (hd : ∀ a, DifferentiableAt ℝ (h' a) (ψ x))
    (he : ∀ a, h a =ᶠ[𝓝 x] h' a ∘ ψ) : diffRows h' (ψ x) * jacobian ψ x = diffRows h x := by
  ext a μ
  have h1 : (diffRows h' (ψ x) * jacobian ψ x) a μ =
      (diffRows h' (ψ x) *ᵥ ⇑(fderiv ℝ ψ x (EuclideanSpace.single μ 1))) a := by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, jacobian]
  rw [h1, diffRows_mulVec, diffRows, Matrix.of_apply, (he a).fderiv_eq, fderiv_comp x (hd a) hψ]
  rfl

theorem contDiffOn_diffRows {h : ι → Coord 3 → ℝ} {U : Set (Coord 3)} (hU : IsOpen U)
    (hh : ∀ a, ContDiffOn ℝ ∞ (h a) U) (a : ι) (μ : Fin 3) :
    ContDiffOn ℝ ∞ (fun x => diffRows h x a μ) U :=
  ((hh a).fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

/-- Functions that make a metric on the bifold of a link: smooth functions that are an immersion
together, and a smooth weight of the cone around the link, positive on the link and zero near the
other zeros of the two functions that cut it out. -/
structure MetricShape (K : Set Y) (f g : Y → ℝ) (ι : Type) where
  /-- The first function of the link is smooth. -/
  smooth_left : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f
  /-- So is the second. -/
  smooth_right : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ g
  /-- The functions. -/
  toFun : ι → Y → ℝ
  /-- They are smooth. -/
  smooth : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (toFun a)
  /-- They are an immersion. -/
  immersed : ∀ y (v : TangentSpace (𝓡 3) y),
    (∀ a, mfderiv (𝓡 3) 𝓘(ℝ) (toFun a) y v = 0) → v = 0
  /-- The weight. -/
  weight : Y → ℝ
  /-- It is smooth. -/
  smooth_weight : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ weight
  /-- It is not negative. -/
  weight_nonneg : ∀ y, 0 ≤ weight y
  /-- It is positive on the link. -/
  weight_pos : ∀ y ∈ K, 0 < weight y
  /-- It vanishes near the other zeros. -/
  weight_eq_zero : ∀ y ∉ K, f y = 0 → g y = 0 → ∀ᶠ z in 𝓝 y, weight z = 0

/-- The derivatives of the two functions in the chart of a box. -/
def zeroRows (i : LinkBox o K f g ⊕ FreeBox o K) (x : Coord 3) : Matrix (Fin 2) (Fin 3) ℝ :=
  diffRows (fun a : Fin 2 => ![f, g] a ∘ boxChart i) x

/-- The metric `|dw|² = |dz|² / (4 |z|)` of the cone around the link in the chart of a box. -/
def coneGram (i : LinkBox o K f g ⊕ FreeBox o K) (x : Coord 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  match i with
  | .inl _ => Matrix.diagonal ![0, 1, 1]
  | .inr _ => (4 * √(f (boxChart i x) ^ 2 + g (boxChart i x) ^ 2))⁻¹ •
      ((zeroRows i x)ᵀ * zeroRows i x)

/-- At the free points one formula holds in all boxes. -/
theorem coneGram_of_isFree (i : LinkBox o K f g ⊕ FreeBox o K) {x : Coord 3}
    (hx : x ∈ boxDomain i) (hf : IsFree (boxAxes i) x) :
    coneGram i x = (4 * √(f (boxChart i x) ^ 2 + g (boxChart i x) ^ 2))⁻¹ •
      ((zeroRows i x)ᵀ * zeroRows i x) := by
  cases i with
  | inr b => rfl
  | inl b =>
    have hcoord : ∀ q ∈ boxDomain (.inl b : LinkBox o K f g ⊕ FreeBox o K),
        f (boxChart (.inl b : LinkBox o K f g ⊕ FreeBox o K) q) = WebAtlas.sq q 1 ∧
        g (boxChart (.inl b : LinkBox o K f g ⊕ FreeBox o K) q) = WebAtlas.sq q 2 := fun q hq => by
      have ht : WebAtlas.sq q ∈ b.φ.target := boxMap_mem (.inl b) hq
      obtain ⟨e1, e2⟩ := b.coord _ (b.φ.map_target ht)
      rw [b.φ.right_inv ht] at e1 e2
      exact ⟨e1.symm, e2.symm⟩
    have hrows : ∀ (k : Fin 3) (h : Coord 3 → ℝ),
        (∀ q ∈ boxDomain (.inl b : LinkBox o K f g ⊕ FreeBox o K), h q = WebAtlas.sq q k) →
        ∀ v, fderiv ℝ h x v = fderiv ℝ WebAtlas.sq x v k := fun k h hh v => by
      have he : h =ᶠ[𝓝 x] ⇑(EuclideanSpace.proj (𝕜 := ℝ) k) ∘ WebAtlas.sq := by
        filter_upwards [(isOpen_boxDomain _).mem_nhds hx] with q hq using hh q hq
      rw [he.fderiv_eq, fderiv_comp x (EuclideanSpace.proj k).differentiableAt
        (WebAtlas.contDiff_sq.differentiable (by simp) x), ContinuousLinearMap.fderiv]
      rfl
    have hpos : 0 < x 1 ^ 2 + x 2 ^ 2 := by
      rcases not_and_or.1 ((isFree_axes_iff x).1 hf) with h | h <;> positivity
    have hroot : √(f (boxChart (.inl b : LinkBox o K f g ⊕ FreeBox o K) x) ^ 2 +
        g (boxChart (.inl b : LinkBox o K f g ⊕ FreeBox o K) x) ^ 2) = x 1 ^ 2 + x 2 ^ 2 := by
      rw [(hcoord x hx).1, (hcoord x hx).2, ← Real.sqrt_sq hpos.le]
      congr 1
      simp [sq_eq_pt]
      ring
    have hz : zeroRows (.inl b : LinkBox o K f g ⊕ FreeBox o K) x =
        !![0, 2 * x 1, -(2 * x 2); 0, 2 * x 2, 2 * x 1] := by
      ext a μ
      fin_cases a
      · refine (hrows 1 _ (fun q hq => (hcoord q hq).1) _).trans ?_
        rw [fderiv_sq_apply]
        fin_cases μ <;> simp
      · refine (hrows 2 _ (fun q hq => (hcoord q hq).2) _).trans ?_
        rw [fderiv_sq_apply]
        fin_cases μ <;> simp
    have hsq : !![0, 2 * x 1, -(2 * x 2); 0, 2 * x 2, 2 * x 1]ᵀ *
        !![0, 2 * x 1, -(2 * x 2); 0, 2 * x 2, 2 * x 1] =
          (4 * (x 1 ^ 2 + x 2 ^ 2)) • Matrix.diagonal ![(0 : ℝ), 1, 1] := by
      ext μ ν
      fin_cases μ <;> fin_cases ν <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    rw [hroot, hz, hsq, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    rfl

theorem contDiffOn_comp_boxChart {h : Y → ℝ} (hh : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ h)
    (i : LinkBox o K f g ⊕ FreeBox o K) : ContDiffOn ℝ ∞ (h ∘ boxChart i) (boxDomain i) :=
  contMDiffOn_iff_contDiffOn.1 (hh.comp_contMDiffOn (contMDiffOn_boxChart i))

/-- A smooth function read in the chart of a box. -/
theorem fderiv_comp_boxChart {h : Y → ℝ} (hh : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ h)
    (i : LinkBox o K f g ⊕ FreeBox o K) {x : Coord 3} (hx : x ∈ boxDomain i) (v : Coord 3) :
    fderiv ℝ (h ∘ boxChart i) x v =
      mfderiv (𝓡 3) 𝓘(ℝ) h (boxChart i x) (mfderiv (𝓡 3) (𝓡 3) (boxChart i) x v) := by
  rw [← mfderiv_eq_fderiv, mfderiv_comp x (hh.mdifferentiableAt (by simp))
    (((contMDiffOn_boxChart i).mdifferentiableOn (by simp)).mdifferentiableAt
      ((isOpen_boxDomain i).mem_nhds hx))]
  rfl

variable {Y' : Type} [TopologicalSpace Y'] [ChartedSpace (Coord 3) Y'] [IsManifold (𝓡 3) ∞ Y']
  {o' : Manifold.Orientation (𝓡 3) Y'} {K' : Set Y'} {f' g' : Y' → ℝ}

/-- The functions of two shapes have the same values at `y` and `y'`. -/
structure MetricShape.AgreeAt (S : MetricShape K f g ι) (S' : MetricShape K' f' g' ι) (y : Y)
    (y' : Y') : Prop where
  toFun (a : ι) : S'.toFun a y' = S.toFun a y
  weight : S'.weight y' = S.weight y
  left : f' y' = f y
  right : g' y' = g y
  mem_iff : y' ∈ K' ↔ y ∈ K

variable [Fintype ι] (S : MetricShape K f g ι)

/-- The Gram matrices of the metric: that of the immersion and, with the weight, that of the
cone. -/
def MetricShape.gram (i : LinkBox o K f g ⊕ FreeBox o K) (x : Coord 3) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (diffRows (fun a => S.toFun a ∘ boxChart i) x)ᵀ * diffRows (fun a => S.toFun a ∘ boxChart i) x +
    S.weight (boxChart i x) • coneGram i x

theorem MetricShape.contDiffOn_gram (i : LinkBox o K f g ⊕ FreeBox o K) (μ ν : Fin 3) :
    ContDiffOn ℝ ∞ (fun x => S.gram i x μ ν) (boxDomain i) := by
  have hw := contDiffOn_comp_boxChart (o := o) S.smooth_weight i
  have hrows := fun a => contDiffOn_diffRows (isOpen_boxDomain i)
    (fun a => contDiffOn_comp_boxChart (o := o) (S.smooth a) i) a
  refine ContDiffOn.add ?_ ?_
  · simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact ContDiffOn.sum fun a _ => (hrows a μ).mul (hrows a ν)
  · cases i with
    | inl b => exact hw.mul contDiffOn_const
    | inr b =>
      intro x hx
      set i : LinkBox o K f g ⊕ FreeBox o K := .inr b
      by_cases h0 : f (boxChart i x) = 0 ∧ g (boxChart i x) = 0
      · have hc := (contMDiffOn_boxChart i).continuousOn.continuousAt
          ((isOpen_boxDomain i).mem_nhds hx)
        refine ContDiffAt.contDiffWithinAt
          ((contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_)
        filter_upwards [hc.eventually (S.weight_eq_zero _ (b.notMem x hx) h0.1 h0.2)] with q hq
        simp [hq]
      · have hf' := contDiffOn_comp_boxChart (o := o) S.smooth_left i
        have hg' := contDiffOn_comp_boxChart (o := o) S.smooth_right i
        have hpos : 0 < f (boxChart i x) ^ 2 + g (boxChart i x) ^ 2 := by
          rcases not_and_or.1 h0 with h | h <;> positivity
        have hz := fun a => contDiffOn_diffRows (h := fun a : Fin 2 => ![f, g] a ∘ boxChart i)
          (isOpen_boxDomain i) (fun a => by fin_cases a <;> [exact hf'; exact hg']) a
        refine (hw x hx).mul ((((contDiffWithinAt_const (c := (4 : ℝ))).mul
          ((((hf' x hx).pow 2).add ((hg' x hx).pow 2)).sqrt hpos.ne')).inv
            (by positivity)).mul ?_)
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
        exact ContDiffWithinAt.sum fun a _ => (hz a μ x hx).mul (hz a ν x hx)

theorem MetricShape.posDef_gram (i : LinkBox o K f g ⊕ FreeBox o K) {x : Coord 3}
    (hx : x ∈ boxDomain i) : (S.gram i x).PosDef := by
  have hcone : (coneGram i x).PosSemidef := by
    cases i with
    | inl b => exact Matrix.PosSemidef.diagonal fun k => by fin_cases k <;> simp
    | inr b =>
      rw [coneGram, ← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact (Matrix.posSemidef_conjTranspose_mul_self _).smul (by positivity)
  set A := diffRows (fun a => S.toFun a ∘ boxChart i) x with hA
  have hAA : (Aᵀ * A).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  refine Matrix.posDef_iff_dotProduct_mulVec.2
    ⟨(hAA.add (hcone.smul (S.weight_nonneg _))).isHermitian, fun v hv => ?_⟩
  have h2 := (hcone.smul (S.weight_nonneg (boxChart i x))).dotProduct_mulVec_nonneg v
  have h1 : star v ⬝ᵥ (Aᵀ * A) *ᵥ v = (A *ᵥ v) ⬝ᵥ (A *ᵥ v) := by
    rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [MetricShape.gram, Matrix.add_mulVec, dotProduct_add, h1]
  by_cases hA0 : A *ᵥ v = 0
  · rw [hA0, dotProduct_zero, zero_add]
    -- the chart kills the vector, so the point is singular and the vector transverse
    set u : Coord 3 := WithLp.toLp 2 v with hu
    have hmf : mfderiv (𝓡 3) (𝓡 3) (boxChart i) x u = 0 := S.immersed _ _ fun a => by
      rw [← fderiv_comp_boxChart (S.smooth a) i hx]
      exact congrFun ((diffRows_mulVec _ x u).symm.trans hA0) a
    have hfree : ¬ IsFree (boxAxes i) x := fun h => hv <| by
      have := (bijective_mfderiv_boxChart i hx h).1 (hmf.trans (map_zero _).symm)
      exact congrArg (fun w : Coord 3 => ⇑w) this
    cases i with
    | inr b => exact absurd (WebAtlas.isFree_iff.2 fun k hk => by simp [boxAxes] at hk) hfree
    | inl b =>
      have hp := b.isPos
      have ht : WebAtlas.sq x ∈ b.φ.target := boxMap_mem (.inl b) hx
      have h0 : v 0 = 0 := by
        have hc : mfderiv (𝓡 3) (𝓡 3) b.φ.symm (WebAtlas.sq x) (fderiv ℝ WebAtlas.sq x u) = 0 := by
          refine Eq.trans ?_ hmf
          rw [show boxChart (.inl b : LinkBox o K f g ⊕ FreeBox o K) =
            b.φ.symm ∘ WebAtlas.sq from rfl, mfderiv_comp x
            ((hp.smooth_symm.mdifferentiableOn (by simp)).mdifferentiableAt
              (b.φ.open_target.mem_nhds ht))
            (WebAtlas.contDiff_sq.differentiable (by simp) x).mdifferentiableAt, mfderiv_eq_fderiv]
          rfl
        have h := (bijective_mfderiv_symm hp.smooth hp.smooth_symm ht).1
          (hc.trans (map_zero _).symm)
        rw [fderiv_sq_apply] at h
        exact congrArg (fun w : Coord 3 => w 0) h
      have hw := S.weight_pos _ ((boxChart_mem_iff _ hx).2 hfree)
      refine lt_of_le_of_ne h2 fun h => hv ?_
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, eq_comm, mul_eq_zero,
        or_iff_right hw.ne'] at h
      simp [coneGram, dotProduct, Fin.sum_univ_three, Matrix.mulVec_diagonal] at h
      have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
      have h2 : v 2 = 0 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
      ext k
      fin_cases k <;> assumption
  · exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne
      (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
      fun h => hA0 (dotProduct_self_eq_zero.1 h.symm)) h2

/-- Maps of boxes that lie over points with the same values are isometries. -/
theorem MetricShape.transpose_mul_gram_mul (S' : MetricShape K' f' g' ι)
    {i : LinkBox o K f g ⊕ FreeBox o K} {j : LinkBox o' K' f' g' ⊕ FreeBox o' K'}
    {U : Set (Coord 3)} {ψ : Coord 3 → Coord 3} (hU : IsOpen U) (hUi : U ⊆ boxDomain i)
    (hmaps : MapsTo ψ U (boxDomain j)) (hψ : ContDiffOn ℝ ∞ ψ U)
    (hover : ∀ r ∈ U, S.AgreeAt S' (boxChart i r) (boxChart j (ψ r))) {r : Coord 3} (hr : r ∈ U) :
    (jacobian ψ r)ᵀ * S'.gram j (ψ r) * jacobian ψ r = S.gram i r := by
  have hJ := WebAtlas.continuousOn_jacobian hU hψ
  have hG' : ∀ a b, ContinuousOn (fun q => S'.gram j (ψ q) a b) U := fun a b =>
    (S'.contDiffOn_gram j a b).continuousOn.comp hψ.continuousOn hmaps
  ext μ ν
  refine WebAtlas.eqOn_of_free (S := boxAxes i) hU
    (f := fun q => ((jacobian ψ q)ᵀ * S'.gram j (ψ q) * jacobian ψ q) μ ν) ?_
    ((S.contDiffOn_gram i μ ν).continuousOn.mono hUi) (fun q hq hfree => ?_) hr
  · simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact continuousOn_finsetSum _ fun b _ => (continuousOn_finsetSum _ fun a _ =>
      (hJ a μ).mul (hG' a b)).mul (hJ b ν)
  · have hqj : ψ q ∈ boxDomain j := hmaps hq
    have hfree' : IsFree (boxAxes j) (ψ q) := by
      by_contra hn
      exact (boxChart_mem_iff i (hUi hq)).1
        ((hover q hq).mem_iff.1 ((boxChart_mem_iff j hqj).2 hn)) hfree
    have hd := (hψ.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hq)
    have hdj : ∀ {h : Y' → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ h →
        DifferentiableAt ℝ (h ∘ boxChart j) (ψ q) := fun hh =>
      ((contDiffOn_comp_boxChart hh j).differentiableOn (by simp)).differentiableAt
        ((isOpen_boxDomain j).mem_nhds hqj)
    have hA := diffRows_mul_jacobian (h := fun a => S.toFun a ∘ boxChart i)
      (h' := fun a => S'.toFun a ∘ boxChart j) hd (fun a => hdj (S'.smooth a)) fun a => by
        filter_upwards [hU.mem_nhds hq] with p hp using ((hover p hp).toFun a).symm
    have hZ : zeroRows j (ψ q) * jacobian ψ q = zeroRows i q := by
      refine diffRows_mul_jacobian hd (fun a => ?_) fun a => ?_
      · fin_cases a <;> [exact hdj S'.smooth_left; exact hdj S'.smooth_right]
      · filter_upwards [hU.mem_nhds hq] with p hp
        fin_cases a <;> [exact (hover p hp).left.symm; exact (hover p hp).right.symm]
    have key : ∀ {m : Type} [Fintype m] (B : Matrix m (Fin 3) ℝ),
        (jacobian ψ q)ᵀ * (Bᵀ * B) * jacobian ψ q = (B * jacobian ψ q)ᵀ * (B * jacobian ψ q) :=
      fun B => by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [MetricShape.gram, MetricShape.gram, coneGram_of_isFree i (hUi hq) hfree,
      coneGram_of_isFree j hqj hfree', (hover q hq).weight, (hover q hq).left, (hover q hq).right,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, key, key, hA, hZ]

/-- The metric on the atlas of boxes. -/
def MetricShape.metric
    (hcov : ∀ p, ∃ i : LinkBox o K f g ⊕ FreeBox o K, ∃ x ∈ boxDomain i, boxChart i x = p) :
    BifoldMetric (linkAtlas hcov) where
  gram := S.gram
  contDiffOn_gram := S.contDiffOn_gram
  posDef_gram i _ hx := S.posDef_gram i hx
  gram_lift i j U ψ h r hr := by
    refine S.transpose_mul_gram_mul S h.1 h.2.1 h.2.2.1 h.2.2.2.1 (fun q hq => ?_) hr
    rw [show boxChart j (ψ q) = boxChart i q from h.2.2.2.2 q hq]
    exact ⟨fun _ => rfl, rfl, rfl, rfl, Iff.rfl⟩

end FarTopology.Excision
