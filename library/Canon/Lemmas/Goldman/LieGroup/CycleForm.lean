import Canon.Lemmas.Goldman.LieGroup.LogDerivative
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Ring
import Mathlib.Analysis.RCLike.Basic

/-!
# The two-form of a two-cycle on a family of representations

For a smooth family `ρ` of homomorphisms from a group to a Lie group and an invariant symmetric
bilinear form `B` on the Lie algebra, the cup product of the variation cocycles of `ρ`, paired by
`B` and evaluated on a two-cycle of the bar complex, is an alternating closed two-form on the
parameter space.

## Main results

* `LieGroup.ChartCalculus.rightLogDeriv_map_mul`: the variation of a family is a cocycle.
* `LieGroup.ChartCalculus.cyclic_fderiv_pairForm`: the exterior derivative of the form of one pair
  of maps is the difference of the cubic forms of the product and of the factors.
* `LieGroup.ChartCalculus.sum_cupForm_swap`: on a cycle the cup form is alternating.
* `LieGroup.ChartCalculus.cyclic_fderiv_sum_cupForm_eq_zero`: on a cycle it is closed.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace LieGroup.ChartCalculus

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P]

/-- The right logarithmic derivative of a map to `G`, in the chart at the identity. -/
def rightLogDeriv (y : P → G) (p : P) : P →L[𝕜] E := chartAd I (y p) ∘L logDeriv I y p

/-- The alternating form `B (θx ∧ ηy)` of a pair of maps, where `θ` and `η` are the left and the
right logarithmic derivatives. -/
def pairForm (B : E →L[𝕜] E →L[𝕜] 𝕜) (x y : P → G) (q : P) (v w : P) : 𝕜 :=
  B (logDeriv I x q v) (rightLogDeriv I y q w) - B (logDeriv I x q w) (rightLogDeriv I y q v)

variable (G) in
/-- The cubic form `B (c (a, b), d)` of the structure form `c`. -/
def cubicForm (B : E →L[𝕜] E →L[𝕜] 𝕜) (a b d : E) : 𝕜 := B (structureForm I G a b) d

/-- The value on two tangent vectors of the cup product of the variation cocycles of a family of
homomorphisms, paired by `B` and evaluated on a pair of group elements. -/
def cupForm {Γ : Type*} [Group Γ] (B : E →L[𝕜] E →L[𝕜] 𝕜) (ρ : P → Γ →* G) (a b : Γ) (q : P)
    (v w : P) : 𝕜 :=
  B (rightLogDeriv I (fun p => ρ p a) q v)
    (chartAd I (ρ q a) (rightLogDeriv I (fun p => ρ p b) q w))

variable [LieGroup I ∞ G] [I.Boundaryless]

/-- The right logarithmic derivative is minus the left one of the inverse. -/
theorem rightLogDeriv_eq_neg {y : P → G} {p : P} (hy : ContMDiffAt 𝓘(𝕜, P) I ∞ y p) :
    rightLogDeriv I y p = -logDeriv I (fun q => (y q)⁻¹) p := by
  rw [logDeriv_inv I hy, neg_neg]
  rfl

/-- The right logarithmic derivative of a smooth map is smooth. -/
theorem contDiffAt_rightLogDeriv {y : P → G} {p : P} (hy : ContMDiffAt 𝓘(𝕜, P) I ∞ y p) :
    ContDiffAt 𝕜 ∞ (rightLogDeriv I y) p :=
  (contDiffAt_chartAd I hy).clm_comp (contDiffAt_logDeriv I hy)

/-- The Maurer-Cartan equation for the right logarithmic derivative. -/
theorem fderiv_rightLogDeriv_sub {y : P → G} {p : P}
    (hy : ∀ᶠ q in 𝓝 p, ContMDiffAt 𝓘(𝕜, P) I ∞ y q) (u v : P) :
    fderiv 𝕜 (rightLogDeriv I y) p u v - fderiv 𝕜 (rightLogDeriv I y) p v u =
      -structureForm I G (rightLogDeriv I y p u) (rightLogDeriv I y p v) := by
  have heq : rightLogDeriv I y =ᶠ[𝓝 p] -logDeriv I (fun q => (y q)⁻¹) :=
    hy.mono fun q hq => rightLogDeriv_eq_neg I hq
  have h := fderiv_logDeriv_sub I (x := fun q => (y q)⁻¹) (hy.mono fun q hq => hq.inv) u v
  rw [heq.fderiv_eq, fderiv_neg, rightLogDeriv_eq_neg I hy.self_of_nhds]
  simp only [neg_apply, map_neg, neg_neg]
  rw [← h]
  abel

/-- The variation of a product: `η (x y) = η x + Ad x (η y)`. -/
theorem rightLogDeriv_mul {x y : P → G} {p : P} (hx : ContMDiffAt 𝓘(𝕜, P) I ∞ x p)
    (hy : ContMDiffAt 𝓘(𝕜, P) I ∞ y p) :
    rightLogDeriv I (fun q => x q * y q) p =
      rightLogDeriv I x p + chartAd I (x p) ∘L rightLogDeriv I y p := by
  ext v
  simp [rightLogDeriv, logDeriv_mul I hx hy, chartAd_mul, chartAd_apply_inv]

/-- The variation of a smooth family of homomorphisms is a cocycle. -/
theorem rightLogDeriv_map_mul {Γ : Type*} [Group Γ] {ρ : P → Γ →* G} {p : P}
    (hρ : ∀ γ, ContMDiffAt 𝓘(𝕜, P) I ∞ (fun q => ρ q γ) p) (a b : Γ) :
    rightLogDeriv I (fun q => ρ q (a * b)) p =
      rightLogDeriv I (fun q => ρ q a) p +
        chartAd I (ρ p a) ∘L rightLogDeriv I (fun q => ρ q b) p := by
  simp only [map_mul]
  exact rightLogDeriv_mul I (hρ a) (hρ b)

variable (B : E →L[𝕜] E →L[𝕜] 𝕜)
  (hB : ∀ (g : G) (a b : E), B (chartAd I g a) (chartAd I g b) = B a b)
  (hsym : ∀ a b : E, B a b = B b a)

include hB in
/-- An invariant form is infinitesimally invariant for the structure form. -/
theorem structureForm_invariant (d a b : E) :
    B (structureForm I G d a) b + B a (structureForm I G d b) = 0 := by
  have hp := mem_extChartAt_target (I := I) (1 : G)
  have hy : ∀ᶠ q in 𝓝 (origin I G), ContMDiffAt 𝓘(𝕜, E) I ∞ (param I G) q :=
    Eventually.mono ((isOpen_extChartAt_target (1 : G)).mem_nhds hp) fun q hq =>
      contMDiffAt_param I hq
  have hA : DifferentiableAt 𝕜 (fun q => chartAd I (param I G q)⁻¹) (origin I G) :=
    (contDiffAt_chartAd I hy.self_of_nhds.inv).differentiableAt (by simp)
  have hval : ∀ z : E, fderiv 𝕜 (fun q => chartAd I (param I G q)⁻¹) (origin I G) d z =
      structureForm I G d z := fun z => by
    rw [fderiv_chartAd_inv I hy, show logDeriv I (param I G) (origin I G) = _ from
      chartLogDeriv_origin I G]
    simp
  have h := (B.hasFDerivAt_of_bilinear (hA.clm_apply (differentiableAt_const a)).hasFDerivAt
    (hA.clm_apply (differentiableAt_const b)).hasFDerivAt).fderiv
  have hc : (fun q => B (chartAd I (param I G q)⁻¹ a) (chartAd I (param I G q)⁻¹ b)) =
      fun _ => B a b := funext fun q => hB _ _ _
  rw [hc, fderiv_const_apply] at h
  have h' := (DFunLike.congr_fun h d).symm
  simpa [fderiv_clm_apply hA (differentiableAt_const a),
    fderiv_clm_apply hA (differentiableAt_const b), hval, add_comm] using h'

include hB hsym in
/-- The cubic form is invariant under cyclic permutations. -/
theorem cubicForm_cyclic (a b d : E) : cubicForm I G B a b d = cubicForm I G B d a b := by
  have h := structureForm_invariant I B hB a b d
  rw [hsym b (structureForm I G a d), structureForm_swap I G a d] at h
  simp only [map_neg, neg_apply] at h
  simp only [cubicForm]
  linear_combination h

include hB in
/-- The cubic form is invariant under the adjoint action. -/
theorem cubicForm_chartAd (g : G) (a b d : E) :
    cubicForm I G B (chartAd I g a) (chartAd I g b) (chartAd I g d) = cubicForm I G B a b d := by
  rw [cubicForm, ← chartAd_structureForm, hB, cubicForm]

include hB hsym in
/-- The cubic form of a sum. -/
theorem cubicForm_add (a₁ b₁ d₁ a₂ b₂ d₂ : E) :
    cubicForm I G B (a₁ + a₂) (b₁ + b₂) (d₁ + d₂) =
      cubicForm I G B a₁ b₁ d₁ + cubicForm I G B a₂ b₂ d₂ +
        (cubicForm I G B a₁ b₁ d₂ + cubicForm I G B b₁ d₁ a₂ + cubicForm I G B d₁ a₁ b₂) +
        (cubicForm I G B a₂ b₂ d₁ + cubicForm I G B b₂ d₂ a₁ + cubicForm I G B d₂ a₂ b₁) := by
  have e := cubicForm_cyclic I B hB hsym
  simp only [e b₁ d₁ a₂, e d₁ a₁ b₂, e b₂ d₂ a₁, e d₂ a₂ b₁, e b₂ d₁ a₁, e b₁ d₂ a₂]
  simp only [cubicForm, map_add, add_apply]
  ring

include hB hsym in
/-- The exterior derivative of the form of a pair of maps is the difference of the cubic forms of
the product and of the two factors. -/
theorem cyclic_fderiv_pairForm {x y : P → G} {p : P}
    (hx : ∀ᶠ q in 𝓝 p, ContMDiffAt 𝓘(𝕜, P) I ∞ x q)
    (hy : ∀ᶠ q in 𝓝 p, ContMDiffAt 𝓘(𝕜, P) I ∞ y q) (u v w : P) :
    fderiv 𝕜 (fun q => pairForm I B x y q v w) p u +
      fderiv 𝕜 (fun q => pairForm I B x y q w u) p v +
      fderiv 𝕜 (fun q => pairForm I B x y q u v) p w =
    cubicForm I G B (logDeriv I (fun q => x q * y q) p u) (logDeriv I (fun q => x q * y q) p v)
        (logDeriv I (fun q => x q * y q) p w) -
      cubicForm I G B (logDeriv I x p u) (logDeriv I x p v) (logDeriv I x p w) -
      cubicForm I G B (logDeriv I y p u) (logDeriv I y p v) (logDeriv I y p w) := by
  have hα : DifferentiableAt 𝕜 (logDeriv I x) p :=
    (contDiffAt_logDeriv I hx.self_of_nhds).differentiableAt (by simp)
  have hη : DifferentiableAt 𝕜 (rightLogDeriv I y) p :=
    (contDiffAt_rightLogDeriv I hy.self_of_nhds).differentiableAt (by simp)
  have hterm : ∀ s t : P, DifferentiableAt 𝕜
      (fun q => B (logDeriv I x q s) (rightLogDeriv I y q t)) p := fun s t =>
    (B.hasFDerivAt_of_bilinear (hα.clm_apply (differentiableAt_const s)).hasFDerivAt
      (hη.clm_apply (differentiableAt_const t)).hasFDerivAt).differentiableAt
  have hd : ∀ r s t : P, fderiv 𝕜 (fun q => pairForm I B x y q s t) p r =
      (B (fderiv 𝕜 (logDeriv I x) p r s) (rightLogDeriv I y p t) +
        B (logDeriv I x p s) (fderiv 𝕜 (rightLogDeriv I y) p r t)) -
      (B (fderiv 𝕜 (logDeriv I x) p r t) (rightLogDeriv I y p s) +
        B (logDeriv I x p t) (fderiv 𝕜 (rightLogDeriv I y) p r s)) := fun r s t => by
    have h1 : ∀ s t : P, fderiv 𝕜 (fun q => B (logDeriv I x q s) (rightLogDeriv I y q t)) p r =
        B (fderiv 𝕜 (logDeriv I x) p r s) (rightLogDeriv I y p t) +
          B (logDeriv I x p s) (fderiv 𝕜 (rightLogDeriv I y) p r t) := fun s t => by
      rw [(B.hasFDerivAt_of_bilinear (hα.clm_apply (differentiableAt_const s)).hasFDerivAt
        (hη.clm_apply (differentiableAt_const t)).hasFDerivAt).fderiv]
      simp [fderiv_clm_apply hα (differentiableAt_const s),
        fderiv_clm_apply hη (differentiableAt_const t), add_comm]
    simp only [pairForm]
    rw [fderiv_fun_sub (hterm s t) (hterm t s), sub_apply, h1, h1]
  have hα' := fderiv_logDeriv_sub I hx
  have hη' := fderiv_rightLogDeriv_sub I hy
  have hb : ∀ z, logDeriv I y p z = chartAd I (y p)⁻¹ (rightLogDeriv I y p z) := fun z => by
    have h := chartAd_apply_inv I (y p)⁻¹ (logDeriv I y p z)
    rw [inv_inv] at h
    exact h.symm
  simp only [hd, logDeriv_mul I hx.self_of_nhds hy.self_of_nhds, add_apply,
    ContinuousLinearMap.comp_apply]
  simp only [hb, ← map_add, cubicForm_chartAd I B hB, cubicForm_add I B hB hsym]
  simp only [cubicForm, ← hα']
  rw [hsym _ (logDeriv I x p w), hsym _ (logDeriv I x p u), hsym _ (logDeriv I x p v)]
  simp only [← neg_eq_iff_eq_neg.2 (hη' u v), ← neg_eq_iff_eq_neg.2 (hη' v w),
    ← neg_eq_iff_eq_neg.2 (hη' w u), map_sub, map_neg, neg_apply, sub_apply]
  simp only [hsym _ (logDeriv I x p w)]
  ring

variable {Γ : Type*} [Group Γ] {ι : Type*} (s : Finset ι) (r : ι → 𝕜) (a b : ι → Γ)

omit [LieGroup I ∞ G] [I.Boundaryless] in
include hB in
/-- The cup form in terms of left and right logarithmic derivatives. -/
theorem cupForm_eq {ρ : P → Γ →* G} (c d : Γ) (q v w : P) :
    cupForm I B ρ c d q v w =
      B (logDeriv I (fun p => ρ p c) q v) (rightLogDeriv I (fun p => ρ p d) q w) :=
  hB _ _ _

include hB hsym in
/-- On a two-cycle the cup form of the variation of a family is alternating. -/
theorem sum_cupForm_swap
    (hcycle : ∀ h : Γ → 𝕜, ∑ i ∈ s, r i * (h (a i) + h (b i) - h (a i * b i)) = 0)
    {ρ : P → Γ →* G} {p : P} (hρ : ∀ γ, ContMDiffAt 𝓘(𝕜, P) I ∞ (fun q => ρ q γ) p) (v w : P) :
    ∑ i ∈ s, r i * cupForm I B ρ (a i) (b i) p v w =
      -∑ i ∈ s, r i * cupForm I B ρ (a i) (b i) p w v := by
  have h := hcycle fun γ => B (rightLogDeriv I (fun q => ρ q γ) p v)
    (rightLogDeriv I (fun q => ρ q γ) p w)
  simp only [rightLogDeriv_map_mul I hρ, add_apply, ContinuousLinearMap.comp_apply, map_add, hB,
    hsym (chartAd I _ _) (rightLogDeriv I _ p w)] at h
  rw [eq_neg_iff_add_eq_zero, ← Finset.sum_add_distrib, ← neg_eq_zero, ← Finset.sum_neg_distrib]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
  simp only [cupForm]
  ring

include hB hsym in
/-- On a two-cycle the cup form of the variation of a smooth family is closed. -/
theorem cyclic_fderiv_sum_cupForm_eq_zero
    (hcycle : ∀ h : Γ → 𝕜, ∑ i ∈ s, r i * (h (a i) + h (b i) - h (a i * b i)) = 0)
    {ρ : P → Γ →* G} {p : P}
    (hρ : ∀ᶠ q in 𝓝 p, ∀ γ, ContMDiffAt 𝓘(𝕜, P) I ∞ (fun z => ρ z γ) q) (u v w : P) :
    fderiv 𝕜 (fun q => ∑ i ∈ s, r i * cupForm I B ρ (a i) (b i) q v w) p u +
      fderiv 𝕜 (fun q => ∑ i ∈ s, r i * cupForm I B ρ (a i) (b i) q w u) p v +
      fderiv 𝕜 (fun q => ∑ i ∈ s, r i * cupForm I B ρ (a i) (b i) q u v) p w = 0 := by
  let f : ι → P → P → P → 𝕜 := fun i q =>
    pairForm I B (fun z => ρ z (a i)) (fun z => ρ z (b i)) q
  have heq : ∀ t z : P, (fun q => ∑ i ∈ s, r i * cupForm I B ρ (a i) (b i) q t z) =ᶠ[𝓝 p]
      fun q => ∑ i ∈ s, r i / 2 * f i q t z := fun t z => hρ.mono fun q hq => by
    have h1 := sum_cupForm_swap I B hB hsym s r a b hcycle hq z t
    simp only [f, pairForm, ← cupForm_eq I B hB, mul_sub, Finset.sum_sub_distrib]
    have h2 : ∀ t z, ∑ i ∈ s, r i / 2 * cupForm I B ρ (a i) (b i) q t z =
        (∑ i ∈ s, r i * cupForm I B ρ (a i) (b i) q t z) / 2 := fun t z => by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h2, h2, h1]
    ring
  have hd : ∀ i t z, DifferentiableAt 𝕜 (fun q => f i q t z) p := fun i t z => by
    have hα := (contDiffAt_logDeriv I (hρ.self_of_nhds (a i))).differentiableAt (by simp)
    have hη := (contDiffAt_rightLogDeriv I (hρ.self_of_nhds (b i))).differentiableAt (by simp)
    exact (((B.hasFDerivAt_of_bilinear (hα.clm_apply (differentiableAt_const t)).hasFDerivAt
      (hη.clm_apply (differentiableAt_const z)).hasFDerivAt).sub
      (B.hasFDerivAt_of_bilinear (hα.clm_apply (differentiableAt_const z)).hasFDerivAt
      (hη.clm_apply (differentiableAt_const t)).hasFDerivAt))).differentiableAt
  rw [(heq v w).fderiv_eq, (heq w u).fderiv_eq, (heq u v).fderiv_eq,
    fderiv_fun_sum fun i _ => (hd i v w).const_mul _, fderiv_fun_sum fun i _ =>
      (hd i w u).const_mul _, fderiv_fun_sum fun i _ => (hd i u v).const_mul _]
  simp only [FunLike.coe_sum, Finset.sum_apply, ← Finset.sum_add_distrib,
    fderiv_const_mul (hd _ _ _),
    smul_apply, smul_eq_mul, ← mul_add]
  have hpair : ∀ i, fderiv 𝕜 (fun q => f i q v w) p u + fderiv 𝕜 (fun q => f i q w u) p v +
      fderiv 𝕜 (fun q => f i q u v) p w = _ := fun i => cyclic_fderiv_pairForm I B hB hsym
    (x := fun z => ρ z (a i)) (y := fun z => ρ z (b i))
    (hρ.mono fun q hq => hq (a i)) (hρ.mono fun q hq => hq (b i)) u v w
  simp only [hpair, ← map_mul]
  have h := hcycle fun γ => cubicForm I G B (logDeriv I (fun q => ρ q γ) p u)
    (logDeriv I (fun q => ρ q γ) p v) (logDeriv I (fun q => ρ q γ) p w) / -2
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
  ring

end LieGroup.ChartCalculus
