/-
The derivative of the branch values of functions on a fixed smooth curve.
-/
import Canon.Lemmas.GromovWitten.Functions.Pairing
import Canon.Lemmas.GromovWitten.LocalDegree.Infinitesimal
import Canon.Lemmas.GromovWitten.LocalDegree.PoleExpansion
import Canon.Lemmas.GromovWitten.LocalDegree.PowerSums
import Canon.Lemmas.GromovWitten.LocalDegree.PrincipalParts

/-!
# The derivative on a fixed curve

The functions on a fixed smooth curve with poles at the marks are a vector space, on which the
coefficients of the principal parts are coordinates up to constants.  As long as the critical values
are different, their centred power sums are holomorphic in the coefficients, and the derivative is
injective.

## Main results

* `GromovWitten.exists_linear_isPolarFunction`: the functions can be chosen linearly.
* `GromovWitten.IsPolarFunction.hasPolesLE`: their poles.
* `GromovWitten.IsPolarFunction.exists_hasFDerivWithinAt`: the derivative.
-/

open Set Filter Topology Function Polynomial
open StableMappingClass.Moduli StableMappingClass.Recon TopologicalRecursion
open scoped Manifold ContDiff

noncomputable section

namespace GromovWitten

section Surface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

/-- The order of a polynomial in `u / z` at a zero of order one of `z`. -/
theorem order_polarPart_of_ne_zero {Q : ℂ[X]} (hQ : Q ≠ 0) {u : ℂ} (hu : u ≠ 0) {z : X → ℂ} {p : X}
    (hz : RiemannSurface.order z p = 1) :
    RiemannSurface.order (polarPart Q u z) p = ((-(Q.natDegree : ℤ) : ℤ) : WithTop ℤ) := by
  have hl : Q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hQ
  have h := order_polarPart (monic_mul_leadingCoeff_inv hQ) hu hz
  rw [natDegree_mul_leadingCoeff_inv Q hQ] at h
  rw [← h, ← order_const_mul hl (polarPart (Q * C Q.leadingCoeff⁻¹) u z)]
  refine congrArg (RiemannSurface.order · p) (funext fun y => ?_)
  simp only [polarPart, eval_mul, eval_C]
  field_simp

/-- A function that is holomorphic next to `x` and differs from a meromorphic function by one that
has a derivative at `x` differs from it by a function that is analytic at `x`. -/
theorem analyticAt_sub_comp_symm {f R : X → ℂ} {x : X}
    (hf : ∀ᶠ y in 𝓝[≠] x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f y) (hR : RiemannSurface.MeromorphicAt R x)
    (hs : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun y => f y - R y) x) :
    AnalyticAt ℂ ((fun y => f y - R y) ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) := by
  set φ := chartAt ℂ x
  have hct : φ x ∈ φ.target := mem_chart_target ℂ x
  refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_
  · filter_upwards [(tendsto_chartAt_symm_punctured x).eventually hf,
      hR.eventually_analyticAt, mem_nhdsWithin_of_mem_nhds (φ.open_target.mem_nhds hct)]
      with w hw hw' hwt
    exact (mdifferentiableAt_iff_differentiableAt.1 (MDifferentiableAt.comp (I' := 𝓘(ℂ)) w hw
      (((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas
        x)).mdifferentiableOn (n := ω) (by simp) w hwt).mdifferentiableAt
          (φ.open_target.mem_nhds hwt)))).sub hw'.differentiableAt
  · exact ContinuousAt.comp (f := φ.symm) (g := fun y => f y - R y)
      ((φ.left_inv (mem_chart_source ℂ x)).symm ▸ hs.continuousAt) (φ.continuousAt_symm hct)

/-- Constants do not matter for a simple cover. -/
theorem IsSimpleCover.add_const {n k : ℕ} {m : Fin n → X} {μ : Fin n → ℕ} {f : X → ℂ}
    {c : Fin k → X} (h : IsSimpleCover m μ f c) (a : ℂ) :
    IsSimpleCover m μ (fun y => f y + a) c where
  pos := h.pos
  injective := h.injective
  mdifferentiableAt x hx := (h.mdifferentiableAt x hx).add mdifferentiableAt_const
  order_mark i := by
    have hneg : RiemannSurface.order f (m i) < 0 := by
      rw [h.order_mark i]
      have := h.pos i
      exact_mod_cast (by omega : -(μ i : ℤ) < 0)
    exact (meromorphicOrderAt_add_eq_left_of_lt (MeromorphicAt.const a _)
      (hneg.trans_le analyticAt_const.meromorphicOrderAt_nonneg)).trans (h.order_mark i)
  order_crit j := by simpa only [add_sub_add_right_eq_sub] using h.order_crit j
  order_eq_one x hx hx' := by simpa only [add_sub_add_right_eq_sub] using h.order_eq_one x hx hx'

end Surface

variable {g n k : ℕ} {C : StableNodalCurve g n} {μ : Fin n → ℕ} {z : Fin n → C.carrier → ℂ}
  {f : C.carrier → ℂ}

/-- Sums have the sums of the polar parts. -/
theorem IsPolarFunction.add {R R' : Fin n → C.carrier → ℂ} {f' : C.carrier → ℂ}
    (h : IsPolarFunction C R f) (h' : IsPolarFunction C R' f') :
    IsPolarFunction C (fun i y => R i y + R' i y) fun y => f y + f' y where
  mdifferentiableAt y hy := (h.mdifferentiableAt y hy).add (h'.mdifferentiableAt y hy)
  node_eq k := by rw [h.node_eq, h'.node_eq]
  sub i := ((h.sub i).add (h'.sub i)).congr_of_eventuallyEq (Eventually.of_forall fun y =>
    add_sub_add_comm _ _ _ _)

variable (C μ z) in
/-- The functions with principal parts at the marks, together with the coefficients of these. -/
def principalFunctions : Submodule ℂ ((∀ i, Fin (μ i) → ℂ) × (C.carrier → ℂ)) where
  carrier := {q | IsPolarFunction C (principalParts q.1 z) q.2}
  add_mem' := fun {a b} ha hb => by
    refine (congrArg (IsPolarFunction C · _) ?_).mp (ha.add hb)
    funext i y
    simp [principalParts, add_mul, Finset.sum_add_distrib]
  zero_mem' := ⟨fun y _ => mdifferentiableAt_const, fun _ => rfl, fun i =>
    (mdifferentiableAt_const (c := (0 : ℂ))).congr_of_eventuallyEq (Eventually.of_forall
      fun y => by simp [principalParts])⟩
  smul_mem' := fun c q hq => by
    refine (congrArg (IsPolarFunction C · _) ?_).mp (hq.const_mul c)
    funext i y
    simp [principalParts, mul_assoc, Finset.mul_sum]

variable (C μ z) in
/-- The coefficients of the principal parts of functions. -/
def principalCoefficients : Submodule ℂ (∀ i, Fin (μ i) → ℂ) :=
  (principalFunctions C μ z).map (LinearMap.fst ℂ _ _)

/-- Coefficients belong to the space when there is a function. -/
theorem mem_principalCoefficients {p : ∀ i, Fin (μ i) → ℂ} :
    p ∈ principalCoefficients C μ z ↔ ∃ f, IsPolarFunction C (principalParts p z) f := by
  constructor
  · rintro ⟨⟨_, f⟩, hf, rfl⟩
    exact ⟨f, hf⟩
  · exact fun ⟨f, hf⟩ => ⟨(p, f), hf, rfl⟩

variable (C μ z) in
/-- **Functions with given principal parts** can be chosen linearly in the coefficients. -/
theorem exists_linear_isPolarFunction :
    ∃ F : principalCoefficients C μ z →ₗ[ℂ] C.carrier → ℂ,
      ∀ p : principalCoefficients C μ z, IsPolarFunction C (principalParts p.1 z) (F p) := by
  let π : principalFunctions C μ z →ₗ[ℂ] principalCoefficients C μ z :=
    (LinearMap.fst ℂ _ _).submoduleMap _
  obtain ⟨J, hJ⟩ := π.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 (LinearMap.submoduleMap_surjective _ _))
  refine ⟨LinearMap.snd ℂ _ _ ∘ₗ (principalFunctions C μ z).subtype ∘ₗ J, fun p => ?_⟩
  have h1 : (J p).1.1 = p.1 := congrArg Subtype.val (LinearMap.congr_fun hJ p)
  have h2 : IsPolarFunction C (principalParts (J p).1.1 z) (J p).1.2 := (J p).2
  rwa [h1] at h2

variable (hz : ∀ i, ∀ᶠ y in 𝓝 (C.mark i), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (z i) y)
include hz

/-- The principal parts are meromorphic at the marks. -/
theorem meromorphicAt_principalParts (p : ∀ i, Fin (μ i) → ℂ) (i : Fin n) :
    RiemannSurface.MeromorphicAt (principalParts p z i) (C.mark i) := by
  have hT := (analyticAt_chart (mem_chart_source ℂ (C.mark i)) (hz i)).meromorphicAt
  change _root_.MeromorphicAt (fun w => ∑ j, p i j *
    ((z i ∘ (chartAt ℂ (C.mark i)).symm) w ^ (j.1 + 1))⁻¹) _
  exact MeromorphicAt.fun_sum fun j _ => (MeromorphicAt.const _ _).mul (hT.pow _).inv

/-- The difference of a function to its principal parts is analytic at the marks. -/
theorem IsPolarFunction.analyticAt_sub {p : ∀ i, Fin (μ i) → ℂ}
    (h : IsPolarFunction C (principalParts p z) f) (i : Fin n) :
    AnalyticAt ℂ ((fun y => f y - principalParts p z i y) ∘ (chartAt ℂ (C.mark i)).symm)
      (chartAt ℂ (C.mark i) (C.mark i)) :=
  analyticAt_sub_comp_symm ((eventually_ne_mark_and_ne_node C (C.mark i)).mono fun y hy =>
    h.mdifferentiableAt y hy.1) (meromorphicAt_principalParts hz p i) (h.sub i)

variable (h0 : ∀ i, z i (C.mark i) = 0) (h1 : ∀ i, curveDeriv (z i) (C.mark i) 1 ≠ 0)
include h0 h1

/-- Coordinates at the marks have zeros of order one. -/
theorem order_coordinate (i : Fin n) : RiemannSurface.order (z i) (C.mark i) = 1 := by
  have h := order_sub_eq_one (mem_chart_source ℂ (C.mark i))
    (analyticAt_chart (mem_chart_source ℂ _) (hz i))
    ((curveDeriv_eq_deriv (hz i).self_of_nhds).symm.trans_ne (h1 i))
  simp only [h0, sub_zero] at h
  exact h

/-- **The poles** of a function with given principal parts. -/
theorem IsPolarFunction.hasPolesLE {p : ∀ i, Fin (μ i) → ℂ}
    (h : IsPolarFunction C (principalParts p z) f) : HasPolesLE C.mark μ f := by
  have hadd : ∀ i, f ∘ (chartAt ℂ (C.mark i)).symm = principalParts p z i ∘
      (chartAt ℂ (C.mark i)).symm + (fun y => f y - principalParts p z i y) ∘
        (chartAt ℂ (C.mark i)).symm := fun i => funext fun w => (add_sub_cancel _ _).symm
  refine ⟨h.mdifferentiableAt, fun i => ?_, fun i => ?_⟩
  · rw [RiemannSurface.MeromorphicAt, hadd]
    exact (meromorphicAt_principalParts hz p i).add (h.analyticAt_sub hz i).meromorphicAt
  · rw [RiemannSurface.order, hadd]
    refine (le_min ?_ ?_).trans (meromorphicOrderAt_add (meromorphicAt_principalParts hz p i)
      (h.analyticAt_sub hz i).meromorphicAt)
    · change _ ≤ RiemannSurface.order (principalParts p z i) (C.mark i)
      rw [principalParts_eq_polarPart]
      by_cases hQ : ∑ j : Fin (μ i), Polynomial.C (p i j) * X ^ (j.1 + 1) = 0
      · rw [hQ, show polarPart 0 1 (z i) = 0 from funext fun _ => eval_zero]
        refine le_top.trans (le_of_eq (meromorphicOrderAt_eq_top_iff.2 ?_).symm)
        exact Eventually.of_forall fun _ => rfl
      · rw [order_polarPart_of_ne_zero hQ one_ne_zero (order_coordinate hz h0 h1 i)]
        exact_mod_cast neg_le_neg (Int.ofNat_le.2 (natDegree_sum_le (p i)))
    · refine le_trans ?_ (h.analyticAt_sub hz i).meromorphicOrderAt_nonneg
      exact_mod_cast (by omega : -(μ i : ℤ) ≤ 0)

/-- **Constants have no principal parts.** -/
theorem IsPolarFunction.eq_zero_of_const {p : ∀ i, Fin (μ i) → ℂ}
    (h : IsPolarFunction C (principalParts p z) f) {a : ℂ}
    (ha : ∀ x, (∀ i, C.mark i ≠ x) → f x = a) : p = 0 := by
  funext i j
  set φ := chartAt ℂ (C.mark i)
  have hT : AnalyticAt ℂ (z i ∘ φ.symm) (φ (C.mark i)) :=
    analyticAt_chart (mem_chart_source ℂ _) (hz i)
  have key := residue_mul_pow_mul_deriv (φ := fun _ => a) (m := μ i)
    (p := fun k => if h : k < μ i then p i ⟨k, h⟩ else 0) hT
    (by rw [comp_apply, φ.left_inv (mem_chart_source ℂ _), h0])
    ((curveDeriv_eq_deriv (hz i).self_of_nhds).symm.trans_ne (h1 i)) (h.analyticAt_sub hz i)
    (by
      filter_upwards [(tendsto_chartAt_symm_punctured (C.mark i)).eventually
        (eventually_ne_mark_and_ne_node C (C.mark i))] with w hw
      rw [Finset.sum_range]
      simp only [comp_apply, Fin.is_lt, dite_true, Fin.eta, principalParts]
      rw [← ha _ hw.1, add_sub_cancel]) j.2
  rw [dif_pos j.2] at key
  exact key.symm.trans (residue_eq_zero_of_analyticAt
    ((analyticAt_const.mul (hT.pow _)).mul hT.deriv))

/-- **The derivative on a fixed curve**: near a simple cover with different critical values their
centred power sums are, on the coefficients of principal parts of functions, differentiable, and the
derivative is injective. -/
theorem IsPolarFunction.exists_hasFDerivWithinAt (hC : C.nodes = 0) {p₀ : ∀ i, Fin (μ i) → ℂ}
    (h : IsPolarFunction C (principalParts p₀ z) f) {c : Fin k → C.carrier}
    (hf : IsSimpleCover C.mark μ f c) (hinj : Injective fun j => f (c j))
    {θ : (∀ i, Fin (μ i) → ℂ) → Fin (k - 1) → ℂ}
    (hθ : ∀ᶠ p in 𝓝 p₀, ∀ (f : C.carrier → ℂ) (c : Fin k → C.carrier),
      IsPolarFunction C (principalParts p z) f → IsSimpleCover C.mark μ f c →
        θ p = centredPowerSums fun j => f (c j)) :
    ∃ D : (∀ i, Fin (μ i) → ℂ) →L[ℂ] Fin (k - 1) → ℂ,
      HasFDerivWithinAt θ D {p | ∃ f, IsPolarFunction C (principalParts p z) f} p₀ ∧
        ∀ v, (∃ f, IsPolarFunction C (principalParts v z) f) → D v = 0 → v = 0 := by
  have := C.compactSpace
  have := (connectedSpace_of_nodes_eq_zero hC).1
  let K := principalCoefficients C μ z
  obtain ⟨F, hF⟩ : ∃ F : K →ₗ[ℂ] C.carrier → ℂ, ∀ p : K,
    IsPolarFunction C (principalParts p.1 z) (F p) := exists_linear_isPolarFunction C μ z
  set e₀ : K := ⟨p₀, mem_principalCoefficients.2 ⟨f, h⟩⟩
  have hle : ∀ e, HasPolesLE C.mark μ (F e) := fun e => (hF e).hasPolesLE hz h0 h1
  obtain ⟨a, ha⟩ := (hF e₀).exists_eq_add h
  have hs : IsSimpleCover C.mark μ (F e₀) c := by
    rw [funext ha]
    exact hf.add_const a
  have hsi : Injective fun j => F e₀ (c j) := fun i j hij => hinj (by simpa [ha] using hij)
  obtain ⟨c', hc0, -, hc'⟩ := hs.exists_crit hle C.injective_mark
  have hd : HasFDerivAt (fun e : K => θ e) ((centredDeriv fun j => F e₀ (c j)).comp
      (.pi fun j => evalAt F (c j))) e₀ := by
    have h2 : HasFDerivAt (fun e => fun j => F e (c' e j)) (.pi fun j => evalAt F (c j)) e₀ :=
      hasFDerivAt_pi.2 fun j => hc0 ▸ hc'.self_of_nhds.2 j
    have h3 := (hasFDerivAt_centredPowerSums _).comp e₀ h2
    rw [hc0] at h3
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [continuous_subtype_val.continuousAt.eventually hθ, hc'] with e h₄ h₅
    exact h₄ (F e) (c' e) (hF e) h₅.1
  obtain ⟨π, hπ⟩ := K.subtype.exists_leftInverse_of_injective K.ker_subtype
  have hπ' : ∀ e : K, π e = e := LinearMap.congr_fun hπ
  set L := LinearMap.toContinuousLinearMap π
  have hL : HasFDerivAt (fun e : K => θ e) ((centredDeriv fun j => F e₀ (c j)).comp
      (.pi fun j => evalAt F (c j))) (L p₀) := by
    rwa [show L p₀ = e₀ from hπ' e₀]
  refine ⟨_, (hL.comp p₀ L.hasFDerivAt).hasFDerivWithinAt.congr (fun p hp => ?_) ?_,
    fun v hv hDv => ?_⟩
  · exact congrArg θ (congrArg Subtype.val (hπ' ⟨p, mem_principalCoefficients.2 hp⟩)).symm
  · exact congrArg θ (congrArg Subtype.val (hπ' e₀)).symm
  · set e : K := ⟨v, mem_principalCoefficients.2 hv⟩
    have hDe : centredDeriv (fun j => F e₀ (c j)) (fun j => F e (c j)) = 0 := by
      rw [← hDv]
      exact congrArg _ (funext fun j => (congrArg (evalAt F (c j)) (hπ' e)).symm)
    exact (hF e).eq_zero_of_const hz h0 h1 fun x hx =>
      hs.eq_of_apply_crit_curve hC (hle e) (eq_const_of_centredDeriv hsi hDe) hx

end GromovWitten
