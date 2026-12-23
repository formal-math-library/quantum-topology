/-
Transition values between pairs of a classifying map and a cycle of a surface.
-/
import Canon.Lemmas.Gauge.CylinderValue
import Canon.Lemmas.Gauge.ClassifyingHomotopy

/-!
# Transition values for pairs of a map and a cycle

A path `K` of maps of `Q → Y` that pull `Θ` back to `A`, together with a three-chain `u` of `Y`
with `∂u = y' - y`, gives a transition from the pair of the start of `K` and `y` to the pair of
the end of `K` and `y'`: the value of the cochain on the cylinder over `y` plus its value on the
image of `u` at the end.  These transitions do not depend on `u`, compose, and are natural in
maps of bundles.

## Main results

* `PrincipalBundle.cochain_pushChain_eq_of_chainBoundary_eq`: independence of the chain.
* `PrincipalBundle.cochain_cylinder_change_cycle`: the cylinder over a homologous cycle.
* `PrincipalBundle.cochain_transition_add`: transitions compose.
* `PrincipalBundle.cochain_cylinder_comp_bundleMap`: naturality.
* `PrincipalBundle.cochain_pushChain_sub_eq_cylinder`: the values of the two ends of a path on a
  chain differ by the cylinder of the restricted path over its boundary.
-/

open Bundle MulOpposite Set Manifold Manifold.SmoothSimplex
open scoped Manifold ContDiff

universe u u'

set_option maxSynthPendingDepth 3

noncomputable section

namespace PrincipalBundle

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] {HP : Type*} [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  [IsManifold IB ∞ B] {P : PrincipalBundle.{u} G B} [ChartedSpace HP P.E] [IsManifold IP ∞ P.E]
  {EY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] {HY : Type*} [TopologicalSpace HY]
  {IY : ModelWithCorners ℝ EY HY} {Y : Type*} [TopologicalSpace Y] [ChartedSpace HY Y]
  [IsManifold IY ∞ Y]
  {EQ : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] {HQ : Type*} [TopologicalSpace HQ]
  {IQ : ModelWithCorners ℝ EQ HQ} {Q : PrincipalBundle.{u'} G Y} [ChartedSpace HQ Q.E]
  [IsManifold IQ ∞ Q.E]
  {Θ : ∀ x : P.E, TangentSpace IP x →L[ℝ] GroupLieAlgebra I G}
  {A : ∀ x : Q.E, TangentSpace IQ x →L[ℝ] GroupLieAlgebra I G}
  {Ω : (b : B) → TangentSpace IB b [⋀^Fin 4]→L[ℝ] ℝ}
  {h : (SmoothSimplex IB B 3 →₀ ℤ) →+ AddCircle (1 : ℝ)}
  (hh : ∀ C : SmoothSimplex IB B 4 →₀ ℤ,
    h (chainBoundary 3 C) = (chainIntegral IB Ω C : AddCircle (1 : ℝ)))

include hh

omit [IsManifold IP ∞ P.E] [IsManifold IQ ∞ Q.E] in
/-- Over a manifold without homology in degree three, the value of `h` on the image of a chain by
a map along which `Ω` pulls back to zero depends only on the boundary of the chain. -/
theorem cochain_pushChain_eq_of_chainBoundary_eq
    (hY : ∀ z : SmoothSimplex IY Y 3 →₀ ℤ, chainBoundary 2 z = 0 → ∃ v, chainBoundary 3 v = z)
    {f : Y → B} (hf : ContMDiff IY IB ∞ f) (hΩf : Manifold.pullback IY IB f Ω = 0)
    {u u₁ : SmoothSimplex IY Y 3 →₀ ℤ} (hu : chainBoundary 2 u = chainBoundary 2 u₁) :
    h (pushChain hf 3 u) = h (pushChain hf 3 u₁) := by
  obtain ⟨v, hv⟩ := hY (u - u₁) (by rw [map_sub, hu, sub_self])
  rw [← sub_eq_zero, ← map_sub, ← map_sub, ← hv, ← chainBoundary_pushChain hf]
  exact cochain_boundary_eq_zero hh hf hΩf v

omit [IsManifold IP ∞ P.E] [IsManifold IQ ∞ Q.E] in
/-- Changing the cycle by a boundary changes the value on a cylinder by the difference of the
values at the ends. -/
theorem cochain_cylinder_change_cycle {k : ℝ × Y → B} (hk : ContMDiff (𝓘(ℝ, ℝ).prod IY) IB ∞ k)
    (hΩk : Manifold.pullback (𝓘(ℝ, ℝ).prod IY) IB k Ω = 0)
    {y y' : SmoothSimplex IY Y 2 →₀ ℤ} {u : SmoothSimplex IY Y 3 →₀ ℤ}
    (hu : chainBoundary 2 u = y' - y) :
    h (pushChain hk 3 (crossOne 2 (Finsupp.single unitPath 1) y')) =
      h (pushChain hk 3 (crossOne 2 (Finsupp.single unitPath 1) y)) +
        (h (pushChain (f := fun x => k (1, x)) (hk.comp (contMDiff_const.prodMk contMDiff_id)) 3 u) -
          h (pushChain (f := fun x => k (0, x)) (hk.comp (contMDiff_const.prodMk contMDiff_id)) 3
            u)) := by
  rw [← cochain_cylinder_boundary hh hk hΩk u, hu, map_sub, map_sub, map_sub]
  abel

variable [LieGroup I ∞ G] [FiniteDimensional ℝ E] [FiniteDimensional ℝ EY]
  {pol : LieGroup.invariantForms I G 2}
  (hdim : Module.finrank ℝ EY < 4) (hP : P.IsSmooth IB I IP) (hQ : Q.IsSmooth IY I IQ)
  (hΘ : P.IsConnection I IP hP Θ)
  (hΩ : Manifold.pullback IP IB P.proj Ω = LieGroup.invariantForms.chernWeilForm I IP pol Θ)
  (hplane : ∃ L : ℂ × Q.E → P.E, PullsBackToProd 𝓘(ℝ, ℂ) Θ A L)
  (hcircle : ∀ L L' : Circle × Q.E → P.E, PullsBackToProd (𝓡 1) Θ A L →
    PullsBackToProd (𝓡 1) Θ A L' → ∃ T : (ℝ × Circle) × Q.E → P.E,
      PullsBackToProd (𝓘(ℝ, ℝ).prod (𝓡 1)) Θ A T ∧
        (∀ z q, T ((0, z), q) = L (z, q)) ∧ ∀ z q, T ((1, z), q) = L' (z, q))
  (hline : ∀ K K' : ℝ × Q.E → P.E, PullsBackToProd 𝓘(ℝ, ℝ) Θ A K →
    PullsBackToProd 𝓘(ℝ, ℝ) Θ A K' → ∃ T : (ℝ × ℝ) × Q.E → P.E,
      PullsBackToProd (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) Θ A T ∧
        (∀ t q, T ((0, t), q) = K (t, q)) ∧ ∀ t q, T ((1, t), q) = K' (t, q))

include hdim hQ hΘ hΩ hplane hcircle hline in
/-- Transitions compose: the transition along `M` from `y` to `y''` is the sum of those along `K`
from `y` to `y'` and along `J` from `y'` to `y''`. -/
theorem cochain_transition_add {K J M : ℝ × Q.E → P.E} (hK : PullsBackToProd 𝓘(ℝ, ℝ) Θ A K)
    (hJ : PullsBackToProd 𝓘(ℝ, ℝ) Θ A J) (hM : PullsBackToProd 𝓘(ℝ, ℝ) Θ A M)
    (e₀ : ∀ q, K (0, q) = M (0, q)) (e₁ : ∀ q, K (1, q) = J (0, q))
    (e₂ : ∀ q, J (1, q) = M (1, q)) {k j m : ℝ × Y → B}
    (hk : ContMDiff (𝓘(ℝ, ℝ).prod IY) IB ∞ k) (hj : ContMDiff (𝓘(ℝ, ℝ).prod IY) IB ∞ j)
    (hm : ContMDiff (𝓘(ℝ, ℝ).prod IY) IB ∞ m)
    (hkK : ∀ t q, k (t, Q.proj q) = P.proj (K (t, q)))
    (hjJ : ∀ t q, j (t, Q.proj q) = P.proj (J (t, q)))
    (hmM : ∀ t q, m (t, Q.proj q) = P.proj (M (t, q)))
    (hY : ∀ z : SmoothSimplex IY Y 3 →₀ ℤ, chainBoundary 2 z = 0 → ∃ v, chainBoundary 3 v = z)
    {y y' y'' : SmoothSimplex IY Y 2 →₀ ℤ} (hy : chainBoundary 1 y = 0)
    {u v w : SmoothSimplex IY Y 3 →₀ ℤ} (hu : chainBoundary 2 u = y' - y)
    (hv : chainBoundary 2 v = y'' - y') (hw : chainBoundary 2 w = y'' - y) :
    h (pushChain hm 3 (crossOne 2 (Finsupp.single unitPath 1) y)) +
        h (pushChain (f := fun x => m (1, x)) (hm.comp (contMDiff_const.prodMk contMDiff_id)) 3
          w) =
      h (pushChain hk 3 (crossOne 2 (Finsupp.single unitPath 1) y)) +
          h (pushChain (f := fun x => k (1, x)) (hk.comp (contMDiff_const.prodMk contMDiff_id)) 3
            u) +
        (h (pushChain hj 3 (crossOne 2 (Finsupp.single unitPath 1) y')) +
          h (pushChain (f := fun x => j (1, x)) (hj.comp (contMDiff_const.prodMk contMDiff_id)) 3
            v)) := by
  obtain ⟨j', hj', hj'J, hj0⟩ := hJ.exists_base hdim hP hQ hΘ hΩ
  obtain rfl : j = j' := baseMap_eq hjJ hj'J
  obtain ⟨m', hm', hm'M, hm0⟩ := hM.exists_base hdim hP hQ hΘ hΩ
  obtain rfl : m = m' := baseMap_eq hmM hm'M
  have hend : ∀ x, j (1, x) = m (1, x) ∧ j (0, x) = k (1, x) := fun x => by
    obtain ⟨q, rfl⟩ := Q.surjective_proj x
    rw [hjJ, hmM, hjJ, hkK, e₂, e₁]
    exact ⟨rfl, rfl⟩
  have hpull : Manifold.pullback IY IB (fun x => m (1, x)) Ω = 0 := by
    have hs : ContMDiff IY (𝓘(ℝ, ℝ).prod IY) ∞ fun x : Y => ((1 : ℝ), x) :=
      contMDiff_const.prodMk contMDiff_id
    rw [show (fun x => m (1, x)) = m ∘ fun x : Y => ((1 : ℝ), x) from rfl,
      Manifold.pullback_comp (hm.mdifferentiable (by simp)) (hs.mdifferentiable (by simp)), hm0,
      Manifold.pullback_zero]
  rw [cochain_cylinder_add hdim hP hQ hΘ hΩ hh hplane hcircle hline hK hJ hM e₀ e₁ e₂ hk hj hm
      hkK hjJ hmM hy, cochain_cylinder_change_cycle hh hj hj0 hu,
    pushChain_congr _ (hm.comp (contMDiff_const.prodMk contMDiff_id)) (fun x => (hend x).1) 3 u,
    pushChain_congr (f := fun x => j (1, x)) _ (hm.comp (contMDiff_const.prodMk contMDiff_id))
      (fun x => (hend x).1) 3 v,
    pushChain_congr (f := fun x => j (0, x)) _ (hk.comp (contMDiff_const.prodMk contMDiff_id))
      (fun x => (hend x).2) 3 u,
    cochain_pushChain_eq_of_chainBoundary_eq hh hY
      (hm.comp (contMDiff_const.prodMk contMDiff_id)) hpull
      (u₁ := u + v) (by rw [map_add, hu, hv, hw]; abel), map_add, map_add]
  abel

omit hh in
omit [IsManifold IP ∞ P.E] [IsManifold IQ ∞ Q.E] [FiniteDimensional ℝ EY] [LieGroup I ∞ G]
  [FiniteDimensional ℝ E] [IsManifold IB ∞ B] [IsManifold IY ∞ Y] in
/-- The cylinder of a path composed with a map of bundles over `φ` has over a cycle `y'` the
value that the cylinder of the path has over `φ_* y'`. -/
theorem cochain_cylinder_comp_bundleMap {EY' : Type*} [NormedAddCommGroup EY'] [NormedSpace ℝ EY']
    {HY' : Type*} [TopologicalSpace HY'] {IY' : ModelWithCorners ℝ EY' HY'}
    {Y' : Type*} [TopologicalSpace Y'] [ChartedSpace HY' Y']
    {Q' : PrincipalBundle.{u'} G Y'} {ψ : Q'.E → Q.E} {φ : Y' → Y} (hφ : ContMDiff IY' IY ∞ φ)
    (hψ : ∀ q, Q.proj (ψ q) = φ (Q'.proj q)) {K : ℝ × Q.E → P.E} {k : ℝ × Y → B}
    (hk : ContMDiff (𝓘(ℝ, ℝ).prod IY) IB ∞ k)
    (hkK : ∀ t q, k (t, Q.proj q) = P.proj (K (t, q))) {k' : ℝ × Y' → B}
    (hk' : ContMDiff (𝓘(ℝ, ℝ).prod IY') IB ∞ k')
    (hk'K : ∀ t q, k' (t, Q'.proj q) = P.proj (K (t, ψ q)))
    (y' : SmoothSimplex IY' Y' 2 →₀ ℤ) :
    h (pushChain hk' 3 (crossOne 2 (Finsupp.single unitPath 1) y')) =
      h (pushChain hk 3 (crossOne 2 (Finsupp.single unitPath 1) (pushChain hφ 2 y'))) := by
  rw [pushChain_crossOne_pushChain hk hφ]
  refine congrArg h (pushChain_congr _ _ (fun p => ?_) 3 _)
  obtain ⟨t, x⟩ := p
  obtain ⟨q, rfl⟩ := Q'.surjective_proj x
  show k' (t, Q'.proj q) = k (t, φ (Q'.proj q))
  rw [hk'K, ← hψ, hkK]

omit [IsManifold IP ∞ P.E] [IsManifold IQ ∞ Q.E] [FiniteDimensional ℝ EY] [LieGroup I ∞ G]
  [FiniteDimensional ℝ E] in
/-- Let a chain `x` have boundary the image of `y'` by a map `φ` that a map of bundles `ψ` covers.
The values at the two ends of a path on `x` differ by the value on the cylinder over `y'` of the
path composed with `ψ`. -/
theorem cochain_pushChain_sub_eq_cylinder {EY' : Type*} [NormedAddCommGroup EY']
    [NormedSpace ℝ EY'] {HY' : Type*} [TopologicalSpace HY'] {IY' : ModelWithCorners ℝ EY' HY'}
    {Y' : Type*} [TopologicalSpace Y'] [ChartedSpace HY' Y']
    {Q' : PrincipalBundle.{u'} G Y'} {ψ : Q'.E → Q.E} {φ : Y' → Y} (hφ : ContMDiff IY' IY ∞ φ)
    (hψ : ∀ q, Q.proj (ψ q) = φ (Q'.proj q)) {K : ℝ × Q.E → P.E} {k : ℝ × Y → B}
    (hk : ContMDiff (𝓘(ℝ, ℝ).prod IY) IB ∞ k)
    (hΩk : Manifold.pullback (𝓘(ℝ, ℝ).prod IY) IB k Ω = 0)
    (hkK : ∀ t q, k (t, Q.proj q) = P.proj (K (t, q))) {k' : ℝ × Y' → B}
    (hk' : ContMDiff (𝓘(ℝ, ℝ).prod IY') IB ∞ k')
    (hk'K : ∀ t q, k' (t, Q'.proj q) = P.proj (K (t, ψ q)))
    {x : SmoothSimplex IY Y 3 →₀ ℤ} {y' : SmoothSimplex IY' Y' 2 →₀ ℤ}
    (hx : chainBoundary 2 x = pushChain hφ 2 y') :
    h (pushChain hk' 3 (crossOne 2 (Finsupp.single unitPath 1) y')) =
      h (pushChain (f := fun z => k (1, z)) (hk.comp (contMDiff_const.prodMk contMDiff_id)) 3 x) -
        h (pushChain (f := fun z => k (0, z)) (hk.comp (contMDiff_const.prodMk contMDiff_id)) 3
          x) := by
  rw [← cochain_cylinder_boundary hh hk hΩk x, hx,
    cochain_cylinder_comp_bundleMap hφ hψ hk hkK hk' hk'K]

end PrincipalBundle
