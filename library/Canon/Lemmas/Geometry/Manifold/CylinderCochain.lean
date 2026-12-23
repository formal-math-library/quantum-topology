/-
Values of a cochain on cylinders over a surface cycle.
-/
import Canon.Lemmas.Geometry.Manifold.ChainIntegralPush
import Canon.Lemmas.Geometry.Manifold.ChainHomotopy
import Mathlib.Geometry.Manifold.Algebra.SMul

/-!
# Cochains of degree three on cylinders

Let `Ω` be a four-form on a manifold `B` and `h` a homomorphism on smooth singular chains of
dimension three whose value on a boundary `∂C` is `∫_C Ω` modulo the integers.  For a cycle `y` of
dimension two of a manifold `Y` this file studies the values of `h` on images of products of
one-chains with `y` by maps along which `Ω` pulls back to zero.

## Main results

* `Manifold.cochain_const_cylinder_eq_zero`: the value on a constant cylinder is zero.
* `Manifold.cochain_cylinder_eq_of_homotopy`: two cylinders joined by a homotopy differ by the
  cylinders swept by their ends.
* `Manifold.cochain_cylinder_boundary`: the cylinder over a boundary has as value the difference
  of the values at the ends.
* `Manifold.cochain_loop_eq_zero`: the value on a loop that is homotopic to the restriction of a
  map of the plane is zero.
-/

open scoped Manifold ContDiff

universe u v w z

noncomputable section

namespace Manifold

variable {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} {B : Type u} [TopologicalSpace B] [ChartedSpace HB B]
  [IsManifold IB ∞ B]
  {EY HY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
  {IY : ModelWithCorners ℝ EY HY} {Y : Type v} [TopologicalSpace Y] [ChartedSpace HY Y]
  [IsManifold IY ∞ Y]
  {ES HS : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES] [TopologicalSpace HS]
  {IS : ModelWithCorners ℝ ES HS} {S : Type w} [TopologicalSpace S] [ChartedSpace HS S]
  [IsManifold IS ∞ S]
  {Ω : (b : B) → TangentSpace IB b [⋀^Fin 4]→L[ℝ] ℝ}
  {h : (SmoothSimplex IB B 3 →₀ ℤ) →+ AddCircle (1 : ℝ)}

open SmoothSimplex

omit [IsManifold IB ∞ B] [IsManifold IY ∞ Y] [IsManifold IS ∞ S] in
/-- Maps of `ℝ × Y` that agree on `[0, 1] × Y` give the same cylinder over a chain. -/
theorem pushChain_crossOne_congr_of_eqOn {f g : ℝ × Y → B}
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod IY) IB ∞ f) (hg : ContMDiff (𝓘(ℝ, ℝ).prod IY) IB ∞ g)
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y, f (t, y) = g (t, y)) (k : ℕ)
    (c : SmoothSimplex IY Y k →₀ ℤ) :
    pushChain hf (k + 1) (crossOne k (Finsupp.single unitPath 1) c) =
      pushChain hg (k + 1) (crossOne k (Finsupp.single unitPath 1) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single τ n =>
    simp only [crossOne_single, map_smul, map_sum, pushChain_single]
    refine congrArg _ (Finset.sum_congr rfl fun j _ => congrArg _ ?_)
    exact congrArg (fun σ => Finsupp.single σ (1 : ℤ)) (Subtype.ext (funext fun x =>
      h _ (mem_Icc_of_mem_stdSimplex (stdSimplex.map (edgeMap j) x).2 1) _))

omit [IsManifold IB ∞ B] [IsManifold IY ∞ Y] in
/-- A cylinder over the image of a chain is the cylinder of the composite map over the chain. -/
theorem pushChain_crossOne_pushChain {EZ HZ : Type*} [NormedAddCommGroup EZ] [NormedSpace ℝ EZ]
    [TopologicalSpace HZ] {IZ : ModelWithCorners ℝ EZ HZ} {Z : Type w} [TopologicalSpace Z]
    [ChartedSpace HZ Z] {k : ℝ × Y → B} (hk : ContMDiff (𝓘(ℝ, ℝ).prod IY) IB ∞ k) {ψ : Z → Y}
    (hψ : ContMDiff IZ IY ∞ ψ) (j : ℕ) (z : SmoothSimplex IZ Z j →₀ ℤ) :
    pushChain hk (j + 1) (crossOne j (Finsupp.single unitPath 1) (pushChain hψ j z)) =
      pushChain (hk.comp ((contMDiff_id (I := 𝓘(ℝ, ℝ))).prodMap hψ)) (j + 1)
        (crossOne j (Finsupp.single unitPath 1) z) := by
  have hid : pushChain (f := id) (I := 𝓘(ℝ, ℝ)) (J := 𝓘(ℝ, ℝ)) contMDiff_id 1
      (Finsupp.single unitPath 1) = Finsupp.single unitPath 1 := by
    rw [pushChain_single]; rfl
  conv_lhs => rw [← hid]
  rw [crossOne_pushChain, pushChain_pushChain]

variable (hh : ∀ C : SmoothSimplex IB B 4 →₀ ℤ,
  h (chainBoundary 3 C) = (chainIntegral IB Ω C : AddCircle (1 : ℝ)))
include hh

omit [IsManifold IY ∞ Y] [IsManifold IS ∞ S] in
/-- The value of `h` on a boundary pushed forward by a map along which `Ω` pulls back to zero
vanishes. -/
theorem cochain_boundary_eq_zero {Z HZ EZ : Type*} [NormedAddCommGroup EZ] [NormedSpace ℝ EZ]
    [TopologicalSpace HZ] {IZ : ModelWithCorners ℝ EZ HZ} [TopologicalSpace Z] [ChartedSpace HZ Z]
    {f : Z → B} (hf : ContMDiff IZ IB ∞ f) (hΩ : pullback IZ IB f Ω = 0)
    (C : SmoothSimplex IZ Z 4 →₀ ℤ) : h (chainBoundary 3 (pushChain hf 4 C)) = 0 := by
  rw [hh, chainIntegral_pushChain, hΩ, chainIntegral_zero, AddCircle.coe_zero]

omit [IsManifold IS ∞ S] in
/-- The value of `h` on the cylinder over a cycle swept by a map that does not depend on the
parameter is zero. -/
theorem cochain_const_cylinder_eq_zero {k : ℝ × Y → B}
    (hk : ContMDiff (𝓘(ℝ, ℝ).prod IY) IB ∞ k) {f : Y → B} (hf : ContMDiff IY IB ∞ f)
    (hkf : ∀ p, k p = f p.2) (hΩ : pullback IY IB f Ω = 0) {y : SmoothSimplex IY Y 2 →₀ ℤ}
    (hy : chainBoundary 1 y = 0) :
    h (pushChain hk 3 (crossOne 2 (Finsupp.single unitPath 1) y)) = 0 := by
  obtain ⟨w, hw⟩ := exists_chainBoundary_eq_pushChain_snd_crossOne (I := 𝓘(ℝ, ℝ)) unitPath hy
  rw [pushChain_congr hk (hf.comp contMDiff_snd) hkf,
    ← pushChain_pushChain contMDiff_snd hf, ← hw, ← chainBoundary_pushChain hf]
  exact cochain_boundary_eq_zero hh hf hΩ w

omit [IsManifold IS ∞ S] in
/-- Two cylinders joined by a homotopy along which `Ω` pulls back to zero differ by the cylinders
that the homotopy sweeps at the two ends. -/
theorem cochain_cylinder_eq_of_homotopy {g : ℝ × (ℝ × Y) → B}
    (hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod IY)) IB ∞ g)
    (hΩ : pullback (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod IY)) IB g Ω = 0)
    {k₀ k₁ l₀ l₁ : ℝ × Y → B}
    (hk₀ : ContMDiff (𝓘(ℝ, ℝ).prod IY) IB ∞ k₀) (hk₁ : ContMDiff (𝓘(ℝ, ℝ).prod IY) IB ∞ k₁)
    (hl₀ : ContMDiff (𝓘(ℝ, ℝ).prod IY) IB ∞ l₀) (hl₁ : ContMDiff (𝓘(ℝ, ℝ).prod IY) IB ∞ l₁)
    (e₀ : ∀ p, g (0, p) = k₀ p) (e₁ : ∀ p, g (1, p) = k₁ p)
    (d₀ : ∀ s y, g (s, (0, y)) = l₀ (s, y)) (d₁ : ∀ s y, g (s, (1, y)) = l₁ (s, y))
    {y : SmoothSimplex IY Y 2 →₀ ℤ} (hy : chainBoundary 1 y = 0) :
    h (pushChain hl₁ 3 (crossOne 2 (Finsupp.single unitPath 1) y)) -
        h (pushChain hl₀ 3 (crossOne 2 (Finsupp.single unitPath 1) y)) =
      h (pushChain hk₁ 3 (crossOne 2 (Finsupp.single unitPath 1) y)) -
        h (pushChain hk₀ 3 (crossOne 2 (Finsupp.single unitPath 1) y)) := by
  have hc := chainBoundary_crossOne_two (I := 𝓘(ℝ, ℝ)) (J := IY) unitPath y
  rw [hy, map_zero, add_zero] at hc
  have hid : ∀ c : SmoothSimplex 𝓘(ℝ, ℝ) ℝ 1 →₀ ℤ,
      pushChain (f := id) (I := 𝓘(ℝ, ℝ)) (J := 𝓘(ℝ, ℝ)) contMDiff_id 1 c = c := fun c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | single σ n => rw [pushChain_single]; rfl
  have side : ∀ (t : ℝ) (l : ℝ × Y → B) (hl : ContMDiff (𝓘(ℝ, ℝ).prod IY) IB ∞ l),
      (∀ s x, g (s, (t, x)) = l (s, x)) →
      pushChain hg 3 (crossOne 2 (Finsupp.single unitPath 1)
          (pushChain (J := 𝓘(ℝ, ℝ).prod IY) (f := fun x => (t, x))
            (contMDiff_const.prodMk contMDiff_id) 2 y)) =
        pushChain hl 3 (crossOne 2 (Finsupp.single unitPath 1) y) := by
    intro t l hl hgl
    rw [← hid (Finsupp.single unitPath 1), crossOne_pushChain, pushChain_pushChain, hid]
    exact pushChain_congr _ _ (fun p : ℝ × Y => hgl p.1 p.2) 3 _
  have h1 := congrArg h (chainBoundary_pushChain_crossOne_three hg
    (crossOne 2 (Finsupp.single unitPath 1) y))
  rw [map_add, cochain_boundary_eq_zero hh hg hΩ, zero_add, hc, map_sub, map_sub, map_sub] at h1
  rw [side _ l₁ hl₁ (by simpa [unitPath_vertex_one] using d₁),
    side _ l₀ hl₀ (by simpa [unitPath_vertex_zero] using d₀),
    pushChain_congr _ hk₁ e₁, pushChain_congr _ hk₀ e₀, map_sub] at h1
  exact h1

omit [IsManifold IS ∞ S] in
/-- The value of `h` on a cylinder over a boundary is the difference of the values on the chain
at the two ends, when `Ω` pulls back to zero along the map that sweeps the cylinder. -/
theorem cochain_cylinder_boundary {k : ℝ × Y → B} (hk : ContMDiff (𝓘(ℝ, ℝ).prod IY) IB ∞ k)
    (hΩ : pullback (𝓘(ℝ, ℝ).prod IY) IB k Ω = 0) (z : SmoothSimplex IY Y 3 →₀ ℤ) :
    h (pushChain hk 3 (crossOne 2 (Finsupp.single unitPath 1) (chainBoundary 2 z))) =
      h (pushChain (f := fun x => k (1, x)) (hk.comp (contMDiff_const.prodMk contMDiff_id)) 3 z) -
        h (pushChain (f := fun x => k (0, x)) (hk.comp (contMDiff_const.prodMk contMDiff_id)) 3
          z) := by
  rw [← map_sub, ← chainBoundary_pushChain_crossOne_three hk z, map_add,
    cochain_boundary_eq_zero hh hk hΩ, zero_add]

/-- The value of `h` on a loop of cylinders vanishes when the loop is homotopic to the restriction
of a map of a vector space times `Y`, with `Ω` pulling back to zero along both. -/
theorem cochain_loop_eq_zero {V : Type z} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ι : S → V} (hι : ContMDiff IS 𝓘(ℝ, V) ∞ ι) {F : V × Y → B}
    (hF : ContMDiff (𝓘(ℝ, V).prod IY) IB ∞ F)
    (hΩF : pullback (𝓘(ℝ, V).prod IY) IB F Ω = 0) {g : ℝ × (S × Y) → B}
    (hg : ContMDiff (𝓘(ℝ, ℝ).prod (IS.prod IY)) IB ∞ g)
    (hΩg : pullback (𝓘(ℝ, ℝ).prod (IS.prod IY)) IB g Ω = 0)
    {k : S × Y → B} (hk : ContMDiff (IS.prod IY) IB ∞ k) (e₀ : ∀ p, g (0, p) = k p)
    (e₁ : ∀ p : S × Y, g (1, p) = F (ι p.1, p.2))
    {s : SmoothSimplex IS S 1 →₀ ℤ} (hs : chainBoundary 0 s = 0)
    {y : SmoothSimplex IY Y 2 →₀ ℤ} (hy : chainBoundary 1 y = 0) :
    h (pushChain hk 3 (crossOne 2 s y)) = 0 := by
  have hz : chainBoundary 2 (crossOne 2 s y) = 0 := by
    let ψ : (SmoothSimplex IS S 0 →₀ ℤ) →ₗ[ℤ] (SmoothSimplex (IS.prod IY) (S × Y) 2 →₀ ℤ) :=
      Finsupp.linearCombination ℤ fun p => pushChain (J := IS.prod IY)
        (f := fun x => (p.1 (stdSimplex.vertex 0), x)) (contMDiff_const.prodMk contMDiff_id) 2 y
    have key : ∀ c : SmoothSimplex IS S 1 →₀ ℤ,
        chainBoundary 2 (crossOne 2 c y) = ψ (chainBoundary 0 c) := by
      intro c
      induction c using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
      | single σ n =>
        have hc := chainBoundary_crossOne_two (J := IY) σ y
        rw [hy, map_zero, add_zero] at hc
        rw [← mul_one n, ← smul_eq_mul, ← Finsupp.smul_single]
        simp only [map_smul, LinearMap.smul_apply]
        rw [hc]
        refine congrArg (n • ·) ?_
        rw [show chainBoundary 0 (Finsupp.single σ 1) = _ from
          smoothSingularChainComplex.d_hom_single_one IS S σ]
        erw [map_sub]
        simp only [ψ, Finsupp.linearCombination_single, one_smul]
        rfl
    rw [key, hs, map_zero]
  have hlin : ContMDiff (𝓘(ℝ, ℝ).prod (IS.prod IY)) (𝓘(ℝ, V).prod IY) ∞
      fun p : ℝ × (S × Y) => (p.1 • ι p.2.1, p.2.2) :=
    (ContMDiff.smul (f := fun p : ℝ × (S × Y) => p.1) contMDiff_fst
      (hι.comp (contMDiff_fst.comp contMDiff_snd))).prodMk
      (contMDiff_snd.comp contMDiff_snd)
  have hZ := chainBoundary_pushChain_crossOne_three hg (crossOne 2 s y)
  rw [hz, map_zero, map_zero, add_zero] at hZ
  have hZ' := congrArg h hZ
  rw [cochain_boundary_eq_zero hh hg hΩg, map_sub, pushChain_congr _ hk e₀] at hZ'
  have hC := chainBoundary_pushChain_crossOne_three hlin (crossOne 2 s y)
  rw [hz, map_zero, map_zero, add_zero] at hC
  have hC' := congrArg (fun c => h (pushChain hF 3 c)) hC
  simp only [map_sub] at hC'
  rw [← chainBoundary_pushChain hF, cochain_boundary_eq_zero hh hF hΩF] at hC'
  have h0 : h (pushChain hF 3 (pushChain
      (hlin.comp ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id)) 3
        (crossOne 2 s y))) = 0 := by
    have hj : ContMDiff IY (𝓘(ℝ, V).prod IY) ∞ fun x : Y => ((0 : V), x) :=
      contMDiff_const.prodMk contMDiff_id
    have : ∀ c : SmoothSimplex IS S 1 →₀ ℤ, ∃ w : SmoothSimplex IY Y 4 →₀ ℤ, chainBoundary 3 w =
        pushChain (I := IS.prod IY) (J := IY) contMDiff_snd 3 (crossOne 2 c y) := by
      intro c
      induction c using Finsupp.induction_linear with
      | zero => exact ⟨0, by simp⟩
      | add a b ha hb =>
        obtain ⟨wa, ha⟩ := ha
        obtain ⟨wb, hb⟩ := hb
        exact ⟨wa + wb, by simp only [map_add, LinearMap.add_apply, ha, hb]⟩
      | single σ n =>
        obtain ⟨w, hw⟩ := exists_chainBoundary_eq_pushChain_snd_crossOne σ hy
        refine ⟨n • w, ?_⟩
        rw [← mul_one n, ← smul_eq_mul, ← Finsupp.smul_single]
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_one, hw]
    obtain ⟨w, hw⟩ := this s
    rw [pushChain_congr (f' := fun p : S × Y => ((0 : V), p.2)) _ (hj.comp contMDiff_snd)
      (fun p => by simp), ← pushChain_pushChain contMDiff_snd hj, ← hw,
      ← chainBoundary_pushChain hj, ← chainBoundary_pushChain hF]
    exact cochain_boundary_eq_zero hh hF hΩF _
  rw [h0, sub_zero, pushChain_pushChain] at hC'
  rw [pushChain_congr _ (hg.comp ((contMDiff_const (c := (1 : ℝ))).prodMk contMDiff_id))
    (fun p : S × Y =>
    (show F ((1 : ℝ) • ι p.1, p.2) = g (1, p) by rw [one_smul, e₁]))] at hC'
  rw [← hC'] at hZ'
  exact neg_eq_zero.1 ((zero_sub _).symm.trans hZ'.symm)

end Manifold
