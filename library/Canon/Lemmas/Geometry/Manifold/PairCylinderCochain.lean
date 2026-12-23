/-
Values of a pair of cochains on cylinders over a relative surface cycle.
-/
import Canon.Lemmas.Geometry.Manifold.CylinderCochain
import Canon.Lemmas.Manifold.DeRhamHomotopy

/-!
# Pairs of cochains on cylinders over relative cycles

Let `π : P → B` be a smooth map, `Ω` a four-form on `B`, `η` a three-form on `P`, and let `h` and
`β` be homomorphisms on three-chains of `B` and on two-chains of `P` with `h (∂C) = ∫_C Ω` and
`β (∂c) = h (π c) - ∫_c η` modulo the integers. A pair `(C, c)` of chains of manifolds `W` and `T`
with a map `J : T → W` has the value `h (f C) + β (g c)` for maps `f : W → B` and `g : T → P` over
`J` along which `Ω` and `η` pull back to zero. This file studies these values on cylinders.

## Main results

* `Manifold.cochain_pair_homotopy`: the values at the ends of a homotopy differ by the value of
  the cylinder over the boundary of the pair.
* `Manifold.cochain_pair_cycle_eq_zero`: the value on a cycle vanishes without homology.
* `Manifold.cochain_pair_loop_eq_zero`: the value on a loop that is homotopic to the restriction
  of a map of a vector space vanishes.
-/

open scoped Manifold ContDiff

universe u v w z

noncomputable section

namespace Manifold

variable {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} {B : Type u} [TopologicalSpace B] [ChartedSpace HB B]
  [IsManifold IB ∞ B]
  {EP HP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {P : Type u} [TopologicalSpace P] [ChartedSpace HP P]
  [IsManifold IP ∞ P]
  {EY HY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
  {IY : ModelWithCorners ℝ EY HY} {Y : Type v} [TopologicalSpace Y] [ChartedSpace HY Y]
  [IsManifold IY ∞ Y]
  {ET HT : Type*} [NormedAddCommGroup ET] [NormedSpace ℝ ET] [TopologicalSpace HT]
  {IT : ModelWithCorners ℝ ET HT} {T : Type v} [TopologicalSpace T] [ChartedSpace HT T]
  [IsManifold IT ∞ T]

open SmoothSimplex

/-- The boundary of the product of the interval with a chain of dimension two, after a map. -/
theorem chainBoundary_pushChain_crossOne_two_add {G : ℝ × Y → B}
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod IY) IB ∞ G) (z : SmoothSimplex IY Y 2 →₀ ℤ) :
    chainBoundary 2 (pushChain hG 3 (crossOne 2 (Finsupp.single unitPath 1) z)) +
        pushChain hG 2 (crossOne 1 (Finsupp.single unitPath 1) (chainBoundary 1 z)) =
      pushChain (f := fun y => G (1, y)) (hG.comp (contMDiff_const.prodMk contMDiff_id)) 2 z -
        pushChain (f := fun y => G (0, y)) (hG.comp (contMDiff_const.prodMk contMDiff_id)) 2 z := by
  rw [chainBoundary_pushChain hG, ← map_add, chainBoundary_crossOne_two, map_sub,
    pushChain_pushChain, pushChain_pushChain]
  congr 1

omit [IsManifold IY ∞ Y] [IsManifold IT ∞ T] [IsManifold IB ∞ B] [IsManifold IP ∞ P] in
/-- Cylinders commute with the images by a map over a map of the base. -/
theorem pushChain_crossOne_over {π : P → B} (hπ : ContMDiff IP IB ∞ π) {J : T → Y}
    (hJ : ContMDiff IT IY ∞ J) {G : ℝ × Y → B} (hG : ContMDiff (𝓘(ℝ, ℝ).prod IY) IB ∞ G)
    {G' : ℝ × T → P} (hG' : ContMDiff (𝓘(ℝ, ℝ).prod IT) IP ∞ G')
    (hGG' : ∀ t x, π (G' (t, x)) = G (t, J x)) (k : ℕ) (c : SmoothSimplex IT T k →₀ ℤ) :
    pushChain hG (k + 1) (crossOne k (Finsupp.single unitPath 1) (pushChain hJ k c)) =
      pushChain hπ (k + 1) (pushChain hG' (k + 1) (crossOne k (Finsupp.single unitPath 1) c)) := by
  rw [pushChain_crossOne_pushChain hG hJ, pushChain_pushChain]
  exact pushChain_congr _ _ (fun p : ℝ × T => (hGG' p.1 p.2).symm) _ _

variable {Ω : (b : B) → TangentSpace IB b [⋀^Fin 4]→L[ℝ] ℝ}
  {η : (p : P) → TangentSpace IP p [⋀^Fin 3]→L[ℝ] ℝ}
  {h : (SmoothSimplex IB B 3 →₀ ℤ) →+ AddCircle (1 : ℝ)}
  {β : (SmoothSimplex IP P 2 →₀ ℤ) →+ AddCircle (1 : ℝ)}
  {π : P → B} {hπ : ContMDiff IP IB ∞ π}
  (hh : ∀ C : SmoothSimplex IB B 4 →₀ ℤ,
    h (chainBoundary 3 C) = (chainIntegral IB Ω C : AddCircle (1 : ℝ)))
  (hβ : ∀ c : SmoothSimplex IP P 3 →₀ ℤ, β (chainBoundary 2 c) =
    h (pushChain hπ 3 c) - (chainIntegral IP η c : AddCircle (1 : ℝ)))
include hh hβ

omit [IsManifold IB ∞ B] [IsManifold IY ∞ Y] [IsManifold IT ∞ T] hh in
/-- The value of `β` on a boundary of the image of a chain along which `η` pulls back to zero is
the value of `h` on the image of the chain. -/
theorem cochain_total_boundary {g : T → P} (hg : ContMDiff IT IP ∞ g)
    (hη : pullback IT IP g η = 0) (d : SmoothSimplex IT T 3 →₀ ℤ) :
    β (chainBoundary 2 (pushChain hg 3 d)) = h (pushChain hπ 3 (pushChain hg 3 d)) := by
  rw [hβ, chainIntegral_pushChain, hη, chainIntegral_zero, AddCircle.coe_zero, sub_zero]

/-- **The homotopy formula**: the values of the ends of a homotopy on a pair `(C, c)` differ by
the value of the homotopy on the cylinder over `(∂C + J c, ∂c)`. -/
theorem cochain_pair_homotopy {J : T → Y} (hJ : ContMDiff IT IY ∞ J) {G : ℝ × Y → B}
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod IY) IB ∞ G)
    (hΩ : pullback (𝓘(ℝ, ℝ).prod IY) IB G Ω = 0) {G' : ℝ × T → P}
    (hG' : ContMDiff (𝓘(ℝ, ℝ).prod IT) IP ∞ G')
    (hη : pullback (𝓘(ℝ, ℝ).prod IT) IP G' η = 0)
    (hGG' : ∀ t x, π (G' (t, x)) = G (t, J x))
    (C : SmoothSimplex IY Y 3 →₀ ℤ) (c : SmoothSimplex IT T 2 →₀ ℤ) :
    h (pushChain hG 3 (crossOne 2 (Finsupp.single unitPath 1)
        (chainBoundary 2 C + pushChain hJ 2 c))) +
      β (pushChain hG' 2 (crossOne 1 (Finsupp.single unitPath 1) (chainBoundary 1 c))) =
    (h (pushChain (f := fun y => G (1, y)) (hG.comp (contMDiff_const.prodMk contMDiff_id)) 3 C) +
        β (pushChain (f := fun x => G' (1, x)) (hG'.comp (contMDiff_const.prodMk contMDiff_id)) 2
          c)) -
      (h (pushChain (f := fun y => G (0, y)) (hG.comp (contMDiff_const.prodMk contMDiff_id)) 3 C) +
        β (pushChain (f := fun x => G' (0, x)) (hG'.comp (contMDiff_const.prodMk contMDiff_id)) 2
          c)) := by
  have h3 := congrArg h (chainBoundary_pushChain_crossOne_three hG C)
  rw [map_add, cochain_boundary_eq_zero hh hG hΩ, zero_add, map_sub] at h3
  have h2 := congrArg β (chainBoundary_pushChain_crossOne_two_add hG' c)
  rw [map_add, cochain_total_boundary hβ hG' hη, map_sub,
    ← pushChain_crossOne_over hπ hJ hG hG' hGG' 2 c] at h2
  simp only [map_add]
  rw [add_sub_add_comm, ← h3, ← h2]
  abel

/-- The value on a cycle of a pair without homology is zero. -/
theorem cochain_pair_cycle_eq_zero
    (hY : ∀ x : SmoothSimplex IY Y 3 →₀ ℤ, chainBoundary 2 x = 0 → ∃ D, chainBoundary 3 D = x)
    (hT : ∀ x : SmoothSimplex IT T 2 →₀ ℤ, chainBoundary 1 x = 0 → ∃ d, chainBoundary 2 d = x)
    {J : T → Y} (hJ : ContMDiff IT IY ∞ J) {f : Y → B} (hf : ContMDiff IY IB ∞ f)
    (hΩ : pullback IY IB f Ω = 0) {g : T → P} (hg : ContMDiff IT IP ∞ g)
    (hη : pullback IT IP g η = 0) (hfg : ∀ x, π (g x) = f (J x))
    {C : SmoothSimplex IY Y 3 →₀ ℤ} {c : SmoothSimplex IT T 2 →₀ ℤ}
    (hC : chainBoundary 2 C + pushChain hJ 2 c = 0) (hc : chainBoundary 1 c = 0) :
    h (pushChain hf 3 C) + β (pushChain hg 2 c) = 0 := by
  obtain ⟨d, rfl⟩ := hT c hc
  obtain ⟨D, hD⟩ := hY (C + pushChain hJ 3 d)
    (by rw [map_add, chainBoundary_pushChain hJ, hC])
  obtain rfl : C = chainBoundary 3 D - pushChain hJ 3 d := by rw [hD, add_sub_cancel_right]
  rw [map_sub, map_sub, ← chainBoundary_pushChain hf, cochain_boundary_eq_zero hh hf hΩ,
    ← chainBoundary_pushChain hg, cochain_total_boundary hβ hg hη, pushChain_pushChain hJ hf,
    pushChain_pushChain hg hπ, pushChain_congr (f := f ∘ J) _ (hπ.comp hg) fun x => (hfg x).symm]
  abel

variable {ES HS : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES] [TopologicalSpace HS]
  {IS : ModelWithCorners ℝ ES HS} {S : Type w} [TopologicalSpace S] [ChartedSpace HS S]
  [IsManifold IS ∞ S]

omit hh hβ [IsManifold IB ∞ B] [IsManifold IP ∞ P] in
/-- The product of a one-cycle with a relative cycle `(y, z)` is a relative cycle. -/
theorem chainBoundary_crossOne_relative {J : T → Y} (hJ : ContMDiff IT IY ∞ J)
    {s : SmoothSimplex IS S 1 →₀ ℤ} (hs : chainBoundary 0 s = 0)
    {y : SmoothSimplex IY Y 2 →₀ ℤ} {z : SmoothSimplex IT T 1 →₀ ℤ}
    (hy : chainBoundary 1 y = pushChain hJ 1 z) (hz : chainBoundary 0 z = 0) :
    chainBoundary 2 (crossOne 2 s y) +
        pushChain ((contMDiff_id (I := IS)).prodMap hJ) 2 (crossOne 1 s z) = 0 ∧
      chainBoundary 1 (crossOne 1 s z) = 0 := by
  have hpr : ∀ p : S, ContMDiff IY (IS.prod IY) ∞ fun x : Y => (p, x) := fun _ =>
    contMDiff_const.prodMk contMDiff_id
  have hpr' : ∀ p : S, ContMDiff IT (IS.prod IT) ∞ fun x : T => (p, x) := fun _ =>
    contMDiff_const.prodMk contMDiff_id
  let ψ : (SmoothSimplex IS S 0 →₀ ℤ) →ₗ[ℤ] (SmoothSimplex (IS.prod IY) (S × Y) 2 →₀ ℤ) :=
    Finsupp.linearCombination ℤ fun p => pushChain (hpr (p.1 (stdSimplex.vertex 0))) 2 y
  let ψ' : (SmoothSimplex IS S 0 →₀ ℤ) →ₗ[ℤ] (SmoothSimplex (IS.prod IT) (S × T) 1 →₀ ℤ) :=
    Finsupp.linearCombination ℤ fun p => pushChain (hpr' (p.1 (stdSimplex.vertex 0))) 1 z
  have hid : ∀ c : SmoothSimplex IS S 1 →₀ ℤ,
      pushChain (f := id) (I := IS) (J := IS) contMDiff_id 1 c = c := fun c =>
    pushChain_eq_self contMDiff_id (fun _ => rfl) 1 c
  have key : ∀ c : SmoothSimplex IS S 1 →₀ ℤ,
      chainBoundary 2 (crossOne 2 c y) +
          pushChain ((contMDiff_id (I := IS)).prodMap hJ) 2 (crossOne 1 c z) =
        ψ (chainBoundary 0 c) ∧ chainBoundary 1 (crossOne 1 c z) = ψ' (chainBoundary 0 c) := by
    intro c
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb =>
      simp only [map_add, LinearMap.add_apply]
      exact ⟨by rw [← ha.1, ← hb.1]; abel, by rw [← ha.2, ← hb.2]⟩
    | single σ n =>
      have h2 := chainBoundary_crossOne_two (J := IY) σ y
      rw [hy, ← hid (Finsupp.single σ 1), crossOne_pushChain, hid] at h2
      have h1 := chainBoundary_crossOne_one (J := IT) σ z
      rw [hz, map_zero, add_zero] at h1
      have hd : chainBoundary 0 (Finsupp.single σ (1 : ℤ)) = _ :=
        smoothSingularChainComplex.d_hom_single_one IS S σ
      rw [← mul_one n, ← smul_eq_mul, ← Finsupp.smul_single]
      simp only [map_smul, LinearMap.smul_apply, ← smul_add]
      rw [h2, h1, hd]
      constructor <;>
      · refine congrArg (n • ·) ?_
        erw [map_sub]
        simp only [ψ, ψ', Finsupp.linearCombination_single, one_smul]
        rfl
  exact ⟨by rw [(key s).1, hs, map_zero], by rw [(key s).2, hs, map_zero]⟩

/-- The value on a loop of cylinders over a relative cycle vanishes when the loop is homotopic to
the restriction of maps of a vector space, with the forms pulling back to zero along both. -/
theorem cochain_pair_loop_eq_zero
    (hY : ∀ x : SmoothSimplex IY Y 3 →₀ ℤ, chainBoundary 2 x = 0 → ∃ D, chainBoundary 3 D = x)
    (hT : ∀ x : SmoothSimplex IT T 2 →₀ ℤ, chainBoundary 1 x = 0 → ∃ d, chainBoundary 2 d = x)
    {J : T → Y} (hJ : ContMDiff IT IY ∞ J)
    {V : Type z} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ι : S → V} (hι : ContMDiff IS 𝓘(ℝ, V) ∞ ι)
    {F : V × Y → B} (hF : ContMDiff (𝓘(ℝ, V).prod IY) IB ∞ F)
    (hΩF : pullback (𝓘(ℝ, V).prod IY) IB F Ω = 0)
    {F' : V × T → P} (hF' : ContMDiff (𝓘(ℝ, V).prod IT) IP ∞ F')
    (hηF : pullback (𝓘(ℝ, V).prod IT) IP F' η = 0)
    (hFF : ∀ v x, π (F' (v, x)) = F (v, J x))
    {g : ℝ × (S × Y) → B} (hg : ContMDiff (𝓘(ℝ, ℝ).prod (IS.prod IY)) IB ∞ g)
    (hΩg : pullback (𝓘(ℝ, ℝ).prod (IS.prod IY)) IB g Ω = 0)
    {g' : ℝ × (S × T) → P} (hg' : ContMDiff (𝓘(ℝ, ℝ).prod (IS.prod IT)) IP ∞ g')
    (hηg : pullback (𝓘(ℝ, ℝ).prod (IS.prod IT)) IP g' η = 0)
    (hgg : ∀ t (p : S × T), π (g' (t, p)) = g (t, (p.1, J p.2)))
    {k : S × Y → B} (hk : ContMDiff (IS.prod IY) IB ∞ k) (e₀ : ∀ p, g (0, p) = k p)
    (e₁ : ∀ p : S × Y, g (1, p) = F (ι p.1, p.2))
    {k' : S × T → P} (hk' : ContMDiff (IS.prod IT) IP ∞ k') (e₀' : ∀ p, g' (0, p) = k' p)
    (e₁' : ∀ p : S × T, g' (1, p) = F' (ι p.1, p.2))
    {s : SmoothSimplex IS S 1 →₀ ℤ} (hs : chainBoundary 0 s = 0)
    {y : SmoothSimplex IY Y 2 →₀ ℤ} {z : SmoothSimplex IT T 1 →₀ ℤ}
    (hy : chainBoundary 1 y = pushChain hJ 1 z) (hz : chainBoundary 0 z = 0) :
    h (pushChain hk 3 (crossOne 2 s y)) + β (pushChain hk' 2 (crossOne 1 s z)) = 0 := by
  obtain ⟨hC, hc⟩ := chainBoundary_crossOne_relative hJ hs hy hz
  have hlin : ContMDiff (𝓘(ℝ, ℝ).prod (IS.prod IY)) (𝓘(ℝ, V).prod IY) ∞
      fun p : ℝ × (S × Y) => (p.1 • ι p.2.1, p.2.2) :=
    (ContMDiff.smul (f := fun p : ℝ × (S × Y) => p.1) contMDiff_fst
      (hι.comp (contMDiff_fst.comp contMDiff_snd))).prodMk
      (contMDiff_snd.comp contMDiff_snd)
  have hlin' : ContMDiff (𝓘(ℝ, ℝ).prod (IS.prod IT)) (𝓘(ℝ, V).prod IT) ∞
      fun p : ℝ × (S × T) => (p.1 • ι p.2.1, p.2.2) :=
    (ContMDiff.smul (f := fun p : ℝ × (S × T) => p.1) contMDiff_fst
      (hι.comp (contMDiff_fst.comp contMDiff_snd))).prodMk
      (contMDiff_snd.comp contMDiff_snd)
  have hJS : ContMDiff (IS.prod IT) (IS.prod IY) ∞ (Prod.map (id : S → S) J) := contMDiff_id.prodMap hJ
  have hg0 := cochain_pair_homotopy hh hβ hJS hg hΩg hg' hηg hgg (crossOne 2 s y) (crossOne 1 s z)
  have hF0 := cochain_pair_homotopy hh hβ hJS (hF.comp hlin)
    (by rw [pullback_comp (hF.mdifferentiable (by simp)) (hlin.mdifferentiable (by simp)), hΩF,
      pullback_zero])
    (hF'.comp hlin')
    (by rw [pullback_comp (hF'.mdifferentiable (by simp)) (hlin'.mdifferentiable (by simp)), hηF,
      pullback_zero])
    (fun t p => hFF _ _) (crossOne 2 s y) (crossOne 1 s z)
  rw [hC, hc] at hg0 hF0
  simp only [map_zero, add_zero] at hg0 hF0
  rw [eq_comm, sub_eq_zero] at hg0 hF0
  rw [pushChain_congr _ hk e₀, pushChain_congr _ hk' e₀',
    pushChain_congr (f' := fun p : S × Y => (F ∘ fun p : ℝ × (S × Y) => (p.1 • ι p.2.1, p.2.2))
      (1, p)) _ ((hF.comp hlin).comp (contMDiff_const.prodMk contMDiff_id))
      (fun p => by simp [e₁]),
    pushChain_congr (f' := fun p : S × T => (F' ∘ fun p : ℝ × (S × T) => (p.1 • ι p.2.1, p.2.2))
      (1, p)) _ ((hF'.comp hlin').comp (contMDiff_const.prodMk contMDiff_id))
      (fun p => by simp [e₁'])] at hg0
  rw [← hg0, hF0]
  have hj : ContMDiff IY (𝓘(ℝ, V).prod IY) ∞ fun x : Y => ((0 : V), x) :=
    contMDiff_const.prodMk contMDiff_id
  have hj' : ContMDiff IT (𝓘(ℝ, V).prod IT) ∞ fun x : T => ((0 : V), x) :=
    contMDiff_const.prodMk contMDiff_id
  rw [pushChain_congr (f' := fun p : S × Y => F ((0 : V), p.2)) _
      ((hF.comp hj).comp contMDiff_snd) (fun p => by simp),
    pushChain_congr (f' := fun p : S × T => F' ((0 : V), p.2)) _
      ((hF'.comp hj').comp contMDiff_snd) (fun p => by simp),
    ← pushChain_pushChain contMDiff_snd (hF.comp hj),
    ← pushChain_pushChain contMDiff_snd (hF'.comp hj')]
  refine cochain_pair_cycle_eq_zero hh hβ hY hT hJ (hF.comp hj) ?_ (hF'.comp hj') ?_
    (fun x => hFF 0 x) ?_ ?_
  · rw [pullback_comp (hF.mdifferentiable (by simp)) (hj.mdifferentiable (by simp)), hΩF,
      pullback_zero]
  · rw [pullback_comp (hF'.mdifferentiable (by simp)) (hj'.mdifferentiable (by simp)), hηF,
      pullback_zero]
  · rw [chainBoundary_pushChain contMDiff_snd, pushChain_pushChain,
      pushChain_congr _ (contMDiff_snd.comp hJS) (fun _ => rfl),
      ← pushChain_pushChain hJS contMDiff_snd, ← map_add, hC, map_zero]
  · rw [chainBoundary_pushChain contMDiff_snd, hc, map_zero]

end Manifold
