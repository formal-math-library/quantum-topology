/-
Values of a pair of cochains on cylinders along which the forms do not vanish.
-/
import Canon.Lemmas.Geometry.Manifold.ChainFibreIntegral
import Canon.Lemmas.Geometry.Manifold.PairCylinderCochain

/-!
# Pairs of cochains on squares over relative cycles

Let `π : P → B`, `h` and `β` be as for pairs of cochains on cylinders: `h (∂C) = ∫_C Ω` and
`β (∂c) = h (π c) - ∫_c η` modulo the integers. The values at the ends of any homotopy differ by
the value of the cylinder over the boundary of the pair and by the integrals of `Ω` and `η` over
the cylinders. These integrals are smooth in the parameters of a chain that moves smoothly.

## Main results

* `FurtherTheory.cochain_pair_sweep`: the homotopy formula with its integrals.
* `FurtherTheory.cochain_pair_rectangle`: the formula for a square of maps over a relative cycle.
* `FurtherTheory.contDiff_chainIntegral_pushChain_slice`: integrals over moving chains are smooth.
-/

open Manifold Manifold.SmoothSimplex
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheory

section Slices

variable {EM HM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} {M : Type} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold IM ∞ M]
  {EN HN : Type} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  {IN : ModelWithCorners ℝ EN HN} {N : Type} [TopologicalSpace N] [ChartedSpace HN N]
  [IsManifold IN ∞ N] {k : ℕ}

section Parameters

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The restrictions of a smooth form of `V × M` to the slices form a smooth family. -/
theorem isSmoothFormFamily_slices
    {α : (p : V × M) → TangentSpace (𝓘(ℝ, V).prod IM) p [⋀^Fin k]→L[ℝ] ℝ}
    (hα : IsSmoothForm (𝓘(ℝ, V).prod IM) α) :
    IsSmoothFormFamily IM fun v : V =>
      Manifold.pullback IM (𝓘(ℝ, V).prod IM) (fun x : M => (v, x)) α := by
  intro x₀
  let S : ((V × EM) [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] EM [⋀^Fin k]→L[ℝ] ℝ :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM (ContinuousLinearMap.inr ℝ V EM)
  have hs : ContDiffOn ℝ ∞ (fun z : V × EM =>
      S (formInChartB (𝓘(ℝ, V).prod IM) ((0, x₀) : V × M) α z))
      (Set.univ ×ˢ (extChartAt IM x₀).target) :=
    S.contDiff.comp_contDiffOn ((hα ((0, x₀) : V × M)).mono fun z hz => by
      rw [extChartAt_prod, extChartAt_model_space_eq_id]
      exact ⟨Set.mem_univ _, hz.2⟩)
  refine hs.congr fun z hz => ?_
  have hsymm : (extChartAt (𝓘(ℝ, V).prod IM) ((0, x₀) : V × M)).symm z =
      (z.1, (extChartAt IM x₀).symm z.2) := by
    rw [extChartAt_prod]
    rfl
  ext u
  show _ = formInChartB (𝓘(ℝ, V).prod IM) ((0, x₀) : V × M) α z fun i => ((0 : V), u i)
  rw [formInChart_apply, formInChart_apply, hsymm]
  refine congrArg (show (V × EM) [⋀^Fin k]→L[ℝ] ℝ from α (z.1, (extChartAt IM x₀).symm z.2))
    (funext fun i => ?_)
  rw [tangentCoordChange_prod (p := ((0, x₀) : V × M)) (by simp [chartAt_self_eq])
    ⟨(extChartAt IM x₀).map_target hz.2, mem_extChartAt_source _⟩, mfderiv_prod_right]
  refine Prod.ext ?_ rfl
  show _ = tangentCoordChange 𝓘(ℝ, V) 0 z.1 z.1 0
  rw [map_zero]
  rfl

/-- The integral of a smooth form over a chain that moves smoothly is smooth in the parameters. -/
theorem contDiff_chainIntegral_pushChain_slice [FiniteDimensional ℝ V] {Φ : V × M → N}
    (hΦ : ContMDiff (𝓘(ℝ, V).prod IM) IN ∞ Φ)
    {α : (x : N) → TangentSpace IN x [⋀^Fin k]→L[ℝ] ℝ} (hα : IsSmoothForm IN α)
    (c : SmoothSimplex IM M k →₀ ℤ) :
    ContDiff ℝ ∞ fun v : V => chainIntegral IN α
      (pushChain (f := fun x => Φ (v, x)) (hΦ.comp (contMDiff_const.prodMk contMDiff_id)) k c) := by
  refine (congrArg (ContDiff ℝ ∞) (funext fun v => ?_)).mp
    ((isSmoothFormFamily_slices (hα.pullback hΦ)).contDiff_chainIntegral c)
  rw [chainIntegral_pushChain]
  exact congrArg (fun η => chainIntegral IM η c) (pullback_comp (hΦ.mdifferentiable (by simp))
    ((contMDiff_const.prodMk contMDiff_id).mdifferentiable (n := ∞) (by simp)) α).symm

end Parameters

/-- The integral of a smooth form over the product of a path of the line, a path that moves
smoothly and a chain is smooth in the time. -/
theorem contDiff_chainIntegral_crossOne_crossOne {j : ℕ}
    {α : (p : ℝ × (ℝ × M)) → TangentSpace (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod IM)) p
      [⋀^Fin (j + 1 + 1)]→L[ℝ] ℝ}
    (hα : IsSmoothForm (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod IM)) α) {φ : ℝ → ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ fun z : ℝ × ℝ => φ z.1 z.2) (τ σ : SmoothSimplex 𝓘(ℝ, ℝ) ℝ 1)
    (c : SmoothSimplex IM M j →₀ ℤ) :
    ContDiff ℝ ∞ fun t : ℝ => chainIntegral (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod IM)) α
      (crossOne (j + 1) (Finsupp.single τ 1) (crossOne j (Finsupp.single (σ.map (f := φ t)
        (hφ.comp (contDiff_const.prodMk contDiff_id)).contMDiff) 1) c)) := by
  have hid : pushChain (f := id) (I := 𝓘(ℝ, ℝ)) (J := 𝓘(ℝ, ℝ)) contMDiff_id 1
      (Finsupp.single τ (1 : ℤ)) = Finsupp.single τ 1 :=
    pushChain_eq_self contMDiff_id (fun _ => rfl) 1 _
  have hid' : pushChain (f := id) (I := IM) (J := IM) contMDiff_id j c = c :=
    pushChain_eq_self contMDiff_id (fun _ => rfl) j _
  have h := contDiff_chainIntegral_pushChain_slice
    (Φ := fun w : ℝ × (ℝ × (ℝ × M)) => (w.2.1, (φ w.1 w.2.2.1, w.2.2.2)))
    (IM := 𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod IM)) (IN := 𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod IM))
    ((contMDiff_fst.comp contMDiff_snd).prodMk ((hφ.contMDiff.comp
      (contMDiff_fst.prodMk_space (contMDiff_fst.comp (contMDiff_snd.comp contMDiff_snd)))).prodMk
        (contMDiff_snd.comp (contMDiff_snd.comp contMDiff_snd)))) hα
    (crossOne (j + 1) (Finsupp.single τ 1) (crossOne j (Finsupp.single σ 1) c))
  refine (congrArg (ContDiff ℝ ∞) (funext fun t => ?_)).mp h
  refine congrArg (chainIntegral _ α) ?_
  conv_rhs => rw [← hid, ← hid', ← pushChain_single, crossOne_pushChain, crossOne_pushChain]

end Slices

variable {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {EP HP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]
  {EY HY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
  {IY : ModelWithCorners ℝ EY HY} {Y : Type*} [TopologicalSpace Y] [ChartedSpace HY Y]
  {ET HT : Type*} [NormedAddCommGroup ET] [NormedSpace ℝ ET] [TopologicalSpace HT]
  {IT : ModelWithCorners ℝ ET HT} {T : Type*} [TopologicalSpace T] [ChartedSpace HT T]

/-- The image of the product of a path of the line with a chain under a map of `ℝ × Y`. -/
def sweptChain {k : ℝ × Y → B} (hk : ContMDiff (𝓘(ℝ, ℝ).prod IY) IB ∞ k)
    (σ : SmoothSimplex 𝓘(ℝ, ℝ) ℝ 1) (j : ℕ) :
    (SmoothSimplex IY Y j →₀ ℤ) →ₗ[ℤ] SmoothSimplex IB B (j + 1) →₀ ℤ :=
  (pushChain hk (j + 1)).comp (crossOne j (Finsupp.single σ 1))

theorem sweptChain_congr {k k' : ℝ × Y → B} (hk : ContMDiff (𝓘(ℝ, ℝ).prod IY) IB ∞ k)
    (hk' : ContMDiff (𝓘(ℝ, ℝ).prod IY) IB ∞ k') (h : ∀ p, k p = k' p)
    (σ : SmoothSimplex 𝓘(ℝ, ℝ) ℝ 1) (j : ℕ) (c : SmoothSimplex IY Y j →₀ ℤ) :
    sweptChain hk σ j c = sweptChain hk' σ j c :=
  pushChain_congr hk hk' h (j + 1) _

/-- The chain swept along the image of a path of the line. -/
theorem sweptChain_map {k : ℝ × Y → B} (hk : ContMDiff (𝓘(ℝ, ℝ).prod IY) IB ∞ k) {φ : ℝ → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ φ) (σ : SmoothSimplex 𝓘(ℝ, ℝ) ℝ 1) (j : ℕ)
    (c : SmoothSimplex IY Y j →₀ ℤ) :
    sweptChain hk (σ.map hφ) j c = sweptChain (k := fun p : ℝ × Y => k (φ p.1, p.2))
      (hk.comp ((hφ.comp contMDiff_fst).prodMk contMDiff_snd)) σ j c := by
  have hid : pushChain (f := id) (I := IY) (J := IY) contMDiff_id j c = c :=
    pushChain_eq_self contMDiff_id (fun _ => rfl) j _
  show pushChain hk (j + 1) (crossOne j (Finsupp.single (σ.map hφ) 1) c) = _
  conv_lhs => rw [← pushChain_single, ← hid]
  rw [crossOne_pushChain, pushChain_pushChain]
  rfl

/-- The chain swept by the image of a chain. -/
theorem sweptChain_pushChain {k : ℝ × Y → B} (hk : ContMDiff (𝓘(ℝ, ℝ).prod IY) IB ∞ k) {ψ : T → Y}
    (hψ : ContMDiff IT IY ∞ ψ) (σ : SmoothSimplex 𝓘(ℝ, ℝ) ℝ 1) (j : ℕ)
    (c : SmoothSimplex IT T j →₀ ℤ) :
    sweptChain hk σ j (pushChain hψ j c) =
      sweptChain (k := fun p : ℝ × T => k (p.1, ψ p.2))
        (hk.comp (contMDiff_fst.prodMk (hψ.comp contMDiff_snd))) σ j c := by
  have hid : pushChain (f := id) (I := 𝓘(ℝ, ℝ)) (J := 𝓘(ℝ, ℝ)) contMDiff_id 1
      (Finsupp.single σ (1 : ℤ)) = Finsupp.single σ 1 :=
    pushChain_eq_self contMDiff_id (fun _ => rfl) 1 _
  show pushChain hk (j + 1) (crossOne j (Finsupp.single σ 1) (pushChain hψ j c)) = _
  conv_lhs => rw [← hid]
  rw [crossOne_pushChain, pushChain_pushChain]
  rfl

/-- The image of a swept chain. -/
theorem pushChain_sweptChain {k : ℝ × T → P} (hk : ContMDiff (𝓘(ℝ, ℝ).prod IT) IP ∞ k) {π : P → B}
    (hπ : ContMDiff IP IB ∞ π) (σ : SmoothSimplex 𝓘(ℝ, ℝ) ℝ 1) (j : ℕ)
    (c : SmoothSimplex IT T j →₀ ℤ) :
    pushChain hπ (j + 1) (sweptChain hk σ j c) = sweptChain (k := π ∘ k) (hπ.comp hk) σ j c :=
  pushChain_pushChain hk hπ _ _

/-- A form that pulls back to zero along a map has integral zero over the chains that it sweeps. -/
theorem chainIntegral_sweptChain_eq_zero {k : ℝ × Y → B}
    (hk : ContMDiff (𝓘(ℝ, ℝ).prod IY) IB ∞ k) {j : ℕ}
    {α : (b : B) → TangentSpace IB b [⋀^Fin (j + 1)]→L[ℝ] ℝ}
    (h : pullback (𝓘(ℝ, ℝ).prod IY) IB k α = 0) (σ : SmoothSimplex 𝓘(ℝ, ℝ) ℝ 1)
    (c : SmoothSimplex IY Y j →₀ ℤ) : chainIntegral IB α (sweptChain hk σ j c) = 0 :=
  (chainIntegral_pushChain hk α _).trans (by rw [h, chainIntegral_zero])

variable [IsManifold IB ∞ B] [IsManifold IP ∞ P] [IsManifold IY ∞ Y] [IsManifold IT ∞ T]

omit [IsManifold IP ∞ P] [IsManifold IT ∞ T] in
/-- The boundary of the chain swept by a three-chain. -/
theorem chainBoundary_sweptChain_three {k : ℝ × Y → B} (hk : ContMDiff (𝓘(ℝ, ℝ).prod IY) IB ∞ k)
    (σ : SmoothSimplex 𝓘(ℝ, ℝ) ℝ 1) (c : SmoothSimplex IY Y 3 →₀ ℤ) :
    chainBoundary 3 (sweptChain hk σ 3 c) + sweptChain hk σ 2 (chainBoundary 2 c) =
      pushChain (f := fun y => k (σ.1 (stdSimplex.vertex 1), y))
          (hk.comp (contMDiff_const.prodMk contMDiff_id)) 3 c -
        pushChain (f := fun y => k (σ.1 (stdSimplex.vertex 0), y))
          (hk.comp (contMDiff_const.prodMk contMDiff_id)) 3 c := by
  show chainBoundary 3 (pushChain hk 4 (crossOne 3 (Finsupp.single σ 1) c)) +
    pushChain hk 3 (crossOne 2 (Finsupp.single σ 1) (chainBoundary 2 c)) = _
  rw [chainBoundary_pushChain hk, ← map_add, chainBoundary_crossOne_three, map_sub,
    pushChain_pushChain, pushChain_pushChain]

omit [IsManifold IP ∞ P] [IsManifold IT ∞ T] in
/-- The boundary of the chain swept by a two-chain. -/
theorem chainBoundary_sweptChain_two {k : ℝ × Y → B} (hk : ContMDiff (𝓘(ℝ, ℝ).prod IY) IB ∞ k)
    (σ : SmoothSimplex 𝓘(ℝ, ℝ) ℝ 1) (c : SmoothSimplex IY Y 2 →₀ ℤ) :
    chainBoundary 2 (sweptChain hk σ 2 c) + sweptChain hk σ 1 (chainBoundary 1 c) =
      pushChain (f := fun y => k (σ.1 (stdSimplex.vertex 1), y))
          (hk.comp (contMDiff_const.prodMk contMDiff_id)) 2 c -
        pushChain (f := fun y => k (σ.1 (stdSimplex.vertex 0), y))
          (hk.comp (contMDiff_const.prodMk contMDiff_id)) 2 c := by
  show chainBoundary 2 (pushChain hk 3 (crossOne 2 (Finsupp.single σ 1) c)) +
    pushChain hk 2 (crossOne 1 (Finsupp.single σ 1) (chainBoundary 1 c)) = _
  rw [chainBoundary_pushChain hk, ← map_add, chainBoundary_crossOne_two, map_sub,
    pushChain_pushChain, pushChain_pushChain]

variable {Ω : (b : B) → TangentSpace IB b [⋀^Fin 4]→L[ℝ] ℝ}
  {η : (p : P) → TangentSpace IP p [⋀^Fin 3]→L[ℝ] ℝ}
  {h : (SmoothSimplex IB B 3 →₀ ℤ) →+ AddCircle (1 : ℝ)}
  {β : (SmoothSimplex IP P 2 →₀ ℤ) →+ AddCircle (1 : ℝ)}
  {π : P → B} {hπ : ContMDiff IP IB ∞ π}
  (hh : ∀ C : SmoothSimplex IB B 4 →₀ ℤ,
    h (chainBoundary 3 C) = (chainIntegral IB Ω C : AddCircle (1 : ℝ)))
  (hβ : ∀ c : SmoothSimplex IP P 3 →₀ ℤ, β (chainBoundary 2 c) =
    h (pushChain hπ 3 c) - (chainIntegral IP η c : AddCircle (1 : ℝ)))
  {J : T → Y} (hJ : ContMDiff IT IY ∞ J)
include hh hβ

/-- **The homotopy formula**: the values of the ends of a homotopy on a pair `(C, c)` differ by
the values of the chains swept by `(∂C + J c, ∂c)` and the integrals over those swept by `C` and
`c`. -/
theorem cochain_pair_sweep {G : ℝ × Y → B} (hG : ContMDiff (𝓘(ℝ, ℝ).prod IY) IB ∞ G)
    {R : ℝ × T → P} (hR : ContMDiff (𝓘(ℝ, ℝ).prod IT) IP ∞ R)
    (hGR : ∀ p : ℝ × T, G (p.1, J p.2) = π (R p)) (σ : SmoothSimplex 𝓘(ℝ, ℝ) ℝ 1)
    (C : SmoothSimplex IY Y 3 →₀ ℤ) (c : SmoothSimplex IT T 2 →₀ ℤ) :
    h (sweptChain hG σ 2 (chainBoundary 2 C + pushChain hJ 2 c)) +
        β (sweptChain hR σ 1 (chainBoundary 1 c)) +
      ((chainIntegral IB Ω (sweptChain hG σ 3 C) - chainIntegral IP η (sweptChain hR σ 2 c) : ℝ) :
        AddCircle (1 : ℝ)) =
    (h (pushChain (f := fun y => G (σ.1 (stdSimplex.vertex 1), y))
          (hG.comp (contMDiff_const.prodMk contMDiff_id)) 3 C) +
        β (pushChain (f := fun x => R (σ.1 (stdSimplex.vertex 1), x))
          (hR.comp (contMDiff_const.prodMk contMDiff_id)) 2 c)) -
      (h (pushChain (f := fun y => G (σ.1 (stdSimplex.vertex 0), y))
          (hG.comp (contMDiff_const.prodMk contMDiff_id)) 3 C) +
        β (pushChain (f := fun x => R (σ.1 (stdSimplex.vertex 0), x))
          (hR.comp (contMDiff_const.prodMk contMDiff_id)) 2 c)) := by
  have h3 := congrArg h (chainBoundary_sweptChain_three hG σ C)
  rw [map_add, hh, map_sub] at h3
  have h2 := congrArg β (chainBoundary_sweptChain_two hR σ c)
  rw [map_add, hβ, pushChain_sweptChain, map_sub] at h2
  rw [map_add, map_add, sweptChain_pushChain, sweptChain_congr _ (hπ.comp hR) hGR,
    AddCircle.coe_sub, add_sub_add_comm, ← h3, ← h2]
  abel

/-- **The rectangle formula**: the values of two opposite sides of a rectangle of maps over a
relative cycle `(y, z)` differ by the values of the other sides and the integrals over it. -/
theorem cochain_pair_rectangle {G : ℝ × (ℝ × Y) → B}
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod IY)) IB ∞ G) {R : ℝ × (ℝ × T) → P}
    (hR : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod IT)) IP ∞ R)
    (hGR : ∀ s t x, G (s, (t, J x)) = π (R (s, (t, x)))) (σ τ : SmoothSimplex 𝓘(ℝ, ℝ) ℝ 1)
    {y : SmoothSimplex IY Y 2 →₀ ℤ} {z : SmoothSimplex IT T 1 →₀ ℤ}
    (hy : chainBoundary 1 y = pushChain hJ 1 z) (hz : chainBoundary 0 z = 0) :
    (h (sweptChain (k := fun p => G (τ.1 (stdSimplex.vertex 1), p))
          (hG.comp (contMDiff_const.prodMk contMDiff_id)) σ 2 y) +
        β (sweptChain (k := fun p => R (τ.1 (stdSimplex.vertex 1), p))
          (hR.comp (contMDiff_const.prodMk contMDiff_id)) σ 1 z)) -
      (h (sweptChain (k := fun p => G (τ.1 (stdSimplex.vertex 0), p))
          (hG.comp (contMDiff_const.prodMk contMDiff_id)) σ 2 y) +
        β (sweptChain (k := fun p => R (τ.1 (stdSimplex.vertex 0), p))
          (hR.comp (contMDiff_const.prodMk contMDiff_id)) σ 1 z)) =
    (h (sweptChain (k := fun p : ℝ × Y => G (p.1, (σ.1 (stdSimplex.vertex 1), p.2)))
          (hG.comp (contMDiff_fst.prodMk (contMDiff_const.prodMk contMDiff_snd))) τ 2 y) +
        β (sweptChain (k := fun p : ℝ × T => R (p.1, (σ.1 (stdSimplex.vertex 1), p.2)))
          (hR.comp (contMDiff_fst.prodMk (contMDiff_const.prodMk contMDiff_snd))) τ 1 z)) -
      (h (sweptChain (k := fun p : ℝ × Y => G (p.1, (σ.1 (stdSimplex.vertex 0), p.2)))
          (hG.comp (contMDiff_fst.prodMk (contMDiff_const.prodMk contMDiff_snd))) τ 2 y) +
        β (sweptChain (k := fun p : ℝ × T => R (p.1, (σ.1 (stdSimplex.vertex 0), p.2)))
          (hR.comp (contMDiff_fst.prodMk (contMDiff_const.prodMk contMDiff_snd))) τ 1 z)) +
      ((chainIntegral IB Ω (sweptChain hG τ 3 (crossOne 2 (Finsupp.single σ 1) y)) -
        chainIntegral IP η (sweptChain hR τ 2 (crossOne 1 (Finsupp.single σ 1) z)) : ℝ) :
          AddCircle (1 : ℝ)) := by
  have e := cochain_pair_sweep hh hβ ((contMDiff_id (I := 𝓘(ℝ, ℝ))).prodMap hJ) hG hR
    (fun p => hGR p.1 p.2.1 p.2.2) τ (crossOne 2 (Finsupp.single σ 1) y)
    (crossOne 1 (Finsupp.single σ 1) z)
  have hid : pushChain (f := id) (I := 𝓘(ℝ, ℝ)) (J := 𝓘(ℝ, ℝ)) contMDiff_id 1
      (Finsupp.single σ (1 : ℤ)) = Finsupp.single σ 1 :=
    pushChain_eq_self contMDiff_id (fun _ => rfl) 1 _
  have hC := chainBoundary_crossOne_two (I := 𝓘(ℝ, ℝ)) (J := IY) σ y
  rw [hy, ← hid, crossOne_pushChain, hid] at hC
  have hc := chainBoundary_crossOne_one (I := 𝓘(ℝ, ℝ)) (J := IT) σ z
  rw [hz, map_zero, add_zero] at hc
  rw [hC, hc] at e
  simp only [map_sub, sweptChain_pushChain] at e
  exact e.symm.trans (congrArg (· + _) (add_sub_add_comm _ _ _ _).symm)

end FurtherTheory
