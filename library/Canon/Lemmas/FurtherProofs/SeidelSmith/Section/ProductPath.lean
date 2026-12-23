/-
Paths of almost complex structures that are products near a submanifold.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Deformation
import Canon.Lemmas.FloerAnalysis.CONT.PathCoefficients
import Canon.Lemmas.FloerAnalysis.REG.MapChart
import Canon.Lemmas.FloerAnalysis.Stab.CayleyTransform
import Canon.Lemmas.FloerAnalysis.TR.Perturbation
import Canon.Lemmas.FurtherProofs.SeidelSmith.Section.DiscsInSubmanifold

/-!
# Product paths

On an open subset `N` of a manifold `X` let holomorphic maps `π : X → Z` and `z : X → W` be local
coordinates together.  Paths `F w` of almost complex structures of `Z`, for the points `w` of `W`,
then give a path on `X`: the product of `F (z x)` and of multiplication by `i` over `N`, and
multiplication by `i` elsewhere.  It is smooth when the structures `F (z x)` are `i` off a compact
subset of `N`.  Functions of `z` are holomorphic for it, and the section `z = 0` carries `F 0` to
it.

## Main definitions

* `SeidelSmith.IsProductRegion m d π z N`: the local coordinates.
* `SeidelSmith.productPath π z N F`: the path.

## Main results

* `SeidelSmith.IsProductRegion.isAlmostComplexPath_productPath`: smoothness.
* `SeidelSmith.IsProductRegion.isHolomorphicForOn_productPath`: functions of `z`.
* `SeidelSmith.IsProductRegion.intertwinesPaths_productPath`: the section `z = 0`.
-/

open Set Metric HeegaardFloer HeegaardFloer.PathCoefficients EmbeddedKahler Manifold Filter
open FloerAnalysis FloerAnalysis.Scaling
open scoped ContDiff Topology

noncomputable section

namespace SeidelSmith

variable {m d : ℕ} {Z X : Type*} [TopologicalSpace Z] [ChartedSpace (Fin m → ℂ) Z]
  [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] {W : Type*} [NormedAddCommGroup W]
  [NormedSpace ℂ W] {π : X → Z} {z : X → W} {N : Set X}

/-- The derivative at `x` of the pair of maps `π` and `z`. -/
def pairDeriv (π : X → Z) (z : X → W) (x : X) : (Fin d → ℂ) →L[ℝ] (Fin m → ℂ) × W :=
  (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin m → ℂ) π x : (Fin d → ℂ) →L[ℝ] Fin m → ℂ).prod
    (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, W) z x : (Fin d → ℂ) →L[ℝ] W)

variable (m d) in
/-- On the open set `N` the maps `π` and `z` are smooth and holomorphic, and together they are local
coordinates. -/
structure IsProductRegion (π : X → Z) (z : X → W) (N : Set X) : Prop where
  isOpen : IsOpen N
  contMDiffOn_fst : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin m → ℂ) ∞ π N
  contMDiffOn_snd : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, W) ∞ z N
  isInvertible : ∀ x ∈ N, (pairDeriv π z x : (Fin d → ℂ) →L[ℝ] (Fin m → ℂ) × W).IsInvertible
  pairDeriv_I_smul : ∀ x ∈ N, ∀ v : Fin d → ℂ,
    (pairDeriv π z x (Complex.I • v) : (Fin m → ℂ) × W) = Complex.I • pairDeriv π z x v

/-- The endomorphism `A ⊕ i`, carried to the space of the isomorphism `T`. -/
def sumConj {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
    [NormedSpace ℝ E'] (T : E →L[ℝ] E' × W) (A : E' →L[ℝ] E') : E →L[ℝ] E :=
  T.inverse.comp ((A.prodMap (mulI W)).comp T)

section Algebra

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {T : E →L[ℝ] E' × W} {A : E' →L[ℝ] E'}

theorem apply_sumConj (hT : T.IsInvertible) (v : E) :
    T (sumConj T A v) = (A (T v).1, Complex.I • (T v).2) :=
  hT.self_apply_inverse _

theorem eq_sumConj (hT : T.IsInvertible) {B : E →L[ℝ] E}
    (h : ∀ v, T (B v) = (A (T v).1, Complex.I • (T v).2)) : B = sumConj T A :=
  ContinuousLinearMap.ext fun v => hT.injective ((h v).trans (apply_sumConj hT v).symm)

theorem sumConj_mul_self (hT : T.IsInvertible) (hA : A * A = -1) :
    sumConj T A * sumConj T A = -1 := by
  refine ContinuousLinearMap.ext fun v => hT.injective ?_
  have h : A (A (T v).1) = -(T v).1 := ContinuousLinearMap.ext_iff.1 hA _
  show T (sumConj T A (sumConj T A v)) = T (-v)
  rw [apply_sumConj hT, apply_sumConj hT, h, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg]
  rfl

/-- The sum is smooth in both arguments. -/
theorem contDiffAt_sumConj [CompleteSpace E] (hT : T.IsInvertible) :
    ContDiffAt ℝ ∞ (fun p : (E →L[ℝ] E' × W) × (E' →L[ℝ] E') => sumConj p.1 p.2) (T, A) := by
  have h1 : ContDiffAt ℝ ∞ (fun p : (E →L[ℝ] E' × W) × (E' →L[ℝ] E') => p.1.inverse) (T, A) :=
    ContDiffAt.comp (g := ContinuousLinearMap.inverse) (T, A) hT.contDiffAt_map_inverse
      contDiffAt_fst
  have h2 : ContDiff ℝ ∞ (fun p : (E →L[ℝ] E' × W) × (E' →L[ℝ] E') => p.2.prodMap (mulI W)) :=
    (ContinuousLinearMap.prodMapL ℝ E' E' W W).contDiff.comp (contDiff_snd.prodMk contDiff_const)
  exact h1.clm_comp (h2.contDiffAt.clm_comp contDiffAt_fst)

end Algebra

open Classical in
/-- In the local coordinates `π`, `z` over `N` the product of the structures `F (z x)` of `Z` and of
multiplication by `i`; multiplication by `i` elsewhere. -/
def productPath (π : X → Z) (z : X → W) (N : Set X) (F : W → EndomorphismPath 𝓘(ℝ, Fin m → ℂ) Z) :
    EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X := fun s x =>
  if x ∈ N then sumConj (pairDeriv π z x) (endAt (F (z x)) s (π x)) else complexStructure X x

theorem endAt_productPath {F : W → EndomorphismPath 𝓘(ℝ, Fin m → ℂ) Z} {x : X} (hx : x ∈ N)
    (s : ℝ) :
    (endAt (productPath π z N F) s x : (Fin d → ℂ) →L[ℝ] Fin d → ℂ) =
      sumConj (pairDeriv π z x) (endAt (F (z x)) s (π x)) :=
  if_pos hx

variable (m d) in
/-- The pair of maps in the charts at `x₀` and `ζ₀`. -/
def pairInChart (π : X → Z) (z : X → W) (x₀ : X) (ζ₀ : Z) (y : Fin d → ℂ) : (Fin m → ℂ) × W :=
  (extChartAt 𝓘(ℝ, Fin m → ℂ) ζ₀ (π ((extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm y)),
    z ((extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm y))

variable [IsManifold 𝓘(ℝ, Fin m → ℂ) ∞ Z] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

namespace IsProductRegion

variable (h : IsProductRegion m d π z N) {x₀ : X} {ζ₀ : Z} {y : Fin d → ℂ}
    (hy : y ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target)
    (hN : (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm y ∈ N)
    (hζ : π ((extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm y) ∈ (chartAt (Fin m → ℂ) ζ₀).source)

include h hy hN hζ

/-- In charts the pair of maps is smooth. -/
theorem contDiffAt_pairInChart : ContDiffAt ℝ ∞ (pairInChart m d π z x₀ ζ₀) y := by
  have h0 : ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞
      (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm y :=
    (contMDiffOn_extChartAt_symm x₀).contMDiffAt ((isOpen_extChartAt_target x₀).mem_nhds hy)
  have h1 := ((h.contMDiffOn_fst.contMDiffAt (h.isOpen.mem_nhds hN)).comp y h0)
  have h2 := ((h.contMDiffOn_snd.contMDiffAt (h.isOpen.mem_nhds hN)).comp y h0)
  have h3 : ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin m → ℂ) ∞
      (fun y => extChartAt 𝓘(ℝ, Fin m → ℂ) ζ₀ (π ((extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm y))) y :=
    (contMDiffAt_extChartAt' hζ).comp y h1
  exact h3.contDiffAt.prodMk h2.contDiffAt

/-- The derivative in charts of the pair of maps. -/
theorem fderiv_pairInChart (v : Fin d → ℂ) : fderiv ℝ (pairInChart m d π z x₀ ζ₀) y v =
    (mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin m → ℂ) (extChartAt 𝓘(ℝ, Fin m → ℂ) ζ₀)
        (π ((extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm y))
        (pairDeriv π z ((extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm y)
          (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm y v)).1,
      (pairDeriv π z ((extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm y)
          (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm y v) :
            (Fin m → ℂ) × W).2) := by
  have h0 : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
      (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm y :=
    ((contMDiffOn_extChartAt_symm (n := ∞) x₀).contMDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds hy)).mdifferentiableAt (by simp)
  have h1 := (h.contMDiffOn_fst.contMDiffAt (h.isOpen.mem_nhds hN)).mdifferentiableAt (by simp)
  have h2 := (h.contMDiffOn_snd.contMDiffAt (h.isOpen.mem_nhds hN)).mdifferentiableAt (by simp)
  have h3 : MDifferentiableAt 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin m → ℂ) (extChartAt 𝓘(ℝ, Fin m → ℂ) ζ₀)
    (π ((extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm y)) := mdifferentiableAt_extChartAt hζ
  have h4 := (h3.hasMFDerivAt.comp y (h1.hasMFDerivAt.comp y h0.hasMFDerivAt)).hasFDerivAt
  have h5 := (h2.hasMFDerivAt.comp y h0.hasMFDerivAt).hasFDerivAt
  exact congrArg (fun L : (Fin d → ℂ) →L[ℝ] (Fin m → ℂ) × W => L v) (h4.prodMk h5).fderiv

/-- The derivative in charts of the pair of maps is invertible. -/
theorem isInvertible_fderiv_pairInChart :
    (fderiv ℝ (pairInChart m d π z x₀ ζ₀) y).IsInvertible := by
  have hx : (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm y ∈ (chartAt (Fin d → ℂ) x₀).source := by
    rw [← extChartAt_source 𝓘(ℝ, Fin d → ℂ)]
    exact (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).map_target hy
  have hφ := (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).right_inv hy
  have h1 := mfderiv_extChartAt_comp_symm hx
  have h2 := mfderiv_extChartAt_symm_comp hx
  rw [hφ] at h1 h2
  have h3 := mfderiv_extChartAt_comp_symm hζ
  have h4 := mfderiv_extChartAt_symm_comp hζ
  have key : ∀ (T : (Fin d → ℂ) →L[ℝ] (Fin m → ℂ) × W) (D D' : (Fin d → ℂ) →L[ℝ] Fin d → ℂ)
      (P P' : (Fin m → ℂ) →L[ℝ] Fin m → ℂ) (L : (Fin d → ℂ) →L[ℝ] (Fin m → ℂ) × W),
      T.IsInvertible → D.comp D' = ContinuousLinearMap.id ℝ _ →
      D'.comp D = ContinuousLinearMap.id ℝ _ → P.comp P' = ContinuousLinearMap.id ℝ _ →
      P'.comp P = ContinuousLinearMap.id ℝ _ → (∀ v, L v = (P (T (D' v)).1, (T (D' v)).2)) →
      L.IsInvertible := by
    intro T D D' P P' L hT h1 h2 h3 h4 hL
    have hP : (P.prodMap (ContinuousLinearMap.id ℝ W)).IsInvertible :=
      .of_inverse (g := P'.prodMap (ContinuousLinearMap.id ℝ W))
        (ContinuousLinearMap.ext fun v => Prod.ext (ContinuousLinearMap.ext_iff.1 h3 v.1) rfl)
        (ContinuousLinearMap.ext fun v => Prod.ext (ContinuousLinearMap.ext_iff.1 h4 v.1) rfl)
    have hD : D'.IsInvertible := .of_inverse h2 h1
    convert hP.comp (hT.comp hD)
    exact ContinuousLinearMap.ext hL
  exact key _ _ _ _ _ _ (h.isInvertible _ hN) h1 h2 h3 h4 (h.fderiv_pairInChart hy hN hζ)

/-- The coefficients of the product path. -/
theorem coefficients_productPath {F : W → EndomorphismPath 𝓘(ℝ, Fin m → ℂ) Z} (s : ℝ) :
    coefficients (productPath π z N F) x₀ (s, y) =
      sumConj (fderiv ℝ (pairInChart m d π z x₀ ζ₀) y)
        (coefficients (F (pairInChart m d π z x₀ ζ₀ y).2) ζ₀
          (s, (pairInChart m d π z x₀ ζ₀ y).1)) := by
  refine eq_sumConj (h.isInvertible_fderiv_pairInChart hy hN hζ) fun v => ?_
  set x := (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm y with hx
  have hxs : x ∈ (chartAt (Fin d → ℂ) x₀).source := by
    rw [← extChartAt_source 𝓘(ℝ, Fin d → ℂ)]
    exact (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).map_target hy
  have h2 := mfderiv_extChartAt_symm_comp hxs
  rw [(extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).right_inv hy] at h2
  have h4 := mfderiv_extChartAt_symm_comp hζ
  have hz : (extChartAt 𝓘(ℝ, Fin m → ℂ) ζ₀).symm (extChartAt 𝓘(ℝ, Fin m → ℂ) ζ₀ (π x)) = π x :=
    (extChartAt 𝓘(ℝ, Fin m → ℂ) ζ₀).left_inv (by rwa [extChartAt_source])
  set u : Fin d → ℂ := mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
    (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm y v with hu
  have hL := h.fderiv_pairInChart hy hN hζ
  have e1 : (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm y
      (coefficients (productPath π z N F) x₀ (s, y) v) : Fin d → ℂ) =
        sumConj (pairDeriv π z x) (endAt (F (z x)) s (π x)) u := by
    rw [← endAt_productPath hN]
    exact ContinuousLinearMap.ext_iff.1 h2 (endAt (productPath π z N F) s x u)
  rw [hL, e1]
  have e3 := apply_sumConj (A := endAt (F (z x)) s (π x)) (h.isInvertible x hN) u
  rw [← hx, e3, hL]
  exact Prod.ext (MapChart.coefficients_apply_mfderiv (F (z x)) ζ₀ s (by rwa [extChartAt_source])
    _) rfl

omit hy hN hζ

omit [IsManifold 𝓘(ℝ, Fin m → ℂ) ∞ Z] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- Where the structures of `Z` are multiplication by `i`, so is the product path. -/
theorem endAt_productPath_of_eq {F : W → EndomorphismPath 𝓘(ℝ, Fin m → ℂ) Z} {x : X} {s : ℝ}
    (hi : x ∈ N → endAt (F (z x)) s (π x) = mulI (Fin m → ℂ)) :
    (endAt (productPath π z N F) s x : (Fin d → ℂ) →L[ℝ] Fin d → ℂ) = mulI (Fin d → ℂ) := by
  by_cases hx : x ∈ N
  · rw [endAt_productPath hx, hi hx]
    exact (eq_sumConj (h.isInvertible x hx) fun v => h.pairDeriv_I_smul x hx v).symm
  · exact if_neg hx

/-- **The product path is a smooth path of almost complex structures.** -/
theorem isAlmostComplexPath_productPath [T2Space X]
    (hX : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (complexStructurePath X))
    {F : W → EndomorphismPath 𝓘(ℝ, Fin m → ℂ) Z}
    (hsq : ∀ w, ∀ s ∈ Icc (0 : ℝ) 1, ∀ ζ, endAt (F w) s ζ * endAt (F w) s ζ = -1)
    (hF : ∀ ζ₀ : Z, ContDiffOn ℝ ∞ (fun b : W × (ℝ × (Fin m → ℂ)) => coefficients (F b.1) ζ₀ b.2)
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin m → ℂ) ζ₀).target)))
    {K : Set X} (hK : IsCompact K) (hKN : K ⊆ N)
    (hi : ∀ x ∈ N, x ∉ K → ∀ s ∈ Icc (0 : ℝ) 1, endAt (F (z x)) s (π x) = mulI (Fin m → ℂ)) :
    IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (productPath π z N F) := by
  refine isAlmostComplexPath_of_contDiffOn_coefficients (fun s hs x v => ?_) fun x₀ => ?_
  · show (endAt (productPath π z N F) s x (endAt (productPath π z N F) s x v) : Fin d → ℂ) = -v
    by_cases hx : x ∈ N
    · have hT := h.isInvertible x hx
      rw [endAt_productPath hx]
      exact ContinuousLinearMap.ext_iff.1 (sumConj_mul_self hT (hsq (z x) s hs (π x))) v
    · rw [h.endAt_productPath_of_eq fun hx' => absurd hx' hx]
      exact ContinuousLinearMap.ext_iff.1 (mulI_mul_mulI (E := Fin d → ℂ)) v
  · rintro ⟨s, y⟩ ⟨hs, hy⟩
    have hy0 : y ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target := hy
    set x := (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm y with hxdef
    have hc : ContinuousAt (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm y :=
      (continuousOn_extChartAt_symm x₀).continuousAt ((isOpen_extChartAt_target x₀).mem_nhds hy0)
    by_cases hx : x ∈ N
    · set Ψ := pairInChart m d π z x₀ (π x) with hΨ
      have hζ : π x ∈ (chartAt (Fin m → ℂ) (π x)).source := mem_chart_source _ _
      have hΨs : ContDiffAt ℝ ∞ Ψ y := h.contDiffAt_pairInChart hy0 hx hζ
      have hev : ∀ᶠ y' in 𝓝 y, y' ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target ∧
          (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm y' ∈ N ∧
          π ((extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm y') ∈ (chartAt (Fin m → ℂ) (π x)).source := by
        have h2 : ContinuousAt π x :=
          (h.contMDiffOn_fst.contMDiffAt (h.isOpen.mem_nhds hx)).continuousAt
        filter_upwards [(isOpen_extChartAt_target x₀).mem_nhds hy0,
          hc.preimage_mem_nhds (h.isOpen.mem_nhds hx), (h2.comp_of_eq hc rfl).preimage_mem_nhds
            ((chartAt _ _).open_source.mem_nhds hζ)] with y' h1 h2 h3 using ⟨h1, h2, h3⟩
      have hG : ContDiffWithinAt ℝ ∞ (fun p : ℝ × (Fin d → ℂ) => sumConj (fderiv ℝ Ψ p.2)
          (coefficients (F (Ψ p.2).2) (π x) (p.1, (Ψ p.2).1)))
          (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target) (s, y) := by
        have hΨ2 : ContDiffAt ℝ ∞ (fun p : ℝ × (Fin d → ℂ) => Ψ p.2) (s, y) :=
          hΨs.comp (s, y) contDiffAt_snd
        have hL : ContDiffAt ℝ ∞ (fun p : ℝ × (Fin d → ℂ) => fderiv ℝ Ψ p.2) (s, y) :=
          (hΨs.fderiv_right (m := ∞) (by simp)).comp (s, y) contDiffAt_snd
        have hA : ContDiffWithinAt ℝ ∞ (fun p : ℝ × (Fin d → ℂ) =>
            coefficients (F (Ψ p.2).2) (π x) (p.1, (Ψ p.2).1))
            (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target) (s, y) := by
          have hmem : ∀ y', π ((extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm y') ∈
              (chartAt (Fin m → ℂ) (π x)).source →
              (Ψ y').1 ∈ (extChartAt 𝓘(ℝ, Fin m → ℂ) (π x)).target := fun y' hy' =>
            (extChartAt 𝓘(ℝ, Fin m → ℂ) (π x)).map_source (by rwa [extChartAt_source])
          refine (hF (π x) ((Ψ y).2, (s, (Ψ y).1)) ⟨mem_univ _, hs, hmem y hζ⟩
            ).comp_of_preimage_mem_nhdsWithin (f := fun p : ℝ × (Fin d → ℂ) =>
              ((Ψ p.2).2, (p.1, (Ψ p.2).1))) (s, y) (hΨ2.snd.prodMk (contDiffAt_fst.prodMk
                hΨ2.fst)).contDiffWithinAt ?_
          filter_upwards [mem_nhdsWithin_of_mem_nhds
            (continuous_snd.continuousAt.preimage_mem_nhds hev), self_mem_nhdsWithin] with p hp hp'
          exact ⟨mem_univ _, hp'.1, hmem _ hp.2.2⟩
        exact (contDiffAt_sumConj
          (h.isInvertible_fderiv_pairInChart hy0 hx hζ)).comp_contDiffWithinAt (s, y)
          (hL.contDiffWithinAt.prodMk hA)
      refine hG.congr_of_eventuallyEq ?_ (h.coefficients_productPath hy0 hx hζ s)
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        (continuous_snd.continuousAt.preimage_mem_nhds hev)] with p hp
      exact h.coefficients_productPath hp.1 hp.2.1 hp.2.2 p.1
    · have hxK : x ∉ K := fun h' => hx (hKN h')
      have h1 := (isAlmostComplexPath_iff_contDiffOn_coefficients.1 hX).2 x₀ (s, y) ⟨hs, hy⟩
      refine h1.congr_of_eventuallyEq_of_mem ?_ ⟨hs, hy⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds (continuous_snd.continuousAt.preimage_mem_nhds
        (hc.preimage_mem_nhds (hK.isClosed.isOpen_compl.mem_nhds hxK))), self_mem_nhdsWithin]
        with p hp hp'
      have h2 : ∀ x' ∉ K, (endAt (productPath π z N F) p.1 x' : (Fin d → ℂ) →L[ℝ] Fin d → ℂ) =
          endAt (complexStructurePath X) p.1 x' := fun x' hx' =>
        h.endAt_productPath_of_eq fun hN' => hi x' hN' hx' p.1 hp'.1
      obtain ⟨u, hu⟩ := exists_units_coefficients_eq (X := X) x₀ (y := p.2) hp'.2
      exact (hu _ _).trans ((congrArg (fun A : (Fin d → ℂ) →L[ℝ] Fin d → ℂ => ↑u * A * ↑u⁻¹)
        (h2 _ hp)).trans (hu _ _).symm)

omit [IsManifold 𝓘(ℝ, Fin m → ℂ) ∞ Z] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- A holomorphic function that depends on `z` alone to first order is holomorphic for the product
path. -/
theorem isHolomorphicForOn_productPath {F : W → EndomorphismPath 𝓘(ℝ, Fin m → ℂ) Z} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] {f : X → V} {S : Set X}
    (hf : ∀ p ∈ S, ∃ D : (Fin d → ℂ) →L[ℝ] V, HasMFDerivAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, V) f p D ∧
      (∀ v, D (Complex.I • v) = Complex.I • D v) ∧
      (p ∈ N → ∀ v, (pairDeriv π z p v : (Fin m → ℂ) × W).2 = 0 → D v = 0)) :
    IsHolomorphicForOn (productPath π z N F : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) f S := by
  intro p hp
  obtain ⟨D, hD, hI, h0⟩ := hf p hp
  refine ⟨D, hD, fun s _ v => ?_⟩
  show D (endAt (productPath π z N F) s p v) = _
  by_cases hpN : p ∈ N
  · have h1 := apply_sumConj (A := endAt (F (z p)) s (π p)) (h.isInvertible p hpN) v
    have h2 := h0 hpN (endAt (productPath π z N F) s p v - Complex.I • v) (by
      rw [endAt_productPath hpN, map_sub, h1, h.pairDeriv_I_smul p hpN]
      exact sub_self _)
    rw [map_sub, hI, sub_eq_zero] at h2
    exact h2
  · rw [h.endAt_productPath_of_eq fun hx => absurd hx hpN]
    exact hI v

omit [IsManifold 𝓘(ℝ, Fin m → ℂ) ∞ Z] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The zero section carries the structures `F 0` to the product path. -/
theorem intertwinesPaths_productPath {F : W → EndomorphismPath 𝓘(ℝ, Fin m → ℂ) Z} {j : Z → X}
    (hj : MDifferentiable 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin d → ℂ) j)
    (hI : IntertwinesPaths j (complexStructurePath (d := m) Z) (complexStructurePath (d := d) X))
    (hjN : ∀ ζ, j ζ ∈ N → π (j ζ) = ζ ∧ z (j ζ) = 0)
    (hi : ∀ ζ, j ζ ∉ N → ∀ s ∈ Icc (0 : ℝ) 1, endAt (F 0) s ζ = mulI (Fin m → ℂ)) :
    IntertwinesPaths j (F 0) (productPath π z N F : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) := by
  intro s hs ζ (v : Fin m → ℂ)
  set D : (Fin m → ℂ) →L[ℝ] Fin d → ℂ := mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin d → ℂ) j ζ
  by_cases hζ : j ζ ∈ N
  · have hT := h.isInvertible _ hζ
    have hz := hjN ζ hζ
    have hev : ∀ᶠ ζ' in 𝓝 ζ, j ζ' ∈ N :=
      (hj ζ).continuousAt.preimage_mem_nhds (h.isOpen.mem_nhds hζ)
    have hT0 : ∀ a : Fin m → ℂ, pairDeriv π z (j ζ) (D a) = (a, (0 : W)) := by
      have h1 := (h.contMDiffOn_fst.contMDiffAt (h.isOpen.mem_nhds hζ)).mdifferentiableAt (by simp)
      have h2 := (h.contMDiffOn_snd.contMDiffAt (h.isOpen.mem_nhds hζ)).mdifferentiableAt (by simp)
      have e1 := hasMFDerivAt_unique ((h1.hasMFDerivAt.comp ζ (hj ζ).hasMFDerivAt
        ).congr_of_eventuallyEq (f₁ := id) (hev.mono fun ζ' hζ' => (hjN ζ' hζ').1.symm))
        (hasMFDerivAt_id ζ)
      have e2 := hasMFDerivAt_unique ((h2.hasMFDerivAt.comp ζ (hj ζ).hasMFDerivAt
        ).congr_of_eventuallyEq (f₁ := fun _ => 0) (hev.mono fun ζ' hζ' => (hjN ζ' hζ').2.symm))
        (hasMFDerivAt_const 0 ζ)
      exact fun a =>
        Prod.ext (ContinuousLinearMap.ext_iff.1 e1 a) (ContinuousLinearMap.ext_iff.1 e2 a)
    refine hT.injective ((hT0 _).trans ?_)
    have h1 : (endAt (productPath π z N F) s (j ζ) : (Fin d → ℂ) →L[ℝ] Fin d → ℂ) =
        sumConj (pairDeriv π z (j ζ)) (endAt (F 0) s ζ) := by
      rw [endAt_productPath hζ, hz.1, hz.2]
    have h2 := apply_sumConj (A := endAt (F 0) s ζ) hT (D v)
    rw [hT0, ← h1, smul_zero] at h2
    exact h2.symm
  · have h1 := h.endAt_productPath_of_eq (F := F) (s := s) fun hx => absurd hx hζ
    have h2 : F 0 s ζ v = complexStructurePath Z s ζ v :=
      ContinuousLinearMap.ext_iff.1 (hi ζ hζ s hs) v
    rw [h2, hI s hs ζ v]
    exact (ContinuousLinearMap.ext_iff.1 h1 _).symm

end IsProductRegion

end SeidelSmith
