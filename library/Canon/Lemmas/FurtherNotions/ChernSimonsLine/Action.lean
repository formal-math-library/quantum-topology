/-
The classical Chern–Simons action of a connection as an invariant section.
-/
import Canon.Lemmas.ChernSimons.ClassicalAction
import Canon.Lemmas.FurtherTheory.ChernSimons.TotalSpace
import Canon.Lemmas.FurtherNotions.ChernSimonsLine.Comparison

/-!
# The classical action in the line of invariant sections

The isomorphism from the Chern–Simons line to the line of invariant sections takes the exponentiated
action of a connection on a three-manifold with boundary to the integrals of its Chern–Simons form,
and it commutes with the maps of lines of bundle maps.

## Main results

* `FurtherNotions.ChernSimonsLine.isExponentiatedAction_iff`: the exponentiated action.
* `FurtherNotions.ChernSimonsLine.lineEquiv_apply_eq_of_map`: naturality.
-/

open CategoryTheory Bundle MulOpposite Manifold LieGroup ChernSimons FurtherTheory.WessZuminoWitten
open FiniteGauge ChernSimons.UniversalData FurtherTheory
open scoped Manifold ContDiff ComplexConjugate

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.ChernSimonsLine

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} {D : UniversalData I G ξ lam}
  {Q : SurfaceBundle I G} {η : Q.Connection}
  [T2Space G] [CompactSpace G] [SimplyConnectedSpace G]

section Action

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X] {o : Orientation (𝓡∂ 3) X}
  {j : Q.surface.carrier → X} {hj : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ j}
  {EP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] {HP : Type} [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {P : PrincipalBundle.{0} G X} [ChartedSpace HP P.E]
  [IsManifold IP ∞ P.E] {hP : P.IsSmooth (𝓡∂ 3) I IP} (Θ : P.connections I IP hP)
  {ψ : Q.bundle.E → P.E} {hψ : ψ ∈ PrincipalBundle.connectionMaps Θ.1 η.1}
  {s : D.line Q.surface.orientation η.1} {p : X → P.E} (hp : ContMDiff (𝓡∂ 3) IP ∞ p)
  (hpp : ∀ x, P.proj (p x) = x) {q : SmoothSection Q} (hq : ∀ y, p (j y) = ψ (q y))
  {x : SmoothFundamentalCycle o 3} {y : SmoothFundamentalCycle Q.surface.orientation 2}
  (hx : chainBoundary 2 x.chain = pushChain hj 2 y.chain)

include hp hpp hq hx

omit [T2Space X] [CompactSpace X] in
/-- The value of the isomorphism at the restriction of a section over a three-manifold. -/
private theorem cochainPhase_mul_lineEquiv {F : P.E → D.bundle.E}
    (hF : F ∈ PrincipalBundle.connectionMaps D.connection Θ.1) {f : X → D.B}
    (hf : ContMDiff (𝓡∂ 3) D.IB ∞ f) (hfF : ∀ p, f (P.proj p) = D.bundle.proj (F p)) :
    D.cochainPhase (pushChain hf 3 x.chain) * lineEquiv D η s q =
      phase (chainIntegral (𝓡∂ 3) (pullback (𝓡∂ 3) IP p
        (P.chernSimonsForm I IP (k := 1) D.form Θ)) x.chain) *
          s.1 ⟨F ∘ ψ, PrincipalBundle.comp_mem_connectionMaps hF hψ⟩ y := by
  have hc : chainBoundary 2 (pushChain (hF.1.comp hp) 3 x.chain) =
      pushChain ((PrincipalBundle.comp_mem_connectionMaps hF hψ).1.comp q.contMDiff_toFun) 2
        y.chain := by
    rw [chainBoundary_pushChain, hx, pushChain_pushChain]
    exact pushChain_congr _ _ (fun y => congrArg F (hq y)) _ _
  have h2 : pushChain D.isSmooth.contMDiff_proj 3 (pushChain (hF.1.comp hp) 3 x.chain) =
      pushChain hf 3 x.chain := by
    rw [pushChain_pushChain]
    exact pushChain_congr _ _ (fun y => (hfF (p y)).symm.trans (congrArg f (hpp y))) _ _
  have h3 := lineEquiv_apply s q
    (F := ⟨F ∘ ψ, PrincipalBundle.comp_mem_connectionMaps hF hψ⟩) (y := y) hc
  rw [h2, chainIntegral_pushChain] at h3
  refine h3.trans (congrArg (fun μ => (phase (chainIntegral (𝓡∂ 3) μ x.chain) : ℂ) * _) ?_)
  refine PrincipalBundle.pullback_chernSimonsForm_congr D.form ⟨D.connection, D.isConnection⟩ Θ
    (hF.1.comp hp) hp fun m v => ?_
  exact (DFunLike.congr_fun (comp_mfderiv_comp (hF.1.mdifferentiable (by simp))
    (hp.mdifferentiable (by simp)) D.connection m) v).trans
      (DFunLike.congr_fun (hF.2.2 (p m)) (mfderiv (𝓡∂ 3) IP p m v))

/-- **The exponentiated action** of a connection `Θ` on a three-manifold `X` with boundary `Y` is
the invariant section with the value `exp (2πi ∫_X p^*α(Θ))` at the restriction of a section `p`: an
element of the line is the action if and only if its invariant section has this value. -/
theorem isExponentiatedAction_iff {hbd : Q.surface.orientation.IsBoundary j o}
    {hψj : ∀ q, P.proj (ψ q) = j (Q.bundle.proj q)} :
    D.IsExponentiatedAction o hj ψ Θ.1 hbd hψ hψj s ↔
      lineEquiv D η s q = phase (chainIntegral (𝓡∂ 3) (pullback (𝓡∂ 3) IP p
        (P.chernSimonsForm I IP (k := 1) D.form Θ)) x.chain) := by
  obtain ⟨F, hF⟩ := D.connectionMaps_nonempty_threeManifold (hP := hP) Θ.2
  obtain ⟨f, hf, hfF⟩ := D.exists_baseMap_threeManifold hP ⟨F, hF⟩
  have key := cochainPhase_mul_lineEquiv (hψ := hψ) (s := s) Θ hp hpp hq hx hF hf hfF
  refine ⟨fun h => ?_, fun h => D.action_eq_of_eq Θ.2 hj hbd hψ hψj hx hf hfF ?_⟩
  · rw [h ⟨F, hF⟩ ⟨_, PrincipalBundle.comp_mem_connectionMaps hF hψ⟩ x y f hf rfl hx hfF,
      mul_comm] at key
    exact mul_right_cancel₀ (norm_ne_zero_iff.1 (by rw [D.norm_cochainPhase]; exact one_ne_zero))
      key
  · rw [h, mul_comm] at key
    exact (mul_left_cancel₀ (Circle.coe_ne_zero _) key).symm

end Action

/-- Invariant sections are compared by their values at maps with equal images. -/
theorem lineEquiv_apply_eq {Q' : SurfaceBundle I G} {η' : Q'.Connection} {q : SmoothSection Q}
    {q' : SmoothSection Q'} {σ : D.line Q.surface.orientation η.1}
    {σ' : D.line Q'.surface.orientation η'.1}
    {F : PrincipalBundle.connectionMaps D.connection η.1}
    {F' : PrincipalBundle.connectionMaps D.connection η'.1}
    {y : SmoothFundamentalCycle Q.surface.orientation 2}
    {y' : SmoothFundamentalCycle Q'.surface.orientation 2}
    (hy : pushChain (F.2.1.comp q.contMDiff_toFun) 2 y.chain =
      pushChain (F'.2.1.comp q'.contMDiff_toFun) 2 y'.chain) (h : σ.1 F y = σ'.1 F' y') :
    lineEquiv D η σ q = lineEquiv D η' σ' q' :=
  (D.exists_chainBoundary_eq_two (c := pushChain (F.2.1.comp q.contMDiff_toFun) 2 y.chain) (by
    rw [chainBoundary_pushChain, y.chainBoundary_eq_zero, map_zero])).elim fun _ hc =>
      mul_left_cancel₀ (norm_ne_zero_iff.1 (by rw [D.norm_cochainPhase]; exact one_ne_zero))
        ((lineEquiv_apply σ q hc).trans ((congrArg (_ * ·) h).trans
          (lineEquiv_apply σ' q' (hc.trans hy)).symm))

/-- **The isomorphism is natural.** Let `ψ` be a bundle map over `φ` that pulls the connection back
and takes a section `q'` to `q`. If an element `σ` of the line has at `(F, φ_* y)` the value of `σ'`
at `(F ∘ ψ, y)`, their invariant sections have the same values at `q` and `q'`. -/
theorem lineEquiv_apply_eq_of_map {Q' : SurfaceBundle I G} {η' : Q'.Connection}
    {φ : Q'.surface.carrier → Q.surface.carrier} (hφ : ContMDiff (𝓡 2) (𝓡 2) ∞ φ)
    {ψ : Q'.bundle.E → Q.bundle.E} (hψ : ψ ∈ PrincipalBundle.connectionMaps η.1 η'.1)
    {q : SmoothSection Q} {q' : SmoothSection Q'} (hq : ∀ y, q (φ y) = ψ (q' y))
    {σ : D.line Q.surface.orientation η.1} {σ' : D.line Q'.surface.orientation η'.1}
    {F : PrincipalBundle.connectionMaps D.connection η.1}
    {y : SmoothFundamentalCycle Q.surface.orientation 2}
    {y' : SmoothFundamentalCycle Q'.surface.orientation 2}
    (hy : y.chain = pushChain hφ 2 y'.chain)
    (h : σ.1 F y = σ'.1 ⟨F.1 ∘ ψ, PrincipalBundle.comp_mem_connectionMaps F.2 hψ⟩ y') :
    lineEquiv D η σ q = lineEquiv D η' σ' q' :=
  lineEquiv_apply_eq (by
    rw [hy, pushChain_pushChain]
    exact pushChain_congr _ _ (fun y => congrArg F.1 (hq y)) _ _) h

end FurtherNotions.ChernSimonsLine
