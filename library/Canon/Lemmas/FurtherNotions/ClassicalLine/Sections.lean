/-
The Hermitian line of a connection with simply connected group as a line of functions of sections.
-/
import Canon.Lemmas.FurtherNotions.ChernSimonsLine.Comparison
import Canon.FurtherNotions.ClassicalLine

/-!
# The Hermitian line and the sections of the bundle

Freed defines the Chern–Simons line of a connection on a bundle with compact simply connected group
through the sections of the bundle. This file proves that the Hermitian line of the universal data
is the same line.

## Main result

* `FurtherNotions.ClassicalLine.exists_hermitianLine_sections`: the elements of the Hermitian line are
  the functions of the sections that change by the cocycle of the surface.
-/

open Bundle MulOpposite Manifold LieGroup ChernSimons FurtherTheory.WessZuminoWitten
open FurtherNotions.ChernSimonsLine
open scoped Manifold ContDiff ComplexConjugate

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.ClassicalLine

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [SimplyConnectedSpace G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4}

/-- **The line of a simply connected group.** For a compact simply connected group the Hermitian
line of a connection `η` on a bundle `Q` over a closed oriented surface is Freed's line: its
elements are the functions `f` of the smooth sections `q` of `Q` with
`f(q · g) = c_Y(q^*η, g) f(q)`, where
`c_Y(a, g) = exp (2πi (∫_Y ⟨Ad_{g⁻¹} a ∧ g⁻¹dg⟩ + ∫_c -⅙ ⟨θ ∧ [θ ∧ θ]⟩))` for every three-chain `c`
of the group with the boundary `g_* Y`, and the inner product is that of the values at any `q`. -/
theorem exists_hermitianLine_sections (D : UniversalData I G ξ lam) {Q : SurfaceBundle I G}
    (η : Q.Connection) :
    ∃ Φ : hermitianLine D (Q.field η) →ₗ[ℂ]
        {q : C^∞⟮𝓡 2, Q.surface.carrier; Q.IQ, Q.bundle.E⟯ // ∀ x, Q.bundle.proj (q x) = x} → ℂ,
      Function.Injective Φ ∧ (∀ v w q, inner ℂ v w = conj (Φ v q) * Φ w q) ∧
      ∀ f, f ∈ Set.range Φ ↔ ∀ q q' (g : C^∞⟮𝓡 2, Q.surface.carrier; I, G⟯),
        (∀ x, q'.1 x = op (g x) • q.1 x) →
          ∀ (y : SmoothFundamentalCycle Q.surface.orientation 2) (c : SmoothSimplex I G 3 →₀ ℤ),
            chainBoundary 2 c = pushChain g.contMDiff 2 y.chain →
              f q' = phase (integral (𝓡 2) Q.surface.orientation (wedgeOne (𝓡 2) D.form.trCLM
                (oneForm fun x =>
                  adjoint I G (g x)⁻¹ ∘L η.1 (q.1 x) ∘L mfderiv (𝓡 2) Q.IQ q.1 x)
                (pullback (𝓡 2) I g (leftMaurerCartan I))) + chainIntegral I (form D.form) c) *
                  f q := by
  let s (q : {q : C^∞⟮𝓡 2, Q.surface.carrier; Q.IQ, Q.bundle.E⟯ // ∀ x, Q.bundle.proj (q x) = x}) :
      SmoothSection Q := ⟨q.1, q.1.contMDiff, q.2⟩
  let e : hermitianLine D (Q.field η) ≃ₗ[ℂ] sectionLine D.form η := lineEquiv D η
  have he : ∀ v w, inner ℂ v w = inner ℂ (e v) (e w) := fun v w => by
    obtain ⟨F, y, h⟩ := exists_inner_line_eq D η
    exact (lineInner_eq D (Q.field η) v w F y).trans
      ((h v w).symm.trans (inner_lineEquiv v w).symm)
  have hc : ∀ {q q'} {g : C^∞⟮𝓡 2, Q.surface.carrier; I, G⟯} (_ : ∀ x, q'.1 x = op (g x) • q.1 x)
      {y : SmoothFundamentalCycle Q.surface.orientation 2} {c : SmoothSimplex I G 3 →₀ ℤ},
      chainBoundary 2 c = pushChain g.contMDiff 2 y.chain →
        phase (integral (𝓡 2) Q.surface.orientation (wedgeOne (𝓡 2) D.form.trCLM
          (oneForm fun x => adjoint I G (g x)⁻¹ ∘L η.1 (q.1 x) ∘L mfderiv (𝓡 2) Q.IQ q.1 x)
          (pullback (𝓡 2) I g (leftMaurerCartan I))) + chainIntegral I (form D.form) c) =
            cocycle D.form ((s q).form η) (quotientMap (default : s q ⟶ s q')) := by
    intro q q' g hg y c h
    have hq : quotientMap (default : s q ⟶ s q') = g := ContMDiffMap.ext fun x =>
      Q.bundle.eq_of_smul_eq_smul (p := q.1 x) ((quotientMap_smul _ x).trans (hg x))
    rw [hq, cocycle, wessZumino_eq h, phase, AddCircle.coe_add]
    rfl
  let t (q : SmoothSection Q) :
      {q : C^∞⟮𝓡 2, Q.surface.carrier; Q.IQ, Q.bundle.E⟯ // ∀ x, Q.bundle.proj (q x) = x} :=
    ⟨⟨q, q.contMDiff_toFun⟩, q.proj_toFun⟩
  refine ⟨LinearMap.pi fun q => (e.trans (sectionLine.trivialization (s q)).toLinearEquiv),
    fun v w h => e.injective ((sectionLine.trivialization _).injective
      (congrFun h (t (Classical.arbitrary _)))), fun v w q =>
        (he v w).trans ((sectionLine.inner_eq _ _ (s q)).trans (mul_comm _ _)), fun f => ⟨?_, ?_⟩⟩
  · rintro ⟨v, rfl⟩ q q' g hg y c h
    rw [hc hg h]
    exact sectionLine.trivialization_eq default (e v)
  · intro h
    have hf : FiniteGauge.IsInvariantSection (sectionFunctor D.form η) (f ∘ t) := by
      refine isInvariantSection_iff.2 fun q q' ψ => ?_
      obtain rfl : ψ = default := Unique.eq_default ψ
      obtain ⟨y⟩ := SmoothFundamentalCycle.nonempty_surface Q.surface.orientation
      obtain ⟨c, hy⟩ := exists_chainBoundary_eq_pushChain (quotientMap (default : q ⟶ q')) y
      have hg := fun x => (quotientMap_smul (default : q ⟶ q') x).symm
      exact ((h (t q) (t q') _ hg y c hy).trans
        (congrArg (· * f (t q)) (hc (q := t q) (q' := t q') hg hy))).symm
    exact ⟨e.symm (sectionLine.mk _ hf), funext fun q =>
      congrArg (sectionLine.trivialization (s q)) (e.apply_symm_apply (sectionLine.mk _ hf))⟩

end FurtherNotions.ClassicalLine
