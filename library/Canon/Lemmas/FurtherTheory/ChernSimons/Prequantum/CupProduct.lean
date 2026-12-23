/-
The two-form of the space of connections on closed variations as a cup product of periods.
-/
import Canon.Lemmas.ChernSimons.SurfaceCycles
import Canon.Lemmas.FurtherTheory.ChernSimons.Prequantum.Periods
import Canon.Lemmas.Gauge.PeriodCup
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# The two-form on closed variations is the cup product of the periods

At a flat connection two closed variations have periods along all paths, and over a smooth
fundamental cycle the two-form `2 ∫ ⟨a ∧ b⟩` is twice the cup product of the periods on the edges
`01` and `12` of the simplices.

## Main results

* `ChernSimons.SurfaceBundle.isPeriodPairing`: the periods of two variations pair to the two-form
  `⟨a ∧ b⟩`.
* `ChernSimons.IsAtiyahBottForm.eq_two_mul_periodCup`: the cup product formula.
* `ChernSimons.IsAtiyahBottForm.eq_two_mul_vertexCup`: the same on the singular chain.
-/

open Bundle MulOpposite Set
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]

variable (I G) in
/-- The adjoint action on the vector space of the Lie algebra, as a homomorphism. -/
def adjointHom : G →* E →L[ℝ] E where
  toFun g := SurfaceBundle.adE I g
  map_one' := ContinuousLinearMap.ext SurfaceBundle.adjoint_one_apply
  map_mul' g g' := ContinuousLinearMap.ext (SurfaceBundle.adjoint_mul_apply g g')

/-- An invariant form of degree two as a continuous bilinear form on the vector space of the Lie
algebra. -/
def pairingCLM (pol : LieGroup.invariantForms I G 2) : E →L[ℝ] E →L[ℝ] ℝ :=
  LinearMap.toContinuousBilinearMap
    (LinearMap.mk₂ ℝ
      (fun x y : E => pol.1 ![(x : GroupLieAlgebra I G), (y : GroupLieAlgebra I G)])
      (fun x x' y => pol.1.cons_add ![(y : GroupLieAlgebra I G)] x x')
      (fun c x y => pol.1.cons_smul ![(y : GroupLieAlgebra I G)] c x)
      (fun x y y' => (pol.1.curryLeft (x : GroupLieAlgebra I G)).cons_add ![] y y')
      (fun c x y => (pol.1.curryLeft (x : GroupLieAlgebra I G)).cons_smul ![] c y))

omit [IsTopologicalGroup G] in
/-- The bilinear form of an invariant form. -/
theorem pairingCLM_apply (pol : LieGroup.invariantForms I G 2) (x y : E) :
    pairingCLM pol x y = pol.1 ![(x : GroupLieAlgebra I G), (y : GroupLieAlgebra I G)] :=
  rfl

omit [IsTopologicalGroup G] in
/-- The bilinear form is invariant. -/
theorem pairingCLM_adjointHom (pol : LieGroup.invariantForms I G 2) (g : G) (x y : E) :
    pairingCLM pol (adjointHom I G g x) (adjointHom I G g y) = pairingCLM pol x y := by
  rw [pairingCLM_apply, pairingCLM_apply, ← pol.2.2 g ![x, y]]
  congr 1
  funext i
  fin_cases i <;> rfl

omit [IsTopologicalGroup G] in
/-- The bilinear form is symmetric. -/
theorem pairingCLM_symm (pol : LieGroup.invariantForms I G 2) (x y : E) :
    pairingCLM pol x y = pairingCLM pol y x := by
  rw [pairingCLM_apply, pairingCLM_apply, ← pol.2.1 (Equiv.swap 0 1) ![y, x]]
  congr 1
  funext i
  fin_cases i <;> simp <;> rfl

namespace SurfaceBundle

variable {P : SurfaceBundle I G} {A : P.Connection} {a b : P.Variation}
  {q : P.surface.carrier → P.bundle.E} {τ : PathTransport P.surface.carrier G}
  {za zb : ∀ ⦃x y : P.surface.carrier⦄, Path x y → E}

omit [IsTopologicalGroup G] in
/-- The periods of two variations pair to the form `⟨a ∧ b⟩`, given horizontal sections with
primitives near every point. -/
theorem isPeriodPairing (pol : LieGroup.invariantForms I G 2)
    {β : (x : P.surface.carrier) → TangentSpace (𝓡 2) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hβ : ∀ (p : P.bundle.E) (u v : TangentSpace P.IQ p),
      β (P.bundle.proj p) ![mfderiv P.IQ (𝓡 2) P.bundle.proj p u,
          mfderiv P.IQ (𝓡 2) P.bundle.proj p v] =
        pol.1 ![a.1 p u, b.1 p v] - pol.1 ![a.1 p v, b.1 p u])
    (hq : ∀ x, P.bundle.proj (q x) = x) (hza : P.IsPeriods A a q τ za)
    (hzb : P.IsPeriods A b q τ zb)
    (hloc : ∀ x, ∃ U s fa fb, x ∈ U ∧ P.IsHorizontalSection A U s ∧
      P.IsPrimitiveAlong a U s fa ∧ P.IsPrimitiveAlong b U s fb) :
    Manifold.IsPeriodPairing (IM := 𝓡 2) τ (adjointHom I G) (pairingCLM pol) β
      (fun {_ _} p => za p) (fun {_ _} p => zb p) where
  invariant := pairingCLM_adjointHom pol
  homotopic hp := ⟨hza.homotopic hp, hzb.homotopic hp⟩
  trans p p' := ⟨hza.trans p p', hzb.trans p p'⟩
  exists_local y := by
    obtain ⟨U, s, fa, fb, hy, hs, hfa, hfb⟩ := hloc y
    obtain ⟨g, hg⟩ := exists_coord hq hs.2.2.1
    refine ⟨U, g, fa, fb, hs.1, hy, hfa.1, hfb.1, fun p hp =>
      ⟨hza.eq_sub hs hfa g hg p hp, hzb.eq_sub hs hfb g hg p hp⟩, fun x hx u => ?_⟩
    have hsd : MDifferentiableAt (𝓡 2) P.IQ s x :=
      (hs.2.1.contMDiffAt (hs.1.mem_nhds hx)).mdifferentiableAt (by simp)
    have hev : P.bundle.proj ∘ s =ᶠ[nhds x] id := by
      filter_upwards [hs.1.mem_nhds hx] with w hw using hs.2.2.1 w hw
    have hsec : ∀ v : TangentSpace (𝓡 2) x,
        (mfderiv P.IQ (𝓡 2) P.bundle.proj (s x) (mfderiv (𝓡 2) P.IQ s x v) :
          EuclideanSpace ℝ (Fin 2)) = v := fun v => by
      refine (mfderiv_comp_apply x (P.isSmooth.contMDiff_proj.mdifferentiableAt (by simp))
        hsd v).symm.trans ?_
      rw [hev.mfderiv_eq, mfderiv_id]
      rfl
    have hu : (fun i => (u i : EuclideanSpace ℝ (Fin 2))) =
        ![(mfderiv P.IQ (𝓡 2) P.bundle.proj (s x) (mfderiv (𝓡 2) P.IQ s x (u 0)) :
            EuclideanSpace ℝ (Fin 2)),
          mfderiv P.IQ (𝓡 2) P.bundle.proj (s x) (mfderiv (𝓡 2) P.IQ s x (u 1))] := by
      funext i
      fin_cases i
      · exact (hsec (u 0)).symm
      · exact (hsec (u 1)).symm
    rw [hfa.2 x hx, hfa.2 x hx, hfb.2 x hx, hfb.2 x hx]
    refine Eq.trans ?_ (hβ (s x) (mfderiv (𝓡 2) P.IQ s x (u 0)) (mfderiv (𝓡 2) P.IQ s x (u 1)))
    exact (Manifold.form_apply_congr_point β (hs.2.2.1 x hx).symm _).trans
      (congrArg (β (P.bundle.proj (s x))) hu)

end SurfaceBundle

variable {P : SurfaceBundle I G} {A : P.Connection}
  {q : P.surface.carrier → P.bundle.E} {τ : PathTransport P.surface.carrier G}

omit [IsTopologicalGroup G] in
/-- **The cup product formula**: the two-form on two variations with periods is twice the cup
product of the periods over a smooth fundamental cycle. -/
theorem IsAtiyahBottForm.eq_two_mul_periodCup {pol : LieGroup.invariantForms I G 2}
    {w : P.Variation →ₗ[ℝ] P.Variation →ₗ[ℝ] ℝ} (hw : IsAtiyahBottForm P pol (-w))
    {a b : P.Variation} {za zb : ∀ ⦃x y : P.surface.carrier⦄, Path x y → E}
    (hq : ∀ x, P.bundle.proj (q x) = x) (hza : P.IsPeriods A a q τ za)
    (hzb : P.IsPeriods A b q τ zb)
    (hloc : ∀ x, ∃ U s fa fb, x ∈ U ∧ P.IsHorizontalSection A U s ∧
      P.IsPrimitiveAlong a U s fa ∧ P.IsPrimitiveAlong b U s fb)
    (y : Manifold.SmoothFundamentalCycle P.surface.orientation 2) :
    w a b = 2 * Finsupp.linearCombination ℤ
      (Manifold.SmoothSimplex.periodCup τ (adjointHom I G) (pairingCLM pol)
        (fun {_ _} p => za p) (fun {_ _} p => zb p)) y.chain := by
  obtain ⟨β, -, hβ, hint⟩ := hw a b
  rw [show w a b = _ from neg_injective (hint y),
      (SurfaceBundle.isPeriodPairing pol hβ hq hza hzb hloc).chainIntegral_eq_cup y.chain
    y.chainBoundary_eq_zero]

omit [IsTopologicalGroup G] in
/-- The cup product formula on the underlying singular chain. -/
theorem IsAtiyahBottForm.eq_two_mul_vertexCup {pol : LieGroup.invariantForms I G 2}
    {w : P.Variation →ₗ[ℝ] P.Variation →ₗ[ℝ] ℝ} (hw : IsAtiyahBottForm P pol (-w))
    {a b : P.Variation} {za zb : ∀ ⦃x y : P.surface.carrier⦄, Path x y → E}
    (hq : ∀ x, P.bundle.proj (q x) = x) (hza : P.IsPeriods A a q τ za)
    (hzb : P.IsPeriods A b q τ zb)
    (hloc : ∀ x, ∃ U s fa fb, x ∈ U ∧ P.IsHorizontalSection A U s ∧
      P.IsPrimitiveAlong a U s fa ∧ P.IsPrimitiveAlong b U s fb)
    (y : Manifold.SmoothFundamentalCycle P.surface.orientation 2) :
    w a b = 2 * Finsupp.linearCombination ℤ
      (fun s => pairingCLM pol (za (SingularSimplex.vertexPath s 0 1))
        (adjointHom I G (τ.edgeValue s 0 1) (zb (SingularSimplex.vertexPath s 1 2))))
      (Manifold.toSingularChain 2 y.chain) := by
  rw [hw.eq_two_mul_periodCup hq hza hzb hloc y, Manifold.toSingularChain,
    Finsupp.lmapDomain_apply, Finsupp.linearCombination_mapDomain]
  congr 3
  exact funext fun σ =>
    Manifold.SmoothSimplex.periodCup_eq_vertexPath τ (adjointHom I G) (pairingCLM pol) _ _ σ

end ChernSimons
