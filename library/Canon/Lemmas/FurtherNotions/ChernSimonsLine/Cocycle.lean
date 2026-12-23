/-
The Wess–Zumino–Witten functional and the Chern–Simons cocycle of a closed surface.
-/
import Canon.Gauge.LieGaugeTransform
import Canon.Lemmas.ChernSimons.Prequantum.SurfaceIntegral
import Canon.Lemmas.FurtherTheory.ChernSimons.WessZuminoLine
import Canon.Lemmas.Gauge.ChernSimons.MulForm

/-!
# The Chern–Simons cocycle of a closed surface

Let `G` be a compact simply connected Lie group with an invariant form `⟨ , ⟩` on its Lie algebra
for which the periods of `-⅙ ⟨θ ∧ [θ ∧ θ]⟩` are integers. For a closed oriented surface `Y` the
functional `W_Y(g)` of a map `g : Y → G` is the integral of this form over a three-chain of `G` with
boundary `g_* Y`, modulo the integers, and the cocycle of a one-form `a` and a map `g` is
`c_Y(a, g) = exp (2πi (∫_Y ⟨Ad_{g⁻¹} a ∧ g⁻¹dg⟩ + W_Y(g)))`.

## Main definitions

* `FurtherNotions.ChernSimonsLine.wessZumino`: the functional `W_Y`.
* `FurtherNotions.ChernSimonsLine.cocycle`: the cocycle `c_Y`.

## Main results

* `FurtherNotions.ChernSimonsLine.wessZumino_eq`: every such chain computes the functional.
* `FurtherNotions.ChernSimonsLine.wessZumino_mul`: the functional on a product of maps.
* `FurtherNotions.ChernSimonsLine.cocycle_mul`: the identity `c_Y(a, gh) = c_Y(a, g) c_Y(a^g, h)`.
-/

open Manifold LieGroup FurtherTheory.WessZuminoWitten
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.ChernSimonsLine

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [T2Space G] [CompactSpace G] [SimplyConnectedSpace G]
  (P : InvariantQuadraticForm I G) {Y : BordismB.ClosedOrientedManifold 2}

/-- The image of a closed surface in a compact simply connected group is a boundary. -/
theorem exists_chainBoundary_eq_pushChain (g : C^∞⟮𝓡 2, Y.carrier; I, G⟯)
    (y : SmoothFundamentalCycle Y.orientation 2) :
    ∃ c, chainBoundary 2 c = pushChain g.contMDiff 2 y.chain :=
  FurtherTheory.SecondHomology.exists_chainBoundary_eq_of_simplyConnected _ (by
    rw [chainBoundary_pushChain, y.chainBoundary_eq_zero, map_zero])

/-- The Wess–Zumino–Witten functional `W_Y(g)`: the integral of `-⅙ ⟨θ ∧ [θ ∧ θ]⟩` over a
three-chain of the group with boundary `g_* Y`, modulo the integers. -/
def wessZumino (g : C^∞⟮𝓡 2, Y.carrier; I, G⟯) : AddCircle (1 : ℝ) :=
  (chainIntegral I (form P) (exists_chainBoundary_eq_pushChain g
    (SmoothFundamentalCycle.nonempty_surface Y.orientation).some).choose : ℝ)

/-- The cocycle `c_Y(a, g) = exp (2πi (∫_Y ⟨Ad_{g⁻¹} a ∧ g⁻¹dg⟩ + W_Y(g)))` of a one-form `a` on a
closed surface with values in the Lie algebra and a map `g` to the group. -/
def cocycle (a : ∀ y : Y.carrier, TangentSpace (𝓡 2) y →L[ℝ] GroupLieAlgebra I G)
    (g : C^∞⟮𝓡 2, Y.carrier; I, G⟯) : Circle :=
  AddCircle.toCircle (((integral (𝓡 2) Y.orientation (wedgeOne (𝓡 2) P.trCLM
    (oneForm fun y => adjoint I G (g y)⁻¹ ∘L a y) (pullback (𝓡 2) I g (leftMaurerCartan I))) : ℝ) :
      AddCircle (1 : ℝ)) + wessZumino P g)

variable {P} [hP : Fact (HasIntegralPeriods I (form P))]

/-- **Every three-chain with the right boundary computes the functional.** -/
theorem wessZumino_eq {g : C^∞⟮𝓡 2, Y.carrier; I, G⟯} {y : SmoothFundamentalCycle Y.orientation 2}
    {c : SmoothSimplex I G 3 →₀ ℤ} (hc : chainBoundary 2 c = pushChain g.contMDiff 2 y.chain) :
    wessZumino P g = (chainIntegral I (form P) c : ℝ) := by
  let y' := (SmoothFundamentalCycle.nonempty_surface Y.orientation).some
  have hc' := (exists_chainBoundary_eq_pushChain g y').choose_spec
  obtain ⟨w, hw⟩ := y.exists_chainBoundary_eq_sub y'
  obtain ⟨n, hn⟩ := hP.out (_ - c - pushChain g.contMDiff 3 w) (by
    rw [map_sub, map_sub, hc', hc, chainBoundary_pushChain, hw, map_sub, sub_self])
  rw [map_sub, map_sub, chainIntegral_pushChain, form_eq_zero_of_finrank_lt
    (by rw [finrank_euclideanSpace_fin]; norm_num) (pullback (𝓡 2) I g (form P)),
    chainIntegral_zero, sub_zero] at hn
  rw [wessZumino, ← sub_eq_zero, ← AddCircle.coe_sub, hn, AddCircle.coe_eq_zero_iff]
  exact ⟨n, by simp⟩

/-- **The functional on a product**, the formula of Polyakov and Wiegmann. -/
theorem wessZumino_mul (g h : C^∞⟮𝓡 2, Y.carrier; I, G⟯)
    (y : SmoothFundamentalCycle Y.orientation 2) :
    wessZumino P (g * h) = wessZumino P g + wessZumino P h + ((chainIntegral (𝓡 2)
      (gaugeForm P (pullback (𝓡 2) I g (leftMaurerCartan I)) h) y.chain : ℝ) :
        AddCircle (1 : ℝ)) := by
  have : SimplyConnectedSpace (G × G) := SimplyConnectedSpace.prod
  have hgh := g.contMDiff.prodMk h.contMDiff
  obtain ⟨C, hC⟩ := FurtherTheory.SecondHomology.exists_chainBoundary_eq_of_simplyConnected
    (I := I.prod I) (pushChain hgh 2 y.chain) (by
      rw [chainBoundary_pushChain, y.chainBoundary_eq_zero, map_zero])
  have key : ∀ {f : G × G → G} (hf : ContMDiff (I.prod I) I ∞ f) (k : C^∞⟮𝓡 2, Y.carrier; I, G⟯),
      (∀ x, f (g x, h x) = k x) → wessZumino P k =
        (chainIntegral (I.prod I) (pullback (I.prod I) I f (form P)) C : ℝ) := fun {f} hf k hk => by
    rw [← chainIntegral_pushChain hf]
    refine wessZumino_eq (y := y) ?_
    rw [chainBoundary_pushChain, hC, pushChain_pushChain]
    exact pushChain_congr _ _ hk _ _
  have hθ : IsSmoothForm I (leftMaurerCartan I (G := G)) := isSmoothForm_maurerCartan
  have hω : IsSmoothForm I (form P) := isSmoothForm_form P
  have hσ := isSmoothForm_gaugeForm P (J := I.prod I) (g := Prod.snd)
    (hθ.pullback (contMDiff_fst (I := I) (J := I) (M := G) (N := G))) contMDiff_snd
  have hp : chainIntegral (I.prod I) (gaugeForm P (pullback (I.prod I) I Prod.fst
        (leftMaurerCartan I (G := G))) Prod.snd) (pushChain hgh 2 y.chain) =
      chainIntegral (𝓡 2) (gaugeForm P (pullback (𝓡 2) I g (leftMaurerCartan I)) h) y.chain := by
    rw [chainIntegral_pushChain, pullback_gaugeForm P _
      (contMDiff_snd.mdifferentiable (n := ∞) (by simp)) (hgh.mdifferentiable (by simp)),
      ← pullback_comp (contMDiff_fst.mdifferentiable (n := ∞) (by simp))
        (hgh.mdifferentiable (by simp))]
    rfl
  rw [key (contMDiff_fst.mul contMDiff_snd) (g * h) fun _ => rfl, key contMDiff_fst g fun _ => rfl,
    key contMDiff_snd h fun _ => rfl, ← AddCircle.coe_add, ← AddCircle.coe_add,
    pullback_mul_form P contMDiff_fst contMDiff_snd, chainIntegral_add
      ((hω.pullback contMDiff_fst).add hσ.extDeriv) (hω.pullback contMDiff_snd), chainIntegral_add
      (hω.pullback contMDiff_fst) hσ.extDeriv, chainIntegral_extDeriv_three hσ, hC, hp,
    add_right_comm]

/-- The functional vanishes at the constant map one. -/
theorem wessZumino_one : wessZumino P (1 : C^∞⟮𝓡 2, Y.carrier; I, G⟯) = 0 := by
  obtain ⟨y⟩ := SmoothFundamentalCycle.nonempty_surface Y.orientation
  have h := wessZumino_mul (P := P) (1 : C^∞⟮𝓡 2, Y.carrier; I, G⟯) 1 y
  have h0 : gaugeForm P (pullback (𝓡 2) I (1 : C^∞⟮𝓡 2, Y.carrier; I, G⟯) (leftMaurerCartan I))
      (1 : C^∞⟮𝓡 2, Y.carrier; I, G⟯) = 0 := gaugeForm_const P _ 1
  rw [h0, chainIntegral_zero, AddCircle.coe_zero, add_zero, mul_one] at h
  exact left_eq_add.1 h

omit hP in
/-- The cocycle in terms of a fundamental cycle of the surface. -/
theorem cocycle_eq (y : SmoothFundamentalCycle Y.orientation 2)
    {a : ∀ y : Y.carrier, TangentSpace (𝓡 2) y →L[ℝ] GroupLieAlgebra I G}
    {g : C^∞⟮𝓡 2, Y.carrier; I, G⟯} (h : IsSmoothForm (𝓡 2) (gaugeForm P (oneForm a) g)) :
    cocycle P a g = AddCircle.toCircle (((chainIntegral (𝓡 2) (gaugeForm P (oneForm a) g)
      y.chain : ℝ) : AddCircle (1 : ℝ)) + wessZumino P g) := by
  rw [cocycle, wedgeOne_adjoint_inv_eq_gaugeForm, y.chainIntegral_eq_integral h]

/-- **The cocycle identity** `c_Y(a, gh) = c_Y(a, g) c_Y(a^g, h)`. -/
theorem cocycle_mul {a : ∀ y : Y.carrier, TangentSpace (𝓡 2) y →L[ℝ] GroupLieAlgebra I G}
    (ha : IsSmoothForm (𝓡 2) (oneForm a)) (g h : C^∞⟮𝓡 2, Y.carrier; I, G⟯) :
    cocycle P a (g * h) = cocycle P a g * cocycle P (gaugeTransform I (𝓡 2) a g) h := by
  obtain ⟨y⟩ := SmoothFundamentalCycle.nonempty_surface Y.orientation
  have hθ : IsSmoothForm I (leftMaurerCartan I (G := G)) := isSmoothForm_maurerCartan
  have h1 : gaugeForm P (oneForm a) (g * h : C^∞⟮𝓡 2, Y.carrier; I, G⟯) +
      gaugeForm P (pullback (𝓡 2) I g (leftMaurerCartan I)) h =
        gaugeForm P (oneForm a) g + gaugeForm P (oneForm (gaugeTransform I (𝓡 2) a g)) h :=
    gaugeForm_mul P (g.contMDiff.mdifferentiable (by simp)) (h.contMDiff.mdifferentiable (by simp))
      fun _ _ => rfl
  have s1 := isSmoothForm_gaugeForm P ha (g * h).contMDiff
  have s2 := isSmoothForm_gaugeForm P (hθ.pullback g.contMDiff) h.contMDiff
  have s3 := isSmoothForm_gaugeForm P ha g.contMDiff
  have s4 : IsSmoothForm (𝓡 2) (gaugeForm P (oneForm (gaugeTransform I (𝓡 2) a g)) h) := by
    have h2 := (s1.add s2).sub s3
    rwa [h1, add_sub_cancel_left] at h2
  have h2 := congrArg (fun μ => ((chainIntegral (𝓡 2) μ y.chain : ℝ) : AddCircle (1 : ℝ))) h1
  simp only [chainIntegral_add s1 s2, chainIntegral_add s3 s4, AddCircle.coe_add] at h2
  rw [cocycle_eq y s1, cocycle_eq y s3, cocycle_eq y s4, ← AddCircle.toCircle_add,
    wessZumino_mul g h y, add_add_add_comm, ← h2]
  congr 1
  abel

/-- The cocycle of the constant map one is one. -/
theorem cocycle_one (a : ∀ y : Y.carrier, TangentSpace (𝓡 2) y →L[ℝ] GroupLieAlgebra I G) :
    cocycle P a 1 = 1 := by
  obtain ⟨y⟩ := SmoothFundamentalCycle.nonempty_surface Y.orientation
  have h0 : gaugeForm P (oneForm a) (1 : C^∞⟮𝓡 2, Y.carrier; I, G⟯) = 0 := gaugeForm_const P _ 1
  rw [cocycle_eq y (by rw [h0]; exact isSmoothForm_zero), h0, chainIntegral_zero, wessZumino_one,
    AddCircle.coe_zero, add_zero, AddCircle.toCircle_zero]

end FurtherNotions.ChernSimonsLine
