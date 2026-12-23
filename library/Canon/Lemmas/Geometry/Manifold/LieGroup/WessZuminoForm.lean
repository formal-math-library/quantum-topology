/-
Values of the Wess–Zumino three-form of a representation.
-/
import Canon.Geometry.Manifold.LieGroup.WessZuminoForm
import Canon.Lemmas.Manifold.DifferentialForm.Basic
import Canon.Lemmas.Manifold.FrameCommutator

/-!
# The Wess–Zumino three-form of a representation

For a smooth multiplicative map `f` of a Lie group to a normed algebra, the derivative of `f` at
the identity carries the bracket to the commutator and `df (θ v) = f(g⁻¹) df v` for the
Maurer–Cartan form `θ`. For the trace form `(x, y) ↦ τ (df x · df y)` the three-form is
`(1/8π²) τ (A (B C - C B))` on tangent vectors with `A`, `B`, `C` the values of `f⁻¹ df`.

## Main results

* `LieGroup.algebraDeriv_lie`: the bracket goes to the commutator.
* `LieGroup.wessZuminoThreeForm_pullbackTraceForm_apply`: the value of the three-form.
-/

open scoped Manifold ContDiff Real

universe u

noncomputable section

namespace LieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type u} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

/-- The left invariant vector fields are smooth. -/
theorem contMDiff_infty_mulInvariantVectorField (a : GroupLieAlgebra I G) :
    ContMDiff I I.tangent ∞
      fun g : G => (⟨g, mulInvariantVectorField a g⟩ : TangentBundle I G) := by
  have hmul := contMDiff_mul I (∞ : WithTop ℕ∞) (G := G)
  have h1 : ContMDiff I (I.tangent.prod I.tangent) ∞
      fun g : G => ((⟨g, 0⟩ : TangentBundle I G), (⟨1, a⟩ : TangentBundle I G)) :=
    (Bundle.contMDiff_zeroSection _ _).prodMk contMDiff_const
  have h2 : ContMDiff (I.tangent.prod I.tangent) (I.prod I).tangent ∞
      (equivTangentBundleProd I G I G).symm := contMDiff_equivTangentBundleProd_symm
  have h3 : ContMDiff (I.prod I).tangent I.tangent ∞
      (tangentMap (I.prod I) I fun p : G × G => p.1 * p.2) :=
    hmul.contMDiff_tangentMap (by simp)
  convert (h3.comp h2).comp h1 using 1
  funext g
  refine Bundle.TotalSpace.ext (by simp [tangentMap]) (heq_of_eq ?_)
  simp only [Function.comp_apply, tangentMap]
  rw [mfderiv_prod_eq_add_apply (hmul.mdifferentiableAt (by simp))]
  simp +instances [mulInvariantVectorField, equivTangentBundleProd]
  rfl

omit [LieGroup I ∞ G] in
/-- A one-form on a single vector. -/
theorem leftMaurerCartan_apply (g : G) (v : TangentSpace I g) :
    (leftMaurerCartan I g ![v] : E) = mfderiv I I (fun h : G => g⁻¹ * h) g v :=
  rfl

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]

/-- The derivative of a multiplicative map at a product, along a translated vector. -/
theorem mfderiv_mul_left_apply (f : G →* R) (hf : ContMDiff I 𝓘(ℝ, R) ∞ f) (g h : G)
    (v : TangentSpace I h) :
    mfderiv I 𝓘(ℝ, R) f (g * h) (mfderiv I I (fun k : G => g * k) h v) =
      f g * mvfderiv I f h v := by
  let L : R →L[ℝ] R := ContinuousLinearMap.mul ℝ R (f g)
  have hfun : (f ∘ fun k : G => g * k) = L ∘ f := funext fun k => by simp [L]
  have h1 : mfderiv I 𝓘(ℝ, R) (f ∘ fun k : G => g * k) h =
      (mfderiv I 𝓘(ℝ, R) f (g * h)).comp (mfderiv I I (fun k : G => g * k) h) :=
    mfderiv_comp h ((hf _).mdifferentiableAt (by simp))
      ((contMDiff_mul_left (n := (∞ : WithTop ℕ∞)) h).mdifferentiableAt (by simp))
  have h2 : mfderiv I 𝓘(ℝ, R) (L ∘ f) h = L.comp (mfderiv I 𝓘(ℝ, R) f h) :=
    (L.hasFDerivAt.hasMFDerivAt.comp h ((hf h).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  rw [hfun, h2] at h1
  exact (congrArg (fun T : E →L[ℝ] R => T v) h1).symm

/-- The value `f(g⁻¹) df v` of `f⁻¹ df`. -/
theorem algebraDeriv_leftMaurerCartan (f : G →* R) (hf : ContMDiff I 𝓘(ℝ, R) ∞ f) (g : G)
    (v : TangentSpace I g) :
    algebraDeriv I f (mfderiv I I (fun h : G => g⁻¹ * h) g v) =
      f g⁻¹ * mvfderiv I f g v := by
  have key : ∀ y : G, y = 1 → (mfderiv I 𝓘(ℝ, R) f y : E →L[ℝ] R) = algebraDeriv I f :=
    fun y hy => by subst hy; rfl
  exact (congrArg (fun T : E →L[ℝ] R => T (mfderiv I I (fun h : G => g⁻¹ * h) g v))
    (key _ (inv_mul_cancel g))).symm.trans (mfderiv_mul_left_apply f hf g⁻¹ g v)

/-- The derivative at the identity carries the bracket to the commutator. -/
theorem algebraDeriv_lie [FiniteDimensional ℝ E] [BoundarylessManifold I G] (f : G →* R)
    (hf : ContMDiff I 𝓘(ℝ, R) ∞ f) (a b : GroupLieAlgebra I G) :
    algebraDeriv I f (⁅a, b⁆ : GroupLieAlgebra I G) =
      algebraDeriv I f a * algebraDeriv I f b - algebraDeriv I f b * algebraDeriv I f a := by
  let X : Fin 2 → (g : G) → TangentSpace I g := ![mulInvariantVectorField a,
    mulInvariantVectorField b]
  have hX : ∀ i, ContMDiff I I.tangent ∞ fun g => (⟨g, X i g⟩ : TangentBundle I G) := fun i => by
    fin_cases i
    · exact contMDiff_infty_mulInvariantVectorField a
    · exact contMDiff_infty_mulInvariantVectorField b
  have hfield : ∀ (c : GroupLieAlgebra I G) (g : G),
      mfderiv I 𝓘(ℝ, R) f g (mulInvariantVectorField c g) = f g * algebraDeriv I f c :=
    fun c g => by
      have key : ∀ y : G, y = g → (mfderiv I 𝓘(ℝ, R) f y : E →L[ℝ] R) = mfderiv I 𝓘(ℝ, R) f g :=
        fun y hy => by subst hy; rfl
      exact (congrArg (fun T : E →L[ℝ] R => T (mulInvariantVectorField c g))
        (key _ (mul_one g))).symm.trans (mfderiv_mul_left_apply f hf g 1 c)
  have h := Manifold.mfderiv_mlieBracket_apply hX 0 1 hf 1
  have hd : ∀ (i : Fin 2) (c : GroupLieAlgebra I G), X i = mulInvariantVectorField c →
      Manifold.frameDeriv X i f = fun g => f g * algebraDeriv I f c := fun i c hc => by
    funext g
    rw [Manifold.frameDeriv, hc, hfield]
  rw [hd 0 a rfl, hd 1 b rfl] at h
  have hderiv : ∀ c d : GroupLieAlgebra I G,
      mfderiv I 𝓘(ℝ, R) (fun g => f g * algebraDeriv I f d) 1 (mulInvariantVectorField c 1) =
        algebraDeriv I f c * algebraDeriv I f d := fun c d => by
    let L : R →L[ℝ] R := (ContinuousLinearMap.mul ℝ R).flip (algebraDeriv I f d)
    have h2 : mfderiv I 𝓘(ℝ, R) (fun g => f g * algebraDeriv I f d) 1 =
        L.comp (algebraDeriv I f) :=
      (L.hasFDerivAt.hasMFDerivAt.comp 1
        ((hf 1).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    refine (congrArg (fun T : E →L[ℝ] R => T (mulInvariantVectorField c 1)) h2).trans ?_
    show mvfderiv I f 1 (mulInvariantVectorField c 1) * algebraDeriv I f d = _
    rw [show mvfderiv I f 1 (mulInvariantVectorField c 1) = f 1 * algebraDeriv I f c from
      hfield c 1, map_one, one_mul]
  unfold Manifold.frameDeriv at h
  refine (h.trans ?_)
  exact congrArg₂ (· - ·) (hderiv a b) (hderiv b a)

variable [FiniteDimensional ℝ E]

/-- The bilinear map of an invariant form takes its values. -/
theorem trCLM_apply (P : InvariantQuadraticForm I G) (a b : GroupLieAlgebra I G) :
    P.trCLM a b = P.tr a b :=
  rfl

/-- The bilinear map of the bracket takes its values. -/
theorem lieBracketCLM_apply (a b : GroupLieAlgebra I G) :
    (lieBracketCLM I G a b : E) = (⁅a, b⁆ : GroupLieAlgebra I G) :=
  rfl

/-- The value of `Φ = (1/48π²) Tr(θ ∧ [θ ∧ θ])` on three vectors. -/
theorem wessZuminoThreeForm_apply (P : InvariantQuadraticForm I G) (g : G)
    (u v w : TangentSpace I g) :
    P.wessZuminoThreeForm g ![u, v, w] =
      (let θ : TangentSpace I g → E := fun x => mfderiv I I (fun h : G => g⁻¹ * h) g x
      let β : E → E → E := fun a b => lieBracketCLM I G a b
      (48 * π ^ 2)⁻¹ * (P.trCLM (θ u) (β (θ v) (θ w) - β (θ w) (θ v)) -
        P.trCLM (θ v) (β (θ u) (θ w) - β (θ w) (θ u)) +
        P.trCLM (θ w) (β (θ u) (θ v) - β (θ v) (θ u)))) := by
  show (48 * π ^ 2)⁻¹ * (Manifold.wedgeOne I P.trCLM (leftMaurerCartan I)
    (Manifold.wedgeOne I (lieBracketCLM I G) (leftMaurerCartan I) (leftMaurerCartan I)) g
      ![u, v, w]) = _
  rw [Manifold.wedgeOne_apply_two, Manifold.wedgeOne_apply_one, Manifold.wedgeOne_apply_one,
    Manifold.wedgeOne_apply_one]
  rfl

/-- The three-form of the trace form of a multiplicative map `f`: with `A`, `B`, `C` the values
of `f⁻¹ df` on the vectors, it is `(1/8π²) τ (A (B C - C B))`. -/
theorem wessZuminoThreeForm_pullbackTraceForm_apply [BoundarylessManifold I G] (f : G →* R)
    (hf : ContMDiff I 𝓘(ℝ, R) ∞ f) (τ : R →L[ℝ] ℝ) (hτ : ∀ a b, τ (a * b) = τ (b * a)) (g : G)
    (u v w : TangentSpace I g) :
    (pullbackTraceForm I f hf τ hτ).wessZuminoThreeForm g ![u, v, w] =
      (8 * π ^ 2)⁻¹ * τ ((f g⁻¹ * mvfderiv I f g u) *
        ((f g⁻¹ * mvfderiv I f g v) * (f g⁻¹ * mvfderiv I f g w) -
          (f g⁻¹ * mvfderiv I f g w) * (f g⁻¹ * mvfderiv I f g v))) := by
  rw [wessZuminoThreeForm_apply]
  let a : E := mfderiv I I (fun h : G => g⁻¹ * h) g u
  let b : E := mfderiv I I (fun h : G => g⁻¹ * h) g v
  let c : E := mfderiv I I (fun h : G => g⁻¹ * h) g w
  have hP : ∀ x y z : E, (pullbackTraceForm I f hf τ hτ).trCLM x
      (lieBracketCLM I G y z - lieBracketCLM I G z y) =
        2 * τ (algebraDeriv I f x * (algebraDeriv I f y * algebraDeriv I f z -
          algebraDeriv I f z * algebraDeriv I f y)) := fun x y z => by
    have e : ∀ p q : E, (pullbackTraceForm I f hf τ hτ).trCLM x (lieBracketCLM I G p q) =
        τ (algebraDeriv I f x * (algebraDeriv I f p * algebraDeriv I f q -
          algebraDeriv I f q * algebraDeriv I f p)) := fun p q =>
      congrArg (fun r => τ (algebraDeriv I f x * r)) (algebraDeriv_lie f hf p q)
    rw [map_sub, e, e]
    simp only [mul_sub, map_sub]
    ring
  show (48 * π ^ 2)⁻¹ *
    ((pullbackTraceForm I f hf τ hτ).trCLM a (lieBracketCLM I G b c - lieBracketCLM I G c b) -
      (pullbackTraceForm I f hf τ hτ).trCLM b (lieBracketCLM I G a c - lieBracketCLM I G c a) +
      (pullbackTraceForm I f hf τ hτ).trCLM c
        (lieBracketCLM I G a b - lieBracketCLM I G b a)) = _
  rw [hP, hP, hP, ← algebraDeriv_leftMaurerCartan f hf g u,
    ← algebraDeriv_leftMaurerCartan f hf g v, ← algebraDeriv_leftMaurerCartan f hf g w]
  set A := algebraDeriv I f a
  set B := algebraDeriv I f b
  set C := algebraDeriv I f c
  show _ = (8 * π ^ 2)⁻¹ * τ (A * (B * C - C * B))
  have r1 : τ (B * (A * C)) = τ (A * (C * B)) := by rw [hτ, mul_assoc]
  have r2 : τ (B * (C * A)) = τ (A * (B * C)) := by rw [← mul_assoc, hτ]
  have r3 : τ (C * (A * B)) = τ (A * (B * C)) := by rw [hτ, mul_assoc]
  have r4 : τ (C * (B * A)) = τ (A * (C * B)) := by rw [← mul_assoc, hτ]
  simp only [mul_sub, map_sub, r1, r2, r3, r4]
  field_simp
  ring

end LieGroup
