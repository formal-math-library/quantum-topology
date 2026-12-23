/-
Primitives of a two-cochain from lifts to spinors.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Lambda.ClosedDomain

/-!
# Primitives from lifts to spinors

Let `T` be a vector field and `J` an almost complex structure of a four-manifold.  A lift of `J T`
to spinors over a set gives a vector transverse to the complex line of `T`, and so a section by
pairs.  It pulls a primitive by pairs of the first Chern cochain back to a primitive on that set.
The primitives of two lifts differ along a loop by twice the turns of the factor between them.

## Main definitions

* `FloerTheory.NegativeDefinite.IsSpinorLift`: a lift to spinors over a set.

## Main results

* `FloerTheory.NegativeDefinite.IsSpinorLift.isPrimitiveOn`: the primitive of a lift.
* `FloerTheory.NegativeDefinite.IsSpinorLift.loopValue_sub`: the difference of two such primitives.
-/

open Set Function Metric AlgebraicTopology Bundle FloerAnalysis FloerAnalysis.IsCobordismMap
  FloerAnalysis.SpinClass EulerVect PoleDegree HeegaardFloer HeegaardFloer.CurveFamily
  HeegaardFloer.ModelDisk
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerTheory.NegativeDefinite

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X} {J : AlmostComplexPair oX}
  {ψ : singularCochain X ℚ 2} {η : singularCochain J.Pairs ℚ 1}
  {Y : Type} [TopologicalSpace Y] {T : ∀ x : X, TangentSpace (𝓡∂ 4) x}
  {R : SpinC.OrbitReading X Y T}

/-- The function `s` on the set `A` is a lift to spinors of the reading of `J T`. -/
structure IsSpinorLift (J : AlmostComplexPair oX) (R : SpinC.OrbitReading X Y T) {A : Set X}
    (s : A → ℂ × ℂ) : Prop where
  continuous : Continuous s
  continuous_T : Continuous fun a : A => (⟨a, T a⟩ : TangentBundle (𝓡∂ 4) X)
  T_ne_zero (a : A) : T a ≠ 0
  mem_domain (a : A) : (a : X) ∈ R.domain
  notMem_punctures (a : A) : (a : X) ∉ J.punctures
  isSpinor (a : A) : IsSpinor (R.read a (J.J a (T a))) (s a)
  ne_zero (a : A) : s a ≠ 0

/-- The vector transverse to `T` and `J T` that a lift gives. -/
def IsSpinorLift.field {A : Set X} {s : A → ℂ × ℂ} (_ : IsSpinorLift J R s) (a : A) :
    TangentSpace (𝓡∂ 4) (a : X) :=
  R.push a (spinorRotation (s a) (0, 1))

/-- The vector that a lift gives is continuous. -/
theorem IsSpinorLift.continuous_field {A : Set X} {s : A → ℂ × ℂ} (h : IsSpinorLift J R s) :
    Continuous fun a : A => (⟨a, h.field a⟩ : TangentBundle (𝓡∂ 4) X) := by
  have hrot : Continuous fun a => spinorRotation (s a) (0, 1) := by
    have := h.continuous
    simp only [spinorRotation_apply]
    fun_prop
  exact R.continuousOn_push.comp_continuous (f := fun a : A => ((a : X),
    spinorRotation (s a) (0, 1))) (continuous_subtype_val.prodMk hrot)
      fun a => ⟨h.mem_domain a, mem_univ _⟩

/-- The section by pairs that a lift gives. -/
def IsSpinorLift.section {A : Set X} {s : A → ℂ × ℂ} (h : IsSpinorLift J R s) : C(A, J.Pairs) :=
  pairSection J h.continuous_T h.continuous_field h.notMem_punctures

/-- The part of the vector of a lift normal to `T` and `J T`, read by the lift, is a positive
number. -/
theorem IsSpinorLift.normal_field {A : Set X} {s : A → ℂ × ℂ} (h : IsSpinorLift J R s) (a : A) :
    normal (s a) (R.read a (h.field a)) =
      (((Complex.normSq (s a).1 + Complex.normSq (s a).2) ^ 2 : ℝ) : ℂ) := by
  rw [field, R.read_push _ (h.mem_domain a), normal, spinorRotation_conj]
  simp [Complex.real_smul]

/-- The number of `IsSpinorLift.normal_field` is positive. -/
theorem IsSpinorLift.normSq_pos {A : Set X} {s : A → ℂ × ℂ} (h : IsSpinorLift J R s) (a : A) :
    0 < (Complex.normSq (s a).1 + Complex.normSq (s a).2) ^ 2 :=
  pow_pos (normSq_add_pos (h.ne_zero a)) 2

/-- The vector of a lift is transverse to the complex line of `T`. -/
theorem IsSpinorLift.linearIndependent {A : Set X} {s : A → ℂ × ℂ} (h : IsSpinorLift J R s)
    (a : A) : LinearIndependent ℝ ![T a, J.J a (T a), h.field a, J.J a (h.field a)] :=
  linearIndependent_of_normal_ne_zero (h.mem_domain a) (h.notMem_punctures a) (h.T_ne_zero a)
    (h.isSpinor a) (by
      rw [h.normal_field]
      exact Complex.ofReal_ne_zero.2 (h.normSq_pos a).ne')

/-- The section of a lift pulls a primitive by pairs back to a primitive. -/
theorem IsSpinorLift.isPrimitiveOn {A : Set X} {s : A → ℂ × ℂ} (h : IsSpinorLift J R s)
    (hη : IsPairPrimitive J ψ η) : type_of% (hη.coboundary h.section h.linearIndependent) :=
  hη.coboundary h.section h.linearIndependent

/-- **The primitives of two lifts** differ along a loop by twice the turns of their factor. -/
theorem IsSpinorLift.loopValue_sub {A B : Set X} {s : A → ℂ × ℂ} {t : B → ℂ × ℂ}
    (hs : IsSpinorLift J R s) (ht : IsSpinorLift J R t) (hR : R.IsPositive oX)
    (hη : IsPairPrimitive J ψ η) {f : C(Circle, X)} (hA : ∀ z, f z ∈ A) (hB : ∀ z, f z ∈ B) {k : ℤ}
    (hk : Winds (fun θ => spinorFactor (s ⟨f (Circle.exp θ), hA _⟩)
      (t ⟨f (Circle.exp θ), hB _⟩)) k) :
    loopValue (singularCochainMap ℚ ℚ 1 ht.section η) ⟨fun z => ⟨f z, hB z⟩, by fun_prop⟩ -
      loopValue (singularCochainMap ℚ ℚ 1 hs.section η) ⟨fun z => ⟨f z, hA z⟩, by fun_prop⟩ =
        2 * (k : ℚ) := by
  have hper : ∀ θ : ℝ, Circle.exp (θ + 2 * π) = Circle.exp θ := fun θ => by
    rw [Circle.exp_add, Circle.exp_two_pi, mul_one]
  have ha : Continuous fun z => (⟨f z, hA z⟩ : A) := by fun_prop
  have hb : Continuous fun z => (⟨f z, hB z⟩ : B) := by fun_prop
  have hdom : ∀ z, f z ∈ R.domain := fun z => hs.mem_domain ⟨f z, hA z⟩
  have hp : ∀ z, f z ∉ J.punctures := fun z => hs.notMem_punctures ⟨f z, hA z⟩
  have hT : Continuous fun z => (⟨f z, T (f z)⟩ : TangentBundle (𝓡∂ 4) X) :=
    hs.continuous_T.comp ha
  let u : ∀ z, TangentSpace (𝓡∂ 4) (f z) := fun z => hs.field ⟨f z, hA z⟩
  let w : ∀ z, TangentSpace (𝓡∂ 4) (f z) := fun z => ht.field ⟨f z, hB z⟩
  have hu : Continuous fun z => (⟨f z, u z⟩ : TangentBundle (𝓡∂ 4) X) :=
    hs.continuous_field.comp ha
  have hw : Continuous fun z => (⟨f z, w z⟩ : TangentBundle (𝓡∂ 4) X) :=
    ht.continuous_field.comp hb
  have hli : ∀ z, LinearIndependent ℝ ![T (f z), J.J (f z) (T (f z)), u z, J.J (f z) (u z)] :=
    fun z => hs.linearIndependent ⟨f z, hA z⟩
  let σ : ℝ → ℂ × ℂ := fun θ => s ⟨f (Circle.exp θ), hA _⟩
  have hσ : Continuous σ := hs.continuous.comp (ha.comp Circle.exp.continuous)
  have hσp : Periodic σ (2 * π) := fun θ => by simp only [σ, hper]
  have hσn : ∀ θ, IsSpinor (R.read (f (Circle.exp θ))
      (J.J (f (Circle.exp θ)) (T (f (Circle.exp θ))))) (σ θ) ∧ σ θ ≠ 0 :=
    fun θ => ⟨hs.isSpinor ⟨f (Circle.exp θ), hA _⟩, hs.ne_zero ⟨f (Circle.exp θ), hA _⟩⟩
  have hm : Winds (fun θ => normal (σ θ) (R.read (f (Circle.exp θ)) (u (Circle.exp θ)))) 0 := by
    have hN : ∀ θ, 0 < (Complex.normSq (σ θ).1 + Complex.normSq (σ θ).2) ^ 2 := fun θ =>
      hs.normSq_pos ⟨f (Circle.exp θ), hA _⟩
    refine ⟨fun θ => (Real.log ((Complex.normSq (σ θ).1 + Complex.normSq (σ θ).2) ^ 2) : ℂ),
      Complex.continuous_ofReal.comp (Continuous.log ?_ fun θ => (hN θ).ne'), fun θ => ?_, ?_⟩
    · have h1 := hσ.fst
      have h2 := hσ.snd
      simp only [Complex.normSq_apply]
      fun_prop
    · rw [← Complex.ofReal_exp, Real.exp_log (hN θ)]
      exact (hs.normal_field ⟨f (Circle.exp θ), hA _⟩).symm
    · have e : σ (2 * π) = σ 0 := by simpa using hσp 0
      simp [e]
  have hm' : Winds (fun θ => normal (σ θ) (R.read (f (Circle.exp θ)) (w (Circle.exp θ))))
      (-(k + k)) := by
    let τ : ℝ → ℂ × ℂ := fun θ => t ⟨f (Circle.exp θ), hB _⟩
    have hτ : Continuous τ := ht.continuous.comp (hb.comp Circle.exp.continuous)
    have hN : ∀ θ, 0 < (Complex.normSq (τ θ).1 + Complex.normSq (τ θ).2) ^ 2 := fun θ =>
      ht.normSq_pos ⟨f (Circle.exp θ), hB _⟩
    obtain ⟨l, hl, hle, hln⟩ := hk
    refine ⟨fun θ => (Real.log ((Complex.normSq (τ θ).1 + Complex.normSq (τ θ).2) ^ 2) : ℂ) -
      2 * l θ, (Complex.continuous_ofReal.comp (Continuous.log ?_ fun θ => (hN θ).ne')).sub
        (continuous_const.mul hl), fun θ => ?_, ?_⟩
    · have h1 := hτ.fst
      have h2 := hτ.snd
      simp only [Complex.normSq_apply]
      fun_prop
    · have hJ : R.read (f (Circle.exp θ)) (J.J (f (Circle.exp θ)) (T (f (Circle.exp θ)))) ≠ 0 :=
        read_J_ne_zero (hdom _) (hp _) (hs.T_ne_zero ⟨f (Circle.exp θ), hA _⟩)
      have e := eq_spinorFactor hJ (hσn θ).1 (hσn θ).2 (ht.isSpinor ⟨f (Circle.exp θ), hB _⟩)
      have hn : (((Complex.normSq (τ θ).1 + Complex.normSq (τ θ).2) ^ 2 : ℝ) : ℂ) = _ :=
        (ht.normal_field ⟨f (Circle.exp θ), hB _⟩).symm.trans
          ((congrArg (normal · (R.read (f (Circle.exp θ)) (w (Circle.exp θ)))) e).trans
            (normal_mul _ _ _))
      have hl0 : spinorFactor (σ θ) (τ θ) ≠ 0 := (hle θ).symm.trans_ne (Complex.exp_ne_zero _)
      rw [Complex.exp_sub, ← Complex.ofReal_exp, Real.exp_log (hN θ), two_mul, Complex.exp_add,
        hle, hn, div_eq_iff (mul_ne_zero hl0 hl0)]
      ring
    · have e : τ (2 * π) = τ 0 := by simp [τ]
      simp only [e]
      push_cast
      linear_combination (-2) * hln
  have h := hη.loopValue_sub_eq_turns hR hdom hp hT hu hw hli hσ hσp hσn hm hm'
  rw [loopValue_map, loopValue_map]
  refine Eq.trans h ?_
  push_cast
  ring

end FloerTheory.NegativeDefinite

end
