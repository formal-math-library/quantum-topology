/-
The Ricci potential of the metric of a Kähler manifold and that of its Kähler structure.
-/
import Canon.Lemmas.FurtherNotions.ExplicitFormula.KahlerVolume
import Canon.Lemmas.FurtherNotions.ExplicitFormula.RicciTensor
import Canon.Lemmas.FurtherNotions.ExplicitFormula.TwistedDifferential
import Canon.QuantumRep.SUn.HitchinConnection

/-!
# The two forms of the Ricci potential

The potential of the Ricci form of a Kähler structure with the form `Ω` is, up to its sign, the
potential of the Ricci tensor of every multiple of the metric `Ω(·, J·)`.

## Main results

* `FurtherNotions.ExplicitFormula.ricciTensor_eq_iff`: the two equations.
* `FurtherNotions.ExplicitFormula.isKahlerPotential_iff`: the two potentials.
* `FurtherNotions.ExplicitFormula.isKahlerPotential_iff_hasRicciPotential`: on a moduli space.
-/

open Bundle FlatConnection MeasureTheory QuantumRep.SUn VectorField
open scoped Manifold ContDiff MatrixGroups Real

noncomputable section

namespace FurtherNotions.ExplicitFormula

section Manifold

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
  [IsManifold (𝓡 m) ∞ M] {Ω : Π x : M, TangentSpace (𝓡 m) x →L[ℝ] TangentSpace (𝓡 m) x →L[ℝ] ℝ}
  {K : Manifold.KahlerStructure (𝓡 m) Ω}

/-- The form `dd^cF` is odd in `F`. -/
theorem ddc_neg (F : M → ℝ) (X Y : Π x : M, TangentSpace (𝓡 m) x) (x : M) :
    Manifold.ddc K (-F) X Y x = -Manifold.ddc K F X Y x := by
  have h1 : ∀ (f : M → ℝ) (y : M) (v : TangentSpace (𝓡 m) y),
      (id (mfderiv (𝓡 m) 𝓘(ℝ) (-f) y v) : ℝ) = -id (mfderiv (𝓡 m) 𝓘(ℝ) f y v) := fun f y v => by
    rw [mfderiv_neg]
    rfl
  let D : (M → ℝ) → Π y : M, TangentSpace (𝓡 m) y → ℝ := fun f y v => mfderiv (𝓡 m) 𝓘(ℝ) f y v
  have h2 : ∀ (f : M → ℝ) (y : M) (v : TangentSpace (𝓡 m) y), D (-f) y v = -D f y v := h1
  have h3 : ∀ Z : Π y : M, TangentSpace (𝓡 m) y, (fun y => -D (-F) y (K.J y (Z y))) =
      -fun y => -D F y (K.J y (Z y)) := fun Z => funext fun y => by
    rw [h2]
    rfl
  change D (fun y => -D (-F) y (K.J y (Y y))) x (X x) -
    D (fun y => -D (-F) y (K.J y (X y))) x (Y x) -
    -D (-F) x (K.J x (mlieBracket (𝓡 m) X Y x)) = -(D (fun y => -D F y (K.J y (Y y))) x (X x) -
      D (fun y => -D F y (K.J y (X y))) x (Y x) - -D F x (K.J x (mlieBracket (𝓡 m) X Y x)))
  rw [h3, h3, h2, h2, h2]
  ring

variable [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  {γ : ContMDiffRiemannianMetric (𝓡 m) ∞ (EuclideanSpace ℝ (Fin m))
    (fun x : M => TangentSpace (𝓡 m) x)} {c : ℝ}

omit [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] in
/-- **The two forms of the equation** of a Ricci potential. -/
theorem ricciTensor_eq_iff (hγ : ∀ x X Y, γ.inner x X Y = c * Ω x X (K.J x Y))
    {ric : Π x : M, TangentSpace (𝓡 m) x →L[ℝ] TangentSpace (𝓡 m) x →L[ℝ] ℝ}
    (hric : Manifold.IsRicciForm K ric) {n l : ℕ} (hl : n * c = l)
    {η : M → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hη : ∀ x X Y, η x X Y = -(c * Ω x X Y)) {F : M → ℝ} (hF : ContMDiff (𝓡 m) 𝓘(ℝ) ∞ F) :
    (∀ x (X Y : TangentSpace (𝓡 m) x), Riemannian.ricciTensor γ x X (K.J x Y) =
      2 * n * η x X Y + Manifold.extDeriv (𝓡 m)
        (fun y => ContinuousAlternatingMap.ofSubsingleton ℝ _ ℝ (0 : Fin 1)
          (-(mfderiv (𝓡 m) 𝓘(ℝ) F y).comp (K.J y))) x ![X, Y]) ↔
    ∀ X Y : Π x : M, TangentSpace (𝓡 m) x,
      ContMDiff (𝓡 m) (𝓡 m).tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 m) M)) →
      ContMDiff (𝓡 m) (𝓡 m).tangent ∞ (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 m) M)) → ∀ x,
        ric x (X x) (Y x) = 2 * l * Ω x (X x) (Y x) + Manifold.ddc K (-F) X Y x := by
  have key : ∀ X Y : Π x : M, TangentSpace (𝓡 m) x,
      ContMDiff (𝓡 m) (𝓡 m).tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 m) M)) →
      ContMDiff (𝓡 m) (𝓡 m).tangent ∞ (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 m) M)) → ∀ x,
        (Riemannian.ricciTensor γ x (X x) (K.J x (Y x)) = 2 * n * η x (X x) (Y x) +
          Manifold.extDeriv (𝓡 m) (fun y => ContinuousAlternatingMap.ofSubsingleton ℝ _ ℝ
            (0 : Fin 1) (-(mfderiv (𝓡 m) 𝓘(ℝ) F y).comp (K.J y))) x ![X x, Y x] ↔
        ric x (X x) (Y x) = 2 * l * Ω x (X x) (Y x) + Manifold.ddc K (-F) X Y x) :=
    fun X Y hX hY x => by
      have e : 2 * n * η x (X x) (Y x) = -(2 * l * Ω x (X x) (Y x)) :=
        (congrArg (2 * (n : ℝ) * ·) (hη x (X x) (Y x))).trans (by rw [← hl]; ring)
      rw [ricciTensor_eq_neg hγ hric, extDeriv_eq_ddc K hF hX hY, ddc_neg, e]
      constructor <;> intro h <;> linarith
  refine ⟨fun h X Y hX hY x => (key X Y hX hY x).1 (h x _ _), fun h x X Y => ?_⟩
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_vectorField_eq (𝓡 m) X
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_vectorField_eq (𝓡 m) Y
  exact (key X Y hX hY x).2 (h X Y hX hY x)

/-- **The two forms of the Ricci potential.** -/
theorem isKahlerPotential_iff (hc : 0 < c) (hγ : ∀ x X Y, γ.inner x X Y = c * Ω x X (K.J x Y))
    (vol : Manifold.LiouvilleMeasure (𝓡 m) Ω)
    {ric : Π x : M, TangentSpace (𝓡 m) x →L[ℝ] TangentSpace (𝓡 m) x →L[ℝ] ℝ}
    (hric : Manifold.IsRicciForm K ric) {n l : ℕ} (hl : n * c = l)
    {η : M → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hη : ∀ x X Y, η x X Y = -(c * Ω x X Y)) {F : M → ℝ} :
    IsKahlerPotential γ K.J η n F ↔
      Integrable (-F) vol.μ ∧ Manifold.IsRicciPotential K vol l ric (-F) := by
  have h1 : ENNReal.ofReal √(c ^ m) ≠ 0 := by
    have : 0 < √(c ^ m) := by positivity
    simpa using this
  have h2 : Integrable F (Riemannian.volumeMeasure γ) ↔ Integrable (-F) vol.μ := by
    rw [volumeMeasure_eq K hc hγ vol, integrable_smul_measure h1 ENNReal.ofReal_ne_top,
      integrable_neg_iff]
  have h3 : ∫ x, F x ∂(Riemannian.volumeMeasure γ) = 0 ↔ ∫ x, (-F) x ∂vol.μ = 0 := by
    have : √(c ^ m) ≠ 0 := by positivity
    simp only [volumeMeasure_eq K hc hγ vol, integral_smul_measure, Pi.neg_apply, integral_neg,
      neg_eq_zero, smul_eq_mul, mul_eq_zero, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), this,
      false_or]
  have h4 : ∀ x (X Y : TangentSpace (𝓡 m) x), η x X Y = γ.inner x X (K.J x Y) := fun x X Y => by
    refine (hη x X Y).trans ?_
    rw [hγ, K.J_J, map_neg, mul_neg]
  constructor
  · rintro ⟨hF, hi, h0, h⟩
    exact ⟨h2.1 hi, hric, hF.neg, h3.1 h0,
      (ricciTensor_eq_iff hγ hric hl hη hF).1 fun x X Y => (h x X Y).2⟩
  · rintro ⟨hi, -, hF, h0, h⟩
    have hF' : ContMDiff (𝓡 m) 𝓘(ℝ) ∞ F := by simpa using hF.neg
    exact ⟨hF', h2.2 hi, h3.2 h0, fun x X Y =>
      ⟨h4 x X Y, (ricciTensor_eq_iff hγ hric hl hη hF').2 h x X Y⟩⟩

end Manifold

end FurtherNotions.ExplicitFormula

end
