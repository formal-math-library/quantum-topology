/-
The Ricci potentials of a moduli space for the form and for the metric in Hitchin's formula.
-/
import Canon.Lemmas.FurtherNotions.ExplicitFormula.HitchinForm
import Canon.Lemmas.FurtherNotions.ExplicitFormula.Potential
import Canon.Lemmas.FurtherNotions.HitchinFormula.Pluriharmonic.RicciUnique
import Canon.Lemmas.FurtherNotions.HitchinOperator.RicciExists

/-!
# The Ricci potentials of a moduli space

The form `η` in Hitchin's formula is a negative multiple of the curvature form of the prequantum
line bundle, and `η = γ(·, J·)` for a metric `γ`.  A function is the Ricci potential of this metric
if and only if its negative is that of the complex structure for the curvature form.

## Main results

* `FurtherNotions.ExplicitFormula.isKahlerPotential_iff_hasRicciPotential`
* `FurtherNotions.ExplicitFormula.exists_hitchinMetric`
-/

open Bundle FurtherTheory.Faithful FlatConnection MeasureTheory QuantumRep.SUn
open scoped Manifold ContDiff MatrixGroups Real

noncomputable section

namespace FurtherNotions.ExplicitFormula

variable {g n : ℕ} {d : ZMod n} (Q : QuantumModuli g n d)
  {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h)

/-- **The metric in Hitchin's formula** exists. -/
theorem exists_hitchinMetric :
    letI := Q.charted
    letI := Q.isManifold
    ∃ γ : ContMDiffRiemannianMetric (𝓡 (moduliDim g n)) ∞ (EuclideanSpace ℝ (Fin (moduliDim g n)))
        (fun m : irreducibleModuli g n d => TangentSpace (𝓡 (moduliDim g n)) m),
      ∀ m X Y, Q.hitchinForm m X Y = γ.inner m X (Q.J h hh m Y) := by
  let := Q.charted
  let := Q.isManifold
  have : T2Space (SpecialUnitaryModuli g n d) := t2Space_moduli
  obtain ⟨K, hK, -⟩ := HitchinOperator.exists_isRicciForm_moduli Q rfl hh
  have hc : (0 : ℝ) < (ampleMultiple n d : ℝ)⁻¹ := inv_pos.2 (by linarith [ampleMultiple_pos Q])
  obtain ⟨γ, hγ⟩ := exists_metric K hc
  refine ⟨γ, fun m (X Y : TangentSpace (𝓡 (moduliDim g n)) m) =>
    (hitchinForm_eq Q m X Y).trans ?_⟩
  rw [← hK, hγ, K.J_J, map_neg, mul_neg]
  rfl

/-- The metric in Hitchin's formula is a multiple of that of the curvature form. -/
theorem hitchinMetric_apply {γ : letI := Q.charted
      letI := Q.isManifold
      ContMDiffRiemannianMetric (𝓡 (moduliDim g n)) ∞ (EuclideanSpace ℝ (Fin (moduliDim g n)))
        (fun m : irreducibleModuli g n d => TangentSpace (𝓡 (moduliDim g n)) m)}
    (hγ : letI := Q.charted
      letI := Q.isManifold
      ∀ m X Y, Q.hitchinForm m X Y = γ.inner m X (Q.J h hh m Y))
    (K : letI := Q.charted
      letI := Q.isManifold
      Manifold.KahlerStructure (𝓡 (moduliDim g n)) fun m => (2 * π) • Q.symplecticForm m)
    (hK : letI := Q.charted
      letI := Q.isManifold
      K.J = Q.J h hh) :
    letI := Q.charted
    letI := Q.isManifold
    ∀ m X Y, γ.inner m X Y =
      (ampleMultiple n d : ℝ)⁻¹ * ((2 * π) • Q.symplecticForm m) X (K.J m Y) := by
  let := Q.charted
  let := Q.isManifold
  intro m X Y
  have h1 := (hγ m X (-K.J m Y)).symm.trans (hitchinForm_eq Q m X (-K.J m Y))
  rw [← hK, map_neg, K.J_J, neg_neg] at h1
  have h2 : Q.form m X (-K.J m Y) = -Q.symplecticForm m X (K.J m Y) := map_neg _ _
  exact h1.trans ((congrArg (fun x => -((ampleMultiple n d : ℝ)⁻¹ * (2 * π * x))) h2).trans
    ((by intro a b c; ring : ∀ a b c : ℝ, -(a * (b * -c)) = a * (b * c)) _ _ _))

/-- **The Ricci potentials for the metric in Hitchin's formula** are, up to their signs, those for
the curvature form. -/
theorem isKahlerPotential_iff_hasRicciPotential {F : irreducibleModuli g n d → ℝ}
    {γ : letI := Q.charted
      letI := Q.isManifold
      ContMDiffRiemannianMetric (𝓡 (moduliDim g n)) ∞ (EuclideanSpace ℝ (Fin (moduliDim g n)))
        (fun m : irreducibleModuli g n d => TangentSpace (𝓡 (moduliDim g n)) m)}
    (hγ : letI := Q.charted
      letI := Q.isManifold
      ∀ m X Y, Q.hitchinForm m X Y = γ.inner m X (Q.J h hh m Y)) :
    letI := Q.charted
    letI := Q.isManifold
    letI : MeasurableSpace (irreducibleModuli g n d) := borel _
    haveI : BorelSpace (irreducibleModuli g n d) := ⟨rfl⟩
    IsKahlerPotential γ (Q.J h hh) Q.hitchinForm n F ↔ HasRicciPotential (𝓡 (moduliDim g n))
      Q.symplecticForm (Q.J h hh) (ricciConstant n d) (-F) := by
  let := Q.charted
  let := Q.isManifold
  let : MeasurableSpace (irreducibleModuli g n d) := borel _
  have : BorelSpace (irreducibleModuli g n d) := ⟨rfl⟩
  have : T2Space (SpecialUnitaryModuli g n d) := t2Space_moduli
  have := HitchinFormula.secondCountableTopology_moduli (g := g) (n := n) (d := d)
  have ha : (0 : ℝ) < ampleMultiple n d := by linarith [ampleMultiple_pos Q]
  have hn : (ampleMultiple n d : ℝ) * ricciConstant n d = n := by
    exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left n d.val)
  have hl : n * (ampleMultiple n d : ℝ)⁻¹ = ricciConstant n d := by
    rw [← hn]
    field_simp
  have key : ∀ (K : Manifold.KahlerStructure (𝓡 (moduliDim g n))
        fun m => (2 * π) • Q.symplecticForm m) (vol : Manifold.LiouvilleMeasure
          (𝓡 (moduliDim g n)) fun m => (2 * π) • Q.symplecticForm m) ric,
      K.J = Q.J h hh → Manifold.IsRicciForm K ric →
        (IsKahlerPotential γ (Q.J h hh) Q.hitchinForm n F ↔ Integrable (-F) vol.μ ∧
          Manifold.IsRicciPotential K vol (ricciConstant n d) ric (-F)) :=
    fun K vol ric hK hric => by
      rw [← hK]
      exact isKahlerPotential_iff (inv_pos.2 ha) (hitchinMetric_apply Q hh hγ K hK) vol hric hl
        (hitchinForm_eq Q)
  constructor
  · intro h
    obtain ⟨K, hK, ric, hric⟩ := HitchinOperator.exists_isRicciForm_moduli Q rfl hh
    obtain ⟨vol⟩ := Manifold.nonempty_liouvilleMeasure (I := 𝓡 (moduliDim g n))
      (Ω := fun m : irreducibleModuli g n d => (2 * π) • Q.symplecticForm m)
    obtain ⟨h1, h2⟩ := (key K vol ric hK hric).1 h
    exact ⟨K, vol, ric, hK, h1, h2⟩
  · rintro ⟨K, vol, ric, hK, hi, hric⟩
    exact (key K vol ric hK hric.isRicciForm).2 ⟨hi, hric⟩

end FurtherNotions.ExplicitFormula

end
