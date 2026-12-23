/-
The Ricci potentials of the moduli space.
-/
import Canon.Lemmas.Analysis.ParametricManifoldIntegral
import Canon.Lemmas.FurtherTheory.Faithful.Charts.HolomorphicFamilies
import Canon.Lemmas.FurtherTheory.Faithful.ComplexStructure.Quantum
import Canon.Lemmas.FurtherTheory.Faithful.Operator.Data
import Canon.Lemmas.FurtherTheory.Faithful.Operator.InvariantDensity
import Canon.Lemmas.FurtherTheory.Faithful.Relator.Moduli
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.QuantumDensity
import Canon.Lemmas.FurtherTheory.Faithful.Rigidity.HolomorphicCoordinates
import Canon.Lemmas.FurtherNotions.HitchinOperator.DensityUnique
import Canon.Lemmas.FurtherNotions.HitchinOperator.Volume
import Canon.QuantumRep.SUn.HitchinConnection

/-!
# The Ricci potentials of the moduli space

Twice the Ricci potentials of a closed moduli space are the logarithms of the densities with a given
multiple of the Kähler form as Levi form, up to constants.

## Main results

* `FurtherNotions.HitchinOperator.exists_two_mul_eq_add`
* `FurtherNotions.HitchinOperator.eq_of_areRicciPotentials_of_closed`: they are unique.
-/

open FlatConnection QuantumRep.SUn FurtherTheory.Faithful
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace FurtherNotions.HitchinOperator

variable {g n N r : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {C : TeichmullerCoordinates g N}

/-- At every point of the moduli space there is a holomorphic chart. -/
theorem exists_moduliChart (hr : moduliDim g n = 2 * r) {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) (m : irreducibleModuli g n d) :
    letI := Q.charted
    ∃ c : OpenPartialHomeomorph (irreducibleModuli g n d) (Fin r → ℂ), m ∈ c.source ∧
      IsHolomorphicChart (𝓡 (moduliDim g n)) (Q.complexStructure h hh) c := by
  let := Q.charted
  let := Q.isManifold
  exact exists_isHolomorphicChart (HasHolomorphicCoordinates.hasHolomorphicFunctionsAt
    (hasHolomorphicFamilies_charted Q.toPrequantumModuli).hasHolomorphicCoordinates hh m)
      (finrank_euclideanSpace_fin.trans hr)

/-- **Twice the Ricci potentials** of a closed moduli space are the logarithms of densities, up to
constants. -/
theorem exists_two_mul_eq_add (hirr : irreducibleModuli g n d = Set.univ)
    (hr : moduliDim g n = 2 * r)
    {F : (SurfaceGroupExtension g →* SL(2, ℝ)) → irreducibleModuli g n d → ℝ}
    (hF : Q.AreRicciPotentials F) {φ : EuclideanSpace ℝ (Fin N) → irreducibleModuli g n d → ℝ}
    (hφ : IsDensityFamily Q C r φ) {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) : ∃ a, ∀ m, 2 * F h m = φ (C.coord h) m + a := by
  let := Q.charted
  let := Q.isManifold
  let : MeasurableSpace (irreducibleModuli g n d) := borel _
  have : BorelSpace (irreducibleModuli g n d) := ⟨rfl⟩
  have := t2Space_moduli (g := g) (n := n) (d := d)
  have := connectedSpace_irreducibleModuli Q.two_le_genus Q.rank_pos hirr
  have : CompactSpace (irreducibleModuli g n d) :=
    isCompact_iff_compactSpace.1 (hirr ▸ (compactSpace_moduli (g := g) (n := n) (d := d)).1)
  obtain ⟨K, vol, ric, hK, -, hF⟩ := hF h hh
  have hK' : (fun m => K.J m) = fun m => (Q.complexStructureData h hh m).1 := hK
  have hJ : (fun m => ⇑(K.J m)) = Q.complexStructure h hh := by
    rw [hK]
    rfl
  have h1 : IsKahlerForm (𝓡 (moduliDim g n)) (fun m => K.J m) Q.form := by
    rw [hK']
    exact isKahlerForm_form Q hh
  have h2 := complexStructure_eq_lift (C := C) (fun h h' e => complexStructure_congr Q e) hh
  refine exists_forall_eq_add_of_levi_logDensity (K := K) (r := r) h1
    (contMDiff_const.mul hF.contMDiff)
    (hφ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)) fun m => ?_
  obtain ⟨c, hm, hc⟩ := exists_moduliChart (Q := Q) hr hh m
  have hc' : IsHolomorphicChart (𝓡 (moduliDim g n)) (fun m => K.J m) c := by
    rw [hJ]
    exact hc
  refine ⟨c, hm, hc', ?_⟩
  rw [levi_logDensity_of_isRicciPotential hc' h1 (fun _ _ _ => rfl) (c.map_source hm) hF]
  refine (hφ.levi_logDensity (C.coord h) c.symm (c m) ?_).symm
  rw [← funext h2]
  exact hc.isHolomorphicParam (c.map_source hm)

/-- Functions of the parameter alone can be added to the logarithms of the densities. -/
theorem isDensityFamily_add {φ : EuclideanSpace ℝ (Fin N) → irreducibleModuli g n d → ℝ}
    (hφ : IsDensityFamily Q C r φ) {a : EuclideanSpace ℝ (Fin N) → ℝ} (ha : ContDiff ℝ ∞ a) :
    IsDensityFamily Q C r fun y m => a y + φ y m where
  contMDiff := by
    let := Q.charted
    exact (ha.contMDiff.comp contMDiff_fst).add hφ.contMDiff
  levi_logDensity y τ z hz := by
    let := Q.charted
    rw [← hφ.levi_logDensity y τ z hz, ← levi_const_add (a y) (φ := logDensity _ _ (φ y) τ)]
    congr 1
    funext w
    simp only [logDensity]
    ring

/-- **The Ricci potentials** of a closed moduli space are halves of the logarithms of a smooth
family of densities that the twists preserve. -/
theorem exists_isDensityFamily_two_mul (C : TeichmullerCoordinates g N)
    (hirr : irreducibleModuli g n d = Set.univ) (hr : moduliDim g n = 2 * r)
    {F : (SurfaceGroupExtension g →* SL(2, ℝ)) → irreducibleModuli g n d → ℝ}
    (hF : Q.AreRicciPotentials F) : ∃ φ, IsDensityFamily Q C r φ ∧
      (∀ y χ m, φ y (twistModuli χ m) = φ y m) ∧
        ∀ h, IsTeichmullerPoint h → ∀ m, 2 * F h m = φ (C.coord h) m := by
  let := Q.charted
  let := Q.isManifold
  let : MeasurableSpace (irreducibleModuli g n d) := borel _
  have : BorelSpace (irreducibleModuli g n d) := ⟨rfl⟩
  have := connectedSpace_irreducibleModuli Q.two_le_genus Q.rank_pos hirr
  have : CompactSpace (irreducibleModuli g n d) :=
    isCompact_iff_compactSpace.1 (hirr ▸ (compactSpace_moduli (g := g) (n := n) (d := d)).1)
  obtain ⟨φ, hφ⟩ := exists_isDensityFamily (Q := Q) hirr C hr
  obtain ⟨φ, hφ, hφχ⟩ := hφ.exists_invariant
  -- the means of the densities
  obtain ⟨K, vol, -, -, -, -⟩ := hF _ (C.isTeichmullerPoint_lift 0)
  have := isFiniteMeasure_of_symplecticForm K.symplecticForm_apply vol
  have hV : vol.μ.real Set.univ ≠ 0 := ENNReal.toReal_ne_zero.2
    ⟨measure_univ_ne_zero_of_symplecticForm K.symplecticForm_apply vol,
      MeasureTheory.measure_ne_top _ _⟩
  obtain ⟨a, ha⟩ : ∃ a : EuclideanSpace ℝ (Fin N) → ℝ, ∀ y,
      a y = -(vol.μ.real Set.univ)⁻¹ * ∫ m, φ y m ∂vol.μ := ⟨_, fun _ => rfl⟩
  have has : ContDiff ℝ ∞ a := by
    have h1 := ParametricManifoldIntegral.contDiffOn_integral (μ := vol.μ) (w := fun _ => 1)
      isOpen_univ continuous_const hφ.contMDiff.contMDiffOn
    simp only [one_smul] at h1
    rw [funext ha]
    exact contDiff_const.mul (contDiffOn_univ.1 h1)
  refine ⟨_, isDensityFamily_add hφ has, fun y χ m => ?_, fun h hh m => ?_⟩
  · exact congrArg (a y + ·) (hφχ y χ m)
  · obtain ⟨b, hb⟩ := exists_two_mul_eq_add hirr hr hF hφ hh
    obtain ⟨K', vol', ric, hK, hint, hric⟩ := hF h hh
    have h1 : ∫ m, φ (C.coord h) m + b ∂vol.μ = 0 := by
      simp only [← hb]
      rw [liouvilleMeasure_eq vol vol', MeasureTheory.integral_const_mul, hric.integral_eq_zero,
        mul_zero]
    have h2 : Continuous (φ (C.coord h)) :=
      (hφ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)).continuous
    rw [MeasureTheory.integral_add (h2.integrable_of_hasCompactSupport (.of_compactSpace _))
      (MeasureTheory.integrable_const b), MeasureTheory.integral_const, smul_eq_mul] at h1
    have h3 : b = a (C.coord h) := by
      rw [ha]
      field_simp
      linarith
    exact (hb m).trans ((add_comm _ _).trans (congrArg (· + _) h3))

/-- **The Ricci potentials** of a closed moduli space are unique. -/
theorem eq_of_areRicciPotentials_of_closed (C : TeichmullerCoordinates g N)
    (hirr : irreducibleModuli g n d = Set.univ) (hr : moduliDim g n = 2 * r)
    {F F' : (SurfaceGroupExtension g →* SL(2, ℝ)) → irreducibleModuli g n d → ℝ}
    (hF : Q.AreRicciPotentials F) (hF' : Q.AreRicciPotentials F')
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h) : F h = F' h := by
  let := Q.charted
  let := Q.isManifold
  let : MeasurableSpace (irreducibleModuli g n d) := borel _
  have : BorelSpace (irreducibleModuli g n d) := ⟨rfl⟩
  obtain ⟨φ, hφ, -, hFφ⟩ := exists_isDensityFamily_two_mul C hirr hr hF
  obtain ⟨a, ha⟩ := exists_two_mul_eq_add hirr hr hF' hφ hh
  obtain ⟨K, vol, ric, -, hi, hR⟩ := hF h hh
  obtain ⟨K', vol', ric', -, -, hR'⟩ := hF' h hh
  have := connectedSpace_irreducibleModuli Q.two_le_genus Q.rank_pos hirr
  have : CompactSpace (irreducibleModuli g n d) :=
    isCompact_iff_compactSpace.1 (hirr ▸ (compactSpace_moduli (g := g) (n := n) (d := d)).1)
  have := isFiniteMeasure_of_symplecticForm K.symplecticForm_apply vol
  have hV : vol.μ.real Set.univ ≠ 0 := ENNReal.toReal_ne_zero.2
    ⟨measure_univ_ne_zero_of_symplecticForm K.symplecticForm_apply vol,
      MeasureTheory.measure_ne_top _ _⟩
  have h1 : ∀ m, F' h m = F h m + 2⁻¹ * a := fun m => by linarith [ha m, hFφ h hh m]
  have h2 : ∫ m, F' h m ∂vol.μ = 0 := by
    rw [liouvilleMeasure_eq vol vol']
    exact hR'.integral_eq_zero
  simp only [h1] at h2
  rw [MeasureTheory.integral_add hi (MeasureTheory.integrable_const _), hR.integral_eq_zero,
    zero_add, MeasureTheory.integral_const, smul_eq_mul] at h2
  funext m
  rw [h1, (mul_eq_zero.1 h2).resolve_left hV, add_zero]

end FurtherNotions.HitchinOperator

end
