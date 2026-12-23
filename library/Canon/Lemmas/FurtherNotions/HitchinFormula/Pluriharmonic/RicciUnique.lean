/-
The Ricci potentials of the moduli space of genus two are unique.
-/
import Canon.Lemmas.FurtherNotions.HitchinFormula.Pluriharmonic.AbelianIntegral
import Canon.Lemmas.FurtherNotions.HitchinFormula.Pluriharmonic.Constant
import Canon.Lemmas.FurtherNotions.HitchinFormula.SecondCountable
import Canon.Lemmas.FurtherNotions.HitchinOperator.RicciPotential

/-!
# The Ricci potentials of the moduli space of genus two

Two Ricci potentials of the moduli space for `(2, 2, 0)` with one complex structure differ by an
integrable function without Levi form.  This is constant, and the averages are zero, so the
potentials agree.

## Main results

* `FurtherNotions.HitchinFormula.eq_of_areRicciPotentials`
-/

open FlatConnection FurtherTheory.Faithful MeasureTheory QuantumRep.SUn
open scoped ContDiff Manifold MatrixGroups

noncomputable section

namespace FurtherNotions.HitchinFormula

/-- **The Ricci potentials** of the moduli space for `(2, 2, 0)` are unique. -/
theorem eq_of_areRicciPotentials {Q : QuantumModuli 2 2 0}
    {F F' : (SurfaceGroupExtension 2 →* SL(2, ℝ)) → irreducibleModuli 2 2 0 → ℝ}
    (hF : Q.AreRicciPotentials F) (hF' : Q.AreRicciPotentials F')
    {h : SurfaceGroupExtension 2 →* SL(2, ℝ)} (hh : IsTeichmullerPoint h) : F h = F' h := by
  let := Q.charted
  let := Q.isManifold
  let : MeasurableSpace (irreducibleModuli 2 2 0) := borel _
  have : BorelSpace (irreducibleModuli 2 2 0) := ⟨rfl⟩
  have := secondCountableTopology_moduli (g := 2) (n := 2) (d := 0)
  obtain ⟨K, vol, ric, hK, hi, hR⟩ := hF h hh
  obtain ⟨K', vol', ric', hK', hi', hR'⟩ := hF' h hh
  have h0' := hR'.integral_eq_zero
  rw [← HitchinOperator.liouvilleMeasure_eq vol vol'] at hi' h0'
  obtain ⟨H, hH⟩ : ∃ H : irreducibleModuli 2 2 0 → ℝ, ∀ m, H m = 2 * F h m - 2 * F' h m :=
    ⟨_, fun _ => rfl⟩
  have hHs : ContMDiff (𝓡 (moduliDim 2 2)) 𝓘(ℝ) ∞ H := by
    rw [funext hH]
    exact (contMDiff_const.mul hR.contMDiff).sub (contMDiff_const.mul hR'.contMDiff)
  have hHi : Integrable H vol.μ := by
    rw [funext hH]
    exact (hi.const_mul 2).sub (hi'.const_mul 2)
  have h0 : ∫ m, H m ∂vol.μ = 0 := by
    simp only [hH]
    rw [integral_sub (hi.const_mul 2) (hi'.const_mul 2), integral_const_mul, integral_const_mul,
      hR.integral_eq_zero, h0', mul_zero, sub_zero]
  have hmin : IsAbelianIntegrable (fun m => min (Function.extend Subtype.val H 0 m) 0) := by
    have h1 := isAbelianIntegrable_of_integrable Q vol (F := fun m => min (H m) 0)
      (hHs.continuous.min continuous_const) (hHi.inf (integrable_zero _ _ _))
    rwa [show (Function.extend Subtype.val (fun m => min (H m) 0) 0 :
      SpecialUnitaryModuli 2 2 0 → ℝ) = fun m => min (Function.extend Subtype.val H 0 m) 0 from
        funext fun m => by
          rw [Function.apply_extend (fun x : ℝ => min x 0)]
          congr 1
          simp [Function.comp_def, Pi.zero_def]] at h1
  have hlevi : ∀ m : irreducibleModuli 2 2 0, ∃ (r : ℕ)
      (c : OpenPartialHomeomorph (irreducibleModuli 2 2 0) (Fin r → ℂ)), m ∈ c.source ∧
      IsHolomorphicChart (𝓡 (moduliDim 2 2)) (Q.complexStructure h hh) c ∧
        levi (fun y => H (c.symm y)) (c m) = 0 := fun m => by
    obtain ⟨c, hm, hc⟩ := HitchinOperator.exists_moduliChart (Q := Q) (r := 3) rfl hh m
    refine ⟨3, c, hm, hc, ?_⟩
    have hz := c.map_source hm
    have hp := hc.isHolomorphicParam hz
    have hkf := isKahlerForm_form Q hh
    have h1 := HitchinOperator.levi_logDensity_of_isRicciPotential (K := K) (c := c) (Ω₀ := Q.form)
      (by rw [hK]; exact hc) (by rw [hK]; exact hkf) (fun _ _ _ => rfl) hz hR
    have h2 := HitchinOperator.levi_logDensity_of_isRicciPotential (K := K') (c := c) (Ω₀ := Q.form)
      (by rw [hK']; exact hc) (by rw [hK']; exact hkf) (fun _ _ _ => rfl) hz hR'
    have h3 : ContDiffAt ℝ ∞ (fun y => H (c.symm y)) (c m) := ((hHs (c.symm (c m))).comp (c m)
      (hc.contMDiffOn_symm.contMDiffAt (c.open_target.mem_nhds hz))).contDiffAt
    have h5 : ContMDiff (𝓡 (moduliDim 2 2)) 𝓘(ℝ) ∞ fun x => 2 * F' h x :=
      contMDiff_const.mul hR'.contMDiff
    have h4 : logDensity (𝓡 (moduliDim 2 2)) Q.form (fun x => 2 * F h x) c.symm = fun y =>
        logDensity (𝓡 (moduliDim 2 2)) Q.form (fun x => 2 * F' h x) c.symm y + H (c.symm y) :=
      funext fun y => by
        simp only [logDensity, hH]
        ring
    rw [← h2, h4, levi_add (hkf.contDiffAt_logDensity h5 hp) h3] at h1
    exact left_eq_add.1 h1.symm
  obtain ⟨a, ha⟩ := exists_forall_eq_of_levi_eq_zero Q hh hHs hlevi hmin
  funext m
  have : Nonempty (irreducibleModuli 2 2 0) := ⟨m⟩
  have ha0 : a = 0 := by
    rw [funext ha] at hHi
    refine (integrable_const_iff.1 hHi).elim id fun hfin => ?_
    simp only [ha, integral_const, smul_eq_mul] at h0
    exact (mul_eq_zero.1 h0).resolve_left (ENNReal.toReal_ne_zero.2
      ⟨HitchinOperator.measure_univ_ne_zero_of_symplecticForm K.symplecticForm_apply vol,
        measure_ne_top _ _⟩)
  have h1 := ha m
  rw [hH, ha0] at h1
  linarith

end FurtherNotions.HitchinFormula
