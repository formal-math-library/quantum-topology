/-
Hitchin's explicit formula on the moduli space of rank two and genus two.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.FrameFamily
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.ModuliTensor
import Canon.Lemmas.FurtherNotions.HitchinOperator.FormulaOperator
import Canon.Lemmas.FurtherNotions.HitchinOperator.GenusTwo.ConePotential
import Canon.Lemmas.FurtherNotions.HitchinOperator.GenusTwo.ConeSymmetry
import Canon.Lemmas.FurtherNotions.HitchinOperator.GenusTwo.ConeTwist
import Canon.Lemmas.FurtherNotions.HitchinOperator.GenusTwo.Formula
import Canon.Lemmas.FurtherNotions.HitchinOperator.GenusTwo.LocalSections
import Canon.Lemmas.FurtherNotions.HitchinOperator.Proofs.ConeMean
import Canon.Lemmas.FurtherNotions.HitchinOperator.Proofs.TurnedDirections

/-!
# Hitchin's explicit formula in genus two

The moduli space for `(2, 2, 0)` is singular.  Its Ricci potentials are given by the densities of
homogeneous coordinates and depend smoothly on the complex structure.  So the operators that
Hitchin's explicit formula makes out of them have the properties that characterise the projective
Hitchin connection.

## Main results

* `FurtherNotions.HitchinOperator.contMDiff_two_mul_potential`: the potentials are smooth.
* `FurtherNotions.HitchinOperator.exists_isCoordinateFormula_genusTwo`: the operators.
-/

open FurtherTheory.Faithful FlatConnection MeasureTheory QuantumRep.SUn
open scoped ContDiff Manifold MatrixGroups

noncomputable section

namespace FurtherNotions.HitchinOperator

variable {N : ℕ} {Q : QuantumModuli 2 2 0} (C : TeichmullerCoordinates 2 N)
  {F : (SurfaceGroupExtension 2 →* SL(2, ℝ)) → irreducibleModuli 2 2 0 → ℝ}

/-- **The Ricci potentials depend smoothly on the complex structure.** -/
theorem contMDiff_two_mul_potential (hFr : Q.AreRicciPotentials F) : letI := Q.charted
    ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin N)).prod (𝓡 (moduliDim 2 2))) 𝓘(ℝ) ∞
      fun q : EuclideanSpace ℝ (Fin N) × irreducibleModuli 2 2 0 => 2 * F (C.lift q.1) q.2 := by
  let := Q.charted
  let := Q.isManifold
  let : MeasurableSpace (irreducibleModuli 2 2 0) := borel _
  have : BorelSpace (irreducibleModuli 2 2 0) := ⟨rfl⟩
  have := HitchinFormula.secondCountableTopology_moduli (g := 2) (n := 2) (d := 0)
  rintro ⟨y₀, x₀⟩
  have : Nonempty (irreducibleModuli 2 2 0) := ⟨x₀⟩
  obtain ⟨V, hV, Z, q, hF⟩ := exists_isHitchinFrame_genusTwo Q C y₀
  obtain ⟨K, vol, -, -, -, -⟩ := hFr _ (C.isTeichmullerPoint_lift y₀)
  obtain ⟨b, hb⟩ : ∃ b : EuclideanSpace ℝ (Fin N) → ℝ, ∀ y,
    (∫ x, coneDensity Z y x ∂vol.μ) / vol.μ.real Set.univ = b y := ⟨_, fun _ => rfl⟩
  have h1 : ∀ y ∈ V, ∀ x, 2 * F (C.lift y) x = coneDensity Z y x - b y := fun y hy x => by
    obtain ⟨a, ha⟩ := exists_two_mul_eq_coneDensity_add hF hy hFr
    obtain ⟨K', vol', ric, -, -, hric⟩ := hFr _ (C.isTeichmullerPoint_lift y)
    obtain ⟨hfin, hi⟩ := integrable_coneDensity hF hy vol
    have h2 : ∫ x, 2 * F (C.lift y) x ∂vol.μ = 0 := by
      rw [liouvilleMeasure_eq vol vol', integral_const_mul, hric.integral_eq_zero, mul_zero]
    have h3 : vol.μ.real Set.univ ≠ 0 := ENNReal.toReal_ne_zero.2
      ⟨measure_univ_ne_zero_of_symplecticForm K.symplecticForm_apply vol, measure_ne_top _ _⟩
    simp only [ha] at h2
    rw [integral_add hi (integrable_const a), integral_const, smul_eq_mul] at h2
    rw [ha, ← hb, sub_eq_add_neg, add_right_inj, ← neg_div, eq_div_iff h3]
    linarith
  have h2 : ContDiffAt ℝ ∞ b y₀ := by
    simp only [← funext hb]
    exact (contDiffAt_integral_coneDensity hF hV vol).div_const _
  refine ((contMDiffAt_coneDensity hF hV rfl x₀).sub
    (h2.contMDiffAt.comp (y₀, x₀) contMDiffAt_fst)).congr_of_eventuallyEq ?_
  filter_upwards [(hF.isOpen.preimage continuous_fst).mem_nhds
    (show (y₀, x₀).1 ∈ V from hV)] with q hq using h1 q.1 hq q.2

/-- **The operators of Hitchin's formula** have the properties of the operators of Hitchin's
connection. -/
theorem exists_isCoordinateFormula_genusTwo (k : ℕ+) (hFr : Q.AreRicciPotentials F) :
    ∃ (r : ℕ) (H : Fin r → irreducibleModuli 2 2 0 → ℝ)
      (X Y : Fin r → irreducibleModuli 2 2 0 → EuclideanSpace ℝ (Fin (moduliDim 2 2)))
      (W : Fin r → Π p : IrrTotal Q, TangentSpace (𝓡 (moduliDim 2 2 + 1)) p)
      (φ : EuclideanSpace ℝ (Fin N) → irreducibleModuli 2 2 0 → ℝ)
      (ψ : EuclideanSpace ℝ (Fin N) → Fin N → irreducibleModuli 2 2 0 → ℂ),
        IsCoordinateFormula Q C k F H X Y W φ ψ := by
  let := Q.charted
  let := Q.isManifold
  obtain ⟨r, H, hH, h0, hσ⟩ := exists_functions_twistModuli Q
  obtain ⟨X, Y, W, hfr⟩ := exists_isHamiltonianFrame Q hH h0
  obtain ⟨R, hR, hRJ⟩ := exists_turned_directions Q C fun y v hv =>
    exists_sum_coordVariation_ne_zero Q C y hv
  have hφ := contMDiff_two_mul_potential C hFr
  obtain ⟨φ, hφF⟩ : ∃ φ : EuclideanSpace ℝ (Fin N) → irreducibleModuli 2 2 0 → ℝ,
    ∀ y x, 2 * F (C.lift y) x = φ y x := ⟨_, fun _ _ => rfl⟩
  simp only [hφF] at hφ
  obtain ⟨δ, hδ⟩ : ∃ δ : EuclideanSpace ℝ (Fin N) → Fin N → irreducibleModuli 2 2 0 → ℝ, ∀ y a x,
    deriv (fun τ : ℝ => φ (y + τ • EuclideanSpace.single a 1) x) 0 = δ y a x :=
    ⟨_, fun _ _ _ => rfl⟩
  have hδs : ∀ a, ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin N)).prod (𝓡 (moduliDim 2 2))) 𝓘(ℝ) ∞
      fun q : EuclideanSpace ℝ (Fin N) × irreducibleModuli 2 2 0 => δ q.1 a q.2 := fun a => by
    simpa only [hδ] using contMDiff_lineDeriv_family hφ (EuclideanSpace.single a 1)
  have hφχ : ∀ y χ x, φ y (twistModuli χ x) = φ y x := fun y χ x => by
    obtain ⟨V, hV, Z, q, hF⟩ := exists_isHitchinFrame_genusTwo Q C y
    obtain ⟨b, hb⟩ := exists_two_mul_eq_coneDensity_add hF hV hFr
    rw [← hφF, ← hφF, hb, hb, coneDensity_twistModuli hF hV]
  obtain ⟨ψ, hψ⟩ : ∃ ψ : EuclideanSpace ℝ (Fin N) → Fin N → irreducibleModuli 2 2 0 → ℂ, ∀ y i x,
    δ y i x - Complex.I * ∑ j, (R y i j : ℂ) * δ y j x = ψ y i x := ⟨_, fun _ _ _ => rfl⟩
  have hJ := contMDiff_complexStructure_dual (C := C) hfr
  have hD := differentiable_complexStructure hfr hJ
  have key : ∀ y i, ∃ (U : (IrrTotal Q → ℂ) → IrrTotal Q → ℂ) (a : ℂ),
      IsCoordinateOperator Q C k y i U ∧
        ∀ s ∈ Q.verlindeFibre k (C.lift y) (C.isTeichmullerPoint_lift y), ∀ p,
          moduliOperator Q C X Y W φ ψ k y i s p = U s p + a * s p := fun y i => by
    obtain ⟨V, hV, Z, q, hF⟩ := exists_isHitchinFrame_genusTwo Q C y
    have hφZ : ∀ y ∈ V, ∃ b, ∀ x, φ y x = coneDensity Z y x + b := fun y hy => by
      simp only [← hφF]
      exact exists_two_mul_eq_coneDensity_add hF hy hFr
    obtain ⟨b, hb⟩ := hφZ y hV
    obtain ⟨κ, hκ⟩ := exists_derivative_eq_add hF hφ hφZ hV (hRJ y i)
    obtain ⟨c, hc⟩ := hF.exists_const_genusTwo hV i
    refine ⟨_, -(k * (((4 : ℕ) + k) * c + κ / 4) / (k + Nat.gcd 2 (0 : ZMod 2).val)),
      hF.isCoordinateOperator rfl hD hV k i, fun s hs p => ?_⟩
    rw [moduliOperator_coneDensity hfr hF hV rfl rfl hs i hc hb (κ := κ) (by
      rw [← hψ, ← hκ]
      simp only [hδ]), sub_eq_add_neg, ← neg_mul]
  refine ⟨r, H, X, Y, W, φ, ψ, ⟨hfr, hφ, fun h hh x => ?_, fun y v w hvw x => ?_⟩,
    isCoordinateFamily_moduliOperator hfr hJ hφ (fun i => ?_) (fun y i => ?_) (fun y i s hs => ?_)
      fun y i χ Ψ => ?_⟩
  · rw [potential_eq_lift C hFr hh, hφF]
  · -- the turned tangent vector is unique
    have hw : w = fun j => ∑ i, v i * R y i j := by
      by_contra hne
      obtain ⟨x', X', h⟩ := exists_sum_coordVariation_ne_zero Q C y (sub_ne_zero.2 hne)
      refine h ?_
      obtain ⟨J, hJ⟩ := exists_linearMap_complexStructure (Q := Q) (C.isTeichmullerPoint_lift y) x'
      have h1 := hvw x' X'
      simp only [← hJ, map_sum, map_smul] at h1
      simp only [hJ, ← hRJ, Finset.smul_sum, smul_smul] at h1
      rw [Finset.sum_comm] at h1
      simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, h1, Finset.sum_smul, sub_self]
    have h1 : ∑ i, (v i : ℂ) * (Complex.I * ∑ j, (R y i j : ℂ) * δ y j x) =
        ∑ j, Complex.I * w j * δ y j x := by
      simp only [hw, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    simp only [← hψ, hδ, mul_sub, sub_mul, Finset.sum_sub_distrib, h1]
  · simp only [← hψ]
    have hc : ∀ {f : EuclideanSpace ℝ (Fin N) × irreducibleModuli 2 2 0 → ℝ},
        ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin N)).prod (𝓡 (moduliDim 2 2))) 𝓘(ℝ) ∞ f →
          ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin N)).prod (𝓡 (moduliDim 2 2))) 𝓘(ℝ, ℂ) ∞
            fun q => (f q : ℂ) := fun h => Complex.ofRealCLM.contMDiff.comp h
    exact (hc (hδs i)).sub (contMDiff_complex_mul contMDiff_const (contMDiff_finsetSum fun j _ =>
      contMDiff_complex_mul (hc ((hR i j).contMDiff.comp contMDiff_fst)) (hc (hδs j))))
  · obtain ⟨U, a, hU, ha⟩ := key y i
    exact solves_locally_moduliOperator hfr hJ hU ha
  · obtain ⟨U, a, hU, ha⟩ := key y i
    obtain ⟨f, hf, hfU⟩ := hU.continuous_extension s hs
    obtain ⟨f', hf', hfs⟩ := hs.2.2
    exact ⟨fun p => f p + a * f' p, hf.add (continuous_const.mul hf'), fun p =>
      (congrArg₂ (fun z z' => z + a * z') (hfU p) (hfs p)).trans (ha s hs p).symm⟩
  · obtain ⟨σ, hσ⟩ := hσ χ
    refine commutesWithPullback_moduliOperator hfr hJ (fun y => ?_) hσ (fun y => hφχ y χ)
      (fun y i x => ?_) k y i Ψ
    · exact hφ.comp (f := fun x : irreducibleModuli 2 2 0 => (y, x))
        (contMDiff_const.prodMk contMDiff_id)
    · simp only [← hψ, ← hδ, hφχ]

end FurtherNotions.HitchinOperator

end
