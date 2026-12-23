/-
Existence of the Ricci potentials of the closed moduli spaces.
-/
import Canon.Lemmas.Manifold.LiouvilleExists
import Canon.Lemmas.FurtherNotions.HitchinOperator.KahlerConnection
import Canon.Lemmas.FurtherNotions.HitchinOperator.KahlerStructure
import Canon.Lemmas.FurtherNotions.HitchinOperator.RicciPotential

/-!
# Existence of Ricci potentials

On a compact Kähler manifold with holomorphic charts a density with a multiple of the Kähler form as
Levi form gives a Ricci potential.  So the closed moduli spaces have Ricci potentials.

## Main results

* `FurtherNotions.HitchinOperator.ric_eq_of_levi`: the potential of a density.
* `FurtherNotions.HitchinOperator.exists_isRicciForm_moduli`: the Ricci form of a moduli space.
* `FurtherNotions.HitchinOperator.hasRicciPotential_of_levi`: integrable densities on a moduli space.
* `FurtherNotions.HitchinOperator.exists_areRicciPotentials`: the closed moduli spaces.
-/

open FurtherTheory.Faithful FlatConnection QuantumRep.SUn
open scoped Manifold ContDiff ComplexConjugate MatrixGroups

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherNotions.HitchinOperator

section Levi

variable {r : ℕ} {L : (Fin r → ℂ) → ℝ} {z : Fin r → ℂ}

/-- **The second derivatives** of a function whose Levi form is a multiple of a Kähler form. -/
theorem sub_eq_of_levi_eq {B : (Fin r → ℂ) → (Fin r → ℂ) →L[ℝ] (Fin r → ℂ) →L[ℝ] ℝ}
    {U : Set (Fin r → ℂ)} (h : IsKahlerFormOn B U) (hz : z ∈ U) (hL : ContDiffAt ℝ ∞ L z) {a : ℝ}
    (ha : levi L z = (2⁻¹ * a * Complex.I : ℂ) • metricMatrix B z) (u v : Fin r → ℂ) :
    fderiv ℝ (fderiv ℝ L) z u (Complex.I • v) - fderiv ℝ (fderiv ℝ L) z v (Complex.I • u) =
      a * B z u v := by
  have h1 : ∑ b, ∑ c, u b * levi L z b c * conj (v c) = (2⁻¹ * a * Complex.I : ℂ) *
      typePart Complex.I (fun w => (B z u w : ℂ)) v := by
    have h2 := (typePart_eq_sum (Complex.ofRealCLM.comp (B z u)).toLinearMap v).2
    refine Eq.trans ?_ (congrArg (_ * ·) h2.symm)
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    have h3 := sum_mul_hermitianMatrix (b := B z) (h.invariant z hz) u c
    refine Eq.trans ?_ (congrArg (fun t => (2⁻¹ * a * Complex.I : ℂ) * (conj (v c) * t)) h3)
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [ha, Matrix.smul_apply, smul_eq_mul, metricMatrix]
    ring
  rw [sum_levi_mul hL, dBar_dHol_ofReal hL, typePart] at h1
  have h4 := (hL.of_le (m := ((2 : ℕ∞) : WithTop ℕ∞))
    (WithTop.coe_le_coe.2 le_top)).isSymmSndFDerivAt (by simp) (Complex.I • v) u
  have h5 := congrArg Complex.im h1
  simp at h5
  linarith

end Levi

variable {m r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
  [IsManifold (𝓡 m) ∞ M] [T2Space M]
  {Ω : Π x : M, TangentSpace (𝓡 m) x →L[ℝ] TangentSpace (𝓡 m) x →L[ℝ] ℝ}
  {K : Manifold.KahlerStructure (𝓡 m) Ω}

/-- A Kähler connection has a Ricci form. -/
theorem exists_isRicciForm (D : Manifold.KahlerConnection K) :
    ∃ ric, Manifold.IsRicciForm K ric := by
  let E := EuclideanSpace ℝ (Fin m)
  let T : (E →L[ℝ] E) →L[ℝ] ℝ :=
    (LinearMap.trace ℝ E ∘ₗ ContinuousLinearMap.coeLM ℝ).toContinuousLinearMap
  refine ⟨fun x => (2⁻¹ : ℝ) • (ContinuousLinearMap.compL ℝ E (E →L[ℝ] E) ℝ
    (T ∘L ContinuousLinearMap.compL ℝ E E E (K.J x)) ∘L D.R x), inferInstance, D, fun x v w => ?_⟩
  exact (div_eq_inv_mul _ _).symm

variable {Ω₀ : M → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
  {ric : Π x : M, TangentSpace (𝓡 m) x →L[ℝ] TangentSpace (𝓡 m) x →L[ℝ] ℝ} {l : ℕ} {F : M → ℝ}

/-- **The equation of a Ricci potential** for a density with a multiple of the Kähler form as Levi
form. -/
theorem ric_eq_of_levi (hK : IsKahlerForm (𝓡 m) (fun x => K.J x) Ω₀)
    (hΩ : ∀ x v w, Ω x v w = 2 * Real.pi * Ω₀ x v w) (hric : Manifold.IsRicciForm K ric)
    (hF : ContMDiff (𝓡 m) 𝓘(ℝ) ∞ F)
    (hlevi : ∀ x, ∃ c : OpenPartialHomeomorph M (Fin r → ℂ), x ∈ c.source ∧
      IsHolomorphicChart (𝓡 m) (fun x => K.J x) c ∧
        levi (logDensity (𝓡 m) Ω₀ (fun x => 2 * F x) c.symm) (c x) =
          (-2 * l : ℂ) • kahlerMatrix (𝓡 m) Ω₀ c.symm (c x)) (X Y : Π x : M, TangentSpace (𝓡 m) x)
    (hX : ContMDiff (𝓡 m) (𝓡 m).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 m) M))
    (hY : ContMDiff (𝓡 m) (𝓡 m).tangent ∞ fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 m) M)) (x : M) :
    ric x (X x) (Y x) = 2 * l * Ω x (X x) (Y x) + Manifold.ddc K F X Y x := by
  obtain ⟨c, hx, hc, hl⟩ := hlevi x
  have hz := c.map_source hx
  have hB := isKahlerFormOn_chartForm hK hΩ hc
  have h2F : ContMDiff (𝓡 m) 𝓘(ℝ) ∞ fun x => 2 * F x := contMDiff_const.mul hF
  have h₀ : ContDiffAt ℝ ∞ (logDensity (𝓡 m) Ω₀ 0 c.symm) (c x) :=
    hK.contDiffAt_logDensity contMDiff_const (hc.isHolomorphicParam hz)
  have hf : ContDiffAt ℝ ∞ (fun y => F (c.symm y)) (c x) := ((hF (c.symm (c x))).comp (c x)
    (hc.contMDiffOn_symm.contMDiffAt (c.open_target.mem_nhds hz))).contDiffAt
  have h1 := sub_eq_of_levi_eq hB hz (a := 4 * l)
    (hK.contDiffAt_logDensity h2F (hc.isHolomorphicParam hz)) (by
      rw [hl, metricMatrix_chartForm hΩ, smul_smul]
      congr 1
      push_cast
      linear_combination -(2 * l : ℂ) * Complex.I_mul_I)
    (coordField c X (c x)) (coordField c Y (c x))
  rw [fderiv_fderiv_logDensity h₀ hf, fderiv_fderiv_logDensity h₀ hf] at h1
  have h2 := ricciForm_eq hc hK hΩ hz hric (X (c.symm (c x))) (Y (c.symm (c x)))
  have h3 := ddc_eq hc hF hX hY hz
  have h4 := chartForm_rawDeriv hc Ω hz (X (c.symm (c x))) (Y (c.symm (c x)))
  rw [← c.left_inv hx]
  refine h2.trans (Eq.trans ?_ (congrArg₂ (· + ·) (congrArg (2 * (l : ℝ) * ·) h4) h3.symm))
  simp only [coordField] at h1 ⊢
  linarith

variable {g n N : ℕ} {d : ZMod n} (Q : QuantumModuli g n d)

/-- **The irreducible locus is a Kähler manifold** with a Ricci form for the complex structure of
every point of Teichmüller space. -/
theorem exists_isRicciForm_moduli (hr : moduliDim g n = 2 * r)
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h) :
    letI := Q.charted
    letI := Q.isManifold
    ∃ K : Manifold.KahlerStructure (𝓡 (moduliDim g n)) fun m => (2 * Real.pi) • Q.symplecticForm m,
      K.J = Q.J h hh ∧ ∃ ric, Manifold.IsRicciForm K ric := by
  let := Q.charted
  let := Q.isManifold
  have := t2Space_moduli (g := g) (n := n) (d := d)
  obtain ⟨σ, hσ⟩ := exists_symplecticForm_eq Q
  have h1 := isKahlerForm_form Q hh
  obtain ⟨K, hK⟩ := exists_kahlerStructure (J := Q.J h hh)
    (Ω := fun m : irreducibleModuli g n d => (2 * Real.pi) • Q.symplecticForm m) h1 σ hσ
    (fun _ _ _ => rfl) (exists_moduliChart hr hh)
  have hKf : IsKahlerForm (𝓡 (moduliDim g n)) (fun x => K.J x) Q.form := by
    rw [hK]
    exact h1
  obtain ⟨D⟩ := nonempty_kahlerConnection (r := r) K fun m => by
    obtain ⟨c, hm, hc⟩ := exists_moduliChart (Q := Q) hr hh m
    have hc' : IsHolomorphicChart (𝓡 (moduliDim g n)) (fun x => K.J x) c := by
      rw [hK]
      exact hc
    exact ⟨c, hm, hc', isKahlerFormOn_chartForm hKf (fun _ _ _ => rfl) hc'⟩
  exact ⟨K, hK, exists_isRicciForm D⟩

/-- **An integrable density gives a Ricci potential** when the moduli space has finite volume. -/
theorem hasRicciPotential_of_levi [Nonempty (irreducibleModuli g n d)]
    (hr : moduliDim g n = 2 * r) {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) {φ : irreducibleModuli g n d → ℝ} :
    letI := Q.charted
    letI := Q.isManifold
    letI : MeasurableSpace (irreducibleModuli g n d) := borel _
    haveI : BorelSpace (irreducibleModuli g n d) := ⟨rfl⟩
    ContMDiff (𝓡 (moduliDim g n)) 𝓘(ℝ) ∞ φ →
    (∀ {c : OpenPartialHomeomorph (irreducibleModuli g n d) (Fin r → ℂ)},
      IsHolomorphicChart (𝓡 (moduliDim g n)) (Q.complexStructure h hh) c →
      ∀ {x : irreducibleModuli g n d}, x ∈ c.source →
        levi (logDensity (𝓡 (moduliDim g n)) Q.form φ c.symm) (c x) =
          (-2 * Nat.gcd n d.val : ℂ) • kahlerMatrix (𝓡 (moduliDim g n)) Q.form c.symm (c x)) →
    ∀ (vol : Manifold.LiouvilleMeasure (𝓡 (moduliDim g n)) fun m =>
        (2 * Real.pi) • Q.symplecticForm m) [MeasureTheory.IsFiniteMeasure vol.μ],
      MeasureTheory.Integrable φ vol.μ → HasRicciPotential (𝓡 (moduliDim g n)) Q.symplecticForm
        (Q.J h hh) (ricciConstant n d) fun m =>
          2⁻¹ * (φ m - (vol.μ.real Set.univ)⁻¹ * ∫ x, φ x ∂vol.μ) := by
  let := Q.charted
  let := Q.isManifold
  let : MeasurableSpace (irreducibleModuli g n d) := borel _
  have : BorelSpace (irreducibleModuli g n d) := ⟨rfl⟩
  have := t2Space_moduli (g := g) (n := n) (d := d)
  intro hφ hφl vol _ hφi
  obtain ⟨σ, hσ⟩ := exists_symplecticForm_eq Q
  obtain ⟨τ, hτ⟩ := exists_smul_symplecticForm σ Real.two_pi_pos.ne'
  have hV : vol.μ.real Set.univ ≠ 0 := ENNReal.toReal_ne_zero.2
    ⟨measure_univ_ne_zero_of_symplecticForm
      (fun x v w => (hτ x _).trans (congrArg _ (hσ x v w))) vol, MeasureTheory.measure_ne_top _ _⟩
  have h1 := isKahlerForm_form Q hh
  obtain ⟨K, hK, ric, hric⟩ := exists_isRicciForm_moduli Q hr hh
  have hK' : ∀ m, ∃ c : OpenPartialHomeomorph (irreducibleModuli g n d) (Fin r → ℂ), m ∈ c.source ∧
      IsHolomorphicChart (𝓡 (moduliDim g n)) (fun x => K.J x) c := by
    rw [hK]
    exact exists_moduliChart hr hh
  have hKf : IsKahlerForm (𝓡 (moduliDim g n)) (fun x => K.J x) Q.form := by
    rw [hK]
    exact h1
  have hlevi : ∀ (a : ℝ) m, ∃ c : OpenPartialHomeomorph (irreducibleModuli g n d) (Fin r → ℂ),
      m ∈ c.source ∧ IsHolomorphicChart (𝓡 (moduliDim g n)) (fun x => K.J x) c ∧
        levi (logDensity (𝓡 (moduliDim g n)) Q.form (fun x => 2 * (2⁻¹ * (φ x - a))) c.symm) (c m) =
            (-2 * Nat.gcd n d.val : ℂ) • kahlerMatrix (𝓡 (moduliDim g n)) Q.form c.symm (c m) :=
    fun a m => by
      obtain ⟨c, hm, hc⟩ := hK' m
      refine ⟨c, hm, hc, Eq.trans ?_ (hφl (by rw [hK] at hc; exact hc) hm)⟩
      rw [← levi_const_add (-a) (φ := logDensity _ _ φ c.symm)]
      congr 1
      funext w
      simp only [logDensity]
      ring
  have hFs := (contMDiff_const (c := (2⁻¹ : ℝ))).mul (hφ.sub
    (contMDiff_const (c := (vol.μ.real Set.univ)⁻¹ * ∫ x, φ x ∂vol.μ)))
  refine ⟨K, vol, ric, hK, (hφi.sub (MeasureTheory.integrable_const _)).const_mul _, hric, hFs, ?_,
    ric_eq_of_levi (r := r) hKf (fun _ _ _ => rfl) hric hFs (hlevi _)⟩
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_sub hφi
    (MeasureTheory.integrable_const _), MeasureTheory.integral_const, smul_eq_mul,
    mul_inv_cancel_left₀ hV, sub_self, mul_zero]

/-- **The closed moduli spaces have Ricci potentials.** -/
theorem exists_areRicciPotentials (C : TeichmullerCoordinates g N)
    (hirr : irreducibleModuli g n d = Set.univ) (hr : moduliDim g n = 2 * r) :
    ∃ F, Q.AreRicciPotentials F := by
  let := Q.charted
  let := Q.isManifold
  let : MeasurableSpace (irreducibleModuli g n d) := borel _
  have : BorelSpace (irreducibleModuli g n d) := ⟨rfl⟩
  have := connectedSpace_irreducibleModuli Q.two_le_genus Q.rank_pos hirr
  have : CompactSpace (irreducibleModuli g n d) :=
    isCompact_iff_compactSpace.1 (hirr ▸ (compactSpace_moduli (g := g) (n := n) (d := d)).1)
  obtain ⟨φ, hφ⟩ := exists_isDensityFamily (Q := Q) hirr C hr
  obtain ⟨σ, hσ⟩ := exists_symplecticForm_eq Q
  obtain ⟨τ, hτ⟩ := exists_smul_symplecticForm σ Real.two_pi_pos.ne'
  obtain ⟨vol⟩ := Manifold.nonempty_liouvilleMeasure (I := 𝓡 (moduliDim g n))
    (Ω := fun m : irreducibleModuli g n d => (2 * Real.pi) • Q.symplecticForm m)
  have := isFiniteMeasure_of_symplecticForm
    (fun x v w => (hτ x _).trans (congrArg _ (hσ x v w))) vol
  have hφs : ∀ y, ContMDiff (𝓡 (moduliDim g n)) 𝓘(ℝ) ∞ (φ y) := fun y =>
    hφ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  refine ⟨_, fun h hh => hasRicciPotential_of_levi Q hr hh (hφs (C.coord h)) (fun {c} hc m hm => ?_)
    vol ((hφs _).continuous.integrable_of_hasCompactSupport (.of_compactSpace _))⟩
  have h2 := complexStructure_eq_lift (C := C) (fun h h' e => complexStructure_congr Q e) hh
  refine hφ.levi_logDensity (C.coord h) c.symm (c m) ?_
  rw [← funext h2]
  exact hc.isHolomorphicParam (c.map_source hm)

end FurtherNotions.HitchinOperator

end
