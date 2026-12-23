/-
Hitchin's explicit formula in homogeneous coordinates of the moduli space of genus two.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Maximum.ConstantGenusTwo
import Canon.Lemmas.FurtherNotions.HitchinFormula.Pluriharmonic.RicciUnique
import Canon.Lemmas.FurtherNotions.HitchinOperator.GenusTwo.ConeConnection
import Canon.Lemmas.FurtherNotions.HitchinOperator.GenusTwo.ConeVariation

/-!
# The derivatives of the Ricci potentials in genus two

On the moduli space for `(2, 2, 0)` twice the Ricci potentials are the densities of homogeneous
coordinates, up to constants.  So their derivatives along the parts of type `(1, 0)` of tangent
vectors of Teichmüller space are the divergences of the velocities of the coordinates, up to
constants.

## Main results

* `FurtherNotions.HitchinOperator.potential_eq_lift`: the potentials of two markings.
* `FurtherNotions.HitchinOperator.exists_derivative_eq_add`: the derivatives.
-/

open FurtherTheory.Faithful FlatConnection QuantumRep.SUn Topology
open scoped ComplexConjugate ContDiff Manifold MatrixGroups

noncomputable section

namespace FurtherNotions.HitchinOperator

variable {N : ℕ} {Q : QuantumModuli 2 2 0} {C : TeichmullerCoordinates 2 N}

/-- Ricci potentials depend only on the point of Teichmüller space. -/
theorem potential_eq_lift (C : TeichmullerCoordinates 2 N)
    {F : (SurfaceGroupExtension 2 →* SL(2, ℝ)) → irreducibleModuli 2 2 0 → ℝ}
    (hFr : Q.AreRicciPotentials F) {h : SurfaceGroupExtension 2 →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) : F h = F (C.lift (C.coord h)) := by
  let := Q.charted
  let := Q.isManifold
  let : MeasurableSpace (irreducibleModuli 2 2 0) := borel _
  have : BorelSpace (irreducibleModuli 2 2 0) := ⟨rfl⟩
  refine HitchinFormula.eq_of_areRicciPotentials (F' := fun h => F (C.lift (C.coord h))) hFr
    (fun h hh => ?_) hh
  have h1 : Q.J h hh = Q.J (C.lift (C.coord h)) (C.isTeichmullerPoint_lift _) :=
    funext fun m => ContinuousLinearMap.ext fun X =>
      congrFun (complexStructure_eq_lift (C := C) (fun _ _ e => complexStructure_congr Q e) hh m) X
  rw [h1]
  exact hFr _ (C.isTeichmullerPoint_lift _)

variable {V : Set (EuclideanSpace ℝ (Fin N))}
  {Z : EuclideanSpace ℝ (Fin N) → Q.Total → Fin 4 → ℂ}
  {q : EuclideanSpace ℝ (Fin N) → Fin N → Fin 4 → Fin 4 → MvPolynomial (Fin 4) ℂ}
  (hF : IsHitchinFrame Q C V Z q) {φ : EuclideanSpace ℝ (Fin N) → irreducibleModuli 2 2 0 → ℝ}
  (hφ : letI := Q.charted;
    ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin N)).prod (𝓡 (moduliDim 2 2))) 𝓘(ℝ) ∞
      fun q : EuclideanSpace ℝ (Fin N) × irreducibleModuli 2 2 0 => φ q.1 q.2)
  (hφZ : ∀ y ∈ V, ∃ a, ∀ x, φ y x = coneDensity Z y x + a) {y : EuclideanSpace ℝ (Fin N)}
  (hy : y ∈ V)
include hF hφ hφZ hy

/-- Where a smooth family agrees with the density of homogeneous coordinates up to constants its
derivatives are twice the real parts of the divergences of the velocities, up to constants. -/
theorem exists_deriv_eq_add (i : Fin N) : ∃ b : ℝ, ∀ p : IrrTotal Q,
    deriv (fun τ : ℝ => φ (y + τ • EuclideanSpace.single i 1) (Q.projIrr p)) 0 =
      2 * (∑ a, dHol (Pi.single a 1) (coneVelocity Z y i a) (Z y p.1)).re + b := by
  let := Q.charted
  obtain ⟨p₀⟩ := nonempty_irrTotal Q
  obtain ⟨D, hD⟩ : ∃ D : IrrTotal Q → ℝ, ∀ p, 2 * (∑ a, dHol (Pi.single a 1)
    (coneVelocity Z y i a) (Z y p.1)).re = D p := ⟨_, fun _ => rfl⟩
  have h1 : ∀ p : IrrTotal Q, HasDerivAt (fun τ : ℝ =>
      φ (y + τ • EuclideanSpace.single i 1) (Q.projIrr p) -
        coneDensity Z (y + τ • EuclideanSpace.single i 1) (Q.projIrr p))
      (deriv (fun τ : ℝ => φ (y + τ • EuclideanSpace.single i 1) (Q.projIrr p)) 0 - D p) 0 :=
    fun p => by
      have h2 : ContDiff ℝ ∞ fun y => φ y (Q.projIrr p) := contMDiff_iff_contDiff.1
        (hφ.comp (contMDiff_id.prodMk (contMDiff_const (c := Q.projIrr p))))
      have h3 : HasLineDerivAt ℝ (fun y => coneDensity Z y (Q.projIrr p)) (D p) y
          (EuclideanSpace.single i 1) := by
        simpa [← hD] using
          (hasFDerivAt_coneDensity hF hy rfl p).hasLineDerivAt (EuclideanSpace.single i 1)
      exact ((h2.differentiable (by simp) y).lineDifferentiableAt).hasLineDerivAt.sub h3
  have h2 : ∀ᶠ τ : ℝ in 𝓝 0, y + τ • EuclideanSpace.single i 1 ∈ V :=
    ContinuousAt.preimage_mem_nhds (by fun_prop) (hF.isOpen.mem_nhds (by simpa using hy))
  refine ⟨deriv (fun τ : ℝ => φ (y + τ • EuclideanSpace.single i 1) (Q.projIrr p₀)) 0 - D p₀,
    fun p => ?_⟩
  have h3 := (h1 p).unique ((h1 p₀).congr_of_eventuallyEq (h2.mono fun τ hτ => by
    obtain ⟨b, hb⟩ := hφZ _ hτ
    beta_reduce
    rw [hb, hb, add_sub_cancel_left, add_sub_cancel_left]))
  rw [hD]
  linarith

/-- Its derivative along the part of type `(1, 0)` of twice a coordinate direction is twice the
divergence of the velocity, up to a constant. -/
theorem exists_derivative_eq_add {i : Fin N} {w : Fin N → ℝ}
    (hw : ∀ x X, ∑ j, w j • coordVariation Q C y j x X =
      Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) x (coordVariation Q C y i x X)) :
    ∃ κ : ℂ, ∀ p : IrrTotal Q,
      (deriv (fun τ : ℝ => φ (y + τ • EuclideanSpace.single i 1) (Q.projIrr p)) 0 : ℝ) -
        Complex.I * ∑ j, (w j : ℂ) *
          (deriv (fun τ : ℝ => φ (y + τ • EuclideanSpace.single j 1) (Q.projIrr p)) 0 : ℝ) =
      2 * ∑ a, dHol (Pi.single a 1) (coneVelocity Z y i a) (Z y p.1) + κ := by
  have := nonempty_irrTotal Q
  choose b hb using exists_deriv_eq_add hF hφ hφZ hy
  choose c hc using fun i => hF.exists_const_genusTwo hy i
  have h1 := sum_mul_divergence hF hy rfl (v := Pi.single i 1) (w := w) (fun x X => by
    rw [hw, Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_smul])
      (by simp), Pi.single_eq_same, one_smul]) hc
  obtain ⟨K, hK⟩ : ∃ K : ℂ, ((4 : ℕ) : ℂ) * ∑ j, ((w j : ℂ) -
    Complex.I * (Pi.single i 1 : Fin N → ℝ) j) * c j = K := ⟨_, rfl⟩
  refine ⟨b i - Complex.I * (K + conj K) - Complex.I * ∑ j, (w j : ℂ) * b j, fun p => ?_⟩
  obtain ⟨D, hD⟩ : ∃ D : Fin N → ℂ, ∀ j, ∑ a, dHol (Pi.single a 1)
    (coneVelocity Z y j a) (Z y p.1) = D j := ⟨_, fun _ => rfl⟩
  have h2 := h1 p
  have h3 : ∀ j, ((2 * (D j).re + b j : ℝ) : ℂ) = D j + conj (D j) + b j := fun j => by
    rw [Complex.add_conj]
    push_cast
    ring
  have h4 : ∑ j, (Complex.I * (Pi.single i 1 : Fin N → ℝ) j) * D j = Complex.I * D i := by
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj]; simp) (by simp)]
    simp
  rw [hK] at h2
  simp only [hD, sub_mul, Finset.sum_sub_distrib, h4] at h2
  have h5 := congrArg conj h2
  simp only [map_sum, map_mul, map_sub, Complex.conj_ofReal, Complex.conj_I] at h5
  simp only [hb, hD, h3]
  simp only [mul_add, Finset.sum_add_distrib]
  linear_combination -Complex.I * h2 - Complex.I * h5 + (conj (D i) - D i) * Complex.I_mul_I

end FurtherNotions.HitchinOperator

end
