/-
The indicial roots as the exponents of solutions and as the values without an inverse.
-/
import Canon.Lemmas.FurtherTheorems.NahmPole.IndicialValues

/-!
# The two other descriptions of the indicial roots

The indicial roots of a uniformly degenerate operator of first order are the exponents of the
solutions `s^λ p` of its normal operator.  At a Nahm pole they are the finitely many numbers at
which the indicial family is not invertible.

## Main results

* `FurtherTheorems.NahmPole.isIndicialRoot_iff_exists_solution`: the exponents of solutions.
* `FurtherTheorems.NahmPole.isIndicialRoot_iff_not_invertible`: the values without an inverse.
* `FurtherTheorems.NahmPole.finite_setOf_isIndicialRoot`: there are finitely many.
-/

open Set KapustinWitten NahmPole
open scoped Manifold ContDiff Bundle

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace FurtherTheorems.NahmPole

/-- The operator `∑ aᵘ (s ∂ᵤ) + b` on a power of `s`. -/
theorem normalOperator_rpow_smul {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (a : Fin 4 → V →L[ℝ] F) (b : V →L[ℝ] F) (lam : ℝ)
    (p : V) {z : Coord} (hz : z ∈ openHalfSpace) :
    ∑ μ, a μ (z 3 • fderiv ℝ (fun z : Coord => z 3 ^ lam • p) z (Pi.single μ 1)) +
      b (z 3 ^ lam • p) = z 3 ^ lam • (lam • a 3 p + b p) := by
  have hz0 : 0 < z 3 := hz
  have h : HasFDerivAt (fun z : Coord => z 3 ^ lam • p)
      (((lam * z 3 ^ (lam - 1)) • ContinuousLinearMap.proj (R := ℝ) 3).smulRight p) z :=
    ((hasFDerivAt_apply 3 z).rpow_const (Or.inl hz0.ne')).smul_const p
  have h1 : z 3 * (lam * z 3 ^ (lam - 1)) = z 3 ^ lam * lam := by
    rw [Real.rpow_sub_one hz0.ne']
    field_simp
  rw [h.fderiv, Finset.sum_eq_single 3 (fun μ _ hμ => by simp [hμ.symm]) (by simp)]
  simp [smul_smul, h1]

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
  {G : Submonoid 𝔸} {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} {o : Manifold.Orientation (𝓡∂ 4) W}

/-- **The indicial roots are the exponents of solutions**: `λ` is an indicial root of `L₀` exactly
when in some chart the normal operator of `L₀` has a solution `s^λ p` with `p ≠ 0`. -/
theorem isIndicialRoot_iff_exists_solution
    {L₀ : OpenPartialHomeomorph W (EuclideanHalfSpace 4) → P.ι →
      (Coord → fieldValues G) → Coord → Target 𝔸} {x : W} {lam : ℝ} :
    IsIndicialRoot P o L₀ x lam ↔ ∃ φ i a b,
      (IsOrientedChart o φ ∧ x ∈ φ.source ∧ φ.source ⊆ P.baseSet i) ∧
        IsNormalOperator φ (L₀ φ i) (coords φ x) a b ∧ ∃ p, p ≠ 0 ∧ ∀ z ∈ openHalfSpace,
          ∑ μ, a μ (z 3 • fderiv ℝ (fun z : Coord => z 3 ^ lam • p) z (Pi.single μ 1)) +
            b (z 3 ^ lam • p) = 0 := by
  have h : ∀ (a : Fin 4 → fieldValues G →L[ℝ] Target 𝔸) (b : fieldValues G →L[ℝ] Target 𝔸)
      (p : fieldValues G), lam • a 3 p + b p = 0 ↔ ∀ z ∈ openHalfSpace,
        ∑ μ, a μ (z 3 • fderiv ℝ (fun z : Coord => z 3 ^ lam • p) z (Pi.single μ 1)) +
          b (z 3 ^ lam • p) = 0 := by
    refine fun a b p => ⟨fun h z hz => by rw [normalOperator_rpow_smul a b lam p hz, h, smul_zero],
      fun h => ?_⟩
    have h1 : (1 : Coord) ∈ openHalfSpace := one_pos (α := ℝ)
    have h2 := h 1 h1
    rwa [normalOperator_rpow_smul a b lam p h1, Pi.one_apply, Real.one_rpow, one_smul] at h2
  simp only [IsIndicialRoot, h]

private theorem exists_equiv_of_injective {V A B : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
    [NormedSpace ℝ B] (M : V ≃L[ℝ] A) (N : V ≃L[ℝ] B) (Q : V →L[ℝ] V) (hQ : ∀ p, Q p = 0 → p = 0) :
    ∃ T : A ≃L[ℝ] B, ∀ p, T (M p) = N (Q p) :=
  ⟨M.symm.trans ((LinearEquiv.ofInjectiveEndo (Q : V →ₗ[ℝ] V)
    ((injective_iff_map_eq_zero (Q : V →ₗ[ℝ] V)).2 hQ)).toContinuousLinearEquiv.trans N),
    fun p => by simp⟩

variable [FiniteDimensional ℝ 𝔸]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : W => TangentSpace (𝓡∂ 4) x)} {t : Fin 3 → 𝔸} {F : Fields P}

/-- **The indicial roots are the values without an inverse**: at a Nahm pole `λ` is an indicial root
exactly when the value `λ a³ + b` of the indicial family at `λ` is not an isomorphism from the
values of the fields to those of the equations.  This holds in every oriented chart around the
boundary point and every trivialisation over it. -/
theorem isIndicialRoot_iff_not_invertible (hpole : IsNahmPole g o t F)
    (hlie : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
      ∀ Y ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
        X * Y - Y * X ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    {x : W} (hx : x ∈ (𝓡∂ 4).boundary W) {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)}
    {i : P.ι} {a : Fin 4 → fieldValues G →L[ℝ] Target 𝔸} {b : fieldValues G →L[ℝ] Target 𝔸}
    (hφ : IsOrientedChart o φ) (hxφ : x ∈ φ.source) (hi : φ.source ⊆ P.baseSet i)
    (hab : IsNormalOperator φ (scaledLinearization g F φ i) (coords φ x) a b) {lam : ℝ} :
    IsIndicialRoot P o (scaledLinearization g F) x lam ↔
      ¬ ∃ T : fieldValues G ≃L[ℝ] equationValues G,
        ∀ p, (T p : Target 𝔸) = lam • a 3 p + b p := by
  obtain ⟨d, inc, proj, cl, hinc, hproj, hcl⟩ :=
    exists_adjointModel (G := G) (fun a => hpole.1.1 a) hlie
  rw [isIndicialRoot_iff_of_isNormalOperator hpole hlie hx hφ hi hab]
  obtain ⟨ε, hε, hchart⟩ := hpole.exists_isPoleChart
  obtain ⟨M, N, bas, ⟨h3, h3'⟩, -, hM⟩ := exists_normalFrame (z := coords φ x)
    ⟨ε, hε, by rw [param_coords hxφ]; exact hchart x hx⟩ hpole.1.1 hφ hi hab.1.1 hab.1.2 hinc hproj
    hlie hcl
  have key : ∀ p, lam • a 3 (M p) + b (M p) = N (lam • p + poleMap cl p) := fun p => by
    simpa [Fin.sum_univ_four (M := Target 𝔸), Pi.single_apply, h3, h3',
      Fin.sum_univ_four (M := Blocks (EuclideanSpace ℝ (Fin d)))]
      using hM a b hab p (Pi.single 3 (lam • p))
  constructor
  · rintro ⟨p, hp, h⟩ ⟨T, hT⟩
    exact hp ((map_eq_zero_iff T T.injective).1 (Subtype.ext ((hT p).trans h)))
  · refine fun h => by_contra fun h' => ?_
    obtain ⟨T, hT⟩ := exists_equiv_of_injective M N
      (lam • .id ℝ (Blocks (EuclideanSpace ℝ (Fin d))) + poleMap cl) fun p hp => by
        refine by_contra fun hp0 => h' ⟨M p, by simpa using hp0, ?_⟩
        rw [key, show lam • p + poleMap cl p = 0 from hp, map_zero, ZeroMemClass.coe_zero]
    refine h ⟨T, fun p => ?_⟩
    obtain ⟨q, rfl⟩ := M.surjective p
    rw [hT, key]
    rfl

/-- **There are finitely many indicial roots** at a point of a Nahm pole. -/
theorem finite_setOf_isIndicialRoot (hpole : IsNahmPole g o t F)
    (hlie : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
      ∀ Y ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
        X * Y - Y * X ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    {x : W} (hx : x ∈ (𝓡∂ 4).boundary W) :
    {lam | IsIndicialRoot P o (scaledLinearization g F) x lam}.Finite := by
  obtain ⟨d, inc, proj, cl, hinc, hproj, hcl⟩ :=
    exists_adjointModel (G := G) (fun a => hpole.1.1 a) hlie
  let Q : Module.End ℝ (Blocks (EuclideanSpace ℝ (Fin d))) := -(poleMap cl).toLinearMap
  refine (Module.End.finite_hasEigenvalue Q).subset fun lam h => ?_
  obtain ⟨p, hp, h⟩ := (isIndicialRoot_iff hpole hinc hproj hlie hcl hx).1 h
  exact Module.End.hasEigenvalue_of_hasEigenvector (x := p)
    ⟨Module.End.mem_eigenspace_iff.2 (neg_eq_of_add_eq_zero_left h), hp⟩

end FurtherTheorems.NahmPole
