/-
The attracting flag: its uniqueness and its continuity in the representation.
-/
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Cell.Eigenframe
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Closed.Limit
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Dynamics.ArcFrame

/-!
# The attracting flag

A class has only one flag in whose frame it is triangular with decreasing absolute values on the
diagonal.  The flags of a positive equivariant map depend continuously on the representation:
along an ultrafilter the maps converge to a positive equivariant map of the limit, and there is
only one.

## Main statements

* `GarsideBaxter.HigherTeichmuller.eq_of_isTriangularClass_of_smul_eq`: the flag is unique.
* `GarsideBaxter.HigherTeichmuller.continuous_positiveMap`: the flags are continuous.
-/

open Matrix FockGoncharov GarsideBaxter.DonaldsonThomas Filter Topology
open scoped MatrixGroups LinearAlgebra.Projectivization

noncomputable section

namespace GarsideBaxter.HigherTeichmuller

variable {m : ℕ}

/-- A triangular class with decreasing absolute values has a lift that its eigenframe makes
diagonal. -/
theorem exists_diagonalising_lift {P A : PGL(m, ℝ)} {d : Fin m → ℝ} {F : RealFlag m}
    (h : IsTriangularClass (P * A * P⁻¹) d) (hd : StrictAnti fun i => |d i|)
    (hP : P • F = ((1 : GL (Fin m) ℝ) : RealFlag m)) (a : GL (Fin m) ℝ)
    (ha : ProjGenLinGroup.mk a = A) :
    ∃ (g : GL (Fin m) ℝ) (c : ℝˣ), g⁻¹ • plusFlag m = F ∧
      ((g * a * g⁻¹ : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) =
        diagonal fun i => (c : ℝ) * d i := by
  obtain ⟨D, hD, e⟩ :=
    exists_eigenFrame_conj h (Function.Injective.of_comp (f := (|·|)) hd.injective)
  obtain ⟨g, hg⟩ := ProjGenLinGroup.mk_surjective (eigenFrame P A)
  rw [← hg, ← ha, ← map_inv, ← map_mul, ← map_mul] at e
  obtain ⟨c, hc⟩ := ProjGenLinGroup.mk_eq_mk_iff.1 e.symm
  refine ⟨g, c, inv_smul_eq_iff.2 ?_, ?_⟩
  · have h' := eigenFrame_smul A hP
    rw [← hg] at h'
    exact h'.symm
  · rw [← hc, Units.val_mul, hD]
    change diagonal d * scalar (Fin m) (c : ℝ) = _
    rw [scalar_apply, diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun i => mul_comm _ _)

/-- **The attracting flag is unique.** -/
theorem eq_of_isTriangularClass_of_smul_eq {P R A : PGL(m, ℝ)} {d e : Fin m → ℝ}
    {F F' : RealFlag m}
    (h : IsTriangularClass (P * A * P⁻¹) d) (h' : IsTriangularClass (R * A * R⁻¹) e)
    (hd : StrictAnti fun i => |d i|) (he : StrictAnti fun i => |e i|)
    (hP : P • F = ((1 : GL (Fin m) ℝ) : RealFlag m))
    (hR : R • F' = ((1 : GL (Fin m) ℝ) : RealFlag m)) : F = F' := by
  obtain ⟨a, ha⟩ := ProjGenLinGroup.mk_surjective A
  obtain ⟨g, c, hg, hga⟩ := exists_diagonalising_lift h hd hP a ha
  obtain ⟨g', c', hg', hga'⟩ := exists_diagonalising_lift h' he hR a ha
  have hanti : ∀ {c : ℝˣ} {d : Fin m → ℝ}, (StrictAnti fun i => |d i|) →
      StrictAnti fun i => |(c : ℝ) * d i| := fun {c d} hd i j hij => by
    simp only [abs_mul]
    exact mul_lt_mul_of_pos_left (hd hij) (abs_pos.2 c.ne_zero)
  obtain ⟨-, hflag, -⟩ := inv_smul_eq_of_diagonal hga hga' (hanti hd) (hanti he)
  exact hg.symm.trans (hflag.trans hg')

variable {Γ : Type*} [Group Γ] {ρ₀ : Γ →* PSL(2, ℝ)} {C : Set SL(2, ℝ)}
  {Z : Type*} [TopologicalSpace Z]

/-- **The flags of positive representations are continuous**: for a continuous family of
representations and any choice of their positive equivariant maps, the flag of an endpoint varies
continuously. -/
theorem continuous_positiveMap (h₀ : IsDiscreteFaithful ρ₀) (hC : IsCompact C)
    (hcov : ∀ e : SL(2, ℝ), ∃ (γ : Γ) (M : SL(2, ℝ)), (M : PSL(2, ℝ)) = ρ₀ γ ∧ M⁻¹ * e ∈ C)
    {ρs : Z → Γ →* RealPGL m} (hρ : ∀ γ, Continuous fun z => ρs z γ)
    {Ψ : Z → ℙ ℝ (Fin 2 → ℝ) → RealFlag m}
    (hequiv : ∀ z (γ : Γ) (M : SL(2, ℝ)) (A : GL (Fin m) ℝ), (M : PSL(2, ℝ)) = ρ₀ γ →
      (A : RealPGL m) = ρs z γ → ∀ x ∈ geodesicEndpoints ρ₀, Ψ z (M • x) = A • Ψ z x)
    (hpos : ∀ z (n : ℕ) (x : Fin n → ℙ ℝ (Fin 2 → ℝ)), 3 ≤ n →
      (∀ j, x j ∈ geodesicEndpoints ρ₀) → IsInPositiveOrder x → IsPositiveTuple (Ψ z ∘ x))
    {x : ℙ ℝ (Fin 2 → ℝ)} (hx : x ∈ geodesicEndpoints ρ₀) : Continuous fun z => Ψ z x := by
  refine continuous_iff_ultrafilter.2 fun z U hU => ?_
  obtain ⟨ξ, hlim, he, hp⟩ := exists_tendsto_positiveMap h₀ hC hcov U hequiv hpos
    (fun γ => ((hρ γ).tendsto z).mono_left hU)
  rw [← eqOn_geodesicEndpoints hC hcov he hp (hequiv z) (hpos z) hx]
  exact hlim x

end GarsideBaxter.HigherTeichmuller
