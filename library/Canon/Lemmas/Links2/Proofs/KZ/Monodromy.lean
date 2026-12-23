import Canon.Bridge.Proofs.KZ.Monodromy

/-!
# The monodromy of the Knizhnik–Zamolodchikov equations

The theorems on the quantisation of Lie bialgebras describe the monodromy representation of the
Knizhnik–Zamolodchikov equations by the parallel transport of operators along the half-turns. The
official notion follows single horizontal sections. For a module of finite dimension and a
symmetric invariant tensor, the case that the official notion treats, the two agree.

## Main results

* `Published2.Links.KZ.isMonodromyRep_iff`: the monodromy at a complex parameter.
* `Published2.Links.KZ.isFormalMonodromyRep_iff`: the monodromy at a formal parameter.
-/

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped TensorProduct Matrix.Norms.Operator
open Set
open Canon.LinearExpansion (mat)

noncomputable section

namespace Published2.Links.KZ

variable {g V : Type*} [LieRing g] [LieAlgebra ℂ g] [AddCommGroup V] [Module ℂ V]
  [LieRingModule g V] [LieModule ℂ g V] [FiniteDimensional ℂ V] {n : ℕ}

/-- A representation `ρ` of the braid group on `V^{⊗n}`, for a module `V` of finite dimension, is
the monodromy representation of the Knizhnik–Zamolodchikov equations in the official sense exactly
if the tensor `t` is symmetric and invariant and `ρ` is the monodromy in the sense of the theorems.
The two parts of the library' braid groups are identified by their generators. -/
theorem isMonodromyRep_iff {t : g ⊗[ℂ] g} {ħ : ℂ}
    {ρ : Canon.BraidGroup n →* (Module.End ℂ (⨂[ℂ]^n V))ˣ} :
    _root_.KZ.IsMonodromyRep V ħ t n (ρ.comp (Bridge.Braid.groupEquiv n).toMonoidHom) ↔
      LieAlgebra.IsSymmInvariantTensor ℂ t ∧ Canon.FiniteType.KZ.IsMonodromy t ħ ρ := by
  refine ⟨fun h => ⟨h.1, fun i => ?_⟩, fun h => Bridge.KZ.isMonodromyRep_of_isMonodromy h.1 h.2⟩
  obtain ⟨G, hG0, hG⟩ := Bridge.KZ.exists_transport_line (V := V) t ħ i
  refine ⟨G 1, ⟨G, hG0, rfl, fun s hs v φ => ((hG s v φ).hasDerivWithinAt).congr_deriv (by
      rw [Canon.FiniteType.KZ.smul_rate_mul, Bridge.KZ.pathOperator_eq_rate h.1.1 i hs]; simp)⟩,
    LinearMap.ext fun v => ?_⟩
  have key := (h.2 i).2 (fun s => G s v) fun φ s => hG s v φ
  simpa [hG0, Bridge.Braid.groupEquiv_σ, Bridge.KZ.swapLeg_eq_exchange] using key

/-- A representation `ρ` of the braid group on `V^{⊗n}` over `ℂ⟦ℏ⟧`, for a module `V` of finite
dimension, is the monodromy representation of the Knizhnik–Zamolodchikov equations for formal `ℏ`
in the official sense exactly if the tensor `t` is symmetric and invariant and `ρ` is the formal
monodromy in the sense of the theorems. An operator over `ℂ⟦ℏ⟧` is written as the power series of
its coefficients. -/
theorem isFormalMonodromyRep_iff {t : g ⊗[ℂ] g}
    {ρ : Canon.BraidGroup n →*
      (Module.End (PowerSeries ℂ) (PowerSeries ℂ ⊗[ℂ] (⨂[ℂ]^n V)))ˣ} :
    _root_.KZ.IsFormalMonodromyRep V t n
        ((Units.map (Bridge.KZ.coeffSeries V n).toMonoidHom).comp
          (ρ.comp (Bridge.Braid.groupEquiv n).toMonoidHom)) ↔
      LieAlgebra.IsSymmInvariantTensor ℂ t ∧ Canon.FiniteType.KZ.IsFormalMonodromy t ρ := by
  refine ⟨fun h => ⟨h.1, fun i => ?_⟩,
    fun h => Bridge.KZ.isFormalMonodromyRep_of_isFormalMonodromy h.1 h.2⟩
  obtain ⟨F', f0, fz, fd⟩ := LinearEquationLine.exists_expansion
    (Bridge.KZ.continuous_mat (Bridge.KZ.continuous_pathOperator (V := V) t i))
  set F : ℕ → ℝ → Module.End ℂ (⨂[ℂ]^n V) := fun m s => (mat _).symm (F' m s) with hF
  have hF0 : ∀ s, F 0 s = 1 := fun s => by simp [hF, f0]
  have hFz : ∀ m, F (m + 1) 0 = 0 := fun m => by simp [hF, fz]
  have hFd : ∀ m s (v : ⨂[ℂ]^n V) (φ : Module.Dual ℂ (⨂[ℂ]^n V)),
      HasDerivAt (fun u => φ (F (m + 1) u v))
        (φ (_root_.KZ.pathOperator V t (_root_.KZ.halfTurn i) s (F m s v))) s := fun m s v φ =>
    Bridge.KZ.hasDerivAt_apply (F := F (m + 1))
      (D := _root_.KZ.pathOperator V t (_root_.KZ.halfTurn i) s * F m s)
      (by simp only [hF, AlgEquiv.apply_symm_apply, map_mul]; exact fd m s) v φ
  have hex := Canon.FiniteType.KZ.exchange_mul_exchange (V := V) i
  have key : ∀ m v, Canon.FiniteType.KZ.endCoeff (ρ (Canon.BraidGroup.σ i)).val m v =
      Canon.FiniteType.KZ.exchange V i (F m 1 v) := fun m v => by
    have hc : ∀ (φ : Module.Dual ℂ (⨂[ℂ]^n V)) s, HasDerivAt (fun u => φ (F 0 u v)) 0 s :=
      fun φ s => by
        simp only [hF0]
        exact hasDerivAt_const s (φ v)
    have := (h.2 i).2 (fun m s => F m s v) (fun φ s => ⟨hc φ s, fun m => hFd m s v φ⟩)
      (fun m => by simp [hFz]) m
    simpa [hF0, Bridge.Braid.groupEquiv_σ, Bridge.KZ.swapLeg_eq_exchange,
      Bridge.KZ.coeffSeries] using this
  refine ⟨(Canon.FiniteType.KZ.exchange V i).baseChange (PowerSeries ℂ) *
    (ρ (Canon.BraidGroup.σ i)).val, ⟨F, hF0, hFz, fun m s hs v φ => ?_, fun m v => ?_⟩, ?_⟩
  · exact ((hFd m s v φ).hasDerivWithinAt).congr_deriv (by
      rw [Bridge.KZ.pathOperator_eq_rate h.1.1 i hs]; rfl)
  · rw [← Canon.FiniteType.KZ.endCoeff_apply, Canon.FiniteType.KZ.endCoeff_mul,
      Finset.sum_eq_single (0, m), Canon.FiniteType.KZ.endCoeff_baseChange_zero,
      Module.End.mul_apply, key, ← Module.End.mul_apply, hex, Module.End.one_apply]
    · rintro ⟨_ | a, b⟩ hab hne
      · simp_all
      · simp [Canon.FiniteType.KZ.endCoeff_baseChange_succ]
    · simp
  · rw [← mul_assoc, ← LinearMap.baseChange_mul, hex, LinearMap.baseChange_one, one_mul]

end Published2.Links.KZ
