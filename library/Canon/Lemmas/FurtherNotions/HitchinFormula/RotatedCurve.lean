/-
Paths in Teichmüller space with the tangent vector of a given path turned by `√-1`.
-/
import Canon.Lemmas.FurtherNotions.HitchinFormula.MarkingCurve
import Canon.Lemmas.FurtherNotions.HitchinFormula.Rotation

/-!
# Turned tangent vectors of Teichmüller space

The tangent vector of a path in Teichmüller space, turned by `√-1`, is that of another path.  Along
this one the complex structure `J` of the moduli space has the derivative `J J'`, where `J'` is its
derivative along the first path.

## Main result

* `FurtherNotions.HitchinFormula.exists_isRotatedVariation`
-/

open Complex FurtherTheory.Faithful Filter FlatConnection MeasureTheory QuantumRep.SUn
open scoped ContDiff MatrixGroups

noncomputable section

namespace FurtherNotions.HitchinFormula

variable {g n : ℕ} {d : ZMod n} {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)}

/-- A path in Teichmüller space, with another time. -/
theorem isSmoothMarkingCurve_comp (hc : IsSmoothMarkingCurve c) {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) :
    IsSmoothMarkingCurve fun τ => c (σ τ) :=
  ⟨fun τ => hc.1 (σ τ), fun x i j => (hc.2 x i j).comp hσ⟩

/-- **The turned tangent vector**: through every point of a path in Teichmüller space there is a
path along which the derivative of the complex structures is that along the first one, turned by the
complex structure. -/
theorem exists_isRotatedVariation (Q : QuantumModuli g n d) (hc : IsSmoothMarkingCurve c) (t : ℝ) :
    ∃ c', ∃ hc' : IsSmoothMarkingCurve c', c' t = c t ∧
      ∀ m, IsRotatedVariation (Q.complexStructure (c t) (hc.1 t) m)
        (Q.complexStructureVariation c hc t m) (Q.complexStructureVariation c' hc' t m) := by
  have hg := Q.two_le_genus
  have hs := isSmoothMarkingCurve_comp hc (σ := fun τ => t + τ) (by fun_prop)
  have hp := isProperCocompact_markingHom hg (hs.1 0)
  obtain ⟨χ, hχ⟩ := exists_isCutoff hp
  obtain ⟨q, hq⟩ := exists_quadraticDifferential hp hχ
    ((contDiffOn_beltramiVelocity hg hs hχ).continuousOn.const_smul I)
  obtain ⟨b, hb, hb0, hbq⟩ := exists_markingCurve hg (hs.1 0) (η := eichlerCocycle q)
    (trace_eichlerCocycle q) (eichlerCocycle_mul q)
  have key := isRotatedVariation_of_integral Q hs hb hb0 hχ fun p => by
    rw [integral_beltramiVelocity_eq_of_cocycle hg hb hb0 hχ q hbq p, hq, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, mul_smul_comm]
  have h1 : ∀ s, s = t → ∀ m, Q.complexStructure (c s) (hc.1 s) m =
      Q.complexStructure (c t) (hc.1 t) m := by
    rintro s rfl m
    rfl
  refine ⟨fun τ => b (τ - t), isSmoothMarkingCurve_comp hb (σ := fun τ => τ - t) (by fun_prop),
    ?_, fun m X => ?_⟩
  · beta_reduce
    rw [sub_self, hb0]
    exact congrArg c (add_zero t)
  · have h2 := deriv_comp_sub_const (fun τ => Q.complexStructure (b τ) (hb.1 τ) m X) t t
    have h3 := deriv_comp_const_add (fun τ => Q.complexStructure (c τ) (hc.1 τ) m X) t 0
    rw [sub_self] at h2
    rw [add_zero] at h3
    refine h2.trans ((key m X).trans ?_)
    rw [← h1 _ (add_zero t)]
    exact congrArg _ h3

end FurtherNotions.HitchinFormula
