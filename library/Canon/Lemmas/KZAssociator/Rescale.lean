/-
Rescaling the variables of a Drinfeld associator.
-/
import Canon.Lemmas.KZAssociator.Drinfeld

/-!
# Rescaling a Drinfeld associator

Multiplying both variables of a series `Φ(A, B)` by a scalar `c` turns a Drinfeld associator with
parameter `μ` into one with parameter `c μ`.  Applied to the Knizhnik–Zamolodchikov series, whose
parameter is `2 π i`, with `c = 1 / (2 π i)`, this gives a Drinfeld associator with parameter `1`
over the complex numbers.
-/

open PowerSeries TensorProduct

namespace Associator

variable {k : Type*} [CommRing k]

/-- The endomorphism of the free algebra that multiplies every variable by the scalar `c`. -/
noncomputable def scaleVars (c : k) (X : Type*) : FreeAlgebra k X →ₐ[k] FreeAlgebra k X :=
  FreeAlgebra.lift k fun x => c • FreeAlgebra.ι k x

/-- Multiplying the variables by a scalar keeps the degree of a homogeneous polynomial. -/
theorem scaleVars_mem_gradedPart (c : k) (X : Type*) (d : ℕ) (a : FreeAlgebra k X)
    (ha : a ∈ FreeAlgebra.gradedPart k X d) : scaleVars c X a ∈ FreeAlgebra.gradedPart k X d := by
  refine FreeAlgebra.lift_mem_of_mem_gradedPart (𝒜 := FreeAlgebra.gradedPart k X)
    (fun x => ?_) d a ha
  refine Submodule.smul_mem _ c ?_
  rw [FreeAlgebra.gradedPart, pow_one]
  exact Submodule.subset_span ⟨x, rfl⟩

/-- The series `Φ(c A, c B, …)` got from a series `Φ` in noncommuting variables by multiplying
every variable by the scalar `c`: the term of degree `d` is multiplied by `c ^ d`. -/
noncomputable def rescale (c : k) (X : Type*) :
    GradedCompletion (FreeAlgebra.gradedPart k X) →ₐ[k]
      GradedCompletion (FreeAlgebra.gradedPart k X) :=
  GradedCompletion.map (scaleVars c X) (scaleVars_mem_gradedPart c X)

/-- The underlying power series of a rescaled series. -/
theorem coe_rescale (c : k) (X : Type*) (Φ : GradedCompletion (FreeAlgebra.gradedPart k X)) :
    (rescale c X Φ : PowerSeries (FreeAlgebra k X)) =
      PowerSeries.map (scaleVars c X).toRingHom (Φ : PowerSeries (FreeAlgebra k X)) :=
  rfl

/-- The value of the rescaled series at `a`, `b` is the value of the series at `c a`, `c b`. -/
theorem eval_rescale {S : Type*} [Ring S] [Algebra k S] (c : k)
    (Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))) (a b : S) :
    eval (rescale c (Fin 2) Φ) a b = eval Φ (c • a) (c • b) := by
  have h : (FreeAlgebra.lift k ![a, b]).comp (scaleVars c (Fin 2)) =
      FreeAlgebra.lift k ![c • a, c • b] := by
    refine FreeAlgebra.hom_ext (funext fun i => ?_)
    fin_cases i <;> simp [scaleVars]
  ext d
  unfold eval
  rw [coe_rescale, PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_map, ← h]
  rfl

/-- An algebra map carries the value of a series at `a`, `b` to its value at the images. -/
theorem map_eval {S S' : Type*} [Ring S] [Algebra k S] [Ring S'] [Algebra k S']
    (g : S →ₐ[k] S') (Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))) (a b : S) :
    PowerSeries.map g.toRingHom (eval Φ a b) = eval Φ (g a) (g b) := by
  have h : g.comp (FreeAlgebra.lift k ![a, b]) = FreeAlgebra.lift k ![g a, g b] := by
    refine FreeAlgebra.hom_ext (funext fun i => ?_)
    fin_cases i <;> simp
  ext d
  unfold eval
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_map, ← h]
  rfl

variable [Algebra ℚ k]

/-- An algebra map carries the exponential series of `a` to that of the image of `a`. -/
theorem map_expSeries {S S' : Type*} [Ring S] [Algebra k S] [Ring S'] [Algebra k S']
    (g : S →ₐ[k] S') (μ : k) (a : S) :
    PowerSeries.map g.toRingHom (expSeries μ a) = expSeries μ (g a) := by
  ext n
  simp [expSeries, PowerSeries.coeff_map]

/-- The exponential series of `c a` with parameter `μ` is that of `a` with parameter `c μ`. -/
theorem expSeries_smul {S : Type*} [Ring S] [Algebra k S] (μ c : k) (a : S) :
    expSeries μ (c • a) = expSeries (c * μ) a := by
  ext n
  simp only [expSeries, PowerSeries.coeff_mk, smul_pow, smul_smul]
  congr 1
  ring

/-- Multiplying both variables of a Drinfeld associator with parameter `μ` by the scalar `c`
gives a Drinfeld associator with parameter `c μ`. -/
theorem IsDrinfeldAssociator.rescale {μ : k}
    {Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))} (h : IsDrinfeldAssociator μ Φ)
    (c : k) : IsDrinfeldAssociator (c * μ) (Associator.rescale c (Fin 2) Φ) where
  hexagon := by
    have key := congrArg (PowerSeries.map (scaleVars c (Fin 2)).toRingHom) h.hexagon
    simp only [map_mul, map_one, map_expSeries, map_eval] at key
    have hA : scaleVars c (Fin 2) (FreeAlgebra.ι k (0 : Fin 2)) = c • FreeAlgebra.ι k 0 := by
      simp [scaleVars]
    have hB : scaleVars c (Fin 2) (FreeAlgebra.ι k (1 : Fin 2)) = c • FreeAlgebra.ι k 1 := by
      simp [scaleVars]
    have hC : scaleVars c (Fin 2) (-FreeAlgebra.ι k (0 : Fin 2) - FreeAlgebra.ι k (1 : Fin 2)) =
        c • (-FreeAlgebra.ι k (0 : Fin 2) - FreeAlgebra.ι k (1 : Fin 2)) := by
      rw [map_sub, map_neg, hA, hB, smul_sub, smul_neg]
    have hμ : (2⁻¹ : ℚ) • (c * μ) = c * ((2⁻¹ : ℚ) • μ) := by
      rw [mul_smul_comm]
    rw [hA, hB, hC] at key
    simp only [expSeries_smul] at key
    rw [eval_rescale, eval_rescale, eval_rescale, hμ]
    exact key
  pentagon := by
    have h4T : ∀ (i j l : Fin 4) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l),
        (c • ChordDiagram.HorizontalAlgebra.ι k (ChordDiagram.Chord.mk i j hij)) *
          (c • ChordDiagram.HorizontalAlgebra.ι k (ChordDiagram.Chord.mk i l hil) +
            c • ChordDiagram.HorizontalAlgebra.ι k (ChordDiagram.Chord.mk j l hjl)) =
        (c • ChordDiagram.HorizontalAlgebra.ι k (ChordDiagram.Chord.mk i l hil) +
            c • ChordDiagram.HorizontalAlgebra.ι k (ChordDiagram.Chord.mk j l hjl)) *
          (c • ChordDiagram.HorizontalAlgebra.ι k (ChordDiagram.Chord.mk i j hij)) := by
      intro i j l hij hil hjl
      have hrel : ChordDiagram.HorizontalAlgebra.ι k (ChordDiagram.Chord.mk i j hij) *
          (ChordDiagram.HorizontalAlgebra.ι k (ChordDiagram.Chord.mk i l hil) +
            ChordDiagram.HorizontalAlgebra.ι k (ChordDiagram.Chord.mk j l hjl)) =
          (ChordDiagram.HorizontalAlgebra.ι k (ChordDiagram.Chord.mk i l hil) +
            ChordDiagram.HorizontalAlgebra.ι k (ChordDiagram.Chord.mk j l hjl)) *
          ChordDiagram.HorizontalAlgebra.ι k (ChordDiagram.Chord.mk i j hij) := by
        exact ChordDiagram.HorizontalAlgebra.ι_mul_add i j l hij hil hjl
      rw [← smul_add, smul_mul_smul_comm, smul_mul_smul_comm, hrel]
    have hcomm : ∀ (i j l m : Fin 4) (hij : i ≠ j) (hlm : l ≠ m), i ≠ l → i ≠ m → j ≠ l →
        j ≠ m →
        (c • ChordDiagram.HorizontalAlgebra.ι k (ChordDiagram.Chord.mk i j hij)) *
          (c • ChordDiagram.HorizontalAlgebra.ι k (ChordDiagram.Chord.mk l m hlm)) =
        (c • ChordDiagram.HorizontalAlgebra.ι k (ChordDiagram.Chord.mk l m hlm)) *
          (c • ChordDiagram.HorizontalAlgebra.ι k (ChordDiagram.Chord.mk i j hij)) := by
      intro i j l m hij hlm h1 h2 h3 h4
      have hrel : ChordDiagram.HorizontalAlgebra.ι k (ChordDiagram.Chord.mk i j hij) *
          ChordDiagram.HorizontalAlgebra.ι k (ChordDiagram.Chord.mk l m hlm) =
          ChordDiagram.HorizontalAlgebra.ι k (ChordDiagram.Chord.mk l m hlm) *
          ChordDiagram.HorizontalAlgebra.ι k (ChordDiagram.Chord.mk i j hij) := by
        exact ChordDiagram.HorizontalAlgebra.ι_mul_ι_of_disjoint i j l m hij hlm h1 h2 h3 h4
      rw [smul_mul_smul_comm, smul_mul_smul_comm, hrel]
    have hg : ∀ (i j : Fin 4) (hij : i ≠ j),
        ChordDiagram.HorizontalAlgebra.lift
          (fun x => c • ChordDiagram.HorizontalAlgebra.ι k x) h4T hcomm
          (ChordDiagram.HorizontalAlgebra.chord k i j hij) =
        c • ChordDiagram.HorizontalAlgebra.chord k i j hij := by
      intro i j hij
      rw [ChordDiagram.HorizontalAlgebra.lift_chord]
      rfl
    have key := congrArg (PowerSeries.map (ChordDiagram.HorizontalAlgebra.lift
      (fun x => c • ChordDiagram.HorizontalAlgebra.ι k x) h4T hcomm).toRingHom) h.pentagon
    simp only [map_mul, map_eval, map_add, hg] at key
    simp only [eval_rescale, smul_add]
    exact key
  groupLike := by
    have hcomm : (freeComul k (Fin 2)).comp (scaleVars c (Fin 2)) =
        (Algebra.TensorProduct.map (scaleVars c (Fin 2)) (scaleVars c (Fin 2))).comp
          (freeComul k (Fin 2)) := by
      refine FreeAlgebra.hom_ext (funext fun i => ?_)
      simp [freeComul, scaleVars, TensorProduct.smul_tmul', TensorProduct.tmul_smul]
    have hcomp : ∀ d, GradedCompletion.component (FreeAlgebra.gradedPart k (Fin 2)) d
        (Associator.rescale c (Fin 2) Φ) = scaleVars c (Fin 2)
          (GradedCompletion.component (FreeAlgebra.gradedPart k (Fin 2)) d Φ) := by
      intro d
      show PowerSeries.coeff d
        (Associator.rescale c (Fin 2) Φ : PowerSeries (FreeAlgebra k (Fin 2))) = _
      rw [coe_rescale, PowerSeries.coeff_map]
      rfl
    refine ⟨?_, fun d => ?_⟩
    · rw [hcomp, h.groupLike.component_zero, map_one]
    · rw [hcomp]
      have h1 := congrArg (fun f => f (GradedCompletion.component
        (FreeAlgebra.gradedPart k (Fin 2)) d Φ)) hcomm
      simp only [AlgHom.comp_apply] at h1
      rw [h1, h.groupLike.comul_component d, map_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hcomp, hcomp, Algebra.TensorProduct.map_tmul]
  swap_mul := by
    have key := congrArg (PowerSeries.map (scaleVars c (Fin 2)).toRingHom) h.swap_mul
    simp only [map_mul, map_one, map_eval] at key
    have hA : scaleVars c (Fin 2) (FreeAlgebra.ι k (0 : Fin 2)) = c • FreeAlgebra.ι k 0 := by
      simp [scaleVars]
    have hB : scaleVars c (Fin 2) (FreeAlgebra.ι k (1 : Fin 2)) = c • FreeAlgebra.ι k 1 := by
      simp [scaleVars]
    rw [hA, hB] at key
    rw [eval_rescale, eval_rescale]
    exact key

/-- The Knizhnik–Zamolodchikov series with both variables divided by `2 π i` is a Drinfeld
associator with parameter `1` over the complex numbers. -/
theorem isDrinfeldAssociator_one_rescale_phi :
    IsDrinfeldAssociator (1 : ℂ)
      (rescale (2 * (Real.pi : ℂ) * Complex.I)⁻¹ (Fin 2) KZ.phi) := by
  have h := isDrinfeldAssociator_phi.rescale (2 * (Real.pi : ℂ) * Complex.I)⁻¹
  have hne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rwa [inv_mul_cancel₀ hne] at h

/-- There is a Drinfeld associator with parameter `1` over the complex numbers. -/
theorem exists_isDrinfeldAssociator_one :
    ∃ Φ : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2)), IsDrinfeldAssociator (1 : ℂ) Φ :=
  ⟨_, isDrinfeldAssociator_one_rescale_phi⟩

end Associator
