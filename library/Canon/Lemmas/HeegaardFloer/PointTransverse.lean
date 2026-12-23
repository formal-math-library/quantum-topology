/-
Transversality of every class of discs in a one-point model of the symmetric product.
-/
import Canon.HeegaardFloer.Holomorphic.KnotFiltered
import Canon.Lemmas.HeegaardFloer.PointModel
import Mathlib.Tactic

/-!
# Transversality in a one-point model

In a one-point model of the zero-fold symmetric product the linearised operator of every disc is
onto, both its source and its target being zero.

## Main results

* `HeegaardFloer.PointModel.isTransverseClass`: every class is cut out transversally.
-/

open scoped Manifold ContDiff

namespace HeegaardFloer.PointModel

variable {S : Type*} {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [Subsingleton X] (q : (Fin d → S) → X) (a b : Fin d → Set S)

/-- In dimension zero every class is cut out transversally for every path. -/
theorem isTransverseClass [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] (hd : d = 0)
    (J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    {x y : X} (φ : WhitneyClass (torus.model q a) (torus.model q b) x y) :
    IsKnotFilteredComplex.IsTransverseClass q a b J φ := by
  subst hd
  intro u hu
  let r : StripRep 0 X := (fun p => diskExtension u (stripPoint p), 0, 0, 0)
  have hv : ∀ (T : Set X) (c : X), c ∈ T → tangentVectors (d := 0) T c = Set.univ := fun T c hc =>
    Set.eq_univ_of_forall fun v => ⟨fun _ => c, contMDiff_const, by simp [hc], rfl,
      Subsingleton.elim _ _⟩
  have hi : ∀ A : (Fin 0 → ℂ) →L[ℝ] (Fin 0 → ℂ), A '' realVectors 0 = Set.univ := fun A =>
    Set.eq_univ_of_forall fun v => ⟨0, fun k => k.elim0, Subsingleton.elim _ _⟩
  have hc : ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [Subsingleton F]
      (f : ℝ × ℝ → F) (l : ℝ → F) (σ : ℤˣ), ConvergesAtEnd f l σ := fun F _ _ _ f l σ n =>
    ⟨1, one_pos, 0, 0, fun p _ _ => by
      rw [show (fun p => f p - l p.1) = fun _ => 0 from funext fun _ => Subsingleton.elim _ _,
        iteratedFDerivWithin_fun_zero]
      simp⟩
  have he : ∀ (w : X) (σ : ℤˣ), r.HasEnd w σ := fun w σ =>
    ⟨0, 0, fun _ _ => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩, contDiffOn_const,
      ⟨0, fun p _ _ => by
        rw [Subsingleton.elim (r.map p) w]
        exact mem_extChartAt_source w⟩,
      hc _ _ _ σ, hc _ _ _ σ, hc _ _ _ σ⟩
  obtain ⟨-, hW, hφ, -⟩ := hu
  refine ⟨r, ⟨⟨u, hW, hφ, fun _ _ => rfl⟩,
    fun _ _ => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩, ?_, contDiffOn_const,
    fun t => ⟨?_, ?_⟩, he _ _, he _ _⟩, fun _ _ => rfl, fun ξ _ p _ => Subsingleton.elim _ _,
    fun f hf => ⟨0, ?_, funext fun p => Subsingleton.elim _ _⟩⟩
  · refine contMDiffOn_const.congr fun c _ =>
      show _ = (⟨r.map (0, 0), 0⟩ : TangentBundle 𝓘(ℝ, Fin 0 → ℂ) X) from
        Bundle.TotalSpace.ext (Subsingleton.elim _ _)
          (heq_of_eq (Subsingleton.elim (α := Fin 0 → ℂ) _ _))
  · rw [hi, hv]
    rw [PointModel.torus_model]
    trivial
  · rw [hi, hv]
    rw [PointModel.torus_model]
    trivial
  · exact ⟨(funext fun _ => Subsingleton.elim _ _ : (0 : ℝ × ℝ → Fin 0 → ℂ) = f) ▸ hf,
      fun t => ⟨fun k => k.elim0, fun k => k.elim0⟩⟩

end HeegaardFloer.PointModel
