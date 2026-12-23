/-
Countably many holonomy perturbations of singular connections which detect one-forms.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.Clocks
import Canon.Lemmas.FurtherProofs.SingularForms.SeriesPerturbation

/-!
# Cylinder functions which detect one-forms

Over the three-sphere with cone angle `π` along a link, countably many cylinder functions of the
singular connections detect the coclosed one-forms at the connections without parallel sections.
They give Banach spaces of perturbations for all large weights.

## Main result

* `FurtherProofs.Orbifold.IsSphere.exists_detects_range`
-/

open scoped Manifold Quaternion
open Set TopologicalSpace SingularInstanton
open InstantonFloer.Closed (OrientedFrame)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace RegularPart

variable {n : ℕ} {Γ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {G R : Gram}
  {A₀ : Form} {ζ : SimpleFunction} {T : MetricFrame (𝓡 3) (ConeSphere ζ) 3} {F : QuaternionBundle T}
  [MeasurableSpace (ConeSphere ζ)] [BorelSpace (ConeSphere ζ)]
  {U : Opens (RegularPart (𝓡 3) (ConeSphere ζ))} {o : Manifold.Orientation (𝓡 3) U}
  {e : OrientedFrame o}

/-- **Countably many cylinder functions** of singular connections detect the coclosed one-forms at
the connections without parallel sections, and they give Banach spaces of perturbations. -/
theorem IsSphere.exists_detects_range (h : IsSphere Γ.complement G A₀ R F fun x => x.1)
    (hU : ∀ x, x ∈ U ↔ x.1.1 ∈ Γ.complement)
    (he : F.IsPart e fun i x => ∑ a, R x.1.1.1 i a • A₀ a x.1.1.1) :
    ∃ (φ : ℕ → Form → ℝ) (P : ℕ → SliceTerm F) (C₀ : ℕ → ℝ),
      (∀ i, (P i).IsSmoothTerm ∧ ∀ B ∈ configurationSpace Γ.complement G A₀,
        (P i).function (toForm Γ.complement R (fun x => x.1) F (B - A₀)) = φ i B) ∧
      SliceTerm.Detects (range P) ∧
        ∀ C : ℕ → ℝ, (∀ i, C₀ i ≤ C i) → IsPerturbationSpace Γ.complement G A₀ φ C := by
  obtain ⟨D, P, hP, hd⟩ := he.exists_detects_range
  have hF (i : ℕ) := h.isCylinder_of_cylinderData hU (D i)
  have hPF (i : ℕ) (B : Form) (hB : B ∈ configurationSpace Γ.complement G A₀) :
      (P i).function (toForm Γ.complement R (fun x => x.1) F (B - A₀)) =
        cylinderFunctional (fun j t y => ((D i).q j t y).1.1.1) (D i).h (D i).μ B := by
    rw [(hP i).2 _ (h.isConnection_toForm hB), h.eval_eq_cylinderFunctional hU he]
  obtain ⟨C₀, hC₀⟩ := h.exists_isPerturbationSpace (fun i => ⟨_, _, _, _, hF i, rfl⟩)
    (fun i => (hP i).1) hPF
  exact ⟨_, P, C₀, fun i => ⟨(hP i).1, hPF i⟩, hd, hC₀⟩

end FurtherProofs.Orbifold
