/-
Auxiliary data for singular instanton homology in Sobolev spaces of connections.
-/
import Canon.Lemmas.InstantonFloer.SobolevSections.RegularSolutions
import Canon.Lemmas.FurtherProofs.SingularForms.Tame.SobolevCriticalPoints

/-!
# Auxiliary data in Sobolev spaces

Kronheimer and Mrowka define singular instanton homology for connections of class `L²_k`.  They ask
that all critical points of the perturbed Chern-Simons functional are non-degenerate and irreducible
and that the moduli spaces of solutions over the cylinder are regular.  For a tame perturbation this
is the same as the conditions on smooth connections in `SingularInstanton.AuxData`.

## Main result

* `SingularInstanton.exists_auxData_iff`: **the conditions in Sobolev spaces.**
-/

open scoped Quaternion

namespace SingularInstanton

open FurtherProofs.Orbifold

section

variable {V : Set ℍ[ℝ]} {G : Gram} {A₀ B α β : Form} {f f' : Form → ℝ}

/-- Tame perturbations with the same values have the same gradient. -/
private theorem variation_eq_of_isTame (hf : IsTame V G A₀ f)
    (e : ∀ B ∈ configurationSpace V G A₀, f' B = f B) (hB : B ∈ configurationSpace V G A₀) :
    variation V f' B = variation V f B := by
  obtain ⟨ζ, T, E, R, _, _, P, hs, -, h1⟩ := hf.exists_isSphere
  have hU := hs.isReading.isOpen
  have hV := hs.eq_inter_sphere
  exact ((hs.isVariation (fun B hB => (h1 B hB).trans (e B hB).symm) hB).variation_eq hU hV).trans
    ((hs.isVariation h1 hB).variation_eq hU hV).symm

/-- The conditions on critical points and trajectories only depend on the values of a tame
perturbation on the configuration space. -/
private theorem conditions_of_eq (hf : IsTame V G A₀ f)
    (e : ∀ B ∈ configurationSpace V G A₀, f' B = f B)
    (h : (∀ β ∈ criticalSet V G A₀ f, HasInjectiveHessian V G A₀ f β ∧ IsIrreducible V β) ∧
      ∀ α ∈ criticalSet V G A₀ f, ∀ β ∈ criticalSet V G A₀ f, ∀ A : ℝ → Form,
        IsFlowLine V G A₀ f α β A → IsRegularPath V G A₀ f A) :
    (∀ β ∈ criticalSet V G A₀ f', HasInjectiveHessian V G A₀ f' β ∧ IsIrreducible V β) ∧
      ∀ α ∈ criticalSet V G A₀ f', ∀ β ∈ criticalSet V G A₀ f', ∀ A : ℝ → Form,
        IsFlowLine V G A₀ f' α β A → IsRegularPath V G A₀ f' A := by
  have hv {B : Form} (hB : B ∈ configurationSpace V G A₀) := variation_eq_of_isTame hf e hB
  have hc : criticalSet V G A₀ f' = criticalSet V G A₀ f := Set.ext fun B =>
    and_congr_right fun hB => by rw [IsCriticalPoint, hv hB, IsCriticalPoint]
  obtain ⟨ζ, T, E, R, _, _, P, hs, -, h1⟩ := hf.exists_isSphere
  have hT := hs.isTermOf h1
  have hT' : IsTermOf V R (fun x => x.1) G A₀ f' P := fun B hB => hv hB ▸ hT B hB
  rw [hc]
  refine ⟨fun β hβ => ⟨fun u hu h0 => (h.1 β hβ).1 u hu ?_, (h.1 β hβ).2⟩, fun α hα β hβ A hA => ?_⟩
  · have h2 : perturbedHessian V G f β u = perturbedHessian V G f' β u := by
      simp only [perturbedHessian, hv (hs.line hβ.1 hu _).1]
    rwa [h2]
  · have hA' : IsFlowLine V G A₀ f α β A :=
      ⟨fun t a x hx => hv (hA.2.2.1 t) ▸ hA.1 t a x hx, hA.2⟩
    have h2 := (hs.isTrajectory_toForm hT hα.1 hβ.1 hA').isFlowLine.isConnectionPath
    exact (hs.isRegularPath_iff hT' hA.2.2.1 h2).2 ((hs.isRegularPath_iff hT hA.2.2.1 h2).1
      (h.2 α hα β hβ A hA'))

end

variable {n k : ℕ} {Γ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {G : Gram}
  {A₀ θ : Form} {f : Form → ℝ}

/-- **Auxiliary data in Sobolev spaces.**  Let `G` be an orbifold metric, `A₀` a model connection,
`f` a tame holonomy perturbation and `θ` a connection of the configuration space.  There are
auxiliary data with the metric `G`, the perturbation `f` and the base point `θ` exactly when the
following holds for the connections of class `L²_k`, where `k ≥ 3`: every critical point is
non-degenerate and irreducible, and the linearised operator with gauge fixing is onto, from `L²_k`
to `L²_{k-1}`, at every solution over the cylinder between critical points.  The perturbation only
matters on the configuration space. -/
theorem exists_auxData_iff (hf : IsTame Γ.complement G A₀ f) (hG : IsOrbifoldMetric Γ G)
    (hA₀ : IsSingularModel Γ A₀) (hθ : θ ∈ configurationSpace Γ.complement G A₀) (hk : 3 ≤ k) :
    (∃ a : AuxData Γ A₀, a.metric = G ∧ a.basepoint = θ ∧
      ∀ B ∈ configurationSpace Γ.complement G A₀, a.perturbation B = f B) ↔
      (∀ B ∈ sobolevCriticalSet Γ.complement G A₀ f k,
        IsSobolevNondegenerate Γ.complement G A₀ f k B ∧ IsSobolevIrreducible Γ.complement B) ∧
      ∀ B₁ ∈ criticalSet Γ.complement G A₀ f, ∀ B₀ ∈ criticalSet Γ.complement G A₀ f,
        ∀ A ∈ cylinderSolutions Γ.complement G A₀ f B₁ B₀ k,
          IsSobolevRegular Γ.complement G A₀ f B₁ B₀ k A := by
  have ht {f' : Form → ℝ} (e : ∀ B ∈ configurationSpace Γ.complement G A₀, f' B = f B) :
      IsTame Γ.complement G A₀ f' := by
    obtain ⟨h, F, C, hF, π, hπ, h1⟩ := hf
    exact ⟨h, F, C, hF, π, hπ, fun B hB => (e B hB).trans (h1 B hB)⟩
  have h1 : _ ↔ _ := and_congr_right_iff.2 fun h => forall_isSobolevRegular_iff (k := k) hf hG hA₀
    (fun β hβ => (((hf.forall_mem_criticalSet_iff hk).2 h) β hβ).1) hk
  rw [h1, ← hf.forall_mem_criticalSet_iff hk]
  constructor
  · rintro ⟨a, rfl, rfl, e⟩
    exact conditions_of_eq (ht e) (fun B hB => (e B hB).symm)
      ⟨a.isAdmissible.1, a.isAdmissible.2.1⟩
  · intro h
    obtain ⟨f', h2, e⟩ := hf.exists_isHolonomyPerturbation
    have e' B hB := (e B hB).symm
    obtain ⟨h3, h4⟩ := conditions_of_eq hf e' h
    exact ⟨⟨G, f', θ, h3, h4, hG, h2, (ht e').hasDifferentiableGradient, hA₀, hθ⟩, rfl, rfl, e'⟩

end SingularInstanton
