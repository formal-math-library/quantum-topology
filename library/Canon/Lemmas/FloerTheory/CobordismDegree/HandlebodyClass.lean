/-
Classes of first cohomology of the boundary surface of a handlebody which extend over it.
-/
import Canon.Lemmas.CGP.SurgeryClass
import Canon.Lemmas.FloerAnalysis.BDC.SplittingHomology

/-!
# Extending classes of first cohomology over a handlebody

A class of first cohomology of the boundary surface of a handlebody which vanishes on attaching
circles is the restriction of a class of the handlebody.

## Main results

* `FloerTheory.CobordismDegree.exists_map_eq_of_handlebody`.
-/

open AlgebraicTopology FundamentalGroup Manifold3 Set
open FloerAnalysis.BDC

noncomputable section

namespace FloerTheory.CobordismDegree

variable {M G : Type} [TopologicalSpace M] [AddCommGroup G] {g : ℕ}

/-- **Extension over a handlebody.** -/
theorem exists_map_eq_of_handlebody {H S : Set M} (hSH : S ⊆ H) (e : H ≃ₜ handlebody g)
    (he : ∀ x : H, (x : M) ∈ S ↔ (e x : ℂ × ℝ) ∈ frontier (handlebody g))
    (hS : Surface.IsOfType ↥S g 0 0) (c : Fin g → C(Circle, ↥S))
    (hdisc : ∀ i, ∃ F : Metric.closedBall (0 : ℂ) 1 → M, Continuous F ∧ range F ⊆ H ∧
      ∀ (z : Metric.closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = (c i u : M))
    (v : Fin g → C(↥S, Circle))
    (hv : ∀ i k, Circle.degree ((v i).comp (c k)) = if i = k then 1 else 0)
    {s : singularCohomologyB ℤ ↥S G 1}
    (hs : ∀ i, singularCohomologyB.evalLoop ℤ G (circleLoop (c i)) s = 0) :
    ∃ x : singularCohomologyB ℤ ↥H G 1, singularCohomologyB.map ℤ G 1 (.inclusion hSH) x = s := by
  have := hS.pathConnectedSpace
  have : PathConnectedSpace ↥(handlebody g) :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_handlebody g)
  have : PathConnectedSpace ↥H := e.symm.surjective.pathConnectedSpace e.symm.continuous
  obtain ⟨x₀⟩ : Nonempty ↥S := inferInstance
  obtain ⟨hf, hk⟩ := exists_ker_abMap_eq_closure hSH e he hS x₀ c hdisc v hv
  let θ := singularCohomologyOneEquivHom ℤ ↥S G x₀ s
  let θ' : Additive (Abelianization (FundamentalGroup ↥S x₀)) →+ G :=
    MonoidHom.toAdditiveLeft (Abelianization.lift (AddMonoidHom.toMultiplicativeRight θ))
  have hθ' : (abMap (ContinuousMap.inclusion hSH) (x := x₀) rfl).ker ≤ θ'.ker := by
    rw [hk, AddSubgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    obtain ⟨a, ha⟩ := exists_representsLoop x₀ (c i)
    refine AddMonoidHom.mem_ker.2 ((congrArg θ' (loopCls_eq ha)).trans ?_)
    exact (evalLoop_circleLoop_eq_of_representsLoop s ha).symm.trans (hs i)
  let η := (abMap (ContinuousMap.inclusion hSH) (x := x₀) rfl).liftOfSurjective hf ⟨θ', hθ'⟩
  have hη : ∀ z, η (abMap (ContinuousMap.inclusion hSH) rfl z) = θ' z := fun z =>
    AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨θ', hθ'⟩ z
  refine ⟨(singularCohomologyOneEquivHom ℤ ↥H G (ContinuousMap.inclusion hSH x₀)).symm
    (η.comp (MonoidHom.toAdditive Abelianization.of)),
    (singularCohomologyOneEquivHom ℤ ↥S G x₀).injective ?_⟩
  rw [singularCohomologyOneEquivHom_map, LinearEquiv.apply_symm_apply]
  refine AddMonoidHom.ext fun q => Eq.trans ?_ (hη (Additive.ofMul (Abelianization.of q.toMul)))
  exact congrArg (fun r => η (Additive.ofMul (Abelianization.of r))) (mapOfEq_rfl_apply _ _).symm

/-- **Extension over a handlebody** from a surface embedded as its boundary. -/
theorem exists_map_eq_of_isEmbedding {S : Type} [TopologicalSpace S] {ι : C(S, M)}
    (hι : Topology.IsEmbedding ι) {H : Set M} (hιH : ∀ p, ι p ∈ H) (e : H ≃ₜ handlebody g)
    (he : ∀ x : H, (x : M) ∈ range ι ↔ (e x : ℂ × ℝ) ∈ frontier (handlebody g))
    (hS : Surface.IsOfType S g 0 0) (c : Fin g → C(Circle, S))
    (hdisc : ∀ i, ∃ F : Metric.closedBall (0 : ℂ) 1 → M, Continuous F ∧ range F ⊆ H ∧
      ∀ (z : Metric.closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = ι (c i u))
    (v : Fin g → C(S, Circle))
    (hv : ∀ i k, Circle.degree ((v i).comp (c k)) = if i = k then 1 else 0)
    {s : singularCohomologyB ℤ S G 1}
    (hs : ∀ i, singularCohomologyB.evalLoop ℤ G (circleLoop (c i)) s = 0) :
    ∃ x : singularCohomologyB ℤ ↥H G 1,
      singularCohomologyB.map ℤ G 1 ⟨fun p => ⟨ι p, hιH p⟩, by fun_prop⟩ x = s := by
  let ε : S ≃ₜ range ι := hι.toHomeomorph
  let i : C(S, range ι) := ε
  let r : C(range ι, S) := ε.symm
  have hri : r.comp i = .id S := ContinuousMap.ext ε.symm_apply_apply
  have hr : ∀ (γ : C(Circle, S)), r.comp (i.comp γ) = γ := fun γ => by
    rw [← ContinuousMap.comp_assoc, hri, ContinuousMap.id_comp]
  obtain ⟨x, hx⟩ := exists_map_eq_of_handlebody (range_subset_iff.2 hιH) e he (hS.of_homeomorph ε)
    (fun k => i.comp (c k)) hdisc (fun k => (v k).comp r)
    (fun k l => by rw [ContinuousMap.comp_assoc, hr, hv])
    (s := singularCohomologyB.map ℤ G 1 r s) fun k => by
      rw [singularCohomologyB.evalLoop_map]
      show singularCohomologyB.evalLoop ℤ G (circleLoop (r.comp (i.comp (c k)))) s = 0
      rw [hr, hs]
  refine ⟨x, ?_⟩
  have h := congrArg (singularCohomologyB.map ℤ G 1 i) hx
  rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp, ← LinearMap.comp_apply,
    ← singularCohomologyB.map_comp, hri, singularCohomologyB.map_id] at h
  exact h

end FloerTheory.CobordismDegree
