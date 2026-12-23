import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HeegaardFloer.Invariance.Proofs.StepCases

/-!
# Dual maps on a stage

On a stage at a side every periodic domain has a dual map to the circle, two maps dual to one
function have one value under every character to the units of the integers, and a function with a
dual map is constant on the regions of the surface (Ozsváth and Szabó, *Holomorphic disks and
topological invariants for closed three-manifolds*, Proposition 2.15).

## Main results

* `FurtherProofs.DInvariant.FloerTheory.HFInvariance.exists_isDual_stage`: existence of dual maps.
* `FurtherProofs.DInvariant.FloerTheory.HFInvariance.map_eq_of_isDual_stage`: characters do not see
  the choice.
* `FurtherProofs.DInvariant.FloerTheory.HFInvariance.eq_on_regions_of_isDual`: constancy on the
  regions. -/

open scoped Manifold ContDiff Real

open Set Function

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.HFInvariance

open FurtherProofs.DInvariant

open _root_.FloerAnalysis FurtherProofs.DInvariant.FloerAnalysis _root_.FloerAnalysis.MOV
  FurtherProofs.DInvariant.FloerAnalysis.MOV _root_.FloerAnalysis.MOV.Stage
  FurtherProofs.DInvariant.FloerAnalysis.MOV.Stage _root_.FloerAnalysis.SpinAdmissible
  FurtherProofs.DInvariant.FloerAnalysis.SpinAdmissible

open _root_.HeegaardFloer FurtherProofs.DInvariant.HeegaardFloer
  _root_.HeegaardFloer.HasChernPairing Manifold3

variable {M : Canon.ClosedOrientedManifold 3} (B : Stage M)

/-- **Every periodic domain on the surface of a stage at a side has a dual map.** -/
theorem exists_isDual_stage (hside : IsSide B.side) {b : Set M.carrier} {T : M.carrier → ℤ}
    (hT : IsPeriodicDomain (closure B.side ∩ B.sideᶜ) (circleSet fun i => B.map ∘ B.diagram.lower i)
      (circleSet fun i => B.map ∘ B.diagram.upper i) b T) :
    ∃ θ : C(M.carrier, Circle), IsDual (closure B.side) B.sideᶜ
      (fun i => B.map ∘ B.diagram.lower i) (fun i => B.map ∘ B.diagram.upper i) T
      fun y => (θ y : ℂ) := by
  have hcast : ∀ (γ : Fin B.diagram.d → Circle → B.diagram.Surface),
      circleSet (fun i => B.map ∘ γ (Fin.cast B.diagram.genus_add_k_sub_one i)) =
        circleSet fun i => B.map ∘ γ i := fun γ =>
    (finCongr B.diagram.genus_add_k_sub_one).surjective.iUnion_comp fun i => range (B.map ∘ γ i)
  suffices key : ∀ {g k : ℕ} {α β : Fin (g + k - 1) → Circle → M.carrier} {w : Fin k → M.carrier},
      k = 1 → IsPointedHeegaardDiagram g k (closure B.side) B.sideᶜ α β w →
      IsPeriodicDomain (closure B.side ∩ B.sideᶜ) (circleSet α) (circleSet β) b T →
      ∃ θ : C(M.carrier, Circle), IsDual (closure B.side) B.sideᶜ α β T fun y => (θ y : ℂ) by
    obtain ⟨θ, hθ⟩ := key B.k_eq_one (B.isComplexHeegaardDiagram hside).isPointed
      (by rw [hcast, hcast]; exact hT)
    exact ⟨θ, MOV.isDual_reindex B.diagram.genus_add_k_sub_one hθ⟩
  rintro g k α β w rfl hp hper
  exact Orientation.exists_isDual_of_isPeriodicDomain
    (_root_.Manifold.Orientation.ofOther M.orientation) hp hper

/-- **Maps dual to one function on a stage at a side have one value under every character.** -/
theorem map_eq_of_isDual_stage (hside : IsSide B.side) (δ : C(M.carrier, Circle) →* ℤˣ)
    {T : M.carrier → ℤ} {θ θ' : C(M.carrier, Circle)}
    (h : IsDual (closure B.side) B.sideᶜ (fun i => B.map ∘ B.diagram.lower i)
      (fun i => B.map ∘ B.diagram.upper i) T fun y => (θ y : ℂ))
    (h' : IsDual (closure B.side) B.sideᶜ (fun i => B.map ∘ B.diagram.lower i)
      (fun i => B.map ∘ B.diagram.upper i) T fun y => (θ' y : ℂ)) : δ θ = δ θ' := by
  obtain ⟨l, hl, he⟩ : ∃ l : M.carrier → ℝ, Continuous l ∧
      ∀ x, (θ x : ℂ) = θ' x * Complex.exp (2 * π * l x * Complex.I) := by
    have e := B.diagram.genus_add_k_sub_one
    exact exists_lift_of_isDual (B.isComplexHeegaardDiagram hside).isPointed
      (by fun_prop) (by fun_prop) (fun x => Circle.norm_coe _) (fun x => Circle.norm_coe _)
      (MOV.isDual_reindex (m := B.diagram.genus + B.diagram.k - 1) e.symm (by simpa using h))
      (MOV.isDual_reindex (m := B.diagram.genus + B.diagram.k - 1) e.symm (by simpa using h'))
  have key : δ (θ * θ'⁻¹) = 1 := by
    refine monoidHom_eq_one_of_exp δ _ (l := fun x => 2 * π * l x) (by fun_prop) fun x =>
      Subtype.ext ?_
    show ((θ x * (θ' x)⁻¹ : Circle) : ℂ) = _
    rw [Circle.coe_mul, Circle.coe_inv, he x, Circle.coe_exp]
    field_simp [Circle.coe_ne_zero]
    push_cast
    ring_nf
  rwa [map_mul, map_inv, mul_inv_eq_one] at key

/-- **A function with a dual map is constant on the regions** of the surface of a stage. -/
theorem eq_on_regions_of_isDual {θ : C(M.carrier, Circle)} {T : M.carrier → ℤ}
    (h : IsDual (closure B.side) B.sideᶜ (fun i => B.map ∘ B.diagram.lower i)
      (fun i => B.map ∘ B.diagram.upper i) T fun y => (θ y : ℂ)) :
    ∀ p ∈ offCurves (range ∘ B.diagram.lower) (range ∘ B.diagram.upper),
      ∀ p' ∈ connectedComponentIn (offCurves (range ∘ B.diagram.lower) (range ∘ B.diagram.upper)) p,
        T (B.map p') = T (B.map p) := by
  have hper : IsPeriodicDomain univ (circleSet B.diagram.lower) (circleSet B.diagram.upper) ∅
      (T ∘ B.map) := by
    refine IsPeriodicDomain.comp B.placed.isEmbedding ?_
    rw [image_univ, image_empty, ← B.closure_inter_compl, ← circleSet_comp, ← circleSet_comp]
    exact isPeriodicDomain_of_isDual (continuous_subtype_val.comp θ.continuous)
      (fun _ => Circle.norm_coe _) h fun y hy => (notMem_empty y hy).elim
  intro p hp p' hp'
  exact DomainBoundary.eq_on_regions_of_isPeriodicDomain hper p hp p' hp'

end FurtherProofs.DInvariant.FloerTheory.HFInvariance

end
