/-
The index of loops at the generators of the canonical structure of a fibred manifold.
-/
import Canon.HeegaardFloer.Invariance
import Canon.Lemmas.FloerTheory.TriangleEdges.Proofs.Admissible
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.RegularLevels
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.FibreDegree
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.Proofs.PairingMultiple
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.Proofs.TripleRelations

/-!
# Loops in the canonical structure of a fibration

Let a diagram of a closed three-manifold fibred over the circle, with fibre of genus `g ≥ 2`, be the
first pair of a handle triple.  The fibration is dual to a periodic domain, which is up to sign the
generating one, as its fibre is connected, and its pairing with the canonical `Spin^c` structure is
the Euler characteristic of the fibre.  So the index of a class of discs from a generator of that
structure to itself, less twice its multiplicity at the basepoint, is up to one common sign its
jump across the exceptional circle times `2 - 2 g`.

## Main results

* `FurtherProofs.OpenBook.exists_index_loop`: the index.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Manifold HeegaardFloer HeegaardFloer.CurveFamily HeegaardFloer.HasChernPairing
  Manifold3 FloerAnalysis

noncomputable section

namespace FurtherProofs.OpenBook

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- **Loops in the canonical structure of a fibration.** -/
theorem exists_index_loop (D : AnalyticDiagram o)
    {c : Fin (D.genus + 1 - 1) → Circle → D.Surface} {i₀ : Fin (D.genus + 1 - 1)}
    (hT : IsHandleTriple D.lower D.upper c D.basepoint i₀)
    {ρ : M → ℂ} (hρ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ ρ)
    (hρ1 : ∀ x, ‖ρ x‖ = 1 ∧ mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ρ x ≠ 0)
    {u : (x : M) → TangentSpace (𝓡 3) x}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M)))
    (hpos : BindingSurgery.IsPositive (𝓡 3) ρ u)
    (hu' : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u) {g : ℕ} (hg : 2 ≤ g)
    (hS : _root_.Surface.IsOfType ↥{q | ρ q = 1} g 0 0) :
    (∃ P : D.Surface → ℤ, IsPeriodicDomain univ (circleSet D.lower) (circleSet D.upper)
        {D.basepoint} P ∧ ∃ p ∉ circleSet D.lower ∪ circleSet D.upper, P p ≠ 0) ∧
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      ∀ x ∈ D.spinGenerators (Manifold.VectorFieldClass.mk u hu'),
        HasLoopIndex D.lower D.upper D.basepoint i₀ (ε * (2 - 2 * g)) x.1 := by
  have hC := D.isDiagram.complexStructure
  have hD := D.isDiagram.isPointed
  have : ConnectedSpace M := hD.isHeegaardSplitting.connectedSpace
  have hconn : ConnectedSpace ↥{q | ρ q = 1} := hS.connectedSpace
  obtain ⟨e, he, ho⟩ := DInvariant.FloerAnalysis.SpinPairing.exists_positive_frame o
  have hdeg := ContactClass.two_mul_degree_fibration he ho hρ hρ1 hu hpos hS
  set s := Manifold.VectorFieldClass.mk u hu'
  have hpair {φ : M → ℤ} (hd : IsDual D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
      (fun i => D.inclusion ∘ D.upper i) φ ρ) :
      HasChernPairing o D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
        (fun i => D.inclusion ∘ D.upper i) φ s (2 - 2 * g) :=
    ⟨e, he, u, hu', ρ, ho, rfl, hu, hρ, fun x => (hρ1 x).1, hd, by rw [hdeg]; push_cast; rfl⟩
  have hg0 : (2 - 2 * g : ℤ) ≠ 0 := by omega
  have hinj := hC.isEmbedding.injective
  have hoff {y : M} (hy : y ∈ (D.lowerBody ∩ D.upperBody) \ (circleSet
      (fun i => D.inclusion ∘ D.lower i) ∪ circleSet fun i => D.inclusion ∘ D.upper i)) :
      ∃ p ∉ circleSet D.lower ∪ circleSet D.upper, D.inclusion p = y := by
    obtain ⟨p, rfl⟩ := hC.range_eq.ge hy.1
    rw [circleSet_comp, circleSet_comp, ← image_union] at hy
    exact ⟨p, fun h => hy.2 (mem_image_of_mem _ h), rfl⟩
  -- the dual periodic domain
  obtain ⟨φ, hφ, hdφ⟩ := Orientation.exists_isPeriodicDomain_isDual o hD
    ⟨fun x => ⟨ρ x, mem_sphere_zero_iff_norm.2 (hρ1 x).1⟩, hρ.continuous.subtype_mk _⟩
  have hlift : ¬ ∃ f : M → ℝ, Continuous f ∧ ∀ x, ρ x = Complex.exp (2 * π * f x * Complex.I) := by
    rintro ⟨f, hf, hfρ⟩
    obtain ⟨F₁, F₂, -, -, hF₁, hF₂, -⟩ := id hdφ
    have h0 := hpair (φ := fun _ => 0) ⟨F₁, F₂, f, f, hF₁, hF₂, hf.continuousOn, hf.continuousOn,
      fun y _ => by simp [hfρ, Circle.coe_exp], fun y _ => by simp [hfρ, Circle.coe_exp],
      fun y _ => by simp⟩
    exact hg0 ((chernPairing_eq_mul hD h0 h0 (n := 0) (by simp)).trans (zero_mul _))
  have hφι : IsPeriodicDomain univ (circleSet D.lower) (circleSet D.upper) {D.basepoint}
      (φ ∘ D.inclusion) := by
    refine IsPeriodicDomain.comp hC.isEmbedding ?_
    rwa [image_univ, hC.range_eq, ← circleSet_comp, ← circleSet_comp, image_singleton]
  have hne : ∃ p ∉ circleSet D.lower ∪ circleSet D.upper, (φ ∘ D.inclusion) p ≠ 0 := by
    by_contra! h0
    refine hg0 ((chernPairing_eq_mul hD (hpair hdφ) (hpair hdφ) (n := 0) fun y hy => ?_).trans
      (zero_mul _))
    obtain ⟨p, hp, rfl⟩ := hoff hy
    rw [zero_mul]
    exact h0 p hp
  obtain ⟨E, hE, hgen⟩ := hT.exists_generator hφι hne
  obtain ⟨hST, ha, hb, -, hab, -⟩ := id hT.isPointed
  have := hST.compactSpace
  obtain ⟨θ₀, hθ₀⟩ := DomainDetermines.exists_angle_notMem hb.isCurveFamily ha.isCurveFamily
    (FloerTheory.GradingAgreement.isTransversePair_comm hab).crosses i₀
  have hθ₀' : D.upper i₀ (Circle.exp θ₀) ∉ circleSet D.lower := fun h => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 h
    exact hθ₀ j hj
  obtain ⟨-, y, -, -, hy, -⟩ := FloerTheory.TorsionNonvanishing.exists_null_jumps hST ha hb hab hφι
  have hφE := hgen _ hφι θ₀ (y i₀) hθ₀' (hy i₀ θ₀ hθ₀')
  have hm : (y i₀).natAbs = 1 := natAbs_eq_one_of_isDual o hD hρ.continuous (fun x => (hρ1 x).1) hdφ
    (FloerTheory.TriangleEdges.isPeriodicDomain_extend hC.isEmbedding hC.range_eq hE) (fun q hq => by
      obtain ⟨p, hp, rfl⟩ := hoff hq
      rw [hinj.extend_apply]
      exact hφE p hp) (isPreconnected_iff_preconnectedSpace.2 inferInstance) hlift
  refine ⟨⟨_, hφι, hne⟩, y i₀, Int.natAbs_eq_iff.1 hm, fun x hx φ' μ f θ j hμ hf hθ hj => ?_⟩
  have := SmoothEmbedding.isManifold_real D.Surface
  have hsmooth {γ : Circle → D.Surface} (hγ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ) :
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => γ (Circle.exp θ) :=
    (SmoothEmbedding.contMDiff_and_deriv_ne_zero_of_isSmoothEmbedding_comp
      (ι := (id : D.Surface → D.Surface)) Topology.IsEmbedding.id contMDiff_id
      (fun p => by rw [mfderiv_id]; exact Function.injective_id) (fun _ => rfl) hγ).1
  obtain ⟨hP, hk⟩ := FloerTheory.TriangleEdges.hasChernPairing_loop hD o hC.contMDiff hC.isEmbedding
    hC.injective_mfderiv hC.range_eq ha.isCurveFamily hb.isCurveFamily hab.crosses
    (fun i => hsmooth (ha.1 i)) (fun i => hsmooth (hb.1 i)) x.2 hx hμ hf
  have hfE := hgen _ hP θ j hθ (hj.mono fun ε h => (sub_sub_sub_cancel_right _ _ _).trans h)
  have hmm : y i₀ * y i₀ = 1 := by
    rcases Int.natAbs_eq_iff.1 hm with h | h <;> rw [h] <;> rfl
  have hkey := chernPairing_eq_mul hD hk (hpair hdφ) (n := j * y i₀) fun q hq => by
    obtain ⟨p, hp, rfl⟩ := hoff hq
    have h1 : φ (D.inclusion p) = y i₀ * E p := hφE p hp
    rw [hinj.extend_apply, hfE p hp, h1]
    linear_combination -(j * E p) * hmm
  linear_combination hkey

end FurtherProofs.OpenBook

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
