/-
Admissibility depends only on the sets of circles of a diagram.
-/
import Canon.HeegaardFloer.SpinAdmissible
import Canon.Lemmas.Topology.SphereCone
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Admissibility and the parametrisations of the circles

Two parametrisations of one embedded circle differ by a homeomorphism of the circle, which extends
radially to the disc.  So the discs bounded by the circles of a diagram, and with them the maps
dual to periodic domains, the pairings with the first Chern class and the two kinds of
admissibility, see the circles only as unparametrised circles in any order.

## Main results

* `HeegaardFloer.HasChernPairing.IsDiscSystem.exists_of_range_eq`: the discs.
* `HeegaardFloer.HasChernPairing.congr_range`: the pairing.
* `HeegaardFloer.IsWeaklyAdmissible.congr_range`,
  `HeegaardFloer.IsStronglyAdmissible.congr_range`: admissibility.
-/

open scoped Manifold ContDiff
open Set Metric Topology

noncomputable section

namespace HeegaardFloer

variable {M : Type} [TopologicalSpace M] {g g' : ℕ}

omit [TopologicalSpace M] in
/-- Two families of disjoint circles with one set of ranges have their indices matched. -/
theorem exists_equiv_of_circles {α : Fin g → Circle → M} {α' : Fin g' → Circle → M}
    (hd : Pairwise fun i j => Disjoint (range (α i)) (range (α j)))
    (hd' : Pairwise fun i j => Disjoint (range (α' i)) (range (α' j)))
    (h : (range fun i => range (α' i)) = range fun i => range (α i)) :
    ∃ τ : Fin g' ≃ Fin g, ∀ i, range (α' i) = range (α (τ i)) := by
  have inj : ∀ {m : ℕ} {γ : Fin m → Circle → M},
      (Pairwise fun i j => Disjoint (range (γ i)) (range (γ j))) →
      Function.Injective fun i => range (γ i) := fun {m γ} hγ i j e => by
    by_contra hij
    exact (hγ hij).le_bot ⟨mem_range_self 1, (show range (γ i) = range (γ j) from e) ▸ mem_range_self 1⟩
  exact ⟨(Equiv.ofInjective _ (inj hd')).trans ((Equiv.setCongr h).trans
      (Equiv.ofInjective _ (inj hd)).symm),
    fun i => (congrArg Subtype.val (Equiv.apply_symm_apply (Equiv.ofInjective _ (inj hd))
      ⟨range (α' i), h ▸ mem_range_self i⟩)).symm⟩

/-- Two parametrisations of one embedded circle differ by a homeomorphism of the circle. -/
theorem exists_homeomorph_of_range_eq {c c' : Circle → M} (hc : IsEmbedding c)
    (hc' : IsEmbedding c') (h : range c' = range c) :
    ∃ ψ : Circle ≃ₜ Circle, ∀ u, c (ψ u) = c' u := by
  refine ⟨hc'.toHomeomorph.trans ((Homeomorph.setCongr h).trans hc.toHomeomorph.symm), fun u => ?_⟩
  simp only [Homeomorph.trans_apply]
  exact congrArg Subtype.val
    (hc.toHomeomorph.apply_symm_apply (Homeomorph.setCongr h (hc'.toHomeomorph u)))

namespace HasChernPairing

/-- A system of discs gives one for every other parametrisation and numbering of its circles,
with the same discs as sets. -/
theorem IsDiscSystem.exists_of_range_eq {H H' : Set M} {c : Fin g → Circle → M}
    {c' : Fin g' → Circle → M}
    {F : Fin g → closedBall (0 : ℂ) 1 → M} (hF : IsDiscSystem H H' c F)
    (hc : ∀ i, IsEmbedding (c i)) (hc' : ∀ i, IsEmbedding (c' i))
    {τ : Fin g' ≃ Fin g} (hr : ∀ i, range (c' i) = range (c (τ i))) :
    ∃ F', IsDiscSystem H H' c' F' ∧ (⋃ i, range (F' i)) = ⋃ i, range (F i) := by
  choose ψ hψ using fun i => exists_homeomorph_of_range_eq (hc (τ i)) (hc' i) (hr i)
  let k : Fin g' → sphere (0 : ℂ) 1 ≃ₜ sphere (0 : ℂ) 1 := ψ
  let G : Fin g' → closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 := fun i =>
    Homeomorph.SphereCone.coneHomeomorph (k i)
  have hrange : ∀ i, range (F (τ i) ∘ G i) = range (F (τ i)) := fun i =>
    (G i).surjective.range_comp _
  refine ⟨fun i => F (τ i) ∘ G i, ⟨fun i => ⟨(hF.1 (τ i)).1.comp (G i).isEmbedding,
    (hrange i).trans_subset (hF.1 (τ i)).2.1, fun z => ?_, fun z u hz => ?_⟩, fun i j hij => ?_⟩,
    ?_⟩
  · show F (τ i) (G i z) ∈ H' ↔ _
    rw [(hF.1 (τ i)).2.2.1 (G i z)]
    show ‖Homeomorph.SphereCone.cone (k i) (z : ℂ)‖ = 1 ↔ _
    rw [Homeomorph.SphereCone.norm_cone]
  · show F (τ i) (G i z) = _
    rw [(hF.1 (τ i)).2.2.2 (G i z) (ψ i u) ?_, hψ i u]
    show Homeomorph.SphereCone.cone (k i) (z : ℂ) = _
    rw [hz]
    exact (Homeomorph.SphereCone.cone_of_norm_eq_one (k i) (Circle.norm_coe u)).trans rfl
  · show Disjoint (range (F (τ i) ∘ G i)) (range (F (τ j) ∘ G j))
    rw [hrange, hrange]
    exact hF.2 (τ.injective.ne hij)
  · simp only [hrange]
    exact τ.surjective.iUnion_comp fun i => range (F i)

variable {H₁ H₂ : Set M} {α β : Fin g → Circle → M} {α' β' : Fin g' → Circle → M}

/-- A map dual to a domain is one for every parametrisation and numbering of the circles. -/
theorem IsDual.congr_range {φ : M → ℤ} {θ : M → ℂ} (h : IsDual H₁ H₂ α β φ θ)
    (hα : ∀ i, IsEmbedding (α i)) (hα' : ∀ i, IsEmbedding (α' i)) (hβ : ∀ i, IsEmbedding (β i))
    (hβ' : ∀ i, IsEmbedding (β' i)) {τ σ : Fin g' ≃ Fin g}
    (ha : ∀ i, range (α' i) = range (α (τ i))) (hb : ∀ i, range (β' i) = range (β (σ i))) :
    IsDual H₁ H₂ α' β' φ θ := by
  obtain ⟨F₁, F₂, f₁, f₂, hF₁, hF₂, hc₁, hc₂, hθ₁, hθ₂, hd⟩ := h
  obtain ⟨G₁, hG₁, e₁⟩ := hF₁.exists_of_range_eq hα hα' ha
  obtain ⟨G₂, hG₂, e₂⟩ := hF₂.exists_of_range_eq hβ hβ' hb
  have ea : Manifold3.circleSet α' = Manifold3.circleSet α := by
    simp only [Manifold3.circleSet, ha]
    exact τ.surjective.iUnion_comp fun i => range (α i)
  have eb : Manifold3.circleSet β' = Manifold3.circleSet β := by
    simp only [Manifold3.circleSet, hb]
    exact σ.surjective.iUnion_comp fun i => range (β i)
  exact ⟨G₁, G₂, f₁, f₂, hG₁, hG₂, by rwa [e₁], by rwa [e₂], by rwa [e₁], by rwa [e₂],
    by rwa [ea, eb]⟩

end HasChernPairing

variable [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {H₁ H₂ : Set M}
  {α β : Fin g → Circle → M} {α' β' : Fin g' → Circle → M} {s : Manifold.VectorFieldClass (𝓡 3) M}

/-- The pairing does not see parametrisations and numberings of the circles. -/
theorem HasChernPairing.congr_range {φ : M → ℤ} {k : ℤ}
    (h : HasChernPairing o H₁ H₂ α β φ s k)
    (hα : ∀ i, IsEmbedding (α i)) (hα' : ∀ i, IsEmbedding (α' i)) (hβ : ∀ i, IsEmbedding (β i))
    (hβ' : ∀ i, IsEmbedding (β' i)) {τ σ : Fin g' ≃ Fin g}
    (ha : ∀ i, range (α' i) = range (α (τ i))) (hb : ∀ i, range (β' i) = range (β (σ i))) :
    HasChernPairing o H₁ H₂ α' β' φ s k := by
  obtain ⟨e, he, u, hu, θ, ho, hus, hsm, hθ, hθ1, hd, hk⟩ := h
  exact ⟨e, he, u, hu, θ, ho, hus, hsm, hθ, hθ1,
    hd.congr_range hα hα' hβ hβ' ha hb, hk⟩

variable {z : M}

/-- Weak admissibility does not see parametrisations and numberings of the circles. -/
theorem IsWeaklyAdmissible.congr_range (h : IsWeaklyAdmissible o H₁ H₂ α β z s)
    (hα : ∀ i, IsEmbedding (α i)) (hα' : ∀ i, IsEmbedding (α' i)) (hβ : ∀ i, IsEmbedding (β i))
    (hβ' : ∀ i, IsEmbedding (β' i)) {τ σ : Fin g' ≃ Fin g}
    (ha : ∀ i, range (α' i) = range (α (τ i))) (hb : ∀ i, range (β' i) = range (β (σ i))) :
    IsWeaklyAdmissible o H₁ H₂ α' β' z s := by
  have ea : Manifold3.circleSet α' = Manifold3.circleSet α := by
    simp only [Manifold3.circleSet, ha]
    exact τ.surjective.iUnion_comp fun i => range (α i)
  have eb : Manifold3.circleSet β' = Manifold3.circleSet β := by
    simp only [Manifold3.circleSet, hb]
    exact σ.surjective.iUnion_comp fun i => range (β i)
  intro φ hper hne hk
  rw [ea, eb] at hper hne ⊢
  exact h φ hper hne (hk.congr_range hα' hα hβ' hβ (τ := τ.symm) (σ := σ.symm)
    (fun i => by rw [ha, τ.apply_symm_apply]) fun i => by rw [hb, σ.apply_symm_apply])

/-- Strong admissibility does not see parametrisations and numberings of the circles. -/
theorem IsStronglyAdmissible.congr_range (h : IsStronglyAdmissible o H₁ H₂ α β z s)
    (hα : ∀ i, IsEmbedding (α i)) (hα' : ∀ i, IsEmbedding (α' i)) (hβ : ∀ i, IsEmbedding (β i))
    (hβ' : ∀ i, IsEmbedding (β' i)) {τ σ : Fin g' ≃ Fin g}
    (ha : ∀ i, range (α' i) = range (α (τ i))) (hb : ∀ i, range (β' i) = range (β (σ i))) :
    IsStronglyAdmissible o H₁ H₂ α' β' z s := by
  have ea : Manifold3.circleSet α' = Manifold3.circleSet α := by
    simp only [Manifold3.circleSet, ha]
    exact τ.surjective.iUnion_comp fun i => range (α i)
  have eb : Manifold3.circleSet β' = Manifold3.circleSet β := by
    simp only [Manifold3.circleSet, hb]
    exact σ.surjective.iUnion_comp fun i => range (β i)
  intro φ hper hne n hk
  rw [ea, eb] at hper hne ⊢
  exact h φ hper hne n (hk.congr_range hα' hα hβ' hβ (τ := τ.symm) (σ := σ.symm)
    (fun i => by rw [ha, τ.apply_symm_apply]) fun i => by rw [hb, σ.apply_symm_apply])

end HeegaardFloer

end
