/-
Fans and framed diagrams for the same circles, otherwise parametrised and numbered.
-/
import Canon.Lemmas.Kuperberg.CircleReverse
import Canon.Lemmas.Manifold3.PointedDiagramCongr
import Canon.Lemmas.FurtherProofs.KuperbergFramed.AngleChange
import Canon.Lemmas.FurtherProofs.KuperbergFramed.PinnedCode

/-!
# The same circles with the same base points

A fan of a handlebody does not depend on the directions of the circles of the diagram, on their
parametrisations and on their numbers, as long as their base points stay.

## Main results

* `HasLooseFan.of_range_eq`: the same fan up to homotopy for the same circles.
* `IsLooselyPresented.of_range_eq`, `IsCombed.of_range_eq`: the same for the diagram.
-/

open Set Filter Kuperberg Topology IsPresentedFraming
open scoped Manifold ContDiff Real

namespace FurtherProofs.KuperbergFramed

variable {B : Type*} [TopologicalSpace B] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {M : Type*} [TopologicalSpace M] [ChartedSpace B M] [IsManifold I ∞ M]
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p} {c c' : Circle → M}

/-- Near the base point the first vector of the frame leaves along a circle, whatever its
parametrisation. -/
theorem exists_leaves_of_isAngleChange {φ : ℝ → ℝ} (hφ : IsAngleChange φ) (hc : IsBasedCircle I c)
    (hc' : IsBasedCircle I c')
    (he : ∀ τ ∈ Ioo 0 (2 * π), c' (Circle.exp τ) = c (Circle.exp (φ τ))) {δ : ℝ} (hδ : 0 < δ) :
    ∃ δ' > 0, ∀ F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p,
      (∀ τ ∈ Ioo 0 δ, 0 < frameVelocity F c τ 0 ∧ frameVelocity F c (-τ) 0 < 0) →
        ∀ τ ∈ Ioo 0 δ', 0 < frameVelocity F c' τ 0 ∧ frameVelocity F c' (-τ) 0 < 0 := by
  have h2 : (0 : ℝ) < 2 * π := by positivity
  obtain ⟨a, ha, ha'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (hφ.tendsto_zero (Ioo_mem_nhdsGT hδ))
  obtain ⟨b, hb, hb'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1
    (hφ.tendsto_two_pi (Ioo_mem_nhdsLT (show 2 * π - δ < 2 * π by linarith)))
  refine ⟨min (2 * π) (min a (2 * π - b)), lt_min h2 (lt_min ha (sub_pos.2 hb)),
    fun F hF τ hτ => ?_⟩
  obtain ⟨hτ0, hτ1⟩ := hτ
  have hτ2 : τ < 2 * π := hτ1.trans_le (min_le_left _ _)
  have hτa : τ < a := hτ1.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hτb : τ < 2 * π - b := hτ1.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  constructor
  · obtain ⟨r, hr, hv⟩ := hφ.exists_frameVelocity (F := F) hc hc' he ⟨hτ0, hτ2⟩
    rw [hv]
    exact mul_pos hr (hF _ (ha' ⟨hτ0, hτa⟩)).1
  · have hτ' : -τ + 2 * π ∈ Ioo 0 (2 * π) := ⟨by linarith, by linarith⟩
    obtain ⟨r, hr, hv⟩ := hφ.exists_frameVelocity (F := F) hc hc' he hτ'
    rw [← frameVelocity_add_two_pi hc'.contMDiff, hv]
    have hmem := hb' (show -τ + 2 * π ∈ Ioo b (2 * π) from ⟨by linarith, by linarith⟩)
    have h1 := (hF (2 * π - φ (-τ + 2 * π)) ⟨by linarith [hmem.2], by linarith [hmem.1]⟩).2
    rw [← frameVelocity_add_two_pi hc.contMDiff, neg_sub, sub_add_cancel] at h1
    exact mul_neg_of_pos_of_neg hr h1

omit [IsManifold I ∞ M] in
/-- A circle run backwards. -/
theorem IsBasedCircle.inv (hc : IsBasedCircle I c) : IsBasedCircle I fun z => c z⁻¹ := by
  refine ⟨hc.isEmbedding.comp (Homeomorph.inv Circle).isEmbedding, ?_, fun τ hτ h0 => ?_⟩
  · have hfun : (fun s : ℝ => c (Circle.exp s)⁻¹) =
        (fun s : ℝ => c (Circle.exp s)) ∘ fun s : ℝ => -s := by
      funext s
      rw [Function.comp_apply, Circle.exp_neg]
    rw [hfun]
    exact hc.contMDiff.comp (contMDiff_iff_contDiff.2 contDiff_neg)
  · have h := frameVelocity_inv (F := fun _ : M => LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)))
      (τ := τ) (hc.contMDiff.mdifferentiableAt (by simp))
    exact hc.velocity_ne_zero (2 * π - τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
      (neg_eq_zero.1 (h.symm.trans h0))

/-- Near the base point the first vector of the frame leaves along a circle on both sides, whatever
the direction and the parametrisation of the circle. -/
theorem exists_leaves_of_range_eq (hc : IsBasedCircle I c) (hc' : IsBasedCircle I c')
    (hr : range c' = range c) (h1 : c' 1 = c 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ δ' > 0, ∀ F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p,
      (∀ τ ∈ Ioo 0 δ, 0 < frameVelocity F c τ 0 ∧ frameVelocity F c (-τ) 0 < 0) →
        ∀ τ ∈ Ioo 0 δ', 0 < frameVelocity F c' τ 0 ∧ frameVelocity F c' (-τ) 0 < 0 := by
  obtain ⟨φ, hφ, he | he⟩ := exists_isAngleChange hc.isEmbedding hc'.isEmbedding hr h1
  · exact exists_leaves_of_isAngleChange hφ hc hc' he hδ
  · obtain ⟨δ', hδ', h⟩ := exists_leaves_of_isAngleChange hφ hc.inv hc' he hδ
    have hinv : ∀ (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p) (τ : ℝ),
        frameVelocity F (fun z => c z⁻¹) τ = -frameVelocity F c (-τ) := fun F τ => by
      rw [frameVelocity_inv (hc.contMDiff.mdifferentiableAt (by simp)),
        ← frameVelocity_add_two_pi (τ := -τ) hc.contMDiff, neg_add_eq_sub]
    refine ⟨δ', hδ', fun F hF => h F fun τ hτ => ?_⟩
    rw [hinv, hinv, neg_neg, PiLp.neg_apply, PiLp.neg_apply, neg_pos, neg_lt_zero]
    exact (hF τ hτ).symm

variable {o : Manifold.Orientation I M} {h : M → ℝ} {σ δ : ℝ} {g : ℕ} {γ γ' : Fin g → Circle → M}
  {χ : EuclideanSpace ℝ (Fin 3) → M}
  {F' : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}

omit [IsManifold I ∞ M] in
/-- The same fan for the same circles. -/
theorem isFan_of_range_eq {D S : Set M} {ε : ℝ} {e Θ : EuclideanSpace ℝ (Fin 3) → M}
    (hΘ : IsFan F D S γ ε e Θ) (ρ : Equiv.Perm (Fin g)) (hγ : ∀ j, IsEmbedding (γ j))
    (hγ' : ∀ j, IsEmbedding (γ' j)) (hr : ∀ j, range (γ' j) = range (γ (ρ j)))
    (h1 : ∀ j, γ' j 1 = γ (ρ j) 1) : IsFan F D S γ' ε e Θ := by
  obtain ⟨a1, a2, a3, a4, ⟨d, hd, hdis, a5, a6⟩, a7, a8, a9, a10⟩ := hΘ
  have key : ∀ j, ∃ d' : Metric.closedBall (0 : ℂ) 1 → M, range d' = range (d (ρ j)) ∧
      IsEmbedding d' ∧ range d' ⊆ D ∧
      (∀ z : Metric.closedBall (0 : ℂ) 1, d' z ∈ S ↔ ‖(z : ℂ)‖ = 1) ∧
      (∀ (z : Metric.closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → d' z = γ' j u) ∧
      ∀ z, IsNeatAt I D S (range d') (d' z) := fun j => by
    obtain ⟨b1, b2, b3, b4, b5⟩ := hd (ρ j)
    obtain ⟨d', c1, c2, c3, c4⟩ := Manifold3.exists_disc_of_range_eq (hγ (ρ j)) (hγ' j) (hr j) b1 b4
    refine ⟨d', c2, c1, c2 ▸ b2, fun z => ?_, c4, fun z => ?_⟩ <;> obtain ⟨z', hz, hz'⟩ := c3 z
    · rw [hz, b3, hz']
    · rw [hz, c2]
      exact b5 z'
  choose d' hr' hd' using key
  refine ⟨a1, a2, a3, a4, ⟨d', hd', fun i j hij => ?_, ?_, ?_⟩, a7, a8, fun x hx hxγ =>
    a9 x hx fun j => ?_, fun j => h1 j ▸ a10 (ρ j)⟩
  · simpa only [Function.onFun, hr'] using hdis (ρ.injective.ne hij)
  · rw [a5, iUnion_congr hr', ρ.surjective.iUnion_comp fun j => range (d j)]
  · rwa [iUnion_congr hr', ρ.surjective.iUnion_comp fun j => range (d j)]
  · obtain ⟨i, rfl⟩ := ρ.surjective j
    exact h1 i ▸ hxγ i

/-- The form of the first vector of a framing on one side of the surface, for the same circles. -/
theorem exists_isSidePinned_of_range_eq (ρ : Equiv.Perm (Fin g)) (hγ : ∀ j, IsBasedCircle I (γ j))
    (hγ' : ∀ j, IsBasedCircle I (γ' j)) (hr : ∀ j, range (γ' j) = range (γ (ρ j)))
    (h1 : ∀ j, γ' j 1 = γ (ρ j) 1) (hδ : 0 < δ) :
    ∃ δ' > 0, ∀ F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p,
      IsSidePinned h σ γ χ δ F → IsSidePinned h σ γ' χ δ' F := by
  choose δ' hδ' hF using fun j =>
    exists_leaves_of_range_eq (hγ (ρ j)) (hγ' j) (hr j) (h1 j) hδ
  have hZ : sideZeros γ' χ σ = sideZeros γ χ σ := by
    rw [sideZeros, sideZeros, ← ρ.surjective.range_comp fun j => γ j 1]
    simp only [h1]
    rfl
  obtain ⟨ε, hε, hεδ⟩ : ∃ ε > 0, ∀ j, ε ≤ δ' j := by
    have : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j, ε ≤ δ' j := eventually_all.2 fun j => by
      filter_upwards [Ioo_mem_nhdsGT (hδ' j)] with ε hε using hε.2.le
    obtain ⟨ε, h, hε⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨ε, hε, h⟩
  exact ⟨ε, hε, fun F hp => ⟨fun j => h1 j ▸ hp.zero (ρ j),
    fun j τ hτ => hF j F (hp.leaves (ρ j)) τ ⟨hτ.1, hτ.2.trans_le (hεδ j)⟩, hp.model, hp.vertical,
    hZ ▸ hp.mem⟩⟩

/-- **The same fan up to homotopy** for the same circles with the same base points. -/
theorem HasLooseFan.of_range_eq (hF : HasLooseFan o h σ γ χ F) (ρ : Equiv.Perm (Fin g))
    (hγ : ∀ j, IsBasedCircle I (γ j)) (hγ' : ∀ j, IsBasedCircle I (γ' j))
    (hr : ∀ j, range (γ' j) = range (γ (ρ j))) (h1 : ∀ j, γ' j 1 = γ (ρ j) 1) :
    HasLooseFan o h σ γ' χ F := by
  obtain ⟨G, Θ, ⟨δ, hδ, K, hK, h2, h3, hp⟩, hΘ⟩ := hF
  obtain ⟨δ', hδ', hp'⟩ :=
    exists_isSidePinned_of_range_eq (h := h) (σ := σ) (χ := χ) ρ hγ hγ' hr h1 hδ
  exact ⟨G, Θ, ⟨δ', hδ', K, hK, h2, h3, fun t => ⟨(hp t).1, hp' _ (hp t).2⟩⟩,
    isFan_of_range_eq hΘ ρ (fun j => (hγ j).isEmbedding) (fun j => (hγ' j).isEmbedding) hr h1⟩

variable {α β β' : Fin g → Circle → M}

/-- A loosely presented framing, for the same upper circles. -/
theorem IsLooselyPresented.of_range_eq (hF : IsLooselyPresented o F h α β χ)
    (ρ : Equiv.Perm (Fin g)) (hβ : ∀ j, IsBasedCircle I (β j)) (hβ' : ∀ j, IsBasedCircle I (β' j))
    (hr : ∀ j, range (β' j) = range (β (ρ j))) (h1 : ∀ j, β' j 1 = β (ρ j) 1) :
    IsLooselyPresented o F h α β' χ := by
  refine ⟨hF.chart, fun v hv i z => ⟨(hF.off v hv i z).1, fun hz => ?_⟩, hF.lower,
    hF.upper.of_range_eq ρ hβ hβ' hr h1⟩
  obtain ⟨w, hw⟩ := hr i ▸ mem_range_self z
  exact (hF.off v hv (ρ i) w).2 (hz.trans hw.symm)

omit [ChartedSpace B M] [IsManifold I ∞ M] in
/-- A Heegaard diagram with the same upper circles. -/
theorem isHeegaardDiagram_of_range_eq [T2Space M] {H₁ H₂ : Set M}
    (hD : Manifold3.IsHeegaardDiagram g H₁ H₂ α β) (ρ : Equiv.Perm (Fin g))
    (hβ' : ∀ j, IsEmbedding (β' j)) (hr : ∀ j, range (β' j) = range (β (ρ j))) :
    Manifold3.IsHeegaardDiagram g H₁ H₂ α β' where
  isHeegaardSplitting := hD.isHeegaardSplitting
  lower_isEmbedding := hD.lower_isEmbedding
  upper_isEmbedding := hβ'
  lower_subset := hD.lower_subset
  upper_subset j := hr j ▸ hD.upper_subset (ρ j)
  lower_disjoint := hD.lower_disjoint
  upper_disjoint i j hij := by
    simpa only [Function.onFun, hr] using hD.upper_disjoint (ρ.injective.ne hij)
  lower_bounds := hD.lower_bounds
  upper_bounds j := by
    obtain ⟨d, b1, b2, b3, b4⟩ := hD.upper_bounds (ρ j)
    obtain ⟨d', c1, c2, c3, c4⟩ :=
      Manifold3.exists_disc_of_range_eq (hD.upper_isEmbedding (ρ j)) (hβ' j) (hr j) b1 b4
    refine ⟨d', c1, c2 ▸ b2, fun z => ?_, c4⟩
    obtain ⟨z', hz, hz'⟩ := c3 z
    rw [hz, b3, hz']
  lower_connected := hD.lower_connected
  upper_connected := by
    rw [iUnion_congr hr, ρ.surjective.iUnion_comp fun j => range (β j)]
    exact hD.upper_connected

/-- A framed diagram with the same upper circles, for which other rotations and twists are given. -/
theorem IsCombed.of_range_eq [T2Space M] {H₁ H₂ : Set M} {θl θu θu' : Fin g → ℝ}
    {ϑl ψl ϑu ψu ϑu' ψu' : Fin g → ℝ → ℝ} (hc : IsCombed o F H₁ H₂ α β h θl ϑl ψl θu ϑu ψu)
    (ρ : Equiv.Perm (Fin g)) (hβ' : ∀ j, IsEmbedding (β' j))
    (hr : ∀ j, range (β' j) = range (β (ρ j)))
    (hu : ∀ j, ∃ ψ₀ ∈ Ioo (-1 : ℝ) 0, IsUpperCircle o F h (β' j) (θu' j) (ϑu' j) (ψu' j) ψ₀) :
    IsCombed o F H₁ H₂ α β' h θl ϑl ψl θu' ϑu' ψu' where
  isFraming := hc.isFraming
  isHeegaardDiagram := isHeegaardDiagram_of_range_eq hc.isHeegaardDiagram ρ hβ' hr
  contMDiff := hc.contMDiff
  eq_lower := hc.eq_lower
  eq_upper := hc.eq_upper
  regular := hc.regular
  lower := hc.lower
  upper := hu

end FurtherProofs.KuperbergFramed
