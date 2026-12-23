/-
Fibred solid tori over small discs of the space of fibres that avoid the boundary.
-/
import Canon.Lemmas.Manifold3.SeifertFibred.TubeAdapt
import Canon.Lemmas.Manifold3.SeifertIsotopy.RestrictBase
import Canon.TuraevViro.GromovNorm.Proofs.Seifert.Bundle

/-!
# Tubes over discs of interior points

In a Seifert fibred space with boundary, a chart of the space of fibres that avoids the fibres on
the boundary carries, over a smaller disc, an open fibred solid torus whose projection is the model
projection in the chart.

## Main results

* `Manifold3.SeifertFibration.exists_tube_of_interior`
-/

open Topology Set

namespace Manifold3

/-- The tube of type `(p, 1)` is a product: after a twist its projection is the first
coordinate. -/
theorem exists_homeomorph_tubeProj_one (p : ℤ) :
    ∃ T : ℂ × Circle ≃ₜ ℂ × Circle, ∀ a, tubeProj p 1 (T a) = a.1 := by
  have h : ∀ (p : ℤ) (a : ℂ × Circle), tubeProj p 1 (tubeProj (-p) 1 a, a.2) = a.1 := fun p a => by
    simp only [tubeProj, pow_one, mul_assoc, ← Circle.coe_mul, ← zpow_add, neg_neg, add_neg_cancel,
      zpow_zero, Circle.coe_one, mul_one]
  exact ⟨⟨⟨fun a => (tubeProj (-p) 1 a, a.2), fun a => (tubeProj p 1 a, a.2),
    fun a => Prod.ext (h p a) rfl, fun a => Prod.ext (by simpa using h (-p) a) rfl⟩,
    continuous_tubeProj.prodMk continuous_snd, continuous_tubeProj.prodMk continuous_snd⟩, h p⟩

/-- **Tubes over discs of interior points.**  Over a smaller disc of a chart of the space of fibres
that avoids the boundary stands a fibred solid torus.  If the fibres run once along it, then the
fibration is a product near the centre. -/
theorem SeifertFibration.exists_tube_of_interior {M : Type*} [TopologicalSpace M]
    (S : SeifertFibration M) {g : ℂ → Quotient S.fibres} (hg : IsOpenEmbedding g)
    (hint : ∀ x z, S.fibreMk x = g z → x ∉ TopManifold.boundary 3 M) :
    ∃ (p : ℤ) (k : ℕ) (φ : ℂ × Circle → M) (ρ : ℝ), 0 < ρ ∧ IsOpenEmbedding φ ∧ k ≠ 0 ∧
      (∀ a, S.fibreMk (φ a) = g (discMap 0 ρ (tubeProj p k a))) ∧
      range φ = S.fibreMk ⁻¹' range (fun z => g (discMap 0 ρ z)) ∧
      (k = 1 → ∃ A ∈ 𝓝 (g 0), ∃ (Φ : M × Quotient S.fibres → Circle)
        (Ψ : Quotient S.fibres × Circle → M), IsTrivialPullback S.fibreMk id A Φ Ψ) := by
  have hU : IsOpen (S.fibreMk ⁻¹' range g) := hg.isOpen_range.preimage S.continuous_fibreMk
  have hsat : ∀ a ∈ S.fibreMk ⁻¹' range g, ∀ b, S.fibres.r a b → b ∈ S.fibreMk ⁻¹' range g :=
    fun a ha b hab => by rwa [mem_preimage, ← S.fibreMk_eq_iff.2 hab]
  obtain ⟨ι, hι, hιr, hιx, -⟩ := SeifertIsotopy.exists_restrict_baseEmbedding S hU hsat
  have hb : TopManifold.boundary 3 (S.fibreMk ⁻¹' range g) = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
    obtain ⟨z, hz⟩ := x.2
    exact hint x z hz.symm
      ((TopManifold.mem_boundary_iff_of_isOpenEmbedding hU.isOpenEmbedding_subtypeVal x).2 hx)
  choose j hj using fun z => show g z ∈ range ι from by
    obtain ⟨x, hx⟩ := S.fibreMk_surjective (g z)
    exact hιr ▸ ⟨x, ⟨z, hx.symm⟩, hx⟩
  obtain ⟨p, k, φ, ρ, hρ, hφ, hφp⟩ := (S.restrict _ hU hsat).exists_adapted_tube hb
    (IsOpenEmbedding.of_comp j hι (by rwa [show ι ∘ j = g from funext hj]))
  have ho : IsOpenEmbedding fun a => (φ a : M) :=
    hU.isOpenEmbedding_subtypeVal.comp hφ.isOpenEmbedding
  have hp : ∀ a, S.fibreMk (φ a) = g (discMap 0 ρ (tubeProj p k a)) := fun a => by
    rw [← hιx, hφp, hj]
  have hr : range (fun a => (φ a : M)) = S.fibreMk ⁻¹' range (fun z => g (discMap 0 ρ z)) := by
    refine Subset.antisymm ?_ fun x ⟨z, hz⟩ => ?_
    · rintro _ ⟨a, rfl⟩
      exact ⟨_, (hp a).symm⟩
    · obtain ⟨b, rfl⟩ := tubeProj_surjective (p := p) hφ.ne_zero z
      obtain ⟨a, ha⟩ := hφ.mem_range b (x := ⟨x, _, hz⟩) ((S.restrict _ hU hsat).fibreMk_eq_iff.1
        (hι.injective (by rw [hιx, hιx, hp]; exact hz)))
      exact ⟨a, congrArg Subtype.val ha⟩
  refine ⟨p, k, fun a => φ a, ρ, hρ, ho, hφ.ne_zero, hp, hr, ?_⟩
  rintro rfl
  obtain ⟨T, hT⟩ := exists_homeomorph_tubeProj_one p
  have hgd := hg.comp (isOpenEmbedding_discMap 0 hρ)
  refine ⟨_, hgd.isOpen_range.mem_nhds ⟨0, congrArg g (discMap_zero 0 ρ)⟩,
    exists_isTrivialPullback_of_isOpenEmbedding (ho.comp T.isOpenEmbedding) hgd
      (fun a => by simp [hp, hT]) ?_⟩
  rw [T.surjective.range_comp (fun a => (φ a : M)), hr]
  exact subset_rfl

end Manifold3
