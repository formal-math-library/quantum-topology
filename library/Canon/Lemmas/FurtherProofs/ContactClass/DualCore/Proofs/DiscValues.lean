/-
The values of the parallels of a tube along a disc that ends at its core.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.DualCore.Proofs.LoopFamily
import Canon.Lemmas.FurtherProofs.ContactClass.DualCore.SectionExtension

/-!
# Values along a disc that ends at a core

A punctured disc that ends at the core of a tube meets the parallels of the tube near its puncture.
The values of a local cocycle on these parallels change by conjugation along the disc, so they are
the values of a function near the disc that does the same.

## Main result

* `FurtherProofs.ContactClass.DualCore.IsCoreDisc.exists_values`.
-/

open Set Filter Topology Function IsLocalCocycle

noncomputable section

namespace FurtherProofs.ContactClass.DualCore

variable {X : Type} [TopologicalSpace X] {j : PuncturedTube X} {f : PuncturedDisc → X} {r : ℝ}
  {q : PuncturedDisc → ℝ × PuncturedDisc}

/-- The values on the parallels that a disc meets near the core extend along the disc. -/
theorem IsCoreDisc.exists_values [T2Space X] [ParacompactSpace X] {G : Type*} [Group G]
    {φ : X → X → G} (h : IsCoreDisc j f r q) (hφ : IsLocalCocycle φ) :
    ∃ (N : Set X) (a : X → G), IsOpen N ∧ range f ⊆ N ∧
      (∀ x ∈ N, ∀ᶠ y in 𝓝 x, a x = MulAut.conj (φ x y) • a y) ∧
      ∀ z : PuncturedDisc, ‖(z : ℂ)‖ < r →
        a (f z) = hφ.holonomy _ (Path.Homotopic.Quotient.mk (j.parallel (q z))) := by
  have hconj : IsLocalCocycle fun x y => MulAut.conj (φ x y) :=
    FloerAnalysis.isLocalCocycle_map hφ MulAut.conj
  let D : Set PuncturedDisc := {z | ‖(z : ℂ)‖ < r}
  have hD : IsOpen D := isOpen_lt (by fun_prop) continuous_const
  have hq : Continuous (D.domRestrict q) := h.continuousOn.domRestrict
  have hl : Continuous fun p : D × unitInterval => j.parallel (q p.1) p.2 := by
    refine j.continuous_toFun.comp ?_
    have := hq.comp (continuous_fst (X := D) (Y := unitInterval))
    exact .prodMk (.add (continuous_fst.comp this) (by fun_prop)) (continuous_snd.comp this)
  have hb₀ := follows_holonomy_family (f := fun z : D => j.toFun (q z))
    (l := fun z => j.parallel (q z)) hφ hl
  obtain ⟨b, hb, hbr⟩ := exists_follows_punctured hconj h.isClosedEmbedding.continuous h.pos
    (b₀ := fun z => hφ.holonomy _ (Path.Homotopic.Quotient.mk (j.parallel (q z)))) fun z hz => by
      rw [← map_nhds_subtype_coe_eq_nhds (p := (· ∈ D)) hz (hD.mem_nhds hz), eventually_map]
      filter_upwards [hb₀ ⟨z, hz⟩] with w hw
      rwa [h.apply_eq z hz, h.apply_eq w w.2]
  obtain ⟨N, hN, hfN, a, ha, haN⟩ := exists_extension_nhds hconj
    h.isClosedEmbedding.isClosed_range (b := extend f b 1) (by
      rintro _ ⟨z, rfl⟩
      rw [← h.isClosedEmbedding.isEmbedding.map_nhds_eq, eventually_map]
      filter_upwards [hb z] with w hw
      rwa [h.isClosedEmbedding.injective.extend_apply, h.isClosedEmbedding.injective.extend_apply])
  exact ⟨N, a, hN, hfN, haN, fun z hz => (ha (mem_range_self z)).trans
    ((h.isClosedEmbedding.injective.extend_apply ..).trans (hbr z hz))⟩

end FurtherProofs.ContactClass.DualCore

end
