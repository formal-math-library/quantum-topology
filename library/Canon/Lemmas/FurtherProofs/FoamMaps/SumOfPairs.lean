/-
The composite of the maps of two cobordisms is the sum over the marked bundles.
-/
import Canon.Lemmas.FurtherProofs.FoamMaps.JoinOn
import Canon.Lemmas.FurtherProofs.Webs.EntrySums

/-!
# The composite of two maps of chains as a sum over marked bundles

* `FurtherProofs.FoamMaps.Composite.chainMap_comp_eq_sum`: the composite of the maps of chains of
  two cobordisms is the sum of its parts on single marked bundles over their composite.
-/

open scoped Manifold ContDiff
open Set InstantonWeb

noncomputable section

namespace FurtherProofs.FoamMaps.Composite

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U w S' U' w' S'' U'' w'' : Set M} {a : FloerData I S U w} {b : FloerData I S' U' w'}
  {c : FloerData I S'' U'' w''} {S₁ U₁ w₁ S₂ U₂ w₂ S₃ U₃ w₃ : Set (ℝ × M)}
  {X : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₁ U₁ w₁}
  {Y : CylinderCobordism b.metric b.perturbation c.metric c.perturbation S₂ U₂ w₂}
  {Z : CylinderCobordism a.metric a.perturbation c.metric c.perturbation S₃ U₃ w₃}

/-- **The composite of the maps of chains** is the sum of its parts. -/
theorem chainMap_comp_eq_sum [Finite b.CriticalClass] [Finite c.CriticalClass] (h : Composite X Y Z)
    {κ : Type*} {s : Finset κ} {d : κ → MarkedConnection Z.atlas U₃ w₃}
    (hs : ∀ {x y z} (q : X.ModuliSpace x y) (q' : Y.ModuliSpace y z),
      ∃! i, i ∈ s ∧ h.JoinOn (d i) q q')
    (hX : ∀ x y, Finite (X.ModuliSpace x y)) (hY : ∀ y z, Finite (Y.ModuliSpace y z)) :
    Y.chainMap ∘ₗ X.chainMap = ∑ i ∈ s, h.chainMapOn (d i) := by
  have := Fintype.ofFinite b.CriticalClass
  refine Finsupp.linearCombination_comp_linearCombination.trans
    (Finsupp.linearCombination_eq_sum fun x z => ?_)
  refine Eq.trans ?_ (Nat.card_eq_sum_of_existsUnique (fun p : Σ y, X.ModuliSpace x y ×
    Y.ModuliSpace y z => hs p.2.1 p.2.2) fun _ _ => inferInstance)
  simp_rw [Nat.card_sigma, Nat.card_prod]

end FurtherProofs.FoamMaps.Composite
