/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Columns
import Mathlib.Analysis.Convex.Contractible

/-!
# Paths in a piece of a box

## Main results

* `FurtherTheorems.GraphHQFT.homotopic_of_mem_image`: paths with the same ends in a star convex piece
  of an embedded box are homotopic.
-/

open Set
open FieldTheoryResults.SurgeryHQFT (box)
open scoped unitInterval

namespace FurtherTheorems.GraphHQFT

/-- **Paths in a star convex piece of a box** with the same ends are homotopic. -/
theorem homotopic_of_mem_image {Y : Type*} [TopologicalSpace Y] [T2Space Y] {A : Set Y}
    {f : ℝ × ℝ × ℝ → Y} (hf : ContinuousOn f box) (hi : InjOn f box) {K : Set (ℝ × ℝ × ℝ)}
    {o : ℝ × ℝ × ℝ} (hK : StarConvex ℝ o K) (hbox : K ⊆ box) (hA : MapsTo f K A) {a b : A}
    (p q : Path a b) (hp : ∀ t, (p t : Y) ∈ f '' K) (hq : ∀ t, (q t : Y) ∈ f '' K) :
    p.Homotopic q := by
  have : ContractibleSpace K := hK.contractibleSpace ⟨_, (hp 0).choose_spec.1⟩
  have : CompactSpace box := isCompact_iff_compactSpace.1
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  have hemb : Topology.IsEmbedding (box.domRestrict f) :=
    (hf.domRestrict.isClosedEmbedding hi.injective).isEmbedding
  let F : C(K, A) := ⟨fun y => ⟨f y, hA y.2⟩, (hf.mono hbox).domRestrict.subtype_mk _⟩
  have hF : Function.Injective F := fun y z h =>
    Subtype.ext (hi (hbox y.2) (hbox z.2) (congrArg Subtype.val h))
  have lift : ∀ {a b : A} (r : Path a b), (∀ t, (r t : Y) ∈ f '' K) →
      ∃ g : C(I, K), ∀ t, F (g t) = r t := fun r hr => by
    choose g hg using hr
    refine ⟨⟨fun t => ⟨g t, (hg t).1⟩, Continuous.subtype_mk ?_ _⟩, fun t => Subtype.ext (hg t).2⟩
    have : Continuous fun t => (⟨g t, hbox (hg t).1⟩ : box) := by
      rw [hemb.continuous_iff]
      exact (continuous_subtype_val.comp r.continuous).congr fun t => (hg t).2.symm
    exact continuous_subtype_val.comp this
  obtain ⟨g, hg⟩ := lift p hp
  obtain ⟨g', hg'⟩ := lift q hq
  have e₀ : g' 0 = g 0 := hF ((hg' 0).trans (q.source.trans (p.source.symm.trans (hg 0).symm)))
  have e₁ : g' 1 = g 1 := hF ((hg' 1).trans (q.target.trans (p.target.symm.trans (hg 1).symm)))
  obtain rfl : F (g 0) = a := (hg 0).trans p.source
  obtain rfl : F (g 1) = b := (hg 1).trans p.target
  obtain rfl : (⟨g, rfl, rfl⟩ : Path (g 0) (g 1)).map F.continuous = p := Path.ext (funext hg)
  obtain rfl : (⟨g', e₀, e₁⟩ : Path (g 0) (g 1)).map F.continuous = q := Path.ext (funext hg')
  exact (SimplyConnectedSpace.paths_homotopic _ _).map F

end FurtherTheorems.GraphHQFT
