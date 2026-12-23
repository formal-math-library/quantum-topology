/-
The cluster complex of a seed whose clusters are labelled by tagged triangulations.
-/
import Canon.Cluster.SemifieldClusterComplex
import Canon.MarkedSurface.TaggedArc.Complex
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Order.Zorn

/-!
# Cluster complexes and tagged arc complexes

Label the cluster variables by the tagged arcs, on a closed surface with one marked point by the
plain ones, so that the clusters become the tagged triangulations. Then the cluster complex becomes
the complex of the tagged arcs in use.

## Main results

* `FurtherTheory.MarkedSurface.exists_isTaggedTriangulation`: pairwise compatible tagged arcs lie in
  a tagged triangulation.
* `FurtherTheory.MarkedSurface.notched_eq_empty`: on a closed surface with one marked point only
  plain arcs are compatible with a plain arc.
* `FurtherTheory.MarkedSurface.mem_clusterComplex_iff`: the labelling identifies the complexes.
-/

open Set Cluster ClusterAlgebra MarkedSurface

namespace FurtherTheory.MarkedSurface

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {M : Finset S}

/-- Pairwise compatible tagged arcs lie in a tagged triangulation. -/
theorem exists_isTaggedTriangulation {X : Set (TaggedArc I M)}
    (hX : X.Pairwise TaggedArc.Compatible) : ∃ Δ, X ⊆ Δ ∧ IsTaggedTriangulation Δ := by
  have hsymm : ∀ {α β : TaggedArc I M}, α.Compatible β → β.Compatible α := by
    rintro α β ⟨h1, h2, h3⟩
    refine ⟨h1.imp Eq.symm fun ⟨C, C', h, h', hC⟩ => ⟨C', C, h', h, inter_comm C C' ▸ hC⟩,
      fun hne p hp hp' => (h2 hne.symm p hp' hp).symm, fun he => ?_⟩
    obtain ⟨p, hp, h⟩ := h3 he.symm
    exact ⟨p, he ▸ hp, h.symm⟩
  obtain ⟨Δ, hXΔ, hΔ⟩ := zorn_subset_nonempty {Δ : Set (TaggedArc I M) | Δ.Pairwise
    TaggedArc.Compatible} (fun c hc hchain _ => ⟨⋃₀ c, (pairwise_sUnion hchain.directedOn).2
      fun s hs => hc hs, fun s hs => subset_sUnion_of_mem hs⟩) X hX
  exact ⟨Δ, hXΔ, hΔ.prop, fun α hα => hΔ.mem_of_prop_insert
    (hΔ.prop.insert fun β hβ _ => ⟨hα β hβ, hsymm (hα β hβ)⟩)⟩

/-- If there is one marked point only, a tagged arc compatible with a plain one is plain. -/
theorem notched_eq_empty (hM : M.card = 1) {α β : TaggedArc I M} (h : α.Compatible β)
    (hβ : β.notched = ∅) : α.notched = ∅ := by
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 hM
  have hend : ∀ a : Arc I ({x} : Finset S), a.ends = {x} := fun a => by
    induction a using Quot.ind with
    | mk C =>
      obtain ⟨γ, -, hr, h0, -⟩ := C.2.1
      refine Subset.antisymm (fun y hy => Finset.mem_singleton.1 hy.2) (singleton_subset_iff.2 ?_)
      exact ⟨hr ▸ ⟨0, Finset.mem_singleton.1 h0⟩, Finset.mem_singleton_self x⟩
  refine eq_empty_of_forall_notMem fun y hy => ?_
  obtain rfl : y = x := (hend α.arc).subset (α.notched_subset hy).1
  refine (hβ ▸ notMem_empty y : y ∉ β.notched) ?_
  by_cases he : α.arc = β.arc
  · obtain ⟨p, hp, hiff⟩ := h.2.2 he
    obtain rfl : p = y := (hend α.arc).subset hp
    exact hiff.1 hy
  · exact (h.2.1 he y (hend _ ▸ rfl) (hend _ ▸ rfl)).1 hy

open scoped Classical in
/-- Let the cluster variables be labelled by the tagged arcs, on a closed surface with one marked
point by the plain ones, and the seeds by the tagged triangulations. Then a set of cluster variables
is a simplex of the cluster complex exactly when its labels are one of the tagged arc complex. -/
theorem mem_clusterComplex_iff {P F ι : Type*} [CoefficientSemifield P] [Field F]
    [Algebra (MonoidAlgebra ℤ P) F] [Fintype ι] [DecidableEq ι] {S₀ : SemifieldSeed P F ι}
    {φ : {z : F // z ∈ S₀.clusterVariables} → TaggedArc I M}
    (hφ : BijOn φ univ {α | I.boundary S = ∅ → M.card = 1 → α.notched = ∅})
    {ψ : S₀.exchangeGraph ≃g (taggedFlipGraph I M).induce {Δ | Δ.1 ⊆ range φ}}
    (hψ : ∀ C, (ψ C).1.1 = φ '' C.cluster) (s : Finset {z : F // z ∈ S₀.clusterVariables}) :
    s ∈ S₀.clusterComplex ↔ s.image φ ∈ taggedArcComplex I M := by
  constructor
  · rintro ⟨hne, U, hU, hs⟩
    refine ⟨hne.image φ, (ψ (SemifieldSeed.SeedClass.mk S₀ U hU)).1.2.1.mono ?_⟩
    rw [hψ, Finset.coe_image]
    exact image_mono hs
  · rintro ⟨hne, hs⟩
    obtain ⟨z, hz⟩ := Finset.image_nonempty.1 hne
    obtain ⟨Δ, hsΔ, hΔ⟩ := exists_isTaggedTriangulation hs
    have hsub : Δ ⊆ range φ := fun α hα => by
      obtain ⟨w, -, hw⟩ := hφ.surjOn (show α ∈ {α | _} from fun hb hM => by
        have hplain := hφ.mapsTo (mem_univ z) hb hM
        rcases eq_or_ne α (φ z) with rfl | hne'
        · exact hplain
        · exact notched_eq_empty hM (hΔ.1 hα (hsΔ (Finset.mem_image_of_mem φ hz)) hne') hplain)
      exact ⟨w, hw⟩
    obtain ⟨C, hC⟩ := ψ.surjective ⟨⟨Δ, hΔ⟩, hsub⟩
    obtain rfl : φ '' C.cluster = Δ := (hψ C).symm.trans (congrArg (fun X => X.1.1) hC)
    induction C using Quot.ind with
    | mk U =>
      refine ⟨⟨z, hz⟩, U.1, U.2, fun w hw => ?_⟩
      obtain ⟨w', hw', he⟩ := hsΔ (Finset.mem_image_of_mem φ hw)
      exact hφ.injOn (mem_univ _) (mem_univ _) he ▸ hw'

end FurtherTheory.MarkedSurface
