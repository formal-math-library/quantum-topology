/-
Simplicial fans given by the vectors that span their cones.
-/
import Canon.Lemmas.Links3.Geometry.SimplicialCone
import Canon.Published3.Geometry.SimplicialFan
import Mathlib.Data.Set.Finite.Powerset

/-!
# Simplicial fans given by the vectors that span their cones

* `Published3.isSimplicialFan_of_hull_inf_hull`: finite linearly independent sets of vectors whose
  cones meet in the cone of the common vectors give a simplicial fan, which consists of the cones
  spanned by their subsets.
-/

namespace Published3

open PointedCone Topology

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- Let `T` be a set of finite linearly independent sets of vectors, such that the cones spanned by
two of them meet in the cone spanned by the common vectors. If these cones are locally finite away
from the origin, then the cones spanned by the subsets of the elements of `T` form a simplicial
fan. -/
theorem isSimplicialFan_of_hull_inf_hull {T : Set (Set E)} {U : Set E}
    (hfin : ∀ s ∈ T, s.Finite) (hind : ∀ s ∈ T, LinearIndepOn ℝ id s)
    (hmeet : ∀ s ∈ T, ∀ t ∈ T, hull ℝ s ⊓ hull ℝ t ≤ hull ℝ (s ∩ t))
    (hU : ∀ x, x ∈ U ↔ x ≠ 0 ∧ ∃ s ∈ T, x ∈ hull ℝ s)
    (hloc : ∀ x ∈ U, ∃ V ∈ 𝓝 x, {s ∈ T | ((hull ℝ s : Set E) ∩ V).Nonempty}.Finite) :
    IsSimplicialFan {σ | ∃ s ∈ T, ∃ t ⊆ s, σ = hull ℝ t} U where
  isSimplicial := by
    rintro _ ⟨s, hs, t, hts, rfl⟩
    exact .hull ((hfin s hs).subset hts) ((hind s hs).mono hts)
  mem_of_isFaceOf := by
    rintro _ ⟨s, hs, t, hts, rfl⟩ τ hτ
    obtain ⟨u, hut, rfl⟩ := (isFaceOf_hull_iff ((hind s hs).mono hts)).1 hτ
    exact ⟨s, hs, u, hut.trans hts, rfl⟩
  isFaceOf_inf := by
    rintro _ ⟨s, hs, u, hus, rfl⟩ _ ⟨t, ht, v, hvt, rfl⟩
    have hle : hull ℝ u ⊓ hull ℝ v = hull ℝ (u ∩ v) := by
      refine le_antisymm (fun x hx => ?_) (le_inf (Submodule.span_mono Set.inter_subset_left)
        (Submodule.span_mono Set.inter_subset_right))
      have hst : x ∈ hull ℝ (s ∩ t) :=
        hmeet s hs t ht ⟨Submodule.span_mono hus hx.1, Submodule.span_mono hvt hx.2⟩
      have h1 : x ∈ hull ℝ (u ∩ (s ∩ t)) := by
        rw [← hull_inf_hull (hind s hs) hus Set.inter_subset_left]
        exact ⟨hx.1, hst⟩
      have h2 : x ∈ hull ℝ (v ∩ (s ∩ t)) := by
        rw [← hull_inf_hull (hind t ht) hvt Set.inter_subset_right]
        exact ⟨hx.2, hst⟩
      have h3 : x ∈ hull ℝ (u ∩ (s ∩ t) ∩ (v ∩ (s ∩ t))) := by
        rw [← hull_inf_hull (hind s hs) (Set.inter_subset_left.trans hus)
          (Set.inter_subset_right.trans Set.inter_subset_left)]
        exact ⟨h1, h2⟩
      exact Submodule.span_mono (Set.inter_subset_inter Set.inter_subset_left
        Set.inter_subset_left) h3
    rw [hle]
    exact isFaceOf_hull ((hind s hs).mono hus) Set.inter_subset_left
  mem_iff x := by
    rw [hU]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨s, hs, hx⟩
      exact ⟨_, ⟨s, hs, s, subset_rfl, rfl⟩, hx⟩
    · rintro ⟨_, ⟨s, hs, t, hts, rfl⟩, hx⟩
      exact ⟨s, hs, Submodule.span_mono hts hx⟩
  locallyFinite x hx := by
    obtain ⟨V, hV, hfinV⟩ := hloc x hx
    refine ⟨V, hV, (hfinV.biUnion fun s hs =>
      ((hfin s hs.1).finite_subsets.image fun t => hull ℝ t)).subset ?_⟩
    rintro _ ⟨⟨s, hs, t, hts, rfl⟩, y, hy, hyV⟩
    exact Set.mem_biUnion (show s ∈ {s ∈ T | ((hull ℝ s : Set E) ∩ V).Nonempty} from
      ⟨hs, y, Submodule.span_mono hts hy, hyV⟩) ⟨t, hts, rfl⟩

end Published3
