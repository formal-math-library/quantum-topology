/-
Disjoint curves which do not separate together have different classes.
-/
import Canon.Lemmas.FurtherTheory.CutPieces.Isotopy
import Canon.Surface.CurveClass

/-!
# The classes of the curves of a cut system

## Main results

* `FurtherTheory.CutPieces.injective_mk`: disjoint curves in a closed surface whose common
  complement is connected belong to different isotopy classes.
-/

open Set Function Topology

noncomputable section

namespace FurtherTheory.CutPieces

open Surface

/-- The complement of the cores of disjoint annuli is dense. -/
theorem dense_compl_cores {S : Type*} [TopologicalSpace S] {ι : Type*} {b : ι → Circle × ℝ → S}
    (hb : ∀ i, IsOpenEmbedding (b i))
    (hd : Pairwise fun i j => Disjoint (range (b i)) (range (b j))) :
    Dense (⋃ i, range fun z : Circle => b i (z, 0))ᶜ := by
  intro x
  by_cases hx : x ∈ ⋃ i, range fun z : Circle => b i (z, 0)
  · obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hx
    have h1 : ((z, 0) : Circle × ℝ) ∈ closure (univ ×ˢ {0}ᶜ) := by
      rw [closure_prod_eq, (dense_compl_singleton (0 : ℝ)).closure_eq]
      exact ⟨subset_closure (mem_univ z), mem_univ _⟩
    refine closure_mono ?_ (image_closure_subset_closure_image (hb i).continuous
      (mem_image_of_mem (b i) h1))
    rintro _ ⟨p, ⟨-, hp⟩, rfl⟩ hmem
    obtain ⟨j, w, hw⟩ := mem_iUnion.1 hmem
    obtain rfl : j = i := by
      by_contra hne
      exact disjoint_left.1 (hd hne) ⟨_, hw⟩ ⟨p, rfl⟩
    exact hp (congrArg Prod.snd ((hb j).injective hw)).symm
  · exact subset_closure hx

/-- **Curves of a cut system are not isotopic.**  Disjoint simple closed curves in a closed surface
whose common complement is connected belong to different isotopy classes. -/
theorem injective_mk {S : Type*} [TopologicalSpace S] {g : ℕ} (hS : IsOfType S g 0 0)
    {ι : Type*} [Finite ι] {c : ι → Set S} (hc : ∀ i, IsSimpleClosedCurve (c i))
    (hd : Pairwise (Disjoint on c)) (hU : IsPreconnected (⋃ i, c i)ᶜ) :
    Injective fun i => CurveClass.mk (c i) (hc i) := by
  intro i j hij
  by_contra hne
  have := hS.t2Space
  obtain ⟨b, hb, hbd, hbc⟩ := exists_annuli hS hc hd
  have hdense := dense_compl_cores hb hbd
  simp only [hbc] at hdense
  refine not_isotopicWithCompactSupport (hb j) (c := c i) ?_ ?_
    (hbc j ▸ CurveClass.mk_eq_mk_iff.1 hij)
  · refine (hbd hne).mono_left ?_
    rw [← hbc i]
    rintro _ ⟨z, rfl⟩
    exact mem_range_self _
  · rw [hbc j]
    exact hU.subset_closure (compl_subset_compl.2
      (union_subset (subset_iUnion c i) (subset_iUnion c j))) (hdense.closure_eq ▸ subset_univ _)

end FurtherTheory.CutPieces

end
