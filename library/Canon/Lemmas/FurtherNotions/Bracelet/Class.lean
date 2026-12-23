/-
The class of a bracelet in the skein algebra.
-/
import Canon.Lemmas.MarkedSurface.Parallel.CollarCircle
import Canon.Lemmas.MarkedSurface.SimpleCurves
import Canon.Lemmas.FurtherNotions.Bracelet.Levels
import Canon.MarkedSurface.Lamination
import Canon.MarkedSurface.LoopBangle
import Canon.MarkedSurface.LoopBracelet

/-!
# The class of a bracelet

The `k`-th bracelet of a simple loop `L` is the loop that runs `k` times around `L` in an annular
neighbourhood and crosses itself `k - 1` times.  Its class in the skein algebra is the value
`T_k(⟨L⟩)` of the Chebyshev polynomial of the first kind at the class of `L`, which is
`MarkedSurface.bracelet` of the loop `L` with the weight `k`.

* `FurtherNotions.Bracelet.mk_eq_of_isBracelet`: the class of a bracelet.
* `FurtherNotions.Bracelet.bracelet_eq_prod`: the bracelet of a weighted collection of curves is the
  product of the classes of the bracelets of its loops and of the powers of its arcs.
* `FurtherNotions.Bracelet.exists_isBracelet`: on an oriented surface a simple loop has a `k`-th
  bracelet for every `k > 0`.
-/

open Set Topology MarkedSurface Polynomial
open scoped Real

namespace FurtherNotions.Bracelet

variable {S : Type*} [TopologicalSpace S] [T2Space S] {M L B : Set S} {k : ℕ}

/-- **The class of a bracelet.** The class of a `k`-th bracelet of the loop `L` is the Chebyshev
polynomial `T_k` in the class of `L`. -/
theorem mk_eq_of_isBracelet (h : IsBracelet M L k B) :
    SkeinAlgebra.mk M B = aeval (SkeinAlgebra.mk M L) (Chebyshev.C ℤ k) := by
  obtain ⟨hk, c, f, hc, hf, rfl⟩ := h
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨K, J, hKJ, h0, he⟩ := exists_isChain hf
  have hB : ringMap c '' profileCurve f = range fun t : ℝ => c (Circle.exp (2 * π * t), f t) := by
    rw [profileCurve, ← range_comp]
    exact congrArg range (funext fun t => ringMap_mul c (by linarith [(hf.2.2.1 t).1]) _)
  rw [← hB, ← he, hKJ.mk_ringMap hc, if_pos h0]
  norm_cast

/-- The class of a `k`-th bracelet of a loop is the bracelet of the loop with the weight `k`. -/
theorem mk_eq_bracelet_single (h : IsBracelet M L k B) :
    SkeinAlgebra.mk M B = bracelet M (Finsupp.single L k) := by
  have hL : L ∩ M = ∅ := by
    obtain ⟨-, c, -, ⟨-, -, hd, rfl⟩, -⟩ := h
    exact disjoint_iff_inter_eq_empty.1
      (hd.mono_left (image_mono (prod_mono_right (singleton_subset_iff.2 (by simp)))))
  rw [bracelet, Finsupp.prod, Finsupp.support_single _ h.1.ne', Finset.prod_singleton,
    Finsupp.single_eq_same, if_pos hL, mk_eq_of_isBracelet h]

open Classical in
/-- The bracelet of a weighted collection `μ` of curves is the product of the classes of the
`μ C`-th bracelets `B C` of its loops `C` and of the powers of its arcs. -/
theorem bracelet_eq_prod {μ : Set S →₀ ℕ} {B : Set S → Set S}
    (hB : ∀ C ∈ μ.support, C ∩ M = ∅ → IsBracelet M C (μ C) (B C)) :
    bracelet M μ = μ.prod fun C a =>
      if C ∩ M = ∅ then SkeinAlgebra.mk M (B C) else SkeinAlgebra.mk M C ^ a :=
  Finset.prod_congr rfl fun C hC => by
    dsimp only
    split_ifs with h
    · exact (mk_eq_of_isBracelet (hB C hC h)).symm
    · rfl

/-! ### Bracelets exist -/

/-- A simple loop is the image of an embedding of the circle. -/
theorem exists_isEmbedding_circle (hL : IsSimpleLoop M L) :
    ∃ γ : Circle → S, IsEmbedding γ ∧ range γ = L := by
  obtain ⟨hL, hc, hM, hX, -⟩ := hL
  rw [eq_empty_iff_forall_notMem] at hM
  obtain ⟨𝒞, hfin, hU, hdisj, hmem⟩ := hL.exists_finite_simple_curves hX
  obtain ⟨x, hx⟩ := hc.nonempty
  obtain ⟨C, hC, hxC⟩ : ∃ C ∈ 𝒞, x ∈ C := by rwa [← hU] at hx
  have hcirc : ∀ D ∈ 𝒞, ∃ γ : Circle → S, IsEmbedding γ ∧ range γ = D := fun D hD => by
    obtain ⟨-, h⟩ | ⟨γ, -, h1, h2, -⟩ := hmem D hD
    · exact h
    · have h3 : γ 0 ∈ L := hU ▸ mem_sUnion_of_mem (h1 ▸ mem_range_self 0) hD
      exact absurd ⟨h3, h2⟩ (hM _)
  have hcl : ∀ D ∈ 𝒞, IsClosed D := fun D hD => by
    obtain ⟨γ, hγ, rfl⟩ := hcirc D hD
    exact (isCompact_range hγ.continuous).isClosed
  suffices h : L = C from h ▸ hcirc C hC
  refine Subset.antisymm ?_ (hU ▸ subset_sUnion_of_mem hC)
  have h1 : IsClosed (⋃₀ (𝒞 \ {C})) := by
    rw [sUnion_eq_biUnion]
    exact (hfin.subset sdiff_subset).isClosed_biUnion fun D hD => hcl D hD.1
  have h2 : C ∩ ⋃₀ (𝒞 \ {C}) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro y ⟨hy, D, ⟨hD, hne⟩, hyD⟩
    have h3 : y ∈ L := hU ▸ mem_sUnion_of_mem hy hC
    exact hM y ⟨h3, hdisj C hC D hD (Ne.symm hne) ⟨hy, hyD⟩⟩
  have h3 : L ⊆ C ∪ ⋃₀ (𝒞 \ {C}) := fun y hy => by
    obtain ⟨D, hD, hyD⟩ : y ∈ ⋃₀ 𝒞 := hU ▸ hy
    by_cases h : D = C
    · exact Or.inl (h ▸ hyD)
    · exact Or.inr ⟨D, ⟨hD, h⟩, hyD⟩
  refine (isPreconnected_iff_subset_of_disjoint_closed.1 hc.isPreconnected C _ (hcl C hC) h1 h3
    (by rw [h2, inter_empty])).resolve_right fun h => ?_
  exact eq_empty_iff_forall_notMem.1 h2 x ⟨hxC, h hx⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H S] [IsManifold I 1 S]

/-- A simple loop of an oriented surface has an annular neighbourhood. -/
theorem exists_isAnnularNeighbourhood (o : Manifold.Orientation I S) (hE : Module.finrank ℝ E = 2)
    (hM : IsClosed M) (hL : IsSimpleLoop M L) :
    ∃ c : Circle × ℝ → S, IsAnnularNeighbourhood M L c := by
  obtain ⟨γ, hγ, rfl⟩ := exists_isEmbedding_circle hL
  obtain ⟨hD, -, hLM, hX, -⟩ := hL
  have hoff : ∀ z, γ z ∉ M := fun z hz =>
    eq_empty_iff_forall_notMem.1 hLM (γ z) ⟨mem_range_self z, hz⟩
  obtain ⟨c, hc, hinj, hopen, hcM, h0⟩ := exists_collar_circle o hE hγ
    (fun z => (hD.unmarked _ (mem_range_self z) (hoff z)).resolve_right fun h =>
      hX _ ⟨mem_range_self z, hoff z, h⟩) hM.isOpen_compl (range_subset_iff.2 hoff)
  have : CompactSpace ((univ : Set Circle) ×ˢ Icc (-1 : ℝ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_univ.prod isCompact_Icc)
  refine ⟨c, (hc.domRestrict.isClosedEmbedding (injOn_iff_injective.1 hinj)).isEmbedding, hopen,
    disjoint_left.2 fun x hx hxM => hcM hx hxM, ?_⟩
  ext x
  constructor
  · rintro ⟨⟨z, y⟩, ⟨-, rfl⟩, rfl⟩
    exact ⟨z, (h0 z).symm⟩
  · rintro ⟨z, rfl⟩
    exact ⟨(z, 0), ⟨mem_univ _, rfl⟩, h0 z⟩

/-- A simple loop of an oriented surface has a `k`-th bracelet for every `k > 0`. -/
theorem exists_isBracelet (o : Manifold.Orientation I S) (hE : Module.finrank ℝ E = 2)
    (hM : IsClosed M) (hL : IsSimpleLoop M L) (hk : 0 < k) : ∃ B, IsBracelet M L k B := by
  obtain ⟨c, hc⟩ := exists_isAnnularNeighbourhood o hE hM hL
  exact ⟨_, hk, c, braceletProfile k, hc, ⟨contDiff_braceletProfile hk, periodic_braceletProfile hk,
    braceletProfile_mem_Ioo hk, fun _ ht => deriv_braceletProfile_pos hk ht,
    fun _ ht => deriv_braceletProfile_neg hk ht⟩, rfl⟩

end FurtherNotions.Bracelet
