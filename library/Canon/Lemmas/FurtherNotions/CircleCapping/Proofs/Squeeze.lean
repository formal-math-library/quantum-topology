/-
Squeezing half discs and collars of boundary circles.
-/
import Canon.Lemmas.Bordism.CollarGerm
import Canon.Lemmas.FurtherNotions.CircleCapping.Basic
import Canon.Lemmas.StatementNotions.OpenModuli.Alexander.Families
import Canon.Lemmas.StatementNotions.OpenModuli.LineFlows

/-!
# Squeezing half discs and collars

Half discs on the boundary of a surface, and collars of boundary circles that do not meet them, are
squeezed together into every neighbourhood of the centres and the circles.

## Main results

* `FurtherNotions.CircleCapping.IsCollars.isSqueezable`
-/

open Set Filter Function Topology Manifold StatementNotions.OpenModuli
open StableMappingClass.EarleEells
open scoped ContDiff

noncomputable section

namespace FurtherNotions.CircleCapping

/-- The centre of the half plane has norm `0`. -/
theorem norm_symm_zero : ‖((𝓡∂ 2).symm 0 : EuclideanHalfSpace 2).1‖ = 0 := by
  rw [HalfSpace.val_symm (by simp), norm_zero]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- Sets that are squeezed inside disjoint sets are squeezed together. -/
theorem isSqueezable_iUnion {ι : Type*} [Finite ι] {K X R : ι → Set S}
    (hR : Pairwise (Disjoint on R)) (hKR : ∀ i, K i ⊆ R i) (hX : ∀ i, ∀ x ∈ X i, K i ∈ 𝓝 x)
    (h : ∀ i U, IsOpen U → X i ⊆ U → ∃ ψ : Move (𝓡∂ 2) ℝ S, (∀ x, ψ.toFun (0, x) = x) ∧
      (∀ t, ∀ x ∉ R i, ψ.toFun (t, x) = x) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K i, ψ.toFun (t, x) ∈ K i) ∧ ∀ x ∈ K i, ψ.toFun (1, x) ∈ U) :
    IsSqueezable (⋃ i, K i) (⋃ i, X i) where
  mem_nhds x hx := by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact mem_of_superset (hX i x hi) (subset_iUnion _ i)
  exists_move U hU hXU := by
    choose N hN0 hNR hNK hN1 using fun i => h i U hU ((subset_iUnion _ i).trans hXU)
    obtain ⟨F, hF, hF'⟩ := exists_move_of_disjoint hR N hNR
    refine ⟨F, fun x => ?_, fun t ht x hx => ?_, fun x hx => ?_⟩
    · by_cases hx : ∃ i, x ∈ R i
      · obtain ⟨i, hi⟩ := hx
        rw [hF i 0 x hi, hN0]
      · exact hF' 0 x fun i hi => hx ⟨i, hi⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      rw [hF i t x (hKR i hi)]
      exact mem_iUnion.2 ⟨i, hNK i t ht x hi⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      rw [hF i 1 x (hKR i hi)]
      exact hN1 i x hi

variable [T2Space S] {U : Set S}

/-- A half disc is squeezed inside a larger one into every neighbourhood of its centre. -/
theorem exists_move_halfDisc {e : EuclideanHalfSpace 2 → S}
    (he : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ e) (hinj : Injective e) {r R : ℝ} (hr : 0 < r)
    (hR : r < R) (hU : IsOpen U) (h0 : e ((𝓡∂ 2).symm 0) ∈ U) :
    ∃ ψ : Move (𝓡∂ 2) ℝ S, (∀ x, ψ.toFun (0, x) = x) ∧
      (∀ t, ∀ x ∉ e '' {y | ‖y.1‖ ≤ R}, ψ.toFun (t, x) = x) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ e '' {y | ‖y.1‖ < r}, ψ.toFun (t, x) ∈ e '' {y | ‖y.1‖ < r}) ∧
      ∀ x ∈ e '' {y | ‖y.1‖ < r}, ψ.toFun (1, x) ∈ U := by
  obtain ⟨δ, hδ, hδU⟩ : ∃ δ > 0, ∀ y : EuclideanHalfSpace 2, ‖y.1‖ < δ → e y ∈ U := by
    obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.1
      ((he.contMDiff.continuous.comp (𝓡∂ 2).continuous_symm).continuousAt.preimage_mem_nhds
        (hU.mem_nhds h0))
    refine ⟨δ, hδ, fun y hy => ?_⟩
    have h1 := hb (mem_ball_zero_iff.2 hy)
    rwa [mem_preimage, comp_apply, show (𝓡∂ 2).symm y.1 = y from (𝓡∂ 2).left_inv y] at h1
  obtain ⟨l, r', Θ, hl, hr', hΘ, hΘr, hΘ1⟩ :=
    exists_isLineFlow (lt_min hδ hr) (min_le_right δ r) hR
  obtain ⟨f, hf, hf'⟩ := hΘ.exists_move_halfPlane hl
  obtain ⟨ψ, hψ, hψ', hψC⟩ := f.exists_implant hinj he
  refine ⟨ψ, fun x => ?_, fun t => hψC _ (fun t y hy => hf' t y (hΘ.eq_self t _ fun h =>
    hy (h.2.trans hr'.le))) t, ?_, ?_⟩
  · by_cases hx : x ∈ range e
    · obtain ⟨y, rfl⟩ := hx
      rw [hψ, hf' 0 y (hΘ.zero _)]
    · exact hψ' 0 x hx
  · rintro t ht _ ⟨y, hy, rfl⟩
    rw [hψ]
    refine mem_image_of_mem e (?_ : ‖_‖ < r)
    rw [hf]
    exact (hΘ.strictMono t hy).trans_le (hΘr t ht.1 r ⟨min_le_right _ _, le_rfl⟩)
  · rintro _ ⟨y, hy, rfl⟩
    rw [hψ]
    refine hδU _ ?_
    rw [hf]
    exact ((hΘ.strictMono 1 hy).trans hΘ1).trans_le (min_le_left _ _)

/-- A collar below a height is squeezed inside the collar into every neighbourhood of the circle. -/
theorem exists_move_collar {c : Cylinder → S}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c) (hinj : Injective c)
    (hU : IsOpen U) (h0 : ∀ y, c (halfLineMk 0, y) ∈ U) :
    ∃ ψ : Move (𝓡∂ 2) ℝ S, (∀ x, ψ.toFun (0, x) = x) ∧
      (∀ t, ∀ x ∉ range c, ψ.toFun (t, x) = x) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ c '' {z | halfLineCoord z.1 < 1},
        ψ.toFun (t, x) ∈ c '' {z | halfLineCoord z.1 < 1}) ∧
      ∀ x ∈ c '' {z | halfLineCoord z.1 < 1}, ψ.toFun (1, x) ∈ U := by
  obtain ⟨δ, hδ, hδU⟩ :=
    exists_forall_halfLineCoord_lt_mem (hU.preimage hc.contMDiff.continuous) h0
  obtain ⟨l, r', Θ, hl, -, hΘ, hΘr, hΘ1⟩ :=
    exists_isLineFlow (lt_min hδ one_pos) (min_le_right δ 1) one_lt_two
  obtain ⟨f, hf⟩ := hΘ.exists_move_cylinder hl
  obtain ⟨ψ, hψ, hψ', -⟩ := f.exists_implant hinj hc
  have hfc : ∀ t z, halfLineCoord (f.toFun (t, z)).1 = Θ t (halfLineCoord z.1) := fun t z => by
    rw [hf]
    exact halfLineCoord_mk_of_nonneg (hΘ.nonneg hl t (halfLineCoord_nonneg _))
  refine ⟨ψ, fun x => ?_, hψ', ?_, ?_⟩
  · by_cases hx : x ∈ range c
    · obtain ⟨z, rfl⟩ := hx
      rw [hψ, hf, hΘ.zero, halfLineMk_coord]
    · exact hψ' 0 x hx
  · rintro t ht _ ⟨z, hz, rfl⟩
    rw [hψ]
    refine mem_image_of_mem c (?_ : halfLineCoord _ < 1)
    rw [hfc]
    exact (hΘ.strictMono t hz).trans_le (hΘr t ht.1 1 ⟨min_le_right _ _, le_rfl⟩)
  · rintro _ ⟨z, hz, rfl⟩
    rw [hψ]
    refine hδU _ ?_
    rw [hfc]
    exact ((hΘ.strictMono 1 hz).trans hΘ1).trans_le (min_le_left _ _)

variable {ι κ : Type} {M : CappedSurface ι} [Finite ι] [Finite κ] {s : κ → ι} {r R : ℝ}
  {c : κ → Cylinder → M.carrier}

/-- **Half discs and collars are squeezed to the centres and the circles.** -/
theorem IsCollars.isSqueezable (hc : IsCollars M s r R c) (hr : 0 < r) (hR : r < R) :
    IsSqueezable (discs M r ∪ low c 1) ((⋃ i ∈ (range s)ᶜ, {M.cap i ((𝓡∂ 2).symm 0)}) ∪
      ⋃ k, range fun y => c k (halfLineMk 0, y)) := by
  have hK : discs M r ∪ low c 1 = (⋃ i : {i // i ∉ range s}, M.cap i '' {y | ‖y.1‖ < r}) ∪
      ⋃ k, c k '' {z | halfLineCoord z.1 < 1} := by
    refine (union_subset (iUnion_subset fun i => ?_) subset_union_right).antisymm
      (union_subset_union_left _ (iUnion_subset fun i =>
        subset_iUnion (fun i => M.cap i '' {y | ‖y.1‖ < r}) i.1))
    by_cases hi : i ∈ range s
    · obtain ⟨k, rfl⟩ := hi
      rintro _ ⟨y, hy : ‖y.1‖ < r, rfl⟩
      exact Or.inr (mem_iUnion.2 ⟨k, hc.subset k ⟨y, hy.le, rfl⟩⟩)
    · exact (subset_iUnion (fun i : {i // i ∉ range s} => M.cap i '' {y | ‖y.1‖ < r})
        ⟨i, hi⟩).trans subset_union_left
  have hX : (⋃ i ∈ (range s)ᶜ, {M.cap i ((𝓡∂ 2).symm 0)}) =
      ⋃ i : {i // i ∉ range s}, {M.cap i ((𝓡∂ 2).symm 0)} := by
    rw [biUnion_eq_iUnion]
    rfl
  have h := isSqueezable_iUnion (ι := {i // i ∉ range s} ⊕ κ)
    (K := Sum.elim (fun i => M.cap i '' {y | ‖y.1‖ < r})
      fun k => c k '' {z | halfLineCoord z.1 < 1})
    (X := Sum.elim (fun i => {M.cap i ((𝓡∂ 2).symm 0)})
      fun k => range fun y => c k (halfLineMk 0, y))
    (R := Sum.elim (fun i => M.cap i '' {y | ‖y.1‖ ≤ R}) fun k => range (c k)) ?_ ?_ ?_ ?_
  · rw [iUnion_sum, iUnion_sum] at h
    rw [hK, hX]
    exact h
  · have hoff : ∀ (i : {i // i ∉ range s}) k,
        Disjoint (M.cap i '' {y | ‖y.1‖ ≤ R}) (range (c k)) := fun i k => by
      rw [disjoint_left]
      rintro _ ⟨y, hy, rfl⟩
      exact hc.notMem k i i.2 y hy
    rintro (i | k) (j | k') hij
    · exact (M.disjoint_cap fun h => hij (congrArg _ (Subtype.ext h))).mono
        (image_subset_range _ _) (image_subset_range _ _)
    · exact hoff i k'
    · exact (hoff j k).symm
    · exact hc.disjoint fun h => hij (congrArg _ h)
  · rintro (i | k)
    · exact image_mono fun y (hy : ‖y.1‖ < r) => (hy.trans hR).le
    · exact image_subset_range _ _
  · rintro (i | k) x hx
    · obtain rfl := hx
      exact (M.isLocalDiffeomorph_cap i).isLocalHomeomorph.isOpenMap.image_mem_nhds
        ((isOpen_lt continuous_subtype_val.norm continuous_const).mem_nhds
          (norm_symm_zero.trans_lt hr))
    · obtain ⟨y, rfl⟩ := hx
      exact (hc.isLocalDiffeomorph k).isLocalHomeomorph.isOpenMap.image_mem_nhds
        ((isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const).mem_nhds
          ((halfLineCoord_mk_of_nonneg le_rfl).trans_lt one_pos))
  · rintro (i | k) U hU hXU
    · exact exists_move_halfDisc (M.isLocalDiffeomorph_cap i) (M.injective_cap i) hr hR hU (hXU rfl)
    · exact exists_move_collar (hc.isLocalDiffeomorph k) (hc.injective k) hU
        fun y => hXU (mem_range_self y)

end FurtherNotions.CircleCapping
