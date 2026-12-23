/-
Four-manifolds cut along the slices at time zero.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.TimedEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Necks

/-!
# Cuts at time zero

A four-manifold with a time, which is a cylinder over a closed three-manifold near time zero, is cut
there into the part with negative and that with positive times.

## Main result

* `FurtherProofs.InstantonKnot.exists_isCut_zero`: the necks over the slices.
-/

open scoped Manifold ContDiff
open Set Manifold Function
open Manifold3 (realLine)

noncomputable section

namespace FurtherProofs.InstantonKnot

open Join

variable {Y M : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [TopologicalSpace M]
  [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) M] [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ M]
  {o : Manifold.Orientation (𝓡 3) Y} {oM : Manifold.Orientation (𝓘(ℝ, ℝ).prod (𝓡 3)) M}
  {c : OpenPartialHomeomorph (ℝ × Y) M} {t : M → ℝ}

/-- **A four-manifold is cut at time zero.** -/
theorem exists_isCut_zero (ht : Continuous t) (hs : c.source = Ioo (-1) 1 ×ˢ univ)
    (htc : c.target = {z | |t z| < 1})
    (hc : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ c c.source)
    (hc' : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ c.symm c.target)
    (hp : ∀ q ∈ c.source, (realLine.prod o).PreservesAt oM c q ∧ t (c q) = q.1) {ι : Type}
    {N : ι → Type} [∀ k, TopologicalSpace (N k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (N k)] [∀ k, IsManifold (𝓡 3) ∞ (N k)]
    [∀ k, Nonempty (N k)] {T' : ∀ k, MetricFrame (𝓡 3) (N k) 3}
    {oN : ∀ k, Manifold.Orientation (𝓡 3) (N k)} (hN : ∀ k, (T' k).IsOriented (oN k))
    {a : ∀ k, N k → Y} (ha : ∀ k, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (a k))
    (ho : ∀ k, (oN k).Preserves o (a k)) (hi : Bijective fun p : Σ k, N k => a p.1 p.2)
    {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4} (hT : T.IsOriented oM) {η : Type} [IsEmpty η]
    {K : η → Type} [∀ k, TopologicalSpace (K k)]
    (c' : ∀ k, OpenPartialHomeomorph (ℝ × K k) M) :
    ∃ n : ∀ k, OpenPartialHomeomorph (ℝ × N k) M, IsCut n c' {z | t z < 0} {z | 0 < t z} ∧
      (∀ k p, n k p = c (p.1, a k p.2)) ∧ (∀ k, (T' k).cylinder.IsPositive T (n k)) ∧
        (∀ k, ∀ z ∈ (n k).target, |t z| < 1) ∧ Pairwise (onFun Disjoint fun k => (n k).target) := by
  have hmem {r : ℝ} (hr : r ∈ Ioo (-1) 1) (y : Y) : (r, y) ∈ c.source := hs.ge ⟨hr, mem_univ _⟩
  choose n hn hns hnp using fun k => exists_piece hc hc' (fun q hq => (hp q hq).1) (hN k) (ha k)
    (hi.1.comp (sigma_mk_injective (i := k))) (ho k) hT (s := 0) (S := Ioo (-1) 1) isOpen_Ioo
    fun r hr y => by rw [add_zero]; exact hmem hr y
  simp only [add_zero] at hn
  have hns' (k) : (n k).source = Ioo (-1) 1 ×ˢ univ := (hns k).trans (by ext; simp)
  have hnt (k) {r : ℝ} (y : N k) (hr : r ∈ Ioo (-1) 1) : t (n k (r, y)) = r := by
    rw [hn, (hp _ (hmem hr _)).2]
  refine ⟨n, ?_, hn, hnp, fun k z hz => ?_, fun j k hjk => disjoint_left.2 fun z hz hz' => hjk ?_⟩
  · exact
    { isOpen_left := isOpen_lt ht continuous_const
      isOpen_right := isOpen_lt continuous_const ht
      disjoint := disjoint_left.2 fun z (h : t z < 0) => h.not_gt
      compl_eq := by
        ext z
        simp only [mem_compl_iff, mem_union, mem_ofPred_eq, not_or, not_lt, mem_iUnion, mem_range,
          IsEmpty.exists_iff, or_false]
        refine ⟨fun h => ?_, ?_⟩
        · have h1 : t z = 0 := le_antisymm h.2 h.1
          have h2 : z ∈ c.target := htc.ge (by simp [h1])
          obtain ⟨q, hq, rfl⟩ := c.image_source_eq_target.ge h2
          obtain ⟨⟨k, y⟩, hy⟩ := hi.2 q.2
          rw [(hp q hq).2] at h1
          exact ⟨k, y, (hn k (0, y)).trans (congrArg c (Prod.ext h1.symm hy))⟩
        · rintro ⟨k, y, rfl⟩
          rw [hnt k y (by norm_num)]
          exact ⟨le_rfl, le_rfl⟩
      source_eq := hns'
      source_eq' := isEmptyElim
      mem_left := fun k r y h1 h2 => (hnt k y ⟨h1, h2.trans one_pos⟩).trans_lt h2
      mem_right := fun k r y h1 h2 => h1.trans_eq (hnt k y ⟨by linarith, h2⟩).symm
      mem_right' := isEmptyElim
      mem_left' := isEmptyElim }
  · obtain ⟨p, hp, rfl⟩ := (n k).image_source_eq_target.ge hz
    have hp := ((hns' k).le hp).1
    exact abs_lt.2 ((hnt k p.2 hp).symm ▸ hp)
  · obtain ⟨p, hp, rfl⟩ := (n j).image_source_eq_target.ge hz
    obtain ⟨q, hq, h⟩ := (n k).image_source_eq_target.ge hz'
    rw [hn, hn] at h
    have h1 := c.injOn (hmem ((hns' k).le hq).1 _) (hmem ((hns' j).le hp).1 _) h
    exact congrArg Sigma.fst (@hi.1 ⟨j, p.2⟩ ⟨k, q.2⟩ (congrArg Prod.snd h1).symm)

end FurtherProofs.InstantonKnot
