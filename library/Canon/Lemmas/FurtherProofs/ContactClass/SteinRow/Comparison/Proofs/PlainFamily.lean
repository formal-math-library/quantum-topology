/-
A family of circles that bound discs of the tunnels is plain beside thin sets about loops.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Comparison.Proofs.DiscFamily
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.LevelWinding

/-!
# Disc families are plain

Loops on the surface of a surgery on a binding cross the lower circles and the circles of a disc
family at their middles only.  Then the disc family is plain beside each closed set in a thin
neighbourhood of the loops, with which it does not separate the surface.

## Main results

* `FurtherProofs.ContactClass.BookFrame.IsDiscFamily.exists_isPlainFamily`.
-/

open Set Function HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Surgery
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass.BookFrame.IsDiscFamily

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}
  {S : BindingSurgery X K ρ} {B : BookFrame S} {F : WindingFrame B.Surface (B.number + 1)}
  {V : Fin (B.number + 1) → Circle → B.Surface} {T : Fin B.number → ℝ × ℝ → B.Surface}
  {h x : Fin B.number → ℝ}

/-- The common points with the lower circles are off the cores. -/
theorem strip_notMem_core (hV : IsDiscFamily F V T h x) (hF : B.IsFrame F) (k : Fin B.number) :
    T k (1 / 2, 0) ∉ circleSet F.core := by
  obtain ⟨δ, σ, hT⟩ := hF.exists_isTubeFrame
  have hx := hV.strip_middle k 0
  rw [add_zero] at hx
  intro hc
  obtain ⟨j, hj⟩ := mem_iUnion.1 hc
  induction j using Fin.lastCases with
  | last =>
    obtain ⟨u, hu⟩ := hj
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    rw [← hT.index_eq, F.core_exp] at hu
    exact hV.band_notMem k s 0 (by norm_num) (hu ▸ (hV.mem_iff k k _ _
      (Ioo_subset_Icc_self (hV.angle_mem k)) hx).2 ⟨rfl, rfl⟩)
  | cast i =>
    obtain ⟨u, hu⟩ := (hF.range_core i).subset (mem_image_of_mem _ hj)
    rw [hx] at hu
    obtain rfl : i = k := by_contra fun hik =>
      disjoint_left.1 (B.isPageTunnels.isTunnelCharts.2.1 hik) ⟨_, rfl⟩ ⟨_, hu.symm⟩
    exact (hV.height_mem i).1.ne
      (sidePoint_injective (by simp) ((B.isPageTunnels.isTunnelCharts.1 i).2 hu)).1

/-- The circles miss the arcs above the half of the band. -/
theorem disjoint_heightArc (hV : IsDiscFamily F V T h x) {t s : ℝ} (ht : t ∈ Ico (1 / 2) (7 / 8)) :
    Disjoint (heightArc F t s) (circleSet V) := by
  refine disjoint_iUnion_right.2 fun j => disjoint_left.2 ?_
  rintro _ ⟨r, -, rfl⟩ hm
  induction j using Fin.lastCases with
  | last =>
    obtain ⟨u, hu⟩ := hm
    obtain ⟨q, rfl⟩ := Circle.exp_surjective u
    rw [hV.last_eq, show graphCircle (F.band F.μ) (fun _ => 1 / 64) (Circle.exp q) =
      F.band F.μ (q, 1 / 64) from
        Manifold.circleDescent_exp ((F.isBand F.μ).periodic_graph fun _ => rfl) q] at hu
    have h1 := ((F.isBand F.μ).injective (q, 1 / 64) (r, t) (by norm_num)
      (abs_lt.2 ⟨lt_of_lt_of_le (by norm_num) ht.1, ht.2.trans_le (by norm_num)⟩) hu).1
    linarith [ht.1, show 1 / 64 = t from h1]
  | cast i => exact hV.band_notMem i r t ⟨le_trans (by norm_num) ht.1, ht.2.le⟩ hm

/-- **Disc families are plain** beside thin closed sets about loops. -/
theorem exists_isPlainFamily (hV : IsDiscFamily F V T h x) (hF : B.IsFrame F) {t s₁ : ℝ}
    (ht : t ∈ Ico (1 / 2) (7 / 8)) (hs₁ : s₁ ∈ Ioo (F.s₀ - 2 * π) 0)
    {g : Fin B.number → ℝ → B.Surface} (hg : ∀ k, g k (1 / 2) = T k (1 / 2, 0))
    (hlow : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, ∀ i, g k u ∈ range (F.lower i) ↔ i = k.castSucc ∧ u = 1 / 2)
    (hup : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, ∀ i, g k u ∈ range (V i) ↔ i = k.castSucc ∧ u = 1 / 2)
    (hlong : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, g k u ∉ range F.long) :
    ∃ N, IsOpen N ∧ (∀ k, ∀ u ∈ Icc (0 : ℝ) 1, g k u ∈ N) ∧ ∀ Z ⊆ N, IsClosed Z →
      F.band F.μ (s₁, t) ∈ Z → IsPreconnected (Z ∪ circleSet V)ᶜ →
        IsPlainFamily F t s₁ Z (fun _ => 1 / 64) V := by
  have : CompactSpace B.Surface := B.isOfType.compactSpace
  have : T2Space B.Surface := B.toLevel.toHomeomorph.symm.t2Space
  obtain ⟨δ, σ, hT⟩ := hF.exists_isTubeFrame
  have hμ := hT.index_eq
  -- a point of each circle off the loops
  have hy : ∀ k : Fin B.number, ∃ y ∈ range (V k.castSucc), y ≠ g k (1 / 2) := fun k => by
    by_contra! hall
    have h1 := congrArg (fun u : Circle => (u : ℂ).re)
      ((hV.isSmoothEmbedding _).isEmbedding.injective
        ((hall _ (mem_range_self 1)).trans (hall _ (mem_range_self (Circle.exp π))).symm))
    norm_num [Circle.coe_exp, Complex.exp_ofReal_mul_I_re] at h1
  choose y hyV hyg using hy
  have hcl : ∀ {c : Circle → B.Surface}, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c →
      IsClosed (range c) := fun hc => (isCompact_range hc.isEmbedding.continuous).isClosed
  have hN : IsOpen (range F.long ∪ range (V (Fin.last B.number)) ∪
      (circleSet F.lower ∩ circleSet F.core) ∪ range y)ᶜ :=
    ((((hcl F.isRadius.isSmoothEmbedding).union (hcl (hV.isSmoothEmbedding _))).union
      ((isClosed_iUnion_of_finite fun i => hcl (F.lower_isSmoothEmbedding i)).inter
        (isClosed_iUnion_of_finite fun i => hcl (F.isSmoothEmbedding_core i)))).union
      (finite_range y).isClosed).isOpen_compl
  refine ⟨_, hN, fun k u hu => ?_, fun Z hZ hZc hw hc => ?_⟩
  · rintro (((hm | hm) | ⟨hm, hm'⟩) | ⟨j, hj⟩)
    · exact hlong k u hu hm
    · exact (Fin.castSucc_ne_last k) ((hup k u hu _).1 hm).1.symm
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hm
      obtain ⟨-, rfl⟩ := (hlow k u hu i).1 hi
      exact hV.strip_notMem_core hF k (hg k ▸ hm')
    · obtain ⟨hjk, rfl⟩ := (hup k u hu _).1 (hj ▸ hyV j)
      obtain rfl := Fin.castSucc_injective _ hjk
      exact hyg j hj
  have hoff : ∀ {j}, j ≠ F.μ → ∃ i : Fin B.number, j = i.castSucc := fun {j} hj =>
    (Fin.exists_castSucc_eq.2 (hμ ▸ hj)).imp fun _ h => h.symm
  exact
  { isSmoothEmbedding := hV.isSmoothEmbedding
    disjoint := hV.disjoint
    isPreconnected := hV.isPreconnected
    isPreconnected_union := hc
    not_subset := fun j hj hs => by
      obtain ⟨i, rfl⟩ := hoff hj
      exact hZ (hs (hyV i)) (.inr ⟨i, rfl⟩)
    notMem_long := fun j hj u hu => by
      obtain ⟨i, rfl⟩ := hoff hj
      exact disjoint_left.1 (hV.disjoint_long i) ⟨u, rfl⟩ hu
    self_eq := hμ ▸ hV.last_eq
    contDiff := contDiff_const
    periodic := fun _ => rfl
    height_lt := fun _ => by norm_num
    height_ne := by norm_num
    isClosed := hZc
    disjoint_long := disjoint_right.2 fun p hp hp' => hZ hp (.inl (.inl (.inl hp')))
    disjoint_self := disjoint_right.2 fun p hp hp' => hZ hp (.inl (.inl (.inr (hμ ▸ hp'))))
    exists_isOpen := ⟨_, hN, hZ, fun j u hu => by
      obtain ⟨i, rfl⟩ := hoff fun hj => hu (.inl (.inl (.inr ⟨u, by rw [← hμ, ← hj]⟩)))
      exact ⟨fun l v => hV.crosses_lower i l u v, fun l v => hV.crosses_core i l u v,
        fun h => hu (.inl (.inr h))⟩⟩
    height_mem := ⟨ht.1, ht.2.trans_le (by norm_num)⟩
    angle_mem := hs₁
    end_mem := hw
    notMem_arc := fun j _ => ((disjoint_iUnion_right.1 (hV.disjoint_heightArc ht)) j).symm }

end FurtherProofs.ContactClass.BookFrame.IsDiscFamily

end
