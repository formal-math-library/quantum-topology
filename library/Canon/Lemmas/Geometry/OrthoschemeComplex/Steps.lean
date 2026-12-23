import Canon.Lemmas.Geometry.OrthoschemeComplex.Proper
import Mathlib.Topology.Homotopy.Basic

/-!
# Moving an orthoscheme complex step by step

A map of the vertices that keeps simplices extends to the points. Let `F j` be maps of the
vertices, for the integers `j`, such that a simplex whose lower vertices are moved by `F j` and
whose upper vertices are moved by `F (j + 1)` becomes a simplex, and such that each vertex is moved
in the same way by all `F j` with `j` large. Then moving more and more of the weight of a point,
from the top, by `F (j + 1)` in place of `F j` is a homotopy, and all these homotopies for `j ≥ i`
fit together to one between the map that extends `F i` and the map that extends the last one.

## Main results

* `Geometry.OrthoschemeComplex.continuous_of_weight`: continuity by the weights.
* `Geometry.OrthoschemeComplex.exists_homotopic_of_steps`: the homotopy.
-/

open Filter Topology

namespace Geometry.OrthoschemeComplex

variable {V : Type*} {K : AbstractSimplicialComplex V} {rank : V → ℤ}

section Continuity

variable (hinj : ∀ t ∈ K.faces, Set.InjOn rank (t : Set V))
include hinj

/-- When the ranks are injective on each simplex, the weights are continuous. -/
theorem continuous_weight (v : V) :
    Continuous fun p : OrthoschemeComplex K rank => p.weight v := by
  have h : LipschitzWith 2 fun p : OrthoschemeComplex K rank => p.weight v := fun p q => by
    have := abs_weight_sub_le_two_mul_edist hinj v p q
    rw [edist_dist, Real.dist_eq,
      show |p.weight v - q.weight v| = 2 * (|p.weight v - q.weight v| / 2) by ring,
      ENNReal.ofReal_mul zero_le_two]
    simpa using mul_le_mul_right this 2
  exact h.continuous

/-- A map into the complex is continuous when its weights are continuous and when near each point it
stays in finitely many simplices. -/
theorem continuous_of_weight {Z : Type*} [TopologicalSpace Z] {f : Z → OrthoschemeComplex K rank}
    (hf : ∀ v, Continuous fun z => (f z).weight v)
    (hfin : ∀ z, ∃ A : Finset V, ∀ᶠ y in 𝓝 z, (f y).weight.support ⊆ A) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  obtain ⟨A, hA⟩ := hfin z
  let C := {p : OrthoschemeComplex K rank | p.weight.support ⊆ A}
  have : CompactSpace C := isCompact_iff_compactSpace.1 (isCompact_setOf_support_subset A)
  have hw : Continuous fun (p : C) v => p.1.weight v :=
    continuous_pi fun v => (continuous_weight hinj v).comp continuous_subtype_val
  have he := hw.isClosedEmbedding fun p q h => Subtype.ext (Point.ext (Finsupp.ext (congrFun h)))
  have hU : ContinuousOn f {y | (f y).weight.support ⊆ A} := by
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    have hg : Continuous fun y : {y | (f y).weight.support ⊆ A} => (⟨f y, y.2⟩ : C) :=
      he.isEmbedding.continuous_iff.2
        (continuous_pi fun v => (hf v).comp continuous_subtype_val)
    exact continuous_subtype_val.comp hg
  exact hU.continuousAt hA

end Continuity

/-- The weight of a point above the height of `v`. -/
noncomputable def above (h : V → ℤ) (p : OrthoschemeComplex K rank) (v : V) : ℝ :=
  p.weight.sum fun u r => if h v < h u then r else 0

/-- The part of the weight of `v` within the upper part of total weight `s`. -/
noncomputable def upper (h : V → ℤ) (s : ℝ) (p : OrthoschemeComplex K rank) (v : V) : ℝ :=
  max 0 (min (p.weight v) (s - above h p v))

variable {h : V → ℤ} {s : ℝ} {p : OrthoschemeComplex K rank}

theorem above_eq_sum {A : Finset V} (hA : p.weight.support ⊆ A) (v : V) :
    above h p v = ∑ u ∈ A, if h v < h u then p.weight u else 0 :=
  Finsupp.sum_of_support_subset _ hA _ fun _ _ => by simp

theorem above_nonneg (v : V) : 0 ≤ above h p v :=
  Finset.sum_nonneg fun u _ => by dsimp only; split_ifs <;> simp [p.weight_nonneg u]

/-- The weight above a vertex and its own weight lie above a lower one. -/
theorem above_add_le {u v : V} (huv : h v < h u) : above h p u + p.weight u ≤ above h p v := by
  classical
  have hA : p.weight.support ⊆ insert u p.weight.support := Finset.subset_insert _ _
  have hu : p.weight u = ∑ x ∈ insert u p.weight.support, if x = u then p.weight x else 0 := by
    simp
  rw [above_eq_sum hA, above_eq_sum hA, hu, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  have := p.weight_nonneg x
  rcases eq_or_ne x u with rfl | hx
  · simp [huv]
  · by_cases h1 : h u < h x
    · simp [h1, huv.trans h1, hx]
    · simp only [h1, hx, if_false]
      split_ifs <;> simp [this]

/-- The weight above a vertex and its own weight are at most `1`. -/
theorem above_add_le_one (v : V) : above h p v + p.weight v ≤ 1 := by
  classical
  have hA : p.weight.support ⊆ insert v p.weight.support := Finset.subset_insert _ _
  have hv : p.weight v = ∑ x ∈ insert v p.weight.support, if x = v then p.weight x else 0 := by
    simp
  rw [above_eq_sum hA, hv, ← p.sum_weight,
    Finsupp.sum_of_support_subset _ hA (fun _ r => r) (by simp), ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  have := p.weight_nonneg x
  rcases eq_or_ne x v with rfl | hx
  · simp
  · simp only [hx, if_false, add_zero]
    split_ifs <;> simp [this]

theorem upper_nonneg (v : V) : 0 ≤ upper h s p v := le_max_left _ _

theorem upper_le (v : V) : upper h s p v ≤ p.weight v :=
  max_le (p.weight_nonneg v) (min_le_left _ _)

theorem upper_of_nonpos (hs : s ≤ 0) (v : V) : upper h s p v = 0 :=
  max_eq_left ((min_le_right _ _).trans (by linarith [above_nonneg (h := h) (p := p) v]))

theorem upper_of_one_le (hs : 1 ≤ s) (v : V) : upper h s p v = p.weight v := by
  rw [upper, min_eq_left (by linarith [above_add_le_one (h := h) (p := p) v]),
    max_eq_right (p.weight_nonneg v)]

/-- A vertex with weight in the lower part is not higher than one with weight in the upper part. -/
theorem le_of_upper {u v : V} (hu : upper h s p u < p.weight u) (hv : 0 < upper h s p v) :
    h u ≤ h v := by
  by_contra hlt
  have h1 := above_add_le (p := p) (not_le.1 hlt)
  have h2 : above h p v < s := by
    by_contra hs
    have : upper h s p v ≤ 0 := max_le le_rfl ((min_le_right _ _).trans (by linarith))
    exact hv.not_ge this
  have h3 : s - above h p u < p.weight u := by
    by_contra hs
    exact hu.not_ge ((le_min le_rfl (not_lt.1 hs)).trans (le_max_right _ _))
  linarith

open Classical in
/-- The maps `F` and `G` of the vertices form a **step**: a simplex whose lower vertices are moved
by `F` and whose upper vertices are moved by `G` becomes a simplex. -/
def IsStep (K : AbstractSimplicialComplex V) (h : V → ℤ) (F G : V → V) : Prop :=
  ∀ a b : Finset V, a ∪ b ∈ K.faces → (∀ x ∈ a, ∀ y ∈ b, h x ≤ h y) →
    a.image F ∪ b.image G ∈ K.faces

variable {F G : V → V}

/-- The weights after the upper part of total weight `s` has been moved by `G` and the rest by
`F`. -/
noncomputable def movedWeight (h : V → ℤ) (F G : V → V) (s : ℝ) (p : OrthoschemeComplex K rank) :
    V →₀ ℝ :=
  p.weight.sum fun v r => Finsupp.single (F v) (r - upper h s p v) +
    Finsupp.single (G v) (upper h s p v)

theorem movedWeight_eq_sum {A : Finset V} (hA : p.weight.support ⊆ A) :
    movedWeight h F G s p = ∑ v ∈ A, (Finsupp.single (F v) (p.weight v - upper h s p v) +
      Finsupp.single (G v) (upper h s p v)) := by
  refine Finset.sum_subset hA fun v _ hv => ?_
  have h0 : p.weight v = 0 := Finsupp.notMem_support_iff.1 hv
  have h1 : upper h s p v = 0 := le_antisymm (h0 ▸ upper_le v) (upper_nonneg v)
  simp [h0, h1]

open Classical in
theorem movedWeight_apply {A : Finset V} (hA : p.weight.support ⊆ A) (u : V) :
    movedWeight h F G s p u = ∑ v ∈ A, ((if F v = u then p.weight v - upper h s p v else 0) +
      if G v = u then upper h s p v else 0) := by
  simp only [movedWeight_eq_sum hA, Finsupp.finsetSum_apply, Finsupp.add_apply, Finsupp.single_apply]

open Classical in
/-- The vertices after the move. -/
theorem support_movedWeight_subset :
    (movedWeight h F G s p).support ⊆
      (p.weight.support.filter fun v => upper h s p v < p.weight v).image F ∪
        (p.weight.support.filter fun v => 0 < upper h s p v).image G := by
  intro u hu
  rw [Finsupp.mem_support_iff, movedWeight_apply subset_rfl] at hu
  obtain ⟨v, hv, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
  by_cases hF : F v = u ∧ upper h s p v < p.weight v
  · exact Or.inl ⟨v, Finset.mem_filter.2 ⟨hv, hF.2⟩, hF.1⟩
  · refine Or.inr ⟨v, Finset.mem_filter.2 ⟨hv, ?_⟩, ?_⟩
    · refine (upper_nonneg v).lt_of_ne' fun h0 => hne ?_
      rw [h0]
      simp only [sub_zero, ite_self, add_zero]
      rw [h0] at hF
      split_ifs with hu'
      · exact le_antisymm (not_lt.1 fun h' => hF ⟨hu', h'⟩) (p.weight_nonneg v)
      · rfl
    · by_contra hG
      rw [if_neg hG, add_zero] at hne
      split_ifs at hne with hu'
      · exact hF ⟨hu', (upper_le v).lt_of_ne fun h' => hne (sub_eq_zero.2 h'.symm)⟩
      · exact hne rfl

theorem sum_movedWeight : ((movedWeight h F G s p).sum fun _ r => r) = 1 := by
  classical
  rw [movedWeight_eq_sum subset_rfl, ← Finsupp.sum_finsetSum_index (fun _ => rfl) fun _ _ _ => rfl,
    ← p.sum_weight]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, Finsupp.sum_single_index rfl,
    Finsupp.sum_single_index rfl, sub_add_cancel]

/-- The weights form a point when the maps form a step. -/
noncomputable def moved (hFG : IsStep K h F G) (s : ℝ) (p : OrthoschemeComplex K rank) :
    OrthoschemeComplex K rank where
  weight := movedWeight h F G s p
  weight_nonneg u := by
    classical
    rw [movedWeight_apply subset_rfl]
    refine Finset.sum_nonneg fun v _ => add_nonneg ?_ ?_ <;> split_ifs
    exacts [sub_nonneg.2 (upper_le v), le_rfl, upper_nonneg v, le_rfl]
  sum_weight := sum_movedWeight
  support_mem := by
    classical
    refine (K.isRelLowerSet_faces (hFG _ _ ?_ fun x hx y hy => ?_)).2 support_movedWeight_subset ?_
    · convert p.support_mem
      rw [← Finset.filter_or, Finset.filter_eq_self]
      intro v hv
      have := (p.weight_nonneg v).lt_of_ne' (Finsupp.mem_support_iff.1 hv)
      rcases (upper_nonneg (h := h) (s := s) (p := p) v).eq_or_lt with h0 | h0
      · exact Or.inl (h0 ▸ this)
      · exact Or.inr h0
    · exact le_of_upper (Finset.mem_filter.1 hx).2 (Finset.mem_filter.1 hy).2
    · rw [Finsupp.support_nonempty_iff]
      intro h0
      have := sum_movedWeight (h := h) (F := F) (G := G) (s := s) (p := p)
      simp [h0] at this

/-- When both maps agree with `F'` on the vertices of a point, it moves by `F'`. -/
theorem movedWeight_eq_mapDomain {F' : V → V}
    (hF : ∀ v ∈ p.weight.support, upper h s p v ≠ p.weight v → F v = F' v)
    (hG : ∀ v ∈ p.weight.support, upper h s p v ≠ 0 → G v = F' v) :
    movedWeight h F G s p = p.weight.mapDomain F' := by
  refine Finset.sum_congr rfl fun v hv => ?_
  dsimp only
  rcases eq_or_ne (upper h s p v) (p.weight v) with h1 | h1
  · rw [h1, sub_self, Finsupp.single_zero, zero_add]
    rw [hG v hv (h1 ▸ Finsupp.mem_support_iff.1 hv)]
  · rcases eq_or_ne (upper h s p v) 0 with h0 | h0
    · rw [h0, sub_zero, Finsupp.single_zero, add_zero, hF v hv h1]
    · rw [hF v hv h1, hG v hv h0, ← Finsupp.single_add, sub_add_cancel]

/-- At time `0` the vertices move by `F`. -/
theorem movedWeight_of_nonpos (hs : s ≤ 0) : movedWeight h F G s p = p.weight.mapDomain F :=
  movedWeight_eq_mapDomain (fun _ _ _ => rfl) fun v _ hv => absurd (upper_of_nonpos hs v) hv

/-- At time `1` the vertices move by `G`. -/
theorem movedWeight_of_one_le (hs : 1 ≤ s) : movedWeight h F G s p = p.weight.mapDomain G :=
  movedWeight_eq_mapDomain (fun v _ hv => absurd (upper_of_one_le hs v) hv) fun _ _ _ => rfl

section LocallyFinite

variable (hinj : ∀ t ∈ K.faces, Set.InjOn rank (t : Set V)) {N : ℕ}
  (hN : ∀ t ∈ K.faces, t.card ≤ N + 1)
  (hfin : ∀ v, {w | ∃ t ∈ K.faces, v ∈ t ∧ w ∈ t}.Finite)
include hinj hN hfin

/-- Near a point only finitely many vertices occur. -/
theorem exists_eventually_support_subset (p : OrthoschemeComplex K rank) :
    ∃ A : Finset V, ∀ᶠ q in 𝓝 p, q.weight.support ⊆ A := by
  obtain ⟨A, hA⟩ := exists_finite_support_subset hinj hN hfin p (R := 1)
  refine ⟨A, ?_⟩
  filter_upwards [Metric.eball_mem_nhds p one_pos] with q hq
  refine hA q ?_
  rw [ENNReal.ofReal_one, edist_comm]
  exact (Metric.mem_eball.1 hq).le

/-- The weights after the move depend continuously on the time and the point. -/
theorem continuous_movedWeight (h : V → ℤ) (F G : V → V) (u : V) :
    Continuous fun z : ℝ × OrthoschemeComplex K rank => movedWeight h F G z.1 z.2 u := by
  classical
  have hw := continuous_weight hinj
  refine continuous_iff_continuousAt.2 fun z₀ => ?_
  obtain ⟨A, hA⟩ := exists_eventually_support_subset hinj hN hfin z₀.2
  have hA' : ∀ᶠ z : ℝ × OrthoschemeComplex K rank in 𝓝 z₀, z.2.weight.support ⊆ A :=
    continuous_snd.continuousAt.eventually hA
  let a : V → ℝ × OrthoschemeComplex K rank → ℝ := fun v z =>
    max 0 (min (z.2.weight v) (z.1 - ∑ x ∈ A, if h v < h x then z.2.weight x else 0))
  have ha : ∀ v, Continuous (a v) := fun v => by
    have : Continuous fun z : ℝ × OrthoschemeComplex K rank =>
        ∑ x ∈ A, if h v < h x then z.2.weight x else 0 :=
      continuous_finsetSum _ fun x _ => by
        split_ifs
        exacts [(hw x).comp continuous_snd, continuous_const]
    exact continuous_const.max (((hw v).comp continuous_snd).min (continuous_fst.sub this))
  have hb : Continuous fun z : ℝ × OrthoschemeComplex K rank =>
      ∑ v ∈ A, ((if F v = u then z.2.weight v - a v z else 0) + if G v = u then a v z else 0) :=
    continuous_finsetSum _ fun v _ => by
      refine Continuous.add ?_ ?_ <;> split_ifs
      exacts [((hw v).comp continuous_snd).sub (ha v), continuous_const, ha v, continuous_const]
  refine hb.continuousAt.congr ?_
  filter_upwards [hA'] with z hz
  rw [movedWeight_apply hz]
  simp only [a, upper, above_eq_sum hz]

variable {h : V → ℤ} {F : ℤ → V → V}

/-- The steps from `F j` to `F (j + 1)` fit together to a motion for all times. -/
theorem continuous_steps (hF : ∀ j, IsStep K h (F j) (F (j + 1))) :
    Continuous fun z : ℝ × OrthoschemeComplex K rank => moved (hF ⌊z.1⌋) (z.1 - ⌊z.1⌋) z.2 := by
  classical
  refine continuous_of_weight hinj (fun u => ?_) fun z₀ => ?_
  · -- on the times between `j` and `j + 1` only one step counts
    let C : ℤ → Set (ℝ × OrthoschemeComplex K rank) := fun j => {z | (j : ℝ) ≤ z.1 ∧ z.1 ≤ j + 1}
    have hC : LocallyFinite C := fun z₀ => by
      refine ⟨{z | z.1 ∈ Set.Ioo (z₀.1 - 1) (z₀.1 + 1)}, continuous_fst.continuousAt
        (Ioo_mem_nhds (by linarith) (by linarith)),
        (Set.finite_Icc (⌊z₀.1⌋ - 2) (⌊z₀.1⌋ + 2)).subset ?_⟩
      rintro j ⟨z, ⟨h1, h2⟩, h3, h4⟩
      have h5 := Int.floor_le z₀.1
      have h6 := Int.lt_floor_add_one z₀.1
      have h7 : ((⌊z₀.1⌋ - 2 : ℤ) : ℝ) < j := by push_cast; linarith
      have h8 : (j : ℝ) < (⌊z₀.1⌋ + 2 : ℤ) := by push_cast; linarith
      exact ⟨(Int.cast_lt.1 h7).le, (Int.cast_lt.1 h8).le⟩
    refine hC.continuous (Set.eq_univ_of_forall fun z => Set.mem_iUnion.2
      ⟨⌊z.1⌋, Int.floor_le _, (Int.lt_floor_add_one _).le⟩) (fun j =>
        (isClosed_le continuous_const continuous_fst).inter
          (isClosed_le continuous_fst continuous_const)) fun j => ?_
    refine ((continuous_movedWeight hinj hN hfin h (F j) (F (j + 1)) u).comp
      ((continuous_fst.sub continuous_const).prodMk continuous_snd)
      (f := fun z : ℝ × OrthoschemeComplex K rank => (z.1 - (j : ℝ), z.2))).continuousOn.congr ?_
    rintro z ⟨h1, h2⟩
    show movedWeight h (F ⌊z.1⌋) (F (⌊z.1⌋ + 1)) (z.1 - ⌊z.1⌋) z.2 u =
      movedWeight h (F j) (F (j + 1)) (z.1 - j) z.2 u
    rcases h2.lt_or_eq with h3 | h3
    · rw [Int.floor_eq_iff.2 ⟨h1, h3⟩]
    · have h4 : ⌊z.1⌋ = j + 1 := by rw [h3, ← Int.cast_one, ← Int.cast_add, Int.floor_intCast]
      rw [h4, movedWeight_of_nonpos (by push_cast; linarith), movedWeight_of_one_le (by linarith)]
  · obtain ⟨A, hA⟩ := exists_eventually_support_subset hinj hN hfin z₀.2
    refine ⟨(Finset.Icc (⌊z₀.1⌋ - 1) (⌊z₀.1⌋ + 2)).biUnion fun j => A.image (F j), ?_⟩
    filter_upwards [continuous_snd.continuousAt.eventually hA, continuous_fst.continuousAt
      (Ioo_mem_nhds (sub_one_lt z₀.1) (lt_add_one z₀.1))] with z hz ⟨h3, h4⟩
    have h5 := Int.floor_mono h3.le
    have h6 := Int.floor_mono h4.le
    rw [Int.floor_sub_one] at h5
    rw [Int.floor_add_one] at h6
    have key : ∀ j, ⌊z₀.1⌋ - 1 ≤ j → j ≤ ⌊z₀.1⌋ + 2 → ∀ B ⊆ z.2.weight.support,
        B.image (F j) ⊆ (Finset.Icc (⌊z₀.1⌋ - 1) (⌊z₀.1⌋ + 2)).biUnion fun j => A.image (F j) :=
      fun j h7 h8 B hB => (Finset.image_subset_image (hB.trans hz)).trans
        (Finset.subset_biUnion_of_mem (fun j => A.image (F j)) (Finset.mem_Icc.2 ⟨h7, h8⟩))
    exact support_movedWeight_subset.trans (Finset.union_subset
      (key _ h5 (by omega) _ (Finset.filter_subset _ _))
      (key _ (by omega) (by omega) _ (Finset.filter_subset _ _)))

/-- **Moving step by step.**  Let the maps `F j` and `F (j + 1)` of the vertices form a step for
every integer `j`, and let `F j` agree with `F'` on each vertex once `j` is large.  Then for every
`i` the maps `F i` and `F'` extend to homotopic maps of the complex. -/
theorem exists_homotopic_of_steps (hF : ∀ j, IsStep K h (F j) (F (j + 1))) {F' : V → V}
    (hF' : ∀ v, ∃ m : ℤ, ∀ j, m ≤ j → F j v = F' v) (i : ℤ) :
    ∃ f g : C(OrthoschemeComplex K rank, OrthoschemeComplex K rank),
      (∀ p, (f p).weight = p.weight.mapDomain (F i)) ∧
        (∀ p, (g p).weight = p.weight.mapDomain F') ∧ f.Homotopic g := by
  classical
  choose m hm using hF'
  let Φ : C(ℝ × OrthoschemeComplex K rank, OrthoschemeComplex K rank) :=
    ⟨_, continuous_steps hinj hN hfin hF⟩
  -- a continuous time by which a point has stopped
  let M : V → ℝ := fun v => ∑ w ∈ (hfin v).toFinset, |(m w : ℝ)|
  let ρ : OrthoschemeComplex K rank → ℝ := fun p => p.weight.sum fun v r => r * M v
  have hρ : Continuous ρ := continuous_iff_continuousAt.2 fun p₀ => by
    obtain ⟨A, hA⟩ := exists_eventually_support_subset hinj hN hfin p₀
    have : Continuous fun p : OrthoschemeComplex K rank => ∑ v ∈ A, p.weight v * M v :=
      continuous_finsetSum _ fun v _ => (continuous_weight hinj v).mul continuous_const
    refine this.continuousAt.congr ?_
    filter_upwards [hA] with p hp
    exact (Finsupp.sum_of_support_subset _ hp (fun v r => r * M v) fun _ _ => zero_mul _).symm
  have hm' : ∀ p : OrthoschemeComplex K rank, ∀ v ∈ p.weight.support, (m v : ℝ) ≤ ρ p := by
    intro p v hv
    have h1 : (m v : ℝ) = p.weight.sum fun _ r => r * (m v : ℝ) := by
      rw [Finsupp.sum, ← Finset.sum_mul]
      exact ((congrArg (· * (m v : ℝ)) p.sum_weight).trans (one_mul _)).symm
    rw [h1]
    refine Finset.sum_le_sum fun w hw => mul_le_mul_of_nonneg_left ?_ (p.weight_nonneg w)
    exact (le_abs_self _).trans (Finset.single_le_sum (f := fun w => |(m w : ℝ)|)
      (fun _ _ => abs_nonneg _) ((hfin w).mem_toFinset.2 ⟨_, p.support_mem, hw, hv⟩))
  refine ⟨Φ.comp ⟨fun p => ((i : ℝ), p), by fun_prop⟩, Φ.comp ⟨fun p => (ρ p, p), by fun_prop⟩,
    fun p => ?_, fun p => ?_, ⟨⟨⟨fun z => Φ ((1 - (z.1 : ℝ)) * i + z.1 * ρ z.2, z.2), by fun_prop⟩,
      fun p => by simp, fun p => by simp⟩⟩⟩
  · show movedWeight h (F ⌊(i : ℝ)⌋) (F (⌊(i : ℝ)⌋ + 1)) ((i : ℝ) - ⌊(i : ℝ)⌋) p = _
    rw [Int.floor_intCast, sub_self, movedWeight_of_nonpos le_rfl]
  · refine movedWeight_eq_mapDomain (fun v hv _ => hm v _ ?_) fun v hv _ => hm v _ ?_
    · exact Int.le_floor.2 (hm' p v hv)
    · exact (Int.le_floor.2 (hm' p v hv)).trans (by simp)

end LocallyFinite

end Geometry.OrthoschemeComplex
