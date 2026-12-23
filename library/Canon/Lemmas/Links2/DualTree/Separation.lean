/-
A two-sided connected closed subset separates a simply connected space.
-/
import Canon.Topology.ThreeManifold.TwoSided
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Components of a two-sided subset of a simply connected space

Let `S` be a subset of a space `Y` with a bicollar `c` for which the closed product neighbourhood
`c (S × [-1, 1])` is a closed subset of `Y`.

* `Published2.DualTree.locallyPathConnectedSpace_of_bicollar`: if `Y` is locally path-connected,
  then so is `S`.
* `Published2.DualTree.isClosed_of_isClosed_image`: the subset `S` is closed.
* `Published2.DualTree.isClosed_image_of_isClopen`: the part of the closed product neighbourhood
  over an open and closed subset of `S` is closed.
* `Published2.DualTree.exists_separation`: if `Y` is simply connected and locally path-connected,
  then a connected open and closed part of `S` separates `Y`, with its two sides on different
  sides.
* `Published2.DualTree.exists_halfspaces`: the complement of this part has exactly two components.
-/

open Set Topology

namespace Published2.DualTree

variable {Y : Type*} [TopologicalSpace Y] {S : Set Y}
  (c : ContinuousMap.Bicollar (⟨Subtype.val, continuous_subtype_val⟩ : C(S, Y)))

/-- A subset with a bicollar in a locally path-connected space is locally path-connected. -/
theorem locallyPathConnectedSpace_of_bicollar [LocallyPathConnectedSpace Y]
    (c : ContinuousMap.Bicollar (⟨Subtype.val, continuous_subtype_val⟩ : C(S, Y))) :
    LocallyPathConnectedSpace S := by
  have : LocallyPathConnectedSpace (S × ℝ) := c.isOpenEmbedding.locallyPathConnectedSpace
  exact (isOpenMap_fst.isQuotientMap continuous_fst
    (Prod.fst_surjective (α := S) (β := ℝ))).locallyPathConnectedSpace

/-- A subset with a closed product neighbourhood is closed. -/
theorem isClosed_of_isClosed_image (hc : IsClosed (c.toFun '' (univ ×ˢ Icc (-1 : ℝ) 1))) :
    IsClosed S := by
  have h : S = c.toFun '' (univ ×ˢ Icc (-1 : ℝ) 1) \ c.toFun '' (univ ×ˢ {0}ᶜ) := by
    rw [← image_sdiff c.isOpenEmbedding.injective]
    ext y
    constructor
    · exact fun hy => ⟨(⟨y, hy⟩, 0), by simp, c.zero ⟨y, hy⟩⟩
    · rintro ⟨⟨x, t⟩, ht, rfl⟩
      obtain rfl : t = 0 := by simpa using ht.2
      rw [c.zero]
      exact x.2
  rw [h]
  exact hc.sdiff (c.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_compl_singleton))

/-- The part of a closed product neighbourhood over an open and closed subset is closed. -/
theorem isClosed_image_of_isClopen (hc : IsClosed (c.toFun '' (univ ×ˢ Icc (-1 : ℝ) 1)))
    {e : Set S} (he : IsClopen e) : IsClosed (c.toFun '' (e ×ˢ Icc (-1 : ℝ) 1)) := by
  have h : c.toFun '' (e ×ˢ Icc (-1 : ℝ) 1) =
      c.toFun '' (univ ×ˢ Icc (-1 : ℝ) 1) \ c.toFun '' (eᶜ ×ˢ univ) := by
    rw [← image_sdiff c.isOpenEmbedding.injective]
    congr 1
    ext ⟨x, t⟩
    simp only [mem_prod, mem_sdiff, mem_univ, mem_compl_iff]
    tauto
  rw [h]
  exact hc.sdiff (c.isOpenEmbedding.isOpenMap _ (he.compl.isOpen.prod isOpen_univ))

/-- The profile of the collapse of a product neighbourhood: it is `0` for `t ≤ -1`, it is `1` for
`1 ≤ t`, and in between it is `(t + 1) / 2`. -/
noncomputable def ramp (t : ℝ) : ℝ :=
  (max (-1) (min 1 t) + 1) / 2

theorem continuous_ramp : Continuous ramp := by
  unfold ramp
  fun_prop

open Classical in
/-- The collapse of the product neighbourhood of the part `e` of `S` onto the circle `ℝ / ℤ`: the
point `c (x, t)` goes to the class of `ramp t`, and every other point to zero. -/
noncomputable def collapse (e : Set S) (y : Y) : AddCircle (1 : ℝ) :=
  if h : ∃ q : S × ℝ, q.1 ∈ e ∧ c.toFun q = y then (ramp h.choose.2 : AddCircle (1 : ℝ)) else 0

theorem collapse_apply {e : Set S} {x : S} (hx : x ∈ e) (t : ℝ) :
    collapse c e (c.toFun (x, t)) = ramp t := by
  have h : ∃ q : S × ℝ, q.1 ∈ e ∧ c.toFun q = c.toFun (x, t) := ⟨(x, t), hx, rfl⟩
  rw [collapse, dif_pos h, c.isOpenEmbedding.injective h.choose_spec.2]

theorem collapse_of_notMem {e : Set S} {y : Y} (hy : y ∉ c.toFun '' (e ×ˢ Icc (-1 : ℝ) 1)) :
    collapse c e y = 0 := by
  by_cases h : ∃ q : S × ℝ, q.1 ∈ e ∧ c.toFun q = y
  · obtain ⟨⟨x, t⟩, hx, rfl⟩ := h
    rw [collapse_apply c hx]
    have ht : t ∉ Icc (-1 : ℝ) 1 := fun ht => hy ⟨(x, t), ⟨hx, ht⟩, rfl⟩
    rcases lt_or_ge t (-1) with h1 | h1
    · have : ramp t = 0 := by
        rw [ramp, min_eq_right (by linarith), max_eq_left h1.le]
        norm_num
      rw [this, AddCircle.coe_zero]
    · have h2 : 1 < t := lt_of_not_ge fun h2 => ht ⟨h1, h2⟩
      have : ramp t = 1 := by
        rw [ramp, min_eq_left h2.le, max_eq_right (by norm_num)]
        norm_num
      rw [this, AddCircle.coe_period]
  · rw [collapse, dif_neg h]

theorem continuous_collapse {e : Set S} (he : IsOpen e)
    (hc : IsClosed (c.toFun '' (e ×ˢ Icc (-1 : ℝ) 1))) : Continuous (collapse c e) := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  by_cases hy : y ∈ c.toFun '' (e ×ˢ Icc (-1 : ℝ) 1)
  · obtain ⟨⟨x, t⟩, ⟨hx, -⟩, rfl⟩ := hy
    rw [← c.isOpenEmbedding.continuousAt_iff]
    have h1 : ContinuousAt (fun q : S × ℝ => (ramp q.2 : AddCircle (1 : ℝ))) (x, t) :=
      ((AddCircle.continuous_mk' 1).comp (continuous_ramp.comp continuous_snd)).continuousAt
    refine h1.congr ?_
    filter_upwards [(he.prod isOpen_univ).mem_nhds (show (x, t) ∈ e ×ˢ univ from ⟨hx, trivial⟩)]
      with q hq
    exact (collapse_apply c hq.1 q.2).symm
  · refine continuousAt_const.congr (f := fun _ => (0 : AddCircle (1 : ℝ))) ?_
    filter_upwards [hc.isOpen_compl.mem_nhds hy] with z hz
    exact (collapse_of_notMem c hz).symm

/-- **Separation.**  In a simply connected, locally path-connected space `Y`, let `S` be a subset
with a bicollar `c`, and `e` a connected open and closed part of `S` for which the product
neighbourhood `c (e × [-1, 1])` is closed.  Then the complement of `e` is the union of two disjoint
open sets `A` and `B`, of which `A` contains the positive side of `e` and `B` its negative side. -/
theorem exists_separation [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y] {e : Set S}
    (he : IsOpen e) (he' : IsPreconnected e)
    (hc : IsClosed (c.toFun '' (e ×ˢ Icc (-1 : ℝ) 1))) :
    ∃ A B : Set Y, IsOpen A ∧ IsOpen B ∧ Disjoint A B ∧ A ∪ B = (Subtype.val '' e)ᶜ ∧
      (∀ x ∈ e, ∀ t > 0, c.toFun (x, t) ∈ A) ∧ ∀ x ∈ e, ∀ t < 0, c.toFun (x, t) ∈ B := by
  rcases e.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨univ, ∅, isOpen_univ, isOpen_empty, disjoint_empty _, by simp, by simp, by simp⟩
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ := (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts
    ⟨collapse c e, continuous_collapse c he hc⟩ (c.toFun (x₀, 0)) (ramp 0)
    (collapse_apply c hx₀ 0).symm
  have hr : ramp 0 = 1 / 2 := by
    rw [ramp, min_eq_right (by norm_num), max_eq_right (by norm_num)]
    norm_num
  -- the lift is the height on the product neighbourhood of `e`
  have h1 : ∀ x ∈ e, ∀ t, F (c.toFun (x, t)) = ramp t := by
    have h := (AddCircle.isCoveringMap_coe (1 : ℝ)).eqOn_of_comp_eqOn (s := e ×ˢ univ)
      (g₁ := fun q => F (c.toFun q)) (g₂ := fun q => ramp q.2) (he'.prod isPreconnected_univ)
      (by fun_prop) (continuous_ramp.comp continuous_snd).continuousOn
      (fun q hq => (congrFun hF _).trans (collapse_apply c hq.1 q.2)) (a := (x₀, 0))
      ⟨hx₀, trivial⟩ hF0
    exact fun x hx t => h (show (x, t) ∈ e ×ˢ univ from ⟨hx, trivial⟩)
  have h2 : ∀ y, F y = 1 / 2 → y ∈ Subtype.val '' e := by
    intro y hy
    have h3 : (F y : AddCircle (1 : ℝ)) = collapse c e y := congrFun hF y
    by_cases hyc : y ∈ c.toFun '' (e ×ˢ Icc (-1 : ℝ) 1)
    · obtain ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩ := hyc
      rw [h1 x hx t, ramp, min_eq_right ht.2, max_eq_right ht.1] at hy
      have ht0 : t = 0 := by linarith
      subst ht0
      exact ⟨x, hx, (c.zero x).symm⟩
    · rw [collapse_of_notMem c hyc, hy, AddCircle.coe_eq_zero_iff] at h3
      obtain ⟨n, hn⟩ := h3
      rw [zsmul_one] at hn
      have h4 : ((2 * n : ℤ) : ℝ) = (1 : ℤ) := by
        push_cast
        linarith
      have := Int.cast_injective h4
      omega
  refine ⟨{y | 1 / 2 < F y}, {y | F y < 1 / 2}, isOpen_lt continuous_const F.continuous,
    isOpen_lt F.continuous continuous_const, ?_, ?_, fun x hx t ht => ?_, fun x hx t ht => ?_⟩
  · exact Set.disjoint_left.2 fun y (hy : 1 / 2 < F y) (hy' : F y < 1 / 2) => lt_asymm hy hy'
  · ext y
    constructor
    · rintro hy ⟨x, hx, rfl⟩
      have h3 := h1 x hx 0
      rw [c.zero, hr] at h3
      rcases hy with hy | hy
      · exact (ne_of_gt hy) h3
      · exact (ne_of_lt hy) h3
    · intro hy
      rcases lt_trichotomy (F y) (1 / 2) with h | h | h
      · exact Or.inr h
      · exact (hy (h2 y h)).elim
      · exact Or.inl h
  · change 1 / 2 < F _
    rw [h1 x hx t, ramp]
    have : 0 < max (-1) (min 1 t) := lt_max_of_lt_right (lt_min one_pos ht)
    linarith
  · change F _ < 1 / 2
    rw [h1 x hx t, ramp]
    have : max (-1) (min 1 t) < 0 := max_lt (by norm_num) (min_lt_of_right_lt ht)
    linarith

/-- Let the complement of a nonempty subset `T` of a connected space be the union of two disjoint
open sets `A` and `B`.  If `A` is connected near `T`, then it is connected. -/
theorem isPreconnected_of_near [PreconnectedSpace Y] {A B T U P : Set Y} (hA : IsOpen A)
    (hB : IsOpen B) (hAB : Disjoint A B) (hT : A ∪ B = Tᶜ) (hT' : T.Nonempty) (hU : IsOpen U)
    (hTU : T ⊆ U) (hP : IsPreconnected P) (hPA : P ⊆ A) (hUP : U ∩ A ⊆ P) : IsPreconnected A := by
  have key : ∀ u v : Set Y, IsOpen u → IsOpen v → A ⊆ u ∪ v → A ∩ (u ∩ v) = ∅ → P ⊆ u → A ⊆ u := by
    intro u v hu hv huv hAuv hPu
    have h1 : IsClopen (A ∩ v) := by
      refine ⟨⟨?_⟩, hA.inter hv⟩
      have h2 : (A ∩ v)ᶜ = A ∩ u ∪ B ∪ U := by
        ext y
        have h3 : y ∈ A → y ∈ u → y ∉ v := fun h1 h2 h3 => hAuv.subset ⟨h1, h2, h3⟩
        have h4 : y ∈ A ∨ y ∈ B ↔ y ∉ T := Set.ext_iff.1 hT y
        constructor
        · intro hy
          by_cases hyA : y ∈ A
          · exact Or.inl (Or.inl ⟨hyA, (huv hyA).resolve_right fun h => hy ⟨hyA, h⟩⟩)
          · by_cases hyT : y ∈ T
            · exact Or.inr (hTU hyT)
            · exact Or.inl (Or.inr ((h4.2 hyT).resolve_left hyA))
        · rintro ((hy | hy) | hy) ⟨hyA, hyv⟩
          exacts [h3 hyA hy.2 hyv, disjoint_left.1 hAB hyA hy, h3 hyA (hPu (hUP ⟨hy, hyA⟩)) hyv]
      rw [h2]
      exact ((hA.inter hu).union hB).union hU
    rcases isClopen_iff.1 h1 with h2 | h2
    · exact fun y hy => (huv hy).resolve_right fun h => h2.subset ⟨hy, h⟩
    · obtain ⟨t, ht⟩ := hT'
      exact (hT.subset (Or.inl (h2.symm.subset (mem_univ t)).1) ht).elim
  refine isPreconnected_iff_subset_of_disjoint.2 fun u v hu hv huv hAuv => ?_
  rcases isPreconnected_iff_subset_of_disjoint.1 hP u v hu hv (hPA.trans huv)
    (subset_eq_empty (inter_subset_inter_left _ hPA) hAuv) with h | h
  · exact Or.inl (key u v hu hv huv hAuv h)
  · exact Or.inr (key v u hv hu (union_comm u v ▸ huv) (inter_comm u v ▸ hAuv) h)

/-- **Half-spaces.**  In a simply connected, locally path-connected space `Y`, let `S` be a subset
with a bicollar `c`, and `e` a connected, nonempty open part of `S` for which the product
neighbourhood `c (e × [-1, 1])` is closed.  Then the complement of `e` has exactly two
components. -/
theorem exists_halfspaces [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y] {e : Set S}
    (he : IsOpen e) (he' : IsConnected e) (hc : IsClosed (c.toFun '' (e ×ˢ Icc (-1 : ℝ) 1))) :
    ∃ A B : Set Y, IsOpen A ∧ IsOpen B ∧ IsConnected A ∧ IsConnected B ∧ Disjoint A B ∧
      A ∪ B = (Subtype.val '' e)ᶜ := by
  obtain ⟨A, B, hA, hB, hAB, hT, hpos, hneg⟩ := exists_separation c he he'.isPreconnected hc
  obtain ⟨x, hx⟩ := he'.nonempty
  have hU : IsOpen (c.toFun '' (e ×ˢ univ)) := c.isOpenEmbedding.isOpenMap _ (he.prod isOpen_univ)
  have hTU : Subtype.val '' e ⊆ c.toFun '' (e ×ˢ univ) := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨(y, 0), ⟨hy, trivial⟩, c.zero y⟩
  have hA0 : ∀ y ∈ e, c.toFun (y, 0) ∉ A ∪ B := fun y hy h => hT.subset h ⟨y, hy, (c.zero y).symm⟩
  refine ⟨A, B, hA, hB, ⟨⟨_, hpos x hx 1 one_pos⟩, isPreconnected_of_near hA hB hAB hT
    ⟨_, x, hx, rfl⟩ hU hTU (P := c.toFun '' (e ×ˢ Ioi 0)) ((he'.isPreconnected.prod
    isPreconnected_Ioi).image _ c.toFun.continuous.continuousOn) ?_ ?_⟩,
    ⟨⟨_, hneg x hx (-1) (by norm_num)⟩, isPreconnected_of_near hB hA hAB.symm
    ((union_comm B A).trans hT) ⟨_, x, hx, rfl⟩ hU hTU (P := c.toFun '' (e ×ˢ Iio 0))
    ((he'.isPreconnected.prod isPreconnected_Iio).image _ c.toFun.continuous.continuousOn)
    ?_ ?_⟩, hAB, hT⟩
  · rintro _ ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
    exact hpos y hy t ht
  · rintro _ ⟨⟨⟨y, t⟩, ⟨hy, -⟩, rfl⟩, h⟩
    refine ⟨(y, t), ⟨hy, mem_Ioi.2 (not_le.1 fun ht => ?_)⟩, rfl⟩
    rcases ht.lt_or_eq with ht | rfl
    exacts [disjoint_left.1 hAB h (hneg y hy t ht), hA0 y hy (Or.inl h)]
  · rintro _ ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
    exact hneg y hy t ht
  · rintro _ ⟨⟨⟨y, t⟩, ⟨hy, -⟩, rfl⟩, h⟩
    refine ⟨(y, t), ⟨hy, mem_Iio.2 (not_le.1 fun ht => ?_)⟩, rfl⟩
    rcases ht.lt_or_eq with ht | rfl
    exacts [disjoint_left.1 hAB (hpos y hy t ht) h, hA0 y hy (Or.inr h)]

end Published2.DualTree
