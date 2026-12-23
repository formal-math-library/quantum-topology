import Canon.FactorizationHomology.IntervalAlgebra
import Canon.Lemmas.FactorizationHomology.IntervalComponents
import Canon.Lemmas.FurtherTheory.GluedHomology.DiscLike

/-!
# Shrinking disc-like subsets of an interval away from the ends that they miss

For a disc-like subset `U` of `[-1, 1]` the points of `U` at distance more than `ε` from those of
the two ends that `U` misses form the core of `U`.  For small `ε` its inclusion in `U` is an
isotopy equivalence.

## Main definitions

* `FurtherNotions.GluedExcision.core ε U`: the core of `U`.
* `FurtherNotions.GluedExcision.IsWide ε U`: each point of `U` is joined to the core inside `U`.

## Main results

* `FurtherNotions.GluedExcision.isIsotopyEquivalence_core`
* `FurtherNotions.GluedExcision.exists_isWide`
-/

open Set FactorizationHomology IntervalOp

namespace FurtherNotions.GluedExcision

variable {ε ε' : ℝ} {U U' : Set ℝ}

/-- The basic and disc-like subsets of `[-1, 1]` are those of ⊗-excision. -/
theorem isDiscLike_iff : IsDiscLike (Icc (-1) 1) U ↔ IsExcisive.IsDiscLike U := by
  simp only [IsDiscLike, isBasic_Icc_iff, IsExcisive.IsDiscLike, IsExcisive.IsCollarInterval]

/-- The intersection of two disc-like subsets of `[-1, 1]` is disc-like. -/
theorem isDiscLike_inter (h : IsDiscLike (Icc (-1) 1) U) (h' : IsDiscLike (Icc (-1) 1) U') :
    IsDiscLike (Icc (-1) 1) (U ∩ U') :=
  isDiscLike_iff.2 (FurtherTheory.GluedHomology.isDiscLike_inter (isDiscLike_iff.1 h)
    (isDiscLike_iff.1 h'))

/-- The points of `U` at distance more than `ε` from those of the ends of `[-1, 1]` that `U`
misses. -/
def core (ε : ℝ) (U : Set ℝ) : Set ℝ :=
  {x ∈ U | ((-1 : ℝ) ∉ U → -1 + ε < x) ∧ ((1 : ℝ) ∉ U → x < 1 - ε)}

theorem core_subset : core ε U ⊆ U := fun _ h => h.1

theorem core_mono (hε : ε' ≤ ε) (h : U ⊆ U') : core ε U ⊆ core ε' U' := fun x hx =>
  ⟨h hx.1, fun h1 => by linarith [hx.2.1 fun h2 => h1 (h h2)],
    fun h1 => by linarith [hx.2.2 fun h2 => h1 (h h2)]⟩

/-- The core contains the ends that the set contains. -/
theorem mem_core_iff (hε : ε < 1) : ((-1 : ℝ) ∈ core ε U ↔ (-1 : ℝ) ∈ U) ∧
    ((1 : ℝ) ∈ core ε U ↔ (1 : ℝ) ∈ U) :=
  ⟨⟨fun h => h.1, fun h => ⟨h, fun h' => absurd h h', fun _ => by linarith⟩⟩,
    ⟨fun h => h.1, fun h => ⟨h, fun _ => by linarith, fun h' => absurd h h'⟩⟩⟩

/-- The core of the core is the core. -/
theorem core_subset_core_core (hε : ε < 1) : core ε U ⊆ core ε (core ε U) := fun _ hx =>
  ⟨hx, fun h => hx.2.1 fun h' => h ((mem_core_iff hε).1.2 h'),
    fun h => hx.2.2 fun h' => h ((mem_core_iff hε).2.2 h')⟩

/-- Each point of the set is joined to the core inside the set. -/
def IsWide (ε : ℝ) (U : Set ℝ) : Prop :=
  ∀ x ∈ U, ∃ y ∈ core ε U, uIcc x y ⊆ U

theorem IsWide.anti (h : IsWide ε U) (hε : ε' ≤ ε) : IsWide ε' U := fun x hx => by
  obtain ⟨y, hy, hxy⟩ := h x hx
  exact ⟨y, core_mono hε subset_rfl hy, hxy⟩

theorem isWide_of_subset_core (h : U ⊆ core ε U) : IsWide ε U := fun x hx =>
  ⟨x, h hx, by simpa⟩

/-- A set that keeps the distance `ε` from the ends that it misses leaves out an inner point. -/
theorem exists_notMem (hU : IsDiscLike (Icc (-1) 1) U) (h₀ : 0 < ε) (h₁ : ε < 1)
    (h : U ⊆ core ε U) : ∃ x ∈ Ioo (-1 : ℝ) 1, x ∉ U := by
  by_cases h2 : (-1 : ℝ) ∈ U
  · by_cases h3 : (1 : ℝ) ∈ U
    · obtain ⟨x, hx, hxU, -⟩ := gapStarts_nonempty.{0} ⟨⟨U, hU⟩, h2, h3⟩
      exact ⟨x, ⟨lt_of_le_of_ne hx.1 fun e => hxU (e ▸ h2), lt_of_le_of_ne hx.2 fun e =>
        hxU (e ▸ h3)⟩, hxU⟩
    · exact ⟨1 - ε, ⟨by linarith, by linarith⟩, fun hx => lt_irrefl _ ((h hx).2.2 h3)⟩
  · exact ⟨-1 + ε, ⟨by linarith, by linarith⟩, fun hx => lt_irrefl _ ((h hx).2.1 h2)⟩

/-- A part of a basic interval of `[-1, 1]` that is cut out by an open set is basic, if it is
order-connected and not empty. -/
theorem isBasic_inter {I O : Set ℝ} (hI : IsBasic (Icc (-1) 1) I) (hO : IsOpen O)
    (hne : (I ∩ O).Nonempty) (hc : (I ∩ O).OrdConnected) : IsBasic (Icc (-1) 1) (I ∩ O) := by
  obtain ⟨hJ, -, -, ⟨O', hO', rfl⟩, hnc⟩ := hI
  refine ⟨inter_subset_left.trans hJ, hne, hc, ⟨O' ∩ O, hO'.inter hO, inter_right_comm _ _ _⟩,
    fun h => hnc ?_⟩
  obtain h' | h' := isPreconnected_iff_subset_of_disjoint.1
    (isPreconnected_Icc (a := (-1 : ℝ)) (b := 1)) (O' ∩ O) (O' ∩ Icc (-1) 1 ∩ O)ᶜ
    (hO'.inter hO) h.isClosed.isOpen_compl
    (fun x hx => by by_cases x ∈ O' ∩ O <;> grind) (by grind)
  · rw [inter_eq_right.2 (h'.trans inter_subset_left)]
    exact isCompact_Icc
  · obtain ⟨x, hx⟩ := hne
    exact absurd hx (h' hx.1.2)

/-- The inclusion of the core is an isotopy equivalence. -/
theorem isIsotopyEquivalence_core (hU : IsDiscLike (Icc (-1) 1) U) (h₁ : ε < 1)
    (h : IsWide ε U) : IsIsotopyEquivalence (Icc (-1) 1) (core ε U) U := by
  obtain ⟨k, I, hI, hd, hIU⟩ := hU
  let O : Set ℝ := {x | (-1 : ℝ) ∉ U → -1 + ε < x} ∩ {x | (1 : ℝ) ∉ U → x < 1 - ε}
  have hO : IsOpen O := by
    refine IsOpen.inter ?_ ?_
    · by_cases h2 : (-1 : ℝ) ∈ U
      · simp [h2]
      · simp only [h2, not_false_eq_true, true_imp_iff]
        exact isOpen_Ioi
    · by_cases h2 : (1 : ℝ) ∈ U
      · simp [h2]
      · simp only [h2, not_false_eq_true, true_imp_iff]
        exact isOpen_Iio
  have hcore : core ε U = U ∩ O := rfl
  refine ⟨k, fun i => I i ∩ O, I, fun i => ⟨isBasic_inter (hI i) hO ?_ ?_, hI i,
    inter_subset_left, fun x hx hx' => ?_⟩, hd, ?_, hIU⟩
  · obtain ⟨x, hx⟩ := (hI i).2.1
    obtain ⟨y, hy, hxy⟩ := h x (hIU ▸ mem_iUnion_of_mem i hx)
    exact ⟨y, subset_of_isPreconnected_of_subset_iUnion (fun i => (hI i).2.2.2.1) hd
      isPreconnected_uIcc (hxy.trans hIU.subset) left_mem_uIcc hx right_mem_uIcc, hy.2⟩
  · exact ⟨fun x hx y hy z hz => ⟨(hI i).2.2.1.out hx.1 hy.1 hz,
      fun h2 => (hx.2.1 h2).trans_le hz.1, fun h2 => hz.2.trans_lt (hy.2.2 h2)⟩⟩
  · have hxU : x ∈ U := hIU ▸ mem_iUnion_of_mem i hx
    have h1 : x = -1 ∨ x = 1 := hx'.imp (fun h => h.unique (isLeast_Icc (by norm_num)))
      fun h => h.unique (isGreatest_Icc (by norm_num))
    refine ⟨hx, ?_⟩
    obtain rfl | rfl := h1
    · exact ((mem_core_iff h₁).1.2 hxU).2
    · exact ((mem_core_iff h₁).2.2 hxU).2
  · rw [hcore, hIU, iUnion_inter]

/-- The core for a small distance meets each component. -/
theorem exists_isWide (hU : IsDiscLike (Icc (-1) 1) U) : ∃ ε, 0 < ε ∧ ε < 1 ∧ IsWide ε U := by
  obtain ⟨k, I, hI, hd, hIU⟩ := hU
  have hy : ∀ i, ∃ y ∈ I i, -1 < y ∧ y < 1 := fun i => by
    obtain ⟨a, h₁, h₂, h⟩ | ⟨a, b, h₁, h₂, h₃, h⟩ | ⟨b, h₁, h₂, h⟩ := isBasic_Icc_iff.1 (hI i) <;>
      rw [h]
    · exact ⟨(-1 + a) / 2, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · exact ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · exact ⟨(b + 1) / 2, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  choose y hyI hy₁ hy₂ using hy
  obtain ⟨ε, ⟨hε, h₁⟩, h₀⟩ := (((Filter.eventually_all.2 fun i =>
    (eventually_lt_nhds (show 0 < y i + 1 by linarith [hy₁ i])).and
      (eventually_lt_nhds (show 0 < 1 - y i by linarith [hy₂ i]))).and
        (eventually_lt_nhds one_pos)).filter_mono nhdsWithin_le_nhds |>.and
          (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  refine ⟨ε, h₀, h₁, fun x hx => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hIU ▸ hx)
  exact ⟨y i, ⟨hIU ▸ mem_iUnion_of_mem i (hyI i), fun _ => by linarith [(hε i).1],
    fun _ => by linarith [(hε i).2]⟩, ((hI i).2.2.1.uIcc_subset hi (hyI i)).trans
      (hIU ▸ subset_iUnion I i)⟩

end FurtherNotions.GluedExcision
