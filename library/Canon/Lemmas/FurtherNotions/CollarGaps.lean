import Canon.Lemmas.FurtherNotions.CollarDeformation

/-!
# The bar construction of a collar gluing

Let `f` be a continuous real function on a space `X` with a product structure over `(-1, 1)`, and
`V` a disc-like open subset of `[-1, 1]` that contains both end points.  A point of `X` over `V`
chooses, for every gap of `V`, the side of the gap on which it lies.  So the part of `X` over `V`
goes to the disjoint union, over the monotone choices of one of the two open parts `{-1 < f}` and
`{f < 1}` for every gap, of the intersections of the chosen parts.  This is a homotopy equivalence,
natural in `V`.

## Main definitions and results

* `FurtherNotions.CollarDeformation.choice`: the sides of the gaps on which a point lies.
* `FurtherNotions.CollarDeformation.choice_gapMap`: it is natural.
* `FurtherNotions.CollarDeformation.exists_homotopyEquiv_choices`: the homotopy equivalence.
-/

open Set Topology Filter FactorizationHomology.IntervalOp

noncomputable section

namespace FurtherNotions.CollarDeformation

variable {X F : Type*} [TopologicalSpace X] [TopologicalSpace F] {f : X → ℝ}
  {V V' : Disc.containsEnds.{0}.FullSubcategory}

/-- The choices of a side for each gap of `V`. -/
abbrev Sides (V : Disc.containsEnds.{0}.FullSubcategory) : Type :=
  Fin (gapDegree V.obj.down.1 + 1) → Fin 2

/-- A side is `0` or `1`. -/
theorem side_eq (a : Fin 2) : a = 0 ∨ a = 1 :=
  Fin.exists_fin_two.1 ⟨a, rfl⟩

open Classical in
/-- For each gap of `V`, the side on which the number `s` lies: `1` below the gap, `0` above. -/
def choice (V : Disc.containsEnds.{0}.FullSubcategory) (s : ℝ) : Sides V :=
  fun i => if s < gapStart V i then 1 else 0

/-- The side is `1` exactly below the gap. -/
theorem choice_eq_one_iff {s : ℝ} {i : Fin (gapDegree V.obj.down.1 + 1)} :
    choice V s i = 1 ↔ s < gapStart V i := by
  simp [choice]

/-- The side is `0` exactly from the gap on. -/
theorem choice_eq_zero_iff {s : ℝ} {i : Fin (gapDegree V.obj.down.1 + 1)} :
    choice V s i = 0 ↔ gapStart V i ≤ s := by
  simp [choice]

/-- The sides of a number increase with the gap. -/
theorem monotone_choice (s : ℝ) : Monotone (choice V s) := fun i j hij => by
  by_cases h : s < gapStart V i
  · rw [choice_eq_one_iff.2 h, choice_eq_one_iff.2 (h.trans_le ((gapStart V).monotone hij))]
  · rw [choice_eq_zero_iff.2 (not_lt.1 h)]
    exact Fin.zero_le _

/-- The choices of a point are natural in the subset. -/
theorem choice_gapMap (h : V.obj.down.1 ⊆ V'.obj.down.1) {s : ℝ} (hs : s ∈ V.obj.down.1) :
    choice V s ∘ gapMap h = choice V' s := by
  funext i
  have hi := gapIndex_spec (U := V) (gapStart_mem V' i).1 fun hm => (gapStart_mem V' i).2.1 (h hm)
  have key : s < gapStart V (gapMap h i) ↔ s < gapStart V' i :=
    ⟨fun h' => h'.trans_le hi.1, fun h' => not_le.1 fun h'' =>
      disjoint_left.1 hi.2 ⟨h'', h'.le⟩ hs⟩
  simp only [Function.comp_apply, choice, key]

/-- No gap begins in a point of `V`. -/
theorem ne_gapStart {s : ℝ} (hs : s ∈ V.obj.down.1) (i : Fin (gapDegree V.obj.down.1 + 1)) :
    s ≠ gapStart V i := by
  rintro rfl
  exact (gapStart_mem V i).2.1 hs

/-- No gap begins at `-1`, which lies in `V`. -/
theorem neg_one_lt_gapStart (i : Fin (gapDegree V.obj.down.1 + 1)) : -1 < gapStart V i :=
  (gapStart_mem V i).1.1.lt_of_ne (ne_gapStart V.property.1 i)

/-- Every gap begins below `1`. -/
theorem gapStart_lt_one (i : Fin (gapDegree V.obj.down.1 + 1)) : gapStart V i < 1 :=
  (gapStart_mem V i).1.2.lt_of_ne (ne_gapStart V.property.2 i).symm

/-- The component of `V` with given sides of the gaps. -/
def part (V : Disc.containsEnds.{0}.FullSubcategory) (c : Sides V) : Set ℝ :=
  {s | s ∈ V.obj.down.1 ∧ choice V s = c}

/-- The numbers of `[-1, 1]` that are above `-1` if some side is `0`, and below `1` if some side is
`1`. -/
def wholePart {n : ℕ} (c : Fin n → Fin 2) : Set ℝ :=
  {s | s ∈ Icc (-1 : ℝ) 1 ∧ ∀ i, (c i = 0 → -1 < s) ∧ (c i = 1 → s < 1)}

/-- The numbers with given sides form an interval. -/
theorem ordConnected_wholePart {n : ℕ} (c : Fin n → Fin 2) : (wholePart c).OrdConnected :=
  ⟨fun _ hx _ hy _ hz => ⟨⟨hx.1.1.trans hz.1, hz.2.trans hy.1.2⟩, fun i =>
    ⟨fun h => ((hx.2 i).1 h).trans_le hz.1, fun h => hz.2.trans_lt ((hy.2 i).2 h)⟩⟩⟩

variable {c : Sides V}

/-- The component of `V` lies in the interval with the same sides. -/
theorem part_subset_wholePart : part V c ⊆ wholePart c := by
  rintro s ⟨hs, rfl⟩
  exact ⟨V.obj.down.2.subset hs, fun i =>
    ⟨fun h => (neg_one_lt_gapStart i).trans_le (choice_eq_zero_iff.1 h),
      fun h => (choice_eq_one_iff.1 h).trans (gapStart_lt_one i)⟩⟩

/-- The points of `V` with given sides form an interval. -/
theorem ordConnected_part : (part V c).OrdConnected := by
  refine ⟨fun x hx y hy z hz => ?_⟩
  have hzJ : z ∈ Icc (-1 : ℝ) 1 :=
    ⟨(V.obj.down.2.subset hx.1).1.trans hz.1, hz.2.trans (V.obj.down.2.subset hy.1).2⟩
  have hzV : z ∈ V.obj.down.1 := by
    by_contra h
    obtain ⟨i, hi, hd⟩ := exists_gap V hzJ h
    have h₁ : choice V x i = 1 := choice_eq_one_iff.2 (not_le.1 fun h' =>
      disjoint_left.1 hd ⟨h', hz.1⟩ hx.1)
    have h₂ : choice V y i = 0 := choice_eq_zero_iff.2 (hi.trans hz.2)
    rw [hx.2] at h₁
    rw [hy.2, h₁] at h₂
    exact one_ne_zero h₂
  refine ⟨hzV, funext fun i => ?_⟩
  rcases side_eq (c i) with h | h
  · rw [h, choice_eq_zero_iff]
    exact (choice_eq_zero_iff.1 ((congrFun hx.2 i).trans h)).trans hz.1
  · rw [h, choice_eq_one_iff]
    exact hz.2.trans_lt (choice_eq_one_iff.1 ((congrFun hy.2 i).trans h))

/-- This interval is open in `[-1, 1]`. -/
theorem exists_isOpen_part : ∃ O : Set ℝ, IsOpen O ∧ part V c = O ∩ Icc (-1 : ℝ) 1 := by
  obtain ⟨O, hO, hVO⟩ := V.obj.down.2.exists_isOpen
  refine ⟨O ∩ ⋂ i, if c i = 1 then Iio (gapStart V i) else Ioi (gapStart V i),
    hO.inter (isOpen_iInter_of_finite fun i => ?_), ?_⟩
  · split_ifs
    exacts [isOpen_Iio, isOpen_Ioi]
  · have key : ∀ s ∈ V.obj.down.1, ∀ i, choice V s i = c i ↔
        s ∈ if c i = 1 then Iio (gapStart V i) else Ioi (gapStart V i) := fun s hs i => by
      rcases side_eq (c i) with h | h
      · rw [h, choice_eq_zero_iff, if_neg zero_ne_one, mem_Ioi, le_iff_lt_or_eq]
        exact or_iff_left (ne_gapStart hs i).symm
      · rw [h, choice_eq_one_iff, if_pos rfl, mem_Iio]
    rw [inter_right_comm, ← hVO]
    ext s
    exact and_congr_right fun hs =>
      funext_iff.trans ((forall_congr' (key s hs)).trans mem_iInter.symm)

/-- Sides that increase with the gap are those of some point of `V`. -/
theorem part_nonempty (hc : Monotone c) : (part V c).Nonempty := by
  by_cases h : ∃ i, c i = 1
  · obtain ⟨i, hi, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := Fin _)) {i | c i = 1} h
    obtain ⟨-, -, y, hy, hsub⟩ := gapStart_mem V i
    have h₀ : ∀ j, j < i → c j = 0 := fun j hj =>
      (side_eq (c j)).resolve_right fun h => hmin j h hj
    have hev : ∀ᶠ s in 𝓝[<] gapStart V i,
        s ∈ Ioo y (gapStart V i) ∧ ∀ j, j < i → gapStart V j < s :=
      Eventually.and (Ioo_mem_nhdsLT hy) (eventually_all.2 fun j => by
        by_cases hj : j < i
        · filter_upwards [Ioo_mem_nhdsLT ((gapStart V).strictMono hj)] with s hs _ using hs.1
        · exact Eventually.of_forall fun _ h => (hj h).elim)
    obtain ⟨s, hs, hsj⟩ := hev.exists
    refine ⟨s, hsub hs, funext fun j => ?_⟩
    rcases lt_or_ge j i with hj | hj
    · rw [h₀ j hj, choice_eq_zero_iff]
      exact (hsj j hj).le
    · rw [choice_eq_one_iff.2 (hs.2.trans_le ((gapStart V).monotone hj))]
      have h₁ := hc hj
      rw [show c i = 1 from hi] at h₁
      exact (Fin.last_le_iff (n := 1)).1 h₁ |>.symm
  · refine ⟨1, V.property.2, funext fun j => ?_⟩
    rw [choice_eq_zero_iff.2 (gapStart_lt_one j).le]
    exact ((side_eq (c j)).resolve_right
      fun h' => h ⟨j, h'⟩).symm

variable {e : f ⁻¹' Ioo (-1 : ℝ) 1 ≃ₜ Ioo (-1 : ℝ) 1 × F} (he : ∀ p, ((e p).1 : ℝ) = f p.1)
  (hf : Continuous f) (hf' : ∀ x, f x ∈ Icc (-1 : ℝ) 1) {U : Fin 2 → Set X}
  (hU₀ : U 0 = {x | -1 < f x}) (hU₁ : U 1 = {x | f x < 1})

include hf' hU₀ hU₁ in
omit [TopologicalSpace X] in
/-- A point lies in all chosen open sets exactly if its level has these sides. -/
theorem forall_mem_iff {n : ℕ} (c : Fin n → Fin 2) (x : X) :
    (∀ i, x ∈ U (c i)) ↔ f x ∈ wholePart c := by
  refine Iff.trans (forall_congr' fun i => ?_) (and_iff_right (hf' x)).symm
  rcases side_eq (c i) with h | h <;> simp [h, hU₀, hU₁]

include he hf hf' hU₀ hU₁ in
/-- The part of the space over a disc-like open subset of `[-1, 1]` that contains both end points is
homotopy equivalent to the disjoint union, over the monotone choices of a side for each gap, of the
intersections of the chosen open parts, by the sides on which a point lies. -/
theorem exists_homotopyEquiv_choices (V : Disc.containsEnds.{0}.FullSubcategory) :
    ∃ E : ContinuousMap.HomotopyEquiv (f ⁻¹' V.obj.down.1)
      {z : Sides V × X | Monotone z.1 ∧ ∀ i, z.2 ∈ U (z.1 i)},
      ∀ x, (E x).1 = (choice V (f x.1), x.1) := by
  let Y : Set (Sides V × X) := {z | Monotone z.1 ∧ ∀ i, z.2 ∈ U (z.1 i)}
  let κ : Y → {c : Sides V // Monotone c} := fun z => ⟨z.1.1, z.2.1⟩
  have hκ : IsLocallyConstant κ := (IsLocallyConstant.iff_continuous _).2
    ((continuous_fst.comp continuous_subtype_val).subtype_mk _)
  have hcore : ∀ c : {c : Sides V // Monotone c},
      ∃ a b μ, IsCore (part V c.1) (wholePart c.1) a b μ := fun c => by
    refine exists_isCore (part_nonempty c.2) exists_isOpen_part (fun s hs => hs.1)
      (fun h h' => ?_) ?_
    · exact (side_eq (c.1 0)).elim (fun h₀ => ((h.2 0).1 h₀).false) fun h₀ => ((h'.2 0).2 h₀).false
    · rintro _ hx (rfl | rfl)
      · refine ⟨V.property.1, funext fun i => ?_⟩
        rw [choice_eq_one_iff.2 (neg_one_lt_gapStart i)]
        exact ((side_eq (c.1 i)).resolve_left
          fun h => ((hx.2 i).1 h).false).symm
      · refine ⟨V.property.2, funext fun i => ?_⟩
        rw [choice_eq_zero_iff.2 (gapStart_lt_one i).le]
        exact ((side_eq (c.1 i)).resolve_right
          fun h => ((hx.2 i).2 h).false).symm
  choose a b μ hcore using hcore
  have hI : ∀ c : {c : Sides V // Monotone c},
      part V c.1 ⊆ Icc (-1 : ℝ) 1 := fun c s hs => V.obj.down.2.subset hs.1
  have hI' : ∀ c : {c : Sides V // Monotone c},
      wholePart c.1 ⊆ Icc (-1 : ℝ) 1 := fun c s hs => hs.1
  have hmem : ∀ z : Y, f z.1.2 ∈ wholePart (κ z).1 := fun z =>
    (forall_mem_iff hf' hU₀ hU₁ _ _).1 z.2.2
  have hcont : Continuous fun x : f ⁻¹' V.obj.down.1 => choice V (f x.1) := by
    refine continuous_pi fun i => ((IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_).continuous
    have hx : ContinuousAt (fun y : f ⁻¹' V.obj.down.1 => f y.1) x :=
      (hf.comp continuous_subtype_val).continuousAt
    rcases lt_or_gt_of_ne (ne_gapStart x.2 i) with h | h
    · filter_upwards [hx.eventually (gt_mem_nhds h)] with y hy
      rw [choice_eq_one_iff.2 h, choice_eq_one_iff.2 hy]
    · filter_upwards [hx.eventually (lt_mem_nhds h)] with y hy
      rw [choice_eq_zero_iff.2 h.le, choice_eq_zero_iff.2 hy.le]
  let j : C(f ⁻¹' V.obj.down.1, Y) := ⟨fun x => ⟨(choice V (f x.1), x.1), monotone_choice _,
    (forall_mem_iff hf' hU₀ hU₁ _ _).2 (part_subset_wholePart ⟨x.2, rfl⟩)⟩,
      (hcont.prodMk continuous_subtype_val).subtype_mk _⟩
  have hj : IsEmbedding j := IsEmbedding.of_comp j.continuous
    (continuous_snd.comp continuous_subtype_val) IsEmbedding.subtypeVal
  have hrange : ∀ z : Y, f z.1.2 ∈ part V z.1.1 → z ∈ range j := fun z hz =>
    ⟨⟨z.1.2, hz.1⟩, Subtype.ext (Prod.ext hz.2 rfl)⟩
  let H : C(unitInterval × Y, Y) := ⟨fun z => ⟨(z.2.1.1, flow e κ a b μ (fun z => z.1.2) z),
    z.2.2.1,
    (forall_mem_iff hf' hU₀ hU₁ _ _).2 (apply_flow_mem he hcore hI hI' hmem z.1 z.2
      (ordConnected_wholePart _) part_subset_wholePart (hmem z.2))⟩,
    ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk
      (continuous_flow he hcore hI hI' hmem hf (continuous_snd.comp continuous_subtype_val)
        hκ)).subtype_mk _⟩
  obtain ⟨E, hE⟩ := exists_homotopyEquiv hj H
    (fun z => Subtype.ext (Prod.ext rfl
      (flow_zero (κ := κ) (a := a) (b := b) (μ := μ) (p := fun z : Y => z.1.2) he z)))
    (fun z => hrange _ (apply_flow_one_mem he hcore hI hI' hmem z))
    fun t x => hrange _ (apply_flow_mem he hcore hI hI' hmem t _ ordConnected_part subset_rfl
      ⟨x.2, rfl⟩)
  exact ⟨E, fun x => congrArg Subtype.val (DFunLike.congr_fun hE x)⟩

end FurtherNotions.CollarDeformation
