import Canon.Lemmas.Geometry.Manifold.SelfCrossingSheetData

/-!
# Two crossing fold lines in the plane

The plane is one chart of two crossing folds for the graphic of the lines `y₀ = 0` and `y₀ = y₁`,
and for every finite set `S` it carries sheet data: the sheets `S` on the left of both lines, one
pair more on the right of one line and two pairs more on the right of both. -/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace GenericMap.SelfCrossing.Plane


theorem locus_eq : lines.locus = {q | ∃ k, q 0 = slope k * q 1} := by
  show (⋃ k, line k) ∪ ↑(∅ : Finset (Fin 2 → ℝ)) ∪ ↑(∅ : Finset (Fin 2 → ℝ)) = _
  rw [Finset.coe_empty, union_empty, union_empty]
  ext q
  simp [line]

theorem foldLocus_eq (ε : ℤˣ) : lines.foldLocus ε = {q | (∃ k, q 0 = slope k * q 1) ∧ ε = 1} := by
  ext q
  simp only [Graphic2D.foldLocus, mem_iUnion, exists_prop, mem_ofPred_eq]
  exact ⟨fun ⟨k, h, hq⟩ => ⟨⟨k, hq⟩, h.symm⟩, fun ⟨⟨k, hq⟩, h⟩ => ⟨k, h.symm, hq⟩⟩

/-- The smooth part of a line: what is left without the point of crossing. -/
theorem smoothFold_eq (k : Fin 2) : lines.smoothFold k = {q | q 0 = slope k * q 1 ∧ q 1 ≠ 0} := by
  ext q
  simp only [Graphic2D.smoothFold, Set.mem_sdiff, mem_iUnion, exists_prop, not_exists, not_and,
    mem_ofPred_eq]
  refine and_congr_right fun hk => ⟨fun h h1 => ?_, fun h l hl hq => ?_⟩
  · obtain ⟨l, hl⟩ : ∃ l : Fin 2, l ≠ k := exists_ne k
    refine h l hl ?_
    show q 0 = slope l * q 1
    rw [show q 0 = slope k * q 1 from hk, h1, mul_zero, mul_zero]
  · exact h (SelfCrossing.eq_zero_of_slope hl hq hk).2

/-- The plane is a chart of two crossing folds. -/
theorem kindIn_univ : lines.kindIn univ = .folds 2 := by
  classical
  unfold Graphic2D.kindIn
  rw [if_neg, if_pos]
  · exact ⟨(0 : Fin 2), (1 : Fin 2), show (0 : Fin 2) ≠ 1 by decide, 0, mem_univ _,
      show (0 : Fin 2 → ℝ) 0 = _ by simp, show (0 : Fin 2 → ℝ) 0 = _ by simp⟩
  · simp [lines]

/-! ### The four regions -/

/-- On which side of the two lines a point lies: `true` on the right. -/
def side (q : Fin 2 → ℝ) (k : Fin 2) : Bool := decide (slope k * q 1 < q 0)

theorem coord_ne (q : ↥(univ \ lines.locus)) (k : Fin 2) : q.1 0 ≠ slope k * q.1 1 := fun h =>
  q.2.2 (locus_eq.symm.subset ⟨k, h⟩)

theorem continuous_side : Continuous fun q : ↥(univ \ lines.locus) => side q := by
  refine continuous_pi fun k => (continuous_bool_rng true).2 ?_
  have h₀ : Continuous fun q : ↥(univ \ lines.locus) => q.1 0 :=
    (continuous_apply 0).comp continuous_subtype_val
  have h₁ : Continuous fun q : ↥(univ \ lines.locus) => slope k * q.1 1 :=
    continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val)
  constructor
  · have h : (fun q : ↥(univ \ lines.locus) => side q k) ⁻¹' {true} =
        {q | slope k * q.1 1 ≤ q.1 0} := by
      ext q
      simp only [side, mem_preimage, mem_singleton_iff, decide_eq_true_eq, mem_ofPred_eq]
      exact ⟨le_of_lt, fun h => lt_of_le_of_ne h (coord_ne q k).symm⟩
    exact h ▸ isClosed_le h₁ h₀
  · have h : (fun q : ↥(univ \ lines.locus) => side q k) ⁻¹' {true} =
        {q | slope k * q.1 1 < q.1 0} := by
      ext q
      simp [side]
    exact h ▸ isOpen_lt h₁ h₀

/-- The region on given sides of the lines. -/
def quarter (b : Fin 2 → Bool) : Set (Fin 2 → ℝ) :=
  ⋂ k, if b k then {q | slope k * q 1 < q 0} else {q | q 0 < slope k * q 1}

theorem convex_quarter (b : Fin 2 → Bool) : Convex ℝ (quarter b) := by
  refine convex_iInter fun k => ?_
  have h : IsLinearMap ℝ fun q : Fin 2 → ℝ => q 0 - slope k * q 1 :=
    ⟨fun x y => by simp only [Pi.add_apply]; ring, fun c x => by
      simp only [Pi.smul_apply, smul_eq_mul]; ring⟩
  cases b k
  · simpa [sub_lt_zero] using convex_halfSpace_lt h 0
  · simpa [sub_pos] using convex_halfSpace_gt h 0

theorem quarter_subset (b : Fin 2 → Bool) : quarter b ⊆ univ \ lines.locus := by
  rintro q hb
  refine ⟨mem_univ _, fun h => ?_⟩
  obtain ⟨k, hk⟩ := locus_eq.subset h
  have h := mem_iInter.1 hb k
  cases hbk : b k <;> rw [hbk] at h
  · exact absurd hk (ne_of_lt h)
  · exact absurd hk (ne_of_gt h)

theorem mem_quarter_side (q : ↥(univ \ lines.locus)) : q.1 ∈ quarter (side q) := by
  refine mem_iInter.2 fun k => ?_
  by_cases h : slope k * q.1 1 < q.1 0
  · rw [side, decide_eq_true h]
    exact h
  · rw [side, decide_eq_false h]
    exact lt_of_le_of_ne (not_lt.1 h) (coord_ne q k)

theorem side_eq_of_mem_quarter {b : Fin 2 → Bool} {q : Fin 2 → ℝ} (h : q ∈ quarter b) :
    side q = b := by
  funext k
  have h := mem_iInter.1 h k
  cases hbk : b k <;> rw [hbk] at h
  · exact decide_eq_false (not_lt.2 (le_of_lt h))
  · exact decide_eq_true h

/-- A point of the region on given sides. -/
def base (b : Fin 2 → Bool) : Fin 2 → ℝ :=
  ![if b 0 then 1 else -1, (if b 0 then 1 else -1) + (if b 1 then -1 else 1)]

theorem base_mem (b : Fin 2 → Bool) : base b ∈ quarter b := by
  refine mem_iInter.2 fun k => ?_
  fin_cases k <;> cases h0 : b 0 <;> cases h1 : b 1 <;> simp [base, slope, h0, h1]

/-- The regions are named by the sides of the lines on which they lie. -/
def sideEquiv : ConnectedComponents ↥(univ \ lines.locus) ≃ (Fin 2 → Bool) where
  toFun := continuous_side.connectedComponentsLift
  invFun := fun b => .mk ⟨base b, quarter_subset b (base_mem b)⟩
  left_inv := fun C => by
    obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe C
    exact FoldLine.mk_eq_mk_of_mem (convex_quarter (side q)).isPreconnected (quarter_subset _)
      (base_mem _) (mem_quarter_side q)
  right_inv := fun b => side_eq_of_mem_quarter (base_mem b)

/-- The sides of the region next to a point of a line, on the side `σ` of it. -/
theorem sideEquiv_of_isSideAt {C : ConnectedComponents ↥(univ \ lines.locus)} {p : Fin 2 → ℝ}
    {σ : ℤˣ} (hC : IsSideAt C p σ) (k : Fin 2) :
    sideEquiv C k = if p 0 = slope k * p 1 then decide (σ = 1) else side p k := by
  have hσ : ∀ s : ℝ, 0 < s → |((σ : ℤ) : ℝ) * s| = s := fun s hs => by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [abs_of_pos hs]
  have hsmall : ∀ᶠ s in 𝓝[>] (0 : ℝ), p 0 ≠ slope k * p 1 → s < |p 0 - slope k * p 1| := by
    refine eventually_imp_distrib_left.2 fun h => ?_
    exact nhdsWithin_le_nhds (eventually_lt_nhds (abs_pos.2 (sub_ne_zero.2 h)))
  obtain ⟨s, ⟨⟨h, rfl⟩, hs'⟩, hs⟩ := ((hC.and hsmall).and self_mem_nhdsWithin).exists
  have hs : (0 : ℝ) < s := hs
  show decide (slope k * (p 1 + ((σ : ℤ) : ℝ) * s * Pi.single (M := fun _ => ℝ) 0 1 1) <
    p 0 + ((σ : ℤ) : ℝ) * s * Pi.single (M := fun _ => ℝ) 0 1 0) = _
  rw [Pi.single_eq_same, Pi.single_eq_of_ne (by decide), mul_zero, add_zero, mul_one]
  split_ifs with hp
  · rw [← hp]
    rcases Int.units_eq_one_or σ with rfl | rfl
    · simp [hs]
    · simp [hs.le]
  · have hs' := hs' hp
    rw [← hσ s hs] at hs'
    rw [side, decide_eq_decide]
    have h₁ := abs_le.1 (le_refl |((σ : ℤ) : ℝ) * s|)
    constructor <;> intro h₂ <;> by_contra h₃
    · have h₄ : p 0 - slope k * p 1 < 0 := sub_neg.2 (lt_of_le_of_ne (not_lt.1 h₃) hp)
      rw [abs_of_neg h₄] at hs'
      linarith [h₁.2]
    · rw [abs_of_pos (sub_pos.2 h₂)] at hs'
      linarith [h₁.1]

/-! ### The sheets -/

/-- The sheet datum of the plane as one chart of two crossing folds. -/
def sheetData (S : Type) [Finite S] :
    SheetData lines.locus lines.kindIn (fun _ : Unit => (univ : Set (Fin 2 → ℝ))) where
  loc := fun _ => .folds (SelfCrossing.sheets S)
  kind_loc := fun _ => kindIn_univ.symm
  region := fun _ => sideEquiv
  glue := fun _ _ _ => Equiv.refl _
  cocycle := by intros; exact Equiv.ext fun _ => rfl

/-- The half of a line on which a smooth point lies: `true` above the crossing. -/
def half (k : Fin 2) (p : ↥(univ ∩ lines.smoothFold k)) : Bool := decide (0 < p.1 1)

theorem half_spec {k : Fin 2} (p : ↥(univ ∩ lines.smoothFold k)) :
    p.1 0 = slope k * p.1 1 ∧ p.1 1 ≠ 0 := (smoothFold_eq k).subset p.2.2

theorem continuous_half (k : Fin 2) : Continuous (half k) := by
  have h : Continuous fun p : ↥(univ ∩ lines.smoothFold k) => p.1 1 :=
    (continuous_apply 1).comp continuous_subtype_val
  refine (continuous_bool_rng true).2 ⟨?_, ?_⟩
  · have e : half k ⁻¹' {true} = {p | 0 ≤ p.1 1} := by
      ext p
      simp only [half, mem_preimage, mem_singleton_iff, decide_eq_true_eq, mem_ofPred_eq]
      exact ⟨le_of_lt, fun h => lt_of_le_of_ne h (half_spec p).2.symm⟩
    rw [e]
    exact isClosed_le continuous_const h
  · have e : half k ⁻¹' {true} = {p | 0 < p.1 1} := by
      ext p
      simp [half]
    rw [e]
    exact isOpen_lt continuous_const h

/-- The wall of each half of each line. -/
def wall (S : Type) [Finite S] : Fin 2 → Bool → (LocalSheetData.folds (SelfCrossing.sheets S)).Wall
  | 0, c => ⟨0, ![false, !c], rfl⟩
  | 1, c => ⟨1, ![c, false], rfl⟩

/-- The region below a half line, and the fold that it belongs to. -/
theorem wall_spec (S : Type) [Finite S] {l : Fin 2} (p : ↥(univ ∩ lines.smoothFold l)) (k : Fin 2) :
    ((wall S l (half l p)).1 = k ↔ p.1 0 = slope k * p.1 1) ∧
      (wall S l (half l p)).2.1 k = if p.1 0 = slope k * p.1 1 then false else side p k := by
  obtain ⟨h0, h1⟩ := half_spec p
  fin_cases l
  · have h0 : p.1 0 = 0 := by simpa [slope] using h0
    fin_cases k
    · simp [wall, slope, h0]
    · by_cases hpos : 0 < p.1 1
      · simp [wall, half, slope, side, h0, h1.symm, hpos, hpos.le]
      · simp [wall, half, slope, side, h0, h1.symm, hpos, lt_of_le_of_ne (not_lt.1 hpos) h1]
  · have h0 : p.1 0 = p.1 1 := by simpa [slope] using h0
    fin_cases k
    · simp [wall, half, slope, side, h0, h1]
    · simp [wall, slope, h0]

/-- The arcs of the chart: each half of each line is the wall between the regions beside it. -/
def arcData (S : Type) [Finite S] :
    (sheetData S).ArcData lines.smoothFold lines.foldIndex where
  wall := fun _ l C => wall S l ((continuous_half l).connectedComponentsLift C)
  lower_side := fun _ l p hp C hC => by
    funext k
    show sideEquiv C k = (wall S l (half l ⟨p, hp⟩)).2.1 k
    rw [sideEquiv_of_isSideAt hC, (wall_spec S ⟨p, hp⟩ k).2]
    rfl
  upper_side := fun _ l p hp C hC => by
    funext k
    show sideEquiv C k = ((wall S l (half l ⟨p, hp⟩)).2.1 k ||
      decide (k = (wall S l (half l ⟨p, hp⟩)).1))
    rw [sideEquiv_of_isSideAt hC, (wall_spec S ⟨p, hp⟩ k).2]
    have h := (wall_spec S ⟨p, hp⟩ k).1
    by_cases hk : p 0 = slope k * p 1
    · rw [if_pos hk, if_pos hk, h.2 hk]
      simp
      rfl
    · have h' : ¬ k = (wall S l (half l ⟨p, hp⟩)).1 := fun e => hk (h.1 e.symm)
      rw [if_neg hk, if_neg hk, decide_eq_false h', Bool.or_false]
  glue_incl := fun _ _ _ _ _ _ _ _ _ _ _ _ he he' s => congrFun (FoldLine.isInclAt_unique he he') s
  wall_injOn := fun _ x hx => hx.elim

/-! ### The chart -/

/-- The prism over the plane is a normal-coordinate neighbourhood of two crossing folds. -/
theorem isModelNbhd :
    IsModelNbhd (prism lines.locus univ) (fun ε => prism (lines.foldLocus ε) univ)
      (prism univ univ) [foldK 0, foldK 1] := by
  refine ⟨0, ⟨mem_univ _, mem_univ _⟩, id, SwapCharts.isFlagChartAt_id 0, rfl, contDiffOn_id,
    injOn_id _, ?_, fun ε => ?_⟩
  · rw [image_id, image_id, locus_eq]
    ext y
    simp only [List.mem_cons, List.not_mem_nil, or_false, mem_inter_iff,
      iUnion_iUnion_eq_or_left, iUnion_iUnion_eq_left, mem_union, graphic_foldK]
    exact and_congr_left fun _ => ⟨fun h => Fin.exists_fin_two.1 h.1,
      fun h => ⟨Fin.exists_fin_two.2 h, mem_univ _⟩⟩
  · beta_reduce
    rw [image_id, image_id, foldLocus_eq]
    ext y
    simp only [List.mem_cons, List.not_mem_nil, or_false, mem_inter_iff,
      iUnion_iUnion_eq_or_left, iUnion_iUnion_eq_left, mem_union, foldGraphic_foldK]
    refine and_congr_left fun _ => ⟨fun ⟨⟨hk, hε⟩, _⟩ => ?_, fun h => ?_⟩
    · exact (Fin.exists_fin_two.1 hk).imp (⟨·, hε⟩) (⟨·, hε⟩)
    · exact ⟨⟨Fin.exists_fin_two.2 (h.imp (·.1) (·.1)), h.elim (·.2) (·.2)⟩, mem_univ _⟩

/-- The sheet data of the two lines for the cover of the plane by itself. -/
def sheetData2D (S : Type) [Finite S] :
    SheetData2D lines (fun _ : Unit => (univ : Set (Fin 2 → ℝ))) :=
  { toSheetData := sheetData S
    isOpen := fun _ => ⟨univ, isOpen_univ, (univ_inter _).symm⟩
    iUnion_eq := iUnion_const _
    no_quadruple := fun e => absurd (e.injective (Subsingleton.elim (e 0) (e 1))) (by decide)
    triple := fun e => absurd (e.injective (Subsingleton.elim (e 0) (e 1))) (by decide)
    double := fun i j h => absurd (Subsingleton.elim i j) h
    contractible := fun _ => convex_univ.contractibleSpace univ_nonempty
    model := fun _ => ⟨[foldK 0, foldK 1], by
      rw [kindIn_univ]
      refine ⟨1, 1, ?_⟩
      congr 2 <;> funext x <;> simp [foldK, foldOver, slope], isModelNbhd⟩
    arcs := arcData S }

end GenericMap.SelfCrossing.Plane
