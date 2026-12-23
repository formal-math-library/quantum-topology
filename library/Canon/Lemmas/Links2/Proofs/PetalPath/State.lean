import Canon.Lemmas.Links2.Proofs.PetalPath.Cells
import Canon.Lemmas.Links2.Proofs.PetalPath.Graph

/-!
# States of a path with petals

Every state of a coloured path with petals is a picture of petals: below the cut it is one tangle
into the legs, whose matching and circles give the bundles of the petals joined along the path, and
over each hole it consists of nested strands.

## Main definitions

* `Published2.Links.PetalPath.pathWith`: bundles joined along a path with given stable tangles on
  the edges.

## Main results

* `Published2.Links.PetalPath.exists_isPetalPicture`
-/

noncomputable section

open scoped Manifold ContDiff
open Set Function

namespace Published2.Links.PetalPath

open Canon (PlanarMatching)
open Canon.PlanarMatching (loopCount petalSize)
open Canon.Skein (IsPlanarTangle)
open Canon.BHMVPlanar (planarRegion petalCell petalCentre lowBox stripSquare cableRow
  strictMono_cableRow cableRow_mem strictMono_append petalLegRow IsPetalPicture)

/-! ### The legs -/

/-- The number of strands in the first `t` legs. -/
def legCount (b : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => legCount b t + b t

/-- The strands of the first `t` legs at the cut. -/
def legRow (b : ℕ → ℕ) : ∀ t, Fin (legCount b t) → ℝ
  | 0 => Fin.elim0
  | t + 1 => Fin.append (legRow b t) (cableRow (b t) (column (t + 1)))

/-- The discs and strips of the first `t` steps of the path. -/
def cells (g : ℕ) : ℕ → Set (ℝ × ℝ)
  | 0 => ∅
  | t + 1 => box g (t + 1) ∪ (pathBar t '' stripSquare ∪ cells g t ∪ legBar t '' stripSquare)

theorem fst_le_of_mem_cells {g : ℕ} {q : ℝ × ℝ} : ∀ {t : ℕ}, q ∈ cells g t →
    q.1 ≤ column t + 1 / 20
  | t + 1, .inl h => by
    have := (mem_windowBox (level_lt (by omega)) h).1.2
    have := column_mono (min_le_left (t + 1) (2 * g))
    linarith
  | t + 1, .inr (.inl (.inl ⟨p, hp, e⟩)) => by
    have := (abs_le.1 (bar_mem (x := column t) (level_lt (show 2 * t + 2 < 2 * t + 3 by omega))
      hp).1).2
    rw [show bar _ _ _ p = q from e] at this
    have := column_add_le_succ t
    linarith
  | t + 1, .inr (.inl (.inr h)) => by
    have := fst_le_of_mem_cells h
    have := column_add_le_succ t
    linarith
  | t + 1, .inr (.inr ⟨p, hp, e⟩) => by
    have := (abs_le.1 (bar_mem (x := column (t + 1)) (level_lt (show 0 < 2 * t + 3 by omega))
      hp).1).2
    rw [show bar _ _ _ p = q from e] at this
    linarith

/-! ### The tangles -/

variable {K : Type*} [Field K] (δ : K) {g : ℕ}

/-- The bundles of a path with petals joined without turnbacks, with stable tangles on the edges. -/
def pathWith (p b : ℕ → ℕ) (x : Fin (2 * g + 1 + 2 * g) → Canon.TL.StableTangle δ) :
    ∀ t, t ≤ 2 * g → Canon.TL.StableTangle δ
  | 0, _ => 1
  | t + 1, h => pathWith p b x t (by omega) * x (Fin.castAdd _ ⟨t, by omega⟩) *
      (Canon.TL.stableStrands δ).sh (p t) (x (Fin.natAdd _ ⟨t, h⟩)) *
      Canon.EdgeTree.forkState δ (p t) (b t) (p (t + 1))

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [T2Space F]
  (ψ : F ≃ₘ^∞⟮𝓡 2, 𝓘(ℝ, ℝ × ℝ)⟯ planarRegion g) (hg : 1 ≤ g)

theorem coe_strip (e : Fin (2 * g + 1 + 2 * g)) {q : ℝ × ℝ} (hq : q ∈ stripSquare) :
    (ψ ((graph ψ hg).strip e q) : ℝ × ℝ) = planeStrip g e q := by
  rw [graph, Diffeomorph.apply_symm_apply, coe_toRegion (strip_mem_planarRegion hg e hq)]

include hg in
theorem image_disc (v : Fin (2 * g + 2 + g)) :
    (fun p => (ψ p : ℝ × ℝ)) '' (graph ψ hg).disc v = planeDisc g v := by
  refine Subset.antisymm (image_subset_iff.2 fun p hp => hp) fun q hq => ?_
  have h := planeDisc_subset hg v hq
  refine ⟨ψ.symm ⟨q, h⟩, ?_, by simp⟩
  show (ψ (ψ.symm ⟨q, h⟩) : ℝ × ℝ) ∈ planeDisc g v
  simpa using hq

theorem coe_strip_castAdd (t : Fin (2 * g + 1)) {q : ℝ × ℝ} (hq : q ∈ stripSquare) :
    (ψ ((graph ψ hg).strip (Fin.castAdd _ t) q) : ℝ × ℝ) = pathBar t q := by
  rw [coe_strip ψ hg _ hq, planeStrip, Fin.addCases_left]

theorem coe_strip_natAdd (t : Fin (2 * g)) {q : ℝ × ℝ} (hq : q ∈ stripSquare) :
    (ψ ((graph ψ hg).strip (Fin.natAdd _ t) q) : ℝ × ℝ) = legBar t q := by
  rw [coe_strip ψ hg _ hq, planeStrip, Fin.addCases_right]

theorem ends_castAdd (t : Fin (2 * g + 1)) (y : Bool) :
    ends g (Fin.castAdd _ t) y = Fin.castAdd g (if y then t.castSucc else t.succ) := by
  rw [ends, Fin.addCases_left]

theorem ends_natAdd (t : Fin (2 * g)) (y : Bool) :
    ends g (Fin.natAdd _ t) y =
      if y then Fin.natAdd (2 * g + 2) ⟨t / 2, by omega⟩ else Fin.castAdd g t.succ.castSucc := by
  rw [ends, Fin.addCases_right]

/-- The half-edges at a vertex of the path. -/
theorem mem_halfEdges_castAdd {t : ℕ} (ht : t + 1 ≤ 2 * g) {h : Fin (2 * g + 1 + 2 * g) × Bool} :
    h ∈ (graph ψ hg).halfEdges (Fin.castAdd g ⟨t + 1, by omega⟩) ↔
      h = (Fin.castAdd _ ⟨t + 1, by omega⟩, true) ∨ h = (Fin.castAdd _ ⟨t, by omega⟩, false) ∨
      h = (Fin.natAdd _ ⟨t, ht⟩, false) := by
  obtain ⟨e, y⟩ := h
  rw [Skein.StripGraph.halfEdges, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
  show ends g e y = _ ↔ _
  induction e using Fin.addCases with
  | left s =>
    rw [ends_castAdd]
    cases y <;> simp [Fin.ext_iff]
    omega
  | right s =>
    rw [ends_natAdd]
    cases y <;> simp [Fin.ext_iff] <;> omega

/-- The half-edges at the top of an arch. -/
theorem mem_halfEdges_natAdd (j : Fin g) {h : Fin (2 * g + 1 + 2 * g) × Bool} :
    h ∈ (graph ψ hg).halfEdges (Fin.natAdd (2 * g + 2) j) ↔
      h = (Fin.natAdd _ ⟨2 * j, by omega⟩, true) ∨
      h = (Fin.natAdd _ ⟨2 * j + 1, by omega⟩, true) := by
  obtain ⟨e, y⟩ := h
  rw [Skein.StripGraph.halfEdges, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
  show ends g e y = _ ↔ _
  induction e using Fin.addCases with
  | left s =>
    rw [ends_castAdd]
    cases y <;> simp [Fin.ext_iff] <;> omega
  | right s =>
    rw [ends_natAdd]
    cases y <;> simp [Fin.ext_iff] <;> omega

variable {ψ hg} [IsManifold (𝓡 2) ∞ F] {colour : Fin (2 * g + 1 + 2 * g) → ℕ}
  {D : ∀ e, TemperleyLiebB.Diagram (colour e) (colour e)} {C : Set F}
  {L : Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ)} {p b : ℕ → ℕ}

theorem legRow_le {t : ℕ} (i : Fin (legCount b t)) : legRow b t i ≤ column t + 1 / 20 := by
  induction t with
  | zero => exact i.elim0
  | succ t ih =>
    induction i using Fin.addCases with
    | left i =>
      rw [legRow, Fin.append_left]
      linarith [ih i, column_add_le_succ t]
    | right i =>
      rw [legRow, Fin.append_right]
      exact (cableRow_mem _ i).2.le

theorem strictMono_legRow (t : ℕ) : StrictMono (legRow b t) := by
  induction t with
  | zero => exact fun i => i.elim0
  | succ t ih =>
    refine strictMono_append ih (strictMono_cableRow _ _) fun i j => ?_
    linarith [legRow_le i, column_add_le_succ t, (cableRow_mem (column (t + 1)) j).1]

/-- **The tangle of a path.** -/
theorem exists_path_tangle (hC : (graph ψ hg).IsState colour D C)
    (hL : (L : Set (F × ℝ)) = C ×ˢ Icc (-1 : ℝ) 1)
    (hp : ∀ t : Fin (2 * g + 1), colour (Fin.castAdd _ t) = p t)
    (hb : ∀ t : Fin (2 * g), colour (Fin.natAdd _ t) = b t) (h0 : p 0 = 0) :
    ∀ (t : ℕ) (ht : t ≤ 2 * g), ∃ (M : PlanarMatching (p t) (legCount b t)) (c : ℕ),
      IsPlanarTangle (cableRow (p t) (column t)) (legRow b t) (level (2 * t + 2)) (level 0)
        ((fun p => (ψ p : ℝ × ℝ)) '' C ∩ cells g t) M c ∧
      δ ^ c • Canon.TL.stableOf (Canon.TL.diagram δ M) =
        pathWith δ p b (Canon.EdgeTree.edgeState δ colour D) t ht
  | 0, _ => by
    have key : ∀ n, n = 0 → ∃ (M : PlanarMatching n 0) (c : ℕ),
        IsPlanarTangle (cableRow n (column 0)) Fin.elim0 (level 2) (level 0) ∅ M c ∧
        δ ^ c • Canon.TL.stableOf (Canon.TL.diagram δ M) = 1 := by
      rintro _ rfl
      exact ⟨PlanarMatching.id 0, 0, Canon.Skein.isPlanarTangle_empty _ _ _ _ _, by
        rw [pow_zero, one_smul, Canon.TL.diagram_id, Canon.TL.stableOf_id]⟩
    simp only [cells, inter_empty]
    exact key _ h0
  | t + 1, ht => by
    have hψ : Continuous fun p => (ψ p : ℝ × ℝ) := continuous_subtype_val.comp ψ.continuous
    have hψi : Injective fun p => (ψ p : ℝ × ℝ) := Subtype.val_injective.comp ψ.injective
    have hlev : level (2 * t + 3) < level (2 * t + 2) := level_lt (by omega)
    have hcol := column_add_le_succ t
    have hbox : box g (t + 1) = windowBox (column t) (column (t + 1)) (level (2 * (t + 1) + 2))
        (level (2 * (t + 1) + 1)) := by
      rw [box, min_eq_left ht, Nat.add_sub_cancel]
    obtain ⟨M₀, c₀, h₀, e₀⟩ := exists_path_tangle hC hL hp hb h0 t (by omega)
    have ht' : t < 2 * g + 1 := by omega
    obtain ⟨E, hE, eE⟩ := exists_bar_tangle δ hC hL hψ hψi (hp ⟨t, ht'⟩) hlev (x := column t)
      fun q hq => coe_strip_castAdd ψ hg ⟨t, ht'⟩ hq
    obtain ⟨B, hB, eB⟩ := exists_bar_tangle δ hC hL hψ hψi (hb ⟨t, ht⟩)
      (level_lt (show 0 < 2 * t + 3 by omega)) (x := column (t + 1))
      fun q hq => coe_strip_natAdd ψ hg ⟨t, ht⟩ hq
    have hh := fun h => mem_halfEdges_castAdd ψ hg ht (h := h)
    obtain ⟨V, hV, eV⟩ := exists_windowBox_tangle (D := D) δ hC hL hψ hψi ((hh _).2 (.inl rfl))
      ((hh _).2 (.inr (.inl rfl))) ((hh _).2 (.inr (.inr rfl))) (fun _ => (hh _).1)
      (hp ⟨t + 1, by omega⟩) (hp ⟨t, by omega⟩) (hb ⟨t, ht⟩) (l := column t)
      (r := column (t + 1)) (by linarith)
      (level_lt (show 2 * (t + 1) + 1 < 2 * (t + 1) + 2 by omega)) (fun s hs => by
        have h0 : ((0 : ℝ), s) ∈ stripSquare := ⟨⟨le_rfl, zero_le_one⟩, hs⟩
        have h1 : ((1 : ℝ), s) ∈ stripSquare := ⟨⟨zero_le_one, le_rfl⟩, hs⟩
        exact ⟨(coe_strip_castAdd ψ hg ⟨t + 1, by omega⟩ h1).trans (bar_one _ _ _ _),
          (coe_strip_castAdd ψ hg ⟨t, by omega⟩ h0).trans (bar_zero _ _ _ _),
          (coe_strip_natAdd ψ hg ⟨t, ht⟩ h0).trans (bar_zero _ _ _ _)⟩) (by
        rw [image_disc ψ hg, planeDisc, Fin.addCases_left]
        exact hbox)
    have hdis : Disjoint ((fun p => (ψ p : ℝ × ℝ)) '' C ∩ pathBar t '' stripSquare ∪
        (fun p => (ψ p : ℝ × ℝ)) '' C ∩ cells g t)
        ((fun p => (ψ p : ℝ × ℝ)) '' C ∩ legBar t '' stripSquare) := by
      refine Set.disjoint_left.2 fun q hq hq' => ?_
      have h1 : q.1 ≤ column t + 1 / 20 := by
        rcases hq with ⟨-, p, hp, rfl⟩ | ⟨-, hq⟩
        · have := (abs_le.1 (bar_mem (x := column t) hlev hp).1).2
          simp only [pathBar]
          linarith
        · exact fst_le_of_mem_cells hq
      obtain ⟨-, p, hp, rfl⟩ := hq'
      have := (abs_le.1 (bar_mem (x := column (t + 1))
        (level_lt (show 0 < 2 * t + 3 by omega)) hp).1).1
      simp only [legBar] at h1
      linarith
    have hup := (hE.stack hlev (level_lt (by omega)) (strictMono_cableRow _ _).injective h₀).tensor
      hB hdis
    have hinj : Injective
        (Fin.append (cableRow (p t) (column t)) (cableRow (b t) (column (t + 1)))) :=
      (strictMono_append (strictMono_cableRow _ _) (strictMono_cableRow _ _) fun i j => by
        linarith [(cableRow_mem (column t) i).2, (cableRow_mem (column (t + 1)) j).1]).injective
    have hall := hV.stack (level_lt (by omega)) (level_lt (by omega)) hinj hup
    refine ⟨V.comp ((E.comp M₀).tensor B), 0 + (0 + c₀ + loopCount E M₀ + 0) +
      loopCount V ((E.comp M₀).tensor B), ?_, ?_⟩
    · rw [cells, inter_union_distrib_left, inter_union_distrib_left, inter_union_distrib_left, hbox]
      exact hall
    · refine (Canon.BHMVPlanar.stableOf_comp_diagram δ V _ 0 _).trans ?_
      rw [Canon.BHMVPlanar.stableOf_tensor_diagram, pow_zero, one_smul, add_zero, ← smul_mul_assoc,
        Canon.BHMVPlanar.stableOf_comp_diagram, e₀, pow_zero, one_smul, eE, eB, eV]
      rfl

/-! ### The picture of a state -/

theorem subset_cells {g s : ℕ} : ∀ {t : ℕ}, s < t → box g (s + 1) ⊆ cells g t ∧
    pathBar s '' stripSquare ⊆ cells g t ∧ legBar s '' stripSquare ⊆ cells g t
  | t + 1, h => by
    rcases (Nat.lt_succ_iff_lt_or_eq.1 h) with h | rfl
    · obtain ⟨h1, h2, h3⟩ := subset_cells (g := g) h
      have : cells g t ⊆ cells g (t + 1) := fun q hq => .inr (.inl (.inr hq))
      exact ⟨h1.trans this, h2.trans this, h3.trans this⟩
    · exact ⟨fun q hq => .inl hq, fun q hq => .inr (.inl (.inl hq)), fun q hq => .inr (.inr hq)⟩

theorem cells_subset {g : ℕ} : ∀ {t : ℕ}, t ≤ 2 * g → cells g t ⊆ lowBox g
  | 0, _ => empty_subset _
  | t + 1, h => by
    refine union_subset (box_subset ⟨t + 1, by omega⟩) (union_subset (union_subset ?_
      (cells_subset (by omega))) ?_)
    · rintro _ ⟨q, hq, rfl⟩
      have := strip_mem_lowBox (g := g) (Fin.castAdd _ ⟨t, by omega⟩) hq
      rwa [planeStrip, Fin.addCases_left] at this
    · rintro _ ⟨q, hq, rfl⟩
      have := strip_mem_lowBox (g := g) (Fin.natAdd _ ⟨t, h⟩) hq
      rwa [planeStrip, Fin.addCases_right] at this

/-- At the cut the cells consist of the ends of the legs. -/
theorem exists_leg_of_mem_cells {g : ℕ} {q : ℝ × ℝ} : ∀ {t : ℕ}, q ∈ cells g t →
    level 0 ≤ q.2 → ∃ s < t, ∃ r ∈ stripSquare, r.1 = 1 ∧ legBar s r = q
  | t + 1, .inl h, hq => by
    have := (mem_windowBox (level_lt (by omega)) h).2.1.2
    exact absurd (hq.trans this) (not_le.2 (level_lt (by omega)))
  | t + 1, .inr (.inl (.inl ⟨p, hp, e⟩)), hq => by
    have := (bar_mem (x := column t) (level_lt (show 2 * t + 2 < 2 * t + 3 by omega))
      hp).2.1.2
    rw [show bar _ _ _ p = q from e] at this
    exact absurd (hq.trans this) (not_le.2 (level_lt (by omega)))
  | t + 1, .inr (.inl (.inr h)), hq => by
    obtain ⟨s, hs, h⟩ := exists_leg_of_mem_cells h hq
    exact ⟨s, by omega, h⟩
  | t + 1, .inr (.inr ⟨p, hp, e⟩), hq => by
    obtain ⟨-, ⟨-, h1⟩, -, h2⟩ := bar_mem (x := column (t + 1))
      (level_lt (show 0 < 2 * t + 3 by omega)) hp
    rw [show bar _ _ _ p = q from e] at h1 h2
    exact ⟨t, by omega, p, hp, h2 (h1.antisymm hq), e⟩

/-- The strands of the legs at the cut are those of the petals. -/
theorem range_legRow {a : Fin g → ℕ} (ha : ∀ j : Fin g, b (2 * j) = a j ∧ b (2 * j + 1) = a j) :
    range (legRow b (2 * g)) = range (petalLegRow a) := by
  have key : ∀ t, range (legRow b t) =
      {x | ∃ s < t, x ∈ range (cableRow (b s) (column (s + 1)))} := by
    intro t
    induction t with
    | zero => exact (range_eq_empty_iff.2 ⟨fun i => i.elim0⟩).trans (by simp)
    | succ t ih =>
      rw [show range (legRow b (t + 1)) = range (legRow b t) ∪ range _ from
        Canon.BHMVPlanar.range_fin_append _ _, ih]
      ext x
      constructor
      · rintro (⟨s, hs, hx⟩ | hx)
        exacts [⟨s, by omega, hx⟩, ⟨t, by omega, hx⟩]
      · rintro ⟨s, hs, hx⟩
        rcases (Nat.lt_succ_iff_lt_or_eq.1 hs) with h | rfl
        exacts [.inl ⟨s, h, hx⟩, .inr hx]
  rw [key, Canon.BHMVPlanar.range_petalLegRow]
  ext x
  simp only [mem_ofPred_eq, mem_iUnion, Canon.BHMVPlanar.legPoints, mem_union]
  have hl : ∀ j : Fin g, range (cableRow (b (2 * j)) (column (2 * j + 1))) =
      range (cableRow (a j) (petalCentre j - 9 / 8)) ∧
      range (cableRow (b (2 * j + 1)) (column (2 * j + 1 + 1))) =
        range (cableRow (a j) (petalCentre j + 9 / 8)) := fun j => by
    rw [(ha j).1, (ha j).2, (column_leg j).1, show column (2 * j + 1 + 1) = _ from (column_leg j).2]
    exact ⟨rfl, rfl⟩
  constructor
  · rintro ⟨s, hs, hx⟩
    rcases Nat.even_or_odd' s with ⟨i, rfl | rfl⟩
    · exact ⟨⟨i, by omega⟩, .inl ((hl ⟨i, by omega⟩).1 ▸ hx)⟩
    · exact ⟨⟨i, by omega⟩, .inr ((hl ⟨i, by omega⟩).2 ▸ hx)⟩
  · rintro ⟨j, hx | hx⟩
    · exact ⟨2 * j, by omega, (hl j).1 ▸ hx⟩
    · exact ⟨2 * j + 1, by omega, (hl j).2 ▸ hx⟩

omit [IsManifold (𝓡 2) ∞ F] in
/-- The edges at the two ends of the path have the colour zero. -/
theorem colour_eq_zero_of_mem_halfEdges
    (hp : ∀ t : Fin (2 * g + 1), colour (Fin.castAdd _ t) = p t) (h0 : p 0 = 0)
    (h1 : p (2 * g) = 0) {t : ℕ} {ht : t < 2 * g + 2} (h : t = 0 ∨ t = 2 * g + 1)
    {q : Fin (2 * g + 1 + 2 * g) × Bool}
    (hq : q ∈ (graph ψ hg).halfEdges (Fin.castAdd g ⟨t, ht⟩)) : colour q.1 = 0 := by
  obtain ⟨e, y⟩ := q
  rw [Skein.StripGraph.halfEdges, Finset.mem_filter, and_iff_right (Finset.mem_univ _)] at hq
  replace hq : ends g e y = _ := hq
  induction e using Fin.addCases with
  | left s =>
    rw [ends_castAdd] at hq
    have hs : (s : ℕ) = 0 ∨ (s : ℕ) = 2 * g := by
      cases y <;> simp [Fin.ext_iff] at hq <;> omega
    rw [hp]
    rcases hs with hs | hs <;> rw [hs]
    exacts [h0, h1]
  | right s =>
    rw [ends_natAdd] at hq
    cases y <;> simp [Fin.ext_iff] at hq <;> omega

omit [IsManifold (𝓡 2) ∞ F] in
/-- A state lies below the cut in the cells of the path and above it in the arches. -/
theorem mem_cells_or_mem_arch (hC : (graph ψ hg).IsState colour D C)
    (hp : ∀ t : Fin (2 * g + 1), colour (Fin.castAdd _ t) = p t) (h0 : p 0 = 0)
    (h1 : p (2 * g) = 0) {x : F} (hx : x ∈ C) :
    (ψ x : ℝ × ℝ) ∈ cells g (2 * g) ∨
      ∃ j : Fin g, (ψ x : ℝ × ℝ) ∈ archPoint (petalCentre j) '' archSquare := by
  rcases hC.1 hx with h | h
  · obtain ⟨v, hv⟩ := mem_iUnion.1 h
    have hv' : (ψ x : ℝ × ℝ) ∈ planeDisc g v := hv
    induction v using Fin.addCases with
    | left t =>
      rw [planeDisc, Fin.addCases_left] at hv'
      obtain ⟨t, ht⟩ := t
      by_cases h : t = 0 ∨ t = 2 * g + 1
      · exact absurd ⟨hx, hv⟩ (eq_empty_iff_forall_notMem.1 (inter_disc_eq_empty hC fun q hq =>
          colour_eq_zero_of_mem_halfEdges hp h0 h1 h hq) x)
      · obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (not_or.1 h).1
        exact .inl ((subset_cells (by omega)).1 hv')
    | right j =>
      rw [planeDisc, Fin.addCases_right] at hv'
      exact .inr ⟨j, hv'⟩
  · obtain ⟨e, q, hq, rfl⟩ := mem_iUnion.1 h
    induction e using Fin.addCases with
    | left t =>
      rw [coe_strip_castAdd ψ hg t hq]
      rcases eq_or_ne (t : ℕ) (2 * g) with h | h
      · exact absurd ⟨hx, mem_image_of_mem _ hq⟩ (eq_empty_iff_forall_notMem.1
          (inter_strip_eq_empty hC ((hp t).trans (by rw [h, h1]))) _)
      · exact .inl ((subset_cells (by omega)).2.1 (mem_image_of_mem _ hq))
    | right t =>
      rw [coe_strip_natAdd ψ hg t hq]
      exact .inl ((subset_cells t.isLt).2.2 (mem_image_of_mem _ hq))

/-- **The picture of a state.**  Every state of the coloured graph is a picture of petals whose
matching and circles give the bundles joined along the path. -/
theorem exists_isPetalPicture (hC : (graph ψ hg).IsState colour D C)
    (hL : (L : Set (F × ℝ)) = C ×ˢ Icc (-1 : ℝ) 1)
    (hp : ∀ t : Fin (2 * g + 1), colour (Fin.castAdd _ t) = p t)
    (hb : ∀ t : Fin (2 * g), colour (Fin.natAdd _ t) = b t) (h0 : p 0 = 0) (h1 : p (2 * g) = 0)
    {a : Fin g → ℕ} (ha : ∀ j : Fin g, b (2 * j) = a j ∧ b (2 * j + 1) = a j) :
    ∃ (M : PlanarMatching 0 (petalSize a)) (c : ℕ),
      IsPetalPicture a (petalLegRow a) M c ((fun p => (ψ p : ℝ × ℝ)) '' C) ∧
      δ ^ c • Canon.TL.stableOf (Canon.TL.diagram δ M) =
        pathWith δ p b (Canon.EdgeTree.edgeState δ colour D) (2 * g) le_rfl := by
  have hψ : Continuous fun p => (ψ p : ℝ × ℝ) := continuous_subtype_val.comp ψ.continuous
  have hψi : Injective fun p => (ψ p : ℝ × ℝ) := Subtype.val_injective.comp ψ.injective
  obtain ⟨M, c, hM, e⟩ := exists_path_tangle δ hC hL hp hb h0 (2 * g) le_rfl
  have hcases : ∀ x ∈ C, _ := fun x => mem_cells_or_mem_arch hC hp h0 h1
  -- the row of the legs
  have hN : legCount b (2 * g) = petalSize a := by
    have := congrArg Nat.card (congrArg (fun s : Set ℝ => (s : Type)) (range_legRow ha))
    rwa [Nat.card_range_of_injective (strictMono_legRow _).injective,
      Nat.card_range_of_injective (Canon.BHMVPlanar.strictMono_petalLegRow a).injective,
      Nat.card_fin, Nat.card_fin] at this
  have hrow : legRow b (2 * g) ∘ Fin.cast hN.symm = petalLegRow a :=
    (StrictMono.range_inj (show StrictMono (legRow b (2 * g) ∘ Fin.cast hN.symm) from fun i j h =>
      strictMono_legRow _ (show Fin.cast hN.symm i < Fin.cast hN.symm j from h))
      (Canon.BHMVPlanar.strictMono_petalLegRow a)).1 (by
        rw [← range_legRow ha]
        exact (finCongr hN.symm).surjective.range_comp _)
  have hT := hM.cast h1 hN
  rw [hrow, Subsingleton.elim (cableRow (p (2 * g)) (column (2 * g)) ∘ Fin.cast h1.symm)
    Fin.elim0] at hT
  -- the cells below the cut and over the holes
  have hlow : (fun p => (ψ p : ℝ × ℝ)) '' C ∩ lowBox g =
      (fun p => (ψ p : ℝ × ℝ)) '' C ∩ cells g (2 * g) := by
    refine Subset.antisymm ?_ fun q hq => ⟨hq.1, cells_subset le_rfl hq.2⟩
    rintro _ ⟨⟨x, hx, rfl⟩, hb'⟩
    refine ⟨mem_image_of_mem _ hx, (hcases x hx).elim id fun ⟨j, ⟨s, θ⟩, hr, e⟩ => ?_⟩
    obtain ⟨h2, h3⟩ := archPoint_mem (petalCentre j) hr
    obtain ⟨h4, h5⟩ := column_leg j
    simp only at hb' ⊢
    rw [← e] at hb' ⊢
    obtain rfl | rfl : θ = _ ∨ θ = _ := h3 (hb'.2.2.antisymm h2.2.1.1)
    · refine (subset_cells (show 2 * (j : ℕ) < 2 * g by omega)).2.2
        ⟨(1, s), ⟨by simp, hr.1⟩, ?_⟩
      rw [legBar, bar_one, archPoint_left, level_zero, h4]
      rfl
    · refine (subset_cells (show 2 * (j : ℕ) + 1 < 2 * g by omega)).2.2
        ⟨(1, -s), ⟨by simp, neg_le_neg hr.1.2, neg_le.1 hr.1.1⟩, ?_⟩
      rw [legBar, bar_one, archPoint_right, level_zero, show column (2 * j + 1 + 1) = _ from h5,
        neg_div, ← sub_eq_add_neg]
      rfl
  have hhigh : ∀ j : Fin g, (fun p => (ψ p : ℝ × ℝ)) '' C ∩ petalCell (petalCentre j) =
      (fun p => (ψ p : ℝ × ℝ)) '' C ∩ archPoint (petalCentre j) '' archSquare := by
    refine fun j => Subset.antisymm ?_ fun q hq => ⟨hq.1, arch_subset j hq.2⟩
    rintro _ ⟨⟨x, hx, rfl⟩, hcell⟩
    refine ⟨mem_image_of_mem _ hx, ?_⟩
    rcases hcases x hx with h | ⟨i, hi⟩
    · obtain ⟨s, hs, r, hr, hr1, e⟩ := exists_leg_of_mem_cells h (level_zero.trans_le hcell.2.1.1)
      have hi := (legBar_mem_arch (t := s) (j := s / 2) hr).2 ⟨rfl, hr1⟩
      rw [e] at hi
      obtain rfl := Canon.BHMVPlanar.eq_of_mem_petalCell hcell (arch_subset ⟨s / 2, by omega⟩ hi)
      exact hi
    · obtain rfl := Canon.BHMVPlanar.eq_of_mem_petalCell hcell (arch_subset i hi)
      exact hi
  refine ⟨M.cast h1 hN, c, ⟨(Canon.BHMVPlanar.strictMono_petalLegRow _).injective, fun p => ?_, ?_,
    ?_, ⟨_, hlow.symm ▸ level_zero ▸ hT⟩, fun j => ?_⟩, ?_⟩
  · simp only [Canon.BHMVPlanar.leftLeg, Canon.BHMVPlanar.rightLeg,
      Canon.BHMVPlanar.petalLegRow_place, Bool.false_eq_true, if_false, if_true]
    have h1 := (cableRow_mem (petalCentre p.1 + -(9 / 8)) p.2).2
    have h2 := (cableRow_mem (petalCentre p.1 + 9 / 8) p.2.rev).1
    constructor <;> linarith
  · obtain ⟨n, γ, hγ, hγp, hγi, hγC⟩ := Skein.StripGraph.exists_loops_of_framedLink hL
    exact ⟨n, fun i => (fun p => (ψ p : ℝ × ℝ)) ∘ γ i, fun i => hψ.comp (hγ i),
      fun i => (hγp i).comp _, fun i j s t e => hγi i j s t (hψi e),
      by simp [hγC, image_iUnion, range_comp]⟩
  · rintro _ ⟨x, hx, rfl⟩
    rcases hcases x hx with h | ⟨j, h⟩
    exacts [.inl (cells_subset le_rfl h), .inr (mem_iUnion.2 ⟨j, arch_subset j h⟩)]
  · have hh := fun h => mem_halfEdges_natAdd ψ hg j (h := h)
    obtain ⟨h4, h5⟩ := column_leg j
    obtain ⟨H, hH, hHk, hHd⟩ := exists_arch_strands (D := D) hC hL hψ hψi
      ((hh _).2 (.inl rfl)) ((hh _).2 (.inr rfl)) (fun _ => (hh _).1)
      ((hb ⟨2 * j, by omega⟩).trans (ha j).1) ((hb ⟨2 * j + 1, by omega⟩).trans (ha j).2)
      (c := petalCentre j) (fun s hs => by
        have h1 : ((1 : ℝ), s) ∈ stripSquare := ⟨⟨zero_le_one, le_rfl⟩, hs⟩
        refine ⟨(coe_strip_natAdd ψ hg ⟨2 * j, by omega⟩ h1).trans ?_,
          (coe_strip_natAdd ψ hg ⟨2 * j + 1, by omega⟩ h1).trans ?_⟩
        · rw [legBar, bar_one, level_zero, h4]
          rfl
        · rw [legBar, bar_one, level_zero, show column (2 * j + 1 + 1) = _ from h5]
          rfl) (by
        rw [image_disc ψ hg, planeDisc, Fin.addCases_right]
        rfl)
    refine ⟨H, (hhigh j).trans hH, fun k => ?_, hHd⟩
    simpa [Canon.BHMVPlanar.cutPoint, Canon.BHMVPlanar.leftLeg, Canon.BHMVPlanar.rightLeg,
      Canon.BHMVPlanar.petalLegRow_place, sub_eq_add_neg] using hHk k
  · rw [← Canon.TL.castHom_diagram, Canon.TL.stableOf_castHom, e]

end Published2.Links.PetalPath
