/-
The sphere around a point on a line.
-/
import Canon.Lemmas.FurtherTheory.RTDefect.Equator
import Canon.Lemmas.FurtherTheory.RTDefect.LineCircle
import Canon.Lemmas.FurtherTheory.RTDefect.LineSphere
import Canon.Lemmas.FurtherTheory.RTDefect.SphereTables
import Canon.Lemmas.FurtherTheory.RTDefect.SuspendedCircle
import Canon.Lemmas.FurtherTheory.RTDefect.VertexLabel
import Canon.Lemmas.Supplements.RTDefect.Punctured

/-!
# Points on a line

A line arrives at a point on it and leaves it again.  On the sphere around the point the walls of
the line run between the two points at which the line crosses the sphere.

## Main definitions

* `FurtherTheory.RTDefect.lineDrawing x M`: this sphere for two multimodules over the walls of `x`.
-/

open CategoryTheory MonoidalCategory TensorCat Finset DefectTQFT.StratifiedComplex

noncomputable section

universe v u

namespace FurtherTheory.RTDefect

open DefectTQFT DefectTQFT.RTDefect

section Sphere

variable {L : Fin 4 → Type u} {n : ℕ} (wall : Fin n → L 2 × ℤˣ) (region : ℕ → L 3) (x : L 1)

/-- The edges in walls run from the poles to the walls on the circle. -/
theorem isWallEdge_suspendedCircle {u w : ℕ} (h : IsWallEdge (suspendedCircle wall region x) u w) :
    ∃ a < 2, ∃ i : Fin n, u = 2 * a ∧ w = 6 * i + 1 ∨ u = 6 * i + 1 ∧ w = 2 * a := by
  obtain ⟨hne, c, hc⟩ := h
  rw [label_suspendedCircle] at hc
  split_ifs at hc with h₁ h₂
  · exact absurd (congrArg (fun y : Σ i, L i => (y.1 : ℕ)) (Option.some.inj hc)) (by norm_num)
  · obtain ⟨i, hi, -⟩ := exists_of_circleLabel wall region hc
    rw [not_or, not_not] at h₁
    have h₃ := card_parts {u, w}
    rw [card_pair hne, hi, card_singleton] at h₃
    obtain ⟨a, ha⟩ := card_eq_one.1 (by omega : (evenPart {u, w}).card = 1)
    have ha2 : a ∈ ({0, 1} : Finset ℕ) := h₁.2.1 (ha ▸ mem_singleton_self a)
    have hi' : 2 * (3 * (i : ℕ)) + 1 ∈ ({u, w} : Finset ℕ) :=
      mem_oddPart.1 (hi ▸ mem_singleton_self _)
    have ha' : 2 * a ∈ ({u, w} : Finset ℕ) := mem_evenPart.1 (ha ▸ mem_singleton_self _)
    simp only [mem_insert, mem_singleton] at ha2 hi' ha'
    exact ⟨a, by omega, i, by omega⟩

/-- The walls stand around the poles in their order, between two vertices in a region, of which the
last one may be left out. -/
theorem isAround_pole {a : ℕ} (ha : a < 2) {m : List ℕ}
    (hm : m.Sublist [2 * (circleSize n - 2) + 1]) :
    IsAround (suspendedCircle wall region x) (2 * a) (if a = 0 then -1 else 1)
      ((2 * (circleSize n - 1) + 1) :: (List.ofFn fun i : Fin n => 6 * (i : ℕ) + 1) ++ m) := by
  have h3 := three_le_circleSize n
  obtain ⟨N, hN⟩ : ∃ N, circleSize n = N + 1 := ⟨circleSize n - 1, by omega⟩
  refine ⟨fun u hu => ?_, (2 * N + 1) :: (List.range N).map (2 * · + 1), ?_, ?_, fun u => ?_, ?_⟩
  · obtain ⟨b, -, i, h | h⟩ := isWallEdge_suspendedCircle wall region x hu
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_ofFn.2 ⟨i, h.2.symm⟩))
    · omega
  · refine (hm.append_left _).trans ?_
    have hn : N + 1 = 3 * max n 1 := hN.symm
    have hp : List.Pairwise (· < ·)
        ((List.ofFn fun i : Fin n => 6 * (i : ℕ) + 1) ++ [2 * (N - 1) + 1]) := by
      refine List.pairwise_append.2 ⟨List.pairwise_ofFn.2 fun i j h => ?_,
        List.pairwise_singleton _ _, fun u hu w hw => ?_⟩
      · have : (i : ℕ) < j := h
        omega
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hu
        obtain rfl := List.mem_singleton.1 hw
        have := i.isLt
        omega
    rw [hN]
    refine List.Sublist.cons_cons _ (List.sublist_of_subperm_of_pairwise (r := (· ≤ ·))
      (List.subperm_of_subset (hp.imp fun h => h.ne) fun u hu => ?_) (hp.imp fun h => h.le)
      (List.pairwise_map.2 (List.pairwise_lt_range.imp fun h => by omega)))
    refine List.mem_map.2 ?_
    rcases List.mem_append.1 hu with hu | hu
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hu
      exact ⟨3 * i, List.mem_range.2 (by omega), by omega⟩
    · exact ⟨N - 1, List.mem_range.2 (by omega), (List.mem_singleton.1 hu).symm⟩
  · refine List.nodup_cons.2 ⟨?_, ?_⟩
    · simp
    · exact List.nodup_range.map fun _ _ h => by simpa using h
  · constructor
    · intro hu
      obtain ⟨v, hv, rfl⟩ : ∃ v < circleSize n, u = 2 * v + 1 := by
        rcases List.mem_cons.1 hu with rfl | hu
        · exact ⟨N, by omega, rfl⟩
        · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
          exact ⟨v, by have := List.mem_range.1 hv; omega, rfl⟩
      exact ⟨by omega, mem_faces.2 (by rw [label_pole_vertex wall region x ha hv]; rfl)⟩
    · rintro ⟨hne, hu⟩
      obtain ⟨v, hv, rfl⟩ := exists_of_mem_faces_pole wall region x hne hu
      rcases (by omega : v = N ∨ v < N) with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_range.2 h))
  · have hr : (((2 * N + 1) :: (List.range N).map (2 * · + 1) : List ℕ) : Cycle ℕ) =
        Cycle.map (2 * · + 1) (List.range N.succ : List ℕ) := by
      rw [Cycle.coe_cons_eq_coe_append, List.range_succ]
      simp
    rw [hr, Cycle.chain_map, Cycle.chain_range_succ]
    exact ⟨triangle_pole wall region x ha (by omega) (by rw [hN, Nat.mod_self]), fun m hm =>
      triangle_pole wall region x ha (by omega) (by rw [hN, Nat.mod_eq_of_lt (by omega)])⟩

/-- An edge from a wall of the circle to the pole `2` points to the pole if the wall is positive,
and one to the pole `0` if it is negative. -/
theorem isInward_pole {a : ℕ} (ha : a < 2) (i : Fin n) :
    (suspendedCircle wall region x).label {2 * a, 6 * (i : ℕ) + 1} = some ⟨2, (wall i).1⟩ ∧
      (IsInward (suspendedCircle wall region x) (2 * a) (6 * i + 1) ↔
        (a = 1 ↔ (wall i).2 = 1)) := by
  have hi : 3 * (i : ℕ) < circleSize n := by
    have := i.isLt
    rw [circleSize]
    omega
  have hw : 3 * (i : ℕ) / 3 < n ∧ 3 * (i : ℕ) % 3 = 0 := by
    have := i.isLt
    omega
  have e : (⟨3 * (i : ℕ) / 3, hw.1⟩ : Fin n) = i := Fin.ext (Nat.mul_div_cancel_left _ three_pos)
  have hl := circleVertexLabel_wall wall region i
  have h := label_pole_vertex wall region x ha hi
  rw [hl, show 2 * (3 * (i : ℕ)) + 1 = 6 * i + 1 by omega] at h
  refine ⟨h, ?_⟩
  have ho := orient_pole wall region x ha (singleton_ne_empty (3 * (i : ℕ)))
    ⟨_, circleLabel_singleton wall region hi, by rw [hl]; rfl⟩
  rw [isTop_circleSphere_wall wall region hi hw, e, image_singleton,
    show 2 * (3 * (i : ℕ)) + 1 = 6 * i + 1 by omega] at ho
  rw [IsInward, ho]
  generalize shuffleSign {6 * (i : ℕ) + 1} {2 * a} = t
  generalize (wall i).2 = s
  interval_cases a <;> revert s t <;> decide

/-- The pieces of the walls run from one pole to the other. -/
theorem isArc_pole {a : ℕ} (ha : a < 2) (i : Fin n) :
    IsArc (suspendedCircle wall region x) {v | ∃ b : Bool, v ∈ [if b then 2 else 0]}
      [2 * a, 6 * i + 1, 2 * (1 - a)] := by
  have h {a : ℕ} (ha : a < 2) : IsWallEdge (suspendedCircle wall region x) (2 * a) (6 * i + 1) :=
    ⟨by omega, _, (isInward_pole wall region x ha i).1⟩
  refine ⟨?_, .cons_cons (h ha) (.cons_cons ?_ (.singleton _)), ?_⟩
  · simp
    omega
  · obtain ⟨h₁, c, h₂⟩ := h (a := 1 - a) (by omega)
    exact ⟨h₁.symm, c, pair_comm (2 * (1 - a)) _ ▸ h₂⟩
  · simp
    omega

end Sphere

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}

section Label

variable {L : Fin 4 → Type u} {K : StratifiedComplex L 1} {p : ℕ} {x : L 1}
  (h : K.label {p} = some ⟨1, x⟩) (y : L 1)

/-- Another label of a line at a vertex does not change the edges in walls. -/
theorem isWallEdge_setLabel {u w : ℕ} : IsWallEdge (setLabel h y) u w ↔ IsWallEdge K u w :=
  and_congr_right fun _ => exists_congr fun _ => label_setLabel_iff h y (by simp)

theorem isAround_setLabel {v : ℕ} {ε : ℤˣ} {l : List ℕ} :
    IsAround (setLabel h y) v ε l ↔ IsAround K v ε l := by
  simp only [IsAround, isWallEdge_setLabel, faces_setLabel]
  rfl

theorem isArc_setLabel {M : Set ℕ} {l : List ℕ} : IsArc (setLabel h y) M l ↔ IsArc K M l := by
  simp only [IsArc, show IsWallEdge (setLabel h y) = IsWallEdge K from
    funext₂ fun _ _ => propext (isWallEdge_setLabel h y)]

end Label

attribute [local instance] regionPivotal

/-- The multimodules over the walls of the line `x`. -/
abbrev LineModule (x : LineLabel P E) : Type (v + 1) :=
  CyclicMultimodule (regionRibbon E _ x.isRibbon) (fun w => ⟨(w.algebra E x.isRibbon).obj⟩)
    fun i => (x.wall i, x.sign i)

/-- The line `x` with another multimodule over its walls. -/
abbrev withModule (x : LineLabel P E) (M : LineModule x) : LineLabel P E :=
  { x with multimodule := M }

variable (x : LineLabel P E) (M : Bool → LineModule x)

/-- The suspension of the circle of a line. -/
abbrev lineSuspension : StratifiedComplex (HigherLabel P E) 1 :=
  suspendedCircle (L := HigherLabel P E) (fun i => ((x.wall i).1, x.sign i))
    (fun j => x.region (Fin.ofNat _ (j + 1))) (withModule x (M false))

theorem label_lineSuspension : (lineSuspension x M).label {2} = some ⟨1, withModule x (M false)⟩ :=
  label_pole _ _ _ one_lt_two ∅

/-- The sphere around a point at which a line arrives and a line over the same walls leaves. -/
abbrev lineSphere : StratifiedComplex (HigherLabel P E) 1 :=
  setLabel (label_lineSuspension x M) (withModule x (M true))

/-- It triangulates a smooth surface. -/
theorem isRealisable_lineSphere : Supplements.IsRealisable (lineSphere x M) :=
  (isRealisable_suspendedCircle ..).congr (faces_setLabel ..) fun _ _ _ => rfl

theorem label_lineSphere_iff {s : Finset ℕ} {z : Σ i, HigherLabel P E i} (hz : z.1 ≠ 1) :
    (lineSphere x M).label s = some z ↔ (lineSuspension x M).label s = some z :=
  label_setLabel_iff _ _ hz

/-- The line that arrives is at the negative vertex `0`, the one that leaves at the positive vertex
`2`. -/
theorem lineSphere_pole (b : Bool) :
    (lineSphere x M).label {if b then 2 else 0} = some ⟨1, withModule x (M b)⟩ ∧
      (lineSphere x M).orient {if b then 2 else 0} = if b then 1 else -1 := by
  have ho {a : ℕ} (ha : a < 2) : (lineSphere x M).orient {2 * a} = if a = 0 then -1 else 1 :=
    orient_poleVertex _ _ _ ha
  cases b
  · exact ⟨(label_setLabel_of_ne _ _ (by decide)).trans (label_pole _ _ _ two_pos ∅), ho two_pos⟩
  · exact ⟨label_setLabel _ _, ho one_lt_two⟩

/-- Two lists with the same number of entries are related if their entries are. -/
theorem forall₂_ofFn {α β : Type*} {R : α → β → Prop} {n : ℕ} {f : Fin n → α} {g : Fin n → β}
    (h : ∀ i, R (f i) (g i)) : List.Forall₂ R (List.ofFn f) (List.ofFn g) :=
  List.forall₂_iff_get.2 ⟨by simp, fun i h₁ h₂ => by simpa using h _⟩

/-- The edges from the poles to the circle are in regions outside the walls. -/
theorem label_lineSphere_region {a v : ℕ} (ha : a < 2) (hv : v < circleSize x.size)
    (h : v % 3 ≠ 0) : ∃ c, (lineSphere x M).label {2 * a, 2 * v + 1} = some ⟨3, c⟩ :=
  ⟨_, (label_lineSphere_iff x M (by simp)).2
    ((label_pole_vertex _ _ _ ha hv).trans (congrArg some (circleVertexLabel_region _ _ h)))⟩

/-- Around a pole one meets the walls in their order and then the vertex before the pole. -/
theorem isAround_lineSphere (b : Bool) {m : List ℕ}
    (hm : m.Sublist [2 * (circleSize x.size - 2) + 1]) :
    IsAround (lineSphere x M) (if b then 2 else 0) (if b then 1 else -1)
      ((2 * (circleSize x.size - 1) + 1) :: (List.ofFn fun i : Fin x.size => 6 * (i : ℕ) + 1) ++
        m) := by
  have h := isAround_pole (L := HigherLabel P E) (fun i => ((x.wall i).1, x.sign i))
    (fun j => x.region (Fin.ofNat _ (j + 1))) (withModule x (M false))
    (a := if b then 1 else 0) (by cases b <;> decide) hm
  cases b <;> exact (isAround_setLabel _ _).2 h

/-- The walls run from one pole to the other. -/
theorem exists_piece_lineSphere {u w : ℕ} (h : IsWallEdge (lineSphere x M) u w) :
    ∃ l, IsArc (lineSphere x M) {v | ∃ b : Bool, v ∈ [if b then 2 else 0]} l ∧
      [u, w] <:+: l := by
  obtain ⟨a, ha, i, h'⟩ := isWallEdge_suspendedCircle _ _ _ ((isWallEdge_setLabel _ _).1 h)
  have key {a : ℕ} (ha : a < 2) := (isArc_setLabel (label_lineSuspension x M)
    (withModule x (M true))).2 (isArc_pole _ _ _ ha i)
  rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨_, key ha, [], [2 * (1 - a)], rfl⟩
  · have h := key (a := 1 - a) (by omega)
    rw [show 1 - (1 - a) = a by omega] at h
    exact ⟨_, h, [2 * (1 - a)], [], rfl⟩

open Classical in
/-- This sphere with one line in each row and the walls behind the equator. -/
def lineDrawing : EquatorialSphere P E where
  sphere := lineSphere x M
  mem_defectSpheres :=
    ⟨_, rfl, isDefectSphere_setLabel (adj := higherAdjacency P E) (i := 0) (j := 1) rfl
      (label_lineSuspension x M) _ rfl (isDefectSphere_lineSphere (higherAdjacency P E)
        WallLabel.source WallLabel.target (fun _ => rfl) (regions_wall P E x) rfl)⟩
  regions := loopRegions x.region
  mem_regions i := by
    refine Iff.trans ⟨fun h => ?_, fun ⟨s, hs⟩ => ?_⟩
      (exists_congr fun s => (label_lineSphere_iff x M (z := ⟨3, i⟩) (by simp)).symm)
    · obtain ⟨a, -, rfl⟩ := mem_image.1 h
      obtain ⟨j, hj, e⟩ : ∃ j < max x.size 1, x.region (Fin.ofNat _ (j + 1)) = x.region a := by
        rcases Nat.eq_zero_or_pos (a : ℕ) with h₀ | h₀
        · refine ⟨max x.size 1 - 1, by omega, Eq.trans (congrArg x.region (Fin.ext ?_))
            (x.region_last.trans (congrArg x.region (Fin.ext h₀.symm)))⟩
          change (max x.size 1 - 1 + 1) % (x.size + 1) = x.size
          rcases Nat.eq_zero_or_pos x.size with h₁ | h₁
          · simp [h₁]
          · rw [max_eq_left h₁, Nat.sub_add_cancel h₁, Nat.mod_eq_of_lt (by omega)]
        · refine ⟨a - 1, by omega, congrArg x.region (Fin.ext ?_)⟩
          change (a - 1 + 1) % (x.size + 1) = a
          rw [Nat.sub_add_cancel h₀, Nat.mod_eq_of_lt a.isLt]
      refine ⟨{2 * (3 * j + 1) + 1}, (label_vertex _ _ _ (by rw [circleSize]; omega)).trans
        (congrArg some ((circleVertexLabel_region _ _ (by omega)).trans
          (congrArg (fun r => (⟨3, r⟩ : Σ i, HigherLabel P E i)) (Eq.trans ?_ e))))⟩
      rw [show (3 * j + 1) / 3 = j by omega]
    · rcases exists_of_label _ _ _ hs with ⟨-, e⟩ | ⟨_, e⟩ | ⟨j, e⟩
      · exact absurd (congrArg (fun p : Σ i, HigherLabel P E i => (p.1 : ℕ)) e) (by norm_num)
      · exact absurd (congrArg (fun p : Σ i, HigherLabel P E i => (p.1 : ℕ)) e) (by norm_num)
      · obtain rfl := eq_of_heq (Sigma.mk.inj_iff.1 e).2
        exact mem_image_of_mem _ (mem_univ _)
  marks b := [if b then 2 else 0]
  nodup_marks := by decide
  mem_marks v y h := by
    have hv : v = 0 ∨ v = 2 := by
      by_contra hv
      rw [not_or] at hv
      have h := (label_setLabel_of_ne (label_lineSuspension x M) _
        fun e => hv.2 (singleton_injective e)).symm.trans h
      rcases exists_of_label _ _ _ h with ⟨e, -⟩ | ⟨_, e⟩ | ⟨j, e⟩
      · simp only [singleton_inj] at e
        exact hv.elim fun h₀ h₂ => e.elim h₀ h₂
      · exact absurd (congrArg (fun p : Σ i, HigherLabel P E i => (p.1 : ℕ)) e) (by norm_num)
      · exact absurd (congrArg (fun p : Σ i, HigherLabel P E i => (p.1 : ℕ)) e) (by norm_num)
    rcases hv with rfl | rfl
    · rw [show (lineSphere x M).orient {0} = -1 from (lineSphere_pole x M false).2]
      exact List.mem_singleton_self _
    · rw [show (lineSphere x M).orient {2} = 1 from (lineSphere_pole x M true).2]
      exact List.mem_singleton_self _
  exists_mark u w h := exists_mark_of_piece (exists_piece_lineSphere x M h)
  strand b _ := .inl ⟨withModule x (M b), subset_rfl⟩
  tangent _ _ := 2 * (circleSize x.size - 1) + 1
  around _ _ := List.ofFn fun i : Fin x.size => 6 * (i : ℕ) + 1
  isPuncture b := fun i : Fin 1 => by
    obtain rfl := Subsingleton.elim i 0
    have ha : (if b then 1 else 0) < 2 := by cases b <;> decide
    have h₂ (j : Fin x.size) : (lineSphere x M).label {if b then 2 else 0, 6 * (j : ℕ) + 1} =
          some ⟨2, (x.wall j).1⟩ ∧
        (IsInward (lineSphere x M) (if b then 2 else 0) (6 * j + 1) ↔
          x.sign j = if b then 1 else -1) := by
      have h := isInward_pole (L := HigherLabel P E) (fun i => ((x.wall i).1, x.sign i))
        (fun j => x.region (Fin.ofNat _ (j + 1))) (withModule x (M false)) ha j
      cases b <;> exact ⟨(label_lineSphere_iff x M (by simp)).2 h.1, h.2.trans (by
        rcases Int.units_eq_one_or (x.sign j) with h | h <;> simp [h])⟩
    refine ⟨lineSphere_pole x M b, ?_, ?_, forall₂_ofFn h₂⟩
    · have h₃ := three_le_circleSize x.size
      have hN : circleSize x.size = 3 * max x.size 1 := rfl
      have h := label_lineSphere_region x M ha (v := circleSize x.size - 1) (by omega) (by omega)
      cases b <;> exact h
    · have h := isAround_lineSphere x M b (List.nil_sublist _)
      rwa [List.append_nil] at h
  surface := (isRealisable_lineSphere x M).punctured (marks := fun b => [if b then 2 else 0])
    (by decide) (fun b _ => StrandLabel.obj (.inl ⟨withModule x (M b), subset_rfl⟩))
    fun _ _ => 2 * (circleSize x.size - 1) + 1
  isPunctured := Supplements.IsRealisable.isPunctured_punctured ..
  left := 2 * (circleSize x.size - 2) + 1
  right := 2 * (circleSize x.size - 1) + 1
  left_ne_right := by
    have := three_le_circleSize x.size
    omega
  label_ends v hv := by
    have h₃ := three_le_circleSize x.size
    have hN : circleSize x.size = 3 * max x.size 1 := rfl
    have h {v : ℕ} (hv : v < circleSize x.size) (h : v % 3 ≠ 0) :
        ∃ c, (lineSphere x M).label {2 * v + 1} = some ⟨3, c⟩ :=
      ⟨_, (label_lineSphere_iff x M (by simp)).2
        ((label_vertex _ _ _ hv).trans (congrArg some (circleVertexLabel_region _ _ h)))⟩
    rcases List.mem_pair.1 hv with rfl | rfl <;> exact h (by omega) (by omega)
  chain_circle := by
    have h₃ := three_le_circleSize x.size
    have hN : circleSize x.size = 3 * max x.size 1 := rfl
    have h {a v : ℕ} := label_lineSphere_region x M (a := a) (v := v)
    have h₀ := h (a := 0) (v := circleSize x.size - 1) (by omega) (by omega) (by omega)
    have h₁ := h (a := 0) (v := circleSize x.size - 2) (by omega) (by omega) (by omega)
    have h₂ := h (a := 1) (v := circleSize x.size - 1) (by omega) (by omega) (by omega)
    have h₄ := h (a := 1) (v := circleSize x.size - 2) (by omega) (by omega) (by omega)
    refine (Cycle.chain_coe_cons _ _ _).2 ?_
    exact .cons_cons (pair_comm 2 (2 * (circleSize x.size - 2) + 1) ▸ h₄) (.cons_cons h₂
      (.cons_cons (pair_comm 0 (2 * (circleSize x.size - 1) + 1) ▸ h₀) (.cons_cons h₁
        (.singleton _))))
  next _ _ behind := if behind then List.ofFn fun i : Fin x.size => 6 * (i : ℕ) + 1 else []
  next_append _ _ := List.append_nil _
  isAround b := fun i : Fin 1 => by
    obtain rfl := Subsingleton.elim i 0
    exact ⟨2 * (circleSize x.size - 2) + 1, by cases b <;> exact List.infix_rfl,
      isAround_lineSphere x M b (List.Sublist.refl _)⟩

/-- The walls run from one point of a line to the other one. -/
theorem hasArcs_lineDrawing : (lineDrawing x M).HasArcs := fun _ _ => exists_piece_lineSphere x M

/-- The walls at a mark. -/
theorem ends_lineDrawing (b : Bool) (i : Fin 1) : (lineDrawing x M).ends b i true =
    List.ofFn fun j : Fin x.size => (6 * (j : ℕ) + 1, ⟨x.wall j, x.sign j,
      (FurtherNotions.RTDefect.lineMultimodule (withModule x (M b)) subset_rfl).1.2 j⟩) := by
  have h {α β : Type _} {n : ℕ} (f : Fin n → α) (g : Fin n → β) :
      (List.ofFn f).zip (List.ofFn g) = List.ofFn fun i => (f i, g i) :=
    List.ext_getElem (by simp) fun _ _ _ => by simp
  exact h _ _

/-- A piece of wall at the poles passes one wall. -/
theorem eq_of_isArc {l : List ℕ} {v v' : Bool} {i i' : Fin x.size}
    (hl : IsArc (lineSphere x M) {v | ∃ b : Bool, v ∈ [if b then 2 else 0]} l)
    (h₁ : [if v then 2 else 0, 6 * (i : ℕ) + 1] <+: l)
    (h₂ : [if v' then 2 else 0, 6 * (i' : ℕ) + 1] <+: l.reverse) : v ≠ v' ∧ i = i' := by
  refine ⟨fun h => ne_of_ends hl.1 h₁ h₂ (by rw [h]), ?_⟩
  obtain ⟨m, rfl⟩ := h₁
  obtain ⟨m', hm⟩ := h₂
  rcases m with _ | ⟨z, m⟩
  · have : (if v' then 2 else 0) = 6 * (i : ℕ) + 1 := congrArg List.head! hm
    cases v' <;> simp at this
  · have hz : IsWallEdge (lineSphere x M) (6 * i + 1) z := by
      simpa using (List.isChain_cons_cons.1 (List.isChain_cons_cons.1 hl.2.1).2).1
    obtain ⟨a, ha, j, hj⟩ := isWallEdge_suspendedCircle _ _ _ ((isWallEdge_setLabel _ _).1 hz)
    have hz : z = 2 * a := by omega
    have hM : z ∈ {v | ∃ b : Bool, v ∈ [if b then 2 else 0]} := by
      refine ⟨decide (a = 1), ?_⟩
      interval_cases a <;> simp [hz]
    have hn := hl.1
    rcases m with _ | ⟨y, m⟩
    · have : 6 * (i' : ℕ) + 1 = 6 * i + 1 := congrArg (fun l => l.tail.head!) hm
      exact Fin.ext (by omega)
    · exfalso
      rcases (hl.2.2 z (by simp)).1 hM with h | h
      · refine (List.nodup_cons.1 hn).1 ?_
        rw [Option.some.inj h]
        simp
      · exact (List.nodup_cons.1 (List.nodup_cons.1 (List.nodup_cons.1 hn).2).2).1
          (List.mem_of_getLast? (l := y :: m) (by simpa using h))

end FurtherTheory.RTDefect

end
