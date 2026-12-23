/-
Feasibility of right-angled circle patterns with ideal vertices.
-/
import Canon.Lemmas.Geometry.CirclePattern.Boundary
import Canon.Lemmas.Geometry.CirclePattern.Radii

/-!
# Right-angled circle patterns

The combinatorics of a right-angled polyhedron with four-valent ideal vertices is a triangulated
sphere with a set `Z` of diagonals of angle `0` (one at each ideal vertex), all other edges having
angle `π / 2`. Every cycle of three edges with at most one diagonal must bound a triangle and
every cycle of four edges without a diagonal must bound two triangles.

One ideal vertex is sent to infinity: the four faces around it, the set `L`, become lines, and
the triangles without a vertex in `L` are to be realised by discs in the rectangle between them.
The main theorem gives the radii: at every vertex outside `L` the angles of these triangles sum
to `2π` less a right angle for each triangle that reaches `L`.

## Main results

* `CirclePattern.IsRightAngledPattern.pi_mul_twoChi_lt`: the inequality behind feasibility.
* `CirclePattern.IsRightAngledPattern.exists_radius`: the radii.
-/

open Finset Real

noncomputable section

namespace CirclePattern

variable {V : Type*} [DecidableEq V]

/-- The angle `0` on the edges of `Z` and a right angle on the others. -/
def rightAngle (Z : Finset (Sym2 V)) (u v : V) : ℝ := if s(u, v) ∈ Z then 0 else π / 2

/-- The triangles with no vertex in `L`. -/
def finiteTriangles (T : Finset (V × V × V)) (L : Finset V) : Finset (V × V × V) :=
  withNumIn T L 0

/-- The angle sum left at `v` for the finite triangles. -/
def rectangleTarget (T : Finset (V × V × V)) (L : Finset V) (v : V) : ℝ :=
  2 * π - π / 2 * #{t ∈ T \ finiteTriangles T L | v ∈ vertices t}

/-- A right-angled pattern on a triangulated sphere, seen from an ideal vertex with faces `L`. -/
structure IsRightAngledPattern [Fintype V] (T : Finset (V × V × V)) (Z : Finset (Sym2 V))
    (L : Finset V) : Prop extends IsSphereTriangulation T where
  triangle : ∀ a b c : V, a ≠ b → b ≠ c → c ≠ a →
    ({s(a, b), s(b, c), s(c, a)} : Finset _) ⊆ edgeSet T →
    #(({s(a, b), s(b, c), s(c, a)} : Finset _) ∩ Z) ≤ 1 →
    ∃ t ∈ T, vertices t = {a, b, c}
  square : ∀ a b c d : V, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    ({s(a, b), s(b, c), s(c, d), s(d, a)} : Finset _) ⊆ edgeSet T →
    Disjoint ({s(a, b), s(b, c), s(c, d), s(d, a)} : Finset _) Z →
    (∃ t ∈ T, ∃ s ∈ T, vertices t = {a, b, c} ∧ vertices s = {a, c, d}) ∨
      ∃ t ∈ T, ∃ s ∈ T, vertices t = {d, a, b} ∧ vertices s = {d, b, c}
  card_lines : L.card = 4
  card_two_lines : #(withNumIn T L 2) = 4
  card_three_lines : #(withNumIn T L 3) = 2
  notMem_diagonal : ∀ t ∈ T, (∃ v ∈ vertices t, v ∉ L) →
    ∀ e ∈ sides t, (∃ b ∈ L, b ∈ e) → e ∉ Z

/-- The angles are `0` or right. -/
theorem rightAngle_mem_Icc (Z : Finset (Sym2 V)) (u v : V) :
    rightAngle Z u v ∈ Set.Icc 0 (π / 2) := by
  unfold rightAngle
  split_ifs <;> constructor <;> linarith [pi_pos]

variable [Fintype V] {T : Finset (V × V × V)} {Z : Finset (Sym2 V)} {L M : Finset V}

/-- A triangle with one vertex in `M` has one outer side, which decides its limit share. -/
theorem IsSphereTriangulation.exists_outerSides_eq (h : IsSphereTriangulation T) {t : V × V × V}
    (ht : t ∈ withNumIn T M 1) :
    ∃ e, outerSides M t = {e} ∧
      shrinkLimit M (rightAngle Z) t = if e ∈ Z then π else π / 2 := by
  obtain ⟨htT, h1⟩ := mem_filter.1 ht
  obtain ⟨n1, n2, n3⟩ := h.distinct t htT
  have key : ∀ u v : V, π - rightAngle Z u v = if s(u, v) ∈ Z then π else π / 2 := fun u v => by
    simp only [rightAngle]; split_ifs <;> ring
  simp only [numIn, vertices] at h1
  by_cases a : t.1 ∈ M <;> by_cases b : t.2.1 ∈ M <;> by_cases c : t.2.2 ∈ M <;>
    simp only [filter_insert, filter_singleton, a, b, c, ↓reduceIte] at h1 <;>
    simp [n1, n2, n3] at h1
  · refine ⟨s(t.2.1, t.2.2), ?_, by rw [← key]; simp [shrinkLimit, a, b, c]⟩
    ext e
    simp only [outerSides, sides, mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hh⟩ <;> grind
    · rintro rfl
      exact ⟨by simp, fun x hx => by rw [Sym2.mem_iff]; grind⟩
  · refine ⟨s(t.1, t.2.2), ?_, by rw [← key]; simp [shrinkLimit, a, b, c]⟩
    ext e
    simp only [outerSides, sides, mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hh⟩ <;> grind
    · rintro rfl
      exact ⟨by simp, fun x hx => by rw [Sym2.mem_iff]; grind⟩
  · refine ⟨s(t.1, t.2.1), ?_, by rw [← key]; simp [shrinkLimit, a, b, c]⟩
    ext e
    simp only [outerSides, sides, mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hh⟩ <;> grind
    · rintro rfl
      exact ⟨by simp, fun x hx => by rw [Sym2.mem_iff]; grind⟩

/-- The limit share summed over the triangles with one vertex in `M`. -/
def crossShare (T : Finset (V × V × V)) (Z : Finset (Sym2 V)) (M : Finset V) : ℝ :=
  ∑ t ∈ withNumIn T M 1, shrinkLimit M (rightAngle Z) t

/-- The limit shares are `π` for every triangle with two vertices in `M`. -/
theorem IsSphereTriangulation.maxAngle_eq (h : IsSphereTriangulation T) :
    maxAngle T (rightAngle Z) M = π * #{t ∈ T | 2 ≤ numIn M t} + crossShare T Z M := by
  have step : ∀ t ∈ T, shrinkLimit M (rightAngle Z) t =
      π * (if 2 ≤ numIn M t then 1 else 0) +
        if numIn M t = 1 then shrinkLimit M (rightAngle Z) t else 0 := fun t ht => by
    obtain ⟨n1, n2, n3⟩ := h.distinct t ht
    simp only [shrinkLimit, numIn, vertices]
    by_cases a : t.1 ∈ M <;> by_cases b : t.2.1 ∈ M <;> by_cases c : t.2.2 ∈ M <;>
      simp [filter_insert, filter_singleton, a, b, c, n1, n2, n3]
  rw [maxAngle, sum_congr rfl step, sum_add_distrib, ← mul_sum, sum_boole, crossShare, withNumIn,
    sum_filter]

namespace IsRightAngledPattern

variable (h : IsRightAngledPattern T Z L)
include h

/-- The share of a crossing triangle is a right angle, twice that when its outer side is a
diagonal. -/
theorem crossShare_eq (M : Finset V) :
    crossShare T Z M = π / 2 * (#(withNumIn T M 1) +
      #{t ∈ withNumIn T M 1 | ∀ e ∈ outerSides M t, e ∈ Z}) := by
  have step : ∀ t ∈ withNumIn T M 1, shrinkLimit M (rightAngle Z) t =
      π / 2 * (1 + if ∀ e ∈ outerSides M t, e ∈ Z then 1 else 0) := fun t ht => by
    obtain ⟨e, he, hshare⟩ := h.exists_outerSides_eq (Z := Z) ht
    simp only [hshare, he, mem_singleton, forall_eq]
    split_ifs <;> ring
  rw [crossShare, sum_congr rfl step, ← mul_sum, sum_add_distrib, sum_boole, sum_const, nsmul_one]

/-- A boundary square bounds two triangles, and then `M` is the complement of the lines. -/
theorem eq_compl_of_square (hdisj : Disjoint M L)
    (htwo : 2 * Mᶜ.card = 2 + (#(withNumIn T M 0) + 4))
    (hall : ∀ t ∈ withNumIn T M 1, ∀ e ∈ outerSides M t, e ∈ boundary T M) {a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hB : boundary T M = {s(a, b), s(b, c), s(c, d), s(d, a)})
    {t s : V × V × V} (ht : t ∈ T) (hs : s ∈ T) (hvt : vertices t = {a, b, c})
    (hvs : vertices s = {a, c, d}) : M = Lᶜ := by
  have hts : t ≠ s := fun heq => by
    rw [heq, hvs] at hvt
    have : d ∈ ({a, b, c} : Finset V) := hvt ▸ (by simp)
    simp only [mem_insert, mem_singleton] at this
    grind
  have hends : ∀ u v, s(u, v) ∈ boundary T M → u ∉ M ∧ v ∉ M := fun u v he => by
    have hcard : #{t ∈ withNumIn T M 1 | s(u, v) ∈ outerSides M t} = 1 := (mem_filter.1 he).2
    obtain ⟨r, hr⟩ := card_pos.1 (hcard ▸ one_pos)
    have hx := (mem_outerSides.1 (mem_filter.1 hr).2).2
    exact ⟨fun hu => hx u hu (Sym2.mem_mk_left _ _), fun hv => hx v hv (Sym2.mem_mk_right _ _)⟩
  have p := hends a b (by simp [hB])
  have q := hends c d (by simp [hB])
  have hacs : s(a, c) ∈ sides s :=
    mem_sides_of_mem_vertices (by simp [hvs]) (by simp [hvs]) hac
  have hact : s(a, c) ∈ sides t :=
    mem_sides_of_mem_vertices (by simp [hvt]) (by simp [hvt]) hac
  have hF : withNumIn T M 0 = {t, s} := by
    refine h.eq_of_fill ⟨s(a, b), by simp [hB]⟩ hall (by simp [insert_subset_iff, ht, hs]) ?_ ?_ ?_
    · intro r hr
      refine disjoint_left.2 fun v hv => ?_
      rcases mem_insert.1 hr with rfl | hr
      · simp only [hvt, mem_insert, mem_singleton] at hv; grind
      · simp only [mem_singleton.1 hr, hvs, mem_insert, mem_singleton] at hv; grind
    · intro r hr e he
      induction e using Sym2.ind with
      | _ u v =>
        obtain ⟨hu, hv⟩ := mem_vertices_of_mem_sides he
        have hr' : r = t ∨ r = s := by simpa using hr
        by_cases hdiag : s(u, v) = s(a, c)
        · rcases hr' with rfl | rfl
          · exact Or.inr ⟨s, by simp, hts.symm, hdiag ▸ hacs⟩
          · exact Or.inr ⟨t, by simp, hts, hdiag ▸ hact⟩
        · left
          obtain ⟨n1, n2, n3⟩ := h.distinct r (by rcases hr' with rfl | rfl <;> assumption)
          have huv : u ≠ v := fun heq => by
            simp only [sides, mem_insert, mem_singleton, Sym2.eq_iff] at he; grind
          rw [Sym2.eq_iff] at hdiag
          simp only [hB, mem_insert, mem_singleton, Sym2.eq_iff]
          rcases hr' with rfl | rfl
          · simp only [hvt, mem_insert, mem_singleton] at hu hv; grind
          · simp only [hvs, mem_insert, mem_singleton] at hu hv; grind
    · intro e he
      simp only [hB, mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact ⟨t, by simp, mem_sides_of_mem_vertices (by simp [hvt]) (by simp [hvt]) hab⟩
      · exact ⟨t, by simp, mem_sides_of_mem_vertices (by simp [hvt]) (by simp [hvt]) hbc⟩
      · exact ⟨s, by simp, mem_sides_of_mem_vertices (by simp [hvs]) (by simp [hvs]) hcd⟩
      · exact ⟨s, by simp, mem_sides_of_mem_vertices (by simp [hvs]) (by simp [hvs]) had.symm⟩
  rw [hF, card_pair hts] at htwo
  have hLM : L ⊆ Mᶜ := fun x hx => mem_compl.2 fun hxM => disjoint_left.1 hdisj hxM hx
  rw [← compl_compl M, eq_of_subset_of_card_le hLM (by rw [h.card_lines]; omega)]

/-- Feasibility for a connected set. -/
theorem pi_mul_twoChi_lt_of_connected (hM : M.Nonempty) (hdisj : Disjoint M L) (hne : M ≠ Lᶜ)
    (hconn : IsConnectedBy (edgeSet T) M) : π * twoChi T M < crossShare T Z M := by
  have hLM : L ⊆ Mᶜ := fun x hx => mem_compl.2 fun hxM => disjoint_left.1 hdisj hxM hx
  have hL4 : 4 ≤ Mᶜ.card := h.card_lines ▸ card_le_card hLM
  have hcompl := h.twoChi_add_compl M
  have hle := h.twoChi_le_two (M := M) (fun hu => by
    obtain ⟨x, hx⟩ := card_pos.1 (by rw [h.card_lines]; omega : 0 < L.card)
    exact mem_compl.1 (hLM hx) (hu ▸ mem_univ x)) hconn
  rw [h.crossShare_eq]
  set n := #(withNumIn T M 1) with hn
  set z := #{t ∈ withNumIn T M 1 | ∀ e ∈ outerSides M t, e ∈ Z} with hz
  have hchiCompl : twoChi T Mᶜ = 2 * Mᶜ.card - (#(withNumIn T M 0) + n) := by
    simp [twoChi, h.card_filter_two_le_compl, hn]
  obtain ⟨k, hk, hall⟩ := h.card_crossing_eq (M := M) fun _ => True
  simp only [filter_true, implies_true, true_implies] at hk hall
  rw [← hn] at hk
  rcases lt_or_eq_of_le hle with hlt | htwo
  · obtain ⟨j, hj⟩ := h.even_twoChi M
    have hle0 : twoChi T M ≤ 0 := by omega
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · have hneg : twoChi T M ≤ -1 := by
        by_cases h00 : (withNumIn T M 0).Nonempty
        · have := (h.boundary_nonempty hM h00).card_pos
          omega
        · rw [not_nonempty_iff_eq_empty.1 h00, card_empty] at hchiCompl
          omega
      have : (twoChi T M : ℝ) ≤ -1 := by exact_mod_cast hneg
      have : (0 : ℝ) ≤ π / 2 * (n + z) := by positivity
      nlinarith [pi_pos]
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hpos
      have : (twoChi T M : ℝ) ≤ 0 := by exact_mod_cast hle0
      have : (0 : ℝ) ≤ z := z.cast_nonneg
      nlinarith [pi_pos]
  suffices 5 ≤ n + z by
    have : (5 : ℝ) ≤ n + z := by exact_mod_cast this
    rw [htwo]; push_cast; nlinarith [pi_pos]
  by_contra hsmall
  push Not at hsmall
  have hcard : 2 * Mᶜ.card = 2 + (#(withNumIn T M 0) + n) := by omega
  have hB := h.boundary_nonempty hM (card_pos.1 (by omega))
  have hdiag : ∀ e ∈ boundary T M, ¬e.IsDiag := fun e he hd => by
    obtain ⟨t, ht, hte⟩ := mem_biUnion.1 (mem_filter.1 he).1
    obtain ⟨n1, n2, n3⟩ := h.distinct t ht
    simp only [sides, mem_insert, mem_singleton] at hte
    rcases hte with rfl | rfl | rfl <;> simp [n1, n2, n3] at hd
  have hzB : #(boundary T M ∩ Z) ≤ z := by
    obtain ⟨k', hk', -⟩ := h.card_crossing_eq (M := M) fun e => e ∈ Z
    rw [← filter_mem_eq_inter, hz, hk']
    exact Nat.le_add_right _ _
  have hedge : boundary T M ⊆ edgeSet T := filter_subset _ _
  rcases exists_cycle_of_even hB (by omega) hdiag h.even_card_boundary with
    ⟨a, b, c, hab, hbc, hca, hBeq⟩ | ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hBeq⟩
  · have h3 : #(boundary T M) = 3 := by
      rw [hBeq]
      exact card_eq_three.2 ⟨_, _, _, by rw [Ne, Sym2.eq_iff]; grind,
        by rw [Ne, Sym2.eq_iff]; grind, by rw [Ne, Sym2.eq_iff]; grind, rfl⟩
    obtain ⟨t, ht, hvert⟩ := h.triangle a b c hab hbc hca (hBeq ▸ hedge) (by rw [← hBeq]; omega)
    have hF : withNumIn T M 0 = {t} := by
      refine h.eq_of_fill hB (hall.resolve_right (by omega)) (by simpa using ht) ?_ ?_ ?_
      · simp only [mem_singleton, forall_eq]
        refine disjoint_left.2 fun v hv hvM => ?_
        obtain ⟨e, he, hve⟩ : ∃ e ∈ boundary T M, v ∈ e := by
          simp only [hvert, mem_insert, mem_singleton] at hv
          rcases hv with rfl | rfl | rfl <;>
            [refine ⟨s(v, b), ?_, ?_⟩; refine ⟨s(a, v), ?_, ?_⟩; refine ⟨s(b, v), ?_, ?_⟩] <;>
            simp [hBeq]
        have hcard' : #{t ∈ withNumIn T M 1 | e ∈ outerSides M t} = 1 := (mem_filter.1 he).2
        obtain ⟨r, hr⟩ := card_pos.1 (hcard' ▸ one_pos)
        exact (mem_outerSides.1 (mem_filter.1 hr).2).2 v hvM hve
      · simp only [mem_singleton, forall_eq]
        intro e he
        left
        induction e using Sym2.ind with
        | _ u v =>
          obtain ⟨hu, hv⟩ := mem_vertices_of_mem_sides he
          obtain ⟨n1, n2, n3⟩ := h.distinct t ht
          have huv : u ≠ v := fun heq => by
            simp only [sides, mem_insert, mem_singleton, Sym2.eq_iff] at he; grind
          simp only [hvert, mem_insert, mem_singleton] at hu hv
          simp only [hBeq, mem_insert, mem_singleton, Sym2.eq_iff]
          grind
      · intro e he
        simp only [hBeq, mem_insert, mem_singleton] at he
        refine ⟨t, mem_singleton_self t, ?_⟩
        rcases he with rfl | rfl | rfl <;>
          refine mem_sides_of_mem_vertices ?_ ?_ (by assumption) <;> simp [hvert]
    rw [hF, card_singleton] at hcard
    omega
  · have h4 : #(boundary T M) = 4 := by
      rw [hBeq]
      repeat rw [card_insert_of_notMem (by
        simp only [mem_insert, mem_singleton, Sym2.eq_iff]; grind)]
      simp
    have hall' := hall.resolve_right (by omega)
    have hcard' : 2 * Mᶜ.card = 2 + (#(withNumIn T M 0) + 4) := by omega
    have hZ : Disjoint ({s(a, b), s(b, c), s(c, d), s(d, a)} : Finset _) Z := by
      rw [← hBeq, disjoint_iff_inter_eq_empty, ← card_eq_zero]; omega
    rcases h.square a b c d hab hac had hbc hbd hcd (hBeq ▸ hedge) hZ with
      ⟨t, ht, s, hs, hvt, hvs⟩ | ⟨t, ht, s, hs, hvt, hvs⟩
    · exact hne (h.eq_compl_of_square hdisj hcard' hall' hab hac had hbc hbd hcd hBeq ht hs hvt hvs)
    · refine hne (h.eq_compl_of_square hdisj hcard' hall' had.symm hbd.symm hcd.symm hab hac hbc
        ?_ ht hs hvt hvs)
      rw [hBeq]; ext e; simp only [mem_insert, mem_singleton]; tauto

/-- Feasibility: away from the lines, and short of all of their complement, the limit shares
exceed the Euler characteristic. -/
theorem pi_mul_twoChi_lt (hM : M.Nonempty) (hdisj : Disjoint M L) (hne : M ≠ Lᶜ) :
    π * twoChi T M < crossShare T Z M := by
  induction M using Finset.strongInduction with
  | H M ih =>
  by_cases hconn : IsConnectedBy (edgeSet T) M
  · exact h.pi_mul_twoChi_lt_of_connected hM hdisj hne hconn
  simp only [IsConnectedBy, not_forall] at hconn
  obtain ⟨C, hCM, hC, hclosed, hCne⟩ := hconn
  have hD : (M \ C).Nonempty := sdiff_nonempty.2 fun hs => hCne (Subset.antisymm hCM hs)
  have hLc : M ⊆ Lᶜ := fun x hx => mem_compl.2 (disjoint_left.1 hdisj hx)
  have hCss : C ⊂ M := hCM.ssubset_of_ne hCne
  have hDss : M \ C ⊂ M := sdiff_ssubset hCM hC
  have h1 := ih C hCss hC (hdisj.mono_left hCM) (hCss.trans_subset hLc).ne
  have h2 := ih _ hDss hD (hdisj.mono_left sdiff_subset) (hDss.trans_subset hLc).ne
  have hone : ∀ t ∈ T, (∀ v ∈ vertices t, v ∉ C) ∨ ∀ v ∈ vertices t, v ∉ M \ C := by
    intro t ht
    by_contra hno
    push Not at hno
    obtain ⟨⟨u, hu, huC⟩, v, hv, hvD⟩ := hno
    obtain ⟨hvM, hvC⟩ := mem_sdiff.1 hvD
    exact hvC (hclosed u huC v hvM (mem_biUnion.2 ⟨t, ht,
      mem_sides_of_mem_vertices hu hv (ne_of_mem_of_not_mem huC hvC)⟩))
  have hsplit : ∀ t ∈ T, (numIn (M \ C) t = 0 ∧ numIn M t = numIn C t ∧
      shrinkLimit M (rightAngle Z) t = shrinkLimit C (rightAngle Z) t) ∨
      (numIn C t = 0 ∧ numIn M t = numIn (M \ C) t ∧
      shrinkLimit M (rightAngle Z) t = shrinkLimit (M \ C) (rightAngle Z) t) := by
    intro t ht
    rcases hone t ht with h' | h'
    · refine Or.inr ⟨card_eq_zero.2 (filter_eq_empty_iff.2 fun v hv => h' v hv), ?_, ?_⟩
      · exact congrArg card (filter_congr fun v hv => by grind)
      · have : ∀ v ∈ vertices t, (v ∈ M ↔ v ∈ M \ C) := fun v hv => by grind
        simp only [vertices, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq] at this
        simp only [shrinkLimit, this]
    · refine Or.inl ⟨card_eq_zero.2 (filter_eq_empty_iff.2 fun v hv => h' v hv), ?_, ?_⟩
      · exact congrArg card (filter_congr fun v hv => by grind)
      · have : ∀ v ∈ vertices t, (v ∈ M ↔ v ∈ C) := fun v hv => by grind
        simp only [vertices, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq] at this
        simp only [shrinkLimit, this]
  have hchi : twoChi T M = twoChi T C + twoChi T (M \ C) := by
    have hcardM := card_sdiff_add_card_eq_card hCM
    have : #{t ∈ T | 2 ≤ numIn M t} =
        #{t ∈ T | 2 ≤ numIn C t} + #{t ∈ T | 2 ≤ numIn (M \ C) t} := by
      simp only [card_filter, ← sum_add_distrib]
      refine sum_congr rfl fun t ht => ?_
      rcases hsplit t ht with ⟨p, q, -⟩ | ⟨p, q, -⟩ <;> simp [p, q]
    simp only [twoChi, this]
    omega
  have hcross : crossShare T Z M = crossShare T Z C + crossShare T Z (M \ C) := by
    simp only [crossShare, withNumIn, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun t ht => ?_
    rcases hsplit t ht with ⟨p, q, r⟩ | ⟨p, q, r⟩ <;> simp [p, q, r]
  rw [hchi, hcross]
  push_cast
  linarith

/-- Over all triangles the limit shares are those of the finite triangles and right angles at the
lines. -/
theorem maxAngle_sub_eq (hdisj : Disjoint M L) :
    maxAngle (finiteTriangles T L) (rightAngle Z) M - ∑ v ∈ M, rectangleTarget T L v =
      crossShare T Z M - π * twoChi T M := by
  have hline : ∀ t ∈ T \ finiteTriangles T L,
      shrinkLimit M (rightAngle Z) t = π / 2 * numIn M t := by
    intro t ht
    obtain ⟨htT, hnf⟩ := mem_sdiff.1 ht
    have hL : numIn L t ≠ 0 := fun h0 => hnf (mem_filter.2 ⟨htT, h0⟩)
    obtain ⟨n1, n2, n3⟩ := h.distinct t htT
    obtain ⟨b, hb⟩ := card_pos.1 (Nat.pos_of_ne_zero hL)
    obtain ⟨hbt, hbL⟩ := mem_filter.1 hb
    have hbM : b ∉ M := fun hbM => disjoint_left.1 hdisj hbM hbL
    have hright : ∀ v ∈ vertices t, v ∈ M → ∀ w ∈ vertices t, w ≠ b →
        rightAngle Z b w = π / 2 ∧ rightAngle Z w b = π / 2 := by
      intro v hv hvM w hw hwb
      have : s(b, w) ∉ Z := h.notMem_diagonal t htT ⟨v, hv, disjoint_left.1 hdisj hvM⟩ _
        (mem_sides_of_mem_vertices hbt hw hwb.symm) ⟨b, hbL, Sym2.mem_mk_left _ _⟩
      exact ⟨if_neg this, if_neg (by rwa [Sym2.eq_swap])⟩
    simp only [vertices, mem_insert, mem_singleton] at hbt hright
    simp only [shrinkLimit, numIn, vertices]
    by_cases a : t.1 ∈ M <;> by_cases c : t.2.1 ∈ M <;> by_cases d : t.2.2 ∈ M <;>
      simp [filter_insert, filter_singleton, a, c, d, n1, n2, n3] <;> grind
  have hpart := h.maxAngle_eq (Z := Z) (M := M)
  rw [maxAngle, ← sum_sdiff (show finiteTriangles T L ⊆ T from filter_subset _ _),
    sum_congr rfl hline, ← mul_sum] at hpart
  have hinc : ∑ v ∈ M, rectangleTarget T L v =
      2 * π * M.card - π / 2 * ∑ t ∈ T \ finiteTriangles T L, (numIn M t : ℝ) := by
    simp only [rectangleTarget, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
    rw [← Nat.cast_sum, ← Nat.cast_sum]
    simp only [card_filter, numIn]
    rw [sum_comm, mul_comm (2 * π)]
    congr 3
    refine sum_congr rfl fun t _ => ?_
    rw [← card_filter, ← card_filter, filter_mem_eq_inter, filter_mem_eq_inter, inter_comm]
  rw [maxAngle, hinc, twoChi]
  push_cast
  linarith

/-- The finite triangles carry exactly the targets. -/
theorem sum_rectangleTarget :
    ∑ v ∈ Lᶜ, rectangleTarget T L v = π * #(finiteTriangles T L) := by
  have hmax : maxAngle (finiteTriangles T L) (rightAngle Z) Lᶜ =
      π * #(finiteTriangles T L) := by
    have : ∀ t ∈ finiteTriangles T L, shrinkLimit Lᶜ (rightAngle Z) t = π := fun t ht => by
      have h0 := (mem_filter.1 ht).2
      simp only [numIn, card_eq_zero, filter_eq_empty_iff, vertices, mem_insert,
        mem_singleton, forall_eq_or_imp, forall_eq] at h0
      simp [shrinkLimit, h0]
    rw [maxAngle, sum_congr rfl this, sum_const, nsmul_eq_mul, mul_comm]
  have hzero := h.maxAngle_sub_eq (M := Lᶜ) disjoint_compl_left
  have hcount : ∀ t ∈ T, numIn Lᶜ t = 1 ↔ numIn L t = 2 := fun t ht => by
    have := h.numIn_add_compl (M := L) ht; omega
  have hcross : crossShare T Z Lᶜ = 2 * π := by
    have hC : withNumIn T Lᶜ 1 = withNumIn T L 2 := filter_congr hcount
    have : ∀ t ∈ withNumIn T Lᶜ 1, shrinkLimit Lᶜ (rightAngle Z) t = π / 2 := by
      intro t ht
      obtain ⟨e, he, heq⟩ := h.exists_outerSides_eq (Z := Z) ht
      rw [heq, if_neg]
      obtain ⟨hes, hel⟩ := mem_outerSides.1 (he ▸ mem_singleton_self e : e ∈ outerSides Lᶜ t)
      obtain ⟨htT, h1⟩ := mem_filter.1 ht
      obtain ⟨v, hv⟩ := card_pos.1 (by rw [← numIn, h1]; omega :
        0 < #{v ∈ vertices t | v ∈ Lᶜ})
      obtain ⟨hvt, hvL⟩ := mem_filter.1 hv
      refine h.notMem_diagonal t htT ⟨v, hvt, mem_compl.1 hvL⟩ e hes ?_
      induction e using Sym2.ind with
      | _ a b => exact ⟨a, by simpa using fun hc => hel a hc (Sym2.mem_mk_left _ _),
          Sym2.mem_mk_left _ _⟩
    rw [crossShare, sum_congr rfl this, sum_const, hC, h.card_two_lines]
    simp; ring
  have hchi : twoChi T Lᶜ = 2 := by
    have := h.twoChi_add_compl L
    simp only [twoChi, h.card_filter_two_le (M := L), h.card_two_lines, h.card_three_lines, h.card_lines] at this ⊢
    omega
  rw [hcross, hchi, hmax] at hzero
  push_cast at hzero
  linarith

/-- With one radius prescribed the targets are feasible. -/
theorem isFeasible {v₀ : V} (hv₀ : v₀ ∉ L) :
    IsFeasible (finiteTriangles T L) (rightAngle Z) (insert v₀ L) (rectangleTarget T L) := by
  intro M hM hB
  obtain ⟨hv₀M, hdisj⟩ : v₀ ∉ M ∧ Disjoint M L := by
    rw [disjoint_insert_right] at hB; exact hB
  have hne : M ≠ Lᶜ := fun heq => hv₀M (heq ▸ mem_compl.2 hv₀)
  have hupper := h.pi_mul_twoChi_lt hM hdisj hne
  have hdiff := h.maxAngle_sub_eq hdisj
  refine ⟨?_, by linarith⟩
  have hsub : M ⊆ Lᶜ := fun x hx => mem_compl.2 (disjoint_left.1 hdisj hx)
  have hN : (Lᶜ \ M).Nonempty := ⟨v₀, mem_sdiff.2 ⟨mem_compl.2 hv₀, hv₀M⟩⟩
  have hNL : Disjoint (Lᶜ \ M) L := disjoint_compl_left.mono_left sdiff_subset
  have hNne : Lᶜ \ M ≠ Lᶜ := (sdiff_ssubset hsub hM).ne
  have hlower := h.pi_mul_twoChi_lt hN hNL hNne
  have hdiffN := h.maxAngle_sub_eq hNL
  have hsum := sum_sdiff (f := rectangleTarget T L) hsub
  rw [h.sum_rectangleTarget] at hsum
  have hmax : maxAngle (finiteTriangles T L) (rightAngle Z) Mᶜ =
      maxAngle (finiteTriangles T L) (rightAngle Z) (Lᶜ \ M) := by
    refine sum_congr rfl fun t ht => ?_
    have h0 := (mem_filter.1 ht).2
    simp only [numIn, card_eq_zero, filter_eq_empty_iff, vertices, mem_insert, mem_singleton,
      forall_eq_or_imp, forall_eq] at h0
    simp [shrinkLimit, h0]
  rw [minAngle, hmax]
  linarith

/-- **Radii of a right-angled pattern.** The finite faces have discs whose angles fill the
targets at every vertex. -/
theorem exists_radius :
    ∃ r : V → ℝ, (∀ v, 0 < r v) ∧
      ∀ v ∉ L, angleTotal (finiteTriangles T L) (rightAngle Z) r {v} = rectangleTarget T L v := by
  by_cases hfin : ∃ v, v ∉ L
  swap
  · push Not at hfin
    exact ⟨fun _ => 1, fun _ => one_pos, fun v hv => absurd (hfin v) hv⟩
  obtain ⟨v₀, hv₀⟩ := hfin
  obtain ⟨r, hr, -, hrest⟩ := CirclePattern.exists_radius (b := fun _ => 1)
    (rightAngle_mem_Icc Z) (fun _ _ => one_pos) (h.isFeasible hv₀)
  refine ⟨r, hr, fun v hv => ?_⟩
  rcases eq_or_ne v v₀ with rfl | hne
  swap; · exact hrest v (by simp [hne, hv])
  have hall : angleTotal (finiteTriangles T L) (rightAngle Z) r Lᶜ =
      π * #(finiteTriangles T L) := by
    rw [angleTotal_compl (rightAngle_mem_Icc Z) hr, compl_compl, sub_eq_self]
    refine sum_eq_zero fun t ht => ?_
    have h0 := (mem_filter.1 ht).2
    simp only [numIn, card_eq_zero, filter_eq_empty_iff, vertices, mem_insert, mem_singleton,
      forall_eq_or_imp, forall_eq] at h0
    simp [share, h0]
  rw [← sum_angleTotal_singleton, ← h.sum_rectangleTarget,
    ← add_sum_erase _ _ (mem_compl.2 hv), ← add_sum_erase _ _ (mem_compl.2 hv),
    sum_congr rfl fun w hw => hrest w (by
      simp only [mem_erase, mem_compl] at hw; simp [hw.1, hw.2])] at hall
  linarith

end IsRightAngledPattern

end CirclePattern
