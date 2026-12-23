/-
Piecewise linear paths that run once around the components of a polygonal link.
-/
import Canon.Lemmas.Knot.Polygon.Breaks
import Canon.Lemmas.Knot.PLPath
import Canon.Lemmas.PLAlexander.Move

/-!
# Paths around a polygonal link

A polygonal link `P` is given by the cyclic lists of its vertices.  A family `q` of closed
piecewise linear paths with break points `B i` *realises* `P` (`Knot.Realises P B γ q`) if the
edges of each path, between consecutive break points, are exactly the edges of the corresponding
component of `P`, and the path passes each vertex once in a period.  No numbering of the break
points is used.

* `Knot.Realises.injective`: a realisation of an embedded polygonal link is an injective family.
* `Knot.Realises.embedded`: conversely, a polygonal link with an injective realisation is
  embedded.
* `Knot.Realises.iUnion_range`: the paths of a realisation sweep out the point set of `P`.
* `Knot.Realises.exists_pos_angular`: if all edges of `P` run counterclockwise about the vertical
  axis, every family of curves near a realisation of `P` has positive angular velocity.
-/

open scoped InnerProductSpace

open PolyLink

namespace Knot

variable {n : ℕ}

/-- `Realises P B γ q` says that the family `q` of closed piecewise linear paths of period `2π`,
with break points `B i` at least `γ` apart, runs once around each component of the polygonal link
`P`: every edge of the component `i` is the piece of `q i` between two consecutive break points,
every such piece is an edge of the component `i`, and `q i` takes the same value at two break
points only if they differ by a multiple of the period. -/
structure Realises (P : PolyLink n) (B : Fin n → Set ℝ) (γ : ℝ) (q : Fin n → ℝ → R3) : Prop where
  /-- The gap is less than half the period. -/
  lt_pi : γ < Real.pi
  /-- The break points of each path form a periodic discrete set. -/
  breaks : ∀ i, IsBreakSet (B i) γ
  /-- Each path is piecewise linear with the given break points. -/
  pl : ∀ i, IsPLPath (B i) γ (q i)
  /-- Each path is closed. -/
  periodic : ∀ i, Function.Periodic (q i) (2 * Real.pi)
  /-- Every edge of a component is run through between two consecutive break points. -/
  edge_mem : ∀ i, ∀ e ∈ edgeList (P i), ∃ a b, IsGap (B i) a b ∧ q i a = e.1 ∧ q i b = e.2
  /-- Between two consecutive break points the path runs through an edge of the component. -/
  mem_edge : ∀ i a b, IsGap (B i) a b → (q i a, q i b) ∈ edgeList (P i)
  /-- A vertex is passed once in a period. -/
  inj_breaks : ∀ i a b, a ∈ B i → b ∈ B i → q i a = q i b → ∃ k : ℤ, a - b = k * (2 * Real.pi)

/-- If a point `x = A + c • (B - A)` of the half-open segment from `A` towards `B ≠ A`, with
`c < 1`, is one of the end points, then `c = 0`. -/
theorem eq_zero_of_mem_endpoints {E : Type*} [AddCommGroup E] [Module ℝ E] {A B x : E} {c : ℝ}
    (hx : x = A + c • (B - A)) (hc : c < 1) (hAB : A ≠ B) (h : x = A ∨ x = B) : c = 0 := by
  have hBA : B - A ≠ 0 := sub_ne_zero.2 hAB.symm
  rcases h with h | h
  · rw [h] at hx
    have h0 : c • (B - A) = 0 := by
      have := hx.symm
      rwa [add_eq_left] at this
    rcases smul_eq_zero.1 h0 with h1 | h1
    · exact h1
    · exact absurd h1 hBA
  · rw [h] at hx
    have h0 : (1 - c) • (B - A) = 0 := by
      rw [sub_smul, one_smul, sub_eq_zero, sub_eq_iff_eq_add, add_comm]
      exact hx
    rcases smul_eq_zero.1 h0 with h1 | h1
    · linarith
    · exact absurd h1 hBA

/-- A positive function on the members of a list has a positive lower bound. -/
theorem exists_pos_forall_le_of_list {α : Type*} (l : List α) (f : α → ℝ)
    (hf : ∀ x ∈ l, 0 < f x) : ∃ μ, 0 < μ ∧ ∀ x ∈ l, μ ≤ f x := by
  induction l with
  | nil => exact ⟨1, one_pos, fun x hx => absurd hx List.not_mem_nil⟩
  | cons a l ih =>
    obtain ⟨μ, hμ, H⟩ := ih fun x hx => hf x (List.mem_cons_of_mem _ hx)
    refine ⟨min μ (f a), lt_min hμ (hf a List.mem_cons_self), fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (H x hx)

/-- A function on the members of a list is bounded above. -/
theorem exists_forall_le_of_list {α : Type*} (l : List α) (f : α → ℝ) :
    ∃ C, ∀ x ∈ l, f x ≤ C := by
  induction l with
  | nil => exact ⟨0, fun x hx => absurd hx List.not_mem_nil⟩
  | cons a l ih =>
    obtain ⟨C, H⟩ := ih
    refine ⟨max C (f a), fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact le_max_right _ _
    · exact (H x hx).trans (le_max_left _ _)

namespace Realises

variable {P : PolyLink n} {B : Fin n → Set ℝ} {γ : ℝ} {q : Fin n → ℝ → R3}

/-- The gap of a realisation is positive. -/
theorem pos (h : Realises P B γ q) (i : Fin n) : 0 < γ := (h.breaks i).pos

/-- A path of a realisation between two consecutive break points. -/
theorem apply_of_gap (h : Realises P B γ q) {i : Fin n} {a b : ℝ} (hg : IsGap (B i) a b) {s : ℝ}
    (has : a ≤ s) (hsb : s ≤ b) :
    q i s = q i a + ((s - a) / (b - a)) • (q i b - q i a) :=
  (h.pl i).2 a b hg.2.2.1 hg.2.2.2 s ⟨has, hsb⟩

/-- A path of a realisation is continuous. -/
theorem continuous (h : Realises P B γ q) (i : Fin n) : Continuous (q i) :=
  (h.pl i).continuous (h.pos i)

/-- The value at a break point is a vertex of the component. -/
theorem apply_mem (h : Realises P B γ q) {i : Fin n} {a : ℝ} (ha : a ∈ B i) : q i a ∈ P i := by
  obtain ⟨b, hb, hab, hmin⟩ := (h.breaks i).exists_next a
  have hg : IsGap (B i) a b := by
    refine ⟨ha, hb, hab, ?_⟩
    ext y
    simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false, not_and]
    intro hy hyB
    linarith [hmin y hyB hy.1, hy.2]
  exact fst_mem_of_mem_edgeList (h.mem_edge i a b hg)

/-- **A realisation of an embedded polygonal link is injective**: two parameters have the same
image only if they are the same point of the same circle. -/
theorem injective (h : Realises P B γ q) (hP : P.Embedded) :
    ∀ i j s t, q i s = q j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  intro i j s t heq
  have hπ := Real.two_pi_pos
  obtain ⟨a₁, b₁, hg₁, ha₁, hb₁⟩ := (h.breaks i).exists_gap s
  obtain ⟨a₂, b₂, hg₂, ha₂, hb₂⟩ := (h.breaks j).exists_gap t
  have hs := h.apply_of_gap hg₁ ha₁ hb₁.le
  have ht := h.apply_of_gap hg₂ ha₂ hb₂.le
  have hd₁ : 0 < b₁ - a₁ := sub_pos.2 hg₁.2.2.1
  have hd₂ : 0 < b₂ - a₂ := sub_pos.2 hg₂.2.2.1
  have hc₁0 : 0 ≤ (s - a₁) / (b₁ - a₁) := div_nonneg (by linarith) hd₁.le
  have hc₁1 : (s - a₁) / (b₁ - a₁) < 1 := by
    rw [div_lt_one hd₁]
    linarith
  have hc₂0 : 0 ≤ (t - a₂) / (b₂ - a₂) := div_nonneg (by linarith) hd₂.le
  have hc₂1 : (t - a₂) / (b₂ - a₂) < 1 := by
    rw [div_lt_one hd₂]
    linarith
  have he₁ := h.mem_edge i a₁ b₁ hg₁
  have he₂ := h.mem_edge j a₂ b₂ hg₂
  have hne₁ : q i a₁ ≠ q i b₁ := hP.fst_ne_snd (e := (q i a₁, q i b₁)) ⟨i, he₁⟩
  have hne₂ : q j a₂ ≠ q j b₂ := hP.fst_ne_snd (e := (q j a₂, q j b₂)) ⟨j, he₂⟩
  by_cases hee : (q i a₁, q i b₁) = (q j a₂, q j b₂)
  · -- the two parameters lie on the same edge
    have hA : q i a₁ = q j a₂ := (Prod.mk.inj hee).1
    have hB : q i b₁ = q j b₂ := (Prod.mk.inj hee).2
    have hij : i = j := by
      by_contra hij
      exact hP.disjoint i j hij _ (fst_mem_of_mem_edgeList he₁)
        (by rw [hA]; exact fst_mem_of_mem_edgeList (e := (q j a₂, q j b₂)) he₂)
    subst hij
    obtain ⟨k, hk⟩ := h.inj_breaks i a₁ a₂ hg₁.1 hg₂.1 hA
    obtain ⟨k', hk'⟩ := h.inj_breaks i b₁ b₂ hg₁.2.1 hg₂.2.1 hB
    have h1 := hg₁.le_two_pi (h.breaks i)
    have h2 := hg₂.le_two_pi (h.breaks i)
    have hkk : k' = k := by
      have e : (b₁ - a₁) - (b₂ - a₂) = ((k' : ℝ) - k) * (2 * Real.pi) := by linarith
      have hlt : ((k' : ℝ) - k) * (2 * Real.pi) < 2 * Real.pi := by
        rw [← e]
        linarith
      have hgt : -(2 * Real.pi) < ((k' : ℝ) - k) * (2 * Real.pi) := by
        rw [← e]
        linarith
      have h3 : (k' : ℝ) - k < 1 := by
        by_contra hcon
        push Not at hcon
        nlinarith
      have h4 : -1 < (k' : ℝ) - k := by
        by_contra hcon
        push Not at hcon
        nlinarith
      have h5 : k' - k < 1 := by exact_mod_cast h3
      have h6 : -1 < k' - k := by exact_mod_cast h4
      omega
    subst hkk
    have hd : b₁ - a₁ = b₂ - a₂ := by linarith
    have hcc : (s - a₁) / (b₁ - a₁) = (t - a₂) / (b₂ - a₂) := by
      have h0 : ((s - a₁) / (b₁ - a₁) - (t - a₂) / (b₂ - a₂)) • (q i b₁ - q i a₁) = 0 := by
        have h5 := heq
        rw [hs, ht, ← hA, ← hB] at h5
        rw [sub_smul, sub_eq_zero]
        exact add_left_cancel h5
      rcases smul_eq_zero.1 h0 with h1 | h1
      · linarith
      · exact absurd (sub_eq_zero.1 h1).symm hne₁
    refine ⟨rfl, k', ?_⟩
    rw [hd, div_left_inj' hd₂.ne'] at hcc
    linarith
  · -- the two parameters lie on different edges: the common point is a vertex
    have hx₁ : q i s ∈ segment ℝ (q i a₁) (q i b₁) :=
      mem_segment_iff.2 ⟨_, hc₁0, hc₁1.le, hs⟩
    have hx₂ : q i s ∈ segment ℝ (q j a₂) (q j b₂) := by
      rw [heq]
      exact mem_segment_iff.2 ⟨_, hc₂0, hc₂1.le, ht⟩
    obtain ⟨h1, h2⟩ := hP.inter _ ⟨i, he₁⟩ _ ⟨j, he₂⟩ hee (q i s) hx₁ hx₂
    have hz₁ := eq_zero_of_mem_endpoints hs hc₁1 hne₁ h1
    have hz₂ := eq_zero_of_mem_endpoints ht hc₂1 hne₂ (heq ▸ h2)
    have hsa : s = a₁ := by
      rcases div_eq_zero_iff.1 hz₁ with h3 | h3
      · linarith
      · exact absurd h3 hd₁.ne'
    have hta : t = a₂ := by
      rcases div_eq_zero_iff.1 hz₂ with h3 | h3
      · linarith
      · exact absurd h3 hd₂.ne'
    subst hsa hta
    have hij : i = j := by
      by_contra hij
      exact hP.disjoint i j hij _ (fst_mem_of_mem_edgeList he₁)
        (by rw [heq]; exact fst_mem_of_mem_edgeList (e := (q j t, q j b₂)) he₂)
    subst hij
    exact ⟨rfl, h.inj_breaks i s t hg₁.1 hg₂.1 heq⟩

/-- **A polygonal link with an injective realisation is embedded**, provided its components have
at least three vertices and no repeated vertex. -/
theorem embedded (h : Realises P B γ q)
    (hinj : ∀ i j s t, q i s = q j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (h3 : ∀ i, 3 ≤ (P i).length) (hnd : ∀ i, (P i).Nodup) : P.Embedded := by
  refine ⟨h3, hnd, fun i j hij v hvi hvj => ?_, ?_⟩
  · obtain ⟨w, hw⟩ := exists_mem_edgeList_of_mem hvi
    obtain ⟨w', hw'⟩ := exists_mem_edgeList_of_mem hvj
    obtain ⟨a, b, _, ha, _⟩ := h.edge_mem i _ hw
    obtain ⟨a', b', _, ha', _⟩ := h.edge_mem j _ hw'
    exact hij (hinj i j a a' (ha.trans ha'.symm)).1
  · rintro e ⟨i, he⟩ e' ⟨j, he'⟩ hee' x hx hx'
    obtain ⟨a, b, hg, ha, hb⟩ := h.edge_mem i _ he
    obtain ⟨c, d, hg', hc, hd⟩ := h.edge_mem j _ he'
    obtain ⟨u, hu0, hu1, hxu⟩ := mem_segment_iff.1 hx
    obtain ⟨u', hu'0, hu'1, hxu'⟩ := mem_segment_iff.1 hx'
    have hba : 0 < b - a := sub_pos.2 hg.2.2.1
    have hdc : 0 < d - c := sub_pos.2 hg'.2.2.1
    -- the point `x` as a value of the two paths
    have hs : q i (a + u * (b - a)) = x := by
      rw [h.apply_of_gap hg (by nlinarith) (by nlinarith), ha, hb, hxu]
      congr 2
      field_simp
      ring
    have hs' : q j (c + u' * (d - c)) = x := by
      rw [h.apply_of_gap hg' (by nlinarith) (by nlinarith), hc, hd, hxu']
      congr 2
      field_simp
      ring
    obtain ⟨hij, k, hk⟩ := hinj i j _ _ (hs.trans hs'.symm)
    subst hij
    have hg'' := hg'.shift (h.breaks i) k
    have hmem : a + u * (b - a) ∈ Set.Icc (c + k * (2 * Real.pi)) (d + k * (2 * Real.pi)) := by
      constructor <;> nlinarith
    have hper : ∀ y, q i (y + k * (2 * Real.pi)) = q i y := fun y => (h.periodic i).int_mul k y
    rcases hg.eq_or_eq hg'' ⟨by nlinarith, by nlinarith⟩ hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exfalso
      apply hee'
      refine Prod.ext ?_ ?_
      · rw [← ha, ← hc, h1, hper]
      · rw [← hb, ← hd, h2, hper]
    · refine ⟨Or.inr ?_, Or.inl ?_⟩
      · rw [← hs, h1, hb]
      · rw [← hs, h2, hper, hc]
    · refine ⟨Or.inl ?_, Or.inr ?_⟩
      · rw [← hs, h1, ha]
      · rw [← hs, h2, hper, hd]

/-- **The paths of a realisation of a polygonal link sweep out its point set.** -/
theorem iUnion_range (h : Realises P B γ q) : (⋃ i, Set.range (q i)) = P.carrier := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, s, rfl⟩ := Set.mem_iUnion.1 hx
    obtain ⟨a, b, hg, ha, hb⟩ := (h.breaks i).exists_gap s
    have hd : 0 < b - a := sub_pos.2 hg.2.2.1
    refine ⟨(q i a, q i b), ⟨i, h.mem_edge i a b hg⟩, ?_⟩
    rw [h.apply_of_gap hg ha hb.le, segment_eq_image']
    exact ⟨(s - a) / (b - a), ⟨div_nonneg (sub_nonneg.2 ha) hd.le,
      (div_le_one hd).2 (by linarith)⟩, rfl⟩
  · rintro ⟨e, ⟨i, he⟩, hx⟩
    obtain ⟨a, b, hg, hqa, hqb⟩ := h.edge_mem i e he
    have hd : 0 < b - a := sub_pos.2 hg.2.2.1
    rw [segment_eq_image'] at hx
    obtain ⟨τ, ⟨hτ0, hτ1⟩, rfl⟩ := hx
    refine Set.mem_iUnion.2 ⟨i, a + τ * (b - a), ?_⟩
    have h1 := h.apply_of_gap hg (s := a + τ * (b - a)) (by nlinarith) (by nlinarith)
    have h2 : (a + τ * (b - a) - a) / (b - a) = τ := by
      field_simp
      ring
    rw [h1, h2, hqa, hqb]

/-- The planar cross product of two points of the line through `A` and `A + D`. -/
theorem cross2_add_smul (A D : R3) (x y : ℝ) :
    (A + x • D) 0 * (A + y • D) 1 - (A + x • D) 1 * (A + y • D) 0 =
      (y - x) * (A 0 * D 1 - A 1 * D 0) := by
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Between two consecutive break points, the planar cross product of two values of a path of a
realisation is the cross product of the edge, scaled. -/
theorem cross2_of_gap (h : Realises P B γ q) {i : Fin n} {a₀ b₀ : ℝ} (hg : IsGap (B i) a₀ b₀)
    {a b : ℝ} (ha₀ : a₀ ≤ a) (hab : a ≤ b) (hb₀ : b ≤ b₀) :
    (q i a) 0 * (q i b) 1 - (q i a) 1 * (q i b) 0 =
      (b - a) / (b₀ - a₀) * cross2 (q i a₀) (q i b₀) := by
  have hd : b₀ - a₀ ≠ 0 := (sub_pos.2 hg.2.2.1).ne'
  have hqa := h.apply_of_gap hg ha₀ (hab.trans hb₀)
  have hqb := h.apply_of_gap hg (ha₀.trans hab) hb₀
  rw [hqa, hqb, cross2_add_smul]
  have e1 : (b - a₀) / (b₀ - a₀) - (a - a₀) / (b₀ - a₀) = (b - a) / (b₀ - a₀) := by
    rw [← sub_div]
    congr 1
    ring
  rw [e1]
  congr 1
  simp only [cross2, PiLp.sub_apply]
  ring

/-- One component of a realisation of a polygonal link whose edges run counterclockwise about
the vertical axis advances counterclockwise as seen from the points near it. -/
theorem exists_monoRate_quarterTurn_component (h : Realises P B γ q)
    (hpos : ∀ e ∈ P.edges, 0 < cross2 e.1 e.2) (i : Fin n) :
    ∃ ρ, 0 < ρ ∧ ∃ ε, 0 < ε ∧ ∃ μ, 0 < μ ∧ ∀ (x : ℝ) (X : R3), ‖X - q i x‖ ≤ ε →
      MonoRate (q i) (quarterTurn X) μ (x - ρ) (x + ρ) := by
  have hπ := Real.two_pi_pos
  obtain ⟨μ, hμ, hμle⟩ := exists_pos_forall_le_of_list (edgeList (P i))
    (fun e => cross2 e.1 e.2 / (2 * Real.pi)) (fun e he => div_pos (hpos e ⟨i, he⟩) hπ)
  obtain ⟨C, hC⟩ := exists_forall_le_of_list (edgeList (P i)) (fun e => ‖e.2 - e.1‖)
  have hγ := h.pos i
  have h1 : ∀ a b, a ≤ b → Set.Ioo a b ∩ B i = ∅ →
      μ * (b - a) ≤ (q i a) 0 * (q i b) 1 - (q i a) 1 * (q i b) 0 := by
    intro a b hab hfree
    rcases hab.eq_or_lt with rfl | hlt
    · rw [sub_self, mul_zero]
      linarith [mul_comm ((q i a) 0) ((q i a) 1)]
    · obtain ⟨a₀, b₀, hg, ha₀, hb₀⟩ := (h.breaks i).exists_gap_of_inter_eq_empty hfree
      have hd : 0 < b₀ - a₀ := sub_pos.2 hg.2.2.1
      have he := h.mem_edge i a₀ b₀ hg
      rw [h.cross2_of_gap hg ha₀ hlt.le hb₀]
      have hμe : μ ≤ cross2 (q i a₀) (q i b₀) / (2 * Real.pi) := hμle (q i a₀, q i b₀) he
      have hle2π := hg.le_two_pi (h.breaks i)
      have hcpos : 0 < cross2 (q i a₀) (q i b₀) := hpos (q i a₀, q i b₀) ⟨i, he⟩
      have h1 : cross2 (q i a₀) (q i b₀) / (2 * Real.pi) ≤
          cross2 (q i a₀) (q i b₀) / (b₀ - a₀) :=
        div_le_div_of_nonneg_left hcpos.le hd (by linarith)
      calc μ * (b - a) ≤ cross2 (q i a₀) (q i b₀) / (b₀ - a₀) * (b - a) :=
            mul_le_mul_of_nonneg_right (hμe.trans h1) (by linarith)
        _ = (b - a) / (b₀ - a₀) * cross2 (q i a₀) (q i b₀) := by ring
  have h2 : ∀ a b, a ≤ b → Set.Ioo a b ∩ B i = ∅ → ‖q i b - q i a‖ ≤ C / γ * (b - a) := by
    intro a b hab hfree
    rcases hab.eq_or_lt with rfl | hlt
    · simp
    · obtain ⟨a₀, b₀, hg, ha₀, hb₀⟩ := (h.breaks i).exists_gap_of_inter_eq_empty hfree
      have hd : 0 < b₀ - a₀ := sub_pos.2 hg.2.2.1
      have hch := (h.pl i).chord hg.2.2.1 hg.2.2.2 ha₀ hlt.le hb₀
      have he := h.mem_edge i a₀ b₀ hg
      have hCe : ‖q i b₀ - q i a₀‖ ≤ C := hC (q i a₀, q i b₀) he
      have hgap := hg.gap_le (h.breaks i)
      rw [hch, norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) hd.le)]
      calc (b - a) / (b₀ - a₀) * ‖q i b₀ - q i a₀‖ ≤ (b - a) / γ * C :=
            mul_le_mul (div_le_div_of_nonneg_left (by linarith) hγ hgap) hCe (norm_nonneg _)
              (div_nonneg (by linarith) hγ.le)
        _ = C / γ * (b - a) := by ring
  obtain ⟨ρ, hρ, ε, hε, H⟩ := (h.pl i).exists_monoRate_quarterTurn hγ hμ h1 h2
  exact ⟨ρ, hρ, ε, hε, μ / 2, half_pos hμ, H⟩

/-- **A braided polygonal link advances counterclockwise as seen from the points near it.**  If
all edges of the polygonal link `P` run counterclockwise about the vertical axis, then for every
point `X` close enough to a point `q i x` of a realisation of `P`, the path `q i` advances at a
positive rate in the direction of the quarter turn of `X` on a short interval around `x`. -/
theorem exists_monoRate_quarterTurn (h : Realises P B γ q)
    (hpos : ∀ e ∈ P.edges, 0 < cross2 e.1 e.2) :
    ∃ ρ, 0 < ρ ∧ ∃ ε, 0 < ε ∧ ∀ (i : Fin n) (x : ℝ) (X : R3), ‖X - q i x‖ ≤ ε →
      ∃ μ, 0 < μ ∧ MonoRate (q i) (quarterTurn X) μ (x - ρ) (x + ρ) := by
  choose ρ hρ ε hε μ hμ H using h.exists_monoRate_quarterTurn_component hpos
  obtain ⟨ρ₀, hρ₀, hρ₀le⟩ := exists_pos_forall_le_of_finite ρ hρ
  obtain ⟨ε₀, hε₀, hε₀le⟩ := exists_pos_forall_le_of_finite ε hε
  refine ⟨ρ₀, hρ₀, ε₀, hε₀, fun i x X hX => ⟨μ i, hμ i, ?_⟩⟩
  have hle := hρ₀le i
  exact (H i x X (hX.trans (hε₀le i))).mono (by linarith) (by linarith)

/-- **Curves near a braided polygonal link are braided.**  If all edges of the polygonal link `P`
run counterclockwise about the vertical axis, then every family of differentiable curves close
enough to a realisation of `P`, moving in its directions, has positive angular velocity
`x y' - y x'` about the axis. -/
theorem exists_pos_angular (h : Realises P B γ q) (hpos : ∀ e ∈ P.edges, 0 < cross2 e.1 e.2) :
    ∃ ρ, 0 < ρ ∧ ∃ ε, 0 < ε ∧ ∀ g : Fin n → ℝ → R3, IsNear q ρ ε g →
      ∀ i x, 0 < (g i x) 0 * (deriv (g i) x) 1 - (g i x) 1 * (deriv (g i) x) 0 := by
  obtain ⟨ρ, hρ, ε, hε, H⟩ := h.exists_monoRate_quarterTurn hpos
  refine ⟨ρ, hρ, ε, hε, fun g hg i x => ?_⟩
  obtain ⟨μ, hμ, hmono⟩ := H i x (g i x) (hg.1 i x)
  rw [← inner_quarterTurn]
  exact hg.2 i x (quarterTurn (g i x)) μ hμ hmono

end Realises

end Knot
