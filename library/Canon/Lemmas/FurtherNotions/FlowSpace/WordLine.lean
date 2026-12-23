/-
Quasi-geodesic lines through any two elements of a word-hyperbolic group.
-/
import Canon.Lemmas.GroupTheory.Quasiconvex.Walks
import Canon.Lemmas.GroupTheory.WordHyperbolicAction.Quasiconvex
import Mathlib.Topology.Compactness.Compact

/-!
# Lines in word-hyperbolic groups

The Cayley graph of an infinite group for a finite generating set has a two-sided geodesic.  If the
group is word-hyperbolic, its translates and the geodesics from `1` to any element `g` can be joined
to a two-sided quasi-geodesic through `1` and `g`, with constants that do not depend on `g`.

## Main results

* `FurtherNotions.FlowSpace.exists_fourPoint_word`: the four-point condition for the word distance.
* `FurtherNotions.FlowSpace.exists_line`: a two-sided geodesic.
* `FurtherNotions.FlowSpace.exists_line_near`: a two-sided quasi-geodesic from near `1` to near `g`.
-/

open SimpleGraph

namespace FurtherNotions.FlowSpace

variable {G : Type*} [Group G] {S : Set G}

/-- The word distance of a word-hyperbolic group satisfies the four-point condition. -/
theorem exists_fourPoint_word (hG : Group.IsWordHyperbolic G) (hS : S.Finite)
    (hSg : Subgroup.closure S = ⊤) : ∃ δ : ℕ, ∀ x y z w : G,
      (mulCayley S).dist x z + (mulCayley S).dist y w ≤
        max ((mulCayley S).dist x y + (mulCayley S).dist z w)
          ((mulCayley S).dist x w + (mulCayley S).dist y z) + δ := by
  have hc := connected_mulCayley hSg
  let _ := PseudoEMetricSpace.toPseudoMetricSpace (MetricGraph.edist_ne_top hc)
  obtain ⟨η, -, hη⟩ := hG.exists_fourPoint hS hSg
  have hd : ∀ a b : G, Dist.dist (MetricGraph.ofVertex a : MetricGraph (mulCayley S))
      (MetricGraph.ofVertex b) = ((mulCayley S).dist a b : ℝ) := fun a b => by
    rw [dist_edist, MetricGraph.edist_ofVertex hc, ENNReal.toReal_natCast]
  refine ⟨⌈η⌉₊, fun x y z w => ?_⟩
  let f (g : G) : MetricGraph (mulCayley S) := MetricGraph.ofVertex g
  have h := (hη (f x) (f y) (f z) (f w)).trans (add_le_add_right (Nat.le_ceil η) _)
  simp only [f, hd] at h
  exact_mod_cast h

/-- An infinite group with a finite generating set has a two-sided geodesic through `1`. -/
theorem exists_line [Infinite G] (hS : S.Finite) (hSg : Subgroup.closure S = ⊤) :
    ∃ l : ℤ → G, l 0 = 1 ∧ ∀ i j, (mulCayley S).dist (l i) (l j) = (i - j).natAbs := by
  have hc := connected_mulCayley hSg
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  -- the maps that are geodesic on the numbers from `-n` to `n`
  let A (n : ℕ) : Set (ℤ → G) := {l | (∀ i, (mulCayley S).dist 1 (l i) ≤ i.natAbs) ∧
    ∀ i j : ℤ, i.natAbs ≤ n → j.natAbs ≤ n → (mulCayley S).dist (l i) (l j) = (i - j).natAbs}
  have hcont (P : G → G → Prop) (i j : ℤ) : IsClosed {l : ℤ → G | P (l i) (l j)} := by
    have h : Continuous fun l : ℤ → G => (l i, l j) := by fun_prop
    exact (isClosed_discrete {x : G × G | P x.1 x.2}).preimage h
  have hA n : IsClosed (A n) := by
    have h : A n = (⋂ i : ℤ, {l | (mulCayley S).dist 1 (l i) ≤ i.natAbs}) ∩
        ⋂ (i : ℤ) (j : ℤ) (_ : i.natAbs ≤ n) (_ : j.natAbs ≤ n),
          {l | (mulCayley S).dist (l i) (l j) = (i - j).natAbs} := by
      ext l
      simp [A]
    rw [h]
    exact (isClosed_iInter fun i => hcont (fun x _ => (mulCayley S).dist 1 x ≤ i.natAbs) i i).inter
      (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_iInter fun _ => hcont (fun x y => (mulCayley S).dist x y = (i - j).natAbs) i j)
  have hA0 : IsCompact (A 0) := by
    refine (isCompact_univ_pi fun i : ℤ =>
      (finite_setOf_dist_mulCayley_le hSg hS 1 i.natAbs).isCompact).of_isClosed_subset (hA 0) ?_
    exact fun l hl i _ => hl.1 i
  have hne n : (A n).Nonempty := by
    obtain ⟨x, hx⟩ := (finite_setOf_dist_mulCayley_le hSg hS 1 (2 * n)).exists_notMem
    obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist 1 x
    have hx : 2 * n < p.length := by
      rw [hp]
      exact not_le.1 hx
    -- the middle part of a long geodesic, moved to `1`
    let r (i : ℤ) : ℕ := (n + max (-(n : ℤ)) (min i n)).toNat
    have hr i : r i ≤ 2 * n := by
      simp only [r]
      omega
    have hd i j : (mulCayley S).dist (p.getVert (r i)) (p.getVert (r j)) =
        ((r i : ℤ) - r j).natAbs := by
      rcases le_total (r i) (r j) with h | h
      · rw [p.dist_getVert_getVert_of_length_eq_dist hp hc h ((hr j).trans hx.le)]
        omega
      · rw [SimpleGraph.dist_comm,
          p.dist_getVert_getVert_of_length_eq_dist hp hc h ((hr i).trans hx.le)]
        omega
    refine ⟨fun i => (p.getVert (r 0))⁻¹ * p.getVert (r i), fun i => ?_, fun i j hi hj => ?_⟩
    · rw [← dist_mulCayley_eq_dist_one hSg, hd]
      simp only [r]
      omega
    · rw [dist_mulCayley_mul_left hSg, hd]
      simp only [r]
      omega
  obtain ⟨l, hl⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed A
    (fun n l hl => ⟨hl.1, fun i j hi hj => hl.2 i j (by omega) (by omega)⟩) hne hA0 hA
  rw [Set.mem_iInter] at hl
  refine ⟨l, ?_, fun i j => (hl (max i.natAbs j.natAbs)).2 i j (le_max_left _ _) (le_max_right _ _)⟩
  exact (hc.dist_eq_zero_iff.1 (Nat.le_zero.1 ((hl 0).1 0))).symm

/-- One of the two halves of a translated line leads away from any element. -/
theorem exists_half_line {δ : ℕ} (hSg : Subgroup.closure S = ⊤) (hδ : ∀ x y z w : G,
      (mulCayley S).dist x z + (mulCayley S).dist y w ≤
        max ((mulCayley S).dist x y + (mulCayley S).dist z w)
          ((mulCayley S).dist x w + (mulCayley S).dist y z) + δ) {l : ℤ → G} (hl0 : l 0 = 1)
    (hl : ∀ i j, (mulCayley S).dist (l i) (l j) = (i - j).natAbs) (x g : G) :
    ∃ r : ℕ → G, r 0 = g ∧ (∀ m n : ℕ, (mulCayley S).dist (r m) (r n) = ((m : ℤ) - n).natAbs) ∧
      ∀ n, (mulCayley S).dist x g + n ≤ (mulCayley S).dist x (r n) + δ := by
  have hc := connected_mulCayley hSg
  have hd i j : (mulCayley S).dist (g * l i) (g * l j) = (i - j).natAbs := by
    rw [dist_mulCayley_mul_left hSg, hl]
  have hg : g * l 0 = g := by rw [hl0, mul_one]
  by_cases h : ∀ n : ℕ, (mulCayley S).dist x g + n ≤ (mulCayley S).dist x (g * l n) + δ
  · exact ⟨fun n => g * l n, hg, fun m n => hd m n, h⟩
  push Not at h
  obtain ⟨m, hm⟩ := h
  refine ⟨fun n => g * l (-n), by simpa using hg, fun m n => by rw [hd]; omega, fun n => ?_⟩
  beta_reduce
  -- compare at a point beyond both
  have h1 := hδ x (g * l (m + n : ℕ)) g (g * l (-(m + n : ℕ)))
  have h2 := hc.dist_triangle (u := x) (v := g * l m) (w := g * l (m + n : ℕ))
  have h3 := hc.dist_triangle (u := x) (v := g * l (-n)) (w := g * l (-(m + n : ℕ)))
  have h4 := hd 0 (-(m + n : ℕ))
  have h5 := hd (m + n : ℕ) 0
  rw [hg] at h4 h5
  rw [hd, h4, h5] at h1
  rw [hd] at h2 h3
  rcases le_total ((mulCayley S).dist x (g * l (m + n : ℕ)) + (0 - -((m + n : ℕ) : ℤ)).natAbs)
      ((mulCayley S).dist x (g * l (-(m + n : ℕ))) + (((m + n : ℕ) : ℤ) - 0).natAbs) with h6 | h6
  · rw [max_eq_right h6] at h1
    omega
  · rw [max_eq_left h6] at h1
    omega

/-- **Every element is met by a line.**  In an infinite word-hyperbolic group there is a constant
`C` such that for each `g` a two-sided `(1, C)`-quasi-geodesic starts at `1` and later comes within
`C` of `g`. -/
theorem exists_line_near [Infinite G] (hG : Group.IsWordHyperbolic G) (hS : S.Finite)
    (hSg : Subgroup.closure S = ⊤) : ∃ C : ℕ, ∀ g : G, ∃ (c : ℤ → G) (n : ℕ), c 0 = 1 ∧
      (mulCayley S).dist (c n) g ≤ C ∧ ∀ i j, (mulCayley S).dist (c i) (c j) ≤ (i - j).natAbs ∧
        (i - j).natAbs ≤ (mulCayley S).dist (c i) (c j) + C := by
  have hc := connected_mulCayley hSg
  obtain ⟨δ, hδ⟩ := exists_fourPoint_word hG hS hSg
  obtain ⟨l, hl0, hl⟩ := exists_line hS hSg
  refine ⟨3 * δ, fun g => ?_⟩
  by_cases hg : (mulCayley S).dist 1 g ≤ 2 * δ
  · exact ⟨l, 0, hl0, by rw [Nat.cast_zero, hl0]; omega, fun i j => by rw [hl]; omega⟩
  push Not at hg
  obtain ⟨a, ha0, had, ha⟩ := exists_half_line hSg hδ hl0 hl g 1
  obtain ⟨b, hb0, hbd, hb⟩ := exists_half_line hSg hδ hl0 hl 1 g
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist 1 g
  let c (i : ℤ) : G := if i ≤ 0 then a i.natAbs else if i ≤ p.length then p.getVert i.toNat else
    b (i - p.length).toNat
  have hca (i : ℤ) (hi : i ≤ 0) : c i = a i.natAbs := if_pos hi
  have hcp (i : ℤ) (hi : 0 ≤ i) (hi' : i ≤ p.length) : c i = p.getVert i.toNat := by
    rcases hi.eq_or_lt with rfl | hi
    · simp [c, ha0]
    · simp [c, hi.not_ge, hi']
  have hcb (i : ℤ) (hi : p.length ≤ i) : c i = b (i - p.length).toNat := by
    rcases hi.eq_or_lt with rfl | hi
    · rw [hcp _ (by omega) le_rfl]
      simp [hb0]
    · simp [c, hi.not_ge, (show ¬ i ≤ 0 by omega)]
  have hpd (i j : ℕ) (hij : i ≤ j) (hj : j ≤ p.length) :
      (mulCayley S).dist (p.getVert i) (p.getVert j) = j - i :=
    p.dist_getVert_getVert_of_length_eq_dist hp hc hij hj
  suffices h : ∀ i j, i ≤ j → (mulCayley S).dist (c i) (c j) ≤ (i - j).natAbs ∧
      (i - j).natAbs ≤ (mulCayley S).dist (c i) (c j) + 3 * δ by
    refine ⟨c, p.length, by simp [hca, ha0], ?_, fun i j => ?_⟩
    · rw [hcb _ le_rfl, sub_self, Int.toNat_zero, hb0]
      simp
    · rcases le_total i j with hij | hij
      · exact h i j hij
      · rw [SimpleGraph.dist_comm]
        have := h j i hij
        omega
  intro i j hij
  have h1 (k : ℕ) (hk : k ≤ p.length) : (mulCayley S).dist 1 (p.getVert k) = k := by
    simpa using hpd 0 k k.zero_le hk
  have h2 (k : ℕ) (hk : k ≤ p.length) : (mulCayley S).dist (p.getVert k) g = p.length - k := by
    simpa using hpd k p.length hk le_rfl
  have h3 (k : ℕ) : (mulCayley S).dist (a k) 1 = k := by simpa [ha0] using had k 0
  have h4 (k : ℕ) : (mulCayley S).dist g (b k) = k := by simpa [hb0] using hbd 0 k
  rcases le_total j 0 with hj | hj
  · rw [hca i (hij.trans hj), hca j hj, had]
    omega
  rcases le_total (p.length : ℤ) i with hi | hi
  · rw [hcb i hi, hcb j (hi.trans hij), hbd]
    omega
  rcases le_total i 0 with hi0 | hi0 <;> rcases le_total j p.length with hjp | hjp
  · rw [hca i hi0, hcp j hj hjp]
    have h5 := hc.dist_triangle (u := a i.natAbs) (v := 1) (w := p.getVert j.toNat)
    have h6 := hc.dist_triangle (u := a i.natAbs) (v := p.getVert j.toNat) (w := g)
    have h7 := ha i.natAbs
    rw [SimpleGraph.dist_comm (u := g), SimpleGraph.dist_comm (u := g)] at h7
    have := h1 j.toNat (by omega)
    have := h2 j.toNat (by omega)
    have := h3 i.natAbs
    omega
  · rw [hca i hi0, hcb j hjp]
    have h5 := hc.dist_triangle (u := a i.natAbs) (v := 1) (w := b (j - p.length).toNat)
    have h6 := hc.dist_triangle (u := 1) (v := g) (w := b (j - p.length).toNat)
    have h7 := ha i.natAbs
    rw [SimpleGraph.dist_comm (u := g), SimpleGraph.dist_comm (u := g)] at h7
    have h8 := hb (j - p.length).toNat
    have h9 := hδ (a i.natAbs) 1 g (b (j - p.length).toNat)
    have := h3 i.natAbs
    have := h4 (j - p.length).toNat
    omega
  · rw [hcp i hi0 hi, hcp j hj hjp, hpd _ _ (by omega) (by omega)]
    omega
  · rw [hcp i hi0 hi, hcb j hjp]
    have h5 := hc.dist_triangle (u := p.getVert i.toNat) (v := g) (w := b (j - p.length).toNat)
    have h6 := hc.dist_triangle (u := 1) (v := p.getVert i.toNat) (w := b (j - p.length).toNat)
    have h7 := hb (j - p.length).toNat
    have := h1 i.toNat (by omega)
    have := h2 i.toNat (by omega)
    have := h4 (j - p.length).toNat
    omega

end FurtherNotions.FlowSpace
