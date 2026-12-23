/-
Branches of the subtree of a class: ping-pong, and large groups on a line.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.FibreTree
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.VertexSurface

/-!
# Branches of subtrees

A group acts on a tree.  Two elements which carry edges at a vertex to one edge, and the vertex to
different neighbours of its other end, generate a free group.  Conversely, a large subgroup which
keeps a subtree, and whose elements commute when they fix a certain edge of the subtree, does not
keep a line: the subtree has a vertex with three edges.  So the fibre classes that meet the
stabiliser of an edge are those whose subtree branches.

## Main definitions

* `UniversalPairing.HasBranch`: a vertex with three neighbours in a set.

## Main results

* `UniversalPairing.injective_lift_of_branches`: free groups from branches.
* `UniversalPairing.IsLarge.exists_branch`: branches from large groups.
-/

open SimpleGraph MulAction Canon.TreeSplitting LowDimensionalTopology.Splitting
open scoped commutatorElement

namespace UniversalPairing

variable {G : Type} {V : Type*} [Group G] [MulAction G V] {T : SimpleGraph V}

/-- The distances from the two ends of an edge differ by one. -/
theorem dist_add_one_eq_or (hT : T.IsTree) {a b : V} (h : T.Adj a b) (z : V) :
    T.dist a z + 1 = T.dist b z ∨ T.dist b z + 1 = T.dist a z := by
  rw [dist_comm (u := a), dist_comm (u := b)]
  exact (hT.dist_eq_dist_add_one_of_adj z h.symm).imp Eq.symm Eq.symm

/-- **Free subgroups from branches.**  Two elements carry edges `(v, u i)` to edges `(a i • v, w)`,
where `w`, `u 0`, `u 1` are different neighbours of `v`, and `v`, `a 0 • v`, `a 1 • v` are different
neighbours of `w`.  Then they generate a free group. -/
theorem injective_lift_of_branches (hT : T.IsTree) (hadj : PreservesAdj G T) {v w : V}
    (hvw : T.Adj v w) {a : Fin 2 → G} {u : Fin 2 → V} (hu : ∀ i, T.Adj v (u i))
    (huw : ∀ i, u i ≠ w) (hinj : u 0 ≠ u 1) (ha : ∀ i, a i • u i = w) (hav : ∀ i, a i • v ≠ v)
    (hainj : a 0 • v ≠ a 1 • v) : Function.Injective (FreeGroup.lift a) := by
  have hw : ∀ i, T.Adj w (a i • v) := fun i => (ha i ▸ hadj (a i) (hu i)).symm
  have hdist : ∀ (g : G) x y, T.dist (g • x) (g • y) = T.dist x y := fun g x y =>
    Canon.TreePotential.dist_smul hT hadj g x y
  let X : Fin 2 → Set V := fun i => {z | T.dist (a i • v) z + 1 = T.dist w z}
  let Y : Fin 2 → Set V := fun i => {z | T.dist (u i) z + 1 = T.dist v z}
  have hne : ∀ i j : Fin 2, i ≠ j → u i ≠ u j := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact hinj | exact hinj.symm
  have hne' : ∀ i j : Fin 2, i ≠ j → a i • v ≠ a j • v := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact hainj | exact hainj.symm
  refine FreeGroup.injective_lift_of_ping_pong a X Y (fun i => ⟨a i • v, ?_⟩)
    (fun i j hij => Set.disjoint_left.2 fun z hi hj => ?_)
    (fun i j hij => Set.disjoint_left.2 fun z hi hj => ?_)
    (fun i j => Set.disjoint_left.2 fun z hi hj => ?_) (fun i => ?_) fun i => ?_
  · show T.dist _ _ + 1 = _
    rw [dist_self, dist_eq_one_iff_adj.2 (hw i)]
  · exact hne' i j hij (eq_of_adj_of_dist_add_one hT (hw i) (hw j) hi hj)
  · exact hne i j hij (eq_of_adj_of_dist_add_one hT (hu i) (hu j) hi hj)
  · rcases dist_add_one_eq_or hT hvw z with h | h
    · exact hav i (eq_of_adj_of_dist_add_one hT (hw i) hvw.symm hi h)
    · exact huw j (eq_of_adj_of_dist_add_one hT (hu j) hvw hj h)
  · rintro _ ⟨z, hz, rfl⟩
    show T.dist (a i • v) (a i • z) + 1 = T.dist w (a i • z)
    rw [← ha i, hdist, hdist]
    exact (dist_add_one_eq_or hT (hu i) z).resolve_right hz
  · rintro _ ⟨z, hz, rfl⟩
    show T.dist (u i) ((a i)⁻¹ • z) + 1 = T.dist v ((a i)⁻¹ • z)
    rw [← hdist (a i), ← hdist (a i) v, smul_inv_smul, ha i]
    exact (dist_add_one_eq_or hT (hw i) z).resolve_right hz

/-- A vertex of a set with three neighbours in it. -/
def HasBranch (T : SimpleGraph V) (L : Set V) (x : V) : Prop :=
  ∃ a ∈ L, ∃ b ∈ L, ∃ c ∈ L, T.Adj x a ∧ T.Adj x b ∧ T.Adj x c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c

section Line

variable {L : Set V} (hT : T.IsTree)
  (hL : ∀ ⦃x⦄, x ∈ L → ∀ ⦃y⦄, y ∈ L → ∀ z, Between T x y z → z ∈ L)
  (hno : ∀ x ∈ L, ¬ HasBranch T L x)
include hT hL hno

/-- Beyond an edge a set without branches has one vertex at every distance. -/
theorem eq_of_dist_eq_of_no_branch {v w : V} (hv : v ∈ L) (hvw : T.Adj v w) (n : ℕ) :
    ∀ y ∈ L, ∀ z ∈ L, T.dist w y = n → T.dist w z = n → T.dist v y = n + 1 → T.dist v z = n + 1 →
      y = z := by
  induction n with
  | zero =>
    intro y _ z _ h1 h2 _ _
    rw [← hT.connected.dist_eq_zero_iff.1 h1, ← hT.connected.dist_eq_zero_iff.1 h2]
  | succ n ih =>
    intro y hy z hz h1 h2 h3 h4
    -- the last step before a vertex
    have step : ∀ x ∈ L, T.dist w x = n + 1 → T.dist v x = n + 1 + 1 →
        ∃ x' ∈ L, T.Adj x' x ∧ T.dist w x' = n ∧ T.dist v x' = n + 1 := fun x hx e e' => by
      obtain ⟨x', hx', hxd⟩ := exists_between hT v x (i := n + 1) (by omega)
      have h5 : T.dist v x' + T.dist x' x = T.dist v x := hx'
      have h6 : Between T v x w := by
        show T.dist v w + T.dist w x = T.dist v x
        rw [dist_eq_one_iff_adj.2 hvw]
        omega
      have h7 := h6.dist_eq hT hx' (by rw [dist_eq_one_iff_adj.2 hvw]; omega)
      rw [dist_eq_one_iff_adj.2 hvw] at h7
      exact ⟨x', hL hv hx x' hx', dist_eq_one_iff_adj.1 (by omega), by omega, hxd⟩
    obtain ⟨y', hy', hyy, e1, e2⟩ := step y hy h1 h3
    obtain ⟨z', hz', hzz, e3, e4⟩ := step z hz h2 h4
    obtain rfl := ih y' hy' z' hz' e1 e3 e2 e4
    by_contra hne
    obtain ⟨c, hc, hcv⟩ := exists_adj_dist_add_one hT.connected (r := y') (s := v) fun e => by
      rw [e, dist_self] at e2
      omega
    have hcL : c ∈ L := hL hy' hv c (by
      show T.dist y' c + T.dist c v = T.dist y' v
      rw [dist_eq_one_iff_adj.2 hc]
      omega)
    rw [dist_comm (u := y'), e2, dist_comm] at hcv
    exact hno y' hy' ⟨y, hy, z, hz, c, hcL, hyy, hzz, hc, hne, fun e => by subst e; omega,
      fun e => by subst e; omega⟩

/-- **Coordinates.**  A set with an edge and without branches is a part of a line. -/
theorem exists_coordinate_of_no_branch {v w : V} (hv : v ∈ L) (hw : w ∈ L) (hvw : T.Adj v w) :
    ∃ p : V → ℤ, p v = 0 ∧ p w = 1 ∧ ∀ y ∈ L, ∀ z ∈ L, (p y - p z).natAbs = T.dist y z := by
  classical
  have hone := dist_eq_one_iff_adj.2 hvw
  -- vertices beyond an edge
  have side : ∀ {v w : V}, v ∈ L → w ∈ L → T.Adj v w → ∀ y ∈ L, ∀ z ∈ L,
      T.dist w y + 1 = T.dist v y → T.dist w z + 1 = T.dist v z → T.dist w y ≤ T.dist w z →
        T.dist w y + T.dist y z = T.dist w z := by
    intro v w hv hw hvw y hy z hz h1 h2 h3
    obtain ⟨x, hx, hxd⟩ := exists_between hT w z h3
    have h4 : T.dist w x + T.dist x z = T.dist w z := hx
    have h5 := hT.connected.dist_triangle (u := v) (v := x) (w := z)
    have h6 := hT.connected.dist_triangle (u := v) (v := w) (w := x)
    rw [dist_eq_one_iff_adj.2 hvw] at h6
    obtain rfl := eq_of_dist_eq_of_no_branch hT hL hno hv hvw _ y hy x (hL hw hz x hx) rfl hxd
      h1.symm (by omega)
    exact h4
  have cross : ∀ y z : V, T.dist v y + 1 = T.dist w y → T.dist w z + 1 = T.dist v z →
      T.dist y z = T.dist v y + T.dist v z := fun y z h1 h2 => by
    rw [dist_eq_add_of_overlap hT (a := y) (b := v) (c := w) (e := z) hvw.ne, dist_comm]
    · rw [dist_comm, ← h1, hone, dist_comm]
    · omega
  refine ⟨fun z => if T.dist w z + 1 = T.dist v z then T.dist v z else -T.dist v z, ?_, ?_,
    fun y hy z hz => ?_⟩
  · simp
  · simp [hone]
  · dsimp only
    rcases dist_add_one_eq_or hT hvw y with h1 | h1 <;>
      rcases dist_add_one_eq_or hT hvw z with h2 | h2
    · rw [if_neg (by omega), if_neg (by omega)]
      rcases le_total (T.dist v y) (T.dist v z) with h | h
      · have := side hw hv hvw.symm y hy z hz h1 h2 h
        omega
      · have := side hw hv hvw.symm z hz y hy h2 h1 h
        rw [dist_comm (u := z)] at this
        omega
    · rw [if_neg (by omega), if_pos h2, cross y z h1 h2]
      omega
    · have := cross z y h2 h1
      rw [dist_comm (u := z)] at this
      rw [if_pos h1, if_neg (by omega)]
      omega
    · rw [if_pos h1, if_pos h2]
      rcases le_total (T.dist w y) (T.dist w z) with h | h
      · have := side hv hw hvw y hy z hz h1 h2 h
        omega
      · have := side hv hw hvw z hz y hy h2 h1 h
        rw [dist_comm (u := z)] at this
        omega

end Line

/-- **A large group needs branches.**  A large subgroup keeps a convex set of vertices, with an
edge on which its elements commute.  Then the set has a branch. -/
theorem IsLarge.exists_branch (hT : T.IsTree) (hadj : PreservesAdj G T) {K : Subgroup G}
    (hK : IsLarge K) {L : Set V}
    (hL : ∀ ⦃x⦄, x ∈ L → ∀ ⦃y⦄, y ∈ L → ∀ z, Between T x y z → z ∈ L)
    (hKL : ∀ g ∈ K, ∀ x ∈ L, g • x ∈ L) {v w : V} (hv : v ∈ L) (hw : w ∈ L) (hvw : T.Adj v w)
    (hcomm : ∀ g ∈ K, ∀ k ∈ K, g • v = v → g • w = w → k • v = v → k • w = w → Commute g k) :
    ∃ x ∈ L, HasBranch T L x := by
  by_contra hno
  push Not at hno
  obtain ⟨p, hpv, hpw, hp⟩ := exists_coordinate_of_no_branch hT hL hno hv hw hvw
  have hdist : ∀ (g : G) x y, T.dist (g • x) (g • y) = T.dist x y := fun g x y =>
    Canon.TreePotential.dist_smul hT hadj g x y
  -- squares are translations
  have hsq : ∀ g ∈ K, ∃ t : ℤ, ∀ x ∈ L, p (g ^ 2 • x) = p x + t := fun g hg => by
    have hlin : ∀ x ∈ L, p (g • x) = p (g • v) + (p (g • w) - p (g • v)) * p x := fun x hx => by
      have h1 := hp _ (hKL g hg x hx) _ (hKL g hg v hv)
      have h2 := hp _ (hKL g hg x hx) _ (hKL g hg w hw)
      have h3 := hp _ (hKL g hg w hw) _ (hKL g hg v hv)
      rw [hdist, ← hp x hx v hv, hpv] at h1
      rw [hdist, ← hp x hx w hw, hpw] at h2
      rw [hdist, ← hp w hw v hv, hpv, hpw] at h3
      obtain h | h : p (g • w) - p (g • v) = 1 ∨ p (g • w) - p (g • v) = -1 := by omega
      · rw [h]
        omega
      · rw [h]
        omega
    have h3 := hp _ (hKL g hg w hw) _ (hKL g hg v hv)
    rw [hdist, ← hp w hw v hv, hpv, hpw] at h3
    refine ⟨p (g • v) + (p (g • w) - p (g • v)) * p (g • v), fun x hx => ?_⟩
    rw [pow_two, mul_smul, hlin _ (hKL g hg x hx), hlin x hx]
    obtain h | h : p (g • w) - p (g • v) = 1 ∨ p (g • w) - p (g • v) = -1 := by omega
    · rw [h]
      ring
    · rw [h]
      ring
  -- so their commutators fix everything
  have key : ∀ a ∈ K, ∀ b ∈ K, ∀ x ∈ L, ⁅a ^ 2, b ^ 2⁆ • x = x := fun a ha b hb x hx => by
    obtain ⟨s, hs⟩ := hsq a ha
    obtain ⟨t, ht⟩ := hsq b hb
    have ha2 := K.pow_mem ha 2
    have hb2 := K.pow_mem hb 2
    have h1 := hKL _ (K.inv_mem hb2) x hx
    have h2 := hKL _ (K.inv_mem ha2) _ h1
    have h3 := hKL _ hb2 _ h2
    have e1 := ht _ h1
    have e2 := hs _ h2
    have e3 := ht _ h2
    have e4 := hs _ h3
    rw [smul_inv_smul] at e1 e2
    have e5 : ⁅a ^ 2, b ^ 2⁆ • x = a ^ 2 • b ^ 2 • (a ^ 2)⁻¹ • (b ^ 2)⁻¹ • x := by
      rw [commutatorElement_def, mul_smul, mul_smul, mul_smul]
    rw [e5, ← hT.connected.dist_eq_zero_iff, ← hp _ (hKL _ ha2 _ h3) x hx]
    omega
  obtain ⟨a, ha, b, hb, c, hc, d, hd, h⟩ := hK
  have hmem : ∀ a ∈ K, ∀ b ∈ K, ⁅a ^ 2, b ^ 2⁆ ∈ K := fun a ha b hb =>
    mul_mem (mul_mem (mul_mem (K.pow_mem ha 2) (K.pow_mem hb 2)) (K.inv_mem (K.pow_mem ha 2)))
      (K.inv_mem (K.pow_mem hb 2))
  exact h (hcomm _ (hmem a ha b hb) _ (hmem c hc d hd) (key a ha b hb v hv) (key a ha b hb w hw)
    (key c hc d hd v hv) (key c hc d hd w hw))

end UniversalPairing
