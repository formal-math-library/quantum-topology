/-
The fibre classes of a group that acts on a tree with commutative stabilisers of edges.
-/
import Canon.Bridge.Proofs.JSJ.TreeCommensurable
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Fibres
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Unsplit
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Splitting.TreeSegments

/-!
# Fibre classes and trees

A group acts on a tree so that elements fixing one edge commute.  Then every fibre class has a
member that fixes a vertex: otherwise the squares in its stabiliser commute with one translation,
their commutators fix a long piece of its axis, and so they commute.  The vertices that are fixed by
members of a class form a subtree, so an equivariant map of the set of fibre classes is the same as
a family of maps of the classes at the vertices which agree at the ends of every edge.

## Main results

* `UniversalPairing.IsCommutativeTree.commute_commutator`: commutators of elements that commute with
  a translation.
* `UniversalPairing.IsFibreClass.exists_meets`: a fibre class meets the stabiliser of a vertex.
* `UniversalPairing.PowerClass.Meets.of_between`: the vertices that a class meets form a subtree.
* `UniversalPairing.exists_eq_of_agree`: functions of the fibre classes are glued from the vertices.
-/

open SimpleGraph MulAction Canon.TreeSplitting LowDimensionalTopology.Splitting
open scoped commutatorElement

namespace UniversalPairing

variable {G V : Type*} [Group G] [MulAction G V] {T : SimpleGraph V}

/-- **Commutators of elements that commute with a translation commute.** -/
theorem IsCommutativeTree.commute_commutator (hT : IsCommutativeTree G T) {t : G}
    (hper : ∀ x : V, ∀ m : ℤ, m ≠ 0 → t ^ m • x ≠ x) {a b c d : G} (ha : Commute a t)
    (hb : Commute b t) (hc : Commute c t) (hd : Commute d t) : Commute ⁅a, b⁆ ⁅c, d⁆ := by
  classical
  have hdist : ∀ (g : G) x y, T.dist (g • x) (g • y) = T.dist x y := fun g x y =>
    Canon.TreePotential.dist_smul hT.isTree hT.adj_smul g x y
  obtain ⟨v₀⟩ := hT.isTree.connected.nonempty
  have hex : ∃ l, ∃ x : V, T.dist x (t • x) = l := ⟨_, v₀, rfl⟩
  obtain ⟨u, hu⟩ := Nat.find_spec hex
  have hmin : ∀ x, T.dist u (t • u) ≤ T.dist x (t • x) := fun x =>
    hu.trans_le (Nat.find_min' hex ⟨x, rfl⟩)
  have hfree : ∀ x : V, t • t • x ≠ x := fun x hx =>
    hper x 2 (by norm_num) (by rw [zpow_two, mul_smul]; exact hx)
  set D := max (max (T.dist u (a • u)) (T.dist u (b • u)))
    (max (T.dist u (c • u)) (T.dist u (d • u)))
  set N := 20 * D + 10
  set q := t ^ N • u
  have hpq : N ≤ T.dist u q := by
    rw [dist_pow_smul hT.isTree hT.adj_smul hmin hfree N]
    exact Nat.le_mul_of_pos_right _ (hT.isTree.connected.pos_dist_of_ne fun e =>
      hfree u (by rw [← e, ← e]))
  -- a commutator fixes the middle of the segment
  have key : ∀ g k : G, Commute g t → Commute k t → T.dist u (g • u) ≤ D → T.dist u (k • u) ≤ D →
      ∀ z, Between T u q z → 5 * D < T.dist u z → 5 * D < T.dist z q → ⁅g, k⁆ • z = z := by
    intro g k hg hk hgu hku z hz h1 h2
    have hq : ∀ g : G, Commute g t → T.dist u (g • u) ≤ D → T.dist q (g • q) ≤ D :=
      fun g hg hgu => by
        rw [smul_smul, (hg.pow_right N).eq, mul_smul, hdist]
        exact hgu
    obtain ⟨σ, hσ, hmove⟩ := exists_shift hT.isTree hT.adj_smul g hgu (hq g hg hgu) (by omega)
    obtain ⟨τ, hτ, hmove'⟩ := exists_shift hT.isTree hT.adj_smul k hku (hq k hk hku) (by omega)
    have e0 : T.dist u z + T.dist z q = T.dist u q := hz
    obtain ⟨i, hi⟩ : ∃ i : ℕ, (i : ℤ) = T.dist u z - σ - τ :=
      ⟨(T.dist u z - σ - τ : ℤ).toNat, Int.toNat_of_nonneg (by omega)⟩
    obtain ⟨y, hy, hyi⟩ := exists_between hT.isTree u q (i := i) (by omega)
    have e1 : T.dist u y + T.dist y q = T.dist u q := hy
    obtain ⟨hk1, hk2⟩ := hmove' y hy (by omega) (by omega)
    obtain ⟨hg1, hg2⟩ := hmove y hy (by omega) (by omega)
    have e2 : T.dist u (k • y) + T.dist (k • y) q = T.dist u q := hk1
    have e3 : T.dist u (g • y) + T.dist (g • y) q = T.dist u q := hg1
    obtain ⟨h3, h4⟩ := hmove (k • y) hk1 (by omega) (by omega)
    obtain ⟨h5, h6⟩ := hmove' (g • y) hg1 (by omega) (by omega)
    obtain rfl : g • k • y = z := h3.eq_of_dist_eq hT.isTree hz (by omega)
    have e4 : k • g • y = g • k • y := h5.eq_of_dist_eq hT.isTree hz (by omega)
    rw [commutatorElement_def, ← e4, mul_smul, mul_smul, mul_smul, inv_smul_smul, inv_smul_smul,
      e4]
  obtain ⟨x, hx, hxd⟩ := exists_between hT.isTree u q (i := 5 * D + 1) (by omega)
  obtain ⟨y, hy, hyd⟩ := exists_between hT.isTree u q (i := 5 * D + 2) (by omega)
  have e1 : T.dist u x + T.dist x q = T.dist u q := hx
  have e2 : T.dist u y + T.dist y q = T.dist u q := hy
  have hxy : x ≠ y := fun e => by
    rw [e] at hxd
    omega
  have hD1 : T.dist u (a • u) ≤ D := (le_max_left _ _).trans (le_max_left _ _)
  have hD2 : T.dist u (b • u) ≤ D := (le_max_right _ _).trans (le_max_left _ _)
  have hD3 : T.dist u (c • u) ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hD4 : T.dist u (d • u) ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  exact commute_of_fix_two hT.isTree hT.adj_smul hT.commute hxy
    (key a b ha hb hD1 hD2 x hx (by omega) (by omega))
    (key a b ha hb hD1 hD2 y hy (by omega) (by omega))
    (key c d hc hd hD3 hD4 x hx (by omega) (by omega))
    (key c d hc hd hD3 hD4 y hy (by omega) (by omega))

/-- Conjugate powers of a translation have exponents of the same size. -/
theorem IsCommutativeTree.natAbs_eq_of_conj_zpow (hT : IsCommutativeTree G T) {h : G}
    (hper : ∀ x : V, ∀ m : ℤ, m ≠ 0 → h ^ m • x ≠ x) {g : G} {m n : ℤ}
    (e : g * h ^ m * g⁻¹ = h ^ n) : m.natAbs = n.natAbs := by
  classical
  have hdist : ∀ (g : G) x y, T.dist (g • x) (g • y) = T.dist x y := fun g x y =>
    Canon.TreePotential.dist_smul hT.isTree hT.adj_smul g x y
  obtain ⟨v₀⟩ := hT.isTree.connected.nonempty
  have hex : ∃ l, ∃ x : V, T.dist x (h • x) = l := ⟨_, v₀, rfl⟩
  obtain ⟨u, hu⟩ := Nat.find_spec hex
  have hmin : ∀ x, T.dist u (h • u) ≤ T.dist x (h • x) := fun x =>
    hu.trans_le (Nat.find_min' hex ⟨x, rfl⟩)
  have hfree : ∀ x : V, h • h • x ≠ x := fun x hx =>
    hper x 2 (by norm_num) (by rw [zpow_two, mul_smul]; exact hx)
  set l := T.dist u (h • u)
  have hl : 0 < l := hT.isTree.connected.pos_dist_of_ne fun e => hfree u (by rw [← e, ← e])
  have hline : ∀ k : ℤ, T.dist u (h ^ k • u) = k.natAbs * l := fun k => by
    obtain ⟨i, rfl | rfl⟩ := Int.eq_nat_or_neg k
    · rw [zpow_natCast, Int.natAbs_natCast]
      exact dist_pow_smul hT.isTree hT.adj_smul hmin hfree i
    · rw [← hdist (h ^ (i : ℤ)), smul_smul, ← zpow_add, add_neg_cancel, zpow_zero, one_smul,
        dist_comm, zpow_natCast, Int.natAbs_neg, Int.natAbs_natCast]
      exact dist_pow_smul hT.isTree hT.adj_smul hmin hfree i
  set D := T.dist (g⁻¹ • u) u
  set k : ℕ := 2 * D + 1 with hk
  have e' : g * h ^ (m * k) * g⁻¹ = h ^ (n * k) := by
    rw [zpow_mul, ← conj_zpow, e, zpow_mul]
  have h1 : T.dist (g⁻¹ • u) (h ^ (m * k) • g⁻¹ • u) = (n * k).natAbs * l := by
    rw [← hline, ← e', ← hdist g, smul_inv_smul, mul_smul, mul_smul]
  have h2 := hT.isTree.connected.dist_triangle (u := g⁻¹ • u) (v := u) (w := h ^ (m * k) • g⁻¹ • u)
  have h3 := hT.isTree.connected.dist_triangle (u := u) (v := h ^ (m * k) • u)
    (w := h ^ (m * k) • g⁻¹ • u)
  have h4 := hT.isTree.connected.dist_triangle (u := u) (v := g⁻¹ • u) (w := h ^ (m * k) • u)
  have h5 := hT.isTree.connected.dist_triangle (u := g⁻¹ • u) (v := h ^ (m * k) • g⁻¹ • u)
    (w := h ^ (m * k) • u)
  rw [hline, hdist, dist_comm (u := u) (v := g⁻¹ • u)] at h3
  rw [hline, dist_comm (u := u) (v := g⁻¹ • u)] at h4
  rw [hdist] at h5
  rw [Int.natAbs_mul, Int.natAbs_natCast] at h1 h3 h4
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · nlinarith [Nat.mul_le_mul_right (k * l) (Nat.succ_le_of_lt hlt)]
  · nlinarith [Nat.mul_le_mul_right (k * l) (Nat.succ_le_of_lt hlt)]

/-- **Every fibre class has a member that fixes a vertex.** -/
theorem IsFibreClass.exists_meets (hT : IsCommutativeTree G T) {c : PowerClass G}
    (hc : IsFibreClass c) : ∃ v : V, c.Meets (stabilizer G v) := by
  obtain ⟨h, rfl⟩ := PowerClass.mk_surjective c
  by_contra hno
  have hper : ∀ x : V, ∀ m : ℤ, m ≠ 0 → h ^ m • x ≠ x := fun x m hm hx =>
    hno ⟨x, PowerClass.meets_mk.2 ⟨m, hm, hx⟩⟩
  have hsq : ∀ g ∈ stabilizer G (PowerClass.mk h), ∃ m : ℤ, m ≠ 0 ∧ Commute (g ^ 2) (h ^ m) :=
    fun g hg => by
      obtain ⟨m, n, hm, -, e⟩ := PowerClass.mem_stabilizer_mk.1 hg
      refine ⟨m, hm, ?_⟩
      rw [commute_iff_eq, ← mul_inv_eq_iff_eq_mul]
      have h1 : g ^ 2 * h ^ m * (g ^ 2)⁻¹ = g * (g * h ^ m * g⁻¹) * g⁻¹ := by
        rw [pow_two]
        group
      rw [h1, e]
      rcases Int.natAbs_eq_natAbs_iff.1 (hT.natAbs_eq_of_conj_zpow hper e) with rfl | rfl
      · exact e
      · rw [zpow_neg, ← conj_inv] at e
        exact (inv_eq_iff_eq_inv.1 e).trans (zpow_neg h n).symm
  obtain ⟨a, ha, b, hb, c, hc, d, hd, habcd⟩ := hc.isLarge
  obtain ⟨m, hm, ha'⟩ := hsq a ha
  obtain ⟨n, hn, hb'⟩ := hsq b hb
  obtain ⟨p, hp, hc'⟩ := hsq c hc
  obtain ⟨q, hq, hd'⟩ := hsq d hd
  refine habcd (hT.commute_commutator (t := h ^ (m * n * p * q)) (fun x k hk => ?_) ?_ ?_ ?_ ?_)
  · rw [← zpow_mul]
    exact hper x _ (by positivity)
  · rw [mul_assoc, mul_assoc, zpow_mul]
    exact ha'.zpow_right _
  · rw [mul_comm m, mul_assoc, mul_assoc, zpow_mul]
    exact hb'.zpow_right _
  · rw [mul_comm _ p, mul_assoc, zpow_mul]
    exact hc'.zpow_right _
  · rw [mul_comm _ q, zpow_mul]
    exact hd'.zpow_right _

/-- What fixes two vertices fixes those between them. -/
theorem smul_eq_of_between (hT : T.IsTree) (hadj : PreservesAdj G T) {g : G} {v w x : V}
    (hv : g • v = v) (hw : g • w = w) (hx : Between T v w x) : g • x = x := by
  have h := hx.smul hT hadj g
  rw [hv, hw] at h
  refine h.eq_of_dist_eq hT hx ?_
  conv_lhs => rw [← hv]
  exact Canon.TreePotential.dist_smul hT hadj g v x

/-- **The vertices whose stabilisers a class meets form a subtree.** -/
theorem PowerClass.Meets.of_between (hT : T.IsTree) (hadj : PreservesAdj G T) {c : PowerClass G}
    {v w x : V} (hv : c.Meets (stabilizer G v)) (hw : c.Meets (stabilizer G w))
    (hx : Between T v w x) : c.Meets (stabilizer G x) := by
  obtain ⟨h, ⟨h1, h2⟩, rfl⟩ := hv.exists_mem_inf hw
  exact ⟨h, smul_eq_of_between hT hadj h1 h2 hx, rfl⟩

/-- **Gluing.**  Functions of the classes at the vertices which agree at the ends of every edge come
from one function of the fibre classes. -/
theorem exists_eq_of_agree (hT : IsCommutativeTree G T) {E : Type*} (F : V → FibreClass G → E)
    (hF : ∀ v w, T.Adj v w → ∀ c : FibreClass G, c.1.Meets (stabilizer G v) →
      c.1.Meets (stabilizer G w) → F v c = F w c) :
    ∃! f : FibreClass G → E, ∀ v c, c.1.Meets (stabilizer G v) → f c = F v c := by
  have key : ∀ (c : FibreClass G) (n : ℕ) (v w : V), T.dist v w = n →
      c.1.Meets (stabilizer G v) → c.1.Meets (stabilizer G w) → F v c = F w c := by
    intro c n
    induction n with
    | zero => exact fun v w h _ _ => by rw [hT.isTree.connected.dist_eq_zero_iff.1 h]
    | succ n ih =>
      intro v w h hv hw
      obtain ⟨x, hx, hxd⟩ := exists_between hT.isTree v w (i := 1) (by omega)
      have hx' := hv.of_between hT.isTree hT.adj_smul hw hx
      have e : T.dist v x + T.dist x w = T.dist v w := hx
      exact (hF v x (dist_eq_one_iff_adj.1 hxd) c hv hx').trans (ih x w (by omega) hx' hw)
  choose v hv using fun c : FibreClass G => c.2.exists_meets hT
  exact ⟨fun c => F (v c) c, fun w c hw => key c _ _ _ rfl (hv c) hw,
    fun f hf => funext fun c => hf _ c (hv c)⟩

end UniversalPairing
