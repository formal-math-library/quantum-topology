/-
Geodesic walks and quasiconvex subgroups in Cayley graphs.
-/
import Canon.GroupTheory.QuasiconvexSubgroup
import Canon.Lemmas.GroupTheory.CayleyGraph
import Canon.Lemmas.Geometry.Hyperbolic.Graph.CentredIso
import Canon.Lemmas.Geometry.Hyperbolic.Graph.CentredOfSlim
import Canon.Lemmas.Geometry.Hyperbolic.Graph.MetricGraphSlim

/-!
# Geodesic walks and quasiconvex subgroups

* Left translations preserve the word distance and balls are finite for a finite generating set.
* In a hyperbolic graph a vertex of a geodesic that is far from both ends is near every geodesic
  whose ends are near those of the first.
* Quasiconvexity of a subgroup is the condition that geodesic walks between its elements stay
  within a bounded distance of it.
-/

namespace SimpleGraph

variable {V : Type*} {Γ : SimpleGraph V}

/-- In a hyperbolic graph each side of a geodesic quadrilateral is near the union of the other
three. -/
theorem IsCentredHyperbolic.exists_near_quadrilateral {k : ℝ} (h : Γ.IsCentredHyperbolic k)
    {a a' b b' : V} (p : Γ.Walk a b) (l : Γ.Walk a a') (p' : Γ.Walk a' b') (r : Γ.Walk b b')
    (hp : p.length = Γ.dist a b) (hl : l.length = Γ.dist a a') (hp' : p'.length = Γ.dist a' b')
    (hr : r.length = Γ.dist b b') {v : V} (hv : v ∈ p.support) :
    ∃ w, (w ∈ l.support ∨ w ∈ p'.support ∨ w ∈ r.support) ∧ Γ.dist v w ≤ 14 * ⌊k⌋₊ := by
  obtain ⟨hG, hc⟩ := h
  have hk : ∀ (x y z : V) (p : Γ.Walk x y) (q : Γ.Walk x z) (r : Γ.Walk y z),
      p.length = Γ.dist x y → q.length = Γ.dist x z → r.length = Γ.dist y z →
      ∃ c, (∃ u ∈ p.support, Γ.dist c u ≤ ⌊k⌋₊) ∧ (∃ v ∈ q.support, Γ.dist c v ≤ ⌊k⌋₊) ∧
        ∃ w ∈ r.support, Γ.dist c w ≤ ⌊k⌋₊ := by
    intro x y z p q r hp hq hr
    obtain ⟨c, ⟨u, hu, hcu⟩, ⟨w, hw, hcw⟩, ⟨v, hv, hcv⟩⟩ := hc x y z p r q.reverse hp hr
      (by rw [Walk.length_reverse, hq, dist_comm])
    exact ⟨c, ⟨u, hu, Nat.le_floor hcu⟩, ⟨v, by simpa using hv, Nat.le_floor hcv⟩,
      ⟨w, hw, Nat.le_floor hcw⟩⟩
  obtain ⟨d, hd⟩ := hG.exists_walk_length_eq_dist a b'
  obtain ⟨u, hu, huv⟩ := exists_dist_le_union_of_centred hG hk p d r hp hd hr hv
  rcases hu with hu | hu
  · obtain ⟨w, hw, hwu⟩ := exists_dist_le_union_of_centred hG hk d l p'.reverse hd hl
      (by rw [Walk.length_reverse, hp', dist_comm]) hu
    refine ⟨w, hw.imp id fun hw => Or.inl (by simpa using hw), ?_⟩
    have := hG.dist_triangle (u := v) (v := u) (w := w)
    omega
  · exact ⟨u, Or.inr (Or.inr hu), by omega⟩

/-- A vertex of a geodesic that is far from both ends is near every geodesic with ends near
theirs. -/
theorem IsCentredHyperbolic.exists_near_opposite {k : ℝ} (h : Γ.IsCentredHyperbolic k)
    {a a' b b' : V} (p : Γ.Walk a b) (p' : Γ.Walk a' b')
    (hp : p.length = Γ.dist a b) (hp' : p'.length = Γ.dist a' b') {v : V} (hv : v ∈ p.support)
    (ha : Γ.dist a a' + 14 * ⌊k⌋₊ < Γ.dist v a) (hb : Γ.dist b b' + 14 * ⌊k⌋₊ < Γ.dist v b) :
    ∃ w ∈ p'.support, Γ.dist v w ≤ 14 * ⌊k⌋₊ := by
  classical
  have hG := h.1
  obtain ⟨l, hl⟩ := hG.exists_walk_length_eq_dist a a'
  obtain ⟨r, hr⟩ := hG.exists_walk_length_eq_dist b b'
  obtain ⟨w, hw, hwv⟩ := h.exists_near_quadrilateral p l p' r hp hl hp' hr hv
  rcases hw with hw | hw | hw
  · have h1 := (dist_le (l.takeUntil w hw)).trans (l.length_takeUntil_le_length hw)
    have h2 := hG.dist_triangle (u := v) (v := w) (w := a)
    rw [Γ.dist_comm (u := w)] at h2
    omega
  · exact ⟨w, hw, hwv⟩
  · have h1 := (dist_le (r.takeUntil w hw)).trans (r.length_takeUntil_le_length hw)
    have h2 := hG.dist_triangle (u := v) (v := w) (w := b)
    rw [Γ.dist_comm (u := w)] at h2
    omega

section Cayley

variable {G : Type*} [Group G] {S : Set G}

/-- The left translation by an element is an automorphism of the Cayley graph. -/
def mulCayleyTranslate (S : Set G) (g : G) : mulCayley S ≃g mulCayley S where
  toEquiv := Equiv.mulLeft g
  map_rel_iff' := by simp

/-- Left translations preserve the word distance. -/
theorem dist_mulCayley_mul_left (hS : Subgroup.closure S = ⊤) (g a b : G) :
    (mulCayley S).dist (g * a) (g * b) = (mulCayley S).dist a b :=
  (mulCayleyTranslate S g).dist_apply (connected_mulCayley hS) a b

/-- The word distance depends on the quotient of the two elements. -/
theorem dist_mulCayley_eq_dist_one (hS : Subgroup.closure S = ⊤) (a b : G) :
    (mulCayley S).dist a b = (mulCayley S).dist 1 (a⁻¹ * b) := by
  rw [← dist_mulCayley_mul_left hS a⁻¹ a b, inv_mul_cancel]

/-- Balls of a Cayley graph for a finite generating set are finite. -/
theorem finite_setOf_dist_mulCayley_le (hS : Subgroup.closure S = ⊤) (hfin : S.Finite) (g : G)
    (n : ℕ) : {x : G | (mulCayley S).dist g x ≤ n}.Finite := by
  induction n generalizing g with
  | zero =>
    refine (Set.finite_singleton g).subset fun x hx => ?_
    exact ((connected_mulCayley hS).dist_eq_zero_iff.1 (Nat.le_zero.1 hx)).symm
  | succ n ih =>
    refine ((Set.finite_singleton g).union
      ((hfin.union hfin.inv).biUnion fun s _ => ih (g * s))).subset fun x hx => ?_
    rcases eq_or_ne g x with rfl | hne
    · exact Or.inl rfl
    obtain ⟨p, hp⟩ := (connected_mulCayley hS).exists_walk_length_eq_dist g x
    cases p with
    | nil => exact absurd rfl hne
    | @cons _ y _ hadj p =>
      refine Or.inr (Set.mem_iUnion₂.2 ⟨g⁻¹ * y, ?_, ?_⟩)
      · rcases ((mulCayley_adj S g y).1 hadj).2 with h' | h'
        · exact Or.inl h'
        · exact Or.inr (by simpa using h')
      · rw [Set.mem_ofPred_eq, mul_inv_cancel_left]
        rw [Walk.length_cons] at hp
        have := dist_le p
        simp only [Set.mem_ofPred_eq] at hx
        omega

end Cayley

end SimpleGraph

namespace Subgroup

open SimpleGraph

variable {G : Type*} [Group G] {S : Set G} {H : Subgroup G}

/-- Geodesic walks between elements of a quasiconvex subgroup stay within a bounded distance
of it. -/
theorem IsQuasiconvex.exists_walk_bound (hS : closure S = ⊤) (h : H.IsQuasiconvex S) :
    ∃ κ : ℕ, ∀ a ∈ H, ∀ b ∈ H, ∀ p : (mulCayley S).Walk a b, p.length = (mulCayley S).dist a b →
      ∀ v ∈ p.support, ∃ x ∈ H, (mulCayley S).dist v x ≤ κ := by
  obtain ⟨κ, hκ⟩ := h
  refine ⟨⌈κ⌉₊, fun a ha b hb p hp v hv => ?_⟩
  obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hv
  obtain ⟨α, hα, hαi⟩ := MetricGraph.exists_isGeodesic_through (connected_mulCayley hS) p hp hi
  obtain ⟨x, hx, hd⟩ := hκ a ha b hb α _ hα i ⟨Nat.cast_nonneg _, Nat.cast_le.2 hi⟩
  refine ⟨x, hx, ?_⟩
  rw [hαi, MetricGraph.edist_ofVertex (connected_mulCayley hS), ← ENNReal.ofReal_natCast] at hd
  have h2 := hd.trans (ENNReal.ofReal_le_ofReal (Nat.le_ceil κ))
  rw [ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _)] at h2
  exact_mod_cast h2

/-- In a hyperbolic Cayley graph a subgroup is quasiconvex when, for each two of its elements,
some geodesic walk between them stays within a bounded distance of it. -/
theorem isQuasiconvex_of_walk_bound {k : ℝ} (hk : (mulCayley S).IsCentredHyperbolic k) (κ : ℕ)
    (h : ∀ a ∈ H, ∀ b ∈ H, ∃ p : (mulCayley S).Walk a b, p.length = (mulCayley S).dist a b ∧
      ∀ v ∈ p.support, ∃ x ∈ H, (mulCayley S).dist v x ≤ κ) :
    H.IsQuasiconvex S := by
  obtain ⟨hG, hc⟩ := hk
  have hk : ∀ (x y z : G) (p : (mulCayley S).Walk x y) (q : (mulCayley S).Walk x z)
      (r : (mulCayley S).Walk y z),
      p.length = (mulCayley S).dist x y → q.length = (mulCayley S).dist x z →
      r.length = (mulCayley S).dist y z →
      ∃ c, (∃ u ∈ p.support, (mulCayley S).dist c u ≤ ⌊k⌋₊) ∧
        (∃ v ∈ q.support, (mulCayley S).dist c v ≤ ⌊k⌋₊) ∧
        ∃ w ∈ r.support, (mulCayley S).dist c w ≤ ⌊k⌋₊ := by
    intro x y z p q r hp hq hr
    obtain ⟨c, ⟨u, hu, hcu⟩, ⟨w, hw, hcw⟩, ⟨v, hv, hcv⟩⟩ := hc x y z p r q.reverse hp hr
      (by rw [Walk.length_reverse, hq, SimpleGraph.dist_comm])
    exact ⟨c, ⟨u, hu, Nat.le_floor hcu⟩, ⟨v, by simpa using hv, Nat.le_floor hcv⟩,
      ⟨w, hw, Nat.le_floor hcw⟩⟩
  refine ⟨((4 * ⌊k⌋₊ + 3 + κ + 1 : ℕ) : ℝ), fun a ha b hb γ L hγ t ht => ?_⟩
  obtain ⟨p, hp, hpv⟩ := h a ha b hb
  obtain ⟨w, hw⟩ := MetricGraph.exists_edist_ofVertex_le_one (γ t)
  obtain ⟨-, -, i, hi, hwi⟩ := MetricGraph.exists_shadow hG hk hγ (a := a) (b := b) (by simp)
    (by simp) p hp ht hw
  obtain ⟨x, hx, hxd⟩ := hpv _ (p.getVert_mem_support i)
  refine ⟨x, hx, (PseudoEMetricSpace.edist_triangle _ (MetricGraph.ofVertex w) _).trans ?_⟩
  have hwx := hG.dist_triangle (u := w) (v := p.getVert i) (w := x)
  rw [MetricGraph.edist_ofVertex hG, ENNReal.ofReal_natCast]
  refine (add_le_add hw (Nat.cast_le.2 (by omega :
    (mulCayley S).dist w x ≤ 4 * ⌊k⌋₊ + 3 + κ))).trans (le_of_eq ?_)
  push_cast
  ring

end Subgroup
