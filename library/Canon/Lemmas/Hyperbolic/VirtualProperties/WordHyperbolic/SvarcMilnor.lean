/-
The Švarc–Milnor lemma and word-hyperbolicity.
-/
import Canon.GroupTheory.QuasiconvexSubgroup
import Canon.GroupTheory.WordHyperbolic
import Canon.Lemmas.Geometry.Hyperbolic.Graph.MetricGraphSlim
import Canon.Lemmas.GroupTheory.CayleyGraph
import Canon.Lemmas.Hyperbolic.VirtualProperties.WordHyperbolic.GraphComparison
import Mathlib.Topology.MetricSpace.IsometricSMul

/-!
# The Švarc–Milnor lemma

Let a group `G` act by isometries on a geodesic space `X` through `φ`, let `o` be a point whose
orbit is within bounded distance of every point, and let each ball about `o` contain only
finitely many translates of `o`, counted with multiplicity.

## Main results

* `Group.exists_finite_closure_eq_top_of_orbit`: `G` is finitely generated.
* `Group.exists_dist_comparison`: for each finite generating set the orbit map of the Cayley
  graph is a quasi-isometric embedding.
* `Group.isWordHyperbolic_of_orbit`: if `X` satisfies the four-point condition then `G` is
  word-hyperbolic.
* `Subgroup.isQuasiconvex_of_orbit`: a subgroup is quasiconvex if segments between points of its
  orbit stay near the orbit.
-/

open Set SimpleGraph.MetricGraph Metric.FourPoint
open SimpleGraph (mulCayley mulCayley_adj MetricGraph Walk connected_mulCayley)

namespace Group

variable {G X : Type*} [Group G] [PseudoMetricSpace X] (φ : G →* (X ≃ᵢ X)) {o : X}

/-- The distance of two orbit points is the displacement of the quotient of the elements. -/
theorem dist_orbit_eq (o : X) (a b : G) : dist (φ a o) (φ b o) = dist o (φ (a⁻¹ * b) o) := by
  conv_lhs => rw [show b = a * (a⁻¹ * b) by group, map_mul, IsometryEquiv.mul_apply]
  exact (φ a).dist_eq _ _

/-- An element of `G` is a product of boundedly many small steps. -/
theorem exists_steps
    (hseg : ∀ a b : X, ∃ g : ℝ → X, g 0 = a ∧ g (dist a b) = b ∧
      ∀ s ∈ Icc 0 (dist a b), ∀ t ∈ Icc 0 (dist a b), dist (g s) (g t) = |s - t|)
    {D : ℝ} (hD : ∀ x : X, ∃ g : G, dist x (φ g o) ≤ D) (a b : G) :
    ∃ c : ℕ → G, ∃ n : ℕ, c 0 = a ∧ c n = b ∧ (n : ℝ) ≤ dist (φ a o) (φ b o) + 2 ∧
      ∀ i, i < n → dist o (φ ((c i)⁻¹ * c (i + 1)) o) ≤ 2 * |D| + 1 := by
  obtain ⟨f, hf0, hf1, hf⟩ := hseg (φ a o) (φ b o)
  set d := dist (φ a o) (φ b o) with hd
  set n := ⌈d⌉₊ + 1 with hn
  have hmem : ∀ k : ℕ, min (k : ℝ) d ∈ Icc 0 d := fun k =>
    ⟨le_min k.cast_nonneg dist_nonneg, min_le_right _ _⟩
  choose e he using fun k : ℕ => hD (f (min (k : ℝ) d))
  let c : ℕ → G := fun k => if k = 0 then a else if n ≤ k then b else e k
  have hc : ∀ k : ℕ, dist (f (min (k : ℝ) d)) (φ (c k) o) ≤ |D| := by
    intro k
    simp only [c]
    split_ifs with h0 h1
    · subst h0
      simp [hd, hf0]
    · have h2 : d ≤ k := (Nat.le_ceil d).trans (by exact_mod_cast (show ⌈d⌉₊ ≤ k by omega))
      simp [min_eq_right h2, hf1]
    · exact (he k).trans (le_abs_self D)
  refine ⟨c, n, rfl, by simp [c, hn], ?_, fun i _ => ?_⟩
  · rw [hn, Nat.cast_add, Nat.cast_one]
    linarith [Nat.ceil_lt_add_one (dist_nonneg : 0 ≤ d)]
  · rw [← dist_orbit_eq]
    have h1 := dist_triangle4 (φ (c i) o) (f (min (i : ℝ) d)) (f (min ((i + 1 : ℕ) : ℝ) d))
      (φ (c (i + 1)) o)
    rw [hf _ (hmem i) _ (hmem (i + 1))] at h1
    have h2 : |min (i : ℝ) d - min ((i + 1 : ℕ) : ℝ) d| ≤ 1 := by
      refine le_trans (abs_min_sub_min_le_max _ _ _ _) ?_
      simp
    linarith [hc i, hc (i + 1), dist_comm (φ (c i) o) (f (min (i : ℝ) d))]

/-- A group acting coboundedly and properly on a geodesic space is finitely generated. -/
theorem exists_finite_closure_eq_top_of_orbit
    (hseg : ∀ a b : X, ∃ g : ℝ → X, g 0 = a ∧ g (dist a b) = b ∧
      ∀ s ∈ Icc 0 (dist a b), ∀ t ∈ Icc 0 (dist a b), dist (g s) (g t) = |s - t|)
    {D : ℝ} (hD : ∀ x : X, ∃ g : G, dist x (φ g o) ≤ D)
    (hfin : ∀ r : ℝ, {g : G | dist o (φ g o) ≤ r}.Finite) :
    ∃ S : Set G, S.Finite ∧ Subgroup.closure S = ⊤ := by
  refine ⟨_, hfin (2 * |D| + 1), eq_top_iff.2 fun b _ => ?_⟩
  obtain ⟨c, n, h0, hn, -, hs⟩ := exists_steps φ hseg hD 1 b
  suffices ∀ i ≤ n, c i ∈ Subgroup.closure {g : G | dist o (φ g o) ≤ 2 * |D| + 1} by
    rw [← hn]; exact this n le_rfl
  intro i hi
  induction i with
  | zero => rw [h0]; exact one_mem _
  | succ i ih =>
    have h := mul_mem (ih (by omega)) (Subgroup.subset_closure (hs i (by omega)))
    rwa [mul_inv_cancel_left] at h

/-- The Švarc–Milnor comparison of the word distance with the distance of orbit points. -/
theorem exists_dist_comparison
    (hseg : ∀ a b : X, ∃ g : ℝ → X, g 0 = a ∧ g (dist a b) = b ∧
      ∀ s ∈ Icc 0 (dist a b), ∀ t ∈ Icc 0 (dist a b), dist (g s) (g t) = |s - t|)
    {D : ℝ} (hD : ∀ x : X, ∃ g : G, dist x (φ g o) ≤ D)
    (hfin : ∀ r : ℝ, {g : G | dist o (φ g o) ≤ r}.Finite)
    {S : Set G} (hS : S.Finite) (hgen : Subgroup.closure S = ⊤) :
    ∃ L C : ℝ, 0 ≤ L ∧ (∀ a b : G, dist (φ a o) (φ b o) ≤ L * (mulCayley S).dist a b + C) ∧
      ∀ a b : G, ((mulCayley S).dist a b : ℝ) ≤ L * dist (φ a o) (φ b o) + C := by
  have hconn := connected_mulCayley hgen
  obtain ⟨A, hA⟩ := (hS.image fun s => dist o (φ s o)).bddAbove
  obtain ⟨B, hB⟩ := ((hfin (2 * |D| + 1)).image fun g => (mulCayley S).dist 1 g).bddAbove
  refine ⟨|A| + B, 2 * B, by positivity, fun a b => ?_, fun a b => ?_⟩
  · obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist a b
    rw [← hp]
    clear hp
    have h0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
    suffices dist (φ a o) (φ b o) ≤ |A| * p.length by nlinarith [Nat.cast_nonneg (α := ℝ) p.length]
    induction p with
    | nil => simp
    | @cons u v w h p ih =>
      have h2 : dist (φ u o) (φ v o) ≤ |A| := by
        rcases ((mulCayley_adj S u v).1 h).2 with h' | h'
        · rw [dist_orbit_eq]
          exact (hA ⟨_, h', rfl⟩).trans (le_abs_self A)
        · rw [dist_comm, dist_orbit_eq]
          exact (hA ⟨_, h', rfl⟩).trans (le_abs_self A)
      rw [Walk.length_cons, Nat.cast_add, Nat.cast_one]
      linarith [dist_triangle (φ u o) (φ v o) (φ w o)]
  · obtain ⟨c, n, h0, hn, hle, hs⟩ := exists_steps φ hseg hD a b
    have hleft : ∀ u v w : G, (mulCayley S).dist (u * v) (u * w) ≤ (mulCayley S).dist v w := by
      intro u v w
      obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist v w
      let T : mulCayley S →g mulCayley S :=
        ⟨fun x => u * x, fun {x y} h => by
          rw [mulCayley_adj] at h ⊢
          simpa [mul_assoc] using h⟩
      have := SimpleGraph.dist_le (p.map T)
      rwa [Walk.length_map, hp] at this
    have hstep : ∀ i < n, (mulCayley S).dist (c i) (c (i + 1)) ≤ B := fun i hi => by
      have h1 := hleft (c i) 1 ((c i)⁻¹ * c (i + 1))
      rw [mul_one, mul_inv_cancel_left] at h1
      exact h1.trans (hB ⟨_, hs i hi, rfl⟩)
    have htot : ∀ i ≤ n, (mulCayley S).dist (c 0) (c i) ≤ i * B := by
      intro i hi
      induction i with
      | zero => simp
      | succ i ih =>
        have := hconn.dist_triangle (u := c 0) (v := c i) (w := c (i + 1))
        have := hstep i (by omega)
        have := ih (by omega)
        rw [add_mul, one_mul]
        omega
    have h1 := htot n le_rfl
    rw [h0, hn] at h1
    have h2 : ((mulCayley S).dist a b : ℝ) ≤ (n : ℝ) * B := by exact_mod_cast h1
    nlinarith [Nat.cast_nonneg (α := ℝ) B, abs_nonneg A, dist_nonneg (x := φ a o) (y := φ b o)]

/-- A group acting coboundedly and properly on a geodesic space with the four-point condition
has slim triangles in the Cayley graph of every finite generating set. -/
theorem exists_isSlimHyperbolic_of_orbit {δ : ℝ}
    (hδ : ∀ x y z w : X, dist x z + dist y w ≤
      max (dist x y + dist z w) (dist x w + dist y z) + δ) (hδ0 : 0 ≤ δ)
    (hseg : ∀ a b : X, ∃ g : ℝ → X, g 0 = a ∧ g (dist a b) = b ∧
      ∀ s ∈ Icc 0 (dist a b), ∀ t ∈ Icc 0 (dist a b), dist (g s) (g t) = |s - t|)
    {D : ℝ} (hD : ∀ x : X, ∃ g : G, dist x (φ g o) ≤ D)
    (hfin : ∀ r : ℝ, {g : G | dist o (φ g o) ≤ r}.Finite)
    {S : Set G} (hS : S.Finite) (hgen : Subgroup.closure S = ⊤) :
    ∃ k : ℝ, EMetric.IsSlimHyperbolic (MetricGraph (mulCayley S)) k := by
  obtain ⟨L, C, hL, hup, hlow⟩ := exists_dist_comparison φ hseg hD hfin hS hgen
  obtain ⟨k, hk⟩ := exists_isCentredHyperbolic_of_comparison hδ hδ0 hseg
    (connected_mulCayley hgen) hL hup hlow
  exact ⟨_, isSlimHyperbolic_of_isCentredHyperbolic hk⟩

/-- A group acting coboundedly and properly on a geodesic space with the four-point condition is
word-hyperbolic. -/
theorem isWordHyperbolic_of_orbit {δ : ℝ}
    (hδ : ∀ x y z w : X, dist x z + dist y w ≤
      max (dist x y + dist z w) (dist x w + dist y z) + δ) (hδ0 : 0 ≤ δ)
    (hseg : ∀ a b : X, ∃ g : ℝ → X, g 0 = a ∧ g (dist a b) = b ∧
      ∀ s ∈ Icc 0 (dist a b), ∀ t ∈ Icc 0 (dist a b), dist (g s) (g t) = |s - t|)
    {D : ℝ} (hD : ∀ x : X, ∃ g : G, dist x (φ g o) ≤ D)
    (hfin : ∀ r : ℝ, {g : G | dist o (φ g o) ≤ r}.Finite) :
    Group.IsWordHyperbolic G := by
  obtain ⟨S, hS, hgen⟩ := exists_finite_closure_eq_top_of_orbit φ hseg hD hfin
  exact ⟨S, hS, hgen, exists_isSlimHyperbolic_of_orbit φ hδ hδ0 hseg hD hfin hS hgen⟩

end Group

/-- Quasiconvexity through an orbit: if the group acts coboundedly and properly on a geodesic
space with the four-point condition and every segment between two points of the orbit of the
subgroup stays within `K` of that orbit, the subgroup is quasiconvex for every finite generating
set. -/
theorem Subgroup.isQuasiconvex_of_orbit {G X : Type*} [Group G] [PseudoMetricSpace X]
    (φ : G →* (X ≃ᵢ X)) {o : X} {δ : ℝ}
    (hδ : ∀ x y z w : X, dist x z + dist y w ≤
      max (dist x y + dist z w) (dist x w + dist y z) + δ) (hδ0 : 0 ≤ δ)
    (hseg : ∀ a b : X, ∃ g : ℝ → X, g 0 = a ∧ g (dist a b) = b ∧
      ∀ s ∈ Icc 0 (dist a b), ∀ t ∈ Icc 0 (dist a b), dist (g s) (g t) = |s - t|)
    {D : ℝ} (hD : ∀ x : X, ∃ g : G, dist x (φ g o) ≤ D)
    (hfin : ∀ r : ℝ, {g : G | dist o (φ g o) ≤ r}.Finite)
    {S : Set G} (hS : S.Finite) (hgen : Subgroup.closure S = ⊤) {H : Subgroup G} {K : ℝ}
    (hH : ∀ a ∈ H, ∀ b ∈ H, ∀ g : ℝ → X, g 0 = φ a o → g (dist (φ a o) (φ b o)) = φ b o →
      (∀ s ∈ Icc 0 (dist (φ a o) (φ b o)), ∀ t ∈ Icc 0 (dist (φ a o) (φ b o)),
        dist (g s) (g t) = |s - t|) →
      ∀ t ∈ Icc 0 (dist (φ a o) (φ b o)), ∃ h ∈ H, dist (g t) (φ h o) ≤ K) :
    H.IsQuasiconvex S := by
  obtain ⟨L, C, hL, hup, hlow⟩ := Group.exists_dist_comparison φ hseg hD hfin hS hgen
  have hconn := connected_mulCayley hgen
  obtain ⟨R, hR⟩ := exists_shadow_segment hδ hδ0 hseg hconn hL hup hlow
  refine ⟨1 + |L * (R + K) + C|, fun a ha b hb γ ℓ hγ t ht => ?_⟩
  obtain ⟨hℓ, h0, hℓb, hiso⟩ := hγ
  obtain ⟨w, hw⟩ := exists_edist_ofVertex_le_one (γ t)
  -- the nearby vertex lies on a walk that is at most `6` longer than a geodesic
  have d0 := hiso 0 ⟨le_rfl, hℓ⟩ ℓ ⟨hℓ, le_rfl⟩
  have d1 := hiso 0 ⟨le_rfl, hℓ⟩ t ht
  have d2 := hiso t ht ℓ ⟨hℓ, le_rfl⟩
  rw [h0, hℓb, zero_sub, abs_neg, abs_of_nonneg hℓ] at d0
  rw [h0, zero_sub, abs_neg, abs_of_nonneg ht.1] at d1
  rw [hℓb, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 ht.2)] at d2
  have e0 := abs_dist_sub_le hconn hℓ (a := a) (b := b) (by simp) (by simp) d0
  have e1 := abs_dist_sub_le hconn ht.1 (a := a) (by simp) hw d1
  have e2 := abs_dist_sub_le hconn (sub_nonneg.2 ht.2) (b := b) hw (by simp) d2
  rw [abs_le] at e0 e1 e2
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist a w
  obtain ⟨q, hq⟩ := hconn.exists_walk_length_eq_dist w b
  have hlen : (p.append q).length ≤ (mulCayley S).dist a b + 6 := by
    rw [Walk.length_append, hp, hq]
    exact_mod_cast (by linarith : ((mulCayley S).dist a w : ℝ) + (mulCayley S).dist w b ≤
      (mulCayley S).dist a b + 6)
  obtain ⟨g, hg0, hg1, hg⟩ := hseg (φ a o) (φ b o)
  obtain ⟨s, hs, hsd⟩ := (hR a b _ hlen g hg0 hg1 hg).2 w
    (by rw [Walk.mem_support_append_iff]; exact Or.inl p.end_mem_support)
  obtain ⟨h, hh, hhd⟩ := hH a ha b hb g hg0 hg1 hg s hs
  refine ⟨h, hh, (edist_triangle _ (ofVertex w) _).trans ?_⟩
  rw [ENNReal.ofReal_add zero_le_one (abs_nonneg _), ENNReal.ofReal_one]
  refine add_le_add hw ?_
  rw [edist_ofVertex hconn, ← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ((hlow w h).trans (le_trans ?_ (le_abs_self _)))
  have := dist_triangle (φ w o) (g s) (φ h o)
  nlinarith
