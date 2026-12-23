/-
Quasiconvex subgroups of word-hyperbolic groups acting on graphs.
-/
import Canon.GroupTheory.QuasiconvexSubgroup
import Canon.Lemmas.Geometry.Hyperbolic.SlimFourPoint
import Canon.Lemmas.GroupTheory.WordHyperbolicCriteria
import Canon.Lemmas.Hyperbolic.VirtualProperties.WordHyperbolic.GraphComparison
import Mathlib.Algebra.Group.Action.Basic

/-!
# Quasiconvexity transferred to a graph

Let a group `G` map to the vertices of a connected graph `Γ` by a quasi-isometric embedding for
the word metric, so that geodesic edge-paths between image points stay near the image.  If `G` is
word-hyperbolic and `H` is quasiconvex, the Morse lemma keeps the geodesic edge-paths of `Γ`
between image points of `H` near the image of `H`.

## Main results

* `Group.IsWordHyperbolic.exists_fourPoint`: the Cayley graph of every finite generating set
  satisfies the four-point condition.
* `Group.exists_orbit_comparison`: the discrete Švarc–Milnor lemma.
* `Subgroup.IsQuasiconvex.exists_near_image`: the transfer along a map.
* `Subgroup.IsQuasiconvex.exists_near_orbit`: the transfer along an action on a graph.
* `Subgroup.IsQuasiconvex.of_near_image`, `of_near_orbit`: the converses.
* `Subgroup.IsQuasiconvex.of_generators`: in a word-hyperbolic group quasiconvexity does not
  depend on the finite generating set.
-/

open Set SimpleGraph.MetricGraph
open SimpleGraph (mulCayley mulCayley_adj MetricGraph Walk connected_mulCayley)

/-- The realisation of a connected graph has finite distances. -/
theorem SimpleGraph.MetricGraph.edist_ne_top {V : Type*} {Γ : SimpleGraph V} (hΓ : Γ.Connected)
    (p q : MetricGraph Γ) : EDist.edist p q ≠ ⊤ := by
  obtain ⟨γ, L, hL, h0, h1, h⟩ := exists_isGeodesic hΓ p q
  rw [← h0, ← h1, h 0 ⟨le_rfl, hL⟩ L ⟨hL, le_rfl⟩]
  exact ENNReal.ofReal_ne_top

namespace Group

variable {G : Type*} [Group G]

/-- Left translation does not increase word distances. -/
theorem dist_mulCayley_mul_le {S : Set G} (hS : Subgroup.closure S = ⊤) (u v w : G) :
    (mulCayley S).dist (u * v) (u * w) ≤ (mulCayley S).dist v w := by
  obtain ⟨p, hp⟩ := (connected_mulCayley hS).exists_walk_length_eq_dist v w
  let T : mulCayley S →g mulCayley S :=
    ⟨fun x => u * x, fun {x y} h => by
      rw [mulCayley_adj] at h ⊢
      simpa [mul_assoc] using h⟩
  have := SimpleGraph.dist_le (p.map T)
  rwa [Walk.length_map, hp] at this

/-- A map of vertices that moves at most `B` along an edge moves at most `B` times the
distance. -/
theorem _root_.SimpleGraph.Connected.dist_map_le {V W : Type*} {Γ : SimpleGraph V}
    {Δ : SimpleGraph W} (hΓ : Γ.Connected) (hΔ : Δ.Connected) (f : V → W) {B : ℕ}
    (hf : ∀ a b, Γ.Adj a b → Δ.dist (f a) (f b) ≤ B) (a b : V) :
    Δ.dist (f a) (f b) ≤ B * Γ.dist a b := by
  obtain ⟨p, hp⟩ := hΓ.exists_walk_length_eq_dist a b
  rw [← hp]
  clear hp
  induction p with
  | nil => simp
  | @cons u v w h p ih =>
    refine hΔ.dist_triangle.trans (le_of_le_of_eq (add_le_add (hf u v h) ih) ?_)
    rw [Walk.length_cons]
    ring

/-- Word lengths of two finite generating sets bound each other linearly. -/
theorem exists_dist_le_mul_dist {S T : Set G} (hS : S.Finite) (hSg : Subgroup.closure S = ⊤)
    (hTg : Subgroup.closure T = ⊤) :
    ∃ B : ℕ, ∀ a b : G, (mulCayley T).dist a b ≤ B * (mulCayley S).dist a b := by
  obtain ⟨B, hB⟩ := (hS.image fun s => (mulCayley T).dist 1 s).bddAbove
  refine ⟨B, (connected_mulCayley hSg).dist_map_le (connected_mulCayley hTg) id fun a b h => ?_⟩
  simp only [id]
  rcases ((mulCayley_adj S a b).1 h).2 with h' | h'
  · have h1 := dist_mulCayley_mul_le hTg a 1 (a⁻¹ * b)
    rw [mul_one, mul_inv_cancel_left] at h1
    exact h1.trans (hB ⟨_, h', rfl⟩)
  · have h1 := dist_mulCayley_mul_le hTg b 1 (b⁻¹ * a)
    rw [mul_one, mul_inv_cancel_left] at h1
    rw [SimpleGraph.dist_comm]
    exact h1.trans (hB ⟨_, h', rfl⟩)

/-- In a word-hyperbolic group the Cayley graph of every finite generating set has slim
triangles. -/
theorem IsWordHyperbolic.exists_isSlimHyperbolic (hG : IsWordHyperbolic G) {S : Set G}
    (hS : S.Finite) (hSg : Subgroup.closure S = ⊤) :
    ∃ δ : ℝ, EMetric.IsSlimHyperbolic (MetricGraph (mulCayley S)) δ := by
  obtain ⟨T, hT, hTg, δ, hδ⟩ := hG
  have hTc := connected_mulCayley hTg
  let _ := PseudoEMetricSpace.toPseudoMetricSpace (edist_ne_top hTc)
  obtain ⟨η, hη0, hη⟩ := EMetric.IsSlimHyperbolic.exists_fourPoint hδ
  obtain ⟨B, hB⟩ := exists_dist_le_mul_dist hS hSg hTg
  obtain ⟨C, hC⟩ := exists_dist_le_mul_dist hT hTg hSg
  have hd : ∀ a b : G, Dist.dist (ofVertex a : MetricGraph (mulCayley T)) (ofVertex b)
      = ((mulCayley T).dist a b : ℝ) := fun a b => by
    rw [dist_edist, edist_ofVertex hTc, ENNReal.toReal_natCast]
  obtain ⟨k, hk⟩ := Metric.FourPoint.exists_isCentredHyperbolic_of_comparison
    (G := mulCayley S) (f := fun g => (ofVertex g : MetricGraph (mulCayley T))) (C := 0)
    (L := (B + C : ℕ)) hη hη0 (EMetric.IsSlimHyperbolic.exists_segment hδ)
    (connected_mulCayley hSg) (Nat.cast_nonneg _)
    (fun a b => by
      rw [hd, add_zero]
      exact_mod_cast (hB a b).trans (Nat.mul_le_mul_right _ (Nat.le_add_right B C)))
    (fun a b => by
      rw [hd, add_zero]
      exact_mod_cast (hC a b).trans (Nat.mul_le_mul_right _ (Nat.le_add_left C B)))
  exact ⟨_, isSlimHyperbolic_of_isCentredHyperbolic hk⟩

/-- The realisation of the Cayley graph of a word-hyperbolic group for any finite generating set
satisfies the four-point condition. -/
theorem IsWordHyperbolic.exists_fourPoint (hG : IsWordHyperbolic G) {S : Set G}
    (hS : S.Finite) (hSg : Subgroup.closure S = ⊤) :
    let _ := PseudoEMetricSpace.toPseudoMetricSpace
      (edist_ne_top (connected_mulCayley (S := S) hSg))
    ∃ η : ℝ, 0 ≤ η ∧ ∀ x y z w : MetricGraph (mulCayley S),
      Dist.dist x z + Dist.dist y w ≤
        max (Dist.dist x y + Dist.dist z w) (Dist.dist x w + Dist.dist y z) + η := by
  intro _
  obtain ⟨δ, hδ⟩ := hG.exists_isSlimHyperbolic hS hSg
  exact EMetric.IsSlimHyperbolic.exists_fourPoint hδ

/-- The discrete Švarc–Milnor lemma: for a group acting on a connected graph, the orbit map of a
vertex is a quasi-isometric embedding when finitely many elements move it a short way and the
geodesics between points of the orbit stay near the orbit. -/
theorem exists_orbit_comparison {V : Type*} [MulAction G V] {Γ : SimpleGraph V}
    (hΓ : Γ.Connected) (hadj : ∀ (g : G) u v, Γ.Adj u v → Γ.Adj (g • u) (g • v)) (o : V) {D : ℕ}
    (hnear : ∀ (a b : G) (p : Γ.Walk (a • o) (b • o)), p.length = Γ.dist (a • o) (b • o) →
      ∀ v ∈ p.support, ∃ g : G, Γ.dist v (g • o) ≤ D)
    (hfin : ∀ n : ℕ, {g : G | Γ.dist o (g • o) ≤ n}.Finite)
    {S : Set G} (hS : S.Finite) (hSg : Subgroup.closure S = ⊤) :
    ∃ L C : ℕ, ∀ a b : G, Γ.dist (a • o) (b • o) ≤ L * (mulCayley S).dist a b + C ∧
      (mulCayley S).dist a b ≤ L * Γ.dist (a • o) (b • o) + C := by
  have hmove : ∀ (g : G) u v, Γ.dist (g • u) (g • v) ≤ Γ.dist u v := fun g u v => by
    simpa using hΓ.dist_map_le hΓ (g • ·) (B := 1)
      (fun x y h => (SimpleGraph.dist_eq_one_iff_adj.2 (hadj g x y h)).le) u v
  obtain ⟨A, hA⟩ := (hS.image fun s => Γ.dist o (s • o)).bddAbove
  obtain ⟨B, hB⟩ := ((hfin (2 * D + 1)).image fun g => (mulCayley S).dist 1 g).bddAbove
  have hup : ∀ a b : G, Γ.dist (a • o) (b • o) ≤ A * (mulCayley S).dist a b := by
    refine (connected_mulCayley hSg).dist_map_le hΓ (· • o) fun a b h => ?_
    rcases ((mulCayley_adj S a b).1 h).2 with h' | h'
    · have h1 := hmove a o ((a⁻¹ * b) • o)
      rw [smul_smul, mul_inv_cancel_left] at h1
      exact h1.trans (hA ⟨_, h', rfl⟩)
    · have h1 := hmove b o ((b⁻¹ * a) • o)
      rw [smul_smul, mul_inv_cancel_left] at h1
      rw [SimpleGraph.dist_comm]
      exact h1.trans (hA ⟨_, h', rfl⟩)
  have hstep : ∀ a b : G, Γ.dist (a • o) (b • o) ≤ 2 * D + 1 → (mulCayley S).dist a b ≤ B := by
    intro a b h
    have h1 := dist_mulCayley_mul_le hSg a 1 (a⁻¹ * b)
    rw [mul_one, mul_inv_cancel_left] at h1
    refine h1.trans (hB ⟨_, ?_, rfl⟩)
    have h2 := hmove a⁻¹ (a • o) (b • o)
    rw [inv_smul_smul, smul_smul] at h2
    exact h2.trans h
  refine ⟨A + B, 2 * B, fun a b => ⟨?_, ?_⟩⟩
  · exact (hup a b).trans ((Nat.mul_le_mul_right _ (Nat.le_add_right A B)).trans
      (Nat.le_add_right _ _))
  obtain ⟨p, hp⟩ := hΓ.exists_walk_length_eq_dist (a • o) (b • o)
  choose e he using fun i => hnear a b p hp _ (p.getVert_mem_support i)
  -- consecutive chosen elements are at most `B` apart, and the first is at most `B` from `a`
  have hchain : ∀ i ≤ p.length, (mulCayley S).dist a (e i) ≤ B * i + B := by
    intro i hi
    induction i with
    | zero =>
      refine le_of_le_of_eq (hstep _ _ ?_) (by simp)
      have := he 0
      rw [Walk.getVert_zero] at this
      omega
    | succ i ih =>
      refine ((connected_mulCayley hSg).dist_triangle (v := e i)).trans ?_
      have h1 : (mulCayley S).dist (e i) (e (i + 1)) ≤ B := hstep _ _ (by
        have h2 := hΓ.dist_triangle (u := e i • o) (v := p.getVert i) (w := e (i + 1) • o)
        have h3 := hΓ.dist_triangle (u := p.getVert i) (v := p.getVert (i + 1))
          (w := e (i + 1) • o)
        have h4 := he i
        rw [SimpleGraph.dist_comm] at h4
        have := he (i + 1)
        rw [SimpleGraph.dist_eq_one_iff_adj.2 (p.adj_getVert_succ (show i < p.length by omega))]
          at h3
        omega)
      have := ih (by omega)
      rw [Nat.mul_succ]
      omega
  have hlast : (mulCayley S).dist (e p.length) b ≤ B := hstep _ _ (by
    have := he p.length
    rw [Walk.getVert_length, SimpleGraph.dist_comm] at this
    omega)
  refine ((connected_mulCayley hSg).dist_triangle (v := e p.length)).trans ?_
  have h1 := hchain _ le_rfl
  rw [← hp, add_mul]
  omega

end Group

/-- Let `f` map a word-hyperbolic group to the vertices of a graph by a quasi-isometric embedding,
with geodesics between image points near the image.  A geodesic edge-path between two image
points and a geodesic of the Cayley graph between the two elements shadow each other. -/
theorem Group.IsWordHyperbolic.exists_shadow {G : Type*} [Group G] {S : Set G}
    (hG : Group.IsWordHyperbolic G) (hS : S.Finite) (hSg : Subgroup.closure S = ⊤)
    {V : Type*} {Γ : SimpleGraph V} (hΓ : Γ.Connected) (f : G → V) {L C D : ℕ}
    (hup : ∀ a b, Γ.dist (f a) (f b) ≤ L * (mulCayley S).dist a b + C)
    (hlow : ∀ a b, (mulCayley S).dist a b ≤ L * Γ.dist (f a) (f b) + C)
    (hnear : ∀ (a b : G) (p : Γ.Walk (f a) (f b)), p.length = Γ.dist (f a) (f b) →
      ∀ v ∈ p.support, ∃ g : G, Γ.dist v (f g) ≤ D) :
    ∃ R : ℕ, ∀ (a b : G) (p : Γ.Walk (f a) (f b)), p.length = Γ.dist (f a) (f b) →
      ∀ (γ : ℝ → MetricGraph (mulCayley S)) (ℓ : ℝ),
        EMetric.IsGeodesic γ ℓ (ofVertex a) (ofVertex b) →
        (∀ t ∈ Icc 0 ℓ, ∃ v ∈ p.support, ∃ g : G, Γ.dist v (f g) ≤ D ∧
          EDist.edist (γ t) (ofVertex g) ≤ ENNReal.ofReal R) ∧
        ∀ v ∈ p.support, ∃ g : G, Γ.dist v (f g) ≤ D ∧ ∃ t ∈ Icc 0 ℓ,
          EDist.edist (γ t) (ofVertex g) ≤ ENNReal.ofReal R := by
  classical
  have hc := connected_mulCayley hSg
  let _ := PseudoEMetricSpace.toPseudoMetricSpace (edist_ne_top hc)
  obtain ⟨δ, hδ⟩ := hG.exists_isSlimHyperbolic hS hSg
  obtain ⟨η, hη0, hη⟩ := EMetric.IsSlimHyperbolic.exists_fourPoint hδ
  have hd : ∀ a b : G, Dist.dist (ofVertex a : MetricGraph (mulCayley S)) (ofVertex b)
      = ((mulCayley S).dist a b : ℝ) := fun a b => by
    rw [dist_edist, edist_ofVertex hc, ENNReal.toReal_natCast]
  obtain ⟨R, hR⟩ := Metric.FourPoint.exists_morse_bound hη hη0
    (EMetric.IsSlimHyperbolic.exists_segment hδ) ((L * (2 * D + 1) + C : ℕ) : ℝ)
    (L := (L : ℝ)) (C := ((C + 2 * D : ℕ) : ℝ)) L.cast_nonneg
  refine ⟨⌈R⌉₊ + C, fun a b p hp γ ℓ hγ => ?_⟩
  have hto : ∀ {x y : MetricGraph (mulCayley S)} {r : ℝ}, r ≤ ((⌈R⌉₊ + C : ℕ) : ℝ) →
      Dist.dist x y ≤ r → EDist.edist x y ≤ ENNReal.ofReal ((⌈R⌉₊ + C : ℕ) : ℝ) := fun hr h => by
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (h.trans hr)
  have hR' : R ≤ ((⌈R⌉₊ + C : ℕ) : ℝ) :=
    (Nat.le_ceil R).trans (Nat.cast_le.2 (Nat.le_add_right _ _))
  obtain rfl := hγ.length_eq_dist
  rcases Nat.eq_zero_or_pos p.length with h0 | h0
  · -- the two elements have the same image, hence are at most `C` apart
    have hab : (mulCayley S).dist a b ≤ C := by
      have := hlow a b
      rw [← hp, h0, mul_zero, zero_add] at this
      exact this
    refine ⟨fun t ht => ⟨f a, p.start_mem_support, a, by simp, ?_⟩, fun v hv => ?_⟩
    · refine hto (r := t) ?_ (le_of_eq ?_)
      · refine ht.2.trans ?_
        rw [hd]
        exact Nat.cast_le.2 (hab.trans (Nat.le_add_left _ _))
      · rw [dist_comm]
        conv_lhs => rw [← hγ.2.1]
        rw [hγ.dist_apply ⟨le_rfl, hγ.1⟩ ht, zero_sub, abs_neg, abs_of_nonneg ht.1]
    · obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hv
      refine ⟨a, by simp [show i = 0 by omega], 0, ⟨le_rfl, hγ.1⟩, ?_⟩
      rw [hγ.2.1, edist_self]
      exact zero_le
  choose e he using fun i => hnear a b p hp _ (p.getVert_mem_support i)
  -- the chain of elements of the group along the path, with the true ends
  let c : ℕ → G := fun i => if i = 0 then a else if p.length ≤ i then b else e i
  have hcd : ∀ i, Γ.dist (p.getVert i) (f (c i)) ≤ D := fun i => by
    simp only [c]
    split_ifs with h1 h2
    · simp [h1]
    · simp [p.getVert_of_length_le h2]
    · exact he i
  have hc0 : c 0 = a := if_pos rfl
  have hcn : c p.length = b := by simp [c, h0.ne']
  have hgap : ∀ i j, i ≤ j → j ≤ p.length →
      Γ.dist (f (c i)) (f (c j)) ≤ (j - i) + 2 * D ∧
        j - i ≤ Γ.dist (f (c i)) (f (c j)) + 2 * D := fun i j hij hj => by
    have h0 := p.dist_getVert_getVert_of_length_eq_dist hp hΓ hij hj
    have hi := hcd i
    have hj := hcd j
    have h1 := hΓ.dist_triangle (u := f (c i)) (v := p.getVert i) (w := f (c j))
    have h2 := hΓ.dist_triangle (u := p.getVert i) (v := p.getVert j) (w := f (c j))
    have h3 := hΓ.dist_triangle (u := p.getVert i) (v := f (c i)) (w := p.getVert j)
    have h4 := hΓ.dist_triangle (u := f (c i)) (v := f (c j)) (w := p.getVert j)
    rw [SimpleGraph.dist_comm (u := f (c i)) (v := p.getVert i)] at h1
    rw [SimpleGraph.dist_comm (u := f (c j)) (v := p.getVert j)] at h4
    omega
  have hM := hR p.length (fun i => ofVertex (c i)) (fun i hi => ?_) (fun i j hij hj => ?_) γ
    (by simpa [hc0] using hγ.2.1) (by simpa [hc0, hcn] using hγ.2.2.1)
    (by simp only [hc0, hcn]; exact fun s hs t ht => hγ.dist_apply hs ht)
  · simp only [hc0, hcn] at hM
    refine ⟨fun t ht => ?_, fun v hv => ?_⟩
    · obtain ⟨i, hi, hit⟩ := hM.1 t ht
      exact ⟨_, p.getVert_mem_support i, c i, hcd i, hto hR' hit⟩
    · obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hv
      obtain ⟨t, ht, hit⟩ := hM.2 i hi
      exact ⟨c i, hcd i, t, ht, hto hR' (by rwa [dist_comm])⟩
  · rw [hd]
    refine Nat.cast_le.2 ((hlow _ _).trans (add_le_add (Nat.mul_le_mul_left L ?_) le_rfl))
    have := (hgap i (i + 1) i.le_succ hi).1
    omega
  · rw [hd]
    have h1 := (hgap i j hij hj).2
    have h2 := hup (c i) (c j)
    exact_mod_cast (show j - i ≤ L * (mulCayley S).dist (c i) (c j) + (C + 2 * D) by omega)

namespace Subgroup.IsQuasiconvex

variable {G : Type*} [Group G] {H : Subgroup G} {S : Set G}

/-- Let `f` map a word-hyperbolic group to the vertices of a graph by a quasi-isometric embedding,
with geodesics between image points near the image.  Then geodesics between image points of a
quasiconvex subgroup stay near the image of the subgroup. -/
theorem exists_near_image (hH : H.IsQuasiconvex S) (hG : Group.IsWordHyperbolic G)
    (hS : S.Finite) (hSg : Subgroup.closure S = ⊤) {V : Type*} {Γ : SimpleGraph V}
    (hΓ : Γ.Connected) (f : G → V) {L C D : ℕ}
    (hup : ∀ a b, Γ.dist (f a) (f b) ≤ L * (mulCayley S).dist a b + C)
    (hlow : ∀ a b, (mulCayley S).dist a b ≤ L * Γ.dist (f a) (f b) + C)
    (hnear : ∀ (a b : G) (p : Γ.Walk (f a) (f b)), p.length = Γ.dist (f a) (f b) →
      ∀ v ∈ p.support, ∃ g : G, Γ.dist v (f g) ≤ D) :
    ∃ κ : ℕ, ∀ a ∈ H, ∀ b ∈ H, ∀ p : Γ.Walk (f a) (f b), p.length = Γ.dist (f a) (f b) →
      ∀ v ∈ p.support, ∃ h ∈ H, Γ.dist v (f h) ≤ κ := by
  have hc := connected_mulCayley hSg
  obtain ⟨R, hR⟩ := hG.exists_shadow hS hSg hΓ f hup hlow hnear
  obtain ⟨δ, hδ⟩ := hG.exists_isSlimHyperbolic hS hSg
  obtain ⟨κ, hκ⟩ := hH
  refine ⟨D + (L * ⌈(R : ℝ) + |κ|⌉₊ + C), fun a ha b hb p hp v hv => ?_⟩
  obtain ⟨γ, ℓ, hγ⟩ := hδ.1 (ofVertex a) (ofVertex b)
  obtain ⟨g, hg, t, ht, hgt⟩ := (hR a b p hp γ ℓ hγ).2 v hv
  obtain ⟨h, hh, hth⟩ := hκ a ha b hb γ ℓ hγ t ht
  refine ⟨h, hh, hΓ.dist_triangle.trans (add_le_add hg ((hup _ _).trans
    (add_le_add (Nat.mul_le_mul_left L ?_) le_rfl)))⟩
  have h1 := (edist_triangle_left (ofVertex g) (ofVertex h) (γ t)).trans (add_le_add hgt
    (hth.trans (ENNReal.ofReal_le_ofReal (le_abs_self κ))))
  rw [edist_ofVertex hc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_add R.cast_nonneg
    (abs_nonneg κ), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  exact_mod_cast h1.trans (Nat.le_ceil _)

/-- Let `f` map a word-hyperbolic group to the vertices of a graph by a quasi-isometric embedding,
with geodesics between image points near the image.  A subgroup between whose image points some
geodesic edge-paths stay near its image is quasiconvex. -/
theorem of_near_image (hG : Group.IsWordHyperbolic G) (hS : S.Finite)
    (hSg : Subgroup.closure S = ⊤) {V : Type*} {Γ : SimpleGraph V} (hΓ : Γ.Connected) (f : G → V)
    {L C D : ℕ} (hup : ∀ a b, Γ.dist (f a) (f b) ≤ L * (mulCayley S).dist a b + C)
    (hlow : ∀ a b, (mulCayley S).dist a b ≤ L * Γ.dist (f a) (f b) + C)
    (hnear : ∀ (a b : G) (p : Γ.Walk (f a) (f b)), p.length = Γ.dist (f a) (f b) →
      ∀ v ∈ p.support, ∃ g : G, Γ.dist v (f g) ≤ D)
    {κ : ℕ} (hH : ∀ a ∈ H, ∀ b ∈ H, ∃ p : Γ.Walk (f a) (f b), p.length = Γ.dist (f a) (f b) ∧
      ∀ v ∈ p.support, ∃ h ∈ H, Γ.dist v (f h) ≤ κ) :
    H.IsQuasiconvex S := by
  have hc := connected_mulCayley hSg
  obtain ⟨R, hR⟩ := hG.exists_shadow hS hSg hΓ f hup hlow hnear
  refine ⟨((R + (L * (D + κ) + C) : ℕ) : ℝ), fun a ha b hb γ ℓ hγ t ht => ?_⟩
  obtain ⟨p, hp, hnearH⟩ := hH a ha b hb
  obtain ⟨v, hv, g, hg, hgt⟩ := (hR a b p hp γ ℓ hγ).1 t ht
  obtain ⟨h, hh, hhv⟩ := hnearH v hv
  refine ⟨h, hh, (edist_triangle _ (ofVertex g) _).trans ?_⟩
  rw [Nat.cast_add, ENNReal.ofReal_add (Nat.cast_nonneg _) (Nat.cast_nonneg _), edist_ofVertex hc,
    ENNReal.ofReal_natCast (L * (D + κ) + C)]
  refine add_le_add hgt (Nat.cast_le.2 ((hlow _ _).trans
    (add_le_add (Nat.mul_le_mul_left L (hΓ.dist_triangle.trans (add_le_add ?_ hhv))) le_rfl)))
  rwa [SimpleGraph.dist_comm]

/-- Let a word-hyperbolic group act on a connected graph, finitely many elements moving a vertex
`o` a short way and geodesics between points of its orbit staying near the orbit.  Then the
geodesics between points of the orbit of a quasiconvex subgroup stay near that orbit. -/
theorem exists_near_orbit (hH : H.IsQuasiconvex S) (hG : Group.IsWordHyperbolic G)
    (hS : S.Finite) (hSg : Subgroup.closure S = ⊤) {V : Type*} [MulAction G V]
    {Γ : SimpleGraph V} (hΓ : Γ.Connected)
    (hadj : ∀ (g : G) u v, Γ.Adj u v → Γ.Adj (g • u) (g • v)) (o : V) {D : ℕ}
    (hnear : ∀ (a b : G) (p : Γ.Walk (a • o) (b • o)), p.length = Γ.dist (a • o) (b • o) →
      ∀ v ∈ p.support, ∃ g : G, Γ.dist v (g • o) ≤ D)
    (hfin : ∀ n : ℕ, {g : G | Γ.dist o (g • o) ≤ n}.Finite) :
    ∃ κ : ℕ, ∀ a ∈ H, ∀ b ∈ H, ∀ p : Γ.Walk (a • o) (b • o),
      p.length = Γ.dist (a • o) (b • o) → ∀ v ∈ p.support, ∃ h ∈ H, Γ.dist v (h • o) ≤ κ := by
  obtain ⟨L, C, hLC⟩ := Group.exists_orbit_comparison hΓ hadj o hnear hfin hS hSg
  exact hH.exists_near_image hG hS hSg hΓ (· • o) (fun a b => (hLC a b).1)
    (fun a b => (hLC a b).2) hnear

/-- Let a word-hyperbolic group act on a connected graph, finitely many elements moving a vertex
`o` a short way and geodesics between points of its orbit staying near the orbit.  A subgroup
between whose orbit points some geodesics stay near its orbit is quasiconvex. -/
theorem of_near_orbit (hG : Group.IsWordHyperbolic G) (hS : S.Finite)
    (hSg : Subgroup.closure S = ⊤) {V : Type*} [MulAction G V] {Γ : SimpleGraph V}
    (hΓ : Γ.Connected) (hadj : ∀ (g : G) u v, Γ.Adj u v → Γ.Adj (g • u) (g • v)) (o : V) {D : ℕ}
    (hnear : ∀ (a b : G) (p : Γ.Walk (a • o) (b • o)), p.length = Γ.dist (a • o) (b • o) →
      ∀ v ∈ p.support, ∃ g : G, Γ.dist v (g • o) ≤ D)
    (hfin : ∀ n : ℕ, {g : G | Γ.dist o (g • o) ≤ n}.Finite) {κ : ℕ}
    (hH : ∀ a ∈ H, ∀ b ∈ H, ∃ p : Γ.Walk (a • o) (b • o),
      p.length = Γ.dist (a • o) (b • o) ∧ ∀ v ∈ p.support, ∃ h ∈ H, Γ.dist v (h • o) ≤ κ) :
    H.IsQuasiconvex S := by
  obtain ⟨L, C, hLC⟩ := Group.exists_orbit_comparison hΓ hadj o hnear hfin hS hSg
  exact of_near_image hG hS hSg hΓ (· • o) (fun a b => (hLC a b).1) (fun a b => (hLC a b).2) hnear
    hH

/-- In a word-hyperbolic group quasiconvexity does not depend on the finite generating set. -/
theorem of_generators (hH : H.IsQuasiconvex S) (hG : Group.IsWordHyperbolic G)
    (hS : S.Finite) (hSg : Subgroup.closure S = ⊤) {T : Set G} (hT : T.Finite)
    (hTg : Subgroup.closure T = ⊤) : H.IsQuasiconvex T := by
  have hc := connected_mulCayley hTg
  obtain ⟨B, hB⟩ := Group.exists_dist_le_mul_dist hS hSg hTg
  obtain ⟨B', hB'⟩ := Group.exists_dist_le_mul_dist hT hTg hSg
  obtain ⟨κ, hκ⟩ := hH.exists_near_image hG hS hSg hc id (L := B + B') (C := 0) (D := 0)
    (fun a b => (hB a b).trans (Nat.mul_le_mul_right _ (Nat.le_add_right B B')))
    (fun a b => (hB' a b).trans (Nat.mul_le_mul_right _ (Nat.le_add_left B' B)))
    (fun _ _ _ _ v _ => ⟨v, by simp⟩)
  obtain ⟨δ, hδ⟩ := hG.exists_isSlimHyperbolic hT hTg
  obtain ⟨k, hk⟩ : ∃ k, (mulCayley T).IsCentredHyperbolic k :=
    ⟨_, isCentredHyperbolic_of_isSlimHyperbolic hc (le_max_right δ 0)
      ⟨hδ.1, fun x y z α β γ a b c hα hβ hγ s hs => by
        obtain ⟨q, hq, hd⟩ := hδ.2 x y z α β γ a b c hα hβ hγ s hs
        exact ⟨q, hq, hd.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))⟩⟩⟩
  have hk' : ∀ (x y z : G) (p : (mulCayley T).Walk x y) (q : (mulCayley T).Walk x z)
      (r : (mulCayley T).Walk y z), p.length = (mulCayley T).dist x y →
      q.length = (mulCayley T).dist x z → r.length = (mulCayley T).dist y z →
      ∃ c, (∃ u ∈ p.support, (mulCayley T).dist c u ≤ ⌊k⌋₊) ∧
        (∃ v ∈ q.support, (mulCayley T).dist c v ≤ ⌊k⌋₊) ∧
        ∃ w ∈ r.support, (mulCayley T).dist c w ≤ ⌊k⌋₊ := by
    intro x y z p q r hp hq hr
    obtain ⟨c, ⟨u, hu, hcu⟩, ⟨w, hw, hcw⟩, ⟨v, hv, hcv⟩⟩ := hk.2 x y z p r q.reverse hp hr
      (by rw [Walk.length_reverse, hq, SimpleGraph.dist_comm])
    exact ⟨c, ⟨u, hu, Nat.le_floor hcu⟩, ⟨v, by simpa using hv, Nat.le_floor hcv⟩,
      ⟨w, hw, Nat.le_floor hcw⟩⟩
  refine ⟨((κ + (4 * ⌊k⌋₊ + 3) + 1 : ℕ) : ℝ), fun a ha b hb γ ℓ hγ t ht => ?_⟩
  obtain ⟨w, hw⟩ := exists_edist_ofVertex_le_one (γ t)
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist a b
  obtain ⟨-, -, i, -, hwi⟩ := exists_shadow hc hk' hγ (a := a) (b := b) (by simp) (by simp) p hp
    ht hw
  obtain ⟨h, hh, hhd⟩ := hκ a ha b hb p hp _ (p.getVert_mem_support i)
  refine ⟨h, hh, (edist_triangle _ (ofVertex w) _).trans ?_⟩
  rw [edist_ofVertex hc, ENNReal.ofReal_natCast]
  have h1 := hc.dist_triangle (u := w) (v := p.getVert i) (w := h)
  simp only [id] at hhd
  refine (add_le_add hw (Nat.cast_le.2 (show (mulCayley T).dist w h ≤ κ + (4 * ⌊k⌋₊ + 3) by omega))).trans ?_
  rw [add_comm, Nat.cast_add (κ + (4 * ⌊k⌋₊ + 3)), Nat.cast_one]

end Subgroup.IsQuasiconvex
