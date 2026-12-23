/-
Nearest-point projections to cosets of quasiconvex subgroups of hyperbolic groups.
-/
import Canon.Lemmas.GroupTheory.DehnFilling.LocalGeodesic
import Canon.Lemmas.GroupTheory.Quasiconvex.Walks
import Mathlib.Topology.MetricSpace.IsometricSMul

/-!
# Projections to quasiconvex cosets

A group carries a word metric with the four-point condition.

## Main results

* `DehnFilling.dist_proj_le_or_contracting`: nearest-point projection to a quasiconvex set
  contracts.
* `DehnFilling.exists_card_le_of_near_cosets`: boundedly many elements are near two cosets whose
  conjugate subgroups meet in a finite set.
* `DehnFilling.exists_dist_proj_le_of_finite`: such cosets project boundedly on each other.
-/

open SimpleGraph (mulCayley mulCayley_adj connected_mulCayley Walk)

namespace DehnFilling

variable {G : Type*} [Group G] {S : Set G}

/-- The word metric of a generating set. -/
@[instance_reducible]
noncomputable def wordMetric (hS : Subgroup.closure S = ⊤) : PseudoMetricSpace G where
  dist a b := ((mulCayley S).dist a b : ℝ)
  dist_self a := by simp
  dist_comm a b := by rw [SimpleGraph.dist_comm]
  dist_triangle a b c := by exact_mod_cast (connected_mulCayley hS).dist_triangle

/-- Left translations are isometries of the word metric. -/
theorem wordMetric_isIsometricSMul (hS : Subgroup.closure S = ⊤) :
    letI := wordMetric hS
    IsIsometricSMul G G := by
  let _ := wordMetric hS
  refine ⟨fun g => Isometry.of_dist_eq fun a b => ?_⟩
  change (((mulCayley S).dist (g * a) (g * b) : ℕ) : ℝ) = ((mulCayley S).dist a b : ℝ)
  rw [SimpleGraph.dist_mulCayley_mul_left hS]

/-- Boundedly many elements are near two cosets whose conjugate subgroups meet in a finite
set. -/
theorem exists_card_le_of_near_cosets (hS : Subgroup.closure S = ⊤) (hfin : S.Finite)
    (P Q : Subgroup G) (ε : ℕ) :
    ∃ B : ℕ, ∀ u v : G, {x : G | u⁻¹ * x * u ∈ P ∧ v⁻¹ * x * v ∈ Q}.Finite →
      ∀ W : Finset G, (∀ w ∈ W, (∃ p ∈ P, (mulCayley S).dist w (u * p) ≤ ε) ∧
        ∃ q ∈ Q, (mulCayley S).dist w (v * q) ≤ ε) → W.card ≤ B := by
  classical
  set E := (SimpleGraph.finite_setOf_dist_mulCayley_le hS hfin 1 ε).toFinset
  refine ⟨∑ ee ∈ E ×ˢ E,
    {y : G | y ∈ P ∧ (ee.1 * ee.2⁻¹)⁻¹ * y * (ee.1 * ee.2⁻¹) ∈ Q}.ncard, fun u v huv W hW => ?_⟩
  choose! p hp hpd using fun w hw => (hW w hw).1
  choose! q hq hqd using fun w hw => (hW w hw).2
  let e : G → G × G := fun w => ((u * p w)⁻¹ * w, (v * q w)⁻¹ * w)
  have he : ∀ w ∈ W, e w ∈ E ×ˢ E := fun w hw => by
    simp only [e, E, Finset.mem_product, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    rw [← SimpleGraph.dist_mulCayley_eq_dist_one hS, ← SimpleGraph.dist_mulCayley_eq_dist_one hS,
      SimpleGraph.dist_comm, (mulCayley S).dist_comm (u := v * q w)]
    exact ⟨hpd w hw, hqd w hw⟩
  rw [Finset.card_eq_sum_card_fiberwise he]
  refine Finset.sum_le_sum fun ee _ => ?_
  rcases (W.filter fun w => e w = ee).eq_empty_or_nonempty with h0 | ⟨w₀, hw₀⟩
  · rw [h0]; simp
  simp only [Finset.mem_filter, e, Prod.ext_iff] at hw₀
  set f := ee.1 * ee.2⁻¹
  have hf : ∀ w, e w = ee → u * p w * f = v * q w := fun w hw => by
    simp only [e, Prod.ext_iff] at hw
    simp [f, ← hw.1, ← hw.2, mul_assoc]
  have h₀ := hf w₀ (Prod.ext_iff.2 hw₀.2)
  have hfin' : {y : G | y ∈ P ∧ f⁻¹ * y * f ∈ Q}.Finite := by
    refine (huv.image fun x => (u * p w₀)⁻¹ * x * (u * p w₀)).subset fun y ⟨hyP, hyQ⟩ =>
      ⟨u * p w₀ * y * (u * p w₀)⁻¹, ⟨?_, ?_⟩, by simp [mul_assoc]⟩
    · have : u⁻¹ * (u * p w₀ * y * (u * p w₀)⁻¹) * u = p w₀ * y * (p w₀)⁻¹ := by
        simp [mul_assoc]
      rw [this]
      exact mul_mem (mul_mem (hp _ hw₀.1) hyP) (inv_mem (hp _ hw₀.1))
    · have : u * p w₀ = v * q w₀ * f⁻¹ := eq_mul_inv_of_mul_eq h₀
      have e2 : v⁻¹ * (u * p w₀ * y * (u * p w₀)⁻¹) * v =
          q w₀ * (f⁻¹ * y * f) * (q w₀)⁻¹ := by
        rw [this]; simp [mul_assoc]
      rw [e2]
      exact mul_mem (mul_mem (hq _ hw₀.1) hyQ) (inv_mem (hq _ hw₀.1))
  rw [Set.ncard_eq_toFinset_card _ hfin']
  refine Finset.card_le_card_of_injOn (fun w => (p w₀)⁻¹ * p w) (fun w hw => ?_) fun w hw w' hw' h => ?_
  · simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hw
    simp only [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
    refine ⟨mul_mem (inv_mem (hp _ hw₀.1)) (hp _ hw.1), ?_⟩
    have : f⁻¹ * ((p w₀)⁻¹ * p w) * f = (q w₀)⁻¹ * q w := by
      calc f⁻¹ * ((p w₀)⁻¹ * p w) * f = (u * p w₀ * f)⁻¹ * (u * p w * f) := by simp [mul_assoc]
        _ = (q w₀)⁻¹ * q w := by rw [h₀, hf w hw.2]; simp [mul_assoc]
    rw [this]
    exact mul_mem (inv_mem (hq _ hw₀.1)) (hq _ hw.1)
  · simp only [Finset.coe_filter, Set.mem_ofPred_eq, e, Prod.ext_iff] at hw hw'
    have h1 := mul_left_cancel h
    calc w = u * p w * ((u * p w)⁻¹ * w) := (mul_inv_cancel_left _ _).symm
      _ = u * p w' * ((u * p w')⁻¹ * w') := by rw [hw.2.1, hw'.2.1, h1]
      _ = w' := mul_inv_cancel_left _ _

/-- A left coset of a quasiconvex subgroup is quasiconvex with the bound of the subgroup. -/
theorem exists_near_coset (hS : Subgroup.closure S = ⊤) {P : Subgroup G} {κ : ℕ}
    (hκ : ∀ a ∈ P, ∀ b ∈ P, ∀ p : (mulCayley S).Walk a b, p.length = (mulCayley S).dist a b →
      ∀ v ∈ p.support, ∃ x ∈ P, (mulCayley S).dist v x ≤ κ) (u : G) {a b : G}
    (ha : u⁻¹ * a ∈ P) (hb : u⁻¹ * b ∈ P) (p : (mulCayley S).Walk a b)
    (hp : p.length = (mulCayley S).dist a b) {v : G} (hv : v ∈ p.support) :
    ∃ x, u⁻¹ * x ∈ P ∧ (mulCayley S).dist v x ≤ κ := by
  let p' : (mulCayley S).Walk (u⁻¹ * a) (u⁻¹ * b) :=
    p.map (SimpleGraph.mulCayleyTranslate S u⁻¹).toHom
  have h1 : p'.length = (mulCayley S).dist (u⁻¹ * a) (u⁻¹ * b) :=
    (Walk.length_map _ p).trans (hp.trans (SimpleGraph.dist_mulCayley_mul_left hS u⁻¹ a b).symm)
  have h2 : u⁻¹ * v ∈ p'.support :=
    (Walk.support_map (SimpleGraph.mulCayleyTranslate S u⁻¹).toHom p).symm ▸
      List.mem_map.2 ⟨v, hv, rfl⟩
  obtain ⟨x, hx, hd⟩ := hκ _ ha _ hb p' h1 (u⁻¹ * v) h2
  refine ⟨u * x, by simpa using hx, ?_⟩
  rw [← SimpleGraph.dist_mulCayley_mul_left hS u] at hd
  simpa using hd

variable [PseudoMetricSpace G] {δ : ℝ}

/-- The point nearest to `x` in a quasiconvex set is on the way from `x` to the other points of
the set. -/
theorem dist_add_dist_le_of_nearest
    (hdist : ∀ a b : G, dist a b = ((mulCayley S).dist a b : ℝ))
    (hS : Subgroup.closure S = ⊤)
    (hδ : ∀ x y z w : G, dist x z + dist y w ≤
      max (dist x y + dist z w) (dist x w + dist y z) + δ) {A : Set G} {κ : ℕ}
    (hA : ∀ a ∈ A, ∀ b ∈ A, ∀ p : (mulCayley S).Walk a b, p.length = (mulCayley S).dist a b →
      ∀ v ∈ p.support, ∃ x ∈ A, (mulCayley S).dist v x ≤ κ)
    {x p q : G} (hp : p ∈ A) (hq : q ∈ A) (hnear : ∀ y ∈ A, dist x p ≤ dist x y) :
    dist x p + dist p q ≤ dist x q + 2 * (κ + δ + 1) := by
  have hc := connected_mulCayley hS
  obtain ⟨γ, hγ⟩ := hc.exists_walk_length_eq_dist p q
  set P := (dist x p + dist p q - dist x q) / 2 with hPdef
  have hP0 : 0 ≤ P := by linarith [dist_triangle x p q]
  have hPq : P ≤ dist p q := by
    linarith [dist_triangle x q p, dist_comm p q]
  obtain ⟨t, ht, hPt, hPt'⟩ : ∃ t ≤ γ.length, (t : ℝ) ≤ P ∧ P ≤ t + 1 := by
    refine ⟨⌊P⌋₊, ?_, Nat.floor_le hP0, (Nat.lt_floor_add_one P).le⟩
    refine Nat.floor_le_of_le ?_
    rw [hγ, ← hdist]
    exact hPq
  obtain ⟨y, hy, hyd⟩ := hA p hp q hq γ hγ _ (γ.getVert_mem_support t)
  obtain ⟨h1, h2⟩ := γ.dist_getVert_of_length_eq_dist hγ hc ht
  have e1 : dist p (γ.getVert t) = t := by rw [hdist, h1]
  have e2 : dist (γ.getVert t) q = dist p q - t := by
    rw [hdist, hdist, h2, ← hγ, Nat.cast_sub ht]
  have h3 : dist (γ.getVert t) y ≤ κ := by rw [hdist]; exact_mod_cast hyd
  have h4 := hnear y hy
  have h5 := dist_triangle x (γ.getVert t) y
  have h6 := hδ x p (γ.getVert t) q
  rw [e1, e2] at h6
  rcases le_total (dist x p + (dist p q - t)) (dist x q + t) with h' | h'
  · rw [max_eq_right h'] at h6; linarith
  · rw [max_eq_left h'] at h6; linarith

/-- Nearest-point projection to a quasiconvex set contracts. -/
theorem dist_proj_le_or_contracting
    (hdist : ∀ a b : G, dist a b = ((mulCayley S).dist a b : ℝ))
    (hS : Subgroup.closure S = ⊤)
    (hδ : ∀ x y z w : G, dist x z + dist y w ≤
      max (dist x y + dist z w) (dist x w + dist y z) + δ) (hδ0 : 0 ≤ δ) {A : Set G} {κ : ℕ}
    (hA : ∀ a ∈ A, ∀ b ∈ A, ∀ p : (mulCayley S).Walk a b, p.length = (mulCayley S).dist a b →
      ∀ v ∈ p.support, ∃ x ∈ A, (mulCayley S).dist v x ≤ κ)
    {x y p q : G} (hp : p ∈ A) (hq : q ∈ A) (hx : ∀ z ∈ A, dist x p ≤ dist x z)
    (hy : ∀ z ∈ A, dist y q ≤ dist y z) :
    dist p q ≤ 4 * (κ + δ + 1) + δ ∨
      dist x p + dist p q + dist q y ≤ dist x y + (4 * (κ + δ + 1) + δ) := by
  have h1 := dist_add_dist_le_of_nearest hdist hS hδ hA hp hq hx
  have h2 := dist_add_dist_le_of_nearest hdist hS hδ hA hq hp hy
  have h3 := hδ x p q y
  rw [dist_comm y q, dist_comm q p, dist_comm y p] at h2
  rcases le_total (dist x p + dist q y) (dist x y + dist p q) with h' | h'
  · rw [max_eq_right h'] at h3
    right; linarith
  · rw [max_eq_left h'] at h3
    left; linarith

/-- Two cosets of quasiconvex subgroups whose conjugate subgroups meet in a finite set project
boundedly on each other. -/
theorem exists_dist_proj_le_of_finite
    (hdist : ∀ a b : G, dist a b = ((mulCayley S).dist a b : ℝ))
    (hS : Subgroup.closure S = ⊤) (hfin : S.Finite)
    (hδ : ∀ x y z w : G, dist x z + dist y w ≤
      max (dist x y + dist z w) (dist x w + dist y z) + δ) (hδ0 : 0 ≤ δ)
    {P Q : Subgroup G} {κ : ℕ}
    (hP : ∀ a ∈ P, ∀ b ∈ P, ∀ p : (mulCayley S).Walk a b, p.length = (mulCayley S).dist a b →
      ∀ v ∈ p.support, ∃ x ∈ P, (mulCayley S).dist v x ≤ κ)
    (hQ : ∀ a ∈ Q, ∀ b ∈ Q, ∀ p : (mulCayley S).Walk a b, p.length = (mulCayley S).dist a b →
      ∀ v ∈ p.support, ∃ x ∈ Q, (mulCayley S).dist v x ≤ κ) :
    ∃ R : ℝ, ∀ u v : G, {x : G | u⁻¹ * x * u ∈ P ∧ v⁻¹ * x * v ∈ Q}.Finite →
      ∀ y z p q : G, v⁻¹ * y ∈ Q → v⁻¹ * z ∈ Q → u⁻¹ * p ∈ P → u⁻¹ * q ∈ P →
        (∀ w, u⁻¹ * w ∈ P → dist y p ≤ dist y w) → (∀ w, u⁻¹ * w ∈ P → dist z q ≤ dist z w) →
        dist p q ≤ R := by
  set C := 4 * ((κ : ℝ) + δ + 1) + δ
  have hc := connected_mulCayley hS
  set ε := κ + ⌈δ + C + 1 + C⌉₊
  obtain ⟨B, hB⟩ := exists_card_le_of_near_cosets hS hfin P Q ε
  refine ⟨C + B, fun u v huv y z p q hy hz hp hq hyp hzq => ?_⟩
  have hA : ∀ a ∈ {w : G | u⁻¹ * w ∈ P}, ∀ b ∈ {w : G | u⁻¹ * w ∈ P},
      ∀ γ : (mulCayley S).Walk a b, γ.length = (mulCayley S).dist a b →
      ∀ w ∈ γ.support, ∃ x ∈ {w : G | u⁻¹ * w ∈ P}, (mulCayley S).dist w x ≤ κ :=
    fun a ha b hb γ hγ w hw => exists_near_coset hS hP u ha hb γ hγ hw
  rcases dist_proj_le_or_contracting hdist hS hδ hδ0 hA hp hq hyp hzq with h | h
  · linarith [Nat.cast_nonneg (α := ℝ) B]
  obtain ⟨γ, hγ⟩ := hc.exists_walk_length_eq_dist p q
  obtain ⟨σ, hσ⟩ := hc.exists_walk_length_eq_dist y z
  classical
  have hcard := hB u v huv γ.support.toFinset fun w hw => by
    rw [List.mem_toFinset] at hw
    obtain ⟨x, hx, hxd⟩ := exists_near_coset hS hP u hp hq γ hγ hw
    refine ⟨⟨u⁻¹ * x, hx, by rw [mul_inv_cancel_left]; omega⟩, ?_⟩
    obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hw
    obtain ⟨h1, h2⟩ := γ.dist_getVert_of_length_eq_dist hγ hc hi
    have e1 : dist p (γ.getVert i) + dist (γ.getVert i) q = dist p q := by
      rw [hdist, hdist, hdist, h1, h2, ← hγ, Nat.cast_sub hi]; ring
    have hbt : dist y (γ.getVert i) + dist (γ.getVert i) z ≤ dist y z + C := by
      linarith [dist_triangle y p (γ.getVert i), dist_triangle (γ.getVert i) q z]
    have hj : min ((mulCayley S).dist y (γ.getVert i)) σ.length ≤ σ.length := min_le_right _ _
    set j := min ((mulCayley S).dist y (γ.getVert i)) σ.length with hjdef
    obtain ⟨h3, h4⟩ := σ.dist_getVert_of_length_eq_dist hσ hc hj
    obtain ⟨x', hx', hxd'⟩ := exists_near_coset hS hQ v hy hz σ hσ (σ.getVert_mem_support j)
    refine ⟨v⁻¹ * x', hx', ?_⟩
    rw [mul_inv_cancel_left]
    have e2 : dist y (σ.getVert j) + dist (σ.getVert j) z ≤ dist y z + 0 := by
      rw [hdist, hdist, hdist, h3, h4, ← hσ, Nat.cast_sub hj]; linarith
    have h5 := Metric.FourPoint.dist_le_of_between hδ hbt e2
    have hgap : |dist y (γ.getVert i) - dist y (σ.getVert j)| ≤ C := by
      rw [hdist y (σ.getVert j), h3, hdist]
      rcases le_total ((mulCayley S).dist y (γ.getVert i)) σ.length with h' | h'
      · rw [hjdef, min_eq_left h', sub_self, abs_zero]
        positivity
      · rw [hjdef, min_eq_right h', hσ, ← hdist, ← hdist, abs_le]
        have : dist y z ≤ dist y (γ.getVert i) := by
          rw [hdist, hdist]; exact_mod_cast hσ ▸ h'
        constructor <;> linarith [dist_nonneg (x := γ.getVert i) (y := z), dist_nonneg (x := y) (y := z)]
    have h6 : (mulCayley S).dist (γ.getVert i) (σ.getVert j) ≤ ⌈δ + C + 1 + C⌉₊ := by
      have h7 : max C 0 = C := max_eq_left (by positivity)
      rw [h7] at h5
      rw [← Nat.cast_le (α := ℝ), ← hdist]
      exact le_trans (by linarith) (Nat.le_ceil _)
    have := hc.dist_triangle (u := γ.getVert i) (v := σ.getVert j) (w := x')
    omega
  rw [List.toFinset_card_of_nodup (γ.isPath_of_length_eq_dist hγ).support_nodup,
    Walk.length_support, hγ] at hcard
  rw [hdist]
  have : ((mulCayley S).dist p q : ℝ) ≤ B := by exact_mod_cast (by omega : (mulCayley S).dist p q ≤ B)
  have hC : 0 ≤ C := by positivity
  linarith

end DehnFilling
