/-
Midpoints of singular edges are no disc points.
-/
import Canon.Lemmas.Topology.PiecewiseLinear.SingularPointCriterion
import Canon.Topology.PiecewiseLinear.Shadow.GermFrame

/-!
# Triangulations of surfaces have no singular edges

Two triangles on an edge form an embedded square round its midpoint, and a third triangle
approaches that midpoint from off the square.

* `FurtherTheory.notMem_discPoints_midpoint`: the midpoint of an edge in three triangles is not a
  disc point.
* `FurtherTheory.not_isSingularEdge_of_discPoints_eq`: so a polyhedron of disc points alone has no
  triangulation with a singular edge.
-/

noncomputable section

namespace FurtherTheory

open Set Geometry Geometry.SimplicialComplex Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : SimplicialComplex ℝ E}

/-- The weights of three corners of a triangle are unique. -/
theorem coeff_eq_zero [DecidableEq E] {w x y : E} (h : ({w, x, y} : Finset E) ∈ T.faces)
    (hwx : w ≠ x) (hwy : w ≠ y) (hxy : x ≠ y) {a b c : ℝ} (h0 : a + b + c = 0)
    (h1 : a • w + b • x + c • y = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  classical
  let g : E → ℝ := fun p => if p = w then a else if p = x then b else c
  have hs : ∑ p ∈ ({w, x, y} : Finset E), g p = 0 := by
    rw [Finset.sum_insert (by simp [hwx, hwy]), Finset.sum_insert (by simp [hxy]),
      Finset.sum_singleton]
    simp [g, hwx.symm, hwy.symm, hxy.symm, ← add_assoc, h0]
  have hv : ∑ p ∈ ({w, x, y} : Finset E), g p • p = 0 := by
    rw [Finset.sum_insert (by simp [hwx, hwy]), Finset.sum_insert (by simp [hxy]),
      Finset.sum_singleton]
    simp [g, hwx.symm, hwy.symm, hxy.symm, ← add_assoc, h1]
  have key := affineIndependent_iff.1 (T.indep h) Finset.univ (fun p => g p)
    ((Finset.sum_coe_sort _ g).trans hs) ((Finset.sum_coe_sort _ fun p => g p • p).trans hv)
  have hw := key ⟨w, by simp⟩ (Finset.mem_univ _)
  have hx := key ⟨x, by simp⟩ (Finset.mem_univ _)
  have hy := key ⟨y, by simp⟩ (Finset.mem_univ _)
  simp [g, hwx.symm, hwy.symm, hxy.symm] at hw hx hy
  exact ⟨hw, hx, hy⟩

/-- A point of two triangles on the edge `w x` has weight zero at the third corner of each. -/
theorem coeff_third_eq_zero [DecidableEq E] {w x y z : E} (hy : ({w, x, y} : Finset E) ∈ T.faces)
    (hz : ({w, x, z} : Finset E) ∈ T.faces) (hwx : w ≠ x) (hwy : w ≠ y) (hxy : x ≠ y) (hyz : y ≠ z)
    {a b c : ℝ} (habc : a + b + c = 1)
    (hmem : a • w + b • x + c • y ∈ convexHull ℝ (({w, x, z} : Finset E) : Set E))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : c = 0 := by
  classical
  have hin : a • w + b • x + c • y ∈ convexHull ℝ (({w, x, y} : Finset E) : Set E) := by
    refine mem_convexHull_of_exists_fintype ![a, b, c] ![w, x, y] (fun i => ?_) ?_ (fun i => ?_) ?_
    · fin_cases i <;> simp [ha, hb, hc]
    · simp [Fin.sum_univ_three, habc]
    · fin_cases i <;> simp
    · simp [Fin.sum_univ_three]
  have h2 := T.inter_subset_convexHull hy hz ⟨hin, hmem⟩
  have hsub : (({w, x, y} : Finset E) : Set E) ∩ (({w, x, z} : Finset E) : Set E) ⊆ {w, x} := by
    intro p hp
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_inter_iff, mem_insert_iff,
      mem_singleton_iff] at hp
    rcases hp with ⟨h | h | h, h' | h' | h'⟩ <;> simp_all
  have h3 := convexHull_mono hsub h2
  rw [convexHull_pair] at h3
  obtain ⟨p, q, -, -, hpq, e⟩ := h3
  refine (coeff_eq_zero hy hwx hwy hxy (a := a - p) (b := b - q) (c := c) (by linarith) ?_).2.2
  rw [← sub_eq_zero.2 e.symm]
  module

/-- Three triangles on an edge make its midpoint no disc point. -/
theorem notMem_discPoints_midpoint {w x : E} (h : T.IsSingularEdge w x) :
    (1 / 2 : ℝ) • w + (1 / 2 : ℝ) • x ∉ discPoints T.space := by
  classical
  obtain ⟨hwx, h3⟩ := h
  obtain ⟨S, hS, hS3⟩ := exists_subset_encard_eq h3
  obtain ⟨t₁, t₂, t₃, h12, h13, h23, rfl⟩ := encard_eq_three.1 hS3
  have third : ∀ t : Finset E, t ∈ ({t₁, t₂, t₃} : Set (Finset E)) →
      ∃ y, t = {w, x, y} ∧ t ∈ T.faces ∧ w ≠ y ∧ x ≠ y := by
    intro t ht
    obtain ⟨htT, hc, hw, hx⟩ := hS ht
    obtain ⟨y, hy⟩ := Finset.card_eq_one.1 (show ((t.erase w).erase x).card = 1 by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hwx.symm, hx⟩),
        Finset.card_erase_of_mem hw, hc])
    have hy' : y ∈ (t.erase w).erase x := by simp [hy]
    simp only [Finset.mem_erase] at hy'
    refine ⟨y, ?_, htT, hy'.2.1.symm, hy'.1.symm⟩
    rw [← hy, Finset.insert_erase (Finset.mem_erase.2 ⟨hwx.symm, hx⟩), Finset.insert_erase hw]
  obtain ⟨y₁, rfl, f₁, hw₁, hx₁⟩ := third t₁ (by simp)
  obtain ⟨y₂, rfl, f₂, hw₂, hx₂⟩ := third t₂ (by simp)
  obtain ⟨y₃, rfl, f₃, hw₃, hx₃⟩ := third t₃ (by simp)
  have n12 : y₁ ≠ y₂ := fun e => h12 (by rw [e])
  have n13 : y₁ ≠ y₃ := fun e => h13 (by rw [e])
  have n23 : y₂ ≠ y₃ := fun e => h23 (by rw [e])
  let c : (Fin 2 → ℝ) → ℝ := fun u => max (u 1) 0 / 4
  let d : (Fin 2 → ℝ) → ℝ := fun u => max (-u 1) 0 / 4
  let φ : (Fin 2 → ℝ) → E := fun u => (1 / 2 - u 0 / 4 - (c u + d u) / 2) • w +
    (1 / 2 + u 0 / 4 - (c u + d u) / 2) • x + c u • y₁ + d u • y₂
  have bounds : ∀ u ∈ Icc (-1 : Fin 2 → ℝ) 1, 0 ≤ c u ∧ 0 ≤ d u ∧ (c u = 0 ∨ d u = 0) ∧
      0 ≤ 1 / 2 - u 0 / 4 - (c u + d u) / 2 ∧ 0 ≤ 1 / 2 + u 0 / 4 - (c u + d u) / 2 := by
    intro u hu
    have h0 := hu.1 0; have h0' := hu.2 0; have h1 := hu.1 1; have h1' := hu.2 1
    simp only [Pi.neg_apply, Pi.one_apply] at h0 h0' h1 h1'
    rcases le_total (u 1) 0 with hn | hn
    · simp only [c, d, max_eq_right hn, max_eq_left (neg_nonneg.2 hn)]
      exact ⟨by norm_num, by linarith, Or.inl (by norm_num), by linarith, by linarith⟩
    · simp only [c, d, max_eq_left hn, max_eq_right (neg_nonpos.2 hn)]
      exact ⟨by linarith, by norm_num, Or.inr (by norm_num), by linarith, by linarith⟩
  have side : ∀ u ∈ Icc (-1 : Fin 2 → ℝ) 1,
      (d u = 0 ∧ φ u ∈ convexHull ℝ (({w, x, y₁} : Finset E) : Set E)) ∨
        (c u = 0 ∧ φ u ∈ convexHull ℝ (({w, x, y₂} : Finset E) : Set E)) := by
    intro u hu
    obtain ⟨hc, hd, hz, ha, hb⟩ := bounds u hu
    rcases hz with hz | hz
    · refine Or.inr ⟨hz, mem_convexHull_of_exists_fintype
        ![1 / 2 - u 0 / 4 - (c u + d u) / 2, 1 / 2 + u 0 / 4 - (c u + d u) / 2, d u] ![w, x, y₂]
        (fun i => by fin_cases i <;> assumption) ?_ (fun i => by fin_cases i <;> simp) ?_⟩
      · simp [Fin.sum_univ_three, hz]; ring
      · simp [Fin.sum_univ_three, φ, hz]
    · refine Or.inl ⟨hz, mem_convexHull_of_exists_fintype
        ![1 / 2 - u 0 / 4 - (c u + d u) / 2, 1 / 2 + u 0 / 4 - (c u + d u) / 2, c u] ![w, x, y₁]
        (fun i => by fin_cases i <;> assumption) ?_ (fun i => by fin_cases i <;> simp) ?_⟩
      · simp [Fin.sum_univ_three, hz]; ring
      · simp [Fin.sum_univ_three, φ, hz]
  have e0 : φ 0 = (1 / 2 : ℝ) • w + (1 / 2 : ℝ) • x := by simp [φ, c, d]
  refine notMem_discPoints_of_branching fun V hV => ⟨φ, Continuous.continuousOn (by fun_prop),
    ?_, ?_, e0 ▸ mem_of_mem_nhds hV, ?_⟩
  · intro u hu v hv e
    obtain ⟨hcu, hdu, -, hau, hbu⟩ := bounds u hu
    obtain ⟨hcv, hdv, -, hav, hbv⟩ := bounds v hv
    have fin : c u = c v → d u = d v → u 0 = v 0 → u = v := by
      intro hc hd h0
      funext i
      fin_cases i
      · exact h0
      · have h1 : u 1 = 4 * c u - 4 * d u := by
          simp only [c, d]; rcases le_total (u 1) 0 with h | h <;> simp [h] <;> ring
        have h2 : v 1 = 4 * c v - 4 * d v := by
          simp only [c, d]; rcases le_total (v 1) 0 with h | h <;> simp [h] <;> ring
        simpa [hc, hd, ← h2] using h1
    have same : ∀ {y : E}, ({w, x, y} : Finset E) ∈ T.faces → w ≠ y → x ≠ y → ∀ {p q : ℝ},
        φ u = (1 / 2 - u 0 / 4 - p / 2) • w + (1 / 2 + u 0 / 4 - p / 2) • x + p • y →
        φ v = (1 / 2 - v 0 / 4 - q / 2) • w + (1 / 2 + v 0 / 4 - q / 2) • x + q • y →
        p = q ∧ u 0 = v 0 := by
      intro y fy hwy hxy p q eu ev
      obtain ⟨h1, h2, h3⟩ := coeff_eq_zero fy hwx hwy hxy
        (a := (1 / 2 - u 0 / 4 - p / 2) - (1 / 2 - v 0 / 4 - q / 2))
        (b := (1 / 2 + u 0 / 4 - p / 2) - (1 / 2 + v 0 / 4 - q / 2)) (c := p - q) (by ring) (by
          rw [← sub_eq_zero.2 e, eu, ev]; module)
      exact ⟨by linarith, by linarith⟩
    rcases side u hu with ⟨hu', mu⟩ | ⟨hu', mu⟩ <;> rcases side v hv with ⟨hv', mv⟩ | ⟨hv', mv⟩
    · obtain ⟨hp, h0⟩ := same f₁ hw₁ hx₁ (p := c u) (q := c v) (by simp [φ, hu']) (by simp [φ, hv'])
      exact fin hp (hu'.trans hv'.symm) h0
    · have hcu0 : c u = 0 := coeff_third_eq_zero f₁ f₂ hwx hw₁ hx₁ n12
        (a := 1 / 2 - u 0 / 4 - (c u + d u) / 2) (b := 1 / 2 + u 0 / 4 - (c u + d u) / 2)
        (by rw [hu']; ring) (by have m := mv; rw [← e] at m; simpa [φ, hu'] using m) hau hbu hcu
      have hdv0 : d v = 0 := coeff_third_eq_zero f₂ f₁ hwx hw₂ hx₂ n12.symm
        (a := 1 / 2 - v 0 / 4 - (c v + d v) / 2) (b := 1 / 2 + v 0 / 4 - (c v + d v) / 2)
        (by rw [hv']; ring) (by have m := mu; rw [e] at m; simpa [φ, hv'] using m) hav hbv hdv
      obtain ⟨-, h0⟩ := same f₁ hw₁ hx₁ (p := 0) (q := 0) (by simp [φ, hu', hcu0])
        (by simp [φ, hv', hdv0])
      exact fin (hcu0.trans hv'.symm) (hu'.trans hdv0.symm) h0
    · have hdu0 : d u = 0 := coeff_third_eq_zero f₂ f₁ hwx hw₂ hx₂ n12.symm
        (a := 1 / 2 - u 0 / 4 - (c u + d u) / 2) (b := 1 / 2 + u 0 / 4 - (c u + d u) / 2)
        (by rw [hu']; ring) (by have m := mv; rw [← e] at m; simpa [φ, hu'] using m) hau hbu hdu
      have hcv0 : c v = 0 := coeff_third_eq_zero f₁ f₂ hwx hw₁ hx₁ n12
        (a := 1 / 2 - v 0 / 4 - (c v + d v) / 2) (b := 1 / 2 + v 0 / 4 - (c v + d v) / 2)
        (by rw [hv']; ring) (by have m := mu; rw [e] at m; simpa [φ, hv'] using m) hav hbv hcv
      obtain ⟨-, h0⟩ := same f₁ hw₁ hx₁ (p := 0) (q := 0) (by simp [φ, hu', hdu0])
        (by simp [φ, hv', hcv0])
      exact fin (hu'.trans hcv0.symm) (hdu0.trans hv'.symm) h0
    · obtain ⟨hp, h0⟩ := same f₂ hw₂ hx₂ (p := d u) (q := d v) (by simp [φ, hu']) (by simp [φ, hv'])
      exact fin (hu'.trans hv'.symm) hp h0
  · intro u hu
    rcases side u hu with ⟨-, m⟩ | ⟨-, m⟩
    · exact T.convexHull_subset_space f₁ m
    · exact T.convexHull_subset_space f₂ m
  · rw [e0]
    let g : ℝ → E := fun s => ((1 - s) / 2) • w + ((1 - s) / 2) • x + s • y₃
    have g0 : g 0 = (1 / 2 : ℝ) • w + (1 / 2 : ℝ) • x := by simp [g]
    rw [← g0]
    refine closure_mono ?_ ((show Continuous g by fun_prop).continuousWithinAt.mem_closure_image
      (show (0 : ℝ) ∈ closure (Ioc 0 1) by rw [closure_Ioc zero_ne_one]; simp))
    rintro _ ⟨s, ⟨hs0, hs1⟩, rfl⟩
    have hs : g s ∈ convexHull ℝ (({w, x, y₃} : Finset E) : Set E) :=
      mem_convexHull_of_exists_fintype ![(1 - s) / 2, (1 - s) / 2, s] ![w, x, y₃]
        (fun i => by fin_cases i <;> simp <;> linarith) (by simp [Fin.sum_univ_three])
        (fun i => by fin_cases i <;> simp) (by simp [Fin.sum_univ_three, g])
    refine ⟨T.convexHull_subset_space f₃ hs, ?_⟩
    rintro ⟨u, hu, e⟩
    refine hs0.ne' ?_
    rcases side u hu with ⟨-, m⟩ | ⟨-, m⟩ <;> rw [e] at m
    · exact coeff_third_eq_zero f₃ f₁ hwx hw₃ hx₃ n13.symm (by ring) m (by linarith) (by linarith)
        hs0.le
    · exact coeff_third_eq_zero f₃ f₂ hwx hw₃ hx₃ n23.symm (by ring) m (by linarith) (by linarith)
        hs0.le

/-- A triangulated polyhedron all of whose points are disc points has no singular edge. -/
theorem not_isSingularEdge_of_discPoints_eq (h : discPoints T.space = T.space) (w x : E) :
    ¬T.IsSingularEdge w x := by
  classical
  intro he
  refine notMem_discPoints_midpoint he (h.symm ▸ ?_)
  obtain ⟨t, ht, -, hw, hx⟩ := encard_ne_zero.1 (fun h0 => absurd (h0 ▸ he.2) (by norm_num))
  refine T.convexHull_subset_space ht ?_
  exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ hw) (subset_convexHull ℝ _ hx)
    (by norm_num) (by norm_num) (by norm_num)

end FurtherTheory
