/-
The three links of a simple polyhedron as drawings of graphs.
-/
import Canon.Lemmas.Links2.SimpleLink.ArcDrawing
import Canon.Published2.SimpleLink.Basic

/-!
# The links of the points of a simple polyhedron as drawn graphs

Two drawings of one finite graph are homeomorphic.  The circle is drawn with two arcs that have the
same ends, the circle with a diameter with three of them, and the edges of a tetrahedron with one
arc for each pair of vertices.

## Main results

* `Published2.Links.SimpleLink.nonempty_homeomorph`: drawings of one graph are homeomorphic.
* `Published2.Links.SimpleLink.isDrawing_circle`, `isDrawing_halfCircle`, `isDrawing_tetrahedron`:
  the drawings of the three links.
-/

noncomputable section

open Set Topology
open Published2.SimpleLink Published2.Links.SpineComplex

namespace Published2.Links.SimpleLink

/-- A drawing of a finite graph is a quotient of its arcs. -/
theorem exists_isQuotientMap {V I E : Type*} [TopologicalSpace I] [DiscreteTopology I] [Finite I]
    [TopologicalSpace E] [T2Space E] {ends : I → V × V} {p : V → E} {γ : I → ℝ → E}
    (h : IsDrawing ends p γ) :
    ∃ f : C(I × Icc (-1 : ℝ) 1, (⋃ i, γ i '' Icc (-1) 1 : Set E)),
      IsQuotientMap f ∧ ∀ a, (f a : E) = γ a.1 a.2 := by
  have hc : Continuous fun a : I × Icc (-1 : ℝ) 1 =>
      (⟨γ a.1 a.2, mem_iUnion.2 ⟨a.1, a.2, a.2.2, rfl⟩⟩ : (⋃ i, γ i '' Icc (-1) 1 : Set E)) :=
    Continuous.subtype_mk (continuous_prod_of_discrete_left.2 fun i =>
      (h.continuousOn i).domRestrict) _
  refine ⟨⟨_, hc⟩, hc.isClosedMap.isQuotientMap hc ?_, fun _ => rfl⟩
  rintro ⟨x, hx⟩
  obtain ⟨i, u, hu, rfl⟩ := mem_iUnion.1 hx
  exact ⟨(i, ⟨u, hu⟩), rfl⟩

/-- Two drawings of one finite graph cover homeomorphic sets. -/
theorem nonempty_homeomorph {V I E F : Type*} [Finite I] [TopologicalSpace E] [T2Space E]
    [TopologicalSpace F] [T2Space F] {ends : I → V × V} {p : V → E} {γ : I → ℝ → E} {p' : V → F}
    {γ' : I → ℝ → F} (h : IsDrawing ends p γ) (h' : IsDrawing ends p' γ') :
    Nonempty ((⋃ i, γ i '' Icc (-1) 1 : Set E) ≃ₜ (⋃ i, γ' i '' Icc (-1) 1 : Set F)) := by
  let : TopologicalSpace I := ⊥
  have : DiscreteTopology I := ⟨rfl⟩
  obtain ⟨f, hf, hfγ⟩ := exists_isQuotientMap h
  obtain ⟨g, hg, hgγ⟩ := exists_isQuotientMap h'
  have hker : Setoid.ker f = Setoid.ker g := by
    ext a b
    rw [Setoid.ker_def, Setoid.ker_def, Subtype.ext_iff, Subtype.ext_iff, hfγ, hfγ, hgγ, hgγ]
    exact h.eq_iff h' a.2.2 b.2.2
  exact ⟨hf.homeomorph.symm.trans (hker ▸ hg.homeomorph)⟩

/-! ### The circle with a diameter -/

/-- The height of the upper half circle, the lower one and the diameter over a real number. -/
def height (k : Fin 3) (u : ℝ) : ℝ := ![√(1 - u ^ 2), -√(1 - u ^ 2), 0] k

/-- The upper half circle, the lower half circle and the diameter, as arcs from `-1` to `1`. -/
def halfCircle (k : Fin 3) (u : ℝ) : ℂ := ⟨u, height k u⟩

/-- The arcs of the circle with a diameter meet only in their ends. -/
theorem isDrawing_halfCircle :
    IsDrawing (fun _ : Fin 3 => ((0, 1) : Fin 2 × Fin 2)) ![(-1 : ℂ), 1] halfCircle where
  injective i j h := by
    have := congrArg Complex.re h
    fin_cases i <;> fin_cases j <;> simp at this ⊢ <;> norm_num at this
  continuousOn k := by
    refine Continuous.continuousOn ?_
    have : Continuous (height k) := by
      unfold height
      fin_cases k <;> simp <;> fun_prop
    exact Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk this)
  injOn k u _ v _ h := congrArg Complex.re h
  start k := by
    fin_cases k <;> simp [halfCircle, height, Complex.ext_iff]
  stop k := by
    fin_cases k <;> simp [halfCircle, height, Complex.ext_iff]
  meet i j hij u hu v hv h := by
    obtain rfl : u = v := congrArg Complex.re h
    have h1 : height i u = height j u := congrArg Complex.im h
    have h2 : √(1 - u ^ 2) = 0 := by
      have h3 := Real.sqrt_nonneg (1 - u ^ 2)
      fin_cases i <;> fin_cases j <;> simp [height] at hij h1 <;> linarith
    have h4 : u ^ 2 = 1 := by
      have := (Real.sqrt_eq_zero (by nlinarith [hu.1, hu.2])).1 h2
      linarith
    rw [or_comm]
    exact mul_self_eq_one_iff.1 (by rw [← sq, h4])

/-- A point of the unit circle is on the upper or on the lower half circle. -/
theorem norm_eq_one_iff {z : ℂ} :
    ‖z‖ = 1 ↔ ∃ k : Fin 2, z ∈ halfCircle k.castSucc '' Icc (-1) 1 := by
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero, Complex.sq_norm,
    Complex.normSq_apply]
  constructor
  · intro h
    have hre : z.re ∈ Icc (-1 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
    have him : 1 - z.re ^ 2 = z.im ^ 2 := by linarith
    rcases le_total 0 z.im with h0 | h0
    · exact ⟨0, z.re, hre, Complex.ext rfl ((congrArg Real.sqrt him).trans (Real.sqrt_sq h0))⟩
    · have : √(1 - z.re ^ 2) = -z.im := by
        rw [him, ← neg_sq, Real.sqrt_sq (by linarith)]
      exact ⟨1, z.re, hre, Complex.ext rfl (neg_eq_iff_eq_neg.2 this)⟩
  · rintro ⟨k, u, hu, rfl⟩
    have : height k.castSucc u ^ 2 = 1 - u ^ 2 := by
      have := Real.sq_sqrt (show 0 ≤ 1 - u ^ 2 by nlinarith [hu.1, hu.2])
      fin_cases k
      · exact this
      · exact (neg_sq _).trans this
    show u * u + height k.castSucc u * height k.castSucc u = 1
    linarith

/-- The arcs cover the circle with a diameter. -/
theorem circleWithDiameter_eq : circleWithDiameter = ⋃ k, halfCircle k '' Icc (-1) 1 := by
  ext z
  rw [circleWithDiameter, mem_union, mem_sphere_zero_iff_norm, norm_eq_one_iff, mem_iUnion]
  refine (or_congr_right ⟨?_, ?_⟩).trans
    (Fin.exists_fin_succ' (P := fun k : Fin 3 => z ∈ halfCircle k '' Icc (-1) 1)).symm
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    exact ⟨b - a, ⟨by linarith, by linarith⟩, Complex.ext (by simp [halfCircle]; ring)
      (by simp [halfCircle, height])⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨(1 - u) / 2, (1 + u) / 2, by linarith [hu.2], by linarith [hu.1], by ring,
      Complex.ext (by simp [halfCircle]; ring) (by simp [halfCircle, height])⟩

/-! ### The circle -/

/-- The upper and the lower half circle meet only in their ends. -/
theorem isDrawing_circle :
    IsDrawing (fun _ : Fin 2 => ((0, 1) : Fin 2 × Fin 2)) ![(-1 : ℂ), 1]
      fun k => halfCircle k.castSucc where
  injective := isDrawing_halfCircle.injective
  continuousOn _ := isDrawing_halfCircle.continuousOn _
  injOn _ := isDrawing_halfCircle.injOn _
  start k := isDrawing_halfCircle.start k.castSucc
  stop k := isDrawing_halfCircle.stop k.castSucc
  meet _ _ hij := isDrawing_halfCircle.meet _ _ ((Fin.castSucc_injective 2).ne hij)

/-- The two arcs cover the circle. -/
theorem nonempty_homeomorph_circle :
    Nonempty (Circle ≃ₜ (⋃ k : Fin 2, halfCircle k.castSucc '' Icc (-1) 1 : Set ℂ)) := by
  have h : range ((↑) : Circle → ℂ) = ⋃ k : Fin 2, halfCircle k.castSucc '' Icc (-1) 1 := by
    ext z
    rw [mem_iUnion, ← norm_eq_one_iff]
    exact ⟨fun ⟨w, hw⟩ => hw ▸ Circle.norm_coe w,
      fun hz => ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩, rfl⟩⟩
  have e : Circle ≃ₜ range ((↑) : Circle → ℂ) := IsEmbedding.subtypeVal.toHomeomorph
  exact ⟨e.trans (Homeomorph.setCongr h)⟩

/-! ### Edges of a simplex -/

/-- The edge between two vertices, in barycentric coordinates. -/
def simplexEdge {V : Type*} [DecidableEq V] (i : V × V) (u : ℝ) : V → ℝ :=
  Pi.single i.1 ((1 - u) / 2) + Pi.single i.2 ((1 + u) / 2)

/-- Different edges of a simplex meet only in their ends. -/
theorem isDrawing_simplexEdge {V I : Type*} [DecidableEq V] {ends : I → V × V}
    (hne : ∀ i, (ends i).1 ≠ (ends i).2)
    (hinj : ∀ i j, ({(ends i).1, (ends i).2} : Set V) ⊆ {(ends j).1, (ends j).2} → i = j) :
    IsDrawing ends (fun v => Pi.single v (1 : ℝ)) fun i => simplexEdge (ends i) where
  injective i j h := by
    by_contra hij
    have := congrFun h i
    simp [hij] at this
  continuousOn i := by
    refine Continuous.continuousOn (continuous_pi fun k => ?_)
    simp only [simplexEdge, Pi.add_apply, Pi.single_apply]
    split_ifs <;> fun_prop
  injOn i u _ v _ h := by
    have := congrFun h (ends i).1
    simp [simplexEdge, hne i] at this
    linarith
  start i := by simp [simplexEdge]
  stop i := by simp [simplexEdge]
  meet i j hij u hu v hv h := by
    by_contra hu'
    rw [not_or] at hu'
    have h1 : 0 < (1 - u) / 2 := by linarith [lt_of_le_of_ne hu.2 hu'.2]
    have h2 : 0 < (1 + u) / 2 := by linarith [lt_of_le_of_ne hu.1 (Ne.symm hu'.1)]
    have hmem k (hk : 0 < simplexEdge (ends i) u k) : k = (ends j).1 ∨ k = (ends j).2 := by
      have hk := h ▸ hk
      by_contra hk'
      rw [not_or] at hk'
      simp [simplexEdge, hk'.1, hk'.2] at hk
    refine hij (hinj i j (insert_subset (hmem _ ?_) (singleton_subset_iff.2 (hmem _ ?_))))
    · simpa [simplexEdge, hne i] using h1
    · simpa [simplexEdge, (hne i).symm] using h2

/-! ### The edges of a tetrahedron -/

/-- The edges of the standard tetrahedron meet only in their ends. -/
theorem isDrawing_tetrahedron :
    IsDrawing (fun i : {i : Fin 4 × Fin 4 // i.1 < i.2} => i.1) (fun i => Pi.single i 1)
      fun i => simplexEdge i.1 :=
  isDrawing_simplexEdge (fun i => i.2.ne) fun i j h => by
    have h1 := h (mem_insert _ _)
    have h2 := h (mem_insert_of_mem _ rfl)
    have hi := i.2
    have hj := j.2
    simp only [mem_insert_iff, mem_singleton_iff] at h1 h2
    refine Subtype.ext (Prod.ext ?_ ?_) <;> omega

/-- The edges cover the graph. -/
theorem tetrahedralGraph_eq : tetrahedralGraph =
    ⋃ i : {i : Fin 4 × Fin 4 // i.1 < i.2}, simplexEdge i.1 '' Icc (-1) 1 := by
  ext x
  rw [mem_iUnion]
  constructor
  · rintro ⟨⟨hx0, hx1⟩, i, j, h⟩
    obtain ⟨i, j, hlt, h⟩ : ∃ i j : Fin 4, i < j ∧ ∀ k, k ≠ i → k ≠ j → x k = 0 := by
      rcases lt_trichotomy i j with hlt | rfl | hlt
      · exact ⟨i, j, hlt, h⟩
      · obtain ⟨j, hj⟩ := exists_ne i
        rcases lt_or_gt_of_ne hj with hlt | hlt
        · exact ⟨j, i, hlt, fun k _ hk => h k hk hk⟩
        · exact ⟨i, j, hlt, fun k hk _ => h k hk hk⟩
      · exact ⟨j, i, hlt, fun k h1 h2 => h k h2 h1⟩
    have hsum : x i + x j = 1 := by
      rw [← hx1, ← Finset.sum_pair hlt.ne]
      refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
      rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      exact h k hk.1 hk.2
    refine ⟨⟨(i, j), hlt⟩, x j - x i, ⟨by linarith [hx0 j], by linarith [hx0 i]⟩, ?_⟩
    funext k
    rcases eq_or_ne k i with rfl | hki
    · simp [simplexEdge, hlt.ne]
      linarith
    rcases eq_or_ne k j with rfl | hkj
    · simp [simplexEdge, hlt.ne']
      linarith
    · simp [simplexEdge, hki, hkj, h k hki hkj]
  · rintro ⟨i, u, hu, rfl⟩
    refine ⟨⟨fun k => ?_, ?_⟩, i.1.1, i.1.2, fun k h1 h2 => by simp [simplexEdge, h1, h2]⟩
    · refine add_nonneg ?_ ?_ <;> rw [Pi.single_apply] <;> split_ifs <;> linarith [hu.1, hu.2]
    · simp only [simplexEdge, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single',
        Finset.mem_univ, if_true]
      ring

end Published2.Links.SimpleLink

end
