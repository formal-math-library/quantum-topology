/-
Idealizations with given points at infinity.
-/
import Canon.Lemmas.Hyperbolic.IdealLifts
import Canon.Lemmas.FurtherNotions.IdealDegree.EqualCounts

/-!
# Idealizations with given points at infinity

Let the corners of glued tetrahedra have points at infinity and their edges points of hyperbolic
space, so that elements of the group of a complete hyperbolic manifold carry those of a triangle to
those of the triangle to which it is glued. Each tetrahedron without its corners is mapped to
hyperbolic space by combinations of null vectors of its corners, scaled by the points of the edges.
These maps lie over one map of the glued space, which need not extend to the vertices, and form an
idealization of it.

## Main definitions and results

* `FurtherNotions.IdealDegree.edgeSum`: the combination of null vectors.
* `FurtherNotions.IdealDegree.exists_idealizationData_edgeLift`, `exists_idealizationData`
-/

noncomputable section

open Set Filter Topology Hyperbolic Hyperbolic.SiteCells Hyperbolic.CompleteStructure Complex
  ComplexConjugate
open scoped MatrixGroups OnePoint

namespace FurtherNotions.IdealDegree

/-- Points of hyperbolic space tend to a point at infinity when the values of its null vector get
small against those of a positive vector. -/
theorem tendsto_idealNhds_of_polar {α : Type*} {l : Filter α} {p : α → UpperHalfSpace}
    {w : OnePoint ℂ}
    (h : Tendsto (fun a => polar (infinityVector w) (ofPoint (p a)) /
      polar ((1, 1, 0) : Space) (ofPoint (p a))) l (𝓝 0)) : Tendsto p l (idealNhds w) := by
  have hT (q : UpperHalfSpace) :
      polar ((1, 1, 0) : Space) (ofPoint q) = (normSq q.z + q.t ^ 2 + 1) / q.t := by
    simp [polar_apply, ofPoint]
    ring
  have hn (q : UpperHalfSpace) : 0 < normSq q.z + q.t ^ 2 + 1 := by
    have := normSq_nonneg q.z
    positivity
  induction w using OnePoint.rec with
  | infty =>
    rw [tendsto_idealNhds_infty_iff, ← Metric.cobounded_eq_cocompact,
      ← tendsto_norm_atTop_iff_cobounded, tendsto_atTop]
    intro b
    filter_upwards [h.eventually_lt_const (show (0 : ℝ) < 1 / (2 * b ^ 2 + 1) by positivity)]
      with a ha
    rw [hT, show polar (infinityVector ∞) (ofPoint (p a)) = 1 / (p a).t by
      simp [infinityVector, PreBloch.coord, polar_infty_ofPoint], div_div_div_cancel_right₀
      (p a).t_pos.ne', one_div_lt_one_div (hn _) (by positivity)] at ha
    have h2 := (norm_sq_le_normSq_add (p a)).2
    nlinarith [norm_nonneg ((p a).z, (p a).t)]
  | coe b =>
    rw [tendsto_idealNhds_coe_iff]
    set r : α → ℝ := fun a => normSq ((p a).z - b) + (p a).t ^ 2
    have hr (a : α) : polar (infinityVector b) (ofPoint (p a)) = r a / (p a).t := by
      have := (p a).t_pos.ne'
      simp [infinityVector, PreBloch.coord, polar_apply, ofPoint, r, normSq_apply]
      field_simp
      ring
    have hz (a : α) : normSq (p a).z + (p a).t ^ 2 + 1 ≤ 2 * r a + (2 * normSq b + 1) := by
      simp only [r, normSq_apply, sub_re, sub_im]
      nlinarith [sq_nonneg ((p a).z.re - 2 * b.re), sq_nonneg ((p a).z.im - 2 * b.im),
        sq_nonneg (p a).t]
    have h0 (a : α) : 0 ≤ r a := add_nonneg (normSq_nonneg _) (sq_nonneg _)
    have hr0 : Tendsto r l (𝓝 0) := by
      refine squeeze_zero' (.of_forall h0) ?_
        (by simpa using h.const_mul (2 * (2 * normSq b + 1)))
      filter_upwards [h.eventually_lt_const (show (0 : ℝ) < 1 / 4 by norm_num)] with a ha
      rw [hT, hr, div_div_div_cancel_right₀ (p a).t_pos.ne'] at ha ⊢
      have h1 := div_mul_cancel₀ (r a) (hn (p a)).ne'
      have h2 : 0 ≤ r a / (normSq (p a).z + (p a).t ^ 2 + 1) := div_nonneg (h0 a) (hn _).le
      nlinarith [mul_le_mul_of_nonneg_left (hz a) h2, h0 a, normSq_nonneg b]
    have hs : Tendsto (fun a => √(r a)) l (𝓝 0) := by simpa using hr0.sqrt
    refine (tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
      (fun a => ?_) hs)).prodMk_nhds (squeeze_zero (fun a => (p a).t_pos.le) (fun a => ?_) hs)
    · rw [Complex.norm_def]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    · rw [← Real.sqrt_sq (p a).t_pos.le]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (normSq_nonneg _))

/-- The polar form of two null vectors. -/
theorem polar_infinityVector (w w' : OnePoint ℂ) :
    polar (infinityVector w) (infinityVector w') = normSq (PreBloch.det w w') := by
  simp [polar_apply, infinityVector, PreBloch.det, normSq_apply]
  ring

/-- A sum of vectors of the closed cone, two of which are independent, lies in the open cone. -/
theorem sum_mem_future {ι : Type*} {s : Finset ι} {N : ι → Space} (hN : ∀ i ∈ s, N i ∈ causal)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hij : 0 < polar (N i) (N j)) : ∑ k ∈ s, N k ∈ future := by
  have hc : ∑ k ∈ s, N k ∈ causal :=
    Finset.sum_induction N (· ∈ causal) (fun _ _ => add_mem_causal) (by simp [causal, quad]) hN
  have h1 : polar (N i) (N j) ≤ polar (∑ k ∈ s, N k) (∑ k ∈ s, N k) := by
    rw [map_sum]
    refine le_trans ?_ (Finset.single_le_sum (f := fun k => polar (∑ k ∈ s, N k) (N k))
      (fun k hk => polar_nonneg hc (hN k hk)) hi)
    rw [polar_comm (∑ k ∈ s, N k), map_sum]
    exact Finset.single_le_sum (f := fun k => polar (N i) (N k))
      (fun k hk => polar_nonneg (hN i hi) (hN k hk)) hj
  rw [polar_self] at h1
  have hq : 0 < quad (∑ k ∈ s, N k) := by linarith
  refine ⟨hc.1.lt_of_ne' fun h => ?_, hq⟩
  rw [quad, h, zero_mul, zero_sub] at hq
  linarith [normSq_nonneg (∑ k ∈ s, N k).2.2]

/-- The null vector of a point at infinity with the value one at a point of hyperbolic space. -/
def scaledVector (w : OnePoint ℂ) (y : UpperHalfSpace) : Space :=
  (polar (infinityVector w) (ofPoint y))⁻¹ • infinityVector w

/-- The values of null vectors at points are positive. -/
theorem polar_infinityVector_pos (w : OnePoint ℂ) {x : Space} (hx : x ∈ future) :
    0 < polar (infinityVector w) x := by
  rw [polar_comm]
  exact polar_pos hx (infinityVector_mem_causal w).1 (infinityVector_mem_causal w).2

/-- The scaled vectors are positive semidefinite. -/
theorem scaledVector_mem_causal (w : OnePoint ℂ) (y : UpperHalfSpace) : scaledVector w y ∈ causal :=
  smul_mem_causal (inv_pos.2 (polar_infinityVector_pos w (ofPoint_mem_future y))).le
    (infinityVector_mem_causal w).1

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}

/-- The group moves the scaled vectors with their points. -/
theorem linearAction_scaledVector (hΓ : S.IsOriented) (γ : S.Γ) (w : OnePoint ℂ)
    (y : UpperHalfSpace) :
    letI := infinityAction hΓ
    S.linearAction hΓ γ (scaledVector w y) = scaledVector (γ • w) (γ • y) := by
  let _ := infinityAction hΓ
  obtain ⟨κ, hκ, h⟩ := exists_smul_infinityVector hΓ γ w
  have e := S.polar_linearAction_ofPoint hΓ γ (infinityVector w) y
  rw [h, map_smul, LinearMap.smul_apply, smul_eq_mul] at e
  rw [scaledVector, map_smul, h, smul_smul, ← e]
  show _ = (polar (infinityVector (γ • w))
    (ofPoint ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) y)))⁻¹ • infinityVector (γ • w)
  congr 1
  rw [mul_inv, mul_right_comm, inv_mul_cancel₀ hκ.ne', one_mul]

/-- The combination of the null vectors of the vertices of a simplex, scaled by points of the
edges, with cubic weights that vanish at the vertices. -/
def edgeSum {n : ℕ} (v : Fin n → OnePoint ℂ) (y : Fin n → Fin n → UpperHalfSpace)
    (x : Fin n → ℝ) : Space :=
  ∑ p : Fin n × Fin n, if p.1 = p.2 then 0 else
    (x p.1 ^ 2 * x p.2) • scaledVector (v p.1) (y (min p.1 p.2) (max p.1 p.2))

/-- The group moves the combination with the points. -/
theorem linearAction_edgeSum (hΓ : S.IsOriented) {n : ℕ} {v v' : Fin n → OnePoint ℂ}
    {y y' : Fin n → Fin n → UpperHalfSpace} {γ : S.Γ} (x : Fin n → ℝ) :
    letI := infinityAction hΓ
    (∀ i, γ • v i = v' i) → (∀ i j, i < j → γ • y i j = y' i j) →
      S.linearAction hΓ γ (edgeSum v y x) = edgeSum v' y' x := by
  let _ := infinityAction hΓ
  intro hv hy
  rw [edgeSum, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs with h
  · rw [map_zero]
  · rw [map_smul, linearAction_scaledVector, hv, hy _ _ (min_lt_max.2 h)]

/-- The combination on a face. -/
theorem edgeSum_eq_of_eq_zero {n : ℕ} (v : Fin (n + 1) → OnePoint ℂ)
    (y : Fin (n + 1) → Fin (n + 1) → UpperHalfSpace) {x : Fin (n + 1) → ℝ} {a : Fin (n + 1)}
    (ha : x a = 0) :
    edgeSum v y x = edgeSum (v ∘ a.succAbove) (fun i j => y (a.succAbove i) (a.succAbove j))
      (x ∘ a.succAbove) := by
  have hm := (Fin.strictMono_succAbove a).monotone
  simp only [edgeSum, Fintype.sum_prod_type, Fin.sum_univ_succAbove _ a, ha, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, mul_zero, zero_smul, ite_self,
    Finset.sum_const_zero, zero_add, Function.comp_apply, Fin.succAbove_right_inj, hm.map_min,
    hm.map_max]

/-- The combination lies in the open cone when the vertices are different and the point of the
simplex is not a vertex. -/
theorem edgeSum_mem_future {n : ℕ} {v : Fin n → OnePoint ℂ} (hv : Function.Injective v)
    (y : Fin n → Fin n → UpperHalfSpace) {x : stdSimplex ℝ (Fin n)}
    (hx : ∀ i, x ≠ stdSimplex.vertex i) :
    edgeSum v y x ∈ future := by
  obtain ⟨c, d, hcd, hc, hd⟩ := stdSimplex.exists_ne_zero_pair hx
  have hc' := (x.2.1 c).lt_of_ne' hc
  have hd' := (x.2.1 d).lt_of_ne' hd
  refine sum_mem_future (i := (c, d)) (j := (d, c)) (fun p _ => ?_) (Finset.mem_univ _)
    (Finset.mem_univ _) ?_
  · split_ifs
    · simp [causal, quad]
    · exact smul_mem_causal (mul_nonneg (sq_nonneg _) (x.2.1 _)) (scaledVector_mem_causal _ _)
  · rw [if_neg hcd, if_neg hcd.symm, scaledVector, scaledVector, smul_smul, smul_smul, map_smul,
      map_smul, LinearMap.smul_apply, polar_infinityVector]
    have h := normSq_pos.2 fun h => hv.ne hcd ((PreBloch.det_eq_zero_iff _ _).1 h)
    have h1 (w : OnePoint ℂ) (q : UpperHalfSpace) :=
      inv_pos.2 (polar_infinityVector_pos w (ofPoint_mem_future q))
    simp only [smul_eq_mul]
    have := h1 (v c) (y (min c d) (max c d))
    have := h1 (v d) (y (min d c) (max d c))
    change 0 < x c at hc'
    change 0 < x d at hd'
    positivity

open scoped Classical in
/-- The point of hyperbolic space on the ray of a vector of the open cone; its values at other
vectors are not used. -/
def conePoint (x : Space) : UpperHalfSpace :=
  if h : x ∈ future then rayPoint x h else UpperHalfSpace.mk 0 1 one_pos

/-- A vector of the open cone is a multiple of the vector of its point. -/
theorem smul_ofPoint_conePoint {x : Space} (hx : x ∈ future) :
    √(quad x) • ofPoint (conePoint x) = x := by
  rw [conePoint, dif_pos hx, smul_ofPoint_rayPoint]

/-- The point of a multiple of the vector of a point. -/
theorem conePoint_smul_ofPoint {c : ℝ} (hc : 0 < c) (q : UpperHalfSpace) :
    conePoint (c • ofPoint q) = q := by
  have h := smul_ofPoint_conePoint (smul_mem_future hc (ofPoint_mem_future q))
  rw [quad_smul, quad_ofPoint, mul_one, Real.sqrt_sq hc.le] at h
  exact ofPoint_injective (smul_right_injective Space hc.ne' h)

/-- The point depends continuously on the vector. -/
theorem continuousOn_conePoint : ContinuousOn conePoint future :=
  continuousOn_iff_continuous_domRestrict.2
    (continuous_rayPoint.congr fun x => (dif_pos x.2).symm)

/-- The group moves the points with the vectors. -/
theorem conePoint_linearAction (hΓ : S.IsOriented) (γ : S.Γ) {x : Space} (hx : x ∈ future) :
    conePoint (S.linearAction hΓ γ x) = γ • conePoint x := by
  conv_lhs => rw [← smul_ofPoint_conePoint hx]
  exact (congrArg conePoint ((map_smul _ _ _).trans
    (congrArg _ (S.linearAction_ofPoint hΓ γ _)))).trans
      (conePoint_smul_ofPoint (Real.sqrt_pos.2 hx.2) _)

/-- The map of a tetrahedron to hyperbolic space by the combinations of null vectors. -/
def edgeLift (v : Fin 4 → OnePoint ℂ) (y : Fin 4 → Fin 4 → UpperHalfSpace)
    (x : stdSimplex ℝ (Fin 4)) : UpperHalfSpace :=
  conePoint (edgeSum v y x)

/-- The map goes to the ideal simplex with the vertices. -/
theorem edgeLift_mem_idealSimplex {v : Fin 4 → OnePoint ℂ} (hv : Function.Injective v)
    (y : Fin 4 → Fin 4 → UpperHalfSpace) {x : stdSimplex ℝ (Fin 4)}
    (hx : ∀ i, x ≠ stdSimplex.vertex i) : edgeLift v y x ∈ idealSimplex v := by
  have hX := edgeSum_mem_future hv y hx
  have hs := Real.sqrt_pos.2 hX.2
  rw [idealSimplex_eq_sector]
  refine ⟨fun i => (√(quad (edgeSum v y x)))⁻¹ * ∑ j, if i = j then 0 else
    x i ^ 2 * x j * (polar (infinityVector (v i)) (ofPoint (y (min i j) (max i j))))⁻¹,
    fun i => mul_nonneg (inv_pos.2 hs).le (Finset.sum_nonneg fun j _ => ?_), ?_⟩
  · split_ifs
    · exact le_rfl
    · exact mul_nonneg (mul_nonneg (sq_nonneg _) (x.2.1 _))
        (inv_pos.2 (polar_infinityVector_pos _ (ofPoint_mem_future _))).le
  · rw [edgeLift, ← inv_smul_smul₀ hs.ne' (ofPoint _), smul_ofPoint_conePoint hX, edgeSum,
      Fintype.sum_prod_type, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_smul, Finset.sum_smul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · rw [zero_smul]
    · rw [scaledVector, smul_smul, Function.comp_apply]

/-- The map is continuous away from the vertices. -/
theorem continuousOn_edgeLift {v : Fin 4 → OnePoint ℂ} (hv : Function.Injective v)
    (y : Fin 4 → Fin 4 → UpperHalfSpace) :
    ContinuousOn (edgeLift v y) {x | ∀ i, x ≠ stdSimplex.vertex i} := by
  have hc : Continuous fun x : stdSimplex ℝ (Fin 4) => edgeSum v y x := by
    refine continuous_finsetSum _ fun p _ => ?_
    have h (i : Fin 4) : Continuous fun x : stdSimplex ℝ (Fin 4) => x i :=
      (continuous_apply i).comp continuous_subtype_val
    split_ifs
    · exact continuous_const
    · exact (((h _).pow 2).mul (h _)).smul continuous_const
  exact continuousOn_conePoint.comp hc.continuousOn fun x hx => edgeSum_mem_future hv y hx

/-- The group moves the maps of glued triangles to one another. -/
theorem smul_edgeLift (hΓ : S.IsOriented) {v v' : Fin 4 → OnePoint ℂ} (hv : Function.Injective v)
    {y y' : Fin 4 → Fin 4 → UpperHalfSpace} {γ : S.Γ} {i i' : Fin 4} {x x' : stdSimplex ℝ (Fin 4)}
    (hx : ∀ i, x ≠ stdSimplex.vertex i) (hi : x i = 0) (hi' : x' i' = 0)
    (hxx' : ∀ j, x' (i'.succAbove j) = x (i.succAbove j)) :
    letI := infinityAction hΓ
    (∀ j, γ • v (i.succAbove j) = v' (i'.succAbove j)) →
      (∀ j k, j < k → γ • y (i.succAbove j) (i.succAbove k) =
        y' (i'.succAbove j) (i'.succAbove k)) →
      γ • edgeLift v y x = edgeLift v' y' x' := by
  let _ := infinityAction hΓ
  intro hvv' hyy'
  refine (conePoint_linearAction hΓ γ (edgeSum_mem_future hv y hx)).symm.trans (congrArg _ ?_)
  rw [edgeSum_eq_of_eq_zero v y hi, edgeSum_eq_of_eq_zero v' y' hi',
    show ⇑x' ∘ i'.succAbove = x ∘ i.succAbove from funext hxx']
  exact linearAction_edgeSum hΓ _ hvv' hyy'

/-- **The map tends to the points at infinity of the vertices.** -/
theorem tendsto_edgeLift {v : Fin 4 → OnePoint ℂ} (hv : Function.Injective v)
    (y : Fin 4 → Fin 4 → UpperHalfSpace) (i : Fin 4) :
    Tendsto (edgeLift v y) (𝓝[≠] stdSimplex.vertex i) (idealNhds (v i)) := by
  set N : Fin 4 → Fin 4 → Space := fun j k => scaledVector (v j) (y (min j k) (max j k))
  have hY : ((1, 1, 0) : Space) ∈ future := by simp [future, quad]
  have hW := (infinityVector_mem_causal (v i)).1
  set C := ∑ p : Fin 4 × Fin 4, polar (infinityVector (v i)) (N p.1 p.2)
  obtain ⟨m, hm, hmN⟩ : ∃ m : ℝ, 0 < m ∧ ∀ k, m ≤ polar ((1, 1, 0) : Space) (N i k) := by
    obtain ⟨k, hk⟩ := Finite.exists_min fun k => polar ((1, 1, 0) : Space) (N i k)
    refine ⟨_, ?_, hk⟩
    rw [polar_comm]
    simp only [N, scaledVector, map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact mul_pos (inv_pos.2 (polar_infinityVector_pos _ (ofPoint_mem_future _)))
      (polar_infinityVector_pos _ hY)
  have hNc (p : Fin 4 × Fin 4) : N p.1 p.2 ∈ causal := scaledVector_mem_causal _ _
  have hlim : Tendsto (fun x : stdSimplex ℝ (Fin 4) => C / m * ((1 - x i) / x i ^ 2))
      (𝓝[≠] stdSimplex.vertex i) (𝓝 0) := by
    have hx : Continuous fun x : stdSimplex ℝ (Fin 4) => x i :=
      (continuous_apply i).comp continuous_subtype_val
    have h1 : ContinuousAt (fun x : stdSimplex ℝ (Fin 4) => C / m * ((1 - x i) / x i ^ 2))
        (stdSimplex.vertex i) := continuousAt_const.mul
      ((continuousAt_const.sub hx.continuousAt).div (hx.continuousAt.pow 2) (by simp))
    simpa [ContinuousAt] using h1.mono_left nhdsWithin_le_nhds
  refine tendsto_idealNhds_of_polar (squeeze_zero' ?_ ?_ hlim)
  · exact .of_forall fun x => div_nonneg (polar_infinityVector_pos _ (ofPoint_mem_future _)).le
      (polar_nonneg (future_subset_causal hY) (future_subset_causal (ofPoint_mem_future _)))
  have hpos : ∀ᶠ x : stdSimplex ℝ (Fin 4) in 𝓝[≠] stdSimplex.vertex i, 0 < x i :=
    nhdsWithin_le_nhds ((isOpen_lt continuous_const
      ((continuous_apply i).comp continuous_subtype_val)).mem_nhds (by simp))
  filter_upwards [stdSimplex.eventually_ne_vertex i, hpos] with x hx hxi
  have hX := edgeSum_mem_future hv y hx
  have hlt : x i < 1 := stdSimplex.ne_vertex_iff.1 hx i
  have hs := Real.sqrt_pos.2 hX.2
  have key (Z : Space) : polar Z (edgeSum v y x) =
      √(quad (edgeSum v y x)) * polar Z (ofPoint (edgeLift v y x)) := by
    rw [edgeLift, ← smul_eq_mul, ← map_smul, smul_ofPoint_conePoint hX]
  rw [← mul_div_mul_left _ _ hs.ne', ← key, ← key]
  have hval (Z : Space) : polar Z (edgeSum v y x) = ∑ p : Fin 4 × Fin 4,
      if p.1 = p.2 then 0 else x p.1 ^ 2 * x p.2 * polar Z (N p.1 p.2) := by
    rw [edgeSum, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs
    · rw [map_zero]
    · rw [map_smul, smul_eq_mul]
  have hx0 (k : Fin 4) : 0 ≤ x k := x.2.1 k
  have h1 : polar (infinityVector (v i)) (edgeSum v y x) ≤ (1 - x i) ^ 2 * C := by
    rw [hval, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    have h0 := polar_nonneg hW (hNc p)
    split_ifs with hp
    · positivity
    rcases eq_or_ne p.1 i with hi | hi
    · have : polar (infinityVector (v i)) (N p.1 p.2) = 0 := by
        simp [N, scaledVector, hi, polar_infinityVector, (PreBloch.det_eq_zero_iff _ _).2 rfl]
      rw [this, mul_zero, mul_zero]
    · have h2 := Finset.add_le_sum (fun k _ => hx0 k) (Finset.mem_univ p.1) (Finset.mem_univ i) hi
      rw [stdSimplex.sum_eq_one] at h2
      refine mul_le_mul_of_nonneg_right ?_ h0
      calc x p.1 ^ 2 * x p.2 ≤ x p.1 ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left (stdSimplex.le_one x _) (sq_nonneg _)
        _ ≤ (1 - x i) ^ 2 := by
            rw [mul_one]
            exact pow_le_pow_left₀ (hx0 _) (by linarith) 2
  have h2 : x i ^ 2 * (1 - x i) * m ≤ polar ((1, 1, 0) : Space) (edgeSum v y x) := by
    rw [hval, Fintype.sum_prod_type]
    refine le_trans ?_ (Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun k _ => ?_)
      (Finset.mem_univ i))
    · have hs := stdSimplex.sum_eq_one x
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hs
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), if_pos rfl, zero_add,
        show 1 - x i = ∑ k ∈ Finset.univ.erase i, x k by linarith, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun k hk => ?_
      rw [if_neg (Finset.ne_of_mem_erase hk).symm]
      exact mul_le_mul_of_nonneg_left (hmN k) (mul_nonneg (sq_nonneg _) (hx0 k))
    · dsimp only
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (mul_nonneg (sq_nonneg _) (hx0 _))
          (polar_nonneg (future_subset_causal hY) (hNc (j, k)))
  have h3 : 0 < 1 - x i := by linarith
  calc _ ≤ (1 - x i) ^ 2 * C / (x i ^ 2 * (1 - x i) * m) :=
        div_le_div₀ (mul_nonneg (sq_nonneg _)
          (Finset.sum_nonneg fun p _ => polar_nonneg hW (hNc p))) h1 (by positivity) h2
    _ = _ := by field_simp

/-- Two points of a simplex with the same coordinates on a side have the same other coordinate. -/
theorem apply_eq_apply_of_succAbove {n : ℕ} {x x' : stdSimplex ℝ (Fin (n + 1))} {i i' : Fin (n + 1)}
    (h : ∀ j, x' (i'.succAbove j) = x (i.succAbove j)) : x' i' = x i := by
  have h1 := (stdSimplex.sum_eq_one x').trans (stdSimplex.sum_eq_one x).symm
  rw [Fin.sum_univ_succAbove _ i', Fin.sum_univ_succAbove _ i] at h1
  simpa only [h, add_left_inj] using h1

/-- **Idealizations with given points at infinity.** Points at infinity of the corners of glued
tetrahedra, different for each tetrahedron, and points of hyperbolic space for the edges, all
matched over glued triangles by elements of the group, come from an idealization of a map of the
glued space, whose lifts are the maps by the combinations of null vectors. -/
theorem exists_idealizationData_edgeLift (hΓ : S.IsOriented) {K : OrderedGluing}
    {v : Fin K.numTet → Fin 4 → OnePoint ℂ} (hv : ∀ t, Function.Injective (v t))
    {y : Fin K.numTet → Fin 4 → Fin 4 → UpperHalfSpace} :
    letI := infinityAction hΓ
    (∀ a : Fin K.numTet × Fin 4, ∃ γ : S.Γ,
      (∀ j, γ • v a.1 (a.2.succAbove j) = v (K.partner a).1 ((K.partner a).2.succAbove j)) ∧
      ∀ i j, i < j → γ • y a.1 (a.2.succAbove i) (a.2.succAbove j) =
        y (K.partner a).1 ((K.partner a).2.succAbove i) ((K.partner a).2.succAbove j)) →
    ∃ (f : K.Space → CuspCompactification S.Γ) (I : IdealizationData S.Γ K f), I.point = v ∧
      I.lift = fun t => edgeLift (v t) (y t) := by
  let _ := infinityAction hΓ
  intro hglue
  let F : Fin K.numTet × stdSimplex ℝ (Fin 4) → CuspCompactification S.Γ := fun p =>
    CuspCompactification.mk (CuspidalHalfSpace.ofPoint
      (if ∀ i, p.2 i < 1 then edgeLift (v p.1) (y p.1) p.2 else UpperHalfSpace.mk 0 1 one_pos))
  have hF (a b) (h : K.GlueStep a b) : F a = F b := by
    obtain ⟨t, x⟩ := a
    obtain ⟨_, x'⟩ := b
    obtain ⟨i, hi, rfl, hj⟩ := h
    change x i = 0 at hi
    change ∀ j, x' ((K.partner (t, i)).2.succAbove j) = x (i.succAbove j) at hj
    have hi' := (apply_eq_apply_of_succAbove hj).trans hi
    have hx : (∀ k, x k < 1) ↔ ∀ k, x' k < 1 := by
      rw [Fin.forall_iff_succAbove i, Fin.forall_iff_succAbove (K.partner (t, i)).2, hi, hi']
      simp only [hj]
    obtain ⟨γ, hγ, hγ'⟩ := hglue (t, i)
    simp only [F, ← hx]
    split_ifs with h
    · rw [← smul_edgeLift hΓ (hv t) (stdSimplex.ne_vertex_iff.2 h) hi hi' hj hγ hγ']
      exact (CuspCompactification.mk_ofPoint_eq_mk_ofPoint_iff _ _).2 ⟨γ, γ.2, rfl⟩
    · rfl
  exact ⟨Quot.lift F hF, IdealizationData.ofLifts hΓ (fun t => edgeLift (v t) (y t))
    (fun t => continuousOn_edgeLift (hv t) _) (fun t x hx => congrArg (CuspCompactification.mk ∘ _)
      (if_pos (stdSimplex.ne_vertex_iff.1 hx)).symm) v hv fun t => tendsto_edgeLift (hv t) _, rfl,
    rfl⟩

/-- The lifts of such an idealization go to the ideal simplices and tend to the points at
infinity. -/
theorem exists_idealizationData (hΓ : S.IsOriented) {K : OrderedGluing}
    {v : Fin K.numTet → Fin 4 → OnePoint ℂ} (hv : ∀ t, Function.Injective (v t))
    {y : Fin K.numTet → Fin 4 → Fin 4 → UpperHalfSpace} :
    letI := infinityAction hΓ
    (∀ a : Fin K.numTet × Fin 4, ∃ γ : S.Γ,
      (∀ j, γ • v a.1 (a.2.succAbove j) = v (K.partner a).1 ((K.partner a).2.succAbove j)) ∧
      ∀ i j, i < j → γ • y a.1 (a.2.succAbove i) (a.2.succAbove j) =
        y (K.partner a).1 ((K.partner a).2.succAbove i) ((K.partner a).2.succAbove j)) →
    ∃ (f : K.Space → CuspCompactification S.Γ) (I : IdealizationData S.Γ K f), I.point = v ∧
      (∀ t x, (∀ i, x ≠ stdSimplex.vertex i) → I.lift t x ∈ idealSimplex (v t)) ∧
      ∀ t i, Tendsto (I.lift t) (𝓝[≠] stdSimplex.vertex i) (idealNhds (v t i)) := by
  let _ := infinityAction hΓ
  intro hglue
  obtain ⟨f, I, hI, hl⟩ := exists_idealizationData_edgeLift hΓ hv hglue
  refine ⟨f, I, hI, fun t x => ?_, fun t => ?_⟩ <;> rw [hl]
  exacts [edgeLift_mem_idealSimplex (hv t) _, tendsto_edgeLift (hv t) _]

end FurtherNotions.IdealDegree

end
