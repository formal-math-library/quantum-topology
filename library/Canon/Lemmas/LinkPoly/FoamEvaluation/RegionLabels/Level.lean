/-
The winding number of a cycle of triangles in space, with coefficients.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.RegionLabels.SignedCone
import Canon.Lemmas.PL.CodimensionTwo

/-!
# The level function of a cycle of triangles

Let the triangles of a complex in space carry coefficients that form a cycle, and let none of their
planes contain the origin.  The signed tetrahedra over the triangles, with the coefficients, add up
to a function on the points in general position, the `level`.  It is constant near every point off
the triangles, and passing through a triangle changes it by the coefficient.

## Main results

* `GlFoam.RegionLabels.eventually_label_eq_label`: off the triangles the label is locally constant.
* `GlFoam.RegionLabels.exists_label_sides`: the labels on the two sides of a triangle.
-/

namespace GlFoam

open Triangulation Set Filter Topology

namespace RegionLabels

section Cycle

variable {A : Type*} [AddCommGroup A] {T : ℕ} {p : Fin T → Fin 3 → (ℝ × ℝ) × ℝ} {m : Fin T → A}

/-- Over a cycle, weights that change sign with the direction of the side add up to zero. -/
theorem sum_sides_eq_zero
    (hm : ∀ v w, ∑ s with tail p s = v ∧ head p s = w, m s.1 =
      ∑ s with tail p s = w ∧ head p s = v, m s.1)
    (δ : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ → ℤ)
    (hδ : ∀ s, δ (tail p s) (head p s) + δ (head p s) (tail p s) = 0) (h0 : ∀ v, δ v v = 0) :
    ∑ s, δ (tail p s) (head p s) • m s.1 = 0 := by
  have hV : ∀ s ∈ (Finset.univ : Finset (Fin T × Fin 3)),
      (tail p s, head p s) ∈ Finset.univ.image (tail p) ×ˢ Finset.univ.image (tail p) := fun s _ =>
    Finset.mk_mem_product (Finset.mem_image_of_mem _ (Finset.mem_univ s))
      (Finset.mem_image.2 ⟨(s.1, s.2 + 1), Finset.mem_univ _, rfl⟩)
  rw [← Finset.sum_fiberwise_of_maps_to hV]
  have hin : ∀ e : ((ℝ × ℝ) × ℝ) × (ℝ × ℝ) × ℝ,
      ∑ s with (tail p s, head p s) = e, δ (tail p s) (head p s) • m s.1 =
        δ e.1 e.2 • ∑ s with tail p s = e.1 ∧ head p s = e.2, m s.1 := fun e => by
    rw [Finset.smul_sum]
    refine Finset.sum_congr (Finset.filter_congr fun s _ => Prod.ext_iff) fun s hs => ?_
    obtain ⟨h₁, h₂⟩ := (Finset.mem_filter.1 hs).2
    rw [h₁, h₂]
  simp only [hin]
  refine Finset.sum_involution (fun e _ => e.swap) (fun e _ => ?_) (fun e _ he h => ?_)
    (fun e he => ?_) fun e _ => Prod.swap_swap e
  · rw [Prod.fst_swap, Prod.snd_swap, hm e.2 e.1, ← add_smul]
    by_cases h : ∃ s, tail p s = e.1 ∧ head p s = e.2
    · obtain ⟨s, h₁, h₂⟩ := h
      rw [← h₁, ← h₂, hδ, zero_smul]
    · rw [Finset.filter_eq_empty_iff.2 fun s _ hs => h ⟨s, hs⟩, Finset.sum_empty, smul_zero]
  · have h' : e.2 = e.1 := congrArg Prod.fst h
    exact he (by rw [h', h0, zero_smul])
  · rw [Finset.mem_product] at he ⊢
    exact he.symm

variable (p m) in
/-- The winding number of the cycle with respect to the apex `0`, with coefficients. -/
noncomputable def level (x : (ℝ × ℝ) × ℝ) : A :=
  -∑ t, coneSign (p t 0) (p t 1) (p t 2) x • m t

variable (p) in
/-- The points off the planes through `0` and the sides. -/
def generic : Set ((ℝ × ℝ) × ℝ) := {x | ∀ s, det3 (tail p s) (head p s) x ≠ 0}

theorem notMem_span_of_generic {x : (ℝ × ℝ) × ℝ} (hx : x ∈ generic p) (s : Fin T × Fin 3) :
    x ∉ Submodule.span ℝ {tail p s} := fun hs => by
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hs
  refine hx s ?_
  simp only [det3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem range_eq_triple (a : Fin 3 → (ℝ × ℝ) × ℝ) : range a = {a 0, a 1, a 2} := by
  ext x
  simp [Fin.exists_fin_succ, eq_comm]

/-- Near a point off the triangles and off the lines through the vertices, the level is constant. -/
theorem exists_eventually_level (hD : ∀ t, det3 (p t 0) (p t 1) (p t 2) ≠ 0)
    (hm : ∀ v w, ∑ s with tail p s = v ∧ head p s = w, m s.1 =
      ∑ s with tail p s = w ∧ head p s = v, m s.1)
    {x₀ : (ℝ × ℝ) × ℝ} (hx : ∀ t, x₀ ∉ convexHull ℝ (range (p t)))
    (hx' : ∀ s, x₀ ∉ Submodule.span ℝ {tail p s}) :
    ∀ᶠ x in 𝓝 x₀, x ∈ generic p → ∀ᶠ y in 𝓝 x₀, y ∈ generic p → level p m y = level p m x := by
  choose κ hκ using fun t => exists_eventually_coneSign (hD t)
    (by rw [← range_eq_triple]; exact hx t) (hx' (t, 0)) (hx' (t, 1)) (hx' (t, 2))
  have key := eventually_all.2 hκ
  refine key.mono fun x hx hxg => key.mono fun y hy hyg => ?_
  set δ : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ → ℤ := fun v w => wall v w x₀ y - wall v w x₀ x
  have hsum := sum_sides_eq_zero hm δ (fun s => ?_) fun v => ?_
  · rw [Fintype.sum_prod_type] at hsum
    rw [level, level, neg_inj, ← sub_eq_zero, ← Finset.sum_sub_distrib, ← hsum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← sub_smul, Fin.sum_univ_three, ← add_smul, ← add_smul]
    congr 1
    rw [hy t (hyg (t, 1)) (hyg (t, 2)) (hyg (t, 0)), hx t (hxg (t, 1)) (hxg (t, 2)) (hxg (t, 0))]
    simp only [δ, tail, head, Fin.isValue, zero_add, show (1 : Fin 3) + 1 = 2 from rfl,
      show (2 : Fin 3) + 1 = 0 from rfl]
    ring
  · have h₁ := wall_add_wall (x₀ := x₀) (hyg s)
    have h₂ := wall_add_wall (x₀ := x₀) (hxg s)
    simp only [δ]
    linarith
  · simp [δ, wall_self]

theorem isLinearMap_det3 (a b : (ℝ × ℝ) × ℝ) : IsLinearMap ℝ (det3 a b) :=
  ⟨fun x y => by simp only [det3, Prod.fst_add, Prod.snd_add]; ring,
    fun r x => by simp only [det3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring⟩

theorem det3_side_eq (s : Fin T × Fin 3) : det3 (tail p s) (head p s) (p s.1 (s.2 + 2)) =
    det3 (p s.1 0) (p s.1 1) (p s.1 2) := by
  obtain ⟨t, k⟩ := s
  fin_cases k
  · rfl
  · exact det3_rotate _ _ _
  · exact (det3_rotate _ _ _).trans (det3_rotate _ _ _)

theorem det3_side_ne_zero (hD : ∀ t, det3 (p t 0) (p t 1) (p t 2) ≠ 0) (s : Fin T × Fin 3) :
    det3 (tail p s) (head p s) (p s.1 (s.2 + 2)) ≠ 0 := by
  rw [det3_side_eq]
  exact hD s.1

theorem dense_generic (hD : ∀ t, det3 (p t 0) (p t 1) (p t 2) ≠ 0) : Dense (generic p) := by
  have h : generic p = ⋂ s, {x | det3 (tail p s) (head p s) x ≠ 0} := by
    ext x
    simp [generic]
  have key : ∀ s : Fin T × Fin 3, IsOpen {x | det3 (tail p s) (head p s) x ≠ 0} ∧
      Dense {x | det3 (tail p s) (head p s) x ≠ 0} := fun s => by
    have h₁ := PL.isOpen_and_dense_setOf_sub_notMem (0 : (ℝ × ℝ) × ℝ)
      ((isLinearMap_det3 (tail p s) (head p s)).mk' _).ker
    have h₂ : ((isLinearMap_det3 (tail p s) (head p s)).mk' _).ker ≠ ⊤ := fun e =>
      det3_side_ne_zero hD s (LinearMap.mem_ker.1 (e ▸ Submodule.mem_top))
    simpa [h₂] using h₁
  rw [h]
  exact dense_iInter_of_isOpen (fun s => (key s).1) fun s => (key s).2

variable (p m) in
open Classical in
/-- The label of a point: the common level of the nearby points in general position. -/
noncomputable def label (x₀ : (ℝ × ℝ) × ℝ) : A :=
  if h : ∃ κ : A, ∀ᶠ y in 𝓝 x₀, y ∈ generic p → level p m y = κ then h.choose else 0

theorem eventually_label (hD : ∀ t, det3 (p t 0) (p t 1) (p t 2) ≠ 0) {x₀ : (ℝ × ℝ) × ℝ}
    (h : ∀ᶠ x in 𝓝 x₀, x ∈ generic p → ∀ᶠ y in 𝓝 x₀, y ∈ generic p → level p m y = level p m x) :
    ∀ᶠ y in 𝓝 x₀, y ∈ generic p → level p m y = label p m x₀ := by
  obtain ⟨x, hxg, hx⟩ :=
    ((mem_closure_iff_frequently.1 (dense_generic hD x₀)).and_eventually h).exists
  have hex : ∃ κ : A, ∀ᶠ y in 𝓝 x₀, y ∈ generic p → level p m y = κ := ⟨_, hx hxg⟩
  rw [label, dif_pos hex]
  exact hex.choose_spec

theorem eventually_label_eq (hD : ∀ t, det3 (p t 0) (p t 1) (p t 2) ≠ 0) {x₀ : (ℝ × ℝ) × ℝ} {κ : A}
    (h : ∀ᶠ y in 𝓝 x₀, y ∈ generic p → level p m y = κ) : ∀ᶠ y in 𝓝 x₀, label p m y = κ := by
  refine (eventually_eventually_nhds.2 h).mono fun y hy => ?_
  have hex : ∃ κ : A, ∀ᶠ z in 𝓝 y, z ∈ generic p → level p m z = κ := ⟨κ, hy⟩
  rw [label, dif_pos hex]
  obtain ⟨z, hzg, hz, hz'⟩ := ((mem_closure_iff_frequently.1 (dense_generic hD y)).and_eventually
    (hy.and hex.choose_spec)).exists
  rw [← hz hzg, hz' hzg]

/-- A function that is constant near every point of a preconnected set is constant on it. -/
theorem eq_of_isPreconnected {X B : Type*} [TopologicalSpace X] {W : Set X}
    (hW : IsPreconnected W) {f : X → B} (hf : ∀ x ∈ W, ∀ᶠ y in 𝓝 x, f y = f x) {x y : X}
    (hx : x ∈ W) (hy : y ∈ W) :
    f x = f y := by
  let _ : TopologicalSpace B := ⊥
  have _ : DiscreteTopology B := ⟨rfl⟩
  exact hW.constant (fun z hz => (tendsto_pure.2 (hf z hz)).mono_right (pure_le_nhds _) |>.mono_left
    nhdsWithin_le_nhds) hx hy

/-- On a convex open set off the triangles the level is constant. -/
theorem level_eq_level (hD : ∀ t, det3 (p t 0) (p t 1) (p t 2) ≠ 0)
    (hm : ∀ v w, ∑ s with tail p s = v ∧ head p s = w, m s.1 =
      ∑ s with tail p s = w ∧ head p s = v, m s.1)
    {C : Set ((ℝ × ℝ) × ℝ)} (hC : Convex ℝ C) (hCo : IsOpen C)
    (hCT : ∀ x ∈ C, ∀ t, x ∉ convexHull ℝ (range (p t))) {x y : (ℝ × ℝ) × ℝ} (hx : x ∈ C)
    (hxg : x ∈ generic p) (hy : y ∈ C) (hyg : y ∈ generic p) : level p m x = level p m y := by
  set S : Set ((ℝ × ℝ) × ℝ) := ⋃ s, Submodule.span ℝ {tail p s}
  have hpre : IsPreconnected (C \ S) := by
    refine PL.isPreconnected_diff_of_affineSubspace hC ⟨x, hCo.interior_eq.symm ▸ hx⟩
      (finite_range fun s => (Submodule.span ℝ {tail p s}).toAffineSubspace) ?_ ?_
    · rintro _ ⟨s, rfl⟩
      have h := finrank_span_le_card (R := ℝ) {tail p s}
      have h3 : Module.finrank ℝ ((ℝ × ℝ) × ℝ) = 3 := by simp
      rw [toFinset_singleton, Finset.card_singleton] at h
      rw [Submodule.toAffineSubspace_direction]
      omega
    · rintro z ⟨hz, -⟩
      obtain ⟨s, hs⟩ := mem_iUnion.1 hz
      exact mem_iUnion₂.2 ⟨_, mem_range_self s, hs⟩
  have hgS : ∀ z ∈ generic p, z ∉ S := fun z hz hzS => by
    obtain ⟨s, hs⟩ := mem_iUnion.1 hzS
    exact notMem_span_of_generic hz s hs
  have hlab : ∀ z ∈ C \ S, ∀ᶠ y in 𝓝 z, y ∈ generic p → level p m y = label p m z := fun z hz =>
    eventually_label hD (exists_eventually_level hD hm (hCT z hz.1) fun s hs =>
      hz.2 (mem_iUnion.2 ⟨s, hs⟩))
  rw [(hlab x ⟨hx, hgS x hxg⟩).self_of_nhds hxg, (hlab y ⟨hy, hgS y hyg⟩).self_of_nhds hyg]
  exact eq_of_isPreconnected hpre (fun z hz => eventually_label_eq hD (hlab z hz))
    ⟨hx, hgS x hxg⟩ ⟨hy, hgS y hyg⟩

/-- Off the triangles the points in general position near a point have its label as their level. -/
theorem eventually_level_eq_label (hD : ∀ t, det3 (p t 0) (p t 1) (p t 2) ≠ 0)
    (hm : ∀ v w, ∑ s with tail p s = v ∧ head p s = w, m s.1 =
      ∑ s with tail p s = w ∧ head p s = v, m s.1)
    {x₀ : (ℝ × ℝ) × ℝ} (hx : ∀ t, x₀ ∉ convexHull ℝ (range (p t))) :
    ∀ᶠ y in 𝓝 x₀, y ∈ generic p → level p m y = label p m x₀ := by
  have hcl : ∀ t, IsClosed (convexHull ℝ (range (p t))) := fun t =>
    (finite_range (p t)).isClosed_convexHull ℝ
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (eventually_all.2 fun t => (hcl t).isOpen_compl.mem_nhds (hx t))
  have hev : ∀ᶠ y in 𝓝 x₀, y ∈ Metric.ball x₀ r := Metric.ball_mem_nhds x₀ hr
  exact eventually_label hD (hev.mono fun x hx hxg => hev.mono fun y hy hyg =>
    level_eq_level hD hm (convex_ball x₀ r) Metric.isOpen_ball hball hy hyg hx hxg)

/-- Off the triangles the label is constant near every point. -/
theorem eventually_label_eq_label (hD : ∀ t, det3 (p t 0) (p t 1) (p t 2) ≠ 0)
    (hm : ∀ v w, ∑ s with tail p s = v ∧ head p s = w, m s.1 =
      ∑ s with tail p s = w ∧ head p s = v, m s.1)
    {x₀ : (ℝ × ℝ) × ℝ} (hx : ∀ t, x₀ ∉ convexHull ℝ (range (p t))) :
    ∀ᶠ y in 𝓝 x₀, label p m y = label p m x₀ :=
  eventually_label_eq hD (eventually_level_eq_label hD hm hx)

end Cycle

/-- The height of a point over the plane of a triangle, up to a positive factor. -/
def height (a : Fin 3 → (ℝ × ℝ) × ℝ) (x : (ℝ × ℝ) × ℝ) : ℝ :=
  det3 (a 1 - a 0) (a 2 - a 0) (x - a 0)

/-- The triangle without its sides. -/
def face (a : Fin 3 → (ℝ × ℝ) × ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  {x | (∀ k, 0 < det3 (a 0) (a 1) (a 2) * det3 (a (k + 1)) (a (k + 2)) x) ∧ height a x = 0}

theorem height_eq (a : Fin 3 → (ℝ × ℝ) × ℝ) (x : (ℝ × ℝ) × ℝ) :
    height a x = det3 (a 1) (a 2) x + det3 (a 2) (a 0) x + det3 (a 0) (a 1) x -
      det3 (a 0) (a 1) (a 2) := by
  simp only [height, det3, Prod.fst_sub, Prod.snd_sub]
  ring

theorem continuous_height (a : Fin 3 → (ℝ × ℝ) × ℝ) : Continuous (height a) := by
  unfold height det3
  fun_prop

theorem convex_setOf_height_eq_zero (a : Fin 3 → (ℝ × ℝ) × ℝ) : Convex ℝ {x | height a x = 0} := by
  have h : {x | height a x = 0} = {x | det3 (a 1 - a 0) (a 2 - a 0) x =
      det3 (a 1 - a 0) (a 2 - a 0) (a 0)} := by
    ext x
    rw [mem_ofPred_eq, mem_ofPred_eq, height, (isLinearMap_det3 _ _).map_sub, sub_eq_zero]
  rw [h]
  exact convex_hyperplane (isLinearMap_det3 _ _) _

theorem height_eq_zero_of_mem {a : Fin 3 → (ℝ × ℝ) × ℝ} {x : (ℝ × ℝ) × ℝ}
    (hx : x ∈ convexHull ℝ (range a)) : height a x = 0 := by
  refine convexHull_min ?_ (convex_setOf_height_eq_zero a) hx
  rintro _ ⟨k, rfl⟩
  fin_cases k <;> simp [height, det3] <;> ring

theorem convex_face (a : Fin 3 → (ℝ × ℝ) × ℝ) : Convex ℝ (face a) := by
  have h : face a = (⋂ k, {x | 0 < det3 (a 0) (a 1) (a 2) * det3 (a (k + 1)) (a (k + 2)) x}) ∩
      {x | height a x = 0} := by
    ext x
    simp [face]
  rw [h]
  refine (convex_iInter fun k => convex_halfSpace_gt ⟨fun x y => ?_, fun r x => ?_⟩ 0).inter
    (convex_setOf_height_eq_zero a)
  · rw [(isLinearMap_det3 _ _).map_add, mul_add]
  · rw [(isLinearMap_det3 _ _).map_smul, smul_eq_mul, smul_eq_mul, mul_left_comm]

theorem mem_convexHull_of_mem_face {a : Fin 3 → (ℝ × ℝ) × ℝ} {x : (ℝ × ℝ) × ℝ} (hx : x ∈ face a) :
    x ∈ convexHull ℝ (range a) := by
  have h₀ := hx.1 0
  have h₁ := hx.1 1
  have h₂ := hx.1 2
  have h := hx.2
  simp only [Fin.isValue, zero_add, show (1 : Fin 3) + 1 = 2 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 2 = 1 from rfl] at h₀ h₁ h₂
  rw [height_eq] at h
  have hD : det3 (a 0) (a 1) (a 2) ≠ 0 := left_ne_zero_of_mul h₀.ne'
  rw [range_eq_triple]
  refine mem_convexHull_of_det3 hD (by linarith) ?_
  rcases lt_or_gt_of_ne hD with h' | h'
  · exact Or.inr ⟨((neg_iff_neg_of_mul_pos h₀).1 h').le, ((neg_iff_neg_of_mul_pos h₁).1 h').le,
      ((neg_iff_neg_of_mul_pos h₂).1 h').le⟩
  · exact Or.inl ⟨((pos_iff_pos_of_mul_pos h₀).1 h').le, ((pos_iff_pos_of_mul_pos h₁).1 h').le,
      ((pos_iff_pos_of_mul_pos h₂).1 h').le⟩

section Face

variable {T : ℕ} {p : Fin T → Fin 3 → (ℝ × ℝ) × ℝ}

theorem injective_of_det3_ne_zero {a : Fin 3 → (ℝ × ℝ) × ℝ} (hD : det3 (a 0) (a 1) (a 2) ≠ 0) :
    Function.Injective a := by
  have h₁ : a 0 ≠ a 1 := fun h => hD (by rw [h]; unfold det3; ring)
  have h₂ : a 0 ≠ a 2 := fun h => hD (by rw [h]; unfold det3; ring)
  have h₃ : a 1 ≠ a 2 := fun h => hD (by rw [h]; unfold det3; ring)
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [eq_comm]

/-- On the common face of two triangles the coordinate of a corner of the first that is none of the
second vanishes. -/
theorem det3_eq_zero_of_notMem {t t' : Fin T} {x : (ℝ × ℝ) × ℝ}
    (hx : x ∈ convexHull ℝ (range (p t) ∩ range (p t'))) {k : Fin 3} (hk : p t k ∉ range (p t')) :
    det3 (p t (k + 1)) (p t (k + 2)) x = 0 := by
  refine convexHull_min ?_ (convex_hyperplane (isLinearMap_det3 _ _) 0) hx
  rintro _ ⟨⟨i, rfl⟩, hi⟩
  have hik : i ≠ k := fun e => hk (e ▸ hi)
  have hi' : i = k + 1 ∨ i = k + 2 := by omega
  rcases hi' with rfl | rfl
  · simp [det3]; ring
  · simp [det3]; ring

/-- The open triangles are disjoint from the other triangles. -/
theorem notMem_convexHull_of_mem_face (hD : ∀ t, det3 (p t 0) (p t 1) (p t 2) ≠ 0)
    (htri : Function.Injective fun t => Finset.univ.image (p t))
    (hmeet : ∀ t t', convexHull ℝ (range (p t)) ∩ convexHull ℝ (range (p t')) ⊆
      convexHull ℝ (range (p t) ∩ range (p t')))
    {t t' : Fin T} (h : t' ≠ t) {x : (ℝ × ℝ) × ℝ} (hx : x ∈ face (p t)) :
    x ∉ convexHull ℝ (range (p t')) := by
  intro hx'
  have hex : ∃ k, p t k ∉ range (p t') := by
    by_contra hk
    push Not at hk
    refine h (htri (Finset.eq_of_subset_of_card_le ?_ ?_)).symm
    · intro y hy
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨k', hk'⟩ := hk k
      exact Finset.mem_image.2 ⟨k', Finset.mem_univ k', hk'⟩
    · rw [Finset.card_image_of_injective _ (injective_of_det3_ne_zero (hD t)),
        Finset.card_image_of_injective _ (injective_of_det3_ne_zero (hD t'))]
  obtain ⟨k, hk⟩ := hex
  have h0 := hx.1 k
  rw [det3_eq_zero_of_notMem (hmeet t t' ⟨mem_convexHull_of_mem_face hx, hx'⟩) hk, mul_zero] at h0
  exact lt_irrefl _ h0

/-- Every point of an open triangle is near points of it in general position. -/
theorem frequently_generic_of_mem_face (hD : ∀ t, det3 (p t 0) (p t 1) (p t 2) ≠ 0) {t : Fin T}
    {z : (ℝ × ℝ) × ℝ} (hz : z ∈ face (p t)) : ∃ᶠ x in 𝓝 z, x ∈ generic p ∧ x ∈ face (p t) := by
  set D := det3 (p t 0) (p t 1) (p t 2)
  set g : (ℝ × ℝ) × ℝ → ℝ := fun x => height (p t) x + D
  have hgz : g z = D := by simp only [g, hz.2, zero_add]
  have hlim : Tendsto (fun x => D / g x) (𝓝 z) (𝓝 1) := by
    have h : ContinuousAt (fun x => D / g x) z := continuousAt_const.div
      ((continuous_height _).add continuous_const).continuousAt (by rw [hgz]; exact hD t)
    have h' : D / g z = 1 := by rw [hgz, div_self (hD t)]
    rw [← h']
    exact h
  have hφ : Tendsto (fun x => (D / g x) • x) (𝓝 z) (𝓝 z) := by
    have h := hlim.smul (tendsto_id (α := (ℝ × ℝ) × ℝ) (x := 𝓝 z))
    rwa [one_smul] at h
  have hpos : ∀ᶠ x in 𝓝 z, 0 < D / g x := hlim.eventually (lt_mem_nhds one_pos)
  have hface : ∀ᶠ x in 𝓝 z, ∀ k, 0 < D * det3 (p t (k + 1)) (p t (k + 2)) x :=
    eventually_all.2 fun k => eventually_pos (continuous_const.mul (continuous_det3 _ _)) (hz.1 k)
  refine hφ.frequently (((mem_closure_iff_frequently.1 (dense_generic hD z)).and_eventually
    (hpos.and hface)).mono ?_)
  rintro x ⟨hxg, hx, hxf⟩
  refine ⟨fun s => ?_, fun k => ?_, ?_⟩
  · rw [(isLinearMap_det3 _ _).map_smul, smul_eq_mul]
    exact mul_ne_zero hx.ne' (hxg s)
  · rw [(isLinearMap_det3 _ _).map_smul, smul_eq_mul, mul_left_comm]
    exact mul_pos hx (hxf k)
  · have hgx : g x = det3 (p t 1) (p t 2) x + det3 (p t 2) (p t 0) x + det3 (p t 0) (p t 1) x := by
      simp only [g, height_eq, D]
      ring
    have hne : g x ≠ 0 := fun h => by rw [h, div_zero] at hx; exact lt_irrefl _ hx
    rw [height_eq, (isLinearMap_det3 _ _).map_smul, (isLinearMap_det3 _ _).map_smul,
      (isLinearMap_det3 _ _).map_smul, ← smul_add, ← smul_add, ← hgx, smul_eq_mul,
      div_mul_cancel₀ _ hne, sub_self]

theorem wall_eq_zero {a b x₀ x : (ℝ × ℝ) × ℝ} (h : det3 a b x₀ ≠ 0) : wall a b x₀ x = 0 := by
  refine if_neg fun hw => h ?_
  obtain ⟨α, β, -, -, -, rfl⟩ := hw.1
  simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- Above a triangle the signed indicator of its tetrahedron is smaller by one than below it. -/
theorem exists_eventually_coneSign_of_mem_face {a : Fin 3 → (ℝ × ℝ) × ℝ} {z : (ℝ × ℝ) × ℝ}
    (hz : z ∈ face a) : ∃ κ : ℤ, ∀ᶠ x in 𝓝 z, height a x ≠ 0 →
      coneSign (a 0) (a 1) (a 2) x = κ - if 0 < height a x then 1 else 0 := by
  have hface : ∀ᶠ x in 𝓝 z, ∀ k, 0 < det3 (a 0) (a 1) (a 2) * det3 (a (k + 1)) (a (k + 2)) x :=
    eventually_all.2 fun k => eventually_pos (continuous_const.mul (continuous_det3 _ _)) (hz.1 k)
  have h4 : ∀ x, det3 (a 0) (a 1) (a 2) - det3 (a 1) (a 2) x - det3 (a 2) (a 0) x -
      det3 (a 0) (a 1) x = - height a x := fun x => by rw [height_eq]; ring
  have hD : det3 (a 0) (a 1) (a 2) ≠ 0 := left_ne_zero_of_mul (hz.1 0).ne'
  rcases lt_or_gt_of_ne hD with h | h
  · refine ⟨0, hface.mono fun x hx hne => ?_⟩
    have h₀ : det3 (a 1) (a 2) x < 0 := (neg_iff_neg_of_mul_pos (hx 0)).1 h
    have h₁ : det3 (a 2) (a 0) x < 0 := (neg_iff_neg_of_mul_pos (hx 1)).1 h
    have h₂ : det3 (a 0) (a 1) x < 0 := (neg_iff_neg_of_mul_pos (hx 2)).1 h
    rw [coneSign, h4, commonSign, if_neg fun e => lt_asymm h₀ e.1]
    simp only [h₀, h₁, h₂, true_and, neg_lt_zero]
    split_ifs <;> rfl
  · refine ⟨1, hface.mono fun x hx hne => ?_⟩
    have h₀ : 0 < det3 (a 1) (a 2) x := (pos_iff_pos_of_mul_pos (hx 0)).1 h
    have h₁ : 0 < det3 (a 2) (a 0) x := (pos_iff_pos_of_mul_pos (hx 1)).1 h
    have h₂ : 0 < det3 (a 0) (a 1) x := (pos_iff_pos_of_mul_pos (hx 2)).1 h
    have h₀' : ¬ det3 (a 1) (a 2) x < 0 := lt_asymm h₀
    rw [coneSign, h4, commonSign]
    simp only [h₀, h₁, h₂, h₀', true_and, false_and, if_false, neg_pos]
    rcases lt_or_gt_of_ne hne with h | h
    · rw [if_pos h, if_neg (lt_asymm h)]; rfl
    · rw [if_neg (lt_asymm h), if_pos h]; rfl

/-- At a point in general position of an open triangle the level jumps by the coefficient. -/
theorem eventually_level_eq_add {A : Type*} [AddCommGroup A] {m : Fin T → A}
    (hD : ∀ t, det3 (p t 0) (p t 1) (p t 2) ≠ 0)
    (htri : Function.Injective fun t => Finset.univ.image (p t))
    (hmeet : ∀ t t', convexHull ℝ (range (p t)) ∩ convexHull ℝ (range (p t')) ⊆
      convexHull ℝ (range (p t) ∩ range (p t')))
    {t : Fin T} {z : (ℝ × ℝ) × ℝ} (hz : z ∈ face (p t)) (hzg : z ∈ generic p) :
    ∀ᶠ x in 𝓝 z, x ∈ generic p → 0 < height (p t) x →
      ∀ᶠ y in 𝓝 z, y ∈ generic p → height (p t) y < 0 → level p m x = level p m y + m t := by
  have hother : ∀ t', t' ≠ t → ∃ κ : ℤ, ∀ᶠ x in 𝓝 z, x ∈ generic p →
      coneSign (p t' 0) (p t' 1) (p t' 2) x = κ := fun t' ht => by
    obtain ⟨κ, hκ⟩ := exists_eventually_coneSign (hD t')
      (by rw [← range_eq_triple]; exact notMem_convexHull_of_mem_face hD htri hmeet ht hz)
      (notMem_span_of_generic hzg (t', 0)) (notMem_span_of_generic hzg (t', 1))
      (notMem_span_of_generic hzg (t', 2))
    refine ⟨κ, hκ.mono fun x hx hxg => ?_⟩
    have h₀ : wall (p t' 0) (p t' 1) z x = 0 := wall_eq_zero (hzg (t', 0))
    have h₁ : wall (p t' 1) (p t' 2) z x = 0 := wall_eq_zero (hzg (t', 1))
    have h₂ : wall (p t' 2) (p t' 0) z x = 0 := wall_eq_zero (hzg (t', 2))
    rw [hx (hxg (t', 1)) (hxg (t', 2)) (hxg (t', 0)), h₀, h₁, h₂, add_zero, add_zero, add_zero]
  choose! κ hκ using hother
  have hall : ∀ᶠ x in 𝓝 z, ∀ t', t' ≠ t → x ∈ generic p →
      coneSign (p t' 0) (p t' 1) (p t' 2) x = κ t' :=
    eventually_all.2 fun t' => by
      by_cases h : t' = t
      · exact Eventually.of_forall fun x hx => absurd h hx
      · exact (hκ t' h).mono fun x hx _ => hx
  obtain ⟨κ₀, hκ₀⟩ := exists_eventually_coneSign_of_mem_face hz
  refine (hall.and hκ₀).mono fun x hx hxg hxh => (hall.and hκ₀).mono fun y hy hyg hyh => ?_
  have hx' := hx.2 hxh.ne'
  have hy' := hy.2 hyh.ne
  rw [if_pos hxh] at hx'
  rw [if_neg (lt_asymm hyh), sub_zero] at hy'
  rw [level, level, neg_eq_iff_eq_neg, neg_add_rev, neg_neg, ← sub_eq_neg_add, eq_sub_iff_add_eq,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ t), ← Finset.add_sum_erase _ _ (Finset.mem_univ t),
    hx', hy', sub_smul, one_smul, add_right_comm, sub_add_cancel]
  congr 1
  refine Finset.sum_congr rfl fun t' ht => ?_
  have ht' := Finset.ne_of_mem_erase ht
  rw [hx.1 t' ht' hxg, hy.1 t' ht' hyg]

/-- Both sides of the plane of a triangle come near each of its points. -/
theorem frequently_height_pos {a : Fin 3 → (ℝ × ℝ) × ℝ} (hD : det3 (a 0) (a 1) (a 2) ≠ 0)
    {z : (ℝ × ℝ) × ℝ} (hz : height a z = 0) {σ : ℝ} (hσ : σ ≠ 0) :
    ∃ᶠ x in 𝓝 z, 0 < σ * height a x := by
  set D := det3 (a 0) (a 1) (a 2)
  have hlim : Tendsto (fun η : ℝ => (1 + η * (σ * D)) • z) (𝓝[>] 0) (𝓝 z) := by
    have h : Continuous fun η : ℝ => (1 + η * (σ * D)) • z := by fun_prop
    have h' := h.tendsto 0
    rw [zero_mul, add_zero, one_smul] at h'
    exact h'.mono_left nhdsWithin_le_nhds
  refine hlim.frequently (Eventually.frequently (eventually_mem_nhdsWithin.mono fun η hη => ?_))
  have h₁ : ∀ r : ℝ, height a (r • z) = (r - 1) * D := fun r => by
    have h := hz
    rw [height_eq] at h ⊢
    simp only [(isLinearMap_det3 _ _).map_smul, smul_eq_mul]
    linear_combination r * h
  have h₂ : σ * height a ((1 + η * (σ * D)) • z) = η * (σ * D) ^ 2 := by
    rw [h₁]
    ring
  have h₃ : 0 < η := hη
  have h₄ : σ * D ≠ 0 := mul_ne_zero hσ hD
  rw [h₂]
  positivity

/-- Near a point of an open triangle there is no other triangle. -/
theorem eventually_notMem_convexHull (hD : ∀ t, det3 (p t 0) (p t 1) (p t 2) ≠ 0)
    (htri : Function.Injective fun t => Finset.univ.image (p t))
    (hmeet : ∀ t t', convexHull ℝ (range (p t)) ∩ convexHull ℝ (range (p t')) ⊆
      convexHull ℝ (range (p t) ∩ range (p t')))
    {t : Fin T} {z : (ℝ × ℝ) × ℝ} (hz : z ∈ face (p t)) :
    ∀ᶠ x in 𝓝 z, height (p t) x ≠ 0 → ∀ t', x ∉ convexHull ℝ (range (p t')) := by
  have h : ∀ᶠ x in 𝓝 z, ∀ t', t' ≠ t → x ∉ convexHull ℝ (range (p t')) :=
    eventually_all.2 fun t' => by
      by_cases h : t' = t
      · exact Eventually.of_forall fun x hx => absurd h hx
      · exact (((finite_range (p t')).isClosed_convexHull ℝ).isOpen_compl.mem_nhds
          (notMem_convexHull_of_mem_face hD htri hmeet h hz) : _ ∈ 𝓝 z) |> Filter.mem_of_superset <|
            fun x hx _ => hx
  refine h.mono fun x hx hh t' => ?_
  by_cases h : t' = t
  · exact fun hx' => hh (height_eq_zero_of_mem (h ▸ hx'))
  · exact hx t' h

theorem convex_setOf_height_pos (a : Fin 3 → (ℝ × ℝ) × ℝ) (σ : ℝ) :
    Convex ℝ {x | 0 < σ * height a x} := by
  have h : {x | 0 < σ * height a x} = {x | σ * det3 (a 1 - a 0) (a 2 - a 0) (a 0) <
      σ * det3 (a 1 - a 0) (a 2 - a 0) x} := by
    ext x
    rw [mem_ofPred_eq, mem_ofPred_eq, height, (isLinearMap_det3 _ _).map_sub, mul_sub, sub_pos]
  rw [h]
  refine convex_halfSpace_gt ⟨fun x y => ?_, fun r x => ?_⟩ _
  · rw [(isLinearMap_det3 _ _).map_add, mul_add]
  · rw [(isLinearMap_det3 _ _).map_smul, smul_eq_mul, smul_eq_mul, mul_left_comm]

/-- The label on one side of an open triangle is the same near any two of its points. -/
theorem eventually_label_eq_label_of_mem_face {A : Type*} [AddCommGroup A] {m : Fin T → A}
    (hD : ∀ t, det3 (p t 0) (p t 1) (p t 2) ≠ 0)
    (htri : Function.Injective fun t => Finset.univ.image (p t))
    (hmeet : ∀ t t', convexHull ℝ (range (p t)) ∩ convexHull ℝ (range (p t')) ⊆
      convexHull ℝ (range (p t) ∩ range (p t')))
    (hm : ∀ v w, ∑ s with tail p s = v ∧ head p s = w, m s.1 =
      ∑ s with tail p s = w ∧ head p s = v, m s.1)
    {t : Fin T} {z z' : (ℝ × ℝ) × ℝ} (hz : z ∈ face (p t)) (hz' : z' ∈ face (p t)) (σ : ℝ) :
    ∀ᶠ x in 𝓝 z, 0 < σ * height (p t) x → ∀ᶠ y in 𝓝 z', 0 < σ * height (p t) y →
      label p m x = label p m y := by
  set U : Set ((ℝ × ℝ) × ℝ) := ⋃ t' ∈ {t' | t' ≠ t}, convexHull ℝ (range (p t'))
  have hU : IsClosed U := (toFinite _).isClosed_biUnion fun t' _ =>
    (finite_range (p t')).isClosed_convexHull ℝ
  have hK : IsCompact (segment ℝ z z') := by
    rw [← convexHull_pair]
    exact (toFinite _).isCompact_convexHull ℝ
  have hKU : Disjoint (segment ℝ z z') U := disjoint_left.2 fun x hx hxU => by
    obtain ⟨t', ht', hx'⟩ := mem_iUnion₂.1 hxU
    exact notMem_convexHull_of_mem_face hD htri hmeet ht' ((convex_face _).segment_subset hz hz' hx)
      hx'
  obtain ⟨δ, hδ, hδU⟩ := hKU.exists_thickenings hK hU
  have hW : IsPreconnected (Metric.thickening δ (segment ℝ z z') ∩ {x | 0 < σ * height (p t) x}) :=
    (((convex_segment z z').thickening δ).inter (convex_setOf_height_pos (p t) σ)).isPreconnected
  have hWt : ∀ x ∈ Metric.thickening δ (segment ℝ z z') ∩ {x | 0 < σ * height (p t) x},
      ∀ t', x ∉ convexHull ℝ (range (p t')) := fun x hx t' hx' => by
    by_cases h : t' = t
    · have h0 : 0 < σ * height (p t) x := hx.2
      rw [height_eq_zero_of_mem (h ▸ hx'), mul_zero] at h0
      exact lt_irrefl _ h0
    · exact disjoint_left.1 hδU hx.1
        (Metric.self_subset_thickening hδ U (mem_iUnion₂.2 ⟨t', h, hx'⟩))
  have hnear : ∀ c ∈ segment ℝ z z', ∀ᶠ x in 𝓝 c, x ∈ Metric.thickening δ (segment ℝ z z') :=
    fun c hc => Metric.isOpen_thickening.mem_nhds (Metric.self_subset_thickening hδ _ hc)
  refine (hnear z (left_mem_segment ℝ z z')).mono fun x hx hxh =>
    (hnear z' (right_mem_segment ℝ z z')).mono fun y hy hyh => ?_
  exact eq_of_isPreconnected hW (fun x hx => eventually_label_eq_label hD hm (hWt x hx))
    ⟨hx, hxh⟩ ⟨hy, hyh⟩

theorem nonempty_face {a : Fin 3 → (ℝ × ℝ) × ℝ} (hD : det3 (a 0) (a 1) (a 2) ≠ 0) :
    (face a).Nonempty := by
  have h : ∀ k, det3 (a (k + 1)) (a (k + 2)) ((3 : ℝ)⁻¹ • (a 0 + a 1 + a 2)) =
      3⁻¹ * det3 (a 0) (a 1) (a 2) := fun k => by
    fin_cases k <;>
      simp only [Fin.isValue, zero_add, Fin.mk_one, Fin.reduceFinMk, Fin.zero_eta,
        show (1 : Fin 3) + 1 = 2 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
        show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl, det3, Prod.smul_fst,
        Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] <;> ring
  refine ⟨(3 : ℝ)⁻¹ • (a 0 + a 1 + a 2), fun k => ?_, ?_⟩
  · rw [h, mul_left_comm]
    have := mul_self_pos.2 hD
    positivity
  · have h₀ := h 0
    have h₁ := h 1
    have h₂ := h 2
    simp only [Fin.isValue, zero_add, show (1 : Fin 3) + 1 = 2 from rfl,
      show (2 : Fin 3) + 1 = 0 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
      show (2 : Fin 3) + 2 = 1 from rfl] at h₀ h₁ h₂
    rw [height_eq, h₀, h₁, h₂]
    ring

/-- One label on each side of every triangle, with the coefficient as the difference. -/
theorem exists_label_sides {A : Type*} [AddCommGroup A] {m : Fin T → A}
    (hD : ∀ t, det3 (p t 0) (p t 1) (p t 2) ≠ 0)
    (htri : Function.Injective fun t => Finset.univ.image (p t))
    (hmeet : ∀ t t', convexHull ℝ (range (p t)) ∩ convexHull ℝ (range (p t')) ⊆
      convexHull ℝ (range (p t) ∩ range (p t')))
    (hm : ∀ v w, ∑ s with tail p s = v ∧ head p s = w, m s.1 =
      ∑ s with tail p s = w ∧ head p s = v, m s.1) (t : Fin T) :
    ∃ below above : A, above = below + m t ∧ ∀ z ∈ face (p t), ∀ᶠ x in 𝓝 z,
      (0 < height (p t) x → label p m x = above) ∧ (height (p t) x < 0 → label p m x = below) := by
  have key : ∀ σ : ℝ, σ ≠ 0 → ∃ κ : A, ∀ z ∈ face (p t), ∀ᶠ x in 𝓝 z, 0 < σ * height (p t) x →
      label p m x = κ := fun σ hσ => by
    obtain ⟨z₁, hz₁⟩ := nonempty_face (hD t)
    obtain ⟨x₁, hx₁, h₁⟩ := ((frequently_height_pos (hD t) hz₁.2 hσ).and_eventually
      (eventually_label_eq_label_of_mem_face hD htri hmeet hm hz₁ hz₁ σ)).exists
    refine ⟨label p m x₁, fun z hz => ?_⟩
    obtain ⟨x, hx, h, h'⟩ := ((frequently_height_pos (hD t) hz₁.2 hσ).and_eventually
      ((eventually_label_eq_label_of_mem_face hD htri hmeet hm hz₁ hz σ).and (h₁ hx₁))).exists
    exact (h hx).mono fun y hy hyh => (hy hyh).symm.trans (h' hx).symm
  obtain ⟨above, ha⟩ := key 1 one_ne_zero
  obtain ⟨below, hb⟩ := key (-1) (neg_ne_zero.2 one_ne_zero)
  simp only [one_mul, neg_one_mul, neg_pos] at ha hb
  refine ⟨below, above, ?_, fun z hz => (ha z hz).and (hb z hz)⟩
  obtain ⟨z₁, hz₁⟩ := nonempty_face (hD t)
  obtain ⟨z, hzg, hz⟩ := (frequently_generic_of_mem_face hD hz₁).exists
  have hgen : ∀ σ : ℝ, σ ≠ 0 → ∃ᶠ x in 𝓝 z, x ∈ generic p ∧ 0 < σ * height (p t) x := fun σ hσ => by
    refine frequently_frequently_nhds.1 ((frequently_height_pos (hD t) hz.2 hσ).mono fun x hx => ?_)
    exact (mem_closure_iff_frequently.1 (dense_generic hD x)).and_eventually
      (eventually_pos (continuous_const.mul (continuous_height _)) hx)
  have hlev : ∀ᶠ x in 𝓝 z, x ∈ generic p → height (p t) x ≠ 0 → level p m x = label p m x :=
    (eventually_notMem_convexHull hD htri hmeet hz).mono fun x hx hxg hxh =>
      (eventually_level_eq_label hD hm (hx hxh)).self_of_nhds hxg
  obtain ⟨x, ⟨hxg, hxh⟩, hx, hxl, hxa⟩ := ((hgen 1 one_ne_zero).and_eventually
    ((eventually_level_eq_add (m := m) hD htri hmeet hz hzg).and (hlev.and (ha z hz)))).exists
  rw [one_mul] at hxh
  obtain ⟨y, ⟨hyg, hyh⟩, hy, hyl, hyb⟩ := ((hgen (-1) (neg_ne_zero.2 one_ne_zero)).and_eventually
    ((hx hxg hxh).and (hlev.and (hb z hz)))).exists
  rw [neg_one_mul, neg_pos] at hyh
  rw [← hxa hxh, ← hyb hyh, ← hxl hxg hxh.ne', ← hyl hyg hyh.ne]
  exact hy hyg hyh

end Face

end RegionLabels

end GlFoam
