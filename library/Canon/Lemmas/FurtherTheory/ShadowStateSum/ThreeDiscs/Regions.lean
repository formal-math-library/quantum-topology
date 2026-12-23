/-
The regions of three discs on a circle.
-/
import Canon.Lemmas.FurtherTheory.ShadowStateSum.ThreeDiscs.Complex
import Canon.Lemmas.Topology.PiecewiseLinear.SingularPointCriterion
import Canon.Lemmas.Topology.PiecewiseLinear.TetrahedralSphere
import Canon.Topology.PiecewiseLinear.Shadow.StateSum

/-!
# The regions of three discs on a circle

The points of the three discs off their common boundary circle have disc neighbourhoods and those
of the circle have none, so that the regions are the three open discs.

## Main definitions

* `FurtherTheory.ThreeDiscs.regionsEquiv`: the three regions.

## Main results

* `FurtherTheory.ThreeDiscs.mem_space`: the points of the complex.
* `FurtherTheory.ThreeDiscs.mem_discPoints`: the points off the circle.
-/

open Set Topology Geometry Geometry.SimplicialComplex SpineModels SpineModel

noncomputable section

namespace FurtherTheory.ThreeDiscs

/-- The points of the three discs. -/
theorem mem_space {x : Fin 5 → ℝ} : x ∈ threeDiscs.space ↔
    (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧ (x 3 = 0 ∨ x 4 = 0) ∧
      (x 0 = 0 ∨ x 1 = 0 ∨ x 2 = 0 ∨ x 3 = 0 ∧ x 4 = 0) := by
  rw [threeDiscs, mem_space_realise_iff]
  refine and_congr_right fun _ => and_congr_right fun h1 => ?_
  have hne : (Finset.univ.filter fun i => x i ≠ 0).Nonempty := by
    by_contra h
    simp only [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff, Finset.mem_univ,
      true_implies, ne_eq, not_not] at h
    simp [h] at h1
  have key : ∀ u : Finset (Fin 5), u.Nonempty → (IsCell u ↔ (3 ∉ u ∨ 4 ∉ u) ∧
      (0 ∉ u ∨ 1 ∉ u ∨ 2 ∉ u ∨ 3 ∉ u ∧ 4 ∉ u)) := by
    decide +kernel
  refine (key _ hne).trans ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, not_not]

/-- The sphere of the middle disc and a cone, as the boundary of a tetrahedron. -/
def lift (b : Bool) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) :=
  LinearMap.pi ![LinearMap.proj 0, LinearMap.proj 1, LinearMap.proj 2,
    bif b then LinearMap.proj 3 else 0, bif b then 0 else LinearMap.proj 3]

/-- The apex of a cone. -/
def apex (b : Bool) : Fin 5 :=
  bif b then 3 else 4

theorem lift_apply (b : Bool) (y : Fin 4 → ℝ) :
    lift b y = ![y 0, y 1, y 2, bif b then y 3 else 0, bif b then 0 else y 3] := by
  ext i
  cases b <;> fin_cases i <;> rfl

theorem lift_injective (b : Bool) : Function.Injective (lift b) := fun y z h => by
  ext i
  rw [lift_apply, lift_apply] at h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  have h4 := congrFun h 4
  cases b <;> fin_cases i <;> simp_all

/-- The points of a sphere are those off the other cone. -/
theorem mem_image_lift {b : Bool} {x : Fin 5 → ℝ} :
    x ∈ lift b '' TetrahedralSphere.sphere.space ↔ x ∈ threeDiscs.space ∧ x (apex !b) = 0 := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨h0, h1, i, hi⟩ := CoordinateSurface.mem_space_tetra.1 hy
    rw [Fin.sum_univ_four] at h1
    rw [mem_space, lift_apply, Fin.forall_fin_succ, Fin.sum_univ_five]
    have := h0 0; have := h0 1; have := h0 2; have := h0 3
    cases b <;> fin_cases i <;> simp_all [apex, Fin.forall_fin_succ]
  · rintro ⟨hx, h⟩
    obtain ⟨h0, h1, h2, h3⟩ := mem_space.1 hx
    rw [Fin.sum_univ_five] at h1
    refine ⟨![x 0, x 1, x 2, x (apex b)], CoordinateSurface.mem_space_tetra.2 ?_, ?_⟩
    · rw [Fin.forall_fin_succ, Fin.sum_univ_four, Fin.exists_fin_succ]
      cases b <;> simp_all [apex, Fin.forall_fin_succ, Fin.exists_fin_succ]
    · rw [lift_apply]
      ext i
      cases b <;> fin_cases i <;> simp_all [apex]

/-- A point off the circle has a disc neighbourhood. -/
theorem mem_discPoints_of_pos {x : Fin 5 → ℝ} (hx : x ∈ threeDiscs.space) {b : Bool}
    (hb : x (apex !b) = 0) (h : 0 < x (apex b) ∨ 0 < x 0 ∧ 0 < x 1 ∧ 0 < x 2) :
    x ∈ discPoints threeDiscs.space := by
  obtain ⟨y, hy, rfl⟩ := mem_image_lift.2 ⟨hx, hb⟩
  refine ⟨hx, (TetrahedralSphere.kind_disc hy).affine (by simp [disc]) (lift b).toAffineMap
    (lift_injective b).injOn (lift b).continuous_of_finiteDimensional
    (fun z hz => (mem_image_lift.1 hz).1)
    (isCompact_space_of_finite_faces (CoordinateSurface.finite_faces _)) ?_⟩
  have hU : IsOpen {z : Fin 5 → ℝ | 0 < z (apex b) ∨ 0 < z 0 ∧ 0 < z 1 ∧ 0 < z 2} :=
    (isOpen_lt continuous_const (continuous_apply _)).union
      ((isOpen_lt continuous_const (continuous_apply _)).inter
        ((isOpen_lt continuous_const (continuous_apply _)).inter
          (isOpen_lt continuous_const (continuous_apply _))))
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds h), self_mem_nhdsWithin] with z hz hzX
  refine mem_image_lift.2 ⟨hzX, ?_⟩
  obtain ⟨-, -, h2, h3⟩ := mem_space.1 hzX
  rcases hz with hz | ⟨z0, z1, z2⟩
  · cases b
    · exact h2.resolve_right hz.ne'
    · exact h2.resolve_left hz.ne'
  · have := ((h3.resolve_left z0.ne').resolve_left z1.ne').resolve_left z2.ne'
    cases b
    exacts [this.1, this.2]

theorem combination_apply (x : Fin 5 → ℝ) (j i : Fin 5) (s t : ℝ) :
    (s • x + t • corner j) i = s * x i + if i = j then t else 0 := by
  simp [corner, Pi.single_apply]

/-- The segment to the apex from a point of a cone. -/
theorem combination_mem_space {x : Fin 5 → ℝ} (hx : x ∈ threeDiscs.space) {b : Bool}
    (hb : x (apex !b) = 0) (h : x 0 = 0 ∨ x 1 = 0 ∨ x 2 = 0) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : s + t = 1) : s • x + t • corner (apex b) ∈ threeDiscs.space := by
  obtain ⟨h0, h1, -, -⟩ := mem_space.1 hx
  simp only [mem_space, combination_apply, Finset.sum_add_distrib, ← Finset.mul_sum, h1]
  refine ⟨fun i => ?_, by simp [hst], ?_, ?_⟩
  · have := mul_nonneg hs (h0 i)
    split_ifs <;> linarith
  · cases b <;> simp_all [apex]
  · rcases h with h | h | h <;> cases b <;> simp [apex, h]

/-- A point of the circle has no disc neighbourhood. -/
theorem notMem_discPoints {x : Fin 5 → ℝ} (hx : x ∈ threeDiscs.space) (h3 : x 3 = 0) (h4 : x 4 = 0)
    (h : x 0 = 0 ∨ x 1 = 0 ∨ x 2 = 0) : x ∉ discPoints threeDiscs.space := by
  refine notMem_discPoints_of_branching fun V hV => ?_
  obtain ⟨y, hy, rfl⟩ := mem_image_lift.2 ⟨hx, show x (apex !true) = 0 from h4⟩
  obtain ⟨f, hf, hf0, hfs, -⟩ := TetrahedralSphere.kind_disc hy
  let ι : (Fin 2 → ℝ) → Fin 3 → ℝ := fun u => ![u 0, u 1, 0]
  have hι : MapsTo ι (Icc (-1) 1) disc := fun u hu =>
    ⟨rfl, abs_le.2 ⟨hu.1 0, hu.2 0⟩, abs_le.2 ⟨hu.1 1, hu.2 1⟩⟩
  have hm : MapsTo (fun u => lift true (f (ι u))) (Icc (-1) 1)
      (lift true '' TetrahedralSphere.sphere.space) := fun u hu =>
    mem_image_of_mem _ (hfs (mem_image_of_mem _ (hι hu)))
  have h0 : lift true (f (ι 0)) = lift true y := by
    rw [← hf0]
    congr 2
    ext i
    fin_cases i <;> rfl
  refine ⟨fun u => lift true (f (ι u)), ?_, ?_, fun u hu => (mem_image_lift.1 (hm hu)).1, ?_, ?_⟩
  · exact (lift true).continuous_of_finiteDimensional.comp_continuousOn
      (hf.continuousOn.comp (by fun_prop) hι)
  · intro u hu v hv e
    have := hf.1 (hι hu) (hι hv) (lift_injective _ e)
    ext i
    fin_cases i
    exacts [congrFun this 0, congrFun this 1]
  · simp only [h0]
    exact mem_of_mem_nhds hV
  · simp only [h0]
    refine closure_mono ?_ (segment_subset_closure_openSegment
      (left_mem_segment ℝ (lift true y) (corner (apex false))))
    rintro _ ⟨s, t, hs, ht, hst, rfl⟩
    refine ⟨combination_mem_space (b := false) hx h3 h hs.le ht.le hst, fun ⟨u, hu, e⟩ => ?_⟩
    have := (mem_image_lift.1 (hm hu)).2
    simp only [e, combination_apply] at this
    simp only [Bool.not_true, if_true, apex, cond_false, h4, mul_zero, zero_add] at this
    exact ht.ne' this

/-- **The disc points** are those off the circle. -/
theorem mem_discPoints {x : Fin 5 → ℝ} : x ∈ discPoints threeDiscs.space ↔
    x ∈ threeDiscs.space ∧ (0 < x 0 ∧ 0 < x 1 ∧ 0 < x 2 ∨ 0 < x 3 ∨ 0 < x 4) := by
  refine ⟨fun h => ⟨h.1, ?_⟩, fun ⟨hx, h⟩ => ?_⟩
  · by_contra! hn
    obtain ⟨h0, -, -, -⟩ := mem_space.1 h.1
    refine notMem_discPoints h.1 (le_antisymm hn.2.1 (h0 3)) (le_antisymm hn.2.2 (h0 4)) ?_ h
    by_contra! hne
    exact absurd (hn.1 ((h0 0).lt_of_ne' hne.1) ((h0 1).lt_of_ne' hne.2.1)) (not_le.2
      ((h0 2).lt_of_ne' hne.2.2))
  · obtain ⟨-, -, h2, h3⟩ := mem_space.1 hx
    rcases h with h | h | h
    · exact mem_discPoints_of_pos (b := true) hx
        (((h3.resolve_left h.1.ne').resolve_left h.2.1.ne').resolve_left h.2.2.ne').2 (.inr h)
    · exact mem_discPoints_of_pos (b := true) hx (h2.resolve_left h.ne') (.inl h)
    · exact mem_discPoints_of_pos (b := false) hx (h2.resolve_right h.ne') (.inl h)

/-- The open middle disc. -/
def middle : Set (Fin 5 → ℝ) :=
  {x | x ∈ threeDiscs.space ∧ 0 < x 0 ∧ 0 < x 1 ∧ 0 < x 2}

/-- An open cone. -/
def cone (b : Bool) : Set (Fin 5 → ℝ) :=
  {x | x ∈ threeDiscs.space ∧ 0 < x (apex b)}

/-- The open middle disc is a region. -/
theorem regionAt_middle {x : Fin 5 → ℝ} (hx : x ∈ middle) :
    regionAt threeDiscs.space x = middle := by
  have flat : ∀ x ∈ middle, x 3 = 0 ∧ x 4 = 0 := fun x ⟨hx, h0, h1, h2⟩ =>
    (((mem_space.1 hx).2.2.2.resolve_left h0.ne').resolve_left h1.ne').resolve_left h2.ne'
  have hS : Convex ℝ middle := fun y hy z hz s t hs ht hst => by
    obtain ⟨hy3, hy4⟩ := flat y hy
    obtain ⟨hz3, hz4⟩ := flat z hz
    obtain ⟨hyX, hy0, hy1, hy2⟩ := hy
    obtain ⟨hzX, hz0, hz1, hz2⟩ := hz
    obtain ⟨hyn, hy, -⟩ := mem_space.1 hyX
    obtain ⟨hzn, hz, -⟩ := mem_space.1 hzX
    refine ⟨mem_space.2 ⟨fun i => ?_, ?_, .inl ?_, .inr (.inr (.inr ⟨?_, ?_⟩))⟩,
      convex_Ioi (0 : ℝ) hy0 hz0 hs ht hst, convex_Ioi (0 : ℝ) hy1 hz1 hs ht hst,
      convex_Ioi (0 : ℝ) hy2 hz2 hs ht hst⟩
    · exact add_nonneg (mul_nonneg hs (hyn i)) (mul_nonneg ht (hzn i))
    · simp [Finset.sum_add_distrib, ← Finset.mul_sum, hy, hz, hst]
    all_goals simp [hy3, hy4, hz3, hz4]
  have hU : IsOpen {x : Fin 5 → ℝ | 0 < x 0 ∧ 0 < x 1 ∧ 0 < x 2} :=
    (isOpen_lt continuous_const (continuous_apply _)).inter
      ((isOpen_lt continuous_const (continuous_apply _)).inter
        (isOpen_lt continuous_const (continuous_apply _)))
  have hF : IsClosed {x : Fin 5 → ℝ | x 3 = 0 ∧ x 4 = 0} :=
    (isClosed_eq (continuous_apply _) continuous_const).inter
      (isClosed_eq (continuous_apply _) continuous_const)
  exact regionAt_eq hS.isPreconnected hx (fun y hy => mem_discPoints.2 ⟨hy.1, .inl hy.2⟩) hU hF
    (fun y hy => hy.2) (fun y hy => flat y hy) (fun y hy => ⟨hy.1.1, hy.2⟩) fun y hy =>
      ⟨hy.1.1, (mem_discPoints.1 hy.1).2.resolve_right (by simp [hy.2.1, hy.2.2])⟩

/-- An open cone is a region. -/
theorem regionAt_cone {x : Fin 5 → ℝ} {b : Bool} (hx : x ∈ cone b) :
    regionAt threeDiscs.space x = cone b := by
  have rim : ∀ x ∈ cone b, x (apex !b) = 0 ∧ (x 0 = 0 ∨ x 1 = 0 ∨ x 2 = 0) :=
    fun x ⟨hx, h⟩ => by
      obtain ⟨-, -, h2, h3⟩ := mem_space.1 hx
      cases b
      · exact ⟨h2.resolve_right h.ne', by simpa [show x 4 ≠ 0 from h.ne'] using h3⟩
      · exact ⟨h2.resolve_left h.ne', by simpa [show x 3 ≠ 0 from h.ne'] using h3⟩
  have tip : corner (apex b) ∈ cone b := by
    refine ⟨mem_space.2 ?_, by simp [corner]⟩
    cases b <;> simp [corner, apex, Pi.single_apply, Fin.forall_fin_succ]
  have star : StarConvex ℝ (corner (apex b)) (cone b) := fun y hy s t hs ht hst => by
    rw [add_comm]
    obtain ⟨h1, h2⟩ := rim y hy
    refine ⟨combination_mem_space hy.1 h1 h2 ht hs (by rwa [add_comm]), ?_⟩
    rw [add_comm]
    exact convex_Ioi (0 : ℝ) tip.2 hy.2 hs ht hst
  have hF : IsClosed {x : Fin 5 → ℝ | x (apex !b) = 0 ∧ (x 0 = 0 ∨ x 1 = 0 ∨ x 2 = 0)} :=
    (isClosed_eq (continuous_apply _) continuous_const).inter
      ((isClosed_eq (continuous_apply _) continuous_const).union
        ((isClosed_eq (continuous_apply _) continuous_const).union
          (isClosed_eq (continuous_apply _) continuous_const)))
  refine regionAt_eq (star.isPathConnected tip).isConnected.isPreconnected hx
    (fun y hy => mem_discPoints.2 ⟨hy.1, ?_⟩) (isOpen_lt continuous_const (continuous_apply _)) hF
    (fun y hy => hy.2) (fun y hy => rim y hy) (fun y hy => ⟨hy.1.1, hy.2⟩)
    fun y hy => ⟨hy.1.1, ?_⟩
  · cases b
    exacts [.inr (.inr hy.2), .inr (.inl hy.2)]
  · obtain ⟨hy, hy1, hy2⟩ := hy
    have h := (mem_discPoints.1 hy).2.resolve_left fun h => by
      rcases hy2 with h' | h' | h' <;> simp [h'] at h
    cases b
    · exact h.resolve_left (show y 3 = 0 from hy1).not_gt
    · exact h.resolve_right (show y 4 = 0 from hy1).not_gt

/-- The three open discs: the middle one and the two cones. -/
def openDisc : Fin 3 → Set (Fin 5 → ℝ) :=
  ![middle, cone true, cone false]

/-- An open disc is the region at each of its points. -/
theorem regionAt_eq_openDisc {i : Fin 3} {x : Fin 5 → ℝ} (hx : x ∈ openDisc i) :
    regionAt threeDiscs.space x = openDisc i := by
  fin_cases i
  exacts [regionAt_middle hx, regionAt_cone hx, regionAt_cone hx]

/-- The disc points are the points of the open discs. -/
theorem mem_discPoints_iff_exists {x : Fin 5 → ℝ} :
    x ∈ discPoints threeDiscs.space ↔ ∃ i, x ∈ openDisc i := by
  refine mem_discPoints.trans ⟨fun ⟨hx, h⟩ => ?_, fun ⟨i, hi⟩ => ?_⟩
  · rcases h with h | h | h
    exacts [⟨0, hx, h⟩, ⟨1, hx, h⟩, ⟨2, hx, h⟩]
  · fin_cases i
    exacts [⟨hi.1, .inl hi.2⟩, ⟨hi.1, .inr (.inl hi.2)⟩, ⟨hi.1, .inr (.inr hi.2)⟩]

/-- The coordinates of a sum of labelled points. -/
theorem sum_image_corner_apply (u : Finset (Fin 5)) (i : Fin 5) :
    (∑ y ∈ u.image corner, y) i = if i ∈ u then 1 else 0 := by
  rw [Finset.sum_image corner_injective.injOn, Finset.sum_apply]
  simp [corner, Pi.single_apply]

/-- The labels of the faces in an open disc. -/
def InDisc (i : Fin 3) (u : Finset (Fin 5)) : Prop :=
  ![{0, 1, 2}, {3}, {4}] i ⊆ u

instance (i : Fin 3) : DecidablePred (InDisc i) := fun u => by unfold InDisc; infer_instance

/-- The barycentre of a face, by its labels. -/
theorem barycentre_apply (u : Finset (Fin 5)) (i : Fin 5) :
    (((u.image corner).card : ℝ)⁻¹ • ∑ y ∈ u.image corner, y) i =
      if i ∈ u then (u.card : ℝ)⁻¹ else 0 := by
  rw [Pi.smul_apply, sum_image_corner_apply, Finset.card_image_of_injective _ corner_injective]
  simp

/-- **The faces of an open disc**, by their barycentres. -/
theorem barycentre_mem_openDisc {u : Finset (Fin 5)} (hu : IsCell u) (i : Fin 3) :
    ((u.image corner).card : ℝ)⁻¹ • ∑ y ∈ u.image corner, y ∈ openDisc i ↔ InDisc i u := by
  have hc : (0 : ℝ) < (u.card : ℝ)⁻¹ := by
    have := hu.1.card_pos
    positivity
  have pos : ∀ i, 0 < (((u.image corner).card : ℝ)⁻¹ • ∑ y ∈ u.image corner, y) i ↔ i ∈ u :=
    fun i => by
      rw [barycentre_apply]
      split_ifs with h <;> simp [h, hc]
  have hs : ((u.image corner).card : ℝ)⁻¹ • ∑ y ∈ u.image corner, y ∈ threeDiscs.space := by
    refine mem_space_realise_iff.2 ⟨fun i => ?_, ?_, ?_⟩
    · rw [barycentre_apply]
      split_ifs <;> positivity
    · simp only [barycentre_apply]
      simp [hu.1.ne_empty]
    · convert (show u ∈ cells.faces from hu) using 1
      ext i
      simp only [barycentre_apply, Finset.mem_filter, Finset.mem_univ, true_and]
      simp [hu.1.ne_empty]
  fin_cases i <;> simp only [InDisc, Finset.insert_subset_iff, Finset.singleton_subset_iff,
    Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, ← pos]
  exacts [and_iff_right hs, and_iff_right hs, and_iff_right hs]

/-- The faces of an open disc: the middle triangle, or an apex with three edges and triangles. -/
theorem finsum_faces_openDisc {M : Type*} [AddCommMonoid M] (g : ℕ → M) (i : Fin 3) :
    ∑ᶠ t ∈ {t | t ∈ threeDiscs.faces ∧ (t.card : ℝ)⁻¹ • ∑ y ∈ t, y ∈ openDisc i}, g t.card =
      ![g 3, g 1 + 3 • g 2 + 3 • g 3, g 1 + 3 • g 2 + 3 • g 3] i := by
  have hset : {t | t ∈ threeDiscs.faces ∧ (t.card : ℝ)⁻¹ • ∑ y ∈ t, y ∈ openDisc i} =
      ↑((Finset.univ.filter fun u => IsCell u ∧ InDisc i u).image fun u => u.image corner) := by
    ext t
    simp only [Finset.coe_image, Finset.coe_filter, Finset.mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨ht, h⟩
      obtain ⟨u, hu, rfl⟩ := mem_faces.1 ht
      exact ⟨u, ⟨hu, (barycentre_mem_openDisc hu i).1 h⟩, rfl⟩
    · rintro ⟨u, ⟨hu, h⟩, rfl⟩
      exact ⟨image_mem_faces.2 hu, (barycentre_mem_openDisc hu i).2 h⟩
  rw [hset, finsum_mem_coe_finset, Finset.sum_image (Finset.image_injective corner_injective).injOn]
  simp only [Finset.card_image_of_injective _ corner_injective]
  have key : ∀ i : Fin 3, (Finset.univ.filter fun u => IsCell u ∧ InDisc i u).val.map Finset.card =
      ![{3}, {1, 2, 2, 2, 3, 3, 3}, {1, 2, 2, 2, 3, 3, 3}] i := by
    decide +kernel
  have h := congrArg (fun s => (s.map g).sum) (key i)
  rw [Multiset.map_map] at h
  refine h.trans ?_
  fin_cases i <;> simp [succ_nsmul, add_assoc]

/-- The open disc of a triangle is the one of its barycentre. -/
theorem barycentre_mem_openDisc_iff {t : Finset (Fin 5 → ℝ)} (ht : t ∈ threeDiscs.faces)
    (hc : t.card = 3) (i : Fin 3) : (3 : ℝ)⁻¹ • ∑ y ∈ t, y ∈ openDisc i ↔ discOf t = i := by
  obtain ⟨u, hu, rfl⟩ := mem_faces.1 ht
  have h := barycentre_mem_openDisc hu i
  rw [hc, Nat.cast_ofNat] at h
  rw [h, discOf]
  rw [Finset.card_image_of_injective _ corner_injective] at hc
  simp only [Finset.mem_image, corner_injective.eq_iff, exists_eq_right]
  exact (by decide +kernel : ∀ u : Finset (Fin 5), IsCell u → u.card = 3 → ∀ i, InDisc i u ↔
    (if 3 ∈ u then 1 else if 4 ∈ u then 2 else 0) = i) u hu hc i

/-- Every disc has a triangle. -/
theorem exists_triangle (i : Fin 3) : ∃ t ∈ threeDiscs.faces, t.card = 3 ∧ discOf t = i := by
  obtain ⟨u, hu, hc, h⟩ := (by decide +kernel : ∀ i : Fin 3, ∃ u : Finset (Fin 5), IsCell u ∧
    u.card = 3 ∧ (if 3 ∈ u then 1 else if 4 ∈ u then 2 else 0) = i) i
  refine ⟨u.image corner, image_mem_faces.2 hu, ?_, ?_⟩
  · rwa [Finset.card_image_of_injective _ corner_injective]
  · simpa only [discOf, Finset.mem_image, corner_injective.eq_iff, exists_eq_right] using h

/-- An open disc is a region. -/
theorem exists_eq_regionAt (i : Fin 3) : ∃ x ∈ discPoints threeDiscs.space,
    openDisc i = regionAt threeDiscs.space x := by
  obtain ⟨t, ht, hc, h⟩ := exists_triangle i
  have hi := (barycentre_mem_openDisc_iff ht hc i).2 h
  exact ⟨_, mem_discPoints_iff_exists.2 ⟨i, hi⟩, (regionAt_eq_openDisc hi).symm⟩

theorem openDisc_injective : Function.Injective openDisc := fun i j hij => by
  obtain ⟨t, ht, hc, h⟩ := exists_triangle i
  have hi := (barycentre_mem_openDisc_iff ht hc i).2 h
  exact h.symm.trans ((barycentre_mem_openDisc_iff ht hc j).1 (hij ▸ hi))

/-- **The regions** are the three open discs. -/
def regionsEquiv : Regions threeDiscs.space ≃ Fin 3 :=
  (Equiv.ofBijective (fun i => (⟨openDisc i, exists_eq_regionAt i⟩ : Regions threeDiscs.space))
    ⟨fun _ _ h => openDisc_injective (congrArg Subtype.val h), fun ⟨_, x, hx, e⟩ => by
      obtain ⟨i, hi⟩ := mem_discPoints_iff_exists.1 hx
      exact ⟨i, Subtype.ext ((regionAt_eq_openDisc hi).symm.trans e.symm)⟩⟩).symm

theorem regionsEquiv_symm_apply (i : Fin 3) : (regionsEquiv.symm i).1 = openDisc i :=
  rfl

/-- The region at the barycentre of a triangle is that of its disc. -/
theorem regionsEquiv_eq_discOf {Y : Regions threeDiscs.space} {t : Finset (Fin 5 → ℝ)}
    (ht : t ∈ threeDiscs.faces) (hc : t.card = 3)
    (hY : Y.1 = regionAt threeDiscs.space ((3 : ℝ)⁻¹ • ∑ y ∈ t, y)) :
    regionsEquiv Y = discOf t := by
  refine regionsEquiv.symm_apply_eq.1 (Subtype.ext ?_) |>.symm
  rw [regionsEquiv_symm_apply, hY]
  exact (regionAt_eq_openDisc ((barycentre_mem_openDisc_iff ht hc _).2 rfl)).symm

end FurtherTheory.ThreeDiscs
