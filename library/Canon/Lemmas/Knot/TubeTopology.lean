/-
Topology of the pieces of a tubular neighbourhood of a link: the open neighbourhood is open, the
solid tori are closed embeddings of `D² × S¹`, and they meet the exterior in the boundary tori.
-/
import Canon.Knot.Tube
import Canon.Lemmas.Manifold.InverseFunction
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Topology of tubes

Let `T : Knot.Tube L` be a tubular neighbourhood of a link in a 3-manifold `M`.

* `Knot.Tube.isOpenMap`: each parametrization `T i : ℝ × ℂ → M` is an open map; hence the open
  tubular neighbourhood is open (`isOpen_openTube`) and the exterior is closed
  (`isClosed_exterior`).
* `Knot.Tube.apply_mem_openTube_iff`, `apply_mem_exterior_iff`, `apply_mem_boundaryTorus_iff`:
  where a point `T i (t, w)` lies, in terms of `‖w‖`.
* `Knot.Tube.solidTorusMap`: the `i`-th solid torus as a map of `D² × S¹`; it is continuous and
  injective, a closed embedding when `M` is Hausdorff; its image meets the exterior in the
  boundary torus, and the images for distinct components are disjoint.
* `Knot.Tube.continuous_apply_int_mul_arg`: the map `(v, w) ↦ T i (m * arg v, w)` on `S¹ × ℂ` is
  continuous for every integer `m`.
-/

open scoped Manifold ContDiff Topology
open Set Metric

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- Each parametrization of a tube is continuous. -/
theorem continuous (T : Tube L) (i : Fin n) : Continuous (T i) := (T.contMDiff i).continuous

/-- Each parametrization of a tube is unchanged when the circle coordinate is shifted by an
integer multiple of `2π`. -/
theorem apply_add_int_mul (T : Tube L) (i : Fin n) (t : ℝ) (k : ℤ) (w : ℂ) :
    T i (t + k * (2 * Real.pi), w) = T i (t, w) := by
  have h : Function.Periodic (fun s => T i (s, w)) (2 * Real.pi) := fun s => T.periodic i s w
  exact h.int_mul k t

/-- Two points of the solid tori have the same image exactly if they lie in the same solid torus,
have the same disc coordinate, and their circle coordinates differ by a multiple of `2π`. -/
theorem apply_eq_iff (T : Tube L) {i j : Fin n} {s t : ℝ} {w w' : ℂ} :
    T i (s, w) = T j (t, w') ↔ i = j ∧ w = w' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  refine ⟨T.injective, ?_⟩
  rintro ⟨rfl, rfl, k, hk⟩
  rw [show s = t + k * (2 * Real.pi) by linarith, T.apply_add_int_mul]

/-- Each parametrization of a tube is an open map, by the inverse function theorem. -/
theorem isOpenMap (T : Tube L) (i : Fin n) : IsOpenMap (T i) := by
  have h1 : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (T i) := by
    have h := T.contMDiff i
    rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  have h2 : ∀ p, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p) := by
    intro p
    have h := T.mfderiv_injective i p
    rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  refine Manifold.isOpenMap_of_bijective_mfderiv (h1.of_le (by simp)) fun p => ?_
  have hfin : Module.finrank ℝ (ℝ × ℂ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    simp [Complex.finrank_real_complex]
  set A : (ℝ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p with hA
  have hA1 : Function.Injective A := h2 p
  exact ⟨hA1, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (A : (ℝ × ℂ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))) hfin).1 hA1⟩

/-- The open tubular neighbourhood given by a tube is open. -/
theorem isOpen_openTube (T : Tube L) : IsOpen T.openTube :=
  isOpen_iUnion fun i => T.isOpenMap i _ (isOpen_univ.prod isOpen_ball)

/-- The exterior of a link with respect to a tube is closed. -/
theorem isClosed_exterior (T : Tube L) : IsClosed T.exterior :=
  T.isOpen_openTube.isClosed_compl

/-- A point `T i (t, w)` lies in the open tubular neighbourhood exactly if `‖w‖ < 1`. -/
theorem apply_mem_openTube_iff (T : Tube L) {i : Fin n} {t : ℝ} {w : ℂ} :
    T i (t, w) ∈ T.openTube ↔ ‖w‖ < 1 := by
  constructor
  · intro h
    obtain ⟨k, ⟨s, w'⟩, ⟨-, hw'⟩, h'⟩ := mem_iUnion.1 h
    rw [(T.injective h').2.1] at hw'
    simpa using hw'
  · intro h
    exact mem_iUnion.2 ⟨i, (t, w), ⟨mem_univ _, by simpa using h⟩, rfl⟩

/-- A point `T i (t, w)` lies in the exterior exactly if `1 ≤ ‖w‖`. -/
theorem apply_mem_exterior_iff (T : Tube L) {i : Fin n} {t : ℝ} {w : ℂ} :
    T i (t, w) ∈ T.exterior ↔ 1 ≤ ‖w‖ := by
  rw [exterior, mem_compl_iff, T.apply_mem_openTube_iff, not_lt]

/-- A point `T i (t, w)` lies on the `k`-th boundary torus exactly if `i = k` and `‖w‖ = 1`. -/
theorem apply_mem_boundaryTorus_iff (T : Tube L) {i k : Fin n} {t : ℝ} {w : ℂ} :
    T i (t, w) ∈ T.boundaryTorus k ↔ i = k ∧ ‖w‖ = 1 := by
  constructor
  · rintro ⟨⟨s, w'⟩, ⟨-, hw'⟩, h'⟩
    obtain ⟨h1, h2, -⟩ := T.injective h'
    exact ⟨h1.symm, by rw [← h2]; simpa using hw'⟩
  · rintro ⟨rfl, h⟩
    exact ⟨(t, w), ⟨mem_univ _, by simpa using h⟩, rfl⟩

/-- Each boundary torus of a tube lies in the exterior. -/
theorem boundaryTorus_subset_exterior (T : Tube L) (i : Fin n) :
    T.boundaryTorus i ⊆ T.exterior := by
  rintro _ ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
  exact T.apply_mem_exterior_iff.2 (le_of_eq (by simpa using hw.symm))

/-- The boundary tori of distinct components are disjoint. -/
theorem disjoint_boundaryTorus (T : Tube L) {i k : Fin n} (h : i ≠ k) :
    Disjoint (T.boundaryTorus i) (T.boundaryTorus k) := by
  rw [Set.disjoint_left]
  rintro _ ⟨⟨t, w⟩, -, rfl⟩ hx
  exact h (T.apply_mem_boundaryTorus_iff.1 hx).1

/-- The closed tubular neighbourhood is the union of the open one and of the boundary tori. -/
theorem closedTube_eq (T : Tube L) : T.closedTube = T.openTube ∪ ⋃ i, T.boundaryTorus i := by
  ext x
  simp only [closedTube, openTube, boundaryTorus, mem_iUnion, mem_union, mem_image, mem_prod,
    mem_univ, true_and, mem_closedBall_zero_iff, mem_ball_zero_iff, mem_sphere_zero_iff_norm]
  constructor
  · rintro ⟨i, p, hp, rfl⟩
    rcases hp.lt_or_eq with h | h
    · exact Or.inl ⟨i, p, h, rfl⟩
    · exact Or.inr ⟨i, p, h, rfl⟩
  · rintro (⟨i, p, hp, rfl⟩ | ⟨i, p, hp, rfl⟩)
    · exact ⟨i, p, hp.le, rfl⟩
    · exact ⟨i, p, hp.le, rfl⟩

/-- The exterior and the closed tubular neighbourhood cover the manifold. -/
theorem exterior_union_closedTube (T : Tube L) : T.exterior ∪ T.closedTube = univ := by
  rw [closedTube_eq, exterior, ← union_assoc, compl_union_self, univ_union]

/-- The exterior meets the closed tubular neighbourhood in the boundary tori. -/
theorem exterior_inter_closedTube (T : Tube L) :
    T.exterior ∩ T.closedTube = ⋃ i, T.boundaryTorus i := by
  rw [closedTube_eq, inter_union_distrib_left, exterior, compl_inter_self, empty_union]
  exact inter_eq_right.2 (iUnion_subset fun i => T.boundaryTorus_subset_exterior i)

/-- The circle coordinate of a tube may be read through the angle of a point of the circle: the
value at `m` times the angle of `e^{iθ}` is the value at `m θ`, for every integer `m`. -/
theorem apply_int_mul_arg_exp (T : Tube L) (i : Fin n) (m : ℤ) (θ : ℝ) (w : ℂ) :
    T i (m * Complex.arg (Circle.exp θ : ℂ), w) = T i (m * θ, w) := by
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp θ))
  rw [hk, show (m : ℝ) * (θ + k * (2 * Real.pi)) = m * θ + ((m * k : ℤ) : ℝ) * (2 * Real.pi) by
    push_cast; ring, T.apply_add_int_mul]

/-- The value of a tube at the angle of `e^{iθ}` is its value at `θ`. -/
theorem apply_arg_exp (T : Tube L) (i : Fin n) (θ : ℝ) (w : ℂ) :
    T i (Complex.arg (Circle.exp θ : ℂ), w) = T i (θ, w) := by
  simpa using T.apply_int_mul_arg_exp i 1 θ w

/-- For every integer `m`, the map `(v, w) ↦ T i (m * arg v, w)` of `S¹ × ℂ` is continuous,
although the angle is not. -/
theorem continuous_apply_int_mul_arg (T : Tube L) (i : Fin n) (m : ℤ) :
    Continuous fun x : Circle × ℂ => T i (m * Complex.arg (x.1 : ℂ), x.2) := by
  have hq : Topology.IsQuotientMap (Prod.map Circle.exp (id : ℂ → ℂ)) :=
    (isLocalHomeomorph_circleExp.isOpenMap.prodMap IsOpenMap.id).isQuotientMap
      (Circle.exp.continuous.prodMap continuous_id)
      (Function.Surjective.prodMap (fun z => ⟨_, Circle.exp_arg z⟩) Function.surjective_id)
  rw [hq.continuous_iff]
  have h : ((fun x : Circle × ℂ => T i (m * Complex.arg (x.1 : ℂ), x.2)) ∘
      Prod.map Circle.exp id) = fun x : ℝ × ℂ => T i (m * x.1, x.2) := by
    funext x
    exact T.apply_int_mul_arg_exp i m x.1 x.2
  rw [h]
  exact (T.continuous i).comp (by fun_prop)

/-- The `i`-th solid torus of a tube as a map of `D² × S¹`: the point `(w, v)` of the product of
the closed unit disc and the circle goes to `T i (arg v, w)`. -/
noncomputable def solidTorusMap (T : Tube L) (i : Fin n)
    (x : closedBall (0 : ℂ) 1 × Circle) : M :=
  T i (Complex.arg (x.2 : ℂ), (x.1 : ℂ))

/-- The solid torus map at `(w, e^{iθ})` is `T i (θ, w)`. -/
theorem solidTorusMap_exp (T : Tube L) (i : Fin n) (w : closedBall (0 : ℂ) 1) (θ : ℝ) :
    T.solidTorusMap i (w, Circle.exp θ) = T i (θ, (w : ℂ)) :=
  T.apply_arg_exp i θ w

/-- The solid torus maps of a tube are continuous. -/
theorem continuous_solidTorusMap (T : Tube L) (i : Fin n) : Continuous (T.solidTorusMap i) := by
  have h := T.continuous_apply_int_mul_arg i 1
  have h' : Continuous fun x : closedBall (0 : ℂ) 1 × Circle => (x.2, (x.1 : ℂ)) := by fun_prop
  have h'' := h.comp h'
  simp only [Int.cast_one, one_mul] at h''
  exact h''

/-- Two points of the solid tori `D² × S¹` of a tube have the same image only if they are
equal. -/
theorem solidTorusMap_eq_iff (T : Tube L) {i k : Fin n} {x y : closedBall (0 : ℂ) 1 × Circle} :
    T.solidTorusMap i x = T.solidTorusMap k y ↔ i = k ∧ x = y := by
  constructor
  · intro h
    obtain ⟨h1, h2, m, hm⟩ := T.injective h
    refine ⟨h1, Prod.ext (Subtype.ext h2) ?_⟩
    rw [← Circle.exp_arg x.2, ← Circle.exp_arg y.2]
    exact Circle.exp_eq_exp.2 ⟨m, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Each solid torus map of a tube is injective. -/
theorem injective_solidTorusMap (T : Tube L) (i : Fin n) :
    Function.Injective (T.solidTorusMap i) := fun _ _ h => (T.solidTorusMap_eq_iff.1 h).2

/-- The solid tori of distinct components are disjoint. -/
theorem disjoint_range_solidTorusMap (T : Tube L) {i k : Fin n} (h : i ≠ k) :
    Disjoint (range (T.solidTorusMap i)) (range (T.solidTorusMap k)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  exact h (T.solidTorusMap_eq_iff.1 hy.symm).1

/-- The image of the `i`-th solid torus map is the `i`-th solid torus of the tube. -/
theorem range_solidTorusMap (T : Tube L) (i : Fin n) :
    range (T.solidTorusMap i) = T i '' (univ ×ˢ closedBall (0 : ℂ) 1) := by
  ext x
  constructor
  · rintro ⟨⟨w, v⟩, rfl⟩
    exact ⟨(Complex.arg (v : ℂ), (w : ℂ)), ⟨mem_univ _, w.2⟩, rfl⟩
  · rintro ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
    exact ⟨(⟨w, hw⟩, Circle.exp t), T.solidTorusMap_exp i ⟨w, hw⟩ t⟩

/-- The solid tori of a tube make up its closed tubular neighbourhood. -/
theorem iUnion_range_solidTorusMap (T : Tube L) :
    ⋃ i, range (T.solidTorusMap i) = T.closedTube := by
  simp only [range_solidTorusMap, closedTube]

/-- The boundary torus `∂D² × S¹` of the `i`-th solid torus is the `i`-th boundary torus of the
tube. -/
theorem solidTorusMap_image_sphere (T : Tube L) (i : Fin n) :
    T.solidTorusMap i '' {x | ‖(x.1 : ℂ)‖ = 1} = T.boundaryTorus i := by
  ext x
  constructor
  · rintro ⟨⟨w, v⟩, hw, rfl⟩
    exact T.apply_mem_boundaryTorus_iff.2 ⟨rfl, hw⟩
  · rintro ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
    have hw' : ‖w‖ = 1 := by simpa using hw
    exact ⟨(⟨w, mem_closedBall_zero_iff.2 hw'.le⟩, Circle.exp t), hw',
      T.solidTorusMap_exp i ⟨w, mem_closedBall_zero_iff.2 hw'.le⟩ t⟩

/-- The exterior meets the `i`-th solid torus in the `i`-th boundary torus. -/
theorem exterior_inter_range_solidTorusMap (T : Tube L) (i : Fin n) :
    T.exterior ∩ range (T.solidTorusMap i) = T.boundaryTorus i := by
  ext x
  constructor
  · rintro ⟨hx, ⟨w, v⟩, rfl⟩
    have h1 : 1 ≤ ‖(w : ℂ)‖ := T.apply_mem_exterior_iff.1 hx
    exact T.apply_mem_boundaryTorus_iff.2 ⟨rfl, le_antisymm (mem_closedBall_zero_iff.1 w.2) h1⟩
  · intro hx
    refine ⟨T.boundaryTorus_subset_exterior i hx, ?_⟩
    rw [← T.solidTorusMap_image_sphere i] at hx
    exact image_subset_range _ _ hx

/-- In a Hausdorff manifold, each solid torus map of a tube is a closed embedding. -/
theorem isClosedEmbedding_solidTorusMap [T2Space M] (T : Tube L) (i : Fin n) :
    Topology.IsClosedEmbedding (T.solidTorusMap i) :=
  (T.continuous_solidTorusMap i).isClosedEmbedding (T.injective_solidTorusMap i)

/-- In a Hausdorff manifold, the closed tubular neighbourhood given by a tube is compact. -/
theorem isCompact_closedTube [T2Space M] (T : Tube L) : IsCompact T.closedTube := by
  rw [← T.iUnion_range_solidTorusMap]
  exact isCompact_iUnion fun i => isCompact_range (T.continuous_solidTorusMap i)

end Knot.Tube
