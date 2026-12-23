import Canon.Lemmas.TopologicalVertex.Gluing.Triangles
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.GroupWithZero

/-!
# The toric threefold of a triangulation as a space

A triangulation gives the fan whose rays are spanned by the points `(p, 1)`, for the vertices `p`.
The complex points of its toric variety are the quotient of an open set of `ℂ^V`, for the set `V` of
vertices, by the group `G` of the relations among the rays: a point of the open set has all its
zero coordinates in one triangle. Each triangle gives a chart `ℂ³`.

## Main definitions

* `GromovWitten.ToricTriangulation.ComplexPoints`: the space.
* `GromovWitten.ToricTriangulation.piece`: the open subset where the coordinates outside a set of
  vertices are not zero; for the empty set this is the torus.
* `GromovWitten.ToricTriangulation.chartMap`: the chart of a triangle.

## Main results

* `GromovWitten.ToricTriangulation.isOpenEmbedding_chartMap`: the chart is an open embedding.
* `GromovWitten.ToricTriangulation.range_chartMap`: its image is the piece of the triangle.
-/

open Set

namespace GromovWitten.ToricTriangulation

variable (X : ToricTriangulation)

/-- The vertices of the triangles, one for every ray of the fan. -/
abbrev Vertex : Type := {p : ℤ × ℤ // ∃ σ i, X.vertex σ i = p}

noncomputable instance : Fintype X.Vertex :=
  have : Finite X.Vertex := Finite.of_surjective
    (fun a : Fin X.numTriangles × Fin 3 => (⟨X.vertex a.1 a.2, a.1, a.2, rfl⟩ : X.Vertex))
    fun p => ⟨(p.2.choose, p.2.choose_spec.choose), Subtype.ext p.2.choose_spec.choose_spec⟩
  Fintype.ofFinite _

/-- The points of `ℂ^V` whose zero coordinates lie in one triangle. -/
def coxSet : Set (X.Vertex → ℂ) :=
  {z | ∃ σ, ∀ p, z p = 0 → p.1 ∈ range (X.vertex σ)}

/-- The group of the relations among the rays `(p, 1)`, a subgroup of the torus of `ℂ^V`. -/
def coxGroup : Subgroup (X.Vertex → ℂˣ) where
  carrier := {t | ∏ p, t p ^ p.1.1 = 1 ∧ ∏ p, t p ^ p.1.2 = 1 ∧ ∏ p, t p = 1}
  one_mem' := by simp
  mul_mem' := by
    rintro s t ⟨h1, h2, h3⟩ ⟨k1, k2, k3⟩
    simp only [mem_ofPred_eq, Pi.mul_apply, mul_zpow, Finset.prod_mul_distrib, h1, h2, h3, k1, k2,
      k3, mul_one, and_self]
  inv_mem' := by
    rintro t ⟨h1, h2, h3⟩
    simp only [mem_ofPred_eq, Pi.inv_apply, inv_zpow, Finset.prod_inv_distrib, h1, h2, h3, inv_one,
      and_self]

/-- Two points of the open set are equivalent if an element of the group carries one to the
other. -/
def coxSetoid : Setoid X.coxSet where
  r z w := ∃ t ∈ X.coxGroup, ∀ p, w.1 p = t p * z.1 p
  iseqv := ⟨fun z => ⟨1, one_mem _, fun p => by simp⟩,
    fun {z w} ⟨t, ht, h⟩ => ⟨t⁻¹, inv_mem ht, fun p => by simp [h]⟩,
    fun {z w v} ⟨t, ht, h⟩ ⟨s, hs, k⟩ => ⟨s * t, mul_mem hs ht, fun p => by simp [h, k, mul_assoc]⟩⟩

/-- The **toric threefold of a triangulation**, as a space with its classical topology: the
quotient of the points of `ℂ^V` whose zero coordinates lie in one triangle by the group of the
relations among the rays (Cox, Little and Schenck, *Toric Varieties*, Theorem 5.1.11). -/
def ComplexPoints : Type := Quotient X.coxSetoid

instance : TopologicalSpace X.ComplexPoints := inferInstanceAs (TopologicalSpace (Quotient _))

variable {X}

/-- The point of the toric threefold with given homogeneous coordinates. -/
def point (z : X.coxSet) : X.ComplexPoints := Quotient.mk _ z

theorem point_eq_point_iff {z w : X.coxSet} :
    point z = point w ↔ ∃ t ∈ X.coxGroup, ∀ p, w.1 p = t p * z.1 p :=
  Quotient.eq (r := X.coxSetoid)

theorem point_surjective : Function.Surjective (point (X := X)) := Quotient.mk_surjective

theorem isQuotientMap_point : Topology.IsQuotientMap (point (X := X)) := isQuotientMap_quotient_mk'

variable (X)

/-- The part of the toric threefold where the coordinates outside a set of vertices are not
zero. -/
def piece (A : Set (ℤ × ℤ)) : Set X.ComplexPoints :=
  point '' {z | ∀ p, p.1 ∉ A → z.1 p ≠ 0}

variable {X}

@[simp]
theorem point_mem_piece {A : Set (ℤ × ℤ)} {z : X.coxSet} :
    point z ∈ X.piece A ↔ ∀ p, p.1 ∉ A → z.1 p ≠ 0 := by
  refine ⟨?_, fun h => ⟨z, h, rfl⟩⟩
  rintro ⟨w, hw, h⟩ p hp
  obtain ⟨t, -, ht⟩ := point_eq_point_iff.1 h
  rw [ht]
  exact mul_ne_zero (t p).ne_zero (hw p hp)

theorem isOpen_piece (A : Set (ℤ × ℤ)) : IsOpen (X.piece A) := by
  rw [← isQuotientMap_point.isOpen_preimage]
  have h : point ⁻¹' X.piece A = ⋂ p : X.Vertex, ⋂ _ : p.1 ∉ A, {z : X.coxSet | z.1 p ≠ 0} := by
    ext z
    simp
  rw [h]
  refine isOpen_iInter_of_finite fun p => isOpen_iInter_of_finite fun _ => ?_
  exact isOpen_compl_singleton.preimage ((continuous_apply p).comp continuous_subtype_val)

theorem piece_mono {A B : Set (ℤ × ℤ)} (h : A ⊆ B) : X.piece A ⊆ X.piece B := by
  rintro _ ⟨z, hz, rfl⟩
  exact point_mem_piece.2 fun p hp => hz p fun hA => hp (h hA)

theorem piece_inter (A B : Set (ℤ × ℤ)) : X.piece A ∩ X.piece B = X.piece (A ∩ B) := by
  ext x
  obtain ⟨z, rfl⟩ := point_surjective x
  simp only [mem_inter_iff, point_mem_piece]
  refine ⟨fun h p hp => ?_, fun h =>
    ⟨fun p hp => h p fun k => hp k.1, fun p hp => h p fun k => hp k.2⟩⟩
  by_cases hA : p.1 ∈ A
  · exact h.2 p fun hB => hp ⟨hA, hB⟩
  · exact h.1 p hA

theorem iUnion_piece : ⋃ σ, X.piece (range (X.vertex σ)) = univ := by
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨z, rfl⟩ := point_surjective x
  obtain ⟨σ, hσ⟩ := z.2
  exact mem_iUnion.2 ⟨σ, point_mem_piece.2 fun p hp h => hp (hσ p h)⟩

/-! ### The charts -/

variable (X)

/-- The barycentric coordinate of a point of the plane at a vertex of a triangle: the affine
function that is one there and zero at the two other vertices. -/
def bary (σ : Fin X.numTriangles) (i : Fin 3) (q : ℤ × ℤ) : ℤ :=
  planeDet (X.vertex σ (i + 1) - q) (X.vertex σ (i + 2) - q)

variable {X}

theorem bary_vertex (σ : Fin X.numTriangles) (i j : Fin 3) :
    X.bary σ i (X.vertex σ j) = if i = j then 1 else 0 := by
  have h := X.det_eq_one σ
  simp only [planeDet, Prod.fst_sub, Prod.snd_sub] at h
  fin_cases i <;> fin_cases j <;>
    simp only [bary, planeDet, Prod.fst_sub, Prod.snd_sub, Fin.isValue, Fin.mk_one, Fin.zero_eta,
      Fin.reduceFinMk, Fin.reduceAdd, zero_add, if_true, reduceIte, Fin.reduceEq] <;>
    first | ring1 | linear_combination h

theorem sum_bary (σ : Fin X.numTriangles) (q : ℤ × ℤ) (a b c : ℤ) :
    ∑ i, X.bary σ i q * (a * (X.vertex σ i).1 + b * (X.vertex σ i).2 + c) =
      a * q.1 + b * q.2 + c := by
  have h := X.det_eq_one σ
  simp only [planeDet, Prod.fst_sub, Prod.snd_sub] at h
  simp only [Fin.sum_univ_three, bary, planeDet, Prod.fst_sub, Prod.snd_sub, Fin.isValue,
    Fin.reduceAdd, zero_add]
  linear_combination (a * q.1 + b * q.2 + c) * h

/-- A product over the vertices whose factors are one outside a triangle. -/
theorem prod_triangle {M : Type*} [CommMonoid M] (σ : Fin X.numTriangles) (f : ℤ × ℤ → M)
    (hf : ∀ p, p ∉ range (X.vertex σ) → f p = 1) :
    ∏ p : X.Vertex, f p.1 = ∏ i, f (X.vertex σ i) := by
  classical
  symm
  refine Finset.prod_of_injOn (fun i => (⟨X.vertex σ i, σ, i, rfl⟩ : X.Vertex))
    (fun i _ j _ h => X.vertex_injective σ (congrArg Subtype.val h)) (fun _ _ => by simp)
    (fun p _ hp => ?_)
    fun _ _ => rfl
  refine hf _ ?_
  rintro ⟨i, hi⟩
  exact hp ⟨i, by simp, Subtype.ext hi⟩

theorem prod_zpow_of_mem {t : X.Vertex → ℂˣ} (ht : t ∈ X.coxGroup) (a b c : ℤ) :
    ∏ p, t p ^ (a * p.1.1 + b * p.1.2 + c) = 1 := by
  obtain ⟨h1, h2, h3⟩ := ht
  calc ∏ p, t p ^ (a * p.1.1 + b * p.1.2 + c)
      = (∏ p, t p ^ p.1.1) ^ a * (∏ p, t p ^ p.1.2) ^ b * (∏ p, t p) ^ c := by
        rw [← Finset.prod_zpow, ← Finset.prod_zpow, ← Finset.prod_zpow, ← Finset.prod_mul_distrib,
          ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun p _ => ?_
        rw [← zpow_mul, ← zpow_mul, zpow_add, zpow_add, mul_comm a, mul_comm b]
    _ = 1 := by rw [h1, h2, h3]; simp

variable (X)

/-- The coordinate of the chart of a triangle at its `i`-th vertex, in homogeneous coordinates. -/
noncomputable def coordinate (σ : Fin X.numTriangles) (z : X.Vertex → ℂ) (i : Fin 3) : ℂ :=
  ∏ p, z p ^ X.bary σ i p.1

/-- Homogeneous coordinates of a point of the chart `ℂ³` of a triangle: the given ones at its
vertices and one at all others. -/
noncomputable def chartPoint (σ : Fin X.numTriangles) (u : Fin 3 → ℂ) : X.coxSet :=
  ⟨fun p => Function.extend (X.vertex σ) u 1 p.1, σ, fun p hp => by
    by_contra h
    exact one_ne_zero ((Function.extend_apply' u (1 : ℤ × ℤ → ℂ) _ h).symm.trans hp)⟩

/-- The chart `ℂ³` of a triangle. -/
noncomputable def chartMap (σ : Fin X.numTriangles) (u : Fin 3 → ℂ) : X.ComplexPoints :=
  point (X.chartPoint σ u)

variable {X}

theorem coordinate_chartPoint (σ : Fin X.numTriangles) (u : Fin 3 → ℂ) :
    X.coordinate σ (X.chartPoint σ u).1 = u := by
  funext i
  rw [coordinate, chartPoint]
  rw [prod_triangle σ (fun p => Function.extend (X.vertex σ) u 1 p ^ X.bary σ i p)]
  · simp [(X.vertex_injective σ).extend_apply, bary_vertex]
  · intro p hp
    rw [Function.extend_apply' _ _ _ hp, Pi.one_apply, one_zpow]

theorem coordinate_mul {t : X.Vertex → ℂˣ} (ht : t ∈ X.coxGroup) (σ : Fin X.numTriangles)
    (z : X.Vertex → ℂ) : X.coordinate σ (fun p => t p * z p) = X.coordinate σ z := by
  funext i
  have h : ∀ q : ℤ × ℤ, X.bary σ i q =
      ((X.vertex σ (i + 1)).2 - (X.vertex σ (i + 2)).2) * q.1 +
        ((X.vertex σ (i + 2)).1 - (X.vertex σ (i + 1)).1) * q.2 +
        planeDet (X.vertex σ (i + 1)) (X.vertex σ (i + 2)) := fun q => by
    simp only [bary, planeDet, Prod.fst_sub, Prod.snd_sub]
    ring
  have h1 : ∏ p, ((t p : ℂˣ) : ℂ) ^ X.bary σ i p.1 = 1 := by
    have h2 := prod_zpow_of_mem ht ((X.vertex σ (i + 1)).2 - (X.vertex σ (i + 2)).2)
      ((X.vertex σ (i + 2)).1 - (X.vertex σ (i + 1)).1)
      (planeDet (X.vertex σ (i + 1)) (X.vertex σ (i + 2)))
    simp only [h]
    have h3 := congrArg Units.val h2
    rw [Units.coe_prod, Units.val_one] at h3
    simpa only [Units.val_zpow_eq_zpow_val] using h3
  simp only [coordinate, mul_zpow, Finset.prod_mul_distrib, h1, one_mul]

/-- The chart of a triangle at its coordinates is the given point. -/
theorem chartMap_coordinate (σ : Fin X.numTriangles) (z : X.coxSet)
    (hz : ∀ p, p.1 ∉ range (X.vertex σ) → z.1 p ≠ 0) :
    X.chartMap σ (X.coordinate σ z.1) = point z := by
  classical
  let y (p : X.Vertex) : ℂˣ :=
    if h : p.1 ∈ range (X.vertex σ) then 1 else Units.mk0 (z.1 p) (hz p h)
  let s (i : Fin 3) : ℂˣ := ∏ p, y p ^ X.bary σ i p.1
  have hy (p : X.Vertex) (h : p.1 ∉ range (X.vertex σ)) : (y p : ℂ) = z.1 p := by
    simp only [y, dif_neg h, Units.val_mk0]
  have hy1 (p : X.Vertex) (h : p.1 ∈ range (X.vertex σ)) : y p = 1 := dif_pos h
  let t (p : X.Vertex) : ℂˣ := y p * Function.extend (X.vertex σ) (fun i => (s i)⁻¹) 1 p.1
  have key (a b c : ℤ) : ∏ p, t p ^ (a * p.1.1 + b * p.1.2 + c) = 1 := by
    simp only [t, mul_zpow, Finset.prod_mul_distrib]
    rw [prod_triangle σ (fun p => Function.extend (X.vertex σ) (fun i => (s i)⁻¹) 1 p ^
      (a * p.1 + b * p.2 + c)) fun p hp => by
        rw [Function.extend_apply' _ _ _ hp, Pi.one_apply, one_zpow]]
    simp only [(X.vertex_injective σ).extend_apply, s, inv_zpow, ← Finset.prod_zpow,
      Finset.prod_inv_distrib]
    rw [mul_inv_eq_one, Finset.prod_comm]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← sum_bary σ]
    simp only [Fin.sum_univ_three, Fin.prod_univ_three, ← zpow_add, ← zpow_mul]
  refine point_eq_point_iff.2 ⟨t, ⟨?_, ?_, ?_⟩, fun p => ?_⟩
  · simpa using key 1 0 0
  · simpa using key 0 1 0
  · simpa using key 0 0 1
  · change z.1 p = (t p : ℂ) * Function.extend (X.vertex σ) (X.coordinate σ z.1) 1 p.1
    by_cases hp : p.1 ∈ range (X.vertex σ)
    · obtain ⟨i, hi⟩ := hp
      have h1 : X.coordinate σ z.1 i = z.1 p * s i := by
        simp only [coordinate, s, Units.coe_prod, Units.val_zpow_eq_zpow_val]
        have h2 : z.1 p = ∏ q, if q = p then z.1 q else 1 := by simp
        rw [h2, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun q _ => ?_
        by_cases hq : q.1 ∈ range (X.vertex σ)
        · obtain ⟨j, hj⟩ := hq
          rw [hy1 q ⟨j, hj⟩, ← hj, bary_vertex]
          have h3 : q = p ↔ i = j := by
            rw [Subtype.ext_iff, ← hi, ← hj, (X.vertex_injective σ).eq_iff, eq_comm]
          by_cases hij : i = j <;> simp [h3, hij]
        · have h3 : q ≠ p := fun h => hq (h ▸ ⟨i, hi⟩)
          rw [if_neg h3, one_mul, hy q hq]
      simp only [t]
      rw [← hi, (X.vertex_injective σ).extend_apply, (X.vertex_injective σ).extend_apply, h1,
        hy1 p ⟨i, hi⟩, one_mul, mul_comm (z.1 p), Units.inv_mul_cancel_left]
    · simp only [t]
      rw [Function.extend_apply' _ _ _ hp, Function.extend_apply' _ _ _ hp, Pi.one_apply,
        Pi.one_apply, mul_one, mul_one, hy p hp]

theorem point_mem_image_chartMap (σ : Fin X.numTriangles) (z : X.coxSet) (V : Set (Fin 3 → ℂ)) :
    point z ∈ X.chartMap σ '' V ↔
      (∀ p, p.1 ∉ range (X.vertex σ) → z.1 p ≠ 0) ∧ X.coordinate σ z.1 ∈ V := by
  constructor
  · rintro ⟨u, hu, h⟩
    obtain ⟨t, ht, k⟩ := point_eq_point_iff.1 h
    have hz : z.1 = fun p => t p * (X.chartPoint σ u).1 p := funext k
    refine ⟨fun p hp => ?_, ?_⟩
    · have h1 : (X.chartPoint σ u).1 p = 1 := Function.extend_apply' u (1 : ℤ × ℤ → ℂ) _ hp
      rw [k, h1, mul_one]
      exact (t p).ne_zero
    · rwa [hz, coordinate_mul ht, coordinate_chartPoint]
  · rintro ⟨hz, h⟩
    exact ⟨_, h, chartMap_coordinate σ z hz⟩

theorem continuousOn_coordinate (σ : Fin X.numTriangles) : ContinuousOn (X.coordinate σ)
    {z | ∀ p : X.Vertex, p.1 ∉ range (X.vertex σ) → z p ≠ 0} := by
  refine continuousOn_pi.2 fun i => continuousOn_finsetProd _ fun p _ => ?_
  refine (continuous_apply p).continuousOn.zpow₀ _ fun z hz => ?_
  by_cases hp : p.1 ∈ range (X.vertex σ)
  · obtain ⟨j, hj⟩ := hp
    right
    rw [← hj, bary_vertex]
    split_ifs <;> simp
  · exact Or.inl (hz p hp)

/-- **The chart of a triangle is an open embedding** of `ℂ³`. -/
theorem isOpenEmbedding_chartMap (σ : Fin X.numTriangles) :
    Topology.IsOpenEmbedding (X.chartMap σ) := by
  refine .of_continuous_injective_isOpenMap ?_ (fun u v h => ?_) fun V hV => ?_
  · refine isQuotientMap_point.continuous.comp (Continuous.subtype_mk (continuous_pi fun p => ?_) _)
    by_cases hp : p.1 ∈ range (X.vertex σ)
    · obtain ⟨i, hi⟩ := hp
      simp only [← hi, (X.vertex_injective σ).extend_apply]
      exact continuous_apply i
    · simp only [Function.extend_apply' _ _ _ hp]
      exact continuous_const
  · obtain ⟨t, ht, k⟩ := point_eq_point_iff.1 h
    rw [← coordinate_chartPoint σ u, ← coordinate_chartPoint σ v, funext k, coordinate_mul ht]
  · rw [← isQuotientMap_point.isOpen_preimage]
    have h : point ⁻¹' (X.chartMap σ '' V) = Subtype.val ⁻¹'
        ({z | ∀ p : X.Vertex, p.1 ∉ range (X.vertex σ) → z p ≠ 0} ∩ X.coordinate σ ⁻¹' V) := by
      ext z
      exact point_mem_image_chartMap σ z V
    rw [h]
    refine ((continuousOn_coordinate σ).isOpen_inter_preimage ?_ hV).preimage continuous_subtype_val
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun p => isOpen_iInter_of_finite fun _ =>
      isOpen_compl_singleton.preimage (continuous_apply p)

/-- In the chart of a triangle a piece is given by the coordinates that are not zero. -/
theorem chartMap_mem_piece {σ : Fin X.numTriangles} {u : Fin 3 → ℂ} {A : Set (ℤ × ℤ)} :
    X.chartMap σ u ∈ X.piece A ↔ ∀ i, X.vertex σ i ∉ A → u i ≠ 0 := by
  rw [chartMap, point_mem_piece]
  refine ⟨fun h i hi => ?_, fun h p hp => ?_⟩
  · have h1 : Function.extend (X.vertex σ) u 1 (X.vertex σ i) ≠ 0 := h ⟨_, σ, i, rfl⟩ hi
    rwa [(X.vertex_injective σ).extend_apply] at h1
  · change Function.extend (X.vertex σ) u 1 p.1 ≠ 0
    by_cases hp' : p.1 ∈ range (X.vertex σ)
    · obtain ⟨i, hi⟩ := hp'
      rw [← hi, (X.vertex_injective σ).extend_apply]
      exact h i (hi ▸ hp)
    · rw [Function.extend_apply' _ _ _ hp']
      exact one_ne_zero

/-- The charts cover the pieces of the triangles. -/
theorem range_chartMap (σ : Fin X.numTriangles) :
    range (X.chartMap σ) = X.piece (range (X.vertex σ)) := by
  ext x
  obtain ⟨z, rfl⟩ := point_surjective x
  rw [← image_univ, point_mem_image_chartMap, point_mem_piece]
  exact and_iff_left (mem_univ _)

end GromovWitten.ToricTriangulation
