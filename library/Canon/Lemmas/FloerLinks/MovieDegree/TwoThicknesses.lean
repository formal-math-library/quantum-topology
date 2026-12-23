/-
The degree of a foam in space whose facets have thickness one or two.
-/
import Canon.Lemmas.FloerLinks.MovieDegree.FaceComplex
import Canon.Lemmas.FloerLinks.TraceBinding
import Canon.Lemmas.LinkPoly.FoamEvaluation.RightHandSides
import Canon.Lemmas.Bordism.EulerContractible
import Canon.Lemmas.SingularHomology.EulerHandles
import Canon.LinkPoly.FoamEvaluation.Degree
import Mathlib.Analysis.Convex.Contractible

/-!
# Foams with thicknesses one and two

In a foam with thicknesses one and two the bindings are where the two parts meet.  If these meet
in upright segments only, the degree is minus `N - 1` times the Euler characteristic of the thin
part, less `2 (N - 2)` times that of the thick part, plus `N - 2` times the number of segments.

## Main definitions

* `FloerLinks.Trace.thicknessFaces`, `FloerLinks.Trace.thicknessSet`: the two parts.

## Main results

* `FloerLinks.Trace.degree_eq_neg_sum`: the degree over the faces.
* `FloerLinks.Trace.degree_eq_of_two`: the degree.
-/

open GlFoam GlFoam.Triangulation Set AlgebraicTopology HandleCalculus

noncomputable section

namespace FloerLinks.Trace

variable (F : Foam Space) (θ : ℕ)

open Classical in
/-- The faces of the triangles of thickness `θ`. -/
def thicknessFaces : Finset (Finset Space) :=
  trianglesFaces F.vertex (Finset.univ.filter fun t => F.thickness (F.facet t) = θ)

/-- The points of the triangles of thickness `θ`. -/
def thicknessSet : Set Space :=
  ⋃ t, ⋃ (_ : F.thickness (F.facet t) = θ), convexHull ℝ (range (F.vertex t))

variable {F θ}

/-- The points of the faces of thickness `θ` are the points of these triangles. -/
theorem iUnion_thicknessFaces :
    ⋃ s ∈ thicknessFaces F θ, convexHull ℝ (s : Set Space) = thicknessSet F θ := by
  rw [thicknessFaces, iUnion_trianglesFaces]
  ext x
  simp [thicknessSet]

/-- The Euler characteristic of the part of thickness `θ`. -/
theorem hasFiniteEuler_thicknessSet (h : IsSpatial F.vertex) :
    HasFiniteEuler ↥(thicknessSet F θ) (∑ s ∈ thicknessFaces F θ, (-1 : ℤ) ^ (s.card + 1)) := by
  have : thicknessSet F θ = ⋃ t ∈ Finset.univ.filter (fun t => F.thickness (F.facet t) = θ),
      convexHull ℝ (range (F.vertex t)) := by
    ext x
    simp [thicknessSet]
  rw [this]
  exact h.hasFiniteEuler_trianglesFaces _

/-- A single vertex is a face of thickness `θ` exactly if it is one of such a triangle. -/
theorem singleton_mem_thicknessFaces {v : Space} :
    {v} ∈ thicknessFaces F θ ↔ ∃ t, F.thickness (F.facet t) = θ ∧ ∃ k, F.vertex t k = v := by
  simp [thicknessFaces, mem_trianglesFaces]

/-- An edge is a face of thickness `θ` exactly if one of the triangles along it has it. -/
theorem edge_mem_thicknessFaces (s : Fin F.numTriangles × Fin 3) :
    (edge F.vertex s).toFinset ∈ thicknessFaces F θ ↔
      ∃ s' ∈ sidesAlong F.vertex s, F.thickness (F.facet s'.1) = θ := by
  simp only [thicknessFaces, mem_trianglesFaces, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.nonempty_iff_ne_empty, ne_eq, Sym2.toFinset_ne_empty, not_false_eq_true]
  constructor
  · rintro ⟨t, ht, hsub⟩
    obtain ⟨i, hi⟩ := hsub (Sym2.mem_toFinset.2 (Sym2.mem_mk_left _ _))
    obtain ⟨j, hj⟩ := hsub (Sym2.mem_toFinset.2 (Sym2.mem_mk_right _ _))
    have hij : i ≠ j := fun e => F.vertex_injective s.1 |>.ne
      ((show ∀ k : Fin 3, k ≠ k + 1 by decide) s.2) (hi.symm.trans (e ▸ hj))
    rcases (show j = i + 1 ∨ i = j + 1 by revert hij; fin_cases i <;> fin_cases j <;> decide) with
      rfl | rfl
    · exact ⟨(t, i), Finset.mem_filter.2 ⟨Finset.mem_univ _,
        congrArg₂ (fun a b => s(a, b)) hi hj⟩, ht⟩
    · exact ⟨(t, j), Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (congrArg₂ (fun a b => s(a, b)) hj hi).trans Sym2.eq_swap⟩, ht⟩
  · rintro ⟨s', hs', ht⟩
    refine ⟨s'.1, ht, fun v hv => ?_⟩
    rw [Finset.mem_coe, ← (Finset.mem_filter.1 hs').2, Sym2.mem_toFinset] at hv
    rcases Sym2.mem_iff.1 hv with rfl | rfl <;> exact mem_range_self _

/-- A triangle is a face of thickness `θ` exactly if it has that thickness. -/
theorem triangle_mem_thicknessFaces (h : IsSpatial F.vertex) (t : Fin F.numTriangles) :
    Finset.univ.image (F.vertex t) ∈ thicknessFaces F θ ↔ F.thickness (F.facet t) = θ := by
  classical
  simp only [thicknessFaces, mem_trianglesFaces, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨_, t', ht', hsub⟩ => ?_, fun ht =>
    ⟨⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩, t, ht, by simp⟩⟩
  obtain rfl : t = t' := h.injective (Finset.eq_of_subset_of_card_le (fun v hv => by
      simpa using hsub hv) (by
    rw [Finset.card_image_of_injective _ (F.vertex_injective t),
      Finset.card_image_of_injective _ (F.vertex_injective t')]))
  exact ht'

/-- The weight of the greatest thickness among some triangles. -/
theorem topWeight_eq_of_le (N : ℕ) {A : Finset (Fin F.numTriangles)} {m : ℕ}
    (hle : ∀ t ∈ A, F.thickness (F.facet t) ≤ m) (hm : ∃ t ∈ A, F.thickness (F.facet t) = m) :
    F.topWeight N A = (m : ℤ) * ((N : ℤ) - m) := by
  have : (A.sup fun t => F.thickness (F.facet t)) = m := by
    obtain ⟨t, ht, rfl⟩ := hm
    exact le_antisymm (Finset.sup_le hle) (Finset.le_sup (f := fun t => F.thickness (F.facet t)) ht)
  rw [Foam.topWeight, this]

/-- **The degree is minus the sum of the weights of the faces**, with the signs of the Euler
characteristic. -/
theorem degree_eq_neg_sum (h : IsSpatial F.vertex) (N : ℕ) {w : Finset Space → ℤ}
    (w₁ : ∀ v ∈ points F.vertex, F.vertexWeight N v = w {v})
    (w₂ : ∀ s, F.edgeWeight N (edge F.vertex s) = w (edge F.vertex s).toFinset)
    (w₃ : ∀ t, F.topWeight N {t} = w (Finset.univ.image (F.vertex t))) :
    F.degree N = -∑ s ∈ trianglesFaces F.vertex Finset.univ, (-1 : ℤ) ^ (s.card + 1) * w s := by
  classical
  set A := trianglesFaces F.vertex Finset.univ
  have hmem : ∀ {s : Finset Space}, s ∈ A ↔
      s.Nonempty ∧ ∃ t, (s : Set Space) ⊆ range (F.vertex t) := by simp [A, mem_trianglesFaces]
  have hcard : ∀ s ∈ A, s.card = 1 ∨ s.card = 2 ∨ s.card = 3 := fun s hs => by
    obtain ⟨hne, t, ht⟩ := hmem.1 hs
    have := Finset.card_le_card (show s ⊆ Finset.univ.image (F.vertex t) from
      fun x hx => by simpa using ht hx)
    rw [Finset.card_image_of_injective _ (F.vertex_injective t), Finset.card_univ,
      Fintype.card_fin] at this
    have := hne.card_pos
    omega
  have h3 : ∑ t, F.topWeight N {t} = ∑ s ∈ A.filter (fun s => s.card = 3), w s := by
    refine Finset.sum_bij (fun t _ => Finset.univ.image (F.vertex t)) (fun t _ => ?_)
      (fun t _ t' _ e => h.injective e) (fun s hs => ?_) fun t _ => w₃ t
    · refine Finset.mem_filter.2 ⟨hmem.2 ⟨by simp, t, by simp⟩, ?_⟩
      rw [Finset.card_image_of_injective _ (F.vertex_injective t)]
      rfl
    · obtain ⟨hs, hs3⟩ := Finset.mem_filter.1 hs
      obtain ⟨-, t, ht⟩ := hmem.1 hs
      refine ⟨t, Finset.mem_univ _, (Finset.eq_of_subset_of_card_le
        (fun x hx => by simpa using ht hx) ?_).symm⟩
      rw [Finset.card_image_of_injective _ (F.vertex_injective t), hs3]
      rfl
  have h2 : ∑ e ∈ Finset.univ.image (edge F.vertex), F.edgeWeight N e =
      ∑ s ∈ A.filter (fun s => s.card = 2), w s := by
    refine Finset.sum_bij (fun e _ => e.toFinset) (fun e he => ?_)
      (fun e _ e' _ h' => ?_) (fun s hs => ?_) fun e he => ?_
    · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 he
      refine Finset.mem_filter.2 ⟨hmem.2 ⟨?_, q.1, fun x hx => ?_⟩, ?_⟩
      · exact Finset.nonempty_iff_ne_empty.2 (Sym2.toFinset_ne_empty _)
      · rcases Sym2.mem_iff.1 (Sym2.mem_toFinset.1 hx) with rfl | rfl <;> exact mem_range_self _
      · exact Sym2.card_toFinset_of_not_isDiag _ fun hd =>
          h.edge_ne_zero q (sub_eq_zero.2 (Sym2.mk_isDiag_iff.1 hd).symm)
    · refine Sym2.ext fun x => ?_
      rw [← Sym2.mem_toFinset, ← Sym2.mem_toFinset, h']
    · obtain ⟨hs, hs2⟩ := Finset.mem_filter.1 hs
      obtain ⟨-, t, ht⟩ := hmem.1 hs
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hs2
      obtain ⟨i, hi⟩ := ht (Finset.mem_insert_self a _)
      obtain ⟨j, hj⟩ := ht (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
      have hij : i ≠ j := fun e => hab (by rw [← hi, ← hj, e])
      rcases (show j = i + 1 ∨ i = j + 1 by revert hij; fin_cases i <;> fin_cases j <;> decide)
        with rfl | rfl
      · exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (t, i)), by
          simp [edge, Triangulation.tail, Triangulation.head, hi, hj, Sym2.toFinset_mk_eq]⟩
      · exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (t, j)), by
          simp [edge, Triangulation.tail, Triangulation.head, hi, hj, Sym2.toFinset_mk_eq,
            Finset.pair_comm]⟩
    · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 he
      exact w₂ q
  have h1 : ∑ v ∈ points F.vertex, F.vertexWeight N v =
      ∑ s ∈ A.filter (fun s => s.card = 1), w s := by
    refine Finset.sum_bij (fun v _ => {v}) (fun v hv => ?_)
      (fun v _ v' _ h' => Finset.singleton_inj.1 h') (fun s hs => ?_) fun v hv => w₁ v hv
    · obtain ⟨⟨t, k⟩, -, rfl⟩ := Finset.mem_image.1 hv
      exact Finset.mem_filter.2 ⟨hmem.2 ⟨by simp, t, by simp⟩, rfl⟩
    · obtain ⟨hs, hs1⟩ := Finset.mem_filter.1 hs
      obtain ⟨-, t, ht⟩ := hmem.1 hs
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hs1
      obtain ⟨k, hk⟩ := ht (Finset.mem_singleton_self v)
      exact ⟨v, Finset.mem_image.2 ⟨(t, k), Finset.mem_univ _, hk⟩, rfl⟩
  rw [Foam.degree, h2, h3, h1, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s hs => ?_
  rcases hcard s hs with e | e | e <;> simp [e]

section Two

variable (hθ : ∀ t, F.thickness (F.facet t) = 1 ∨ F.thickness (F.facet t) = 2)
include hθ

/-- The sides along a binding: the thick one is alone of thickness two, the thin ones have one. -/
theorem binding_two {s : Fin F.numTriangles × Fin 3} (hs : IsBinding F.vertex s) :
    ∃ q ∈ sidesAlong F.vertex s, IsThick F.vertex F.prev q ∧ F.thickness (F.facet q.1) = 2 ∧
      F.thinProduct q = 1 ∧ (∃ q' ∈ sidesAlong F.vertex s, F.thickness (F.facet q'.1) = 1) ∧
      ∀ q' ∈ sidesAlong F.vertex s, IsThick F.vertex F.prev q' → q' = q := by
  classical
  have hstep : ∀ q, IsBinding F.vertex q →
      F.prev q ∈ sidesAlong F.vertex q ∧ IsBinding F.vertex (F.prev q) ∧
        sidesAlong F.vertex (F.prev q) = sidesAlong F.vertex q := fun q hq => by
    have hmem : F.prev q ∈ sidesAlong F.vertex q :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, (F.prev_of_binding q hq).1⟩
    have := sidesAlong_eq_of_mem hmem
    exact ⟨hmem, by rw [IsBinding, this]; exact hq, this⟩
  obtain ⟨m1, b1, e1⟩ := hstep s hs
  obtain ⟨m2, b2, e2⟩ := hstep _ b1
  obtain ⟨q, hq, hqt⟩ : ∃ q ∈ sidesAlong F.vertex s, IsThick F.vertex F.prev q := by
    rcases F.exists_thick s hs with h | h | h
    exacts [⟨s, self_mem_sidesAlong s, h⟩, ⟨_, m1, h⟩, ⟨_, e1 ▸ m2, h⟩]
  have hsum : F.thickness (F.facet q.1) =
      F.thickness (F.facet (F.prev q).1) + F.thickness (F.facet (F.prev (F.prev q)).1) :=
    F.flow q hqt
  have h2 : F.thickness (F.facet q.1) = 2 ∧ F.thickness (F.facet (F.prev q).1) = 1 ∧
      F.thickness (F.facet (F.prev (F.prev q)).1) = 1 := by
    rcases hθ q.1 with h | h <;> rcases hθ (F.prev q).1 with h' | h' <;>
      rcases hθ (F.prev (F.prev q)).1 with h'' | h'' <;> omega
  obtain ⟨n1, c1, d1⟩ := hstep q hqt.1
  obtain ⟨n2, c2, d2⟩ := hstep _ c1
  have hqs := sidesAlong_eq_of_mem hq
  refine ⟨q, hq, hqt, h2.1, ?_, ⟨F.prev q, hqs ▸ n1, h2.2.1⟩, fun q' hq' hq't => ?_⟩
  · rw [Foam.thinProduct, h2.2.1, h2.2.2]
    norm_num
  obtain ⟨-, hne, hcyc⟩ := F.prev_of_binding q hqt.1
  have hne' := (F.prev_of_binding _ c1).2.1
  have hne'' : F.prev (F.prev q) ≠ q := fun e => hne (by
    have := congrArg F.prev e
    rw [hcyc] at this
    exact this.symm)
  have hall : sidesAlong F.vertex s = {q, F.prev q, F.prev (F.prev q)} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨hq, hqs ▸ n1, hqs ▸ d1 ▸ n2⟩
    · rw [show (sidesAlong F.vertex s).card = 3 from hs, Finset.card_eq_three.2
        ⟨q, F.prev q, F.prev (F.prev q), hne.symm, hne''.symm, hne'.symm, rfl⟩]
  have h2' : F.thickness (F.facet q'.1) = 2 := by
    have := F.flow q' hq't
    change F.thickness (F.facet q'.1) = F.thickness (F.facet (F.prev q').1) +
      F.thickness (F.facet (F.prev (F.prev q')).1) at this
    rcases hθ q'.1 with h | h <;> rcases hθ (F.prev q').1 with h' | h' <;>
      rcases hθ (F.prev (F.prev q')).1 with h'' | h'' <;> omega
  rw [hall] at hq'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
  rcases hq' with rfl | rfl | rfl
  · rfl
  · omega
  · omega

omit hθ in
/-- Away from the bindings the triangles along an edge have one thickness. -/
theorem thickness_eq_of_not_binding (h : IsSpatial F.vertex) {s s' : Fin F.numTriangles × Fin 3}
    (hs : ¬IsBinding F.vertex s) (hs' : s' ∈ sidesAlong F.vertex s) :
    F.thickness (F.facet s'.1) = F.thickness (F.facet s.1) := by
  rcases eq_or_ne s' s with rfl | hne
  · rfl
  have hreg : IsRegular F.vertex s := by
    have h2 : 2 ≤ (sidesAlong F.vertex s).card :=
      Finset.one_lt_card.2 ⟨s', hs', s, self_mem_sidesAlong s, hne⟩
    have := F.sides_le s
    have : (sidesAlong F.vertex s).card ≠ 3 := hs
    show (sidesAlong F.vertex s).card = 2
    omega
  refine congrArg F.thickness (Quot.sound ⟨?_, s.2, s'.2, ?_, hreg⟩).symm
  · exact fun e => hne (h.side_ext (Finset.mem_filter.1 hs').2 e.symm)
  · exact (Finset.mem_filter.1 hs').2.symm

/-- The weight of an edge is made up from those of the two parts. -/
theorem edgeWeight_eq (h : IsSpatial F.vertex) (N : ℕ) (s : Fin F.numTriangles × Fin 3) :
    F.edgeWeight N (edge F.vertex s) =
      (if (edge F.vertex s).toFinset ∈ thicknessFaces F 1 then (N : ℤ) - 1 else 0) +
        (if (edge F.vertex s).toFinset ∈ thicknessFaces F 2 then 2 * ((N : ℤ) - 2) else 0) -
        if (edge F.vertex s).toFinset ∈ thicknessFaces F 1 ∧
          (edge F.vertex s).toFinset ∈ thicknessFaces F 2 then (N : ℤ) - 2 else 0 := by
  classical
  simp only [edge_mem_thicknessFaces]
  unfold Foam.edgeWeight
  rw [show ∀ [DecidableEq (Sym2 Space)], (Finset.univ.filter fun s' =>
      edge F.vertex s' = edge F.vertex s) = sidesAlong F.vertex s from by
        intro; ext; simp [sidesAlong]]
  rw [show ∀ [DecidablePred fun s' => edge F.vertex s' = edge F.vertex s ∧
      IsThick F.vertex F.prev s'], (Finset.univ.filter fun s' =>
      edge F.vertex s' = edge F.vertex s ∧ IsThick F.vertex F.prev s') =
      (sidesAlong F.vertex s).filter fun s' => IsThick F.vertex F.prev s' from by
        intro; ext; simp [sidesAlong]]
  by_cases hb : IsBinding F.vertex s
  · obtain ⟨q, hq, hqt, hq2, hq1, hthin, huniq⟩ := binding_two hθ hb
    rw [(Finset.eq_singleton_iff_unique_mem (s := (sidesAlong F.vertex s).filter fun s' =>
        IsThick F.vertex F.prev s')).2 ⟨Finset.mem_filter.2 ⟨hq, hqt⟩,
          fun x hx => huniq x (Finset.mem_filter.1 hx).1 (Finset.mem_filter.1 hx).2⟩,
      Finset.sum_singleton, hq1,
      topWeight_eq_of_le N (m := 2) (fun t _ => by rcases hθ t with h | h <;> omega)
        ⟨q.1, Finset.mem_image_of_mem _ hq, hq2⟩,
      if_pos hthin, if_pos ⟨q, hq, hq2⟩, if_pos ⟨hthin, q, hq, hq2⟩]
    push_cast
    ring
  · have hall := fun s' hs' => thickness_eq_of_not_binding h hb (s' := s') hs'
    have hiff : ∀ m, (∃ s' ∈ sidesAlong F.vertex s, F.thickness (F.facet s'.1) = m) ↔
        F.thickness (F.facet s.1) = m :=
      fun m => ⟨fun ⟨s', hs', e⟩ => (hall s' hs').symm.trans e,
        fun e => ⟨s, self_mem_sidesAlong s, e⟩⟩
    rw [(Finset.filter_eq_empty_iff (s := sidesAlong F.vertex s)).2 fun s' hs' ht => hb (by
        rw [IsBinding, ← sidesAlong_eq_of_mem hs']; exact ht.1),
      Finset.sum_empty,
      topWeight_eq_of_le N (m := F.thickness (F.facet s.1))
        (fun t ht => by
          obtain ⟨s', hs', rfl⟩ := Finset.mem_image.1 ht
          exact (hall s' hs').le)
        ⟨s.1, Finset.mem_image_of_mem _ (self_mem_sidesAlong s), rfl⟩]
    simp only [hiff]
    rcases hθ s.1 with h | h <;> simp [h]

/-- The thick sides at a point common to both parts, where these meet in upright segments, are one
or two, so the weight of such a vertex is made up from those of the two parts. -/
theorem vertexWeight_eq (h : IsSpatial F.vertex) (N : ℕ) {P : Finset (ℝ × ℝ)}
    (h12 : thicknessSet F 1 ∩ thicknessSet F 2 = (P : Set (ℝ × ℝ)) ×ˢ Icc (0 : ℝ) 1)
    (v : Space) (hv : v ∈ points F.vertex) :
    F.vertexWeight N v =
      (if {v} ∈ thicknessFaces F 1 then (N : ℤ) - 1 else 0) +
        (if {v} ∈ thicknessFaces F 2 then 2 * ((N : ℤ) - 2) else 0) -
        if {v} ∈ thicknessFaces F 1 ∧ {v} ∈ thicknessFaces F 2 then (N : ℤ) - 2 else 0 := by
  classical
  set A := Finset.univ.filter fun t => ∃ k, F.vertex t k = v with hA
  set S := Finset.univ.filter fun q => v ∈ edge F.vertex q ∧ IsThick F.vertex F.prev q with hS
  have hvw : F.vertexWeight N v =
      F.topWeight N A + (∑ q ∈ S, F.thinProduct q) / max 1 (min 2 (S.card : ℤ)) := by
    simp only [Foam.vertexWeight, hA, hS]
  obtain ⟨⟨t₀, k₀⟩, -, hv₀⟩ := Finset.mem_image.1 hv
  have hmemA : ∀ {q : Fin F.numTriangles × Fin 3}, v ∈ edge F.vertex q → q.1 ∈ A := by
    intro q hq
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rcases Sym2.mem_iff.1 hq with rfl | rfl <;> exact ⟨_, rfl⟩
  have hboth : ∀ q ∈ S, {v} ∈ thicknessFaces F 1 ∧ {v} ∈ thicknessFaces F 2 := by
    intro q hq
    obtain ⟨-, hvq, hqt⟩ := Finset.mem_filter.1 hq
    obtain ⟨q', hq', -, h2, -, ⟨q'', hq'', h1⟩, huniq⟩ := binding_two hθ hqt.1
    refine ⟨singleton_mem_thicknessFaces.2 ⟨q''.1, h1, (Finset.mem_filter.1 (hmemA ?_)).2⟩,
      singleton_mem_thicknessFaces.2 ⟨q'.1, h2, (Finset.mem_filter.1 (hmemA ?_)).2⟩⟩ <;>
      rwa [(Finset.mem_filter.1 ‹_ ∈ sidesAlong F.vertex q›).2]
  by_cases hin : {v} ∈ thicknessFaces F 1 ∧ {v} ∈ thicknessFaces F 2
  · obtain ⟨h1, h2⟩ := hin
    -- every thick side has product one
    have hprod : ∀ q ∈ S, F.thinProduct q = 1 := fun q hq => by
      obtain ⟨-, -, hqt⟩ := Finset.mem_filter.1 hq
      obtain ⟨q', -, -, -, hp, -, huniq⟩ := binding_two hθ hqt.1
      rwa [huniq q (self_mem_sidesAlong q) hqt]
    -- the common edges are upright
    have hup : ∀ q ∈ S, ∀ y ∈ edge F.vertex q, y.1 = v.1 := by
      intro q hq y hy
      obtain ⟨-, hvq, hqt⟩ := Finset.mem_filter.1 hq
      obtain ⟨q', hq', -, t2, -, ⟨q'', hq'', t1⟩, -⟩ := binding_two hθ hqt.1
      by_contra hne
      have hseg : ∀ r ∈ Icc (0 : ℝ) 1, (v + r • (y - v)).1 ∈ P := fun r hr => by
        have hm : ∀ q₁ ∈ sidesAlong F.vertex q,
            v + r • (y - v) ∈ convexHull ℝ (range (F.vertex q₁.1)) := fun q₁ hq₁ => by
          refine (convex_convexHull ℝ _).add_smul_sub_mem ?_ ?_ hr <;>
            refine subset_convexHull ℝ _ ?_
          · rw [← (Finset.mem_filter.1 hq₁).2] at hvq
            rcases Sym2.mem_iff.1 hvq with h | h <;> exact h ▸ mem_range_self _
          · rw [← (Finset.mem_filter.1 hq₁).2] at hy
            rcases Sym2.mem_iff.1 hy with h | h <;> exact h ▸ mem_range_self _
        have : v + r • (y - v) ∈ thicknessSet F 1 ∩ thicknessSet F 2 :=
          ⟨mem_iUnion₂.2 ⟨q''.1, t1, hm _ hq''⟩, mem_iUnion₂.2 ⟨q'.1, t2, hm _ hq'⟩⟩
        rw [h12] at this
        exact this.1
      refine Icc_infinite (zero_lt_one (α := ℝ))
        ((P.finite_toSet.preimage ?_).subset fun r hr => hseg r hr)
      intro r _ r' _ e
      simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub] at e
      exact smul_left_injective ℝ (sub_ne_zero.2 hne) (add_left_cancel e)
    have hle : S.card ≤ 2 := by
      let g : Fin F.numTriangles × Fin 3 → Bool := fun q =>
        decide (v.2 < max (tail F.vertex q).2 (head F.vertex q).2)
      refine (Finset.card_le_card_of_injOn g (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
        ?_).trans (by simp)
      intro q hq q' hq' hg
      replace hq := Finset.mem_coe.1 hq
      replace hq' := Finset.mem_coe.1 hq'
      obtain ⟨-, hvq, hqt⟩ := Finset.mem_filter.1 hq
      obtain ⟨-, hvq', hqt'⟩ := Finset.mem_filter.1 hq'
      -- the other ends
      have other : ∀ p, v ∈ edge F.vertex p → p ∈ S → ∃ w, edge F.vertex p = s(v, w) ∧
          w ≠ v ∧ w.1 = v.1 ∧ (g p = true ↔ v.2 < w.2) := by
        intro p hvp hp
        have hne : tail F.vertex p ≠ head F.vertex p := fun e =>
          h.edge_ne_zero p (sub_eq_zero.2 e.symm)
        rcases Sym2.mem_iff.1 hvp with h' | h'
        · exact ⟨head F.vertex p, by rw [h']; rfl, by rw [h']; exact hne.symm,
            hup p hp _ (Sym2.mem_mk_right _ _), by simp [g, h']⟩
        · exact ⟨tail F.vertex p, by rw [h']; exact Sym2.eq_swap, by rw [h']; exact hne,
            hup p hp _ (Sym2.mem_mk_left _ _), by simp [g, h']⟩
      obtain ⟨w, hw, hwne, hw1, hwg⟩ := other q hvq hq
      obtain ⟨w', hw', hwne', hw1', hwg'⟩ := other q' hvq' hq'
      have hz : w.2 ≠ v.2 := fun e => hwne (Prod.ext hw1 e)
      have hz' : w'.2 ≠ v.2 := fun e => hwne' (Prod.ext hw1' e)
      suffices w = w' by
        obtain ⟨q₀, -, -, -, -, -, huniq⟩ := binding_two hθ hqt.1
        have hmem : q' ∈ sidesAlong F.vertex q :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hw, hw', this]⟩
        exact (huniq q (self_mem_sidesAlong q) hqt).trans (huniq q' hmem hqt').symm
      have sub : ∀ (p : Fin F.numTriangles × Fin 3) (u : Space), edge F.vertex p = s(v, u) →
          (({v, u} : Finset Space) : Set Space) ⊆ range (F.vertex p.1) := by
        intro p u hp y hy
        have : y ∈ edge F.vertex p := by rw [hp]; simpa using hy
        rcases Sym2.mem_iff.1 this with rfl | rfl <;> exact mem_range_self _
      -- one of the ends lies on the other edge
      have near : ∀ {u u' : Space}, u.1 = v.1 → u'.1 = v.1 → u ≠ v →
          (v.2 ≤ u.2 ∧ u.2 ≤ u'.2 ∨ u'.2 ≤ u.2 ∧ u.2 ≤ v.2) →
          ∀ {p p' : Fin F.numTriangles × Fin 3}, edge F.vertex p = s(v, u) →
            edge F.vertex p' = s(v, u') → u = u' := by
        intro u u' hu hu' hne hbet p p' hp hp'
        obtain ⟨r, hr, hru⟩ : ∃ r ∈ Icc (0 : ℝ) 1, u.2 = v.2 + r * (u'.2 - v.2) := by
          have hd : u'.2 - v.2 ≠ 0 := fun e => hne (Prod.ext hu (by
            rcases hbet with ⟨a, b⟩ | ⟨a, b⟩ <;> linarith))
          refine ⟨(u.2 - v.2) / (u'.2 - v.2), ?_, by field_simp; ring⟩
          rcases hbet with ⟨a, b⟩ | ⟨a, b⟩
          · have : 0 < u'.2 - v.2 := lt_of_le_of_ne (by linarith) hd.symm
            exact ⟨div_nonneg (by linarith) this.le, (div_le_one this).2 (by linarith)⟩
          · have : u'.2 - v.2 < 0 := lt_of_le_of_ne (by linarith) hd
            exact ⟨div_nonneg_of_nonpos (by linarith) this.le,
              (div_le_one_of_neg this).2 (by linarith)⟩
        have hmem : u ∈ convexHull ℝ (({v, u'} : Finset Space) : Set Space) := by
          have := (convex_convexHull ℝ (({v, u'} : Finset Space) : Set Space)).add_smul_sub_mem
            (subset_convexHull ℝ _ (show v ∈ _ by simp))
            (subset_convexHull ℝ _ (show u' ∈ _ by simp)) hr
          convert this using 1
          exact Prod.ext (by simp [hu, hu']) (by simp [hru])
        have := h.face_inter (s := {u}) (t := p.1)
          (by simpa using sub p u hp (by simp : u ∈ _)) (sub p' u' hp') ⟨by simp, hmem⟩
        obtain ⟨y, hy⟩ := convexHull_nonempty_iff.1 ⟨_, this⟩
        simp only [Finset.coe_insert, Finset.coe_singleton, mem_inter_iff, mem_singleton_iff,
          mem_insert_iff] at hy
        obtain ⟨rfl, h' | h'⟩ := hy
        · exact absurd h' hne
        · exact h'
      rcases hz.lt_or_gt with a | a <;> rcases hz'.lt_or_gt with b | b
      · rcases le_total w.2 w'.2 with c | c
        · exact (near hw1' hw1 hwne' (Or.inr ⟨c, b.le⟩) hw' hw).symm
        · exact near hw1 hw1' hwne (Or.inr ⟨c, a.le⟩) hw hw'
      · have := (hwg.symm.trans (hg ▸ hwg')).2 b
        linarith
      · have := (hwg.symm.trans (hg ▸ hwg')).1 a
        linarith
      · rcases le_total w.2 w'.2 with c | c
        · exact near hw1 hw1' hwne (Or.inl ⟨a.le, c⟩) hw hw'
        · exact (near hw1' hw1 hwne' (Or.inl ⟨b.le, c⟩) hw' hw).symm
    -- some binding ends at the point
    have hpos : S.Nonempty := by
      obtain ⟨t1, e1, k1, hk1⟩ := singleton_mem_thicknessFaces.1 h1
      obtain ⟨t2, e2, k2, hk2⟩ := singleton_mem_thicknessFaces.1 h2
      have hvP : v ∈ thicknessSet F 1 ∩ thicknessSet F 2 :=
        ⟨mem_iUnion₂.2 ⟨t1, e1, hk1 ▸ subset_convexHull ℝ _ (mem_range_self _)⟩,
          mem_iUnion₂.2 ⟨t2, e2, hk2 ▸ subset_convexHull ℝ _ (mem_range_self _)⟩⟩
      rw [h12] at hvP
      set D := (thicknessFaces F 1 ∩ thicknessFaces F 2).filter fun s => s.card = 2 with hD
      let C : Set Space := ⋃ s ∈ D, convexHull ℝ (s : Set Space)
      have hCc : IsClosed C := D.finite_toSet.isClosed_biUnion fun s _ =>
        (s.finite_toSet.isCompact_convexHull ℝ).isClosed
      let Z : Set ℝ := {z | (v.1, z) ∈ points F.vertex}
      have hZ : Z.Finite := (points F.vertex).finite_toSet.preimage fun a _ b _ e =>
        (Prod.mk.inj e).2
      have hsub : (fun z => (v.1, z)) '' (Ioo (0 : ℝ) 1 ∩ Zᶜ) ⊆ C := by
        rintro _ ⟨z, ⟨hz, hzZ⟩, rfl⟩
        have hm : (v.1, z) ∈ thicknessSet F 1 ∩ thicknessSet F 2 :=
          h12 ▸ ⟨hvP.1, Ioo_subset_Icc_self hz⟩
        rw [← iUnion_thicknessFaces, ← iUnion_thicknessFaces, thicknessFaces, thicknessFaces,
          h.iUnion_faces_inter] at hm
        obtain ⟨s, hs, hzs⟩ := mem_iUnion₂.1 hm
        obtain ⟨hs1, hs2⟩ := Finset.mem_inter.1 hs
        obtain ⟨hne, t, ht, hst⟩ := mem_trianglesFaces.1 hs1
        refine mem_iUnion₂.2 ⟨s, Finset.mem_filter.2 ⟨hs, ?_⟩, hzs⟩
        have hle : s ⊆ Finset.univ.image (F.vertex t) := fun y hy => by simpa using hst hy
        have hc3 : (Finset.univ.image (F.vertex t)).card = 3 := by
          rw [Finset.card_image_of_injective _ (F.vertex_injective t)]; rfl
        have hle3 := (Finset.card_le_card hle).trans_eq hc3
        have hne1 : s.card ≠ 1 := fun e => by
          obtain ⟨y, rfl⟩ := Finset.card_eq_one.1 e
          have hy : (v.1, z) = y := by simpa using hzs
          obtain ⟨k, hk⟩ := hst (Finset.mem_singleton_self y)
          exact hzZ (show (v.1, z) ∈ points F.vertex from
            Finset.mem_image.2 ⟨(t, k), Finset.mem_univ _, hk.trans hy.symm⟩)
        have hne3 : s.card ≠ 3 := fun e => by
          obtain rfl := Finset.eq_of_subset_of_card_le hle (by omega)
          have a := (Finset.mem_filter.1 ht).2
          have b := (triangle_mem_thicknessFaces h t).1 hs2
          omega
        have := hne.card_pos
        omega
      have hvC : v ∈ C := by
        have hcl : v.2 ∈ closure (Ioo (0 : ℝ) 1 ∩ Zᶜ) := by
          refine closure_minimal ((hZ.countable.dense_compl ℝ).open_subset_closure_inter isOpen_Ioo)
            isClosed_closure ?_
          rw [closure_Ioo (zero_ne_one' ℝ)]
          exact hvP.2
        refine hCc.closure_subset_iff.2 hsub ?_
        exact (continuous_const.prodMk continuous_id).continuousWithinAt.mem_closure_image hcl
      obtain ⟨s, hs, hvs⟩ := mem_iUnion₂.1 hvC
      obtain ⟨hs12, hcard⟩ := Finset.mem_filter.1 hs
      obtain ⟨hs1, hs2⟩ := Finset.mem_inter.1 hs12
      obtain ⟨-, t, ht, hst⟩ := mem_trianglesFaces.1 hs1
      obtain ⟨⟨a, b⟩, hab, rfl⟩ : ∃ p : Space × Space, p.1 ≠ p.2 ∧ s = {p.1, p.2} := by
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hcard
        exact ⟨(a, b), hab, rfl⟩
      obtain ⟨i, hi⟩ := hst (Finset.mem_insert_self a _)
      obtain ⟨j, hj⟩ := hst (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
      obtain ⟨q, hq⟩ : ∃ q, edge F.vertex q = s(a, b) := by
        have hij : i ≠ j := fun e => hab (by rw [← hi, ← hj, e])
        rcases (show j = i + 1 ∨ i = j + 1 by revert hij; fin_cases i <;> fin_cases j <;> decide)
          with rfl | rfl
        · exact ⟨(t, i), congrArg₂ (fun a b => s(a, b)) hi hj⟩
        · exact ⟨(t, j), (congrArg₂ (fun a b => s(a, b)) hj hi).trans Sym2.eq_swap⟩
      have hvab : v ∈ edge F.vertex q := by
        have := h.face_inter (s := {v}) (u := {a, b}) (t := t₀)
          (by simp only [Finset.coe_singleton, Set.singleton_subset_iff]
              exact ⟨k₀, hv₀⟩) hst ⟨by simp, hvs⟩
        obtain ⟨y, hy⟩ := convexHull_nonempty_iff.1 ⟨_, this⟩
        simp only [Finset.coe_insert, Finset.coe_singleton, mem_inter_iff, mem_singleton_iff,
          mem_insert_iff] at hy
        obtain ⟨rfl, hy⟩ := hy
        rw [hq]
        simpa using hy
      rw [← Sym2.toFinset_mk_eq, ← hq] at hs1 hs2
      have hb : IsBinding F.vertex q := by
        by_contra hb
        obtain ⟨q1, m1, f1⟩ := (edge_mem_thicknessFaces q).1 hs1
        obtain ⟨q2, m2, f2⟩ := (edge_mem_thicknessFaces q).1 hs2
        have g1 := thickness_eq_of_not_binding h hb m1
        have g2 := thickness_eq_of_not_binding h hb m2
        omega
      obtain ⟨q', hq', hqt, -⟩ := binding_two hθ hb
      exact ⟨q', Finset.mem_filter.2 ⟨Finset.mem_univ _,
        by rwa [(Finset.mem_filter.1 hq').2], hqt⟩⟩
    obtain ⟨t2, e2, hk2⟩ := singleton_mem_thicknessFaces.1 h2
    rw [hvw, Finset.sum_congr rfl hprod, Finset.sum_const, nsmul_one, if_pos h1, if_pos h2,
      if_pos ⟨h1, h2⟩,
      topWeight_eq_of_le N (m := 2) (fun t _ => by rcases hθ t with h | h <;> omega)
        ⟨t2, Finset.mem_filter.2 ⟨Finset.mem_univ _, hk2⟩, e2⟩]
    have hc := hpos.card_pos
    rcases (show S.card = 1 ∨ S.card = 2 by omega) with e | e <;> rw [e] <;> norm_num <;> ring
  · have hempty : S = ∅ := Finset.eq_empty_of_forall_notMem fun q hq => hin (hboth q hq)
    have hiff : ∀ m, {v} ∈ thicknessFaces F m ↔ ∃ t ∈ A, F.thickness (F.facet t) = m := fun m =>
      singleton_mem_thicknessFaces.trans
        ⟨fun ⟨t, e, hk⟩ => ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩, e⟩,
          fun ⟨t, ht, e⟩ => ⟨t, e, (Finset.mem_filter.1 ht).2⟩⟩
    have hall : ∀ t ∈ A, F.thickness (F.facet t) = F.thickness (F.facet t₀) := fun t ht => by
      have h₀ : t₀ ∈ A := Finset.mem_filter.2 ⟨Finset.mem_univ _, k₀, hv₀⟩
      rcases hθ t with a | a <;> rcases hθ t₀ with b | b
      · omega
      · exact absurd ⟨(hiff 1).2 ⟨_, ht, a⟩, (hiff 2).2 ⟨_, h₀, b⟩⟩ hin
      · exact absurd ⟨(hiff 1).2 ⟨_, h₀, b⟩, (hiff 2).2 ⟨_, ht, a⟩⟩ hin
      · omega
    have hiff' : ∀ m, {v} ∈ thicknessFaces F m ↔ F.thickness (F.facet t₀) = m := fun m =>
      (hiff m).trans ⟨fun ⟨t, ht, e⟩ => (hall t ht).symm.trans e,
        fun e => ⟨t₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, k₀, hv₀⟩, e⟩⟩
    rw [hvw, hempty, Finset.sum_empty, Int.zero_ediv,
      topWeight_eq_of_le N (m := F.thickness (F.facet t₀)) (fun t ht => (hall t ht).le)
        ⟨t₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, k₀, hv₀⟩, rfl⟩]
    simp only [hiff']
    rcases hθ t₀ with e | e <;> simp [e]

omit hθ in
/-- The points of finitely many upright segments have their number as Euler characteristic. -/
theorem hasFiniteEuler_upright (P : Finset (ℝ × ℝ)) :
    HasFiniteEuler ↥((P : Set (ℝ × ℝ)) ×ˢ Icc (0 : ℝ) 1) P.card := by
  have : ContractibleSpace (Icc (0 : ℝ) 1) :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace (nonempty_Icc.2 zero_le_one)
  obtain ⟨h1, h2⟩ := (isHomologyFinite_of_contractibleSpace (X := Icc (0 : ℝ) 1)).fin_prod P.card
  have h : HasFiniteEuler (Fin P.card × Icc (0 : ℝ) 1) P.card :=
    ⟨_, h1, by rw [h2, BordismB.eulerCharacteristic_eq_one_of_contractibleSpace]; simp⟩
  exact h.of_homeomorph ((Homeomorph.Set.prod _ _).trans
    ((P.equivFin.symm.toHomeomorphOfDiscrete.symm).prodCongr (Homeomorph.refl _)))

/-- **The degree of a foam with thicknesses one and two** whose two parts meet in upright
segments over `P`. -/
theorem degree_eq_of_two (h : IsSpatial F.vertex) (N : ℕ) {P : Finset (ℝ × ℝ)}
    (h12 : thicknessSet F 1 ∩ thicknessSet F 2 = (P : Set (ℝ × ℝ)) ×ˢ Icc (0 : ℝ) 1) {a b : ℤ}
    (f₁ : HasFiniteEuler ↥(thicknessSet F 1) a) (f₂ : HasFiniteEuler ↥(thicknessSet F 2) b) :
    F.degree N = -(((N : ℤ) - 1) * a + 2 * ((N : ℤ) - 2) * b - ((N : ℤ) - 2) * P.card) := by
  classical
  set F₁ := thicknessFaces F 1
  set F₂ := thicknessFaces F 2
  have ha : a = ∑ s ∈ F₁, (-1 : ℤ) ^ (s.card + 1) :=
    f₁.eq.symm.trans (hasFiniteEuler_thicknessSet h).eq
  have hb : b = ∑ s ∈ F₂, (-1 : ℤ) ^ (s.card + 1) :=
    f₂.eq.symm.trans (hasFiniteEuler_thicknessSet h).eq
  have htri : trianglesFaces F.vertex Finset.univ = F₁ ∪ F₂ := by
    ext s
    simp only [F₁, F₂, thicknessFaces, Finset.mem_union, mem_trianglesFaces, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨fun ⟨hne, t, ht⟩ => (hθ t).imp (fun e => ⟨hne, t, e, ht⟩) fun e => ⟨hne, t, e, ht⟩,
      fun h => h.elim (fun ⟨hne, t, _, ht⟩ => ⟨hne, t, ht⟩) fun ⟨hne, t, _, ht⟩ => ⟨hne, t, ht⟩⟩
  have hc : (P.card : ℤ) = ∑ s ∈ F₁ ∩ F₂, (-1 : ℤ) ^ (s.card + 1) := by
    have e : ⋃ s ∈ F₁ ∩ F₂, convexHull ℝ (s : Set Space) = (P : Set (ℝ × ℝ)) ×ˢ Icc (0 : ℝ) 1 := by
      rw [← h12, ← iUnion_thicknessFaces, ← iUnion_thicknessFaces]
      exact h.iUnion_faces_inter.symm
    have key := h.hasFiniteEuler_faces (A := F₁ ∩ F₂) fun s hs => by
      obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hs
      obtain ⟨hne, t, ht, hst⟩ := mem_trianglesFaces.1 h1
      obtain ⟨-, t', ht', hst'⟩ := mem_trianglesFaces.1 h2
      exact ⟨hne, fun u hu hu' => Finset.mem_inter.2
        ⟨mem_trianglesFaces.2 ⟨hu', t, ht, (Finset.coe_subset.2 hu).trans hst⟩,
          mem_trianglesFaces.2 ⟨hu', t', ht', (Finset.coe_subset.2 hu).trans hst'⟩⟩, t, hst⟩
    exact (hasFiniteEuler_upright P).eq.symm.trans
      ((key.of_homeomorph (Homeomorph.setCongr e.symm)).eq)
  let w : Finset Space → ℤ := fun s =>
    (if s ∈ F₁ then (N : ℤ) - 1 else 0) + (if s ∈ F₂ then 2 * ((N : ℤ) - 2) else 0) -
      if s ∈ F₁ ∧ s ∈ F₂ then (N : ℤ) - 2 else 0
  have htot : ∑ s ∈ F₁ ∪ F₂, (-1 : ℤ) ^ (s.card + 1) * w s =
      ((N : ℤ) - 1) * a + 2 * ((N : ℤ) - 2) * b - ((N : ℤ) - 2) * P.card := by
    simp only [w]
    generalize (N : ℤ) - 1 = α, 2 * ((N : ℤ) - 2) = β, (N : ℤ) - 2 = γ
    simp only [mul_sub, mul_add, mul_ite, mul_zero, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.mem_inter]
    rw [Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.sum_ite_mem,
      Finset.inter_eq_right.2 Finset.subset_union_left,
      Finset.inter_eq_right.2 Finset.subset_union_right,
      Finset.inter_eq_right.2 (Finset.inter_subset_left.trans Finset.subset_union_left),
      ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← ha, ← hb, ← hc]
    ring
  rw [← htot, ← htri]
  refine degree_eq_neg_sum h N (fun v hv => vertexWeight_eq hθ h N h12 v hv)
    (fun s => edgeWeight_eq hθ h N s) fun t => ?_
  rw [topWeight_eq_of_le N (m := F.thickness (F.facet t)) (by simp) (by simp)]
  simp only [w, F₁, F₂, triangle_mem_thicknessFaces h]
  rcases hθ t with e | e <;> simp [e]

end Two

end FloerLinks.Trace
