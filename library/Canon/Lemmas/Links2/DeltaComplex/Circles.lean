/-
Circles as Δ-complexes.
-/
import Canon.AlgebraicTopology.DeltaComplex.Basic
import Canon.Lemmas.Triangulation.Realization
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Circles made of one and of two arcs

Two Δ-complexes that are no simplicial complexes: the circle with one vertex and one edge, and the
circle with two vertices and two edges. The second one is modelled on the boundary of a square,
which is triangulated by four edges.

## Main definitions

* `Published2.DeltaComplex.loop`: the circle with one vertex and one edge.
* `Published2.DeltaComplex.twoArcs`: the circle with two vertices and two edges.
* `Published2.DeltaComplex.square`: the triangulation of this circle with four edges.
* `Published2.DeltaComplex.stretchedSquare`: the same with points of the edges moved.
-/

open Topology Set

namespace Published2.DeltaComplex

/-- For finitely many simplices that cover a Hausdorff space the topology is the right one. -/
theorem isOpen_iff_of_finite {X : Type*} [TopologicalSpace X] [T2Space X] {S : ℕ → Type*}
    [Finite (Σ n, S n)]
    (σ : ∀ n, S n → C(stdSimplex ℝ (Fin (n + 1)), X)) (hσ : ∀ x, ∃ n a t, σ n a t = x) (A : Set X) :
    IsOpen A ↔ ∀ n a, IsOpen (σ n a ⁻¹' A) := by
  refine ⟨fun h n a => h.preimage (σ n a).continuous, fun h => ?_⟩
  have : Aᶜ = ⋃ p : Σ n, S n, σ p.1 p.2 '' (σ p.1 p.2 ⁻¹' A)ᶜ := by
    ext x
    constructor
    · intro hx
      obtain ⟨n, a, t, rfl⟩ := hσ x
      exact mem_iUnion.2 ⟨⟨n, a⟩, t, hx, rfl⟩
    · intro hx
      obtain ⟨p, t, ht, rfl⟩ := mem_iUnion.1 hx
      exact ht
  rw [← isClosed_compl_iff, this]
  exact isClosed_iUnion_of_finite fun p =>
    ((h p.1 p.2).isClosed_compl.isCompact.image (σ p.1 p.2).continuous).isClosed

/-! ### The circle made of one arc -/

/-- The simplices of a circle with `m` arcs. -/
def ArcSimplex (m : ℕ) : ℕ → Type
  | 0 => Fin m
  | 1 => Fin m
  | _ + 2 => Empty

/-- There are finitely many of them. -/
instance (m : ℕ) : Finite (Σ n, ArcSimplex m n) := by
  refine Finite.of_surjective (α := Fin m ⊕ Fin m)
    (Sum.elim (fun a => ⟨0, a⟩) fun a => ⟨1, a⟩) fun p => ?_
  match p with
  | ⟨0, a⟩ => exact ⟨Sum.inl a, rfl⟩
  | ⟨1, a⟩ => exact ⟨Sum.inr a, rfl⟩
  | ⟨_ + 2, a⟩ => exact a.elim

/-- The simplices of the circle with one vertex, at `0`, and one edge that runs once around. -/
noncomputable def loopMap : ∀ n, ArcSimplex 1 n → C(stdSimplex ℝ (Fin (n + 1)), AddCircle (1 : ℝ))
  | 0, _ => ContinuousMap.const _ 0
  | 1, _ => ⟨fun t => ((t 1 : ℝ) : AddCircle (1 : ℝ)), (AddCircle.continuous_mk' 1).comp
      ((continuous_apply 1).comp continuous_subtype_val)⟩
  | _ + 2, a => a.elim

/-- A point of the standard segment with a given second coordinate. -/
theorem exists_segment {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    ∃ t : stdSimplex ℝ (Fin 2), t 0 = 1 - r ∧ t 1 = r :=
  ⟨⟨![1 - r, r], by simp [Fin.forall_fin_two, h0, h1], by simp⟩, rfl, rfl⟩

/-- The coordinates of a point of the standard segment have sum one. -/
theorem segment_add (t : stdSimplex ℝ (Fin 2)) : t 0 + t 1 = 1 :=
  (Fin.sum_univ_two _).symm.trans t.2.2

/-- The standard simplex of dimension zero is a point. -/
theorem eq_of_point (t t' : stdSimplex ℝ (Fin 1)) : t = t' := by
  have h : ∀ u : stdSimplex ℝ (Fin 1), u 0 = 1 := fun u => (Fin.sum_univ_one _).symm.trans u.2.2
  refine Subtype.ext (funext fun i => ?_)
  rw [Subsingleton.elim i 0]
  exact (h t).trans (h t').symm

/-- The circle with one vertex and one edge is a Δ-complex. -/
noncomputable def loop : DeltaComplexStructure (AddCircle (1 : ℝ)) where
  simplex := ArcSimplex 1
  charMap := loopMap
  injOn_charMap
    | 0, _ => fun t _ t' _ _ => eq_of_point t t'
    | 1, _ => fun t ht t' ht' h => by
      have e : t 1 = t' 1 := by
        refine (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := 1) (a := 0) ?_ ?_).1 h
        · exact ⟨(ht 1).le, by linarith [segment_add t, ht 0]⟩
        · exact ⟨(ht' 1).le, by linarith [segment_add t', ht' 0]⟩
      refine Subtype.ext (funext fun i => ?_)
      fin_cases i
      · change t 0 = t' 0
        linarith [segment_add t, segment_add t']
      · exact e
    | _ + 2, a => a.elim
  existsUnique_mem x := by
    obtain ⟨r, hr, rfl⟩ : x ∈ (fun r : ℝ => (r : AddCircle (1 : ℝ))) '' Ico 0 (0 + 1) := by
      rw [AddCircle.coe_image_Ico_eq]
      trivial
    have hedge : ∀ t : stdSimplex ℝ (Fin 2), (∀ i, 0 < t i) →
        ((t 1 : ℝ) : AddCircle (1 : ℝ)) = (r : ℝ) → t 1 = r := fun t ht h =>
      (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := 1) (a := 0)
        ⟨(ht 1).le, by linarith [segment_add t, ht 0]⟩ hr).1 h
    rcases hr.1.eq_or_lt with h0 | h0
    · refine ⟨⟨0, (0 : Fin 1)⟩, ⟨stdSimplex.vertex 0, fun i => ?_, ?_⟩, ?_⟩
      · rw [Subsingleton.elim (α := Fin 1) i 0]
        exact zero_lt_one
      · change (0 : AddCircle (1 : ℝ)) = (r : ℝ)
        rw [← h0]
        rfl
      · rintro ⟨_ | _ | n, a⟩ ⟨t, ht, h⟩
        · exact congrArg (Sigma.mk 0) (Subsingleton.elim (α := Fin 1) a 0)
        · exact absurd ((hedge t ht h).trans h0.symm) (ht 1).ne'
        · exact a.elim
    · obtain ⟨t, ht0, ht1⟩ := exists_segment hr.1 (by linarith [hr.2])
      refine ⟨⟨1, (0 : Fin 1)⟩, ⟨t, fun i => ?_, congrArg _ ht1⟩, ?_⟩
      · fin_cases i
        · exact lt_of_lt_of_eq (by linarith [hr.2]) ht0.symm
        · exact lt_of_lt_of_eq h0 ht1.symm
      · rintro ⟨_ | _ | n, a⟩ ⟨t, ht, h⟩
        · exact absurd ((AddCircle.coe_eq_coe_iff_of_mem_Ico (p := 1) (a := 0) (by simp) hr).1 h)
            h0.ne
        · exact congrArg (Sigma.mk 1) (Subsingleton.elim (α := Fin 1) a 0)
        · exact a.elim
  face_eq
    | 0, _, i => by
      refine ⟨(0 : Fin 1), fun t => ?_⟩
      rw [eq_of_point t (stdSimplex.vertex 0), stdSimplex.map_vertex]
      change (((stdSimplex.vertex (i.succAbove 0) : stdSimplex ℝ (Fin 2)) 1 : ℝ) :
        AddCircle (1 : ℝ)) = 0
      fin_cases i
      · exact AddCircle.coe_period 1
      · change ((0 : ℝ) : AddCircle (1 : ℝ)) = 0
        rfl
    | _ + 1, a, _ => a.elim
  isOpen_iff := by
    refine isOpen_iff_of_finite loopMap fun x => ?_
    obtain ⟨r, hr, rfl⟩ : x ∈ (fun r : ℝ => (r : AddCircle (1 : ℝ))) '' Ico 0 (0 + 1) := by
      rw [AddCircle.coe_image_Ico_eq]
      trivial
    obtain ⟨t, -, ht⟩ := exists_segment hr.1 (by linarith [hr.2])
    exact ⟨1, (0 : Fin 1), t, congrArg _ ht⟩

/-! ### The circle made of two arcs -/

/-- The simplices of a square in which the corners `2` and `3` are joined to `0` and `1`. -/
def squareFaces : Set (Finset (Fin 4)) :=
  {s | s.Nonempty ∧ (0 ∉ s ∨ 1 ∉ s) ∧ (2 ∉ s ∨ 3 ∉ s)}

/-- The sides of the square, a circle. -/
abbrev Square : Type := ↥(⋃ s ∈ squareFaces, AbstractSimplicialComplex.closedFace s)

/-- On the sides of the square one coordinate of each pair of opposite corners is zero. -/
theorem mem_square {x : Fin 4 → ℝ} :
    x ∈ ⋃ s ∈ squareFaces, AbstractSimplicialComplex.closedFace s ↔
      x ∈ stdSimplex ℝ (Fin 4) ∧ (x 0 = 0 ∨ x 1 = 0) ∧ (x 2 = 0 ∨ x 3 = 0) := by
  simp only [mem_iUnion, exists_prop]
  constructor
  · rintro ⟨s, hs, hx, h0⟩
    exact ⟨hx, hs.2.1.imp (h0 0) (h0 1), hs.2.2.imp (h0 2) (h0 3)⟩
  · classical
    rintro ⟨hx, h01, h23⟩
    refine ⟨Finset.univ.filter fun i => x i ≠ 0, ⟨?_, by simpa using h01, by simpa using h23⟩, hx,
      by simp⟩
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    refine zero_ne_one (α := ℝ) (Eq.trans ?_ hx.2)
    exact (Finset.sum_eq_zero fun i _ => not_not.1 (h (Finset.mem_univ i))).symm

/-- The triangulation of the square with four vertices and four edges. -/
def square : TriangulationB Square where
  numVertices := 4
  faces := squareFaces
  nonempty_of_mem s hs := hs.1
  down_closed s hs t hts ht := ⟨ht, hs.2.1.imp (mt (@hts _)) (mt (@hts _)),
    hs.2.2.imp (mt (@hts _)) (mt (@hts _))⟩
  singleton_mem v := ⟨Finset.singleton_nonempty v, by fin_cases v <;> simp, by fin_cases v <;> simp⟩
  toHomeomorph := Homeomorph.refl _

/-- The coordinates of a point of the arc from `0` to `1` through the corner `a + 2`. -/
noncomputable def arcFun (a : Fin 2) (t : stdSimplex ℝ (Fin 2)) : Fin 4 → ℝ :=
  ![max 0 (t 0 - t 1), max 0 (t 1 - t 0), if a = 0 then 2 * min (t 0) (t 1) else 0,
    if a = 1 then 2 * min (t 0) (t 1) else 0]

/-- The arcs lie on the sides of the square. -/
theorem arcFun_mem (a : Fin 2) (t : stdSimplex ℝ (Fin 2)) :
    arcFun a t ∈ ⋃ s ∈ squareFaces, AbstractSimplicialComplex.closedFace s := by
  have h0 : 0 ≤ t 0 := t.2.1 0
  have h1 : 0 ≤ t 1 := t.2.1 1
  have h := segment_add t
  refine mem_square.2 ⟨⟨fun i => ?_, ?_⟩, ?_, ?_⟩
  · fin_cases i
    · exact le_max_left _ _
    · exact le_max_left _ _
    · change 0 ≤ if a = 0 then 2 * min (t 0) (t 1) else 0
      split_ifs <;> positivity
    · change 0 ≤ if a = 1 then 2 * min (t 0) (t 1) else 0
      split_ifs <;> positivity
  · rw [Fin.sum_univ_four]
    change max 0 (t 0 - t 1) + max 0 (t 1 - t 0) + (if a = 0 then 2 * min (t 0) (t 1) else 0) +
      (if a = 1 then 2 * min (t 0) (t 1) else 0) = 1
    rcases le_total (t 0) (t 1) with hl | hl <;> fin_cases a <;>
      simp [hl, sub_nonneg.2 hl, sub_nonpos.2 hl] <;> linarith
  · change max 0 (t 0 - t 1) = 0 ∨ max 0 (t 1 - t 0) = 0
    rcases le_total (t 0) (t 1) with hl | hl
    · exact Or.inl (max_eq_left (sub_nonpos.2 hl))
    · exact Or.inr (max_eq_left (sub_nonpos.2 hl))
  · change (if a = 0 then 2 * min (t 0) (t 1) else 0) = 0 ∨
      (if a = 1 then 2 * min (t 0) (t 1) else 0) = 0
    fin_cases a <;> simp

/-- The arcs are continuous. -/
theorem continuous_arcFun (a : Fin 2) : Continuous (arcFun a) := by
  have h0 : Continuous fun t : stdSimplex ℝ (Fin 2) => t 0 :=
    (continuous_apply 0).comp continuous_subtype_val
  have h1 : Continuous fun t : stdSimplex ℝ (Fin 2) => t 1 :=
    (continuous_apply 1).comp continuous_subtype_val
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_const.max (h0.sub h1)
  · exact continuous_const.max (h1.sub h0)
  · change Continuous fun t : stdSimplex ℝ (Fin 2) => if a = 0 then 2 * min (t 0) (t 1) else 0
    split_ifs
    exacts [continuous_const.mul (h0.min h1), continuous_const]
  · change Continuous fun t : stdSimplex ℝ (Fin 2) => if a = 1 then 2 * min (t 0) (t 1) else 0
    split_ifs
    exacts [continuous_const.mul (h0.min h1), continuous_const]

/-- An arc is embedded. -/
theorem arcFun_injective (a : Fin 2) : Function.Injective (arcFun a) := by
  intro t t' h
  have h0 : max 0 (t 0 - t 1) = max 0 (t' 0 - t' 1) := congrFun h 0
  have h1 : max 0 (t 1 - t 0) = max 0 (t' 1 - t' 0) := congrFun h 1
  have hs := segment_add t
  have hs' := segment_add t'
  have key : t 0 = t' 0 := by
    rcases le_total (t 0) (t 1) with hl | hl <;> rcases le_total (t' 0) (t' 1) with hl' | hl' <;>
      simp only [max_eq_left, max_eq_right, sub_nonneg.2, sub_nonpos.2, hl, hl'] at h0 h1 <;>
      linarith
  refine Subtype.ext (funext fun i => ?_)
  fin_cases i
  · exact key
  · change t 1 = t' 1
    linarith

/-- Every point of the square that is not on the side `a` of the corners lies on an arc. -/
theorem exists_arcFun {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) (h01 : x 0 = 0 ∨ x 1 = 0)
    {a : Fin 2} (ha : (if a = 0 then x 3 else x 2) = 0) :
    ∃ t, arcFun a t = x ∧ (0 < x 2 + x 3 → ∀ i, 0 < t i) := by
  have hsum := hx.2
  rw [Fin.sum_univ_four] at hsum
  have h0 := hx.1
  refine ⟨⟨![x 0 + (x 2 + x 3) / 2, x 1 + (x 2 + x 3) / 2], fun i => ?_, ?_⟩, ?_, fun h i => ?_⟩
  · fin_cases i
    · exact add_nonneg (h0 0) (div_nonneg (add_nonneg (h0 2) (h0 3)) zero_le_two)
    · exact add_nonneg (h0 1) (div_nonneg (add_nonneg (h0 2) (h0 3)) zero_le_two)
  · rw [Fin.sum_univ_two]
    change x 0 + (x 2 + x 3) / 2 + (x 1 + (x 2 + x 3) / 2) = 1
    linarith
  · have e1 : max 0 (x 0 + (x 2 + x 3) / 2 - (x 1 + (x 2 + x 3) / 2)) = x 0 := by
      rcases h01 with h | h
      · rw [h, max_eq_left]; linarith [h0 1]
      · rw [h, max_eq_right] <;> linarith [h0 0]
    have e2 : max 0 (x 1 + (x 2 + x 3) / 2 - (x 0 + (x 2 + x 3) / 2)) = x 1 := by
      rcases h01 with h | h
      · rw [h, max_eq_right] <;> linarith [h0 1]
      · rw [h, max_eq_left]; linarith [h0 0]
    have e3 : 2 * min (x 0 + (x 2 + x 3) / 2) (x 1 + (x 2 + x 3) / 2) = x 2 + x 3 := by
      rcases h01 with h | h
      · rw [h, min_eq_left] <;> linarith [h0 1]
      · rw [h, min_eq_right] <;> linarith [h0 0]
    funext i
    fin_cases i
    · exact e1
    · exact e2
    · refine (if_congr Iff.rfl e3 rfl).trans ?_
      fin_cases a
      · have : x 3 = 0 := ha
        simp [this]
      · have : x 2 = 0 := ha
        simp [this]
    · refine (if_congr Iff.rfl e3 rfl).trans ?_
      fin_cases a
      · have : x 3 = 0 := ha
        simp [this]
      · have : x 2 = 0 := ha
        simp [this]
  · fin_cases i
    · exact add_pos_of_nonneg_of_pos (h0 0) (half_pos h)
    · exact add_pos_of_nonneg_of_pos (h0 1) (half_pos h)

/-- Both arcs have the corners `0` and `1` as ends. -/
theorem arcFun_vertex (a j : Fin 2) :
    arcFun a (stdSimplex.vertex j) = Pi.single (j.castLE (by simp)) 1 := by
  funext i
  fin_cases a <;> fin_cases j <;> fin_cases i <;> simp [arcFun]

/-- The simplices of the circle with the vertices `0` and `1` and two edges from `0` to `1`. -/
noncomputable def twoArcsMap : ∀ n, ArcSimplex 2 n → C(stdSimplex ℝ (Fin (n + 1)), Square)
  | 0, a => ContinuousMap.const _ ⟨arcFun 0 (stdSimplex.vertex a), arcFun_mem _ _⟩
  | 1, a => ⟨fun t => ⟨arcFun a t, arcFun_mem a t⟩, (continuous_arcFun a).subtype_mk _⟩
  | _ + 2, a => a.elim

/-- The circle with two vertices and two edges, which have the same ends, is a Δ-complex. -/
noncomputable def twoArcs : DeltaComplexStructure Square where
  simplex := ArcSimplex 2
  charMap := twoArcsMap
  injOn_charMap
    | 0, _ => fun t _ t' _ _ => eq_of_point t t'
    | 1, a => fun _ _ _ _ h => arcFun_injective a (congrArg Subtype.val h)
    | _ + 2, a => a.elim
  existsUnique_mem := by
    rintro ⟨x, hx'⟩
    obtain ⟨hx, h01, h23⟩ := mem_square.1 hx'
    have hsum := hx.2
    rw [Fin.sum_univ_four] at hsum
    have harc : ∀ (b : Fin 2) (t : stdSimplex ℝ (Fin 2)), (∀ i, 0 < t i) → arcFun b t = x →
        0 < (if b = 0 then x 2 else x 3) := fun b t ht h => by
      have : 0 < 2 * min (t 0) (t 1) := by
        have := lt_min (ht 0) (ht 1)
        positivity
      subst h
      fin_cases b <;> simpa [arcFun] using this
    rcases (add_nonneg (hx.1 2) (hx.1 3)).eq_or_lt with h | h
    · have h2 : x 2 = 0 := by linarith [hx.1 2, hx.1 3]
      have h3 : x 3 = 0 := by linarith [hx.1 2, hx.1 3]
      obtain ⟨a, ha⟩ : ∃ a : Fin 2, arcFun 0 (stdSimplex.vertex a) = x := by
        rcases h01 with h0 | h1
        · refine ⟨1, (arcFun_vertex 0 1).trans (funext fun i => ?_)⟩
          have h1 : x 1 = 1 := by linarith
          fin_cases i <;> simp [h0, h1, h2, h3]
        · refine ⟨0, (arcFun_vertex 0 0).trans (funext fun i => ?_)⟩
          have h0 : x 0 = 1 := by linarith
          fin_cases i <;> simp [h0, h1, h2, h3]
      refine ⟨⟨0, a⟩, ⟨stdSimplex.vertex 0, fun i => ?_, Subtype.ext ha⟩, ?_⟩
      · rw [Subsingleton.elim (α := Fin 1) i 0]
        exact zero_lt_one
      · rintro ⟨_ | _ | n, b⟩ ⟨t, ht, h'⟩
        · refine congrArg (Sigma.mk 0) (stdSimplex.vertex_injective (S := ℝ) (X := Fin 2)
            (arcFun_injective 0 ((congrArg Subtype.val h').trans ha.symm)))
        · have := harc b t ht (congrArg Subtype.val h')
          rw [h2, h3, ite_self] at this
          exact absurd this (lt_irrefl 0)
        · exact b.elim
    · obtain ⟨a, ha⟩ : ∃ a : Fin 2, (if a = 0 then x 3 else x 2) = 0 :=
        h23.elim (fun h => ⟨1, h⟩) fun h => ⟨0, h⟩
      obtain ⟨t, ht, hpos⟩ := exists_arcFun hx h01 ha
      refine ⟨⟨1, a⟩, ⟨t, hpos h, Subtype.ext ht⟩, ?_⟩
      rintro ⟨_ | _ | n, b⟩ ⟨t', ht', h'⟩
      · have hb := congrArg Subtype.val h'
        have hoff : ∀ b : Fin 2, arcFun 0 (stdSimplex.vertex b) 2 +
            arcFun 0 (stdSimplex.vertex b) 3 = 0 := fun b => by
          rw [arcFun_vertex]
          fin_cases b <;> simp
        exact absurd ((congrArg (fun y : Fin 4 → ℝ => y 2 + y 3) hb).symm.trans (hoff b)) h.ne'
      · refine congrArg (Sigma.mk 1) (?_ : (b : Fin 2) = a)
        have hb := harc b t' ht' (congrArg Subtype.val h')
        by_contra hne
        rcases Fin.exists_fin_two.1 ⟨a, rfl⟩ with rfl | rfl <;>
          rcases Fin.exists_fin_two.1 ⟨b, rfl⟩ with rfl | rfl
        · exact hne rfl
        · exact hb.ne' ha
        · exact hb.ne' ha
        · exact hne rfl
      · exact b.elim
  face_eq
    | 0, a, i => by
      refine ⟨(i.succAbove 0 : Fin 2), fun t => ?_⟩
      rw [eq_of_point t (stdSimplex.vertex 0), stdSimplex.map_vertex]
      exact Subtype.ext ((arcFun_vertex a _).trans (arcFun_vertex 0 _).symm)
    | _ + 1, a, _ => a.elim
  isOpen_iff := by
    refine isOpen_iff_of_finite twoArcsMap fun x => ?_
    obtain ⟨hx, h01, h23⟩ := mem_square.1 x.2
    obtain ⟨a, ha⟩ : ∃ a : Fin 2, (if a = 0 then x.1 3 else x.1 2) = 0 :=
      h23.elim (fun h => ⟨1, h⟩) fun h => ⟨0, h⟩
    obtain ⟨t, ht, -⟩ := exists_arcFun hx h01 ha
    exact ⟨1, a, t, Subtype.ext ht⟩

/-! ### A triangulation with the right simplices that is not linear -/

/-- A map of the square that keeps its corners and its sides and moves the points of the sides. -/
def stretch (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![x 0 * (x 0 + x 1), x 1 * (x 0 + x 1), x 2 * (1 + (x 0 + x 1)), x 3 * (1 + (x 0 + x 1))]

/-- This map of the square as a homeomorphism. -/
noncomputable def stretchHomeomorph : Square ≃ₜ Square := by
  have hmem : ∀ x : Square,
      stretch x ∈ ⋃ s ∈ squareFaces, AbstractSimplicialComplex.closedFace s := by
    rintro ⟨x, hx'⟩
    obtain ⟨hx, h01, h23⟩ := mem_square.1 hx'
    have hsum := hx.2
    rw [Fin.sum_univ_four] at hsum
    refine mem_square.2 ⟨⟨fun i => ?_, ?_⟩, ?_, ?_⟩
    · have h0 := hx.1
      have ha := add_nonneg (h0 0) (h0 1)
      fin_cases i
      exacts [mul_nonneg (h0 0) ha, mul_nonneg (h0 1) ha, mul_nonneg (h0 2) (by linarith),
        mul_nonneg (h0 3) (by linarith)]
    · rw [Fin.sum_univ_four]
      change x 0 * (x 0 + x 1) + x 1 * (x 0 + x 1) + x 2 * (1 + (x 0 + x 1)) +
        x 3 * (1 + (x 0 + x 1)) = 1
      have : x 2 + x 3 = 1 - (x 0 + x 1) := by linarith
      linear_combination (1 + (x 0 + x 1)) * this
    · exact h01.imp (fun h => by simp [stretch, h]) fun h => by simp [stretch, h]
    · exact h23.imp (fun h => by simp [stretch, h]) fun h => by simp [stretch, h]
  have hcont : Continuous fun x : Square => (⟨stretch x, hmem x⟩ : Square) := by
    have hc : ∀ j, Continuous fun x : Square => x.1 j := fun j =>
      (continuous_apply j).comp continuous_subtype_val
    have ha := (hc 0).add (hc 1)
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    fin_cases i
    exacts [(hc 0).mul ha, (hc 1).mul ha, (hc 2).mul (continuous_const.add ha),
      (hc 3).mul (continuous_const.add ha)]
  have hbij : Function.Bijective fun x : Square => (⟨stretch x, hmem x⟩ : Square) := by
    constructor
    · rintro ⟨x, hx'⟩ ⟨y, hy'⟩ h
      obtain ⟨hx, -⟩ := mem_square.1 hx'
      obtain ⟨hy, -⟩ := mem_square.1 hy'
      have h := congrArg Subtype.val h
      have e0 : x 0 * (x 0 + x 1) = y 0 * (y 0 + y 1) := congrFun h 0
      have e1 : x 1 * (x 0 + x 1) = y 1 * (y 0 + y 1) := congrFun h 1
      have e2 : x 2 * (1 + (x 0 + x 1)) = y 2 * (1 + (y 0 + y 1)) := congrFun h 2
      have e3 : x 3 * (1 + (x 0 + x 1)) = y 3 * (1 + (y 0 + y 1)) := congrFun h 3
      have hx0 := add_nonneg (hx.1 0) (hx.1 1)
      have hy0 := add_nonneg (hy.1 0) (hy.1 1)
      have ha : x 0 + x 1 = y 0 + y 1 := by
        refine (sq_eq_sq₀ hx0 hy0).1 ?_
        linear_combination e0 + e1
      rw [← ha] at e0 e1 e2 e3
      refine Subtype.ext (funext fun i => ?_)
      have hne : 1 + (x 0 + x 1) ≠ 0 := by linarith
      have h01 : x 0 = y 0 ∧ x 1 = y 1 := by
        rcases hx0.eq_or_lt with h | h
        · constructor <;> linarith [hx.1 0, hx.1 1, hy.1 0, hy.1 1]
        · exact ⟨mul_right_cancel₀ h.ne' e0, mul_right_cancel₀ h.ne' e1⟩
      fin_cases i
      exacts [h01.1, h01.2, mul_right_cancel₀ hne e2, mul_right_cancel₀ hne e3]
    · rintro ⟨y, hy'⟩
      obtain ⟨hy, h01, h23⟩ := mem_square.1 hy'
      have hsum := hy.2
      rw [Fin.sum_univ_four] at hsum
      have h0 := hy.1
      set a := √(y 0 + y 1) with ha
      have ha0 : 0 ≤ a := Real.sqrt_nonneg _
      have hsq : a * a = y 0 + y 1 := Real.mul_self_sqrt (add_nonneg (h0 0) (h0 1))
      have hdiv : y 0 / a + y 1 / a = a := by
        rw [← add_div, ← hsq, mul_self_div_self]
      have hzero : a = 0 → y 0 = 0 ∧ y 1 = 0 := fun h => by
        rw [h, mul_zero] at hsq
        constructor <;> linarith [h0 0, h0 1]
      refine ⟨⟨![y 0 / a, y 1 / a, y 2 / (1 + a), y 3 / (1 + a)], mem_square.2 ⟨⟨fun i => ?_, ?_⟩,
        ?_, ?_⟩⟩, Subtype.ext (funext fun i => ?_)⟩
      · fin_cases i
        exacts [div_nonneg (h0 0) ha0, div_nonneg (h0 1) ha0, div_nonneg (h0 2) (by linarith),
          div_nonneg (h0 3) (by linarith)]
      · rw [Fin.sum_univ_four]
        change y 0 / a + y 1 / a + y 2 / (1 + a) + y 3 / (1 + a) = 1
        rw [hdiv]
        field_simp
        linear_combination hsum + hsq
      · exact h01.imp (fun h => by simp [h]) fun h => by simp [h]
      · exact h23.imp (fun h => by simp [h]) fun h => by simp [h]
      · fin_cases i
        · change y 0 / a * (y 0 / a + y 1 / a) = y 0
          rw [hdiv]
          exact div_mul_cancel_of_imp fun h => (hzero h).1
        · change y 1 / a * (y 0 / a + y 1 / a) = y 1
          rw [hdiv]
          exact div_mul_cancel_of_imp fun h => (hzero h).2
        · change y 2 / (1 + a) * (1 + (y 0 / a + y 1 / a)) = y 2
          rw [hdiv, div_mul_cancel₀ _ (by linarith)]
        · change y 3 / (1 + a) * (1 + (y 0 / a + y 1 / a)) = y 3
          rw [hdiv, div_mul_cancel₀ _ (by linarith)]
  have : CompactSpace Square := inferInstanceAs (CompactSpace square.complex.stdRealization)
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbij) hcont

/-- The square with points of its sides moved: it has the vertices and the edges of the barycentric
subdivision of the circle made of two arcs. -/
noncomputable def stretchedSquare : TriangulationB Square :=
  { square with toHomeomorph := stretchHomeomorph }

end Published2.DeltaComplex
