/-
The composite of two of Khovanov's foams.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.KhovanovBalance
import Canon.Lemmas.LinkPoly.FoamEvaluation.StackEmbedded
import Mathlib.Algebra.CharP.Invertible

/-!
# The composite of two of Khovanov's foams

A foam from `Γ₀` to `Γ₁` is squeezed into the lower half of the slab and a foam from `Γ₁` to `Γ₂`
into the upper half.  The two meet in the web `Γ₁`, along whose segments their boundaries run in
opposite directions, and a singular edge of the one that ends at a vertex of `Γ₁` is continued by
one of the other.

## Main definitions

* `KhovanovFoam.Foam.stack`: the composite of two foams.

## Main results

* `KhovanovFoam.Foam.isComplex_stack`, `KhovanovFoam.Foam.isBetween_stack`: it is a foam.
-/

namespace KhovanovFoam

open GlFoam GlFoam.Triangulation LinkPoly.FoamEvaluation

/-- A segment of a web is determined by its ends. -/
theorem Web.eq_of_ends (Γ : Web) {e e' : Fin Γ.numEdges}
    (h : s(Γ.tail e, Γ.head e) = s(Γ.tail e', Γ.head e')) : e = e' := by
  by_contra hne
  have hm := midpoint_mem_segment (𝕜 := ℝ) (Γ.tail e) (Γ.head e)
  have hm' : midpoint ℝ (Γ.tail e) (Γ.head e) ∈ segment ℝ (Γ.tail e') (Γ.head e') := by
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rwa [← h1, ← h2]
    · rwa [← h1, ← h2, segment_symm]
  rcases (Γ.meet e e' hne ⟨hm, hm'⟩).1 with h | h
  · exact Γ.tail_ne_head e ((midpoint_eq_left_iff ℝ).1 h)
  · exact Γ.tail_ne_head e ((midpoint_eq_right_iff ℝ).1 h)

/-- Parts of two segments of a web meet in what is common to their ends. -/
theorem Web.convexHull_inter (Γ : Web) {e e' : Fin Γ.numEdges} {S S' : Set (ℝ × ℝ)}
    (hS : S ⊆ {Γ.tail e, Γ.head e}) (hS' : S' ⊆ {Γ.tail e', Γ.head e'}) :
    convexHull ℝ S ∩ convexHull ℝ S' ⊆ convexHull ℝ (S ∩ S') := by
  rintro x ⟨hx, hx'⟩
  obtain ⟨h₁, h₂⟩ := FoamBetween.mem_of_mem_convexHull_ends hS hx
  obtain ⟨h₁', h₂'⟩ := FoamBetween.mem_of_mem_convexHull_ends hS' hx'
  by_cases he : e = e'
  · subst he
    by_cases hend : x = Γ.tail e ∨ x = Γ.head e
    · exact subset_convexHull ℝ _ ⟨h₂ hend, h₂' hend⟩
    · rcases Set.subset_pair_iff_eq.1 hS with rfl | rfl | rfl | rfl
      · simp at hx
      · exact absurd (Or.inl (by simpa using hx)) hend
      · exact absurd (Or.inr (by simpa using hx)) hend
      · rwa [Set.inter_eq_right.2 hS']
  · obtain ⟨k₁, k₂⟩ := Γ.meet e e' he ⟨h₁, h₁'⟩
    exact subset_convexHull ℝ _ ⟨h₂ k₁, h₂' k₂⟩

/-- The convex hull of finitely many points above a level meets the level in the convex hull of
those of them that are on it. -/
theorem mem_convexHull_of_le {ι : Type*} [Fintype ι] (p : ι → (ℝ × ℝ) × ℝ) (c : ℝ)
    (hge : ∀ i, c ≤ (p i).2) {x : (ℝ × ℝ) × ℝ} (hx : x ∈ convexHull ℝ (Set.range p))
    (hxc : x.2 = c) : x ∈ convexHull ℝ (p '' {i | (p i).2 = c}) := by
  let R : (ℝ × ℝ) × ℝ →ₗ[ℝ] (ℝ × ℝ) × ℝ := LinearMap.prodMap LinearMap.id (-LinearMap.id)
  have hR : ∀ v, R (R v) = v := fun v => Prod.ext rfl (neg_neg v.2)
  have h := Set.mem_image_of_mem R (mem_convexHull_level (fun i => R (p i)) (-c)
    (fun i => neg_le_neg (hge i)) (x := R x)
    (by rw [Set.range_comp' R, ← R.image_convexHull]; exact Set.mem_image_of_mem R hx)
    (congrArg Neg.neg hxc))
  rw [R.image_convexHull, hR] at h
  refine convexHull_mono ?_ h
  rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
  exact ⟨i, neg_injective hi, (hR _).symm⟩

namespace Foam

variable {Γ₀ Γ₁ Γ₂ : Web} (U : Foam Γ₀ Γ₁) (V : Foam Γ₁ Γ₂)

theorem height_tail (s : Fin U.numTriangles × Fin 3) : (tail U.vertex s).2 ∈ Set.Icc (0 : ℝ) 1 :=
  U.isBetween.mem_slab _ _

theorem height_head (s : Fin U.numTriangles × Fin 3) : (head U.vertex s).2 ∈ Set.Icc (0 : ℝ) 1 :=
  U.isBetween.mem_slab _ _

/-! ### The sides in the boundary planes -/

theorem exists_topSide (e : Fin Γ₁.numEdges) :
    ∃ s, tail U.vertex s = (Γ₁.tail e, 1) ∧ head U.vertex s = (Γ₁.head e, 1) :=
  (U.isBetween.top_side _ _).2 ⟨e, rfl, rfl⟩

/-- The side of a foam over a segment of its top web. -/
noncomputable def topSide (e : Fin Γ₁.numEdges) : Fin U.numTriangles × Fin 3 :=
  (U.exists_topSide e).choose

@[simp]
theorem tail_topSide (e : Fin Γ₁.numEdges) : tail U.vertex (U.topSide e) = (Γ₁.tail e, 1) :=
  (U.exists_topSide e).choose_spec.1

@[simp]
theorem head_topSide (e : Fin Γ₁.numEdges) : head U.vertex (U.topSide e) = (Γ₁.head e, 1) :=
  (U.exists_topSide e).choose_spec.2

theorem topSide_injective : Function.Injective U.topSide := fun e e' h => by
  have h₁ := U.tail_topSide e
  have h₂ := U.head_topSide e
  rw [h, tail_topSide] at h₁
  rw [h, head_topSide] at h₂
  exact Γ₁.eq_of_ends
    (congrArg₂ (fun a b => s(a, b)) (congrArg Prod.fst h₁) (congrArg Prod.fst h₂)).symm

theorem exists_eq_topSide {s : Fin U.numTriangles × Fin 3} (ht : (tail U.vertex s).2 = 1)
    (hh : (head U.vertex s).2 = 1) : ∃ e, s = U.topSide e := by
  obtain ⟨e, h₁, h₂⟩ := (U.isBetween.top_side (tail U.vertex s).1 (head U.vertex s).1).1
    ⟨s, Prod.ext rfl ht, Prod.ext rfl hh⟩
  refine ⟨e, eq_of_isBoundary ((U.isBetween.isBoundary_iff _).2 (Or.inr (by simp))) ?_⟩
  rw [edge, edge, tail_topSide, head_topSide, h₁, h₂]
  exact congrArg₂ (fun a b => s(a, b)) (Prod.ext rfl ht) (Prod.ext rfl hh)

theorem exists_bottomSide (e : Fin Γ₁.numEdges) :
    ∃ s, tail V.vertex s = (Γ₁.head e, 0) ∧ head V.vertex s = (Γ₁.tail e, 0) :=
  (V.isBetween.bottom_side _ _).2 ⟨e, rfl, rfl⟩

/-- The side of a foam over a segment of its bottom web. -/
noncomputable def bottomSide (e : Fin Γ₁.numEdges) : Fin V.numTriangles × Fin 3 :=
  (V.exists_bottomSide e).choose

@[simp]
theorem tail_bottomSide (e : Fin Γ₁.numEdges) : tail V.vertex (V.bottomSide e) = (Γ₁.head e, 0) :=
  (V.exists_bottomSide e).choose_spec.1

@[simp]
theorem head_bottomSide (e : Fin Γ₁.numEdges) : head V.vertex (V.bottomSide e) = (Γ₁.tail e, 0) :=
  (V.exists_bottomSide e).choose_spec.2

theorem bottomSide_injective : Function.Injective V.bottomSide := fun e e' h => by
  have h₁ := V.tail_bottomSide e
  have h₂ := V.head_bottomSide e
  rw [h, tail_bottomSide] at h₁
  rw [h, head_bottomSide] at h₂
  exact Γ₁.eq_of_ends
    (congrArg₂ (fun a b => s(b, a)) (congrArg Prod.fst h₁) (congrArg Prod.fst h₂)).symm

theorem exists_eq_bottomSide {s : Fin V.numTriangles × Fin 3} (ht : (tail V.vertex s).2 = 0)
    (hh : (head V.vertex s).2 = 0) : ∃ e, s = V.bottomSide e := by
  obtain ⟨e, h₁, h₂⟩ := (V.isBetween.bottom_side (tail V.vertex s).1 (head V.vertex s).1).1
    ⟨s, Prod.ext rfl ht, Prod.ext rfl hh⟩
  refine ⟨e, eq_of_isBoundary ((V.isBetween.isBoundary_iff _).2 (Or.inl (by simp))) ?_⟩
  rw [edge, edge, tail_bottomSide, head_bottomSide, h₁, h₂]
  exact congrArg₂ (fun a b => s(a, b)) (Prod.ext rfl ht) (Prod.ext rfl hh)

/-! ### The sides of a stack -/

/-- The triangles of two stacked foams: those of the lower foam first. -/
noncomputable def stackVertex : Fin (U.numTriangles + V.numTriangles) → Fin 3 → (ℝ × ℝ) × ℝ :=
  Fin.append (fun t k => lowerHalf (U.vertex t k)) fun t k => upperHalf (V.vertex t k)

/-- A side of the lower foam as a side of the stack. -/
abbrev lowerSide (s : Fin U.numTriangles × Fin 3) : Fin (U.numTriangles + V.numTriangles) × Fin 3 :=
  (Fin.castAdd V.numTriangles s.1, s.2)

/-- A side of the upper foam as a side of the stack. -/
abbrev upperSide (s : Fin V.numTriangles × Fin 3) : Fin (U.numTriangles + V.numTriangles) × Fin 3 :=
  (Fin.natAdd U.numTriangles s.1, s.2)

theorem stackSide_induction {P : Fin (U.numTriangles + V.numTriangles) × Fin 3 → Prop}
    (lower : ∀ s, P (U.lowerSide V s)) (upper : ∀ s, P (U.upperSide V s)) (s) : P s := by
  obtain ⟨t, k⟩ := s
  induction t using Fin.addCases with
  | left t => exact lower (t, k)
  | right t => exact upper (t, k)

theorem stackVertex_castAdd (t : Fin U.numTriangles) :
    U.stackVertex V (Fin.castAdd V.numTriangles t) = fun k => lowerHalf (U.vertex t k) :=
  Fin.append_left _ _ t

theorem stackVertex_natAdd (t : Fin V.numTriangles) :
    U.stackVertex V (Fin.natAdd U.numTriangles t) = fun k => upperHalf (V.vertex t k) :=
  Fin.append_right _ _ t

theorem tail_lowerSide (s : Fin U.numTriangles × Fin 3) :
    tail (U.stackVertex V) (U.lowerSide V s) = lowerHalf (tail U.vertex s) := by
  simp [tail, stackVertex]

theorem head_lowerSide (s : Fin U.numTriangles × Fin 3) :
    head (U.stackVertex V) (U.lowerSide V s) = lowerHalf (head U.vertex s) := by
  simp [head, stackVertex]

theorem tail_upperSide (s : Fin V.numTriangles × Fin 3) :
    tail (U.stackVertex V) (U.upperSide V s) = upperHalf (tail V.vertex s) := by
  simp [tail, stackVertex]

theorem head_upperSide (s : Fin V.numTriangles × Fin 3) :
    head (U.stackVertex V) (U.upperSide V s) = upperHalf (head V.vertex s) := by
  simp [head, stackVertex]

theorem edge_lowerSide (s : Fin U.numTriangles × Fin 3) :
    edge (U.stackVertex V) (U.lowerSide V s) = (edge U.vertex s).map lowerHalf := by
  simp [edge, tail_lowerSide, head_lowerSide]

theorem edge_upperSide (s : Fin V.numTriangles × Fin 3) :
    edge (U.stackVertex V) (U.upperSide V s) = (edge V.vertex s).map upperHalf := by
  simp [edge, tail_upperSide, head_upperSide]

theorem edge_lowerSide_inj {s s' : Fin U.numTriangles × Fin 3} :
    edge (U.stackVertex V) (U.lowerSide V s) = edge (U.stackVertex V) (U.lowerSide V s') ↔
      edge U.vertex s = edge U.vertex s' := by
  rw [edge_lowerSide, edge_lowerSide, (Sym2.map.injective lowerHalf_injective).eq_iff]

theorem edge_upperSide_inj {s s' : Fin V.numTriangles × Fin 3} :
    edge (U.stackVertex V) (U.upperSide V s) = edge (U.stackVertex V) (U.upperSide V s') ↔
      edge V.vertex s = edge V.vertex s' := by
  rw [edge_upperSide, edge_upperSide, (Sym2.map.injective upperHalf_injective).eq_iff]

/-- A side of the lower and one of the upper foam run along one edge exactly when they lie over the
same segment of the middle web. -/
theorem edge_lowerSide_eq_upperSide {s : Fin U.numTriangles × Fin 3}
    {s' : Fin V.numTriangles × Fin 3} :
    edge (U.stackVertex V) (U.lowerSide V s) = edge (U.stackVertex V) (U.upperSide V s') ↔
      ∃ e, s = U.topSide e ∧ s' = V.bottomSide e := by
  constructor
  · intro h
    rw [edge, edge, tail_lowerSide, head_lowerSide, tail_upperSide, head_upperSide,
      Sym2.eq_iff] at h
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · obtain ⟨a₁, b₁, c₁⟩ :=
        FoamBetween.heights_of_lowerHalf_eq (U.height_tail s) (V.height_tail s') h₁
      obtain ⟨a₂, b₂, c₂⟩ :=
        FoamBetween.heights_of_lowerHalf_eq (U.height_head s) (V.height_head s') h₂
      obtain ⟨e, rfl⟩ := U.exists_eq_topSide a₁ a₂
      obtain ⟨e', rfl⟩ := V.exists_eq_bottomSide b₁ b₂
      rw [tail_topSide, tail_bottomSide] at c₁
      rw [head_topSide, head_bottomSide] at c₂
      exact ⟨e, rfl, congrArg _ (Γ₁.eq_of_ends (Sym2.eq_iff.2 (Or.inr ⟨c₁, c₂⟩))).symm⟩
    · obtain ⟨a₁, b₁, c₁⟩ :=
        FoamBetween.heights_of_lowerHalf_eq (U.height_tail s) (V.height_head s') h₁
      obtain ⟨a₂, b₂, c₂⟩ :=
        FoamBetween.heights_of_lowerHalf_eq (U.height_head s) (V.height_tail s') h₂
      obtain ⟨e, rfl⟩ := U.exists_eq_topSide a₁ a₂
      obtain ⟨e', rfl⟩ := V.exists_eq_bottomSide b₂ b₁
      rw [tail_topSide, head_bottomSide] at c₁
      rw [head_topSide, tail_bottomSide] at c₂
      exact ⟨e, rfl, congrArg _ (Γ₁.eq_of_ends (Sym2.eq_iff.2 (Or.inl ⟨c₁, c₂⟩))).symm⟩
  · rintro ⟨e, rfl, rfl⟩
    simp [edge, tail_lowerSide, head_lowerSide, tail_upperSide, head_upperSide, lowerHalf,
      upperHalf, Sym2.eq_swap]

theorem lowerSide_injective : Function.Injective (U.lowerSide V) := fun _ _ h =>
  Prod.ext (Fin.castAdd_injective _ _ (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2

theorem upperSide_injective : Function.Injective (U.upperSide V) := fun _ _ h =>
  Prod.ext (Fin.natAdd_injective _ _ (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2

theorem lowerSide_ne_upperSide (s : Fin U.numTriangles × Fin 3) (s' : Fin V.numTriangles × Fin 3) :
    U.lowerSide V s ≠ U.upperSide V s' := fun h => by
  have := congrArg (fun x : Fin (U.numTriangles + V.numTriangles) × Fin 3 => (x.1 : ℕ)) h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at this
  omega

/-- Over a segment of the middle web there is one side of each of the two foams. -/
theorem sidesAlong_topSide (e : Fin Γ₁.numEdges) :
    sidesAlong (U.stackVertex V) (U.lowerSide V (U.topSide e)) =
      {U.lowerSide V (U.topSide e), U.upperSide V (V.bottomSide e)} := by
  ext s
  rw [Finset.mem_insert, Finset.mem_singleton, sidesAlong, Finset.mem_filter]
  refine ⟨fun h => ?_, ?_⟩
  · induction s using U.stackSide_induction V with
    | lower s =>
      exact Or.inl (congrArg _ (eq_of_isBoundary ((U.isBetween.isBoundary_iff _).2
        (Or.inr (by simp))) ((U.edge_lowerSide_inj V).1 h.2)))
    | upper s =>
      obtain ⟨e', he, rfl⟩ := (U.edge_lowerSide_eq_upperSide V).1 h.2.symm
      have h₁ := congrArg (edge U.vertex) he
      rw [edge, edge, tail_topSide, head_topSide, tail_topSide, head_topSide] at h₁
      rw [Γ₁.eq_of_ends (e := e) (e' := e') (Sym2.map.injective (f := fun p : ℝ × ℝ => (p, (1 : ℝ)))
        (fun _ _ h => congrArg Prod.fst h) h₁)]
      exact Or.inr rfl
  · rintro (rfl | rfl)
    exacts [⟨Finset.mem_univ _, rfl⟩,
      ⟨Finset.mem_univ _, ((U.edge_lowerSide_eq_upperSide V).2 ⟨e, rfl, rfl⟩).symm⟩]

theorem sidesAlong_lowerSide {s : Fin U.numTriangles × Fin 3}
    (hs : ¬((tail U.vertex s).2 = 1 ∧ (head U.vertex s).2 = 1)) :
    sidesAlong (U.stackVertex V) (U.lowerSide V s) =
      (sidesAlong U.vertex s).image (U.lowerSide V) := by
  ext x
  rw [Finset.mem_image, sidesAlong, Finset.mem_filter]
  induction x using U.stackSide_induction V with
  | lower x =>
    rw [edge_lowerSide_inj]
    exact ⟨fun h => ⟨x, by simp [sidesAlong, h.2], rfl⟩, fun ⟨y, hy, he⟩ =>
      ⟨Finset.mem_univ _, U.lowerSide_injective V he ▸ (Finset.mem_filter.1 hy).2⟩⟩
  | upper x =>
    refine ⟨fun h => ?_, fun ⟨y, _, he⟩ => absurd he (U.lowerSide_ne_upperSide V y x)⟩
    obtain ⟨e, rfl, -⟩ := (U.edge_lowerSide_eq_upperSide V).1 h.2.symm
    exact absurd (by simp) hs

theorem sidesAlong_upperSide {s : Fin V.numTriangles × Fin 3}
    (hs : ¬((tail V.vertex s).2 = 0 ∧ (head V.vertex s).2 = 0)) :
    sidesAlong (U.stackVertex V) (U.upperSide V s) =
      (sidesAlong V.vertex s).image (U.upperSide V) := by
  ext x
  rw [Finset.mem_image, sidesAlong, Finset.mem_filter]
  induction x using U.stackSide_induction V with
  | lower x =>
    refine ⟨fun h => ?_, fun ⟨y, _, he⟩ => absurd he.symm (U.lowerSide_ne_upperSide V x y)⟩
    obtain ⟨e, -, rfl⟩ := (U.edge_lowerSide_eq_upperSide V).1 h.2
    exact absurd (by simp) hs
  | upper x =>
    rw [edge_upperSide_inj]
    exact ⟨fun h => ⟨x, by simp [sidesAlong, h.2], rfl⟩, fun ⟨y, hy, he⟩ =>
      ⟨Finset.mem_univ _, U.upperSide_injective V he ▸ (Finset.mem_filter.1 hy).2⟩⟩

theorem sidesAlong_bottomSide (e : Fin Γ₁.numEdges) :
    sidesAlong (U.stackVertex V) (U.upperSide V (V.bottomSide e)) =
      {U.lowerSide V (U.topSide e), U.upperSide V (V.bottomSide e)} := by
  rw [← sidesAlong_topSide, sidesAlong, sidesAlong,
    (U.edge_lowerSide_eq_upperSide V).2 ⟨e, rfl, rfl⟩]

theorem card_sidesAlong_lowerSide (s : Fin U.numTriangles × Fin 3) :
    (sidesAlong (U.stackVertex V) (U.lowerSide V s)).card = (sidesAlong U.vertex s).card +
      if (tail U.vertex s).2 = 1 ∧ (head U.vertex s).2 = 1 then 1 else 0 := by
  split_ifs with h
  · rw [(U.isBetween.isBoundary_iff s).2 (Or.inr h)]
    obtain ⟨e, rfl⟩ := U.exists_eq_topSide h.1 h.2
    rw [sidesAlong_topSide, Finset.card_pair (U.lowerSide_ne_upperSide V _ _)]
  · rw [sidesAlong_lowerSide U V h, Finset.card_image_of_injective _ (U.lowerSide_injective V),
      add_zero]

theorem card_sidesAlong_upperSide (s : Fin V.numTriangles × Fin 3) :
    (sidesAlong (U.stackVertex V) (U.upperSide V s)).card = (sidesAlong V.vertex s).card +
      if (tail V.vertex s).2 = 0 ∧ (head V.vertex s).2 = 0 then 1 else 0 := by
  split_ifs with h
  · rw [(V.isBetween.isBoundary_iff s).2 (Or.inl h)]
    obtain ⟨e, rfl⟩ := V.exists_eq_bottomSide h.1 h.2
    rw [sidesAlong_bottomSide, Finset.card_pair (U.lowerSide_ne_upperSide V _ _)]
  · rw [sidesAlong_upperSide U V h, Finset.card_image_of_injective _ (U.upperSide_injective V),
      add_zero]

variable {U V} in
theorem isBinding_lowerSide {s : Fin U.numTriangles × Fin 3} :
    IsBinding (U.stackVertex V) (U.lowerSide V s) ↔ IsBinding U.vertex s := by
  unfold IsBinding
  rw [card_sidesAlong_lowerSide]
  split_ifs with h
  · have : (sidesAlong U.vertex s).card = 1 := (U.isBetween.isBoundary_iff s).2 (Or.inr h)
    omega
  · rfl

variable {U V} in
theorem isBinding_upperSide {s : Fin V.numTriangles × Fin 3} :
    IsBinding (U.stackVertex V) (U.upperSide V s) ↔ IsBinding V.vertex s := by
  unfold IsBinding
  rw [card_sidesAlong_upperSide]
  split_ifs with h
  · have : (sidesAlong V.vertex s).card = 1 := (V.isBetween.isBoundary_iff s).2 (Or.inl h)
    omega
  · rfl

/-! ### The triangles of a stack meet properly -/

/-- The vertices of a triangle in the upper plane are ends of one segment of the top web. -/
theorem exists_segment_top (t : Fin U.numTriangles) {k₀ : Fin 3} (hk₀ : (U.vertex t k₀).2 = 1) :
    ∃ e, ∀ k, (U.vertex t k).2 = 1 →
      (U.vertex t k).1 = Γ₁.tail e ∨ (U.vertex t k).1 = Γ₁.head e := by
  by_cases h : ∃ k, (U.vertex t k).2 = 1 ∧ (U.vertex t (k + 1)).2 = 1
  · obtain ⟨k, h₁, h₂⟩ := h
    obtain ⟨e, he⟩ := U.exists_eq_topSide (s := (t, k)) h₁ h₂
    refine ⟨e, fun k' hk' => ?_⟩
    have h₃ : U.vertex t k = (Γ₁.tail e, 1) := by
      rw [← tail_topSide, ← he]
      rfl
    have h₄ : U.vertex t (k + 1) = (Γ₁.head e, 1) := by
      rw [← head_topSide, ← he]
      rfl
    obtain ⟨k'', hk''⟩ := U.isBetween.exists_inner t
    have h₅ : k'' ≠ k := by
      rintro rfl
      exact hk''.2.ne h₁
    have h₆ : k'' ≠ k + 1 := by
      rintro rfl
      exact hk''.2.ne h₂
    have h₇ : k' ≠ k'' := by
      rintro rfl
      exact hk''.2.ne hk'
    obtain rfl | rfl : k' = k ∨ k' = k + 1 := by omega
    exacts [Or.inl (congrArg Prod.fst h₃), Or.inr (congrArg Prod.fst h₄)]
  · obtain ⟨e, he⟩ := U.isBetween.top_point t k₀ hk₀
    refine ⟨e, fun k hk => ?_⟩
    obtain rfl | rfl | rfl : k = k₀ ∨ k = k₀ + 1 ∨ k₀ = k + 1 := by omega
    · exact he.imp Eq.symm Eq.symm
    · exact absurd ⟨k₀, hk₀, hk⟩ h
    · exact absurd ⟨k, hk, hk₀⟩ h

/-- The vertices of a triangle in the lower plane are ends of one segment of the bottom web. -/
theorem exists_segment_bottom (t : Fin V.numTriangles) {k₀ : Fin 3} (hk₀ : (V.vertex t k₀).2 = 0) :
    ∃ e, ∀ k, (V.vertex t k).2 = 0 →
      (V.vertex t k).1 = Γ₁.tail e ∨ (V.vertex t k).1 = Γ₁.head e := by
  by_cases h : ∃ k, (V.vertex t k).2 = 0 ∧ (V.vertex t (k + 1)).2 = 0
  · obtain ⟨k, h₁, h₂⟩ := h
    obtain ⟨e, he⟩ := V.exists_eq_bottomSide (s := (t, k)) h₁ h₂
    refine ⟨e, fun k' hk' => ?_⟩
    have h₃ : V.vertex t k = (Γ₁.head e, 0) := by
      rw [← tail_bottomSide, ← he]
      rfl
    have h₄ : V.vertex t (k + 1) = (Γ₁.tail e, 0) := by
      rw [← head_bottomSide, ← he]
      rfl
    obtain ⟨k'', hk''⟩ := V.isBetween.exists_inner t
    have h₅ : k'' ≠ k := by
      rintro rfl
      exact hk''.1.ne' h₁
    have h₆ : k'' ≠ k + 1 := by
      rintro rfl
      exact hk''.1.ne' h₂
    have h₇ : k' ≠ k'' := by
      rintro rfl
      exact hk''.1.ne' hk'
    obtain rfl | rfl : k' = k ∨ k' = k + 1 := by omega
    exacts [Or.inr (congrArg Prod.fst h₃), Or.inl (congrArg Prod.fst h₄)]
  · obtain ⟨e, he⟩ := V.isBetween.bottom_point t k₀ hk₀
    refine ⟨e, fun k hk => ?_⟩
    obtain rfl | rfl | rfl : k = k₀ ∨ k = k₀ + 1 ∨ k₀ = k + 1 := by omega
    · exact he.imp Eq.symm Eq.symm
    · exact absurd ⟨k₀, hk₀, hk⟩ h
    · exact absurd ⟨k, hk, hk₀⟩ h

/-- A triangle of the lower and one of the upper foam meet in what they have in common in the middle
plane. -/
theorem stack_meet_mixed (t : Fin U.numTriangles) (t' : Fin V.numTriangles) :
    convexHull ℝ (Set.range fun k => lowerHalf (U.vertex t k)) ∩
        convexHull ℝ (Set.range fun k => upperHalf (V.vertex t' k)) ⊆
      convexHull ℝ (Set.range (fun k => lowerHalf (U.vertex t k)) ∩
        Set.range fun k => upperHalf (V.vertex t' k)) := by
  rintro x ⟨hx, hx'⟩
  have hle : ∀ k, (lowerHalf (U.vertex t k)).2 ≤ 1 / 2 := fun k =>
    div_le_div_of_nonneg_right (U.isBetween.mem_slab t k).2 zero_le_two
  have hge : ∀ k, 1 / 2 ≤ (upperHalf (V.vertex t' k)).2 := fun k =>
    div_le_div_of_nonneg_right (by linarith [(V.isBetween.mem_slab t' k).1]) zero_le_two
  have hxm : x.2 = 1 / 2 := le_antisymm
    (convexHull_min (by rintro _ ⟨k, rfl⟩; exact hle k)
      (convex_halfSpace_le (LinearMap.snd ℝ (ℝ × ℝ) ℝ).isLinear _) hx)
    (convexHull_min (by rintro _ ⟨k, rfl⟩; exact hge k)
      (convex_halfSpace_ge (LinearMap.snd ℝ (ℝ × ℝ) ℝ).isLinear _) hx')
  have lift : ∀ S : Set (ℝ × ℝ), x.1 ∈ convexHull ℝ S ↔ x ∈ convexHull ℝ (S ×ˢ {(1 / 2 : ℝ)}) :=
    fun S => by simp [convexHull_prod, hxm]
  set A := Set.range fun k => lowerHalf (U.vertex t k) with hA
  set B := Set.range fun k => upperHalf (V.vertex t' k) with hB
  have h₁ : x.1 ∈ convexHull ℝ {y | (y, (1 / 2 : ℝ)) ∈ A} := (lift _).2 <| convexHull_mono
    (by rintro _ ⟨k, hk, rfl⟩; exact ⟨⟨k, Prod.ext rfl hk⟩, hk⟩)
    (mem_convexHull_level _ _ hle hx hxm)
  have h₂ : x.1 ∈ convexHull ℝ {y | (y, (1 / 2 : ℝ)) ∈ B} := (lift _).2 <| convexHull_mono
    (by rintro _ ⟨k, hk, rfl⟩; exact ⟨⟨k, Prod.ext rfl hk⟩, hk⟩)
    (mem_convexHull_of_le _ _ hge hx' hxm)
  have key₁ : ∀ {y k}, lowerHalf (U.vertex t k) = (y, 1 / 2) → (U.vertex t k).2 = 1 := fun h => by
    have := congrArg Prod.snd h
    simp only [lowerHalf] at this
    linarith
  have key₂ : ∀ {y k}, upperHalf (V.vertex t' k) = (y, 1 / 2) → (V.vertex t' k).2 = 0 := fun h => by
    have := congrArg Prod.snd h
    simp only [upperHalf] at this
    linarith
  obtain ⟨y, k, hk⟩ := convexHull_nonempty_iff.1 ⟨_, h₁⟩
  obtain ⟨y', k', hk'⟩ := convexHull_nonempty_iff.1 ⟨_, h₂⟩
  obtain ⟨e, he⟩ := U.exists_segment_top t (key₁ hk)
  obtain ⟨e', he'⟩ := V.exists_segment_bottom t' (key₂ hk')
  refine convexHull_mono ?_ ((lift _).1 (Γ₁.convexHull_inter (e := e) (e' := e') ?_ ?_ ⟨h₁, h₂⟩))
  · rintro ⟨y, z⟩ ⟨⟨h₃, h₄⟩, rfl⟩
    exact ⟨h₃, h₄⟩
  · rintro y ⟨k, hk⟩
    rw [← show (U.vertex t k).1 = y from congrArg Prod.fst hk]
    exact he k (key₁ hk)
  · rintro y ⟨k, hk⟩
    rw [← show (V.vertex t' k).1 = y from congrArg Prod.fst hk]
    exact he' k (key₂ hk)

theorem stack_meet (t t' : Fin (U.numTriangles + V.numTriangles)) :
    convexHull ℝ (Set.range (U.stackVertex V t)) ∩ convexHull ℝ (Set.range (U.stackVertex V t')) ⊆
      convexHull ℝ (Set.range (U.stackVertex V t) ∩ Set.range (U.stackVertex V t')) := by
  have key : ∀ f : Space →ᵃ[ℝ] Space, Function.Injective f → ∀ A B : Set Space,
      convexHull ℝ A ∩ convexHull ℝ B ⊆ convexHull ℝ (A ∩ B) →
        convexHull ℝ (f '' A) ∩ convexHull ℝ (f '' B) ⊆ convexHull ℝ (f '' A ∩ f '' B) := by
    intro f hf A B h
    rw [← f.image_convexHull, ← f.image_convexHull, ← Set.image_inter hf, ← Set.image_inter hf,
      ← f.image_convexHull]
    exact Set.image_mono h
  induction t using Fin.addCases with
  | left t =>
    induction t' using Fin.addCases with
    | left t' =>
      have h := key lowerHalfMap (fun a b h => lowerHalf_injective (by
        simpa only [lowerHalfMap_apply] using h)) _ _ (U.isComplex.meet t t')
      simpa only [← Set.range_comp, Function.comp_def, lowerHalfMap_apply,
        ← stackVertex_castAdd U V] using h
    | right t' =>
      rw [stackVertex_castAdd, stackVertex_natAdd]
      exact U.stack_meet_mixed V t t'
  | right t =>
    induction t' using Fin.addCases with
    | left t' =>
      rw [stackVertex_castAdd, stackVertex_natAdd, Set.inter_comm, Set.inter_comm (Set.range _)]
      exact U.stack_meet_mixed V t' t
    | right t' =>
      have h := key upperHalfMap (fun a b h => upperHalf_injective (by
        simpa only [upperHalfMap_apply] using h)) _ _ (V.isComplex.meet t t')
      simpa only [← Set.range_comp, Function.comp_def, upperHalfMap_apply,
        ← stackVertex_natAdd U V] using h

/-! ### Singular edges that end in the middle plane -/

open Classical in
/-- Of the triangles in `C`, those with a boundary side that ends at a point of the upper plane lie
over the segments of the top web that end there. -/
theorem card_head_top (C : Fin U.numTriangles → Prop) [DecidablePred C] {v : Space} (hv : v.2 = 1) :
    (Finset.univ.filter fun x => (head U.vertex x = v ∧ C x.1) ∧ IsBoundary U.vertex x).card =
      (Finset.univ.filter fun e => Γ₁.head e = v.1 ∧ C (U.topSide e).1).card := by
  rw [← Finset.card_image_of_injective _ U.topSide_injective]
  refine congrArg Finset.card (Finset.ext fun x => ?_)
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨rfl, h₁⟩, h₂⟩
    obtain ⟨e, rfl⟩ := U.exists_eq_topSide (((U.isBetween.isBoundary_iff x).1 h₂).resolve_left
      fun h => zero_ne_one (h.2.symm.trans hv)).1 hv
    exact ⟨e, ⟨by simp, h₁⟩, rfl⟩
  · rintro ⟨e, ⟨h₁, h₂⟩, rfl⟩
    exact ⟨⟨by rw [head_topSide, h₁, ← hv], h₂⟩,
      (U.isBetween.isBoundary_iff _).2 (Or.inr (by simp))⟩

open Classical in
/-- Of the triangles in `C`, those with a boundary side that starts at a point of the upper plane
lie over the segments of the top web that start there. -/
theorem card_tail_top (C : Fin U.numTriangles → Prop) [DecidablePred C] {v : Space} (hv : v.2 = 1) :
    (Finset.univ.filter fun x => (tail U.vertex x = v ∧ C x.1) ∧ IsBoundary U.vertex x).card =
      (Finset.univ.filter fun e => Γ₁.tail e = v.1 ∧ C (U.topSide e).1).card := by
  rw [← Finset.card_image_of_injective _ U.topSide_injective]
  refine congrArg Finset.card (Finset.ext fun x => ?_)
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨rfl, h₁⟩, h₂⟩
    obtain ⟨e, rfl⟩ := U.exists_eq_topSide hv (((U.isBetween.isBoundary_iff x).1 h₂).resolve_left
      fun h => zero_ne_one (h.1.symm.trans hv)).2
    exact ⟨e, ⟨by simp, h₁⟩, rfl⟩
  · rintro ⟨e, ⟨h₁, h₂⟩, rfl⟩
    exact ⟨⟨by rw [tail_topSide, h₁, ← hv], h₂⟩,
      (U.isBetween.isBoundary_iff _).2 (Or.inr (by simp))⟩

open Classical in
/-- Of the triangles in `C`, those with a boundary side that ends at a point of the lower plane lie
over the segments of the bottom web that start there. -/
theorem card_head_bottom (C : Fin V.numTriangles → Prop) [DecidablePred C] {v : Space}
    (hv : v.2 = 0) :
    (Finset.univ.filter fun x => (head V.vertex x = v ∧ C x.1) ∧ IsBoundary V.vertex x).card =
      (Finset.univ.filter fun e => Γ₁.tail e = v.1 ∧ C (V.bottomSide e).1).card := by
  rw [← Finset.card_image_of_injective _ V.bottomSide_injective]
  refine congrArg Finset.card (Finset.ext fun x => ?_)
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨rfl, h₁⟩, h₂⟩
    obtain ⟨e, rfl⟩ := V.exists_eq_bottomSide (((V.isBetween.isBoundary_iff x).1 h₂).resolve_right
      fun h => zero_ne_one (hv.symm.trans h.2)).1 hv
    exact ⟨e, ⟨by simp, h₁⟩, rfl⟩
  · rintro ⟨e, ⟨h₁, h₂⟩, rfl⟩
    exact ⟨⟨by rw [head_bottomSide, h₁, ← hv], h₂⟩,
      (V.isBetween.isBoundary_iff _).2 (Or.inl (by simp))⟩

open Classical in
/-- Of the triangles in `C`, those with a boundary side that starts at a point of the lower plane
lie over the segments of the bottom web that end there. -/
theorem card_tail_bottom (C : Fin V.numTriangles → Prop) [DecidablePred C] {v : Space}
    (hv : v.2 = 0) :
    (Finset.univ.filter fun x => (tail V.vertex x = v ∧ C x.1) ∧ IsBoundary V.vertex x).card =
      (Finset.univ.filter fun e => Γ₁.head e = v.1 ∧ C (V.bottomSide e).1).card := by
  rw [← Finset.card_image_of_injective _ V.bottomSide_injective]
  refine congrArg Finset.card (Finset.ext fun x => ?_)
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨rfl, h₁⟩, h₂⟩
    obtain ⟨e, rfl⟩ := V.exists_eq_bottomSide hv
      (((V.isBetween.isBoundary_iff x).1 h₂).resolve_right
        fun h => zero_ne_one (hv.symm.trans h.1)).2
    exact ⟨e, ⟨by simp, h₁⟩, rfl⟩
  · rintro ⟨e, ⟨h₁, h₂⟩, rfl⟩
    exact ⟨⟨by rw [tail_bottomSide, h₁, ← hv], h₂⟩,
      (V.isBetween.isBoundary_iff _).2 (Or.inl (by simp))⟩

/-- No singular edge of a foam both starts and ends at a point of the upper plane. -/
theorem head_ne_tail_top {s s' : Fin U.numTriangles × Fin 3} (hs : IsBinding U.vertex s)
    (hs' : IsBinding U.vertex s') (h : (tail U.vertex s').2 = 1) :
    head U.vertex s ≠ tail U.vertex s' := fun he =>
  (U.isBetween.singular_inner s s' hs hs' he).2.ne (he ▸ h)

/-- No singular edge of a foam both starts and ends at a point of the lower plane. -/
theorem head_ne_tail_bottom {s s' : Fin V.numTriangles × Fin 3} (hs : IsBinding V.vertex s)
    (hs' : IsBinding V.vertex s') (h : (tail V.vertex s').2 = 0) :
    head V.vertex s ≠ tail V.vertex s' := fun he =>
  (V.isBetween.singular_inner s s' hs hs' he).1.ne' (he ▸ h)

open Classical in
/-- Where a singular edge starts in the upper plane, three segments of the top web end. -/
theorem three_le_head_top {s : Fin U.numTriangles × Fin 3} (hs : IsBinding U.vertex s)
    (h : (tail U.vertex s).2 = 1) :
    3 ≤ (Finset.univ.filter fun e => Γ₁.head e = (tail U.vertex s).1).card := by
  have h₁ := U.isComplex.card_tail_add (C := fun _ => True) (fun _ _ _ _ => Iff.rfl) hs
    fun s' hs' => U.head_ne_tail_top hs' hs h
  rw [U.card_head_top (fun _ => True) h] at h₁
  simp only [and_true, Finset.filter_true] at h₁
  rw [← h₁, show (sidesAlong U.vertex s).card = 3 from hs]
  exact Nat.le_add_left _ _

open Classical in
/-- Where a singular edge ends in the upper plane, three segments of the top web start. -/
theorem three_le_tail_top {s : Fin U.numTriangles × Fin 3} (hs : IsBinding U.vertex s)
    (h : (head U.vertex s).2 = 1) :
    3 ≤ (Finset.univ.filter fun e => Γ₁.tail e = (head U.vertex s).1).card := by
  have h₁ := U.isComplex.card_head_add (C := fun _ => True) (fun _ _ _ _ => Iff.rfl) hs
    fun s' hs' he => U.head_ne_tail_top hs hs' (he ▸ h) he.symm
  rw [U.card_tail_top (fun _ => True) h] at h₁
  simp only [and_true, Finset.filter_true] at h₁
  rw [← h₁, show (sidesAlong U.vertex s).card = 3 from hs]
  exact Nat.le_add_left _ _

open Classical in
/-- Where a singular edge starts in the lower plane, three segments of the bottom web start. -/
theorem three_le_tail_bottom {s : Fin V.numTriangles × Fin 3} (hs : IsBinding V.vertex s)
    (h : (tail V.vertex s).2 = 0) :
    3 ≤ (Finset.univ.filter fun e => Γ₁.tail e = (tail V.vertex s).1).card := by
  have h₁ := V.isComplex.card_tail_add (C := fun _ => True) (fun _ _ _ _ => Iff.rfl) hs
    fun s' hs' => V.head_ne_tail_bottom hs' hs h
  rw [V.card_head_bottom (fun _ => True) h] at h₁
  simp only [and_true, Finset.filter_true] at h₁
  rw [← h₁, show (sidesAlong V.vertex s).card = 3 from hs]
  exact Nat.le_add_left _ _

open Classical in
/-- Where a singular edge ends in the lower plane, three segments of the bottom web end. -/
theorem three_le_head_bottom {s : Fin V.numTriangles × Fin 3} (hs : IsBinding V.vertex s)
    (h : (head V.vertex s).2 = 0) :
    3 ≤ (Finset.univ.filter fun e => Γ₁.head e = (head V.vertex s).1).card := by
  have h₁ := V.isComplex.card_head_add (C := fun _ => True) (fun _ _ _ _ => Iff.rfl) hs
    fun s' hs' he => V.head_ne_tail_bottom hs hs' (he ▸ h) he.symm
  rw [V.card_tail_bottom (fun _ => True) h] at h₁
  simp only [and_true, Finset.filter_true] at h₁
  rw [← h₁, show (sidesAlong V.vertex s).card = 3 from hs]
  exact Nat.le_add_left _ _

/-- No singular edge lies in the middle plane. -/
theorem not_isBinding_topSide (e : Fin Γ₁.numEdges) : ¬ IsBinding U.vertex (U.topSide e) :=
  fun h => by
  have h₁ : (sidesAlong U.vertex (U.topSide e)).card = 1 :=
    (U.isBetween.isBoundary_iff _).2 (Or.inr (by simp))
  have h₂ : (sidesAlong U.vertex (U.topSide e)).card = 3 := h
  omega

/-- No singular edge lies in the middle plane. -/
theorem not_isBinding_bottomSide (e : Fin Γ₁.numEdges) : ¬ IsBinding V.vertex (V.bottomSide e) :=
  fun h => by
  have h₁ : (sidesAlong V.vertex (V.bottomSide e)).card = 1 :=
    (V.isBetween.isBoundary_iff _).2 (Or.inl (by simp))
  have h₂ : (sidesAlong V.vertex (V.bottomSide e)).card = 3 := h
  omega

/-- A singular edge of the lower and one of the upper foam do not start at one point. -/
theorem tail_ne_of_isBinding {s : Fin U.numTriangles × Fin 3} {s' : Fin V.numTriangles × Fin 3}
    (hs : IsBinding U.vertex s) (hs' : IsBinding V.vertex s') :
    lowerHalf (tail U.vertex s) ≠ upperHalf (tail V.vertex s') := fun h => by
  classical
  obtain ⟨h₁, h₂, h₃⟩ := FoamBetween.heights_of_lowerHalf_eq (U.height_tail s) (V.height_tail s') h
  have h₄ := U.three_le_head_top hs h₁
  have h₅ := V.three_le_tail_bottom hs' h₂
  rw [h₃] at h₄
  have := Γ₁.degree (tail V.vertex s').1
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at this
  omega

/-- A singular edge of the lower and one of the upper foam do not end at one point. -/
theorem head_ne_of_isBinding {s : Fin U.numTriangles × Fin 3} {s' : Fin V.numTriangles × Fin 3}
    (hs : IsBinding U.vertex s) (hs' : IsBinding V.vertex s') :
    lowerHalf (head U.vertex s) ≠ upperHalf (head V.vertex s') := fun h => by
  classical
  obtain ⟨h₁, h₂, h₃⟩ := FoamBetween.heights_of_lowerHalf_eq (U.height_head s) (V.height_head s') h
  have h₄ := U.three_le_tail_top hs h₁
  have h₅ := V.three_le_head_bottom hs' h₂
  rw [h₃] at h₄
  have := Γ₁.degree (head V.vertex s').1
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at this
  omega

variable {U} in
theorem eqvGen_lowerSide {a b : Fin U.numTriangles × Fin 3}
    (h : Relation.EqvGen (CornerAdj U.vertex) a b) :
    Relation.EqvGen (CornerAdj (U.stackVertex V)) (U.lowerSide V a) (U.lowerSide V b) := by
  induction h with
  | rel a b h =>
    refine .rel _ _ ?_
    simpa only [CornerAdj, stackVertex_castAdd, lowerHalf_injective.eq_iff] using h
  | refl a => exact .refl _
  | symm a b _ h => exact h.symm
  | trans a b c _ _ h h' => exact h.trans _ _ _ h'

variable {V} in
theorem eqvGen_upperSide {a b : Fin V.numTriangles × Fin 3}
    (h : Relation.EqvGen (CornerAdj V.vertex) a b) :
    Relation.EqvGen (CornerAdj (U.stackVertex V)) (U.upperSide V a) (U.upperSide V b) := by
  induction h with
  | rel a b h =>
    refine .rel _ _ ?_
    simpa only [CornerAdj, stackVertex_natAdd, upperHalf_injective.eq_iff] using h
  | refl a => exact .refl _
  | symm a b _ h => exact h.symm
  | trans a b c _ _ h h' => exact h.trans _ _ _ h'

/-- At a point of the middle web the triangles of the two foams are connected over a segment. -/
theorem eqvGen_lowerSide_upperSide {a : Fin U.numTriangles × Fin 3} {b : Fin V.numTriangles × Fin 3}
    (h : lowerHalf (U.vertex a.1 a.2) = upperHalf (V.vertex b.1 b.2)) :
    Relation.EqvGen (CornerAdj (U.stackVertex V)) (U.lowerSide V a) (U.upperSide V b) := by
  obtain ⟨h₁, h₂, h₃⟩ := FoamBetween.heights_of_lowerHalf_eq (U.isBetween.mem_slab _ _)
    (V.isBetween.mem_slab _ _) h
  have t₁ (e) : U.vertex (U.topSide e).1 (U.topSide e).2 = _ := U.tail_topSide e
  have t₂ (e) : U.vertex (U.topSide e).1 ((U.topSide e).2 + 1) = _ := U.head_topSide e
  have t₃ (e) : V.vertex (V.bottomSide e).1 (V.bottomSide e).2 = _ := V.tail_bottomSide e
  have t₄ (e) : V.vertex (V.bottomSide e).1 ((V.bottomSide e).2 + 1) = _ := V.head_bottomSide e
  have three : ∀ k : Fin 3, k + 1 + 2 = k := by decide
  obtain ⟨e, he | he⟩ := U.isBetween.top_point _ _ h₁
  · refine .trans _ _ _ (eqvGen_lowerSide V (U.isComplex.link_connected a (U.topSide e) ?_))
      (.trans _ _ _ (.rel _ (U.upperSide V ((V.bottomSide e).1, (V.bottomSide e).2 + 1)) ?_)
        (eqvGen_upperSide U (V.isComplex.link_connected _ b ?_)))
    · rw [t₁, he, ← h₁]
    · refine ⟨?_, Or.inr (Or.inl ?_)⟩
      · simp only [stackVertex_castAdd, stackVertex_natAdd, t₁, t₄]
        simp [lowerHalf, upperHalf]
      · simp only [stackVertex_castAdd, stackVertex_natAdd, t₂, t₃, three]
        simp [lowerHalf, upperHalf]
    · rw [t₄, he, h₃, ← h₂]
  · refine .trans _ _ _ (eqvGen_lowerSide V (U.isComplex.link_connected a
        ((U.topSide e).1, (U.topSide e).2 + 1) ?_))
      (.trans _ _ _ (.rel _ (U.upperSide V (V.bottomSide e)) ?_)
        (eqvGen_upperSide U (V.isComplex.link_connected _ b ?_)))
    · rw [t₂, he, ← h₁]
    · refine ⟨?_, Or.inr (Or.inr (Or.inl ?_))⟩
      · simp only [stackVertex_castAdd, stackVertex_natAdd, t₂, t₃]
        simp [lowerHalf, upperHalf]
      · simp only [stackVertex_castAdd, stackVertex_natAdd, t₁, t₄, three]
        simp [lowerHalf, upperHalf]
    · rw [t₃, he, h₃, ← h₂]

theorem isComplex_stack : IsComplex (U.stackVertex V) where
  affineIndependent t := by
    induction t using Fin.addCases with
    | left t =>
      have h := (U.isComplex.affineIndependent t).map' lowerHalfMap fun a b h =>
        lowerHalf_injective (by rwa [lowerHalfMap_apply, lowerHalfMap_apply] at h)
      rw [stackVertex_castAdd]
      simpa only [Function.comp_def, lowerHalfMap_apply] using h
    | right t =>
      have h := (V.isComplex.affineIndependent t).map' upperHalfMap fun a b h =>
        upperHalf_injective (by rwa [upperHalfMap_apply, upperHalfMap_apply] at h)
      rw [stackVertex_natAdd]
      simpa only [Function.comp_def, upperHalfMap_apply] using h
  triangle_injective t t' h := by
    have key : ∀ (t : Fin U.numTriangles) (t' : Fin V.numTriangles),
        Finset.univ.image (U.stackVertex V (Fin.castAdd V.numTriangles t)) ≠
          Finset.univ.image (U.stackVertex V (Fin.natAdd U.numTriangles t')) := fun t t' h => by
      obtain ⟨k, hk⟩ := U.isBetween.exists_inner t
      have hm : U.stackVertex V (Fin.castAdd V.numTriangles t) k ∈
          Finset.univ.image (U.stackVertex V (Fin.natAdd U.numTriangles t')) :=
        h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k)
      obtain ⟨k', -, hk'⟩ := Finset.mem_image.1 hm
      rw [stackVertex_castAdd, stackVertex_natAdd] at hk'
      exact hk.2.ne (FoamBetween.heights_of_lowerHalf_eq (U.isBetween.mem_slab t k)
        (V.isBetween.mem_slab t' k') hk'.symm).1
    induction t using Fin.addCases with
    | left t =>
      induction t' using Fin.addCases with
      | left t' =>
        refine congrArg _ (U.isComplex.triangle_injective
          (Finset.image_injective lowerHalf_injective ?_))
        simpa only [Finset.image_image, Function.comp_def, stackVertex_castAdd] using h
      | right t' => exact absurd h (key t t')
    | right t =>
      induction t' using Fin.addCases with
      | left t' => exact absurd h.symm (key t' t)
      | right t' =>
        refine congrArg _ (V.isComplex.triangle_injective
          (Finset.image_injective upperHalf_injective ?_))
        simpa only [Finset.image_image, Function.comp_def, stackVertex_natAdd] using h
  meet := U.stack_meet V
  sides_le s := by
    induction s using U.stackSide_induction V with
    | lower s =>
      rw [card_sidesAlong_lowerSide]
      split_ifs with h
      · have : (sidesAlong U.vertex s).card = 1 := (U.isBetween.isBoundary_iff s).2 (Or.inr h)
        omega
      · exact U.isComplex.sides_le s
    | upper s =>
      rw [card_sidesAlong_upperSide]
      split_ifs with h
      · have : (sidesAlong V.vertex s).card = 1 := (V.isBetween.isBoundary_iff s).2 (Or.inl h)
        omega
      · exact V.isComplex.sides_le s
  regular_opposite s s' hne he hs := by
    induction s using U.stackSide_induction V with
    | lower s =>
      induction s' using U.stackSide_induction V with
      | lower s' =>
        have he' := (U.edge_lowerSide_inj V).1 he
        have hne' : s ≠ s' := fun h => hne (congrArg _ h)
        have h₁ := U.card_sidesAlong_lowerSide V s
        split_ifs at h₁ with h
        · exact absurd
            (eq_of_isBoundary ((U.isBetween.isBoundary_iff s).2 (Or.inr h)) he').symm hne'
        · rw [tail_lowerSide, head_lowerSide,
            U.isComplex.regular_opposite s s' hne' he' (h₁.symm.trans hs)]
      | upper s' =>
        obtain ⟨e, rfl, rfl⟩ := (U.edge_lowerSide_eq_upperSide V).1 he.symm
        simp [tail_upperSide, head_lowerSide, lowerHalf, upperHalf]
    | upper s =>
      induction s' using U.stackSide_induction V with
      | lower s' =>
        obtain ⟨e, rfl, rfl⟩ := (U.edge_lowerSide_eq_upperSide V).1 he
        simp [head_upperSide, tail_lowerSide, lowerHalf, upperHalf]
      | upper s' =>
        have he' := (U.edge_upperSide_inj V).1 he
        have hne' : s ≠ s' := fun h => hne (congrArg _ h)
        have h₁ := U.card_sidesAlong_upperSide V s
        split_ifs at h₁ with h
        · exact absurd
            (eq_of_isBoundary ((V.isBetween.isBoundary_iff s).2 (Or.inl h)) he').symm hne'
        · rw [tail_upperSide, head_upperSide,
            V.isComplex.regular_opposite s s' hne' he' (h₁.symm.trans hs)]
  singular_parallel s s' he hs := by
    induction s using U.stackSide_induction V with
    | lower s =>
      induction s' using U.stackSide_induction V with
      | lower s' =>
        rw [tail_lowerSide, tail_lowerSide, U.isComplex.singular_parallel s s'
          ((U.edge_lowerSide_inj V).1 he) (isBinding_lowerSide.1 hs)]
      | upper s' =>
        obtain ⟨e, rfl, -⟩ := (U.edge_lowerSide_eq_upperSide V).1 he.symm
        exact absurd (isBinding_lowerSide.1 hs) (U.not_isBinding_topSide e)
    | upper s =>
      induction s' using U.stackSide_induction V with
      | lower s' =>
        obtain ⟨e, -, rfl⟩ := (U.edge_lowerSide_eq_upperSide V).1 he
        exact absurd (isBinding_upperSide.1 hs) (V.not_isBinding_bottomSide e)
      | upper s' =>
        rw [tail_upperSide, tail_upperSide, V.isComplex.singular_parallel s s'
          ((U.edge_upperSide_inj V).1 he) (isBinding_upperSide.1 hs)]
  link_connected a b h := by
    induction a using U.stackSide_induction V with
    | lower a =>
      induction b using U.stackSide_induction V with
      | lower b =>
        rw [stackVertex_castAdd, stackVertex_castAdd] at h
        exact eqvGen_lowerSide V (U.isComplex.link_connected a b (lowerHalf_injective h))
      | upper b =>
        rw [stackVertex_castAdd, stackVertex_natAdd] at h
        exact U.eqvGen_lowerSide_upperSide V h
    | upper a =>
      induction b using U.stackSide_induction V with
      | lower b =>
        rw [stackVertex_castAdd, stackVertex_natAdd] at h
        exact (U.eqvGen_lowerSide_upperSide V h.symm).symm
      | upper b =>
        rw [stackVertex_natAdd, stackVertex_natAdd] at h
        exact eqvGen_upperSide U (V.isComplex.link_connected a b (upperHalf_injective h))
  singular_out s s' hs hs' h := by
    induction s using U.stackSide_induction V with
    | lower s =>
      induction s' using U.stackSide_induction V with
      | lower s' =>
        rw [tail_lowerSide, tail_lowerSide] at h
        rw [head_lowerSide, head_lowerSide, U.isComplex.singular_out s s'
          (isBinding_lowerSide.1 hs) (isBinding_lowerSide.1 hs') (lowerHalf_injective h)]
      | upper s' =>
        rw [tail_lowerSide, tail_upperSide] at h
        exact absurd h
          (U.tail_ne_of_isBinding V (isBinding_lowerSide.1 hs) (isBinding_upperSide.1 hs'))
    | upper s =>
      induction s' using U.stackSide_induction V with
      | lower s' =>
        rw [tail_lowerSide, tail_upperSide] at h
        exact absurd h.symm
          (U.tail_ne_of_isBinding V (isBinding_lowerSide.1 hs') (isBinding_upperSide.1 hs))
      | upper s' =>
        rw [tail_upperSide, tail_upperSide] at h
        rw [head_upperSide, head_upperSide, V.isComplex.singular_out s s'
          (isBinding_upperSide.1 hs) (isBinding_upperSide.1 hs') (upperHalf_injective h)]
  singular_in s s' hs hs' h := by
    induction s using U.stackSide_induction V with
    | lower s =>
      induction s' using U.stackSide_induction V with
      | lower s' =>
        rw [head_lowerSide, head_lowerSide] at h
        rw [tail_lowerSide, tail_lowerSide, U.isComplex.singular_in s s'
          (isBinding_lowerSide.1 hs) (isBinding_lowerSide.1 hs') (lowerHalf_injective h)]
      | upper s' =>
        rw [head_lowerSide, head_upperSide] at h
        exact absurd h
          (U.head_ne_of_isBinding V (isBinding_lowerSide.1 hs) (isBinding_upperSide.1 hs'))
    | upper s =>
      induction s' using U.stackSide_induction V with
      | lower s' =>
        rw [head_lowerSide, head_upperSide] at h
        exact absurd h.symm
          (U.head_ne_of_isBinding V (isBinding_lowerSide.1 hs') (isBinding_upperSide.1 hs))
      | upper s' =>
        rw [head_upperSide, head_upperSide] at h
        rw [tail_upperSide, tail_upperSide, V.isComplex.singular_in s s'
          (isBinding_upperSide.1 hs) (isBinding_upperSide.1 hs') (upperHalf_injective h)]

theorem isBetween_stack : IsBetween (U.stackVertex V) Γ₀ Γ₂ :=
  have low : ∀ {x : Space} {v : ℝ × ℝ}, lowerHalf x = (v, 0) ↔ x = (v, 0) := fun {x v} => by
    rw [← lowerHalf_injective.eq_iff (a := x)]
    simp [lowerHalf]
  have high : ∀ {x : Space} {v : ℝ × ℝ}, upperHalf x = (v, 1) ↔ x = (v, 1) := fun {x v} => by
    rw [← upperHalf_injective.eq_iff (a := x)]
    norm_num [upperHalf]
  have not_low : ∀ {t k}, (upperHalf (V.vertex t k)).2 ≠ 0 := fun {t k} h => by
    simp only [upperHalf] at h
    linarith [(V.isBetween.mem_slab t k).1]
  have not_high : ∀ {t k}, (lowerHalf (U.vertex t k)).2 ≠ 1 := fun {t k} h => by
    simp only [lowerHalf] at h
    linarith [(U.isBetween.mem_slab t k).2]
  { mem_slab := fun t k => by
      induction t using Fin.addCases with
      | left t =>
        have h := U.isBetween.mem_slab t k
        simp only [stackVertex_castAdd, lowerHalf, Set.mem_Icc] at h ⊢
        constructor <;> linarith [h.1, h.2]
      | right t =>
        have h := V.isBetween.mem_slab t k
        simp only [stackVertex_natAdd, upperHalf, Set.mem_Icc] at h ⊢
        constructor <;> linarith [h.1, h.2]
    exists_inner := fun t => by
      induction t using Fin.addCases with
      | left t =>
        obtain ⟨k, hk⟩ := U.isBetween.exists_inner t
        refine ⟨k, ?_⟩
        simp only [stackVertex_castAdd, lowerHalf, Set.mem_Ioo] at hk ⊢
        constructor <;> linarith [hk.1, hk.2]
      | right t =>
        obtain ⟨k, hk⟩ := V.isBetween.exists_inner t
        refine ⟨k, ?_⟩
        simp only [stackVertex_natAdd, upperHalf, Set.mem_Ioo] at hk ⊢
        constructor <;> linarith [hk.1, hk.2]
    isBoundary_iff := fun s => by
      induction s using U.stackSide_induction V with
      | lower s =>
        have h₁ := U.card_sidesAlong_lowerSide V s
        have h₂ := U.isBetween.isBoundary_iff s
        have h₃ : (lowerHalf (tail U.vertex s)).2 ≠ 1 := not_high
        have h₄ : ∀ x : Space, (lowerHalf x).2 = 0 ↔ x.2 = 0 := fun x => by simp [lowerHalf]
        unfold IsBoundary at h₂ ⊢
        rw [tail_lowerSide, head_lowerSide, h₁, h₄, h₄]
        split_ifs with h
        · simp [h₂.2 (Or.inr h), h₃, h.1]
        · simp [h₂, h₃, h]
      | upper s =>
        have h₁ := U.card_sidesAlong_upperSide V s
        have h₂ := V.isBetween.isBoundary_iff s
        have h₃ : (upperHalf (tail V.vertex s)).2 ≠ 0 := not_low
        have h₄ : ∀ x : Space, (upperHalf x).2 = 1 ↔ x.2 = 1 := fun x => by
          simp only [upperHalf]
          constructor <;> intro <;> linarith
        unfold IsBoundary at h₂ ⊢
        rw [tail_upperSide, head_upperSide, h₁, h₄, h₄]
        split_ifs with h
        · simp [h₂.2 (Or.inl h), h₃, h.1]
        · simp [h₂, h₃, h]
    bottom_side := fun v w => by
      rw [← U.isBetween.bottom_side]
      refine ⟨fun ⟨s, h₁, h₂⟩ => ?_, fun ⟨s, h₁, h₂⟩ => ⟨U.lowerSide V s, ?_⟩⟩
      · induction s using U.stackSide_induction V with
        | lower s =>
          rw [tail_lowerSide, low] at h₁
          rw [head_lowerSide, low] at h₂
          exact ⟨s, h₁, h₂⟩
        | upper s =>
          rw [tail_upperSide] at h₁
          exact absurd (congrArg Prod.snd h₁) not_low
      · rw [tail_lowerSide, head_lowerSide, low, low]
        exact ⟨h₁, h₂⟩
    top_side := fun v w => by
      rw [← V.isBetween.top_side]
      refine ⟨fun ⟨s, h₁, h₂⟩ => ?_, fun ⟨s, h₁, h₂⟩ => ⟨U.upperSide V s, ?_⟩⟩
      · induction s using U.stackSide_induction V with
        | lower s =>
          rw [tail_lowerSide] at h₁
          exact absurd (congrArg Prod.snd h₁) not_high
        | upper s =>
          rw [tail_upperSide, high] at h₁
          rw [head_upperSide, high] at h₂
          exact ⟨s, h₁, h₂⟩
      · rw [tail_upperSide, head_upperSide, high, high]
        exact ⟨h₁, h₂⟩
    bottom_point := fun t k h => by
      induction t using Fin.addCases with
      | left t =>
        simp only [stackVertex_castAdd, lowerHalf, div_eq_zero_iff, OfNat.ofNat_ne_zero,
          or_false] at h ⊢
        exact U.isBetween.bottom_point t k h
      | right t =>
        rw [stackVertex_natAdd] at h
        exact absurd h not_low
    top_point := fun t k h => by
      induction t using Fin.addCases with
      | left t =>
        rw [stackVertex_castAdd] at h
        exact absurd h not_high
      | right t =>
        simp only [stackVertex_natAdd, upperHalf] at h ⊢
        exact V.isBetween.top_point t k (by linarith)
    singular_inner := fun s s' hs hs' h => by
      induction s using U.stackSide_induction V with
      | lower s =>
        rw [head_lowerSide] at h ⊢
        have h₁ : (head U.vertex s).2 ∈ Set.Ioc (0 : ℝ) 1 := by
          induction s' using U.stackSide_induction V with
          | lower s' =>
            rw [tail_lowerSide] at h
            have := U.isBetween.singular_inner s s' (isBinding_lowerSide.1 hs)
              (isBinding_lowerSide.1 hs') (lowerHalf_injective h)
            exact ⟨this.1, this.2.le⟩
          | upper s' =>
            rw [tail_upperSide] at h
            rw [(FoamBetween.heights_of_lowerHalf_eq (U.height_head s) (V.height_tail s') h).1]
            exact ⟨one_pos, le_rfl⟩
        simp only [lowerHalf, Set.mem_Ioo]
        constructor <;> linarith [h₁.1, h₁.2]
      | upper s =>
        rw [head_upperSide] at h ⊢
        have h₁ : (head V.vertex s).2 ∈ Set.Ico (0 : ℝ) 1 := by
          induction s' using U.stackSide_induction V with
          | lower s' =>
            rw [tail_lowerSide] at h
            rw [(FoamBetween.heights_of_lowerHalf_eq (U.height_tail s') (V.height_head s)
              h.symm).2.1]
            exact ⟨le_rfl, one_pos⟩
          | upper s' =>
            rw [tail_upperSide] at h
            have := V.isBetween.singular_inner s s' (isBinding_upperSide.1 hs)
              (isBinding_upperSide.1 hs') (upperHalf_injective h)
            exact ⟨this.1.le, this.2⟩
        simp only [upperHalf, Set.mem_Ioo]
        constructor <;> linarith [h₁.1, h₁.2] }

/-- The composite of a foam from `Γ₀` to `Γ₁` and a foam from `Γ₁` to `Γ₂`: the first is squeezed
into the lower half of the slab and the second into the upper half. -/
noncomputable def stack : Foam Γ₀ Γ₂ where
  numTriangles := U.numTriangles + V.numTriangles
  vertex := U.stackVertex V
  dots := Fin.append U.dots V.dots
  isComplex := U.isComplex_stack V
  isBetween := U.isBetween_stack V

end Foam

end KhovanovFoam
