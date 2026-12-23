/-
Diagrams drawn on the integer lattice with crossings in squares of side four.
-/
import Canon.FoamCategories.Lasagna.MoveMaps
import Canon.Lemmas.LinkPoly.FoamEvaluation.ExampleDiagrams

/-!
# Pictures on the lattice

A picture is a list of segments with integer ends and a list of squares of side four, the first
segments being the diagonals of the squares.  When a criterion that is computed holds, it is a
drawn diagram with a crossing in each square; the points of its ladders are again integer points.

* `FloerLinks.hull_inter_hull_subset`: hulls parted by a linear form.
* `FloerLinks.Lattice.IsPicture`: the criterion.
* `FloerLinks.Lattice.diagram`: the diagram.
* `FloerLinks.Lattice.node_diagram`: the points of its ladders.
-/

open GlFoam GlFoam.Witness

namespace FloerLinks

/-- Two hulls parted by a linear form, with the points of the first on the line among those of
the second, meet in the hull of those. -/
theorem hull_inter_hull_subset {V : Type*} [AddCommGroup V] [Module ℝ V] {A B : Set V}
    (f : V →ₗ[ℝ] ℝ) (m : ℝ) (hA : ∀ a ∈ A, f a ≤ m) (hB : ∀ b ∈ B, m ≤ f b) :
    convexHull ℝ A ∩ convexHull ℝ B ⊆ convexHull ℝ {a ∈ A | f a = m} := by
  classical
  rintro x ⟨hxA, hxB⟩
  have hx : f x = m := le_antisymm
    (convexHull_min hA (convex_halfSpace_le f.isLinear m) hxA)
    (convexHull_min hB (convex_halfSpace_ge f.isLinear m) hxB)
  rw [convexHull_eq] at hxA
  obtain ⟨ι, t, w, z, hw₀, hw₁, hz, rfl⟩ := hxA
  rw [← t.centerMass_filter_ne_zero (w := w) z]
  refine Finset.centerMass_mem_convexHull _ (fun i hi => hw₀ i (Finset.filter_subset _ _ hi))
    (by rw [Finset.sum_filter_ne_zero, hw₁]; exact one_pos) fun i hi => ?_
  obtain ⟨hi, hne⟩ := Finset.mem_filter.1 hi
  have hsum : ∑ j ∈ t, w j * (m - f (z j)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw₁, one_mul]
    rw [Finset.centerMass_eq_of_sum_1 _ _ hw₁, map_sum] at hx
    simp only [map_smul, smul_eq_mul] at hx
    exact sub_eq_zero.2 hx.symm
  have := (Finset.sum_eq_zero_iff_of_nonneg fun j hj =>
    mul_nonneg (hw₀ j hj) (sub_nonneg.2 (hA _ (hz j hj)))).1 hsum i hi
  exact ⟨hz i hi, by linarith [(mul_eq_zero.1 this).resolve_left hne]⟩

namespace Lattice

/-- The corners of a square of side four: lower left, lower right, upper right and upper left. -/
def square (o : ℤ × ℤ) : List (ℤ × ℤ) :=
  [o, (o.1 + 4, o.2), (o.1 + 4, o.2 + 4), (o.1, o.2 + 4)]

/-- The two diagonals of a square, from the lower left and from the lower right. -/
def diagonals (o : ℤ × ℤ) : List ((ℤ × ℤ) × ℤ × ℤ) :=
  [(o, (o.1 + 4, o.2 + 4)), ((o.1 + 4, o.2), (o.1, o.2 + 4))]

/-- The linear forms that are tried. -/
def forms : List (ℤ × ℤ) :=
  [(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1), (1, -1), (-1, 1)]

/-- The greatest value of a form at some points. -/
def top (t : ℤ × ℤ) (z : ℤ × ℤ) (K : List (ℤ × ℤ)) : ℤ :=
  K.foldr (fun w m => max (t.1 * w.1 + t.2 * w.2) m) (t.1 * z.1 + t.2 * z.2)

/-- A form parts the hull of some points from a segment, common ends aside. -/
def Parted (z : ℤ × ℤ) (K : List (ℤ × ℤ)) (P Q : ℤ × ℤ) : Prop :=
  ∃ t ∈ forms, OutsideBox (z :: K) P Q t.1 t.2 (top t z K)

instance (z : ℤ × ℤ) (K : List (ℤ × ℤ)) (P Q : ℤ × ℤ) : Decidable (Parted z K P Q) := by
  unfold Parted; infer_instance

/-- The segments with the given squares: the diagonals, then the others. -/
def segments (B : List (ℤ × ℤ)) (L : List ((ℤ × ℤ) × ℤ × ℤ)) : List ((ℤ × ℤ) × ℤ × ℤ) :=
  B.flatMap diagonals ++ L

/-- The length of the diagonals. -/
theorem length_flatMap_diagonals (B : List (ℤ × ℤ)) :
    (B.flatMap diagonals).length = 2 * B.length := by
  induction B with
  | nil => rfl
  | cons o B ih =>
    simp only [List.flatMap_cons, List.length_append, ih, List.length_cons, diagonals]
    simp
    omega

variable (B : List (ℤ × ℤ)) (L : List ((ℤ × ℤ) × ℤ × ℤ))

/-- The number of the diagonal from the lower left (`true`) or lower right of a square. -/
def strandIndex (x : Fin B.length × Bool) : Fin (segments B L).length :=
  ⟨2 * x.1.val + (bif x.2 then 0 else 1), by
    have h := x.1.isLt
    rw [segments, List.length_append, length_flatMap_diagonals]
    cases x.2 <;> simp only [cond_true, cond_false] <;> omega⟩

/-- A segment. -/
def seg (e : Fin (segments B L).length) : (ℤ × ℤ) × ℤ × ℤ :=
  (segments B L).get e

/-- **The criterion.**  The segments follow one another in cycles, meet as they may, and the
squares are clear of the other segments and of one another. -/
structure IsPicture : Prop where
  /-- Different segments start at different points. -/
  tail_injective : ∀ e e', (seg B L e).1 = (seg B L e').1 → e = e'
  /-- Different segments end at different points. -/
  head_injective : ∀ e e', (seg B L e).2 = (seg B L e').2 → e = e'
  /-- A segment starts where each ends. -/
  exists_next : ∀ e, ∃ e', (seg B L e').1 = (seg B L e).2
  /-- A segment ends where each starts. -/
  exists_prev : ∀ e, ∃ e', (seg B L e').2 = (seg B L e).1
  /-- No segment is a point. -/
  ne : ∀ e, (seg B L e).1 ≠ (seg B L e).2
  /-- The diagonals are where they are said to be. -/
  strand : ∀ x, seg B L (strandIndex B L x) =
    bif x.2 then (B.get x.1, ((B.get x.1).1 + 4, (B.get x.1).2 + 4))
    else (((B.get x.1).1 + 4, (B.get x.1).2), ((B.get x.1).1, (B.get x.1).2 + 4))
  /-- Segments that do not cross meet as they may. -/
  meet : ∀ e e', e < e' →
    (∃ c, e = strandIndex B L (c, true) ∧ e' = strandIndex B L (c, false)) ∨
      Apart (seg B L e).1 (seg B L e).2 (seg B L e').1 (seg B L e').2 ∨
      Parted (seg B L e).1 [(seg B L e).2] (seg B L e').1 (seg B L e').2 ∨
      Parted (seg B L e').1 [(seg B L e').2] (seg B L e).1 (seg B L e).2
  /-- The other segments stay off a square. -/
  quad_edge : ∀ c e, e ≠ strandIndex B L (c, true) → e ≠ strandIndex B L (c, false) →
    Parted (B.get c) (square (B.get c)) (seg B L e).1 (seg B L e).2
  /-- Two squares have at most a corner in common. -/
  quad_quad : ∀ c c', c ≠ c' → ∃ t ∈ forms,
    (∀ z ∈ square (B.get c),
      t.1 * z.1 + t.2 * z.2 ≤ top t (B.get c) (square (B.get c))) ∧
    (∀ z ∈ square (B.get c'),
      top t (B.get c) (square (B.get c)) ≤ t.1 * z.1 + t.2 * z.2) ∧
    ∀ z ∈ square (B.get c'), t.1 * z.1 + t.2 * z.2 = top t (B.get c) (square (B.get c)) →
      z ∈ square (B.get c) ∧ ∀ w ∈ square (B.get c'),
        t.1 * w.1 + t.2 * w.2 = top t (B.get c) (square (B.get c)) → w = z

variable {B L}

/-- Segments that are parted meet at most at common ends. -/
theorem segment_meet_of_parted {P Q R S : ℤ × ℤ} (h : Parted P [Q] R S) :
    segment ℝ (intPoint P) (intPoint Q) ∩ segment ℝ (intPoint R) (intPoint S) ⊆
      ({intPoint P, intPoint Q} : Set (ℝ × ℝ)) ∩ {intPoint R, intPoint S} := by
  obtain ⟨t, -, ht⟩ := h
  have hK : intPoint '' {z | z ∈ ([P, Q] : List (ℤ × ℤ))} = {intPoint P, intPoint Q} := by
    ext x; simp [eq_comm]
  have := hull_inter_segment_of_outside ht
  rwa [hK, convexHull_pair] at this

/-- Different diagonals have different numbers. -/
theorem strandIndex_injective : Function.Injective (strandIndex B L) := by
  rintro ⟨c, l⟩ ⟨c', l'⟩ h
  have h' := congrArg Fin.val h
  cases l <;> cases l' <;> simp only [strandIndex, cond_true, cond_false] at h' <;>
    first
    | omega
    | simp only [Prod.mk.injEq, and_true]; exact Fin.ext (by omega)

/-- The ends of the two diagonals of a square are its corners, in either order. -/
theorem ends_eq (h : IsPicture B L) (c : Fin B.length) (b : Bool) :
    ({intPoint (seg B L (strandIndex B L (c, b))).1,
      intPoint (seg B L (strandIndex B L (c, b))).2,
      intPoint (seg B L (strandIndex B L (c, !b))).1,
      intPoint (seg B L (strandIndex B L (c, !b))).2} : Set (ℝ × ℝ)) =
      intPoint '' {z | z ∈ square (B.get c)} := by
  ext x
  cases b <;> simp [h.strand, square, eq_comm] <;> tauto

/-- The same with the first corner repeated. -/
theorem image_cons_square (o : ℤ × ℤ) :
    intPoint '' {z | z ∈ o :: square o} = intPoint '' {z | z ∈ square o} := by
  ext x; simp [square]

variable (B L) in
/-- **The diagram of a picture.**  Its crossings are in the squares, and the diagonal from the
lower left passes over exactly where `pos` says so. -/
noncomputable abbrev diagram (pos : Fin B.length → Bool) (h : IsPicture B L) :
    DrawnDiagram where
  numEdges := (segments B L).length
  tail e := intPoint (seg B L e).1
  head e := intPoint (seg B L e).2
  colour _ := 1
  colour_pos _ := one_pos
  tail_ne_head e := intPoint_injective.ne (h.ne e)
  existsUnique_next e := by
    obtain ⟨e', he⟩ := h.exists_next e
    exact ⟨e', congrArg intPoint he,
      fun f hf => h.tail_injective f e' ((intPoint_injective hf).trans he.symm)⟩
  existsUnique_prev e := by
    obtain ⟨e', he⟩ := h.exists_prev e
    exact ⟨e', congrArg intPoint he,
      fun f hf => h.head_injective f e' ((intPoint_injective hf).trans he.symm)⟩
  colour_next _ _ _ := rfl
  numCrossings := B.length
  overEdge c := strandIndex B L (c, pos c)
  underEdge c := strandIndex B L (c, !pos c)
  crossing_injective := by
    rintro (c | c) (c' | c') e <;> have e' := strandIndex_injective e <;>
      simp only [Prod.mk.injEq] at e' <;> obtain ⟨rfl, e''⟩ := e' <;>
        first | rfl | (cases hp : pos c <;> simp [hp] at e'')
  crosses c := by
    refine ⟨?_, intPoint ((B.get c).1 + 2, (B.get c).2 + 2), ?_, ?_⟩
    · cases hp : pos c <;> norm_num [h.strand, det2, intPoint]
    all_goals
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      cases hp : pos c <;> simp [h.strand, intPoint] <;> constructor <;> ring
  meet := by
    have key : ∀ e e', e < e' →
        (∀ c, ¬(strandIndex B L (c, pos c) = e ∧ strandIndex B L (c, !pos c) = e') ∧
          ¬(strandIndex B L (c, pos c) = e' ∧ strandIndex B L (c, !pos c) = e)) →
        segment ℝ (intPoint (seg B L e).1) (intPoint (seg B L e).2) ∩
          segment ℝ (intPoint (seg B L e').1) (intPoint (seg B L e').2) ⊆
          ({intPoint (seg B L e).1, intPoint (seg B L e).2} : Set (ℝ × ℝ)) ∩
            {intPoint (seg B L e').1, intPoint (seg B L e').2} := by
      intro e e' hlt hc
      rcases h.meet e e' hlt with ⟨c, rfl, rfl⟩ | h' | h' | h'
      · cases hp : pos c
        · exact ((hc c).2 ⟨by rw [hp], by rw [hp]; rfl⟩).elim
        · exact ((hc c).1 ⟨by rw [hp], by rw [hp]; rfl⟩).elim
      · exact segment_meet_of_apart h'
      · exact segment_meet_of_parted h'
      · rw [Set.inter_comm (segment ℝ _ _), Set.inter_comm ({intPoint _, intPoint _} : Set (ℝ × ℝ))]
        exact segment_meet_of_parted h'
    intro e e' hne hc
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact key e e' hlt hc
    · rw [Set.inter_comm (segment ℝ _ _), Set.inter_comm ({intPoint _, intPoint _} : Set (ℝ × ℝ))]
      exact key e' e hlt fun c => ⟨(hc c).2, (hc c).1⟩
  quad_edge c e h₁ h₂ := by
    obtain ⟨t, -, ht⟩ := h.quad_edge c e (by cases hp : pos c <;> simp_all)
      (by cases hp : pos c <;> simp_all)
    have := hull_inter_segment_of_outside ht
    rwa [image_cons_square, ← ends_eq h c (pos c)] at this
  quad_quad c c' hne := by
    obtain ⟨t, -, hK, hK', hz⟩ := h.quad_quad c c' hne
    rw [ends_eq h c, ends_eq h c']
    set m := top t (B.get c) (square (B.get c))
    let f : ℝ × ℝ →ₗ[ℝ] ℝ := (t.1 : ℝ) • LinearMap.fst ℝ ℝ ℝ + (t.2 : ℝ) • LinearMap.snd ℝ ℝ ℝ
    have hf : ∀ z, f (intPoint z) = ((t.1 * z.1 + t.2 * z.2 : ℤ) : ℝ) := fun z => by
      simp [f, intPoint]
    have hA : ∀ a ∈ intPoint '' {z | z ∈ square (B.get c)}, f a ≤ m := by
      rintro _ ⟨z, hz', rfl⟩; rw [hf]; exact_mod_cast hK z hz'
    have hB : ∀ a ∈ intPoint '' {z | z ∈ square (B.get c')}, (m : ℝ) ≤ f a := by
      rintro _ ⟨z, hz', rfl⟩; rw [hf]; exact_mod_cast hK' z hz'
    intro x hx
    have h₂ := hull_inter_hull_subset (-f) (-(m : ℝ)) (fun b hb => neg_le_neg (hB b hb))
      (fun a ha => neg_le_neg (hA a ha)) ⟨hx.2, hx.1⟩
    obtain ⟨_, ⟨z, hzc, rfl⟩, hzm⟩ := convexHull_nonempty_iff.1 ⟨x, h₂⟩
    rw [LinearMap.neg_apply, neg_inj, hf] at hzm
    obtain ⟨hzK, hone⟩ := hz z hzc (by exact_mod_cast hzm)
    have hx' : x = intPoint z := by
      refine Set.mem_singleton_iff.1 (convexHull_min ?_ (convex_singleton _) h₂)
      rintro _ ⟨⟨w, hw, rfl⟩, hwm⟩
      rw [LinearMap.neg_apply, neg_inj, hf] at hwm
      rw [hone w hw (by exact_mod_cast hwm)]
      rfl
    subst hx'
    exact ⟨⟨z, hzK, rfl⟩, ⟨z, hzc, rfl⟩⟩

/-- A crossing is positive exactly if the diagonal from the lower left is on top. -/
theorem isPositive_diagram {pos : Fin B.length → Bool} (h : IsPicture B L)
    (c : Fin B.length) : (diagram B L pos h).IsPositive c ↔ pos c = true := by
  unfold DrawnDiagram.IsPositive
  cases hp : pos c <;> simp [hp, h.strand, det2, intPoint]

/-- The four inner points of a square: halfway between corners and centre. -/
def innerNode (o : ℤ × ℤ) : Fin 8 → ℤ × ℤ :=
  ![o, (o.1 + 4, o.2), (o.1 + 4, o.2 + 4), (o.1, o.2 + 4), (o.1 + 1, o.2 + 1),
    (o.1 + 3, o.2 + 1), (o.1 + 3, o.2 + 3), (o.1 + 1, o.2 + 3)]

/-- The diagonal from the lower left is the left strand, the other one the right. -/
theorem strand_diagram {pos : Fin B.length → Bool} (h : IsPicture B L) (c : Fin B.length) :
    (diagram B L pos h).leftStrand c = strandIndex B L (c, true) ∧
      (diagram B L pos h).rightStrand c = strandIndex B L (c, false) := by
  unfold DrawnDiagram.leftStrand DrawnDiagram.rightStrand
  simp only [isPositive_diagram h c]
  cases hp : pos c <;> simp

/-- **The points of the ladders.** -/
theorem node_diagram {pos : Fin B.length → Bool} (h : IsPicture B L) (c : Fin B.length)
    (k : Fin 8) : (diagram B L pos h).node c k = intPoint (innerNode (B.get c) k) := by
  obtain ⟨h₁, h₂⟩ := strand_diagram (pos := pos) h c
  rw [DrawnDiagram.node, h₁, h₂]
  show ladderNode (intPoint _) (intPoint _) (intPoint _) (intPoint _) k = _
  rw [h.strand, h.strand]
  fin_cases k <;>
    simp [ladderNode, ladderCentre, halfway, innerNode, intPoint] <;> constructor <;> ring

end Lattice

end FloerLinks
