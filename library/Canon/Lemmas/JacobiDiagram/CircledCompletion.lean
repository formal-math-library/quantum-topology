import Canon.Lemmas.JacobiDiagram.CircledDegree
import Canon.Lemmas.JacobiDiagram.SpaceForms

/-!
# The space of Jacobi diagrams with trivial dashed circles inside its completion

An element of `CircledJacobiSpace R X Y` has finitely many components, one in each degree, and
it is their sum. The family of its components is therefore an element of the completion
`CircledJacobiSpace.Completion R X Y`, and sending an element to this family is an injective
linear map, whose values have finitely many components that are not zero.

Forgetting the trivial dashed circles and adding `c` of them are linear maps between the space
and the space of Jacobi diagrams that keep the degree.

The completion is bigger. The diagram of `n` chords side by side on a component of the skeleton
has degree `n` and its class is not zero, since the form that counts the diagrams without
trivalent vertex and with `2 n` univalent ones is `1` on it; the series of these diagrams has a
component that is not zero in every degree.
-/

noncomputable section

namespace JacobiDiagram

/-- The foot joined to the foot number `t` in the diagram of `n` chords side by side: the feet
`2 i` and `2 i + 1` are joined for `i < n`, and the feet from `2 n` on are not in use. -/
def chordMate (n t : ℕ) : ℕ :=
  if t < 2 * n then (if t % 2 = 0 then t + 1 else t - 1) else t

theorem chordMate_chordMate (n t : ℕ) : chordMate n (chordMate n t) = t := by
  unfold chordMate
  split_ifs <;> omega

theorem chordMate_eq_self (n t : ℕ) : chordMate n t = t ↔ ¬ t < 2 * n := by
  unfold chordMate
  split_ifs <;> omega

variable {X : TangleSkeleton} (Y : Type*)

/-- The feet `0, 1, …, m - 1` on the component `j` of the skeleton. -/
def feetBelow (j : Fin X.circles ⊕ Fin X.arcs) (m : ℕ) : Finset (HalfEdge X Y) :=
  (Finset.range m).map ⟨HalfEdge.foot j, fun _ _ h => (HalfEdge.foot.inj h).2⟩

variable {Y}

theorem mem_feetBelow {j : Fin X.circles ⊕ Fin X.arcs} {m : ℕ} {e : HalfEdge X Y} :
    e ∈ feetBelow Y j m ↔ ∃ t < m, e = .foot j t := by
  rw [feetBelow, Finset.mem_map]
  exact ⟨fun ⟨t, ht, h⟩ => ⟨t, Finset.mem_range.1 ht, h.symm⟩,
    fun ⟨t, ht, h⟩ => ⟨t, Finset.mem_range.2 ht, h.symm⟩⟩

variable (Y)

/-- The diagram of `n` chords side by side on the component `j` of the skeleton: its half-edges
are the feet `0, 1, …, 2 n - 1` on this component, and the chord number `i` joins the feet `2 i`
and `2 i + 1`. -/
def chordUnion (j : Fin X.circles ⊕ Fin X.arcs) (n : ℕ) : JacobiDiagram X Y where
  ends := feetBelow Y j (2 * n)
  pair
    | .foot k t => if k = j then .foot k (chordMate n t) else .foot k t
    | e => e
  pair_pair
    | .foot k t => by
      by_cases h : k = j
      · simp only [h, if_true, chordMate_chordMate]
      · simp only [h, if_false]
    | .inner .. | .leg .. => rfl
  pair_eq_self
    | .foot k t => by
      rw [mem_feetBelow]
      by_cases h : k = j
      · subst h
        simp [chordMate_eq_self]
      · simp [h]
    | .inner .. | .leg .. => by simp [mem_feetBelow]
  inner_mem _ _ _ h := by simp [mem_feetBelow] at h

/-- The diagram of `n` chords side by side has no trivalent vertex and `2 n` feet. -/
theorem isStruts_chordUnion (j : Fin X.circles ⊕ Fin X.arcs) (n : ℕ) :
    (chordUnion Y j n).IsStruts (2 * n) := by
  refine ⟨fun e he => ?_, ?_⟩
  · obtain ⟨t, -, rfl⟩ := mem_feetBelow.1 he
    rfl
  · exact (Finset.card_map _).trans (Finset.card_range _)

/-- The diagram of `n` chords side by side has degree `n`. -/
theorem degree_chordUnion (j : Fin X.circles ⊕ Fin X.arcs) (n : ℕ) :
    (chordUnion Y j n).degree = n := by
  have h := isStruts_chordUnion Y j n
  have h1 : (chordUnion Y j n).ends.filter (·.isInner) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun e he => by rw [h.1 e he]; exact Bool.false_ne_true
  have h2 : (chordUnion Y j n).ends.filter (!·.isInner) = (chordUnion Y j n).ends :=
    Finset.filter_eq_self.2 fun e he => by rw [h.1 e he]; rfl
  rw [degree, h1, h2, h.2, Finset.card_empty, Nat.zero_div, zero_add,
    Nat.mul_div_cancel_left n two_pos]

/-- Over a nontrivial ring the class of the diagram of `n` chords side by side in the space of
Jacobi diagrams is not zero: the strut form of order `2 n` is `1` on it. -/
theorem mk_chordUnion_ne_zero (R : Type*) [CommRing R] [Nontrivial R]
    (j : Fin X.circles ⊕ Fin X.arcs) (n : ℕ) :
    (Submodule.Quotient.mk (.single (chordUnion Y j n) 1) : JacobiSpace R X Y) ≠ 0 := by
  intro h
  have h1 := congrArg (JacobiSpace.strutFunctional R X Y (2 * n)) h
  rw [JacobiSpace.strutFunctional_mk, strutWeight_of_isStruts (isStruts_chordUnion Y j n),
    map_zero, Int.cast_one] at h1
  exact one_ne_zero h1

end JacobiDiagram

namespace CircledJacobiSpace

variable {R : Type*} [CommRing R] {X : TangleSkeleton} {Y : Type*}

/-- An element of the space has finitely many components that are not zero, and it is their
sum. -/
theorem exists_finset_sum_degreeProjection (x : CircledJacobiSpace R X Y) :
    ∃ s : Finset ℕ, (∀ n ∉ s, degreeProjection R X Y n x = 0) ∧
      ∑ n ∈ s, degreeProjection R X Y n x = x := by
  classical
  induction x using induction_on with
  | zero => exact ⟨∅, fun n _ => map_zero _, by rw [Finset.sum_empty]⟩
  | add x y hx hy =>
    obtain ⟨s, hs, hsx⟩ := hx
    obtain ⟨t, ht, hty⟩ := hy
    refine ⟨s ∪ t, fun n hn => ?_, ?_⟩
    · rw [map_add, hs n fun h => hn (Finset.mem_union_left _ h),
        ht n fun h => hn (Finset.mem_union_right _ h), add_zero]
    · simp only [map_add]
      rw [Finset.sum_add_distrib,
        ← Finset.sum_subset Finset.subset_union_left fun n _ hn => hs n hn,
        ← Finset.sum_subset Finset.subset_union_right fun n _ hn => ht n hn, hsx, hty]
  | smul a x hx =>
    obtain ⟨s, hs, hsx⟩ := hx
    refine ⟨s, fun n hn => by rw [map_smul, hs n hn, smul_zero], ?_⟩
    simp only [map_smul]
    rw [← Finset.smul_sum, hsx]
  | diagram D c =>
    refine ⟨{D.degree}, fun n hn => ?_, ?_⟩
    · rw [degreeProjection_diagram,
        if_neg fun h => hn (by rw [h]; exact Finset.mem_singleton_self n)]
    · rw [Finset.sum_singleton, degreeProjection_diagram, if_pos rfl]

variable (R X Y)

/-- The family of the components of an element of the space, as an element of its
completion. -/
def toCompletion : CircledJacobiSpace R X Y →ₗ[R] Completion R X Y :=
  LinearMap.pi fun n =>
    (degreeProjection R X Y n).codRestrict (gradedPart R X Y n) (degreeProjection_mem n)

variable {R X Y}

theorem toCompletion_apply (x : CircledJacobiSpace R X Y) (n : ℕ) :
    (toCompletion R X Y x n : CircledJacobiSpace R X Y) = degreeProjection R X Y n x :=
  rfl

/-- The space lies in its completion: an element is determined by its components. -/
theorem toCompletion_injective : Function.Injective (toCompletion R X Y) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨s, -, hs⟩ := exists_finset_sum_degreeProjection x
  rw [← hs]
  refine Finset.sum_eq_zero fun n _ => ?_
  rw [← toCompletion_apply, hx]
  rfl

/-- The family of the components of an element of the space has finitely many components that
are not zero. -/
theorem finite_setOf_toCompletion_ne_zero (x : CircledJacobiSpace R X Y) :
    {n : ℕ | (toCompletion R X Y x n : CircledJacobiSpace R X Y) ≠ 0}.Finite := by
  obtain ⟨s, hs, -⟩ := exists_finset_sum_degreeProjection x
  refine s.finite_toSet.subset fun n hn => ?_
  by_contra h
  exact hn (hs n h)

/-- The diagram of `n` chords side by side with any number of trivial dashed circles lies in
the part of degree `n`. -/
theorem diagram_chordUnion_mem_gradedPart (j : Fin X.circles ⊕ Fin X.arcs) (n c : ℕ) :
    diagram R (JacobiDiagram.chordUnion Y j n) c ∈ gradedPart R X Y n :=
  Submodule.subset_span ⟨_, c, JacobiDiagram.degree_chordUnion Y j n, rfl⟩

/-- Over a nontrivial ring the diagram of `n` chords side by side with any number of trivial
dashed circles is not zero. -/
theorem diagram_chordUnion_ne_zero [Nontrivial R] (j : Fin X.circles ⊕ Fin X.arcs) (n c : ℕ) :
    diagram R (JacobiDiagram.chordUnion Y j n) c ≠ 0 :=
  diagram_ne_zero (JacobiDiagram.mk_chordUnion_ne_zero Y R j n) c

variable (R X Y)

/-- Adding `c` trivial dashed circles: the linear map from the space of Jacobi diagrams that
sends the class of a diagram to this diagram with `c` circles. -/
def withCircles (c : ℕ) : JacobiSpace R X Y →ₗ[R] CircledJacobiSpace R X Y :=
  Submodule.mapQ _ _ (Finsupp.lmapDomain R R fun D => (D, c))
    (Submodule.span_le.2 fun r hr => Submodule.subset_span ⟨r, c, hr, rfl⟩)

variable {R X Y}

theorem withCircles_mk (c : ℕ) (D : JacobiDiagram X Y) :
    withCircles R X Y c (Submodule.Quotient.mk (.single D 1)) = diagram R D c := by
  rw [withCircles, Submodule.mapQ_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  rfl

/-- Adding circles and forgetting them gives an element of the space of Jacobi diagrams
back. -/
theorem forgetCircles_withCircles (c : ℕ) (x : JacobiSpace R X Y) :
    forgetCircles R X Y (withCircles R X Y c x) = x := by
  induction x using Submodule.Quotient.induction_on with
  | H f =>
    rw [withCircles, forgetCircles, Submodule.mapQ_apply, Submodule.mapQ_apply,
      Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp,
      show (Prod.fst ∘ fun D : JacobiDiagram X Y => (D, c)) = id from rfl, Finsupp.mapDomain_id]

/-- Forgetting the circles keeps the degree. -/
theorem forgetCircles_mem_gradedPart {n : ℕ} {x : CircledJacobiSpace R X Y}
    (hx : x ∈ gradedPart R X Y n) : forgetCircles R X Y x ∈ JacobiSpace.gradedPart R X Y n := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, c, hD, rfl⟩ := hx
    rw [forgetCircles_diagram]
    exact Submodule.subset_span ⟨D, hD, rfl⟩
  | zero => exact (map_zero (forgetCircles R X Y)).symm ▸ Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    rw [map_smul]
    exact Submodule.smul_mem _ a hx

/-- Adding circles keeps the degree. -/
theorem withCircles_mem_gradedPart (c : ℕ) {n : ℕ} {x : JacobiSpace R X Y}
    (hx : x ∈ JacobiSpace.gradedPart R X Y n) : withCircles R X Y c x ∈ gradedPart R X Y n := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    rw [withCircles_mk]
    exact Submodule.subset_span ⟨D, c, hD, rfl⟩
  | zero => exact (map_zero (withCircles R X Y c)).symm ▸ Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    rw [map_smul]
    exact Submodule.smul_mem _ a hx

end CircledJacobiSpace
