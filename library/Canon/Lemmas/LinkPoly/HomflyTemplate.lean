/-
Kauffman's skein-template algorithm computes the HOMFLY-PT value of a planar oriented diagram.
-/
import Canon.Lemmas.LinkPoly.TemplateSmooth
import Canon.Lemmas.Homfly.TemplateEmbed
import Canon.Lemmas.Homfly.TemplateRun
import Canon.Lemmas.LinkPoly.MarkingBlocks
import Canon.Lemmas.LinkPoly.DescentInvariance

/-!
# The skein-template walk computes the HOMFLY-PT value

The skein-template walk of `Canon/Lemmas/Homfly/TemplateWalk.lean`, run on the arcs of a planar
oriented diagram with any numbering of the arcs, produces leaves whose terms
`(-1) ^ t₋ * z ^ t * a ^ w * δ ^ (c - 1)` add up to the value `LinkPoly.Descent.homflyValue` of
the diagram, the function that satisfies the HOMFLY-PT skein relation and is invariant under the
Reidemeister moves.

The proof is by induction on the number of crossings and, inside it, on the number of leaves.  A
walk without forks lists the arcs component by component, with the over strand first at every
crossing: this is a marking without bad crossings, and the value is `δ ^ (c - 1)`.  Otherwise the
walk forks first at a crossing `x`: its leaves are those of the walk through the diagram with `x`
switched, followed by those of the walk that splices `x` from the start, which is the walk
through the diagram with `x` smoothed; the two families of terms are the two terms of the skein
relation at `x`.

## Main statements

* `LinkPoly.Template.exists_Start_smoothed_eq`: the walk that splices a crossing from the start
  is the walk through the smoothed diagram.
* `LinkPoly.Template.homflyValue_of_blocks`: the value of a diagram whose arcs are listed
  component by component with the over strands first.
* `LinkPoly.Template.sum_leafTerm_Start`: the sum of the terms of the leaves is the value.
-/

namespace LinkPoly

namespace Template

open Diagram PD Descent

/-- **Splicing is smoothing.**  For a planar oriented diagram and a numbering of all its arcs,
the walk that splices the crossing `x` from the start has the leaves of the walk through the
diagram with `x` replaced by the smoothing that respects the orientation, for a suitable numbering
of all the arcs of that diagram. -/
theorem exists_Start_smoothed_eq (X : Σ D : PD, D.Orientation) (hX : X.1.IsPlanar)
    (x : X.1.Crossing) (ord : List (Arc X.1 X.2)) (hord : ∀ a, a ∈ ord) :
    ∃ ord' : List (Arc (smoothed X x).1 (smoothed X x).2), (∀ a, a ∈ ord') ∧
      Start (netOf X.1 X.2) ord [x] [] [] (0, 0, 0, X.1.loops) =
        Start (netOf (smoothed X x).1 (smoothed X x).2) ord' [] [] []
          (0, 0, 0, (smoothed X x).1.loops) := by
  obtain ⟨ord', hall, hmap⟩ :=
    exists_map_spliceArc_eq X.2 x (isInduced_smoothed X x) hX ord hord
  refine ⟨ord', hall, ?_⟩
  rw [Start_splice (netOf_isRegular X.1 X.2) hord, ← hmap,
    ← resolveLoops_eq_loopCount X.2 hX x]
  exact Start_embed (netOf (smoothed X x).1 (smoothed X x).2) ((netOf X.1 X.2).contract x)
    (spliceArc X.2 x (isInduced_smoothed X x)) (skip x)
    (spliceArc_injective X.2 x (isInduced_smoothed X x) hX) (skip_injective x)
    (hit_spliceArc X.2 x (isInduced_smoothed X x) hX)
    (str_spliceArc X.2 x (isInduced_smoothed X x) hX)
    (turn_spliceArc X.2 x (isInduced_smoothed X x) hX)
    (isOver_spliceArc X.2 x (isInduced_smoothed X x) hX)
    (sign_skip X.2 x (isInduced_smoothed X x)) ord' _
    (fun T T₂ h => find?_map_of_injective _
      (spliceArc_injective X.2 x (isInduced_smoothed X x) hX) ord' T T₂ h)
    [] [] [x] [] [] [] _
    (fun k => ⟨fun h => absurd (List.mem_singleton.mp h) (skip_ne x k), fun h => by simp at h⟩)
    (fun k => by simp) (fun a => by simp)

section Terms

variable {R : Type*} [CommRing R]

/-- The term of a leaf `(t, t₋, w, c)` of the decision tree of the skein-template algorithm:
`(-1) ^ t₋ * z ^ t * a ^ w * δ ^ (c - 1)`. -/
def leafTerm (a : Rˣ) (z δ : R) (l : ℕ × ℕ × ℤ × ℕ) : R :=
  (-1) ^ l.2.1 * z ^ l.1 * ((a ^ l.2.2.1 : Rˣ) : R) * δ ^ (l.2.2.2 - 1)

/-- Switching a crossing of sign `ε` multiplies the term of a leaf by `a ^ (-2 ε)`. -/
theorem leafTerm_switchLeaf (a : Rˣ) (z δ : R) (ε : ℤ) (l : ℕ × ℕ × ℤ × ℕ) :
    leafTerm a z δ (switchLeaf ε l) = coeffSwitch a ε * leafTerm a z δ l := by
  have e : l.2.2.1 - 2 * ε = l.2.2.1 + -2 * ε := by ring
  unfold leafTerm switchLeaf coeffSwitch
  simp only
  rw [e, zpow_add, Units.val_mul]
  ring

/-- Splicing a crossing of sign `ε` multiplies the term of a leaf by `ε a ^ (-ε) z`. -/
theorem leafTerm_spliceLeaf (a : Rˣ) (z δ : R) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (l : ℕ × ℕ × ℤ × ℕ) :
    leafTerm a z δ (spliceLeaf ε l) = coeffSmooth a z ε * leafTerm a z δ l := by
  have e : l.2.2.1 - ε = l.2.2.1 + -ε := by ring
  unfold leafTerm spliceLeaf coeffSmooth
  simp only
  rw [e, zpow_add, Units.val_mul]
  rcases hε with rfl | rfl
  · rw [if_neg (by decide), add_zero, Int.cast_one]
    ring
  · rw [if_pos rfl, Int.cast_neg, Int.cast_one]
    ring

/-- The sum of the terms of the leaves after a crossing has been switched. -/
theorem sum_leafTerm_switchLeaf (a : Rˣ) (z δ : R) (ε : ℤ) (L : List (ℕ × ℕ × ℤ × ℕ)) :
    ((L.map (switchLeaf ε)).map (leafTerm a z δ)).sum =
      coeffSwitch a ε * (L.map (leafTerm a z δ)).sum := by
  rw [List.map_map, ← List.sum_map_mul_left]
  exact congrArg List.sum (List.map_congr_left fun l _ => leafTerm_switchLeaf a z δ ε l)

/-- The sum of the terms of the leaves after a crossing has been spliced. -/
theorem sum_leafTerm_spliceLeaf (a : Rˣ) (z δ : R) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (L : List (ℕ × ℕ × ℤ × ℕ)) :
    ((L.map (spliceLeaf ε)).map (leafTerm a z δ)).sum =
      coeffSmooth a z ε * (L.map (leafTerm a z δ)).sum := by
  rw [List.map_map, ← List.sum_map_mul_left]
  exact congrArg List.sum (List.map_congr_left fun l _ => leafTerm_spliceLeaf a z δ hε l)

end Terms

section NoFork

variable {R : Type*} [CommRing R] {a : Rˣ} {z δ : R}

/-- The position of an element in a list does not change under an injective map. -/
theorem idxOf_map_of_injective {α β : Type*} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    {f : α → β} (hf : Function.Injective f) (l : List α) (x : α) :
    (l.map f).idxOf (f x) = l.idxOf x := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    rw [List.map_cons, List.idxOf_cons, List.idxOf_cons, ih]
    by_cases h : y = x
    · rw [h]
      simp
    · rw [beq_false_of_ne (hf.ne h), beq_false_of_ne h]

/-- **A walk without forks.**  Let the arcs of a planar oriented diagram be listed component by
component, every component from one of its arcs along the orientation, in such a way that at
every crossing the arc that arrives on the over strand stands before the arc that arrives on the
under strand.  Then the value of the diagram is `δ ^ (c - 1)`, where `c` is the number of
components. -/
theorem homflyValue_of_blocks (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R))
    (X : Σ D : PD, D.Orientation) [iB : BEq (Arc X.1 X.2)] [LawfulBEq (Arc X.1 X.2)]
    (hX : X.1.IsPlanar) (blocks : List (List (Arc X.1 X.2)))
    (hnd : blocks.flatten.Nodup) (hall : ∀ d, d ∈ blocks.flatten) (hne : ∀ b ∈ blocks, b ≠ [])
    (hchain : ∀ b ∈ blocks, List.IsChain (fun u v => v = (netOf X.1 X.2).str u) b)
    (hclose : ∀ b ∈ blocks, ∀ u ∈ b.getLast?, ∀ v ∈ b.head?, (netOf X.1 X.2).str u = v)
    (hover : ∀ d e, (netOf X.1 X.2).hit d = (netOf X.1 X.2).hit e →
      (netOf X.1 X.2).isOver d = true → (netOf X.1 X.2).isOver e = false →
      blocks.flatten.idxOf d < blocks.flatten.idxOf e) :
    homflyValue a z δ X = δ ^ (X.1.loops + blocks.length - 1) := by
  have hfl : (blocks.map (List.map Subtype.val)).flatten = blocks.flatten.map Subtype.val :=
    List.map_flatten.symm
  have hnd' : (blocks.map (List.map Subtype.val)).flatten.Nodup := by
    rw [hfl]
    exact hnd.map Subtype.val_injective
  have hall' : ∀ d, d ∈ (blocks.map (List.map Subtype.val)).flatten ↔ X.2.out d = true := by
    intro d
    rw [hfl]
    constructor
    · intro h
      obtain ⟨e, -, rfl⟩ := List.mem_map.mp h
      exact e.2
    · intro h
      exact List.mem_map.mpr ⟨⟨d, h⟩, hall _, rfl⟩
  have hne' : ∀ b ∈ blocks.map (List.map Subtype.val), b ≠ [] := by
    intro b hb
    obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.mp hb
    intro h
    exact hne b₀ hb₀ (List.map_eq_nil_iff.mp h)
  have hchain' : ∀ b ∈ blocks.map (List.map Subtype.val),
      List.IsChain (fun u v => v = X.1.opp (X.1.edge u)) b := by
    intro b hb
    obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.mp hb
    rw [List.isChain_map]
    exact (hchain b₀ hb₀).imp fun u v h => congrArg Subtype.val h
  have hclose' : ∀ b ∈ blocks.map (List.map Subtype.val), ∀ u ∈ b.getLast?, ∀ v ∈ b.head?,
      X.1.opp (X.1.edge u) = v := by
    intro b hb u hu v hv
    obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.mp hb
    rw [List.getLast?_map] at hu
    rw [List.head?_map] at hv
    obtain ⟨u₀, hu₀, rfl⟩ := Option.mem_map.mp hu
    obtain ⟨v₀, hv₀, rfl⟩ := Option.mem_map.mp hv
    exact congrArg Subtype.val (hclose b₀ hb₀ u₀ hu₀ v₀ hv₀)
  have ht := isMarking_of_blocks X _ hnd' hall' hchain' hclose'
  have hc := numComponents_eq_of_blocks X _ hnd' hall' hne' hchain' hclose'
  rw [List.length_map] at hc
  have hbad : ∀ c, ¬ IsBad X
      (fun i => (blocks.map (List.map Subtype.val)).flatten.idxOf (X.1.edge i)) c := by
    rintro c ⟨i, j, hi, hj, hoi, hoj, hlt⟩
    have hi' : X.2.out (X.1.edge (c, i)) = true := by rw [X.2.out_edge, hi]; rfl
    have hj' : X.2.out (X.1.edge (c, j)) = true := by rw [X.2.out_edge, hj]; rfl
    have h1 := hover ⟨X.1.edge (c, i), hi'⟩ ⟨X.1.edge (c, j), hj'⟩
      (by
        change (X.1.edge (X.1.edge (c, i))).1 = (X.1.edge (X.1.edge (c, j))).1
        rw [X.1.edge_edge, X.1.edge_edge])
      (by
        change X.1.isOver (X.1.edge (X.1.edge (c, i))) = true
        rw [X.1.edge_edge]
        exact hoi)
      (by
        change X.1.isOver (X.1.edge (X.1.edge (c, j))) = false
        rw [X.1.edge_edge]
        exact hoj)
    rw [hfl] at hlt
    have e1 : (blocks.flatten.map Subtype.val).idxOf (X.1.edge (c, i)) =
        blocks.flatten.idxOf (⟨X.1.edge (c, i), hi'⟩ : Arc X.1 X.2) :=
      idxOf_map_of_injective Subtype.val_injective blocks.flatten ⟨X.1.edge (c, i), hi'⟩
    have e2 : (blocks.flatten.map Subtype.val).idxOf (X.1.edge (c, j)) =
        blocks.flatten.idxOf (⟨X.1.edge (c, j), hj'⟩ : Arc X.1 X.2) :=
      idxOf_map_of_injective Subtype.val_injective blocks.flatten ⟨X.1.edge (c, j), hj'⟩
    change List.idxOf (X.1.edge (c, j)) _ < List.idxOf (X.1.edge (c, i)) _ at hlt
    rw [e1, e2] at hlt
    exact lt_asymm h1 hlt
  rw [← (invariantUpTo hδ X.1.numCrossings).marking X hX le_rfl _ ht, ← hc]
  exact descentValue_of_forall_not_isBad a z δ _ X _ hbad

end NoFork

section Main

variable {R : Type*} [CommRing R] {a : Rˣ} {z δ : R}

/-- The skein-template walk computes the value of a planar oriented diagram, by induction on the
number of crossings and on the number of leaves of the walk. -/
theorem sum_leafTerm_Start_aux (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R)) :
    ∀ (n m : ℕ) (X : Σ D : PD, D.Orientation), X.1.IsPlanar → X.1.numCrossings = n →
      ∀ ord : List (Arc X.1 X.2), (∀ d, d ∈ ord) →
        (Start (netOf X.1 X.2) ord [] [] [] (0, 0, 0, X.1.loops)).length = m →
        ((Start (netOf X.1 X.2) ord [] [] [] (0, 0, 0, X.1.loops)).map (leafTerm a z δ)).sum =
          homflyValue a z δ X := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ihm =>
      intro X hX hn ord hord hm
      rcases Start_fork (netOf X.1 X.2) ord (0, 0, 0, X.1.loops) with ⟨c', hrun, hS⟩ | ⟨x, hS⟩
      · -- the walk does not fork
        rw [hS]
        rcases hrun with ⟨hnone, hc⟩ | ⟨a₀, tr', hsome, hr⟩
        · have hemp : ∀ d : Arc X.1 X.2, False := by
            intro d
            have := List.find?_eq_none.mp hnone d (hord d)
            simp at this
          rw [homflyValue_of_blocks hδ X hX [] List.nodup_nil (fun d => (hemp d).elim)
            (fun b hb => by simp at hb) (fun b hb => by simp at hb) (fun b hb => by simp at hb)
            (fun d => (hemp d).elim), hc]
          simp [leafTerm]
        · obtain ⟨blocks, hnd, hall, hne, hchain, hclose, hc, hover⟩ :=
            Run.exists_blocks (netOf X.1 X.2) _ (netOf_isRegular X.1 X.2) ord hord hr
          rw [homflyValue_of_blocks (iB := instBEqOfDecidableEq) hδ X hX blocks hnd hall hne
            hchain hclose hover, hc]
          simp [leafTerm]
      · -- the walk forks first at the crossing `x`
        have hsw : netOf (switched X x).1 (switched X x).2 = (netOf X.1 X.2).switch x :=
          netOf_switched X x
        obtain ⟨ord', hord', hsm⟩ := exists_Start_smoothed_eq X hX x ord hord
        have hlen : (Start ((netOf X.1 X.2).switch x) ord [] [] [] (0, 0, 0, X.1.loops)).length <
            m := by
          have h0 := Start_ne_nil (netOf X.1 X.2) ord [x] [] [] (0, 0, 0, X.1.loops)
          have h1 := congrArg List.length hS
          rw [List.length_append, List.length_map, List.length_map, hm] at h1
          have h2 := List.length_pos_iff.mpr h0
          omega
        have h1 : ((Start ((netOf X.1 X.2).switch x) ord [] [] [] (0, 0, 0, X.1.loops)).map
            (leafTerm a z δ)).sum = homflyValue a z δ (switched X x) := by
          have h := ihm _ hlen (switched X x) (isPlanar_switched hX x) hn ord hord
            (by rw [hsw])
          rw [hsw] at h
          exact h
        have hlt : (smoothed X x).1.numCrossings < n := by
          have := numCrossings_smoothed_add_one X x
          omega
        have h2 := ihn _ hlt _ (smoothed X x) (IsPlanar.smoothed hX x) rfl ord' hord' rfl
        rw [hS, List.map_append, List.sum_append, sum_leafTerm_switchLeaf,
          sum_leafTerm_spliceLeaf a z δ
            (show (netOf X.1 X.2).sign x = 1 ∨ (netOf X.1 X.2).sign x = -1 from
              X.1.sign_eq_one_or X.2 x), hsm, h2, h1]
        exact ((invariantUpTo hδ X.1.numCrossings).skein X hX le_rfl x).symm

/-- **The skein-template algorithm computes the HOMFLY-PT value.**  For a planar oriented
diagram and any numbering of all its arcs, the sum of the terms
`(-1) ^ t₋ * z ^ t * a ^ w * δ ^ (c - 1)` of the leaves of the decision tree of Kauffman's
skein-template algorithm is the value of the diagram. -/
theorem sum_leafTerm_Start (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R)) (X : Σ D : PD, D.Orientation)
    (hX : X.1.IsPlanar) (ord : List (Arc X.1 X.2)) (hord : ∀ d, d ∈ ord) :
    ((Start (netOf X.1 X.2) ord [] [] [] (0, 0, 0, X.1.loops)).map (leafTerm a z δ)).sum =
      homflyValue a z δ X :=
  sum_leafTerm_Start_aux hδ _ _ X hX rfl ord hord rfl

end Main

section Laurent

open LaurentPolynomial

/-- Every arc of an oriented diagram occurs in the list of its arcs in the order of the darts,
whatever list of darts is put in front. -/
theorem mem_arcList_append_dartList (D : PD) (o : D.Orientation) (ord : List D.Dart)
    (d : Arc D o) : d ∈ arcList D o (ord ++ D.dartList) := by
  have key : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  have hmem : d.1 ∈ D.dartList := by
    obtain ⟨⟨c, i⟩, hd⟩ := d
    refine List.mem_flatMap.mpr ⟨c, List.mem_finRange c, ?_⟩
    rcases key i with rfl | rfl | rfl | rfl <;> simp
  exact List.mem_filterMap.mpr ⟨d.1, List.mem_append_right _ hmem, dif_pos d.2⟩

/-- The powers of a unit of the ring of Laurent polynomials in `z` over the Laurent polynomials
in `a` whose value is the variable `a`. -/
theorem val_zpow_eq_C_T {a : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ}
    (ha : (a : LaurentPolynomial (LaurentPolynomial ℤ)) = C (T 1)) (w : ℤ) :
    ((a ^ w : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ) : LaurentPolynomial (LaurentPolynomial ℤ)) =
      C (T w) := by
  have h1 : (a : LaurentPolynomial (LaurentPolynomial ℤ)) * C (T (-1)) = 1 := by
    rw [ha, ← map_mul, ← T_add]
    simp
  have hinv : ((a⁻¹ : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ) :
      LaurentPolynomial (LaurentPolynomial ℤ)) = C (T (-1)) :=
    Units.inv_eq_of_mul_eq_one_right h1
  induction w using Int.induction_on with
  | zero => simp
  | succ i ih => rw [zpow_add_one, Units.val_mul, ih, ha, ← map_mul, ← T_add]
  | pred i ih => rw [zpow_sub_one, Units.val_mul, ih, hinv, ← map_mul, ← T_add, sub_eq_add_neg]

/-- **The skein-template polynomial is the HOMFLY-PT value.**  For a planar oriented diagram and
any numbering of its arcs, the sum of the terms `(-1) ^ t₋ * z ^ t * a ^ w * δ ^ (c - 1)` of the
leaves of the decision tree of Kauffman's skein-template algorithm, in the ring of Laurent
polynomials in `z` over the Laurent polynomials in `a`, with `δ = (a - a⁻¹) * z⁻¹`, is the value
of the diagram for the parameters `a`, `z` and `δ`. -/
theorem sum_leaves_eq_homflyValue {a : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ}
    (ha : (a : LaurentPolynomial (LaurentPolynomial ℤ)) = C (T 1)) (D : PD) (o : D.Orientation)
    (hD : D.IsPlanar) (ord : List D.Dart) :
    ((leaves D o ord).map fun l =>
        (-1) ^ l.2.1 * T (l.1 : ℤ) * C (T l.2.2.1 : LaurentPolynomial ℤ) *
          (C (T 1 - T (-1) : LaurentPolynomial ℤ) * T (-1)) ^ (l.2.2.2 - 1)).sum =
      homflyValue a (T 1) (C (T 1 - T (-1)) * T (-1)) ⟨D, o⟩ := by
  have h1 : (a : LaurentPolynomial (LaurentPolynomial ℤ)) * C (T (-1)) = 1 := by
    rw [ha, ← map_mul, ← T_add]
    simp
  have hinv : ((a⁻¹ : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ) :
      LaurentPolynomial (LaurentPolynomial ℤ)) = C (T (-1)) :=
    Units.inv_eq_of_mul_eq_one_right h1
  have hδ : (T 1 : LaurentPolynomial (LaurentPolynomial ℤ)) * (C (T 1 - T (-1)) * T (-1)) =
      (a : LaurentPolynomial (LaurentPolynomial ℤ)) -
        ((a⁻¹ : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ) :
          LaurentPolynomial (LaurentPolynomial ℤ)) := by
    rw [ha, hinv, mul_left_comm, ← T_add, map_sub]
    simp
  rw [← sum_leafTerm_Start hδ ⟨D, o⟩ hD _ (mem_arcList_append_dartList D o ord)]
  refine congrArg List.sum (List.map_congr_left fun l _ => ?_)
  unfold leafTerm
  rw [val_zpow_eq_C_T ha, T_pow, mul_one]

end Laurent

end Template

end LinkPoly
