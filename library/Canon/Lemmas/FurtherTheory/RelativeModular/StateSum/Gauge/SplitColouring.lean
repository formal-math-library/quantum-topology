/-
Colourings of a split complex.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.Gauge.Split

/-!
# Colourings after a split

A colouring of a complex pulls back along the map that sends the new vertex to the old one; the
change by a value at the new vertex then gives the edges at the old and new vertex the two
colourings that differ by it.

## Main definitions and results

* `SpineCalculus.TetComplex.splitColouring`: the colouring after the split.
* `SpineCalculus.TetComplex.isAdmissible_splitColouring`.
-/

open scoped Classical

noncomputable section

namespace SpineCalculus

namespace TetComplex

universe w₁

variable {K : TetComplex} {v : K.Vertex} {X : Finset K.Tet} {G : Type w₁} [AddCommGroup G]

/-- The degree of a name of an edge after the split, seen from an end, the new vertex counting as
the old one. -/
def collapseValue (v : K.Vertex) (Φ : K.Colouring G) : K.SplitEdge → Option K.Vertex → G
  | .inl (e, _), z => Φ.value e (z.getD v)
  | .inr _, _ => 0

/-- The degree of a name in a split tetrahedron is the degree between the corners of the old
tetrahedron for which its two ends stand. -/
theorem collapseValue_splitEdge (Φ : K.Colouring G) (t : K.SplitTet v X) {a b : Fin 4}
    (hab : a ≠ b) :
    collapseValue v Φ (splitEdge t a b) (splitVertex t a) =
      t.elim (fun t => Φ.cornerDegree t a b) fun p => Φ.cornerDegree p.1.1
        (if a = p.1.2.1 then p.1.2.2 else a) (if b = p.1.2.1 then p.1.2.2 else b) := by
  rcases t with t | ⟨⟨u, j, i⟩, hu, hi, hij, hout⟩
  · simp only [splitEdge, splitVertex, collapseValue, Sum.elim_inl, Colouring.cornerDegree,
      if_neg hab]
    split_ifs with h
    · rw [Option.getD_none, h.2]
    · rfl
  · simp only [splitEdge, splitVertex, Sum.elim_inr, Colouring.cornerDegree]
    by_cases ha : a = j
    · subst ha
      by_cases hb : b = i
      · subst hb; simp [collapseValue, hab.symm]
      · simp [collapseValue, hb, hab.symm, Ne.symm hb, hi]
    by_cases hb : b = j
    · subst hb
      by_cases ha' : a = i
      · subst ha'; simp [collapseValue, ha]
      · simp [collapseValue, ha, ha', K.edge_symm u a i]
    · simp [collapseValue, ha, hb, hab]

variable (hX : K.IsSplitSet v X) (eS : K.Edge)

/-- The colouring pulled back to the complex after a split. -/
def collapseColouring (Φ : K.Colouring G) : (splitData hX eS).complex.Colouring G where
  value e z := collapseValue v Φ e.1 z
  value_neg e z z' he := by
    obtain ⟨⟨⟨e, m⟩ | u, hx⟩, rfl⟩ : ∃ x, e = x := ⟨e, rfl⟩
    · change K.splitEnds v (.inl (e, m)) = s(z, z') at he
      obtain ⟨⟨x, y⟩, hxy⟩ : ∃ p : K.Vertex × K.Vertex, K.ends e = s(p.1, p.2) :=
        Sym2.ind (fun x y => ⟨(x, y), rfl⟩) (K.ends e)
      have hget : ∀ x : K.Vertex,
          (if m = true ∧ x = v then none else some x : Option K.Vertex).getD v = x := fun x => by
        split_ifs with h
        · exact h.2.symm
        · rfl
      simp only [splitEnds, hxy, Sym2.map_mk] at he
      rw [Sym2.eq_iff] at he
      simp only [collapseValue]
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hget, hget, Φ.value_neg e x y hxy]
      · rw [hget, hget, Φ.value_neg e y x (hxy.trans Sym2.eq_swap)]
    · simp [collapseValue]
  value_add t a b c hab hbc hac := by
    show collapseValue v Φ ((splitData hX eS).edge t a c).1 (splitVertex t a) =
      collapseValue v Φ ((splitData hX eS).edge t a b).1 (splitVertex t a) +
        collapseValue v Φ ((splitData hX eS).edge t b c).1 (splitVertex t b)
    simp only [dif_neg hab, dif_neg hbc, dif_neg hac]
    rw [collapseValue_splitEdge Φ t hab, collapseValue_splitEdge Φ t hbc,
      collapseValue_splitEdge Φ t hac]
    rcases t with t | p
    · exact Φ.cornerDegree_add t a b c
    · exact Φ.cornerDegree_add _ _ _ _

/-- The colouring after the split: the old one at the old vertices, changed by `x` at the new
vertex. -/
def splitColouring (Φ : K.Colouring G) (x : G) : (splitData hX eS).complex.Colouring G :=
  (collapseColouring hX eS Φ).shift fun z => if z = none then x else 0

/-- The colouring after the split is admissible when both colourings and the change are. -/
theorem isAdmissible_splitColouring {Y : Set G} {Φ : K.Colouring G} {x : G}
    (hΦ : Φ.IsAdmissible Y) (hΦ' : (Φ.shift (Pi.single v x)).IsAdmissible Y) (hx : x ∉ Y)
    (hx' : -x ∉ Y) : (splitColouring hX eS Φ x).IsAdmissible Y := by
  rintro ⟨name, t, a, b, hab, rfl⟩ z hz
  have he := splitEnds_splitEdge t a b hab
  change z ∈ K.splitEnds v (splitEdge t a b) at hz
  rw [he, Sym2.mem_iff] at hz
  wlog h : z = splitVertex t a generalizing a b
  · have hz' := hz.resolve_left h
    refine this b a hab.symm (splitEnds_splitEdge t b a hab.symm) (.inl hz') hz' |> fun H => ?_
    convert H using 3
    exact (Subtype.ext (splitEdge_symm t a b)).symm
  subst h
  clear hz
  have hne := (splitVertex_injective t).ne hab
  show collapseValue v Φ (splitEdge t a b) (splitVertex t a) +
    (if (splitData hX eS).complex.otherEnd ⟨splitEdge t a b, t, a, b, hab, rfl⟩ (splitVertex t a)
      = none then x else 0) - (if splitVertex t a = none then x else 0) ∉ Y
  rw [TetComplex.otherEnd_eq (K := (splitData hX eS).complex)
    (e := ⟨splitEdge t a b, t, a, b, hab, rfl⟩) he hne]
  -- an old edge with the degrees of one of the two colourings
  have hold : ∀ (u : K.Tet) (c d : Fin 4), c ≠ d →
      Φ.cornerDegree u c d + ((if K.vertex u d = v then x else 0) -
        if K.vertex u c = v then x else 0) ∉ Y ∧ Φ.cornerDegree u c d ∉ Y := fun u c d hcd => by
    have hm : K.vertex u c ∈ K.ends (K.edge u c d) := by rw [K.ends_edge u c d hcd]; simp
    refine ⟨?_, by simpa [Colouring.cornerDegree, hcd] using hΦ _ _ hm⟩
    have := hΦ' _ _ hm
    simp only [Colouring.shift, Pi.single_apply,
      otherEnd_eq (K.ends_edge u c d hcd) ((K.vertex_injective u).ne hcd)] at this
    rw [add_sub, show Φ.cornerDegree u c d = Φ.value (K.edge u c d) (K.vertex u c) by
      simp [Colouring.cornerDegree, hcd]]
    exact this
  rw [collapseValue_splitEdge Φ t hab, add_sub_assoc]
  rcases t with t | ⟨⟨u, j, i⟩, hu, hi, hij, hout⟩
  · simp only [Sum.elim_inl, splitVertex]
    by_cases ht : t ∈ X
    · simpa [ht] using (hold t a b hab).1
    · simpa [ht] using (hold t a b hab).2
  · have hv : ∀ c, K.vertex u c = v ↔ c = i := fun c =>
      ⟨fun h => K.vertex_injective u (h.trans hi.symm), fun h => h ▸ hi⟩
    simp only [Sum.elim_inr, splitVertex]
    by_cases ha : a = j
    · subst ha
      by_cases hb : b = i
      · subst hb; simpa [Colouring.cornerDegree, hab.symm] using hx'
      · have h' := (hold u i b (Ne.symm hb)).1
        simp only [hv, if_neg hb, if_true] at h'
        simpa [hab.symm] using h'
    by_cases hb : b = j
    · subst hb
      by_cases ha' : a = i
      · subst ha'; simpa [Colouring.cornerDegree, ha] using hx
      · have h' := (hold u a i ha').1
        simp only [hv, if_neg ha', if_true] at h'
        simpa [ha] using h'
    · simpa [ha, hb] using (hold u a b hab).2

end TetComplex

end SpineCalculus

end
