/-
The dart wiring of an oriented tangle diagram contracts onto its root wiring.
-/
import Canon.Lemmas.KhovanovRozansky.MarkAdjacency
import Canon.Lemmas.KhovanovRozansky.Moves.MultiContract
import Canon.Lemmas.KhovanovRozansky.Moves.Relabel
import Canon.Lemmas.KhovanovRozansky.Moves.RootWiring
import Canon.Lemmas.KhovanovRozansky.WiringPotential

/-!
# The dart wiring contracts onto the root wiring

In the dart wiring of an oriented tangle diagram every dart is a variable, and every edge is an
arc between its two darts.  The darts that are not root darts are the ends at crossings of the
edges: such a dart is joined by the arc along its edge to the other end of the edge, which is an
end point of the diagram or the dart at which the edge starts.  Contracting all these arcs leaves
the root wiring: the crossings at the root darts of their darts, the arcs between two end points,
and the circles.

* `KhovanovRozansky.rootDart_edge`: the two ends of an edge have the same root dart, unless both
  are end points.
* `KhovanovRozansky.WiringCalculus.complexEquiv_dartComplex_rootComplex`: given the calculus of
  wirings, the complex of the dart wiring is equivalent to the complex of the root wiring.
-/

open MatrixFactorization

namespace KhovanovRozansky

variable {a b : ℕ} {n : ℕ}

/-- The list of all darts of a diagram code has no repetition. -/
theorem nodup_allDarts_code (D : TangleB.PD a b) : (allDarts D).Nodup :=
  nodup_allDarts D.toRaw

section

variable (D : TangleB.PD a b) (o : D.Orientation)

/-- A root dart is its own root dart. -/
theorem rootDart_val (x : RootDart D o) : rootDart D o x.1 = x := by
  obtain ⟨d, hd⟩ := x
  apply Subtype.ext
  unfold rootDart
  rcases hd with hd | ⟨ho, he⟩
  · rw [dif_pos hd]
  · by_cases h : d.isLeft = false
    · rw [dif_pos h]
    · rw [dif_neg h, dif_neg (by rw [he]; exact Bool.noConfusion), dif_pos ho]

/-- The two ends of an edge have the same root dart, unless both are end points. -/
theorem rootDart_edge {d : D.Dart} (h : d.isLeft = true ∨ (D.edge d).isLeft = true) :
    rootDart D o (D.edge d) = rootDart D o d := by
  apply Subtype.ext
  unfold rootDart
  have hee := D.edge_edge d
  have hoe := o.out_edge d
  by_cases h1 : d.isLeft = false
  · have h2 : (D.edge d).isLeft = true := by
      rcases h with h | h
      · rw [h1] at h; exact absurd h Bool.noConfusion
      · exact h
    rw [dif_pos h1, dif_neg (by rw [h2]; exact Bool.noConfusion),
      dif_pos (by rw [hee]; exact h1)]
    exact hee
  · by_cases h2 : (D.edge d).isLeft = false
    · rw [dif_neg h1, dif_pos h2, dif_pos h2]
    · rw [dif_neg h1, dif_neg h2, dif_neg h2, dif_neg (by rw [hee]; exact h1)]
      by_cases ho : o.out d = true
      · rw [dif_pos ho, dif_neg (by rw [hoe, ho]; exact Bool.noConfusion)]
        exact hee
      · rw [dif_neg ho, dif_pos (by rw [hoe]; simpa using ho)]

/-- The rank of a dart: `0` for an end point, `1` for an end at a crossing from which the strand
is directed away, and `2` for an end at a crossing towards which it is directed.  Along the arc of
an edge that is contracted, the end that disappears has the larger rank. -/
def dartRank (d : D.Dart) : ℕ :=
  if d.isLeft = false then 0 else if o.out d = true then 1 else 2

/-- The dart of an edge that disappears when the arc along the edge, which starts at the dart
`d`, is contracted: the other end of the edge if it is at a crossing, and else `d`. -/
def edgeRemoved (d : D.Dart) : D.Dart :=
  if (D.edge d).isLeft = true then D.edge d else d

/-- A dart that is not a root dart is at a crossing. -/
theorem isLeft_of_not_isRootDart {d : D.Dart} (h : ¬ IsRootDart D o d) : d.isLeft = true := by
  by_contra h'
  exact h (Or.inl (by simpa using h'))

/-- A dart that is not a root dart has smaller rank at the other end of its edge. -/
theorem dartRank_edge_lt {d : D.Dart} (h : ¬ IsRootDart D o d) :
    dartRank D o (D.edge d) < dartRank D o d := by
  have hl := isLeft_of_not_isRootDart D o h
  have hoe := o.out_edge d
  have h1 : ¬ d.isLeft = false := by rw [hl]; exact Bool.noConfusion
  unfold dartRank
  by_cases ho : o.out d = true
  · have he : (D.edge d).isLeft = false := by
      by_contra he
      exact h (Or.inr ⟨ho, by simpa using he⟩)
    rw [if_pos he, if_neg h1, if_pos ho]
    exact Nat.zero_lt_one
  · by_cases he : (D.edge d).isLeft = false
    · rw [if_pos he, if_neg h1, if_neg ho]
      exact Nat.zero_lt_two
    · rw [if_neg he, if_pos (by rw [hoe]; simpa using ho), if_neg h1, if_neg ho]
      exact Nat.one_lt_two

/-- The edges of an oriented diagram that are not between two end points, by the darts at which
they start. -/
def contractedStarts : List D.Dart :=
  ((allDarts D).filter fun d => o.out d).filter fun d => d.isLeft || (D.edge d).isLeft

/-- A dart `d` lies in `contractedStarts D o` if and only if `o.out d = true` and `d` or `D.edge d`
is a dart at a crossing. -/
theorem mem_contractedStarts {d : D.Dart} :
    d ∈ contractedStarts D o ↔
      o.out d = true ∧ (d.isLeft = true ∨ (D.edge d).isLeft = true) := by
  unfold contractedStarts
  rw [List.mem_filter, List.mem_filter]
  simp [mem_allDarts]

/-- The dart that disappears with a contracted edge is not a root dart, and every dart that is
not a root dart disappears with exactly one contracted edge. -/
theorem mem_map_edgeRemoved {z : D.Dart} :
    z ∈ (contractedStarts D o).map (edgeRemoved D) ↔ ¬ IsRootDart D o z := by
  rw [List.mem_map]
  constructor
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨ho, hl⟩ := (mem_contractedStarts D o).1 hd
    unfold edgeRemoved
    by_cases he : (D.edge d).isLeft = true
    · rw [if_pos he]
      rintro (h | ⟨h, -⟩)
      · rw [he] at h; exact Bool.noConfusion h
      · rw [o.out_edge, ho] at h; exact Bool.noConfusion h
    · rw [if_neg he]
      have hd' : d.isLeft = true := hl.resolve_right he
      rintro (h | ⟨-, h⟩)
      · rw [hd'] at h; exact Bool.noConfusion h
      · exact he h
  · intro h
    have hl := isLeft_of_not_isRootDart D o h
    by_cases ho : o.out z = true
    · have he : ¬ (D.edge z).isLeft = true := fun he => h (Or.inr ⟨ho, he⟩)
      refine ⟨z, (mem_contractedStarts D o).2 ⟨ho, Or.inl hl⟩, ?_⟩
      unfold edgeRemoved
      rw [if_neg he]
    · refine ⟨D.edge z, (mem_contractedStarts D o).2
        ⟨by rw [o.out_edge]; simpa using ho, Or.inr (by rw [D.edge_edge]; exact hl)⟩, ?_⟩
      unfold edgeRemoved
      rw [D.edge_edge, if_pos hl]

/-- Different contracted edges make different darts disappear. -/
theorem nodup_map_edgeRemoved : ((contractedStarts D o).map (edgeRemoved D)).Nodup := by
  refine List.Nodup.map_on ?_ (((nodup_allDarts_code D).filter _).filter _)
  intro x hx y hy hxy
  obtain ⟨hox, -⟩ := (mem_contractedStarts D o).1 hx
  obtain ⟨hoy, -⟩ := (mem_contractedStarts D o).1 hy
  unfold edgeRemoved at hxy
  by_cases hex : (D.edge x).isLeft = true <;> by_cases hey : (D.edge y).isLeft = true
  · rw [if_pos hex, if_pos hey] at hxy
    rw [← D.edge_edge x, hxy, D.edge_edge]
  · rw [if_pos hex, if_neg hey] at hxy
    rw [← hxy, o.out_edge, hox] at hoy
    exact Bool.noConfusion hoy
  · rw [if_neg hex, if_pos hey] at hxy
    rw [hxy, o.out_edge, hoy] at hox
    exact Bool.noConfusion hox
  · rw [if_neg hex, if_neg hey] at hxy
    exact hxy

/-- The arc along a contracted edge joins the dart that disappears and the other end of the
edge. -/
theorem parentArc_edgeRemoved {d : D.Dart} (hd : d ∈ contractedStarts D o) :
    parentArc D.edge (fun x => !o.out x) (edgeRemoved D d) = PieceCode.arc d (D.edge d) := by
  obtain ⟨ho, -⟩ := (mem_contractedStarts D o).1 hd
  unfold parentArc edgeRemoved
  by_cases he : (D.edge d).isLeft = true
  · have h2 : (!o.out (D.edge d)) = true := by rw [o.out_edge, ho]; rfl
    simp only [if_pos he, if_pos h2, D.edge_edge]
  · have h2 : ¬ (!o.out d) = true := by rw [ho]; exact Bool.noConfusion
    simp only [if_neg he, if_neg h2]

/-- The arcs along the edges of an oriented diagram are, up to their order, the arcs that join
every dart that is not a root dart and the other end of its edge, and the arcs along the edges
between two end points. -/
theorem edgeCodes_perm :
    (edgeCodes D o).Perm
      ((((allDarts D).filter fun d => !decide (IsRootDart D o d)).map
          (parentArc D.edge fun x => !o.out x)) ++
        (((allDarts D).filter fun d => o.out d && (!d.isLeft && !(D.edge d).isLeft)).map
          fun d => PieceCode.arc d (D.edge d))) := by
  have hsplit := List.filter_append_perm (fun d : D.Dart => d.isLeft || (D.edge d).isLeft)
    ((allDarts D).filter fun d => o.out d)
  have hB : (((allDarts D).filter fun d => o.out d).filter
      fun d => !(d.isLeft || (D.edge d).isLeft))
      = (allDarts D).filter fun d => o.out d && (!d.isLeft && !(D.edge d).isLeft) := by
    rw [List.filter_filter]
    refine List.filter_congr fun d _ => ?_
    cases o.out d <;> cases d.isLeft <;> cases (D.edge d).isLeft <;> rfl
  have hA : (contractedStarts D o).map (fun d => PieceCode.arc d (D.edge d))
      = ((contractedStarts D o).map (edgeRemoved D)).map
          (parentArc D.edge fun x => !o.out x) := by
    rw [List.map_map]
    exact List.map_congr_left fun d hd => (parentArc_edgeRemoved D o hd).symm
  have hxs : ((contractedStarts D o).map (edgeRemoved D)).Perm
      ((allDarts D).filter fun d => !decide (IsRootDart D o d)) := by
    refine (List.perm_ext_iff_of_nodup (nodup_map_edgeRemoved D o)
      ((nodup_allDarts_code D).filter _)).2 fun z => ?_
    rw [mem_map_edgeRemoved, List.mem_filter]
    simp [mem_allDarts]
  unfold edgeCodes
  refine ((hsplit.symm.map _).trans ?_)
  rw [List.map_append, hB]
  refine List.Perm.append_right _ ?_
  show ((contractedStarts D o).map fun d => PieceCode.arc d (D.edge d)).Perm _
  rw [hA]
  exact hxs.map _

/-- The dart wiring without its crossings pulled straight: the codes of the crossings, the arcs
along the edges and the circles. -/
theorem dartCodes_eq :
    dartCodes D o = (List.finRange D.numCrossings).map (crossingCode D o) ++ edgeCodes D o ++
      List.replicate D.loops PieceCode.circle := by
  unfold dartCodes dartCodesErased
  congr 2
  simp only [List.not_mem_nil, if_false]
  exact List.map_eq_flatMap.symm

end

/-- **The dart wiring contracts onto the root wiring.**  Given the calculus of wirings, the
complex of the dart wiring of an oriented tangle diagram is equivalent to the complex of its root
wiring: every dart that is not a root dart is joined by the arc along its edge to the other end
of the edge, of smaller rank, and these arcs are contracted. -/
theorem WiringCalculus.complexEquiv_dartComplex_rootComplex (C : WiringCalculus n)
    (D : TangleB.PD a b) (o : D.Orientation) (ε : Fin a ⊕ Fin b → Bool)
    (hε : ∀ p, o.out (Sum.inr p) = ε p) :
    ComplexEquiv (dartComplex n D o ε) (rootComplex n D o ε) := by
  have hL : (dartCodes D o).Perm
      ((((allDarts D).filter fun d => !decide (IsRootDart D o d)).map
          (parentArc D.edge fun x => !o.out x)) ++
        ((List.finRange D.numCrossings).map (crossingCode D o) ++
          (((allDarts D).filter fun d => o.out d && (!d.isLeft && !(D.edge d).isLeft)).map
            fun d => PieceCode.arc d (D.edge d)) ++
          List.replicate D.loops PieceCode.circle)) := by
    rw [dartCodes_eq]
    refine (((edgeCodes_perm D o).append_left _).append_right _).trans ?_
    rw [List.append_assoc, List.append_assoc, List.append_assoc]
    exact List.perm_append_comm_assoc _ _ _
  have key := C.multiContract (Subtype.val : RootDart D o → D.Dart) Subtype.val_injective
    (rootDart D o) (rootDart_val D o)
    ((allDarts D).filter fun d => !decide (IsRootDart D o d)) ((nodup_allDarts_code D).filter _)
    (fun x => by
      rw [List.mem_filter, Subtype.range_coe_subtype]
      simp [mem_allDarts])
    D.edge (fun x => !o.out x) (dartRank D o)
    (fun x hx => rootDart_edge D o (Or.inl (isLeft_of_not_isRootDart D o
      (by simpa using (List.mem_filter.1 hx).2))))
    (fun x hx => dartRank_edge_lt D o (by simpa using (List.mem_filter.1 hx).2))
    (rootBoundary D o) (fun p q h => Sum.inr_injective (congrArg Subtype.val h))
    (boundaryPotential n ε) _ (dartCodes D o) hL (wiringPiece_dartCodes_fst D.toRaw o.toRaw ε hε)
  have hcodes : ((List.finRange D.numCrossings).map (crossingCode D o) ++
      (((allDarts D).filter fun d => o.out d && (!d.isLeft && !(D.edge d).isLeft)).map
        fun d => PieceCode.arc d (D.edge d)) ++
      List.replicate D.loops PieceCode.circle).map (PieceCode.map (rootDart D o))
      = rootCodes D o := by
    unfold rootCodes
    rw [List.map_append, List.map_append, List.map_map, List.map_map, List.map_replicate]
    rfl
  rw [hcodes] at key
  exact key

end KhovanovRozansky
