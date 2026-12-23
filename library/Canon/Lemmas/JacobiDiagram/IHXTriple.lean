import Canon.Topology.Knot.FiniteType.JacobiDiagram.Space

/-!
# The diagrams `I`, `H` and `X` on four legs

Open Jacobi diagrams with two trivalent vertices `0` and `1`, joined by the edge between their
slots `0`, and four legs. The legs `0, 1, 3, 2` are the four endpoints upper left, upper right,
lower left and lower right of the picture of the IHX relation, and the slots of each vertex are
listed clockwise. `ihxI` joins the vertex `0` to the two upper endpoints, `ihxH` joins it to the
two left endpoints, `ihxX` joins it to the upper left and the lower right endpoint, and `ihxY` is
the third diagram of the cyclic form of the relation.
-/

open JacobiDiagram (HalfEdge)

namespace JacobiDiagram

/-- The pairing of a diagram with two trivalent vertices `0` and `1` joined through their slots
`0`, whose legs `0, 1, 2, 3` end at the half-edges `a, b, c, d`. -/
def ihxPair (a b c d e : HalfEdge (.twist 0) Unit) : HalfEdge (.twist 0) Unit :=
  if e = .inner 0 0 then .inner 1 0 else if e = .inner 1 0 then .inner 0 0 else
  if e = a then .leg () 0 else if e = .leg () 0 then a else
  if e = b then .leg () 1 else if e = .leg () 1 then b else
  if e = c then .leg () 2 else if e = .leg () 2 then c else
  if e = d then .leg () 3 else if e = .leg () 3 then d else e

/-- The half-edges of the diagrams with two trivalent vertices and four legs. -/
def ihxEnds : Finset (HalfEdge (.twist 0) Unit) :=
  {.inner 0 0, .inner 0 1, .inner 0 2, .inner 1 0, .inner 1 1, .inner 1 2,
    .leg () 0, .leg () 1, .leg () 2, .leg () 3}

/-- The diagram `I`: the vertex `0` carries the legs `0` and `1`, the vertex `1` the legs `2`
and `3`. -/
def ihxI : JacobiDiagram (.twist 0) Unit where
  ends := ihxEnds
  pair := ihxPair (.inner 0 1) (.inner 0 2) (.inner 1 1) (.inner 1 2)
  pair_pair := by
    intro e
    rcases e with ⟨_ | _ | _, k⟩ | ⟨y, _ | _ | _ | _ | _⟩ | ⟨j, t⟩ <;> (try fin_cases k) <;>
      simp [ihxPair]
  pair_eq_self := by
    intro e
    rcases e with ⟨_ | _ | _, k⟩ | ⟨y, _ | _ | _ | _ | _⟩ | ⟨j, t⟩ <;> (try fin_cases k) <;>
      simp [ihxPair, ihxEnds]
  inner_mem := by rintro (_ | _ | v) k k' h <;> fin_cases k' <;> simp_all [ihxEnds]

/-- The diagram `X`: the vertex `0` carries the legs `2` and `0`, the vertex `1` the legs `1`
and `3`. -/
def ihxX : JacobiDiagram (.twist 0) Unit where
  ends := ihxEnds
  pair := ihxPair (.inner 0 2) (.inner 1 1) (.inner 0 1) (.inner 1 2)
  pair_pair := by
    intro e
    rcases e with ⟨_ | _ | _, k⟩ | ⟨y, _ | _ | _ | _ | _⟩ | ⟨j, t⟩ <;> (try fin_cases k) <;>
      simp [ihxPair]
  pair_eq_self := by
    intro e
    rcases e with ⟨_ | _ | _, k⟩ | ⟨y, _ | _ | _ | _ | _⟩ | ⟨j, t⟩ <;> (try fin_cases k) <;>
      simp [ihxPair, ihxEnds]
  inner_mem := by rintro (_ | _ | v) k k' h <;> fin_cases k' <;> simp_all [ihxEnds]

/-- The third diagram of the cyclic form of the relation: the vertex `0` carries the legs `1`
and `2`, the vertex `1` the legs `0` and `3`. -/
def ihxY : JacobiDiagram (.twist 0) Unit where
  ends := ihxEnds
  pair := ihxPair (.inner 1 1) (.inner 0 1) (.inner 0 2) (.inner 1 2)
  pair_pair := by
    intro e
    rcases e with ⟨_ | _ | _, k⟩ | ⟨y, _ | _ | _ | _ | _⟩ | ⟨j, t⟩ <;> (try fin_cases k) <;>
      simp [ihxPair]
  pair_eq_self := by
    intro e
    rcases e with ⟨_ | _ | _, k⟩ | ⟨y, _ | _ | _ | _ | _⟩ | ⟨j, t⟩ <;> (try fin_cases k) <;>
      simp [ihxPair, ihxEnds]
  inner_mem := by rintro (_ | _ | v) k k' h <;> fin_cases k' <;> simp_all [ihxEnds]

/-- The diagram `H`: the vertex `0` carries the legs `3` and `0`, the vertex `1` the legs `1`
and `2`. -/
def ihxH : JacobiDiagram (.twist 0) Unit where
  ends := ihxEnds
  pair := ihxPair (.inner 0 2) (.inner 1 1) (.inner 1 2) (.inner 0 1)
  pair_pair := by
    intro e
    rcases e with ⟨_ | _ | _, k⟩ | ⟨y, _ | _ | _ | _ | _⟩ | ⟨j, t⟩ <;> (try fin_cases k) <;>
      simp [ihxPair]
  pair_eq_self := by
    intro e
    rcases e with ⟨_ | _ | _, k⟩ | ⟨y, _ | _ | _ | _ | _⟩ | ⟨j, t⟩ <;> (try fin_cases k) <;>
      simp [ihxPair, ihxEnds]
  inner_mem := by rintro (_ | _ | v) k k' h <;> fin_cases k' <;> simp_all [ihxEnds]

/-- The diagrams `I`, `X` and the third diagram form a triple of the IHX relation at the
vertices `0` and `1`. -/
theorem isIHX_ihxI : IsIHX ihxI ihxX ihxY := by
  refine ⟨0, 1, by decide, rfl, ?_, ?_⟩ <;> intro e <;>
    rcases e with ⟨_ | _ | _, k⟩ | ⟨y, _ | _ | _ | _ | _⟩ | ⟨j, t⟩ <;> (try fin_cases k) <;>
    simp [ihxI, ihxX, ihxY, ihxPair, Equiv.swap_apply_def, Equiv.Perm.mul_apply]

/-- `X` is `I` with the half-edges in the slots `1, 2` of the vertex `0` and in the slot `1` of
the vertex `1` moved cyclically. -/
theorem isRelabel_ihxI_ihxX (inst : DecidableEq (HalfEdge (.twist 0) Unit)) :
    IsRelabel (Equiv.swap (.inner 0 1) (.inner 0 2) * Equiv.swap (.inner 0 2) (.inner 1 1))
      ihxI ihxX := by
  intro e
  rcases e with ⟨_ | _ | _, k⟩ | ⟨y, _ | _ | _ | _ | _⟩ | ⟨j, t⟩ <;> (try fin_cases k) <;>
    simp [ihxI, ihxX, ihxPair, Equiv.swap_apply_def, Equiv.Perm.mul_apply]

/-- `H` is `I` with the half-edges in the slots `1, 2` of the two vertices moved cyclically. -/
theorem isRelabel_ihxI_ihxH (inst : DecidableEq (HalfEdge (.twist 0) Unit)) :
    IsRelabel (Equiv.swap (.inner 0 1) (.inner 0 2) * Equiv.swap (.inner 0 2) (.inner 1 1) *
      Equiv.swap (.inner 1 1) (.inner 1 2)) ihxI ihxH := by
  intro e
  rcases e with ⟨_ | _ | _, k⟩ | ⟨y, _ | _ | _ | _ | _⟩ | ⟨j, t⟩ <;> (try fin_cases k) <;>
    simp [ihxI, ihxH, ihxPair, Equiv.swap_apply_def, Equiv.Perm.mul_apply]

/-- The third diagram with the cyclic order at the vertex `1` reversed: the vertex `0` carries
the legs `1` and `2`, the vertex `1` the legs `3` and `0`. -/
def ihxZ : JacobiDiagram (.twist 0) Unit where
  ends := ihxEnds
  pair := ihxPair (.inner 1 2) (.inner 0 1) (.inner 0 2) (.inner 1 1)
  pair_pair := by
    intro e
    rcases e with ⟨_ | _ | _, k⟩ | ⟨y, _ | _ | _ | _ | _⟩ | ⟨j, t⟩ <;> (try fin_cases k) <;>
      simp [ihxPair]
  pair_eq_self := by
    intro e
    rcases e with ⟨_ | _ | _, k⟩ | ⟨y, _ | _ | _ | _ | _⟩ | ⟨j, t⟩ <;> (try fin_cases k) <;>
      simp [ihxPair, ihxEnds]
  inner_mem := by rintro (_ | _ | v) k k' h <;> fin_cases k' <;> simp_all [ihxEnds]

/-- Reversing the cyclic order at the vertex `1` of the third diagram is an instance of the
relation `IsAS`. -/
theorem isAS_ihxY_ihxZ : IsAS ihxY ihxZ := by
  refine ⟨1, by simp [ihxY, ihxEnds], ?_⟩
  intro e
  rcases e with ⟨_ | _ | _, k⟩ | ⟨y, _ | _ | _ | _ | _⟩ | ⟨j, t⟩ <;> (try fin_cases k) <;>
    simp [ihxY, ihxZ, ihxPair, Equiv.swap_apply_def]

/-- Exchanging the names of the two vertices is an isomorphism from the reversed third diagram
onto `H`. -/
theorem isIso_ihxZ_ihxH : IsIso ihxZ ihxH := by
  refine ⟨Equiv.swap (.inner 0 0) (.inner 1 0) * Equiv.swap (.inner 0 1) (.inner 1 1) *
    Equiv.swap (.inner 0 2) (.inner 1 2), ?_, ?_, ?_, fun _ t => t, ?_, ?_, ?_⟩
  · intro e
    rcases e with ⟨_ | _ | _, k⟩ | ⟨y, _ | _ | _ | _ | _⟩ | ⟨j, t⟩ <;> (try fin_cases k) <;>
      simp [ihxZ, ihxH, ihxPair, Equiv.swap_apply_def, Equiv.Perm.mul_apply]
  · rintro (_ | _ | v)
    · exact ⟨1, 0, fun k => by
        fin_cases k <;> simp [Equiv.swap_apply_def, Equiv.Perm.mul_apply]⟩
    · exact ⟨0, 0, fun k => by
        fin_cases k <;> simp [Equiv.swap_apply_def, Equiv.Perm.mul_apply]⟩
    · exact ⟨v + 2, 0, fun k => by simp [Equiv.swap_apply_def, Equiv.Perm.mul_apply]⟩
  · exact fun y n => ⟨n, by simp [Equiv.swap_apply_def, Equiv.Perm.mul_apply]⟩
  · exact fun j t => by simp [Equiv.swap_apply_def, Equiv.Perm.mul_apply]
  · exact fun a s t _ _ h => h
  · exact fun j s t u _ _ _ hst htu => Or.inl ⟨hst, htu⟩

/-- The diagrams `I` and `X` differ: the leg `0` ends in different slots. -/
theorem ihxI_ne_ihxX : ihxI ≠ ihxX := fun h => by
  have h' := congrArg (fun D => D.pair (.leg () 0)) h
  simp [ihxI, ihxX, ihxPair] at h'

/-- The diagrams `I` and `H` differ: the leg `0` ends in different slots. -/
theorem ihxI_ne_ihxH : ihxI ≠ ihxH := fun h => by
  have h' := congrArg (fun D => D.pair (.leg () 0)) h
  simp [ihxI, ihxH, ihxPair] at h'

/-- The diagrams `X` and `H` differ: the leg `3` ends at different vertices. -/
theorem ihxX_ne_ihxH : ihxX ≠ ihxH := fun h => by
  have h' := congrArg (fun D => D.pair (.leg () 3)) h
  simp [ihxX, ihxH, ihxPair] at h'

end JacobiDiagram
