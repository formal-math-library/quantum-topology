/-
The first step of the change of a colouring at a vertex.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.Gauge.Pillow
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.Gauge.SplitColouring
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.Moves.TwoThree

/-!
# A tetrahedron goes over to a new vertex

The bubble on a side of `t₀` through the link edge at `v` and the 2–3 move on the side that `t₀`
then shares with the second new tetrahedron give the complex split along `{t₀}`. The four pieces
of `t₀` are `t₀` with the new vertex in one of its places.

## Main results

* `SpineCalculus.TetComplex.Pillow.splitMove`: the 2–3 move.
* `SpineCalculus.TetComplex.rankedSum_eq_splitColouring`: the split keeps the state sum.
-/

open scoped Classical
open Finset

noncomputable section

namespace SpineCalculus

namespace TetComplex

universe w₁ w v

namespace Pillow

variable {K : TetComplex} (P : K.Pillow)

/-- The vertex at which the split takes place. -/
abbrev centre : K.Vertex :=
  K.vertex P.base (P.σ 0)

/-- The side of `t₀` opposite to a place other than that of the centre looks out. -/
def cut (q : Fin 4) (hq : q ≠ 0) : K.CutSide P.centre {P.base} :=
  ⟨(P.base, P.σ q, P.σ 0), mem_singleton_self _, rfl, P.σ.injective.ne hq.symm,
    fun h => K.mate_fst_ne _ (mem_singleton.1 h)⟩

/-- `t₀` with the new vertex in a place. -/
def piece (q : Fin 4) : K.SplitTet P.centre {P.base} :=
  if h : q = 0 then .inl P.base else .inr (P.cut q h)

/-- Every side that looks out is opposite to one of the three places. -/
theorem exists_cut (p : K.CutSide P.centre {P.base}) : ∃ q hq, P.cut q hq = p := by
  obtain ⟨⟨u, j, i⟩, hu, hi, hij, hout⟩ := p
  obtain rfl := mem_singleton.1 hu
  obtain rfl : i = P.σ 0 := K.vertex_injective _ hi
  obtain ⟨q, rfl⟩ := P.σ.surjective j
  exact ⟨q, fun h => hij (by rw [h]), rfl⟩

/-- Every tetrahedron after the split is an old one or a piece. -/
theorem exists_piece (x : K.SplitTet P.centre {P.base}) :
    (∃ t, t ≠ P.base ∧ x = .inl t) ∨ ∃ q, x = P.piece q := by
  rcases x with t | p
  · by_cases h : t = P.base
    · exact .inr ⟨0, by simp [piece, h]⟩
    · exact .inl ⟨t, h, rfl⟩
  · obtain ⟨q, hq, rfl⟩ := P.exists_cut p
    exact .inr ⟨q, by simp [piece, hq]⟩

/-- A vertex of a piece. -/
theorem splitVertex_piece (q a : Fin 4) :
    splitVertex (P.piece q) (P.σ a) =
      if a = q then none else some (K.vertex P.base (P.σ a)) := by
  have hv : ∀ a, K.vertex P.base (P.σ a) = P.centre ↔ a = 0 := fun a =>
    ⟨fun h => P.σ.injective (K.vertex_injective _ h), fun h => by rw [h]⟩
  unfold piece
  split_ifs with hq ha ha <;> simp_all [splitVertex, cut]

/-- The edge from the new vertex to a place, the centre standing for the edge between the two. -/
def newName (q : Fin 4) : K.SplitEdge :=
  if q = 0 then .inr () else .inl (K.edge P.base (P.σ 0) (P.σ q), true)

/-- The name of an edge of a piece. -/
theorem splitEdge_piece (q a b : Fin 4) (hab : a ≠ b) :
    splitEdge (P.piece q) (P.σ a) (P.σ b) = if a = q then P.newName b
      else if b = q then P.newName a else .inl (K.edge P.base (P.σ a) (P.σ b), false) := by
  have hv : ∀ a, K.vertex P.base (P.σ a) = P.centre ↔ a = 0 := fun a =>
    ⟨fun h => P.σ.injective (K.vertex_injective _ h), fun h => by rw [h]⟩
  unfold piece
  by_cases hq : q = 0
  · subst hq
    by_cases ha : a = 0
    · subst ha
      simp [splitEdge, hv, newName, hab.symm]
    by_cases hb : b = 0
    · subst hb
      simp [splitEdge, hv, newName, hab, K.edge_symm P.base (P.σ a) (P.σ 0)]
    · simp [splitEdge, hv, ha, hb]
  · by_cases ha : a = q
    · subst ha
      by_cases hb : b = 0 <;> simp [splitEdge, cut, newName, hq, hb]
    by_cases hb : b = q
    · subst hb
      by_cases ha' : a = 0 <;> simp [splitEdge, cut, newName, hq, ha, ha']
    · simp [splitEdge, cut, hq, ha, hb]

/-- The name of the face of a piece opposite to a place. -/
def pieceCell (q a : Fin 4) : K.SplitCell :=
  if a = q then .inl (K.faceOf P.base (P.σ q), false)
  else if q = 0 then .inl (K.faceOf P.base (P.σ a), true)
  else if a = 0 then .inl (K.faceOf P.base (P.σ q), true)
  else .inr (K.edge P.base (P.σ 0) (P.σ (2 - a - q)))

/-- The name of the face of a piece. -/
theorem splitCell_piece (q a : Fin 4) : splitCell (P.piece q, P.σ a) = P.pieceCell q a := by
  have hv : ∀ a, K.vertex P.base (P.σ a) = P.centre ↔ a = 0 := fun a =>
    ⟨fun h => P.σ.injective (K.vertex_injective _ h), fun h => by rw [h]⟩
  have key : ∀ σ : Equiv.Perm (Fin 4), ∀ a q, a ≠ q → a ≠ 0 → q ≠ 0 →
      2 - σ a - σ q - σ 0 = σ (2 - a - q) := by
    decide
  unfold piece pieceCell
  split_ifs with hq ha ha h0
  · subst hq ha
    simp [splitCell]
  · subst hq
    simp [splitCell, hv, ha]
  · subst ha
    simp [splitCell, cut]
  · subst h0
    simp [splitCell, cut, ha]
  · simp [splitCell, cut, ha, h0, key P.σ a q ha h0 hq]

/-- The names of the edges of the complex split along `{t₀}`. -/
def edgeName : (K.Edge ⊕ Fin 3) ⊕ Unit → K.SplitEdge
  | .inl (.inl e) => .inl (e, false)
  | .inl (.inr i) => P.newName i.castSucc
  | .inr () => P.newName 3

/-- The edge from the new vertex to a place, before the naming. -/
def newEdge (q : Fin 4) : (K.Edge ⊕ Fin 3) ⊕ Unit :=
  if q = 3 then .inr () else .inl (.inr (newIndex q))

/-- It has the name of that edge. -/
theorem edgeName_newEdge (q : Fin 4) : P.edgeName (newEdge q) = P.newName q := by
  fin_cases q <;> rfl

/-- Edges of `t₀` at the centre are told apart by their other ends. -/
theorem edge_centre_inj {p q : Fin 4} (hp : p ≠ 0) (hq : q ≠ 0)
    (h : K.edge P.base (P.σ 0) (P.σ p) = K.edge P.base (P.σ 0) (P.σ q)) : p = q := by
  have h' := congrArg K.ends h
  rw [K.ends_edge _ _ _ (P.σ.injective.ne hp.symm), K.ends_edge _ _ _ (P.σ.injective.ne hq.symm),
    Sym2.congr_right] at h'
  exact P.σ.injective (K.vertex_injective _ h')

/-- The new names are distinct. -/
theorem newName_injective : Function.Injective P.newName := by
  intro p q h
  unfold newName at h
  split_ifs at h with hp hq hq
  · exact hp.trans hq.symm
  · exact P.edge_centre_inj hp hq (congrArg Prod.fst (Sum.inl_injective h))

/-- The names are distinct. -/
theorem edgeName_injective : Function.Injective P.edgeName := by
  have hnew : ∀ e q, (.inl (e, false) : K.SplitEdge) ≠ P.newName q := fun e q h => by
    unfold newName at h
    split_ifs at h
    simp at h
  rintro ((e | i) | ⟨⟩) ((e' | i') | ⟨⟩) h <;> simp only [edgeName] at h
  · rw [(Prod.mk.injEq .. ▸ Sum.inl_injective h : e = e' ∧ _).1]
  · exact absurd h (hnew _ _)
  · exact absurd h (hnew _ _)
  · exact absurd h.symm (hnew _ _)
  · rw [Fin.castSucc_injective _ (P.newName_injective h)]
  · exact absurd (P.newName_injective h) (Fin.castSucc_lt_last i).ne
  · exact absurd h.symm (hnew _ _)
  · exact absurd (P.newName_injective h).symm (Fin.castSucc_lt_last i').ne
  · rfl

/-- They occur. -/
theorem edgeName_occurs (x : (K.Edge ⊕ Fin 3) ⊕ Unit) :
    ∃ (t : K.SplitTet P.centre {P.base}) (a b : Fin 4), a ≠ b ∧ splitEdge t a b = P.edgeName x := by
  have hnew : ∀ q, ∃ (t : K.SplitTet P.centre {P.base}) (a b : Fin 4),
      a ≠ b ∧ splitEdge t a b = P.newName q := fun q => by
    obtain ⟨p, hp⟩ : ∃ p : Fin 4, p ≠ q := exists_ne q
    exact ⟨P.piece p, P.σ p, P.σ q, P.σ.injective.ne hp,
      (P.splitEdge_piece p p q hp).trans (if_pos rfl)⟩
  rcases x with (e | i) | u
  · obtain ⟨t, a, b, hab, rfl⟩ := K.exists_edge_eq e
    by_cases ht : t = P.base
    · subst ht
      obtain ⟨a, rfl⟩ := P.σ.surjective a
      obtain ⟨b, rfl⟩ := P.σ.surjective b
      obtain ⟨q, hqa, hqb⟩ : ∃ q : Fin 4, a ≠ q ∧ b ≠ q :=
        (by decide : ∀ a b : Fin 4, ∃ q, a ≠ q ∧ b ≠ q) a b
      exact ⟨P.piece q, P.σ a, P.σ b, hab,
        by rw [P.splitEdge_piece q a b (fun h => hab (by rw [h])), if_neg hqa, if_neg hqb]; rfl⟩
    · exact ⟨.inl t, a, b, hab, by simp [splitEdge, edgeName, ht]⟩
  · exact hnew _
  · exact hnew _

/-- They are all names. -/
theorem exists_edgeName (t : K.SplitTet P.centre {P.base}) (a b : Fin 4) (hab : a ≠ b) :
    ∃ x, P.edgeName x = splitEdge t a b := by
  rcases P.exists_piece t with ⟨t, ht, rfl⟩ | ⟨q, rfl⟩
  · exact ⟨.inl (.inl (K.edge t a b)), by simp [splitEdge, edgeName, ht]⟩
  · obtain ⟨a, rfl⟩ := P.σ.surjective a
    obtain ⟨b, rfl⟩ := P.σ.surjective b
    rw [P.splitEdge_piece q a b fun h => hab (by rw [h])]
    split_ifs
    · exact ⟨_, P.edgeName_newEdge b⟩
    · exact ⟨_, P.edgeName_newEdge a⟩
    · exact ⟨.inl (.inl _), rfl⟩

/-- The names of the faces of the complex split along `{t₀}`. -/
def faceNames : (K.Face ⊕ Fin 3) ⊕ Fin 3 → K.SplitCell
  | .inl (.inl f) => .inl (f, false)
  | .inl (.inr i) => P.pieceCell 3 i.castSucc
  | .inr i => ![P.pieceCell 1 2, P.pieceCell 0 2, P.pieceCell 0 1] i

/-- The name of the face between two pieces does not depend on their order. -/
theorem pieceCell_comm {p q : Fin 4} (h : p ≠ q) : P.pieceCell p q = P.pieceCell q p := by
  unfold pieceCell
  rw [if_neg h.symm, if_neg h]
  by_cases hp : p = 0 <;> by_cases hq : q = 0
  · exact absurd (hp.trans hq.symm) h
  · simp [hp, hq]
  · simp [hp, hq]
  · simp [hp, hq, (by decide : ∀ p q : Fin 4, 2 - q - p = 2 - p - q) p q]

/-- Every name is one of the listed ones. -/
theorem exists_faceNames (x : K.SplitTet P.centre {P.base} × Fin 4) :
    ∃ y, P.faceNames y = splitCell x := by
  obtain ⟨x, a⟩ := x
  rcases P.exists_piece x with ⟨t, ht, rfl⟩ | ⟨q, rfl⟩
  · exact ⟨.inl (.inl (K.faceOf t a)), by simp [splitCell, faceNames, ht]⟩
  · obtain ⟨a, rfl⟩ := P.σ.surjective a
    rw [P.splitCell_piece]
    by_cases h : a = q
    · exact ⟨.inl (.inl (K.faceOf P.base (P.σ q))), by simp [faceNames, pieceCell, h]⟩
    obtain ⟨i, hi⟩ : ∃ i : Fin 6, (q, a) = (![(3, 0), (3, 1), (3, 2), (1, 2), (0, 2), (0, 1)] :
        Fin 6 → Fin 4 × Fin 4) i ∨ (a, q) = (![(3, 0), (3, 1), (3, 2), (1, 2), (0, 2), (0, 1)] :
        Fin 6 → Fin 4 × Fin 4) i := by
      revert h
      revert a q
      decide
    refine ⟨![.inl (.inr 0), .inl (.inr 1), .inl (.inr 2), .inr 0, .inr 1, .inr 2] i, ?_⟩
    rcases hi with hi | hi
    · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ hi.trans (Prod.mk.eta).symm
      fin_cases i <;> rfl
    · rw [P.pieceCell_comm (Ne.symm h)]
      obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ hi.trans (Prod.mk.eta).symm
      fin_cases i <;> rfl

/-- The listed names occur. -/
theorem faceNames_occurs (y : (K.Face ⊕ Fin 3) ⊕ Fin 3) :
    ∃ x : K.SplitTet P.centre {P.base} × Fin 4, splitCell x = P.faceNames y := by
  rcases y with (f | i) | i
  · obtain ⟨t, a, rfl⟩ := K.exists_faceOf_eq f
    by_cases ht : t = P.base
    · subst ht
      obtain ⟨a, rfl⟩ := P.σ.surjective a
      exact ⟨(P.piece a, P.σ a), by simp [P.splitCell_piece, pieceCell, faceNames]⟩
    · exact ⟨(.inl t, a), by simp [splitCell, faceNames, ht]⟩
  · exact ⟨(P.piece 3, P.σ i.castSucc), P.splitCell_piece _ _⟩
  · exact ⟨(P.piece (![1, 0, 0] i), P.σ (![2, 2, 1] i)),
      by rw [P.splitCell_piece]; fin_cases i <;> rfl⟩

/-- The faces of a tetrahedron are distinct. -/
theorem faceOf_injective : Function.Injective fun q => K.faceOf P.base (P.σ q) := fun p q h =>
  P.σ.injective <| by
    rcases K.eq_or_eq_mate (x := (P.base, P.σ q)) (y := (P.base, P.σ p)) h with h' | h'
    · exact congrArg Prod.snd h'
    · exact absurd (congrArg Prod.fst h').symm (K.mate_fst_ne _)

/-- The listed names are distinct. -/
theorem faceNames_injective : Function.Injective P.faceNames := by
  intro y y' h
  have hf := fun {p q : Fin 4} (h : K.faceOf P.base (P.σ p) = K.faceOf P.base (P.σ q)) =>
    P.faceOf_injective h
  have he := @P.edge_centre_inj
  rcases y with (f | i) | i <;> rcases y' with (f' | i') | i' <;>
    first
    | (simp only [faceNames, Sum.inl.injEq, Prod.mk.injEq, and_true] at h; rw [h])
    | (fin_cases i <;> simp [faceNames, pieceCell] at h; done)
    | (fin_cases i' <;> simp [faceNames, pieceCell] at h; done)
    | (fin_cases i <;> fin_cases i' <;> simp [faceNames, pieceCell] at h ⊢ <;>
        first
        | exact absurd (hf h) (by decide)
        | exact absurd (he (by decide) (by decide) h) (by decide))

variable (hX : K.IsSplitSet P.centre {P.base})

/-- The link edge at the centre. -/
abbrev linkEdge : K.Edge :=
  K.edge P.base (P.σ 0) (P.σ 2)

/-- The complex split along `{t₀}`. -/
abbrev split : TetComplex :=
  (splitData hX P.linkEdge).complex

/-- The edges of the complex split along `{t₀}`. -/
def splitEdgeEquiv : (K.Edge ⊕ Fin 3) ⊕ Unit ≃ (P.split hX).Edge :=
  Equiv.ofBijective (fun x => ⟨P.edgeName x, P.edgeName_occurs x⟩)
    ⟨fun x y h => P.edgeName_injective (congrArg Subtype.val h), fun ⟨x, t, a, b, hab, hx⟩ => by
      obtain ⟨y, hy⟩ := P.exists_edgeName t a b hab
      exact ⟨y, Subtype.ext (hy.trans hx)⟩⟩

/-- The faces of the complex split along `{t₀}`. -/
def splitFaceEquiv : (K.Face ⊕ Fin 3) ⊕ Fin 3 ≃ (P.split hX).Face :=
  Equiv.ofBijective (fun y => ⟨P.faceNames y, P.faceNames_occurs y⟩)
    ⟨fun x y h => P.faceNames_injective (congrArg Subtype.val h), fun ⟨x, z, hz⟩ => by
      obtain ⟨y, hy⟩ := P.exists_faceNames z
      exact ⟨y, Subtype.ext (hy.trans hz)⟩⟩

/-- The tetrahedra kept by the 2–3 move: the old ones and the far new one. -/
abbrev Kept : Type :=
  {t : K.Tet // t ≠ P.base} ⊕ Unit

/-- The places of the corners of the two new tetrahedra in the bubble. -/
theorem order_symm (j : Fin 2) (q : Fin 4) :
    (P.order j).symm (P.σ q) = if j = 0 then q else Equiv.swap 0 2 q := by
  rw [Equiv.symm_apply_eq]
  fin_cases j <;> simp [Pillow.order]

/-- The tetrahedra before the 2–3 move. -/
def tetBefore : P.Kept ⊕ Fin 2 ≃ K.Tet ⊕ Fin 2 where
  toFun
    | .inl (.inl t) => .inl t.1
    | .inl (.inr _) => .inr 0
    | .inr j => if j = 0 then .inr 1 else .inl P.base
  invFun
    | .inl t => if h : t = P.base then .inr 1 else .inl (.inl ⟨t, h⟩)
    | .inr j => if j = 0 then .inl (.inr ()) else .inr 0
  left_inv := by
    rintro ((⟨t, ht⟩ | u) | j)
    · simp [ht]
    · simp
    · fin_cases j <;> simp
  right_inv := by
    rintro (t | j)
    · by_cases h : t = P.base <;> simp [h]
    · fin_cases j <;> simp

/-- The tetrahedra after the 2–3 move. -/
def tetAfter : P.Kept ⊕ Fin 3 ≃ K.SplitTet P.centre {P.base} :=
  Equiv.ofBijective (Sum.elim (Sum.elim (fun t => .inl t.1) fun _ => P.piece 3)
      fun j => P.piece (![2, 1, 0] j)) <| by
    have hp : Function.Injective P.piece := fun p q h => by
      unfold piece at h
      split_ifs at h with hp hq hq
      · exact hp.trans hq.symm
      · simp only [cut, Sum.inr.injEq, Subtype.mk.injEq, Prod.mk.injEq, true_and, and_true] at h
        exact P.σ.injective h
    have hne : ∀ t q, t ≠ P.base → (.inl t : K.SplitTet P.centre {P.base}) ≠ P.piece q :=
      fun t q ht h => by
        unfold piece at h
        split_ifs at h
        exact ht (Sum.inl_injective h)
    refine ⟨?_, fun x => ?_⟩
    · rintro ((t | u) | j) ((t' | u') | j') h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
      · rw [Subtype.ext (Sum.inl_injective h)]
      · exact absurd h (hne _ _ t.2)
      · exact absurd h (hne _ _ t.2)
      · exact absurd h.symm (hne _ _ t'.2)
      · rfl
      · exact absurd (hp h) ((by decide : ∀ j : Fin 3, (3 : Fin 4) ≠ ![2, 1, 0] j) j')
      · exact absurd h.symm (hne _ _ t'.2)
      · exact absurd (hp h).symm ((by decide : ∀ j : Fin 3, (3 : Fin 4) ≠ ![2, 1, 0] j) j)
      · exact congrArg Sum.inr ((by decide : Function.Injective ![(2 : Fin 4), 1, 0]) (hp h))
    · rcases P.exists_piece x with ⟨t, ht, rfl⟩ | ⟨q, rfl⟩
      · exact ⟨.inl (.inl ⟨t, ht⟩), rfl⟩
      · obtain ⟨y, hy⟩ := (by decide : ∀ q : Fin 4, ∃ y : Unit ⊕ Fin 3,
          Sum.elim (fun _ => 3) (![2, 1, 0] : Fin 3 → Fin 4) y = q) q
        rcases y with u | j <;> simp only [Sum.elim_inl, Sum.elim_inr] at hy <;> subst hy
        · exact ⟨.inl (.inr ()), rfl⟩
        · exact ⟨.inr j, rfl⟩

/-- The places of the five vertices in the listing of `t₀`. -/
def fivePlace : Fin 5 → Fin 4 :=
  ![0, 3, 1, 0, 2]

/-- The five vertices of the bipyramid. -/
def fivePoint (a : Fin 5) : Option K.Vertex :=
  if a = 3 then none else some (K.vertex P.base (P.σ (fivePlace a)))

/-- The ten edges of the bipyramid, before the naming. -/
def fiveEdge (a b : Fin 5) : (K.Edge ⊕ Fin 3) ⊕ Unit :=
  if a = 3 then newEdge (fivePlace b) else if b = 3 then newEdge (fivePlace a)
  else .inl (.inl (K.edge P.base (P.σ (fivePlace a)) (P.σ (fivePlace b))))

/-- The increasing listings of the three new tetrahedra in the listing of `t₀`. -/
def fiveListing : Fin 3 → Equiv.Perm (Fin 4) :=
  ![Equiv.swap 1 2 * Equiv.swap 1 3, Equiv.swap 1 2 * Equiv.swap 1 3,
    Equiv.swap 0 3 * Equiv.swap 2 3]

/-- The listings follow the five vertices, the new one in the place of the piece. -/
theorem fiveListing_spec : ∀ (j : Fin 3) (a : Fin 4),
    (fiveListing j a = ![2, 1, 0] j ↔ newPoint j a = 3) ∧
      (newPoint j a ≠ 3 → fivePlace (newPoint j a) = fiveListing j a) := by
  decide

/-- **The 2–3 move** to the complex split along `{t₀}`. -/
def splitMove : P.complex.TwoThree (P.split hX) where
  vertexMap := Function.Embedding.refl _
  edgeMap := P.splitEdgeEquiv hX
  OuterFace := K.Face ⊕ Fin 3
  face := { toFun := fun y => P.faceName (Sum.elim (Sum.map Sum.inl id) (fun _ => .inl (.inr ())) y)
            invFun := fun f =>
              Sum.elim (Sum.elim (fun f => .inl (.inl f)) fun _ => .inr ())
                (fun i => .inl (.inr i)) (P.faceName.symm f)
            left_inv := by rintro ((f | i) | u) <;> simp
            right_inv := fun f => by
              obtain ⟨((f | u) | i), rfl⟩ := P.faceName.surjective f <;> simp }
  face' := P.splitFaceEquiv hX
  Kept := P.Kept
  tet := P.tetBefore
  tet' := P.tetAfter
  vertex_kept t a := by
    rcases t with ⟨t, ht⟩ | u
    · exact if_neg fun h => ht (mem_singleton.1 h.1)
    · obtain ⟨a, rfl⟩ := P.σ.surjective a
      show splitVertex (P.piece 3) (P.σ a) = P.vertex (.inr 0) (P.σ a)
      rw [P.splitVertex_piece]
      simp [Pillow.vertex, Pillow.order, Pillow.point]
  edge_kept t a b hab := by
    show (splitData hX P.linkEdge).edge _ a b = _
    simp only [splitData, dif_neg hab]
    refine Subtype.ext ?_
    rcases t with ⟨t, ht⟩ | u
    · show splitEdge (.inl t) a b = .inl (K.edge t a b, false)
      simp [splitEdge, ht]
    · obtain ⟨a, rfl⟩ := P.σ.surjective a
      obtain ⟨b, rfl⟩ := P.σ.surjective b
      show splitEdge (P.piece 3) (P.σ a) (P.σ b) =
        P.edgeName (.inl (P.edge (.inr 0) (P.σ a) (P.σ b)))
      rw [P.splitEdge_piece 3 a b fun h => hab (by rw [h])]
      simp only [Pillow.edge, Pillow.order, if_pos, Equiv.symm_apply_apply, pairEdge]
      have hidx : ∀ q : Fin 4, q ≠ 3 → (newIndex q).castSucc = q := by decide
      have h : a ≠ b := fun h => hab (by rw [h])
      split_ifs with ha hb
      · simp [edgeName, hidx b fun hb => h (ha.trans hb.symm)]
      · simp [edgeName, hidx a ha]
      · rfl
  face_kept t a := by
    rcases t with ⟨t, ht⟩ | u
    · refine ⟨.inl (K.faceOf t a), ?_, Subtype.ext ?_⟩
      · show P.complex.faceOf (.inl t) a = P.faceName (.inl (.inl (K.faceOf t a)))
        rw [P.faceOf_eq, P.cell_old fun h => ht (congrArg Prod.fst h)]
      · refine ((splitData hX P.linkEdge).faceOf_val _ a).trans ?_
        show splitCell (.inl t, a) = .inl (K.faceOf t a, false)
        simp [splitCell, ht]
    · obtain ⟨a, rfl⟩ := P.σ.surjective a
      refine ⟨![.inr 0, .inr 1, .inr 2, .inl P.face] a, ?_, Subtype.ext ?_⟩
      · show P.complex.faceOf (.inr 0) (P.σ a) = P.faceName _
        rw [P.faceOf_eq]
        congr 1
        fin_cases a <;> simp [Pillow.cell, Pillow.order, bubbleFace]
      · refine ((splitData hX P.linkEdge).faceOf_val _ _).trans ?_
        show splitCell (P.piece 3, P.σ a) =
          P.faceNames (.inl (![.inr 0, .inr 1, .inr 2, .inl P.face] a))
        rw [P.splitCell_piece]
        fin_cases a <;> simp [faceNames, pieceCell, Pillow.face]
  point := P.fivePoint
  point_injective := by
    have key : ∀ a b : Fin 5, a ≠ 3 → b ≠ 3 → fivePlace a = fivePlace b → a = b := by decide
    intro a b h
    unfold fivePoint at h
    split_ifs at h with ha hb hb
    · exact ha.trans hb.symm
    · exact key a b ha hb (P.σ.injective (K.vertex_injective _ (Option.some_injective _ h)))
  order j := P.σ * ![Equiv.swap 0 2 * Equiv.swap 2 3, Equiv.swap 1 2 * Equiv.swap 1 3] j
  sign_order j := by
    fin_cases j <;> simp [P.sign_σ]
  order' j := P.σ * fiveListing j
  sign_order' j := by
    fin_cases j <;> simp [P.sign_σ, fiveListing]
  vertex_old j a := by
    fin_cases j <;> fin_cases a <;>
      simp [tetBefore, Pillow.vertex, order_symm, Pillow.point, fivePoint, fivePlace, oldPoint,
        Equiv.swap_apply_def]
  vertex_new j a := by
    show splitVertex (P.piece (![2, 1, 0] j)) (P.σ (fiveListing j a)) = _
    rw [P.splitVertex_piece, fivePoint]
    obtain ⟨h, h'⟩ := fiveListing_spec j a
    by_cases hn : newPoint j a = 3
    · simp [if_pos (h.2 hn), hn]
    · simp [if_neg (mt h.1 hn), hn, h' hn]
  span a b := P.splitEdgeEquiv hX (P.fiveEdge a b)
  edge_old j a b h := by
    congr 1
    revert h
    fin_cases j <;> fin_cases a <;> fin_cases b <;>
      simp [tetBefore, Pillow.edge, order_symm, pairEdge, fiveEdge, newEdge, fivePlace, oldPoint,
        newIndex, Equiv.swap_apply_def]
  edge_new j a b h := by
    have hne : fiveListing j a ≠ fiveListing j b := (fiveListing j).injective.ne h.ne
    show (splitData hX P.linkEdge).edge (P.piece (![2, 1, 0] j)) (P.σ (fiveListing j a))
      (P.σ (fiveListing j b)) = _
    simp only [splitData, dif_neg (P.σ.injective.ne hne)]
    refine Subtype.ext ?_
    show splitEdge _ _ _ = P.edgeName (P.fiveEdge (newPoint j a) (newPoint j b))
    rw [P.splitEdge_piece _ _ _ hne]
    obtain ⟨ha, ha'⟩ := fiveListing_spec j a
    obtain ⟨hb, hb'⟩ := fiveListing_spec j b
    unfold fiveEdge
    by_cases hna : newPoint j a = 3
    · have hnb : newPoint j b ≠ 3 := fun hnb => hne ((ha.2 hna).trans (hb.2 hnb).symm)
      rw [if_pos (ha.2 hna), if_pos hna, P.edgeName_newEdge, hb' hnb]
    · by_cases hnb : newPoint j b = 3
      · rw [if_neg (mt ha.1 hna), if_pos (hb.2 hnb), if_neg hna, if_pos hnb, P.edgeName_newEdge,
          ha' hna]
      · rw [if_neg (mt ha.1 hna), if_neg (mt hb.1 hnb), if_neg hna, if_neg hnb, ha' hna, hb' hnb]
        rfl
  span_axis := by simp [fiveEdge, newEdge, fivePlace]
  outer := ![![.inr 0, .inr 1, .inr 2], fun q => .inl (K.faceOf P.base (P.σ q.castSucc))]
  face_old j a := by
    show P.complex.faceOf _ _ = P.faceName _
    rw [P.faceOf_eq]
    congr 1
    fin_cases j <;> fin_cases a <;>
      simp [tetBefore, Pillow.cell, order_symm, bubbleFace, oldFace, Equiv.swap_apply_def]
  face_new j a := by
    refine Subtype.ext (((splitData hX P.linkEdge).faceOf_val _ _).trans ?_)
    show splitCell (P.piece (![2, 1, 0] j), P.σ (fiveListing j a)) = P.faceNames _
    rw [P.splitCell_piece]
    fin_cases j <;> fin_cases a <;> rfl
  link_kept e := by
    show P.edgeName (.inl e) ∈ K.splitLink P.linkEdge ↔ e ∈ P.complex.link
    rcases e with e | i
    · simp [edgeName, splitLink]
    · fin_cases i <;> simp [edgeName, newName, splitLink]
      exact fun h => absurd (P.edge_centre_inj (by decide) (by decide) h) (by decide)
  axis_notMem := by
    show P.edgeName (.inr ()) ∉ K.splitLink P.linkEdge
    simp [edgeName, newName, splitLink]
    exact fun h => absurd (P.edge_centre_inj (by decide) (by decide) h) (by decide)

variable {G : Type w₁} [AddCommGroup G] (Φ : K.Colouring G) (x : G)

/-- On an edge away from the new vertex the colouring after the split is the old one. -/
theorem splitColouring_old (e : K.Edge) (u : K.Vertex) (hu : u ∈ K.ends e) :
    (splitColouring hX P.linkEdge Φ x).value (P.splitEdgeEquiv hX (.inl (.inl e))) (some u) =
      Φ.value e u := by
  obtain ⟨w, hw⟩ : ∃ w, K.ends e = s(u, w) := ⟨_, (Sym2.other_spec hu).symm⟩
  have he : (P.split hX).ends (P.splitEdgeEquiv hX (.inl (.inl e))) = s(some u, some w) := by
    show K.splitEnds P.centre (.inl (e, false)) = _
    simp [splitEnds, hw]
  show collapseValue P.centre Φ (.inl (e, false)) (some u) +
    (if (P.split hX).otherEnd _ (some u) = none then x else 0) -
      (if (some u : Option K.Vertex) = none then x else 0) = _
  rw [otherEnd_eq he (fun h => K.ends_ne hw (Option.some_injective _ h))]
  simp [collapseValue]

/-- The colouring after the bubble. -/
def colouring : P.complex.Colouring G where
  value e z := (splitColouring hX P.linkEdge Φ x).value (P.splitEdgeEquiv hX (.inl e)) z
  value_neg e u w h := (splitColouring hX P.linkEdge Φ x).value_neg _ u w <| by
    show (P.split hX).ends ((P.splitMove hX).edgeMap (.inl e)) = _
    rw [(P.splitMove hX).ends_edgeMap, h]
    rfl
  value_add := by
    set Ψ := splitColouring hX P.linkEdge Φ x
    have hkept : ∀ (t : P.Kept) a b c, a ≠ b → b ≠ c → a ≠ c →
        Ψ.value (P.splitEdgeEquiv hX (.inl (P.edge (P.tetBefore (.inl t)) a c)))
            (P.vertex (P.tetBefore (.inl t)) a) =
          Ψ.value (P.splitEdgeEquiv hX (.inl (P.edge (P.tetBefore (.inl t)) a b)))
              (P.vertex (P.tetBefore (.inl t)) a) +
            Ψ.value (P.splitEdgeEquiv hX (.inl (P.edge (P.tetBefore (.inl t)) b c)))
              (P.vertex (P.tetBefore (.inl t)) b) := by
      intro t a b c hab hbc hac
      have h := Ψ.value_add ((P.splitMove hX).tet' (.inl t)) a b c hab hbc hac
      have he := fun a b h => (P.splitMove hX).edge_kept t a b h
      have hv := fun a => (P.splitMove hX).vertex_kept t a
      exact (congrArg₂ Ψ.value (he a c hac).symm (hv a).symm).trans (h.trans (congrArg₂ (· + ·)
        (congrArg₂ Ψ.value (he a b hab) (hv a)) (congrArg₂ Ψ.value (he b c hbc) (hv b))))
    intro t a b c hab hbc hac
    change Ψ.value (P.splitEdgeEquiv hX (.inl (P.edge t a c))) (P.vertex t a) =
      Ψ.value (P.splitEdgeEquiv hX (.inl (P.edge t a b))) (P.vertex t a) +
        Ψ.value (P.splitEdgeEquiv hX (.inl (P.edge t b c))) (P.vertex t b)
    rcases t with t | j
    · have hm : ∀ a b, a ≠ b → K.vertex t a ∈ K.ends (K.edge t a b) := fun a b h => by
        rw [K.ends_edge t a b h]; exact Sym2.mem_mk_left _ _
      simp only [Pillow.edge, Pillow.vertex]
      rw [P.splitColouring_old hX Φ x _ _ (hm a c hac),
        P.splitColouring_old hX Φ x _ _ (hm a b hab),
        P.splitColouring_old hX Φ x _ _ (hm b c hbc)]
      exact Φ.value_add t a b c hab hbc hac
    · rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) j with rfl | rfl
      · exact hkept (.inr ()) a b c hab hbc hac
      · rw [← (P.mirror 1 a).1, ← (P.mirror 1 b).1, ← (P.mirror 1 c).2 a, ← (P.mirror 1 b).2 a,
          ← (P.mirror 1 c).2 b]
        exact hkept (.inr ()) _ _ _ ((Equiv.injective _).ne hab) ((Equiv.injective _).ne hbc)
          ((Equiv.injective _).ne hac)

/-- The 2–3 move extends the colouring after the bubble to the one after the split. -/
theorem extends_splitMove :
    (P.splitMove hX).Extends (P.colouring hX Φ x) (splitColouring hX P.linkEdge Φ x) :=
  fun _ _ _ => rfl

/-- The colouring after the bubble extends the old one. -/
theorem extends_bubble : P.bubble.Extends (P.colouring hX Φ x) Φ :=
  fun e u hu => P.splitColouring_old hX Φ x e u hu

variable {Φ x} {Y : Set G} {k : Type w} [Field k] {Λ : Type v} [DecidableEq Λ]
  {S : SymbolSystem G Y k Λ}

include hX in
/-- The bubble and the 2–3 move keep the state sum. -/
theorem rankedSum_eq (hS : S.IsRankFree) (hΦ : Φ.IsAdmissible Y)
    (hΦ' : (Φ.shift (Pi.single P.centre x)).IsAdmissible Y) (hx : x ∉ Y) (hx' : -x ∉ Y)
    (rk : K.Vertex ↪ ℕ) (rk' : (P.split hX).Vertex ↪ ℕ) :
    K.rankedSum rk S Φ = (P.split hX).rankedSum rk' S (splitColouring hX P.linkEdge Φ x) := by
  have hadm := isAdmissible_splitColouring hX P.linkEdge hΦ hΦ' hx hx'
  have hb := (P.splitMove hX).isAdmissible_of_extends (P.extends_splitMove hX Φ x) hadm
  obtain ⟨rk₀, -⟩ := exists_rank_strictMono (V := P.complex.Vertex) ![] (fun a => a.elim0)
  rw [← P.bubble.rankedSum_eq hS (P.extends_bubble hX Φ x) hb rk₀ rk]
  exact (P.splitMove hX).rankedSum_eq hS (P.extends_splitMove hX Φ x) hadm rk₀ rk'

end Pillow

variable {K : TetComplex}

/-- A link edge of a tetrahedron gives the place of a bubble with a given first end. -/
theorem exists_pillow (t₀ : K.Tet) {i s : Fin 4} (his : i ≠ s) (hl : K.edge t₀ i s ∈ K.link) :
    ∃ P : K.Pillow, P.base = t₀ ∧ P.σ 0 = i ∧ P.σ 2 = s := by
  obtain ⟨σ, hσ, rfl, rfl⟩ := (by decide : ∀ i s : Fin 4, i ≠ s →
    ∃ σ : Equiv.Perm (Fin 4), Equiv.Perm.sign σ = 1 ∧ σ 0 = i ∧ σ 2 = s) i s his
  exact ⟨⟨t₀, σ, hσ, hl⟩, rfl, rfl, rfl⟩

/-- **The first step of the change of colouring.** One tetrahedron with the link edge at `v` goes
over to a new vertex, where the colouring is changed by `x`; the state sum is kept. -/
theorem rankedSum_eq_splitColouring {G : Type w₁} [AddCommGroup G] {Y : Set G} {k : Type w}
    [Field k] {Λ : Type v} [DecidableEq Λ] {S : SymbolSystem G Y k Λ} (hS : S.IsRankFree)
    {Φ : K.Colouring G} {x : G} {v : K.Vertex} {t₀ : K.Tet} {i s : Fin 4}
    (hi : K.vertex t₀ i = v) (his : s ≠ i) (hl : K.edge t₀ i s ∈ K.link)
    (hX : K.IsSplitSet v {t₀}) (hΦ : Φ.IsAdmissible Y)
    (hΦ' : (Φ.shift (Pi.single v x)).IsAdmissible Y) (hx : x ∉ Y) (hx' : -x ∉ Y)
    (rk : K.Vertex ↪ ℕ) (rk' : (splitData hX (K.edge t₀ i s)).complex.Vertex ↪ ℕ) :
    K.rankedSum rk S Φ = (splitData hX (K.edge t₀ i s)).complex.rankedSum rk' S
      (splitColouring hX (K.edge t₀ i s) Φ x) := by
  obtain ⟨P, rfl, rfl, rfl⟩ := exists_pillow t₀ his.symm hl
  subst hi
  exact P.rankedSum_eq hX hS hΦ hΦ' hx hx' rk rk'

end TetComplex

end SpineCalculus

end
