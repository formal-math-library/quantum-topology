/-
A bubble blown up on a face of a tetrahedron.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.Gauge.Mates
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.Gauge.CellData
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.Moves.Bubble

/-!
# The bubble on a side of a tetrahedron

For an even listing `σ` of a tetrahedron `t₀` whose edge `σ 0 σ 2` is in the link, the side
opposite to `σ 3` is blown up to two tetrahedra around a new vertex. The first of them is `t₀`
with the new vertex in the place `σ 3`, the second its mirror image, glued to `t₀`.

## Main definitions

* `SpineCalculus.TetComplex.Pillow`: the place of a bubble.
* `SpineCalculus.TetComplex.Pillow.complex`: the complex after the bubble.
* `SpineCalculus.TetComplex.Pillow.bubble`: the bubble move.
-/

open scoped Classical

noncomputable section

namespace SpineCalculus

namespace TetComplex

/-- The place of a bubble: an evenly listed tetrahedron with the edge `σ 0 σ 2` in the link. -/
structure Pillow (K : TetComplex) where
  /-- The tetrahedron. -/
  base : K.Tet
  /-- Its listing. -/
  σ : Equiv.Perm (Fin 4)
  /-- It is positive. -/
  sign_σ : Equiv.Perm.sign σ = 1
  /-- The edge from the first to the third vertex is in the link. -/
  link_mem : K.edge base (σ 0) (σ 2) ∈ K.link

namespace Pillow

variable {K : TetComplex} (P : K.Pillow)

/-- The listings of the two new tetrahedra. -/
def order (j : Fin 2) : Equiv.Perm (Fin 4) :=
  if j = 0 then P.σ else P.σ * Equiv.swap 0 2

/-- Both listings agree in the place of the new vertex. -/
theorem order_three (j : Fin 2) : P.order j 3 = P.σ 3 := by
  fin_cases j <;> simp [order, Equiv.swap_apply_of_ne_of_ne]

/-- The signs of the two listings. -/
theorem sign_order (j : Fin 2) : Equiv.Perm.sign (P.order j) = if j = 0 then 1 else -1 := by
  fin_cases j <;> simp [order, P.sign_σ]

/-- The four vertices of the bubble: three of the side blown up and the new one. -/
def point (q : Fin 4) : Option K.Vertex :=
  if q = 3 then none else some (K.vertex P.base (P.σ q))

/-- The vertices after the bubble. -/
def vertex : K.Tet ⊕ Fin 2 → Fin 4 → Option K.Vertex
  | .inl t, a => some (K.vertex t a)
  | .inr j, a => P.point ((P.order j).symm a)

/-- The number of a new edge, by its end on the side blown up. -/
def newIndex : Fin 4 → Fin 3 :=
  ![0, 1, 2, 0]

/-- The edge between two of the four vertices of the bubble. -/
def pairEdge (p q : Fin 4) : K.Edge ⊕ Fin 3 :=
  if p = 3 then .inr (newIndex q)
  else if q = 3 then .inr (newIndex p) else .inl (K.edge P.base (P.σ p) (P.σ q))

/-- It does not depend on the order of the two vertices. -/
theorem pairEdge_symm (p q : Fin 4) : P.pairEdge q p = P.pairEdge p q := by
  unfold pairEdge
  split_ifs with h h' <;> simp_all [K.edge_symm]

/-- The edges after the bubble. -/
def edge : K.Tet ⊕ Fin 2 → Fin 4 → Fin 4 → K.Edge ⊕ Fin 3
  | .inl t, a, b => .inl (K.edge t a b)
  | .inr j, a, b => P.pairEdge ((P.order j).symm a) ((P.order j).symm b)

/-- The ends of an edge after the bubble. -/
def ends : K.Edge ⊕ Fin 3 → Sym2 (Option K.Vertex)
  | .inl e => (K.ends e).map some
  | .inr q => s(some (K.vertex P.base (P.σ q.castSucc)), none)

/-- The ends of the edge between two of the four vertices. -/
theorem ends_pairEdge {p q : Fin 4} (h : p ≠ q) :
    P.ends (P.pairEdge p q) = s(P.point p, P.point q) := by
  have hidx : ∀ q : Fin 4, q ≠ 3 → (newIndex q).castSucc = q := by decide
  unfold pairEdge point
  by_cases hp : p = 3
  · subst hp
    rw [if_pos rfl, if_pos rfl, if_neg h.symm]
    simp [ends, hidx q h.symm, Sym2.eq_swap]
  · by_cases hq : q = 3
    · subst hq
      rw [if_neg h, if_pos rfl, if_pos rfl, if_neg h]
      simp [ends, hidx p h]
    · rw [if_neg hp, if_neg hq, if_neg hp, if_neg hq]
      simp [ends, K.ends_edge _ _ _ (P.σ.injective.ne h)]

/-- The face blown up. -/
def face : K.Face :=
  K.faceOf P.base (P.σ 3)

/-- The names of the sides after the bubble. -/
def cell : (K.Tet ⊕ Fin 2) × Fin 4 → (K.Face ⊕ Unit) ⊕ Fin 3
  | (.inl t, a) =>
    if (t, a) = (P.base, P.σ 3) then .inl (.inr ()) else .inl (.inl (K.faceOf t a))
  | (.inr j, a) => bubbleFace P.face j ((P.order j).symm a)

/-- The other side of a cell with the matching. -/
def partner : (K.Tet ⊕ Fin 2) × Fin 4 → ((K.Tet ⊕ Fin 2) × Fin 4) × Equiv.Perm (Fin 4)
  | (.inl t, a) =>
    if (t, a) = (P.base, P.σ 3) then ((.inr 1, P.σ 3), Equiv.swap (P.σ 0) (P.σ 2))
    else if (t, a) = K.mate (P.base, P.σ 3) then ((.inr 0, P.σ 3), K.gluing (t, a))
    else ((.inl (K.mate (t, a)).1, (K.mate (t, a)).2), K.gluing (t, a))
  | (.inr j, a) =>
    if a = P.σ 3 then
      if j = 0 then ((.inl (K.mate (P.base, P.σ 3)).1, (K.mate (P.base, P.σ 3)).2),
        K.gluing (P.base, P.σ 3))
      else ((.inl P.base, P.σ 3), Equiv.swap (P.σ 0) (P.σ 2))
    else ((.inr (1 - j), Equiv.swap (P.σ 0) (P.σ 2) a), Equiv.swap (P.σ 0) (P.σ 2))

/-- The matching of the two new tetrahedra, in the coordinates of their listings. -/
theorem swap_order (j : Fin 2) (q : Fin 4) :
    Equiv.swap (P.σ 0) (P.σ 2) (P.order j q) = P.order (1 - j) q := by
  fin_cases j <;> simp [order, Equiv.Perm.mul_apply, Equiv.swap_apply_def] <;>
    fin_cases q <;> simp

/-- The matching fixes the place of the new vertex. -/
theorem swap_three : Equiv.swap (P.σ 0) (P.σ 2) (P.σ 3) = P.σ 3 :=
  Equiv.swap_apply_of_ne_of_ne (P.σ.injective.ne (by decide)) (P.σ.injective.ne (by decide))

/-- The cell of the side blown up, seen from `t₀`. -/
theorem cell_base : P.cell (.inl P.base, P.σ 3) = .inl (.inr ()) :=
  if_pos rfl

/-- The other old sides keep their faces. -/
theorem cell_old {t : K.Tet} {a : Fin 4} (h : (t, a) ≠ (P.base, P.σ 3)) :
    P.cell (.inl t, a) = .inl (.inl (K.faceOf t a)) :=
  if_neg h

/-- The cells of the two copies of the side blown up, seen from the new tetrahedra. -/
theorem cell_copy (j : Fin 2) :
    P.cell (.inr j, P.σ 3) = .inl (if j = 0 then .inl P.face else .inr ()) := by
  rw [cell, ← P.order_three j, Equiv.symm_apply_apply]
  rfl

/-- The second new tetrahedron is the mirror image of the first. -/
theorem mirror (j : Fin 2) (b : Fin 4) :
    P.vertex (.inr (1 - j)) (Equiv.swap (P.σ 0) (P.σ 2) b) = P.vertex (.inr j) b ∧
      ∀ a, P.edge (.inr (1 - j)) (Equiv.swap (P.σ 0) (P.σ 2) a)
        (Equiv.swap (P.σ 0) (P.σ 2) b) = P.edge (.inr j) a b := by
  obtain ⟨b, rfl⟩ := (P.order j).surjective b
  refine ⟨by simp [vertex, swap_order], fun a => ?_⟩
  obtain ⟨a, rfl⟩ := (P.order j).surjective a
  simp [edge, swap_order]

/-- The partner of a side is a different side in its cell, matched by an odd relisting. -/
theorem partner_spec (x : (K.Tet ⊕ Fin 2) × Fin 4) :
    (P.partner x).1 ≠ x ∧ P.cell (P.partner x).1 = P.cell x ∧
      Equiv.Perm.sign (P.partner x).2 = -1 ∧ (P.partner x).2 x.2 = (P.partner x).1.2 ∧
      ∀ b, b ≠ x.2 → P.vertex (P.partner x).1.1 ((P.partner x).2 b) = P.vertex x.1 b ∧
        ∀ a, a ≠ x.2 → a ≠ b → P.edge (P.partner x).1.1 ((P.partner x).2 a) ((P.partner x).2 b) =
          P.edge x.1 a b := by
  have h02 : P.σ 0 ≠ P.σ 2 := P.σ.injective.ne (by decide)
  have hfix := P.swap_three
  -- the first new tetrahedron looks like the old one on the side blown up
  have hpos : ∀ b, b ≠ P.σ 3 → P.vertex (.inr 0) b = some (K.vertex P.base b) ∧
      ∀ a, a ≠ P.σ 3 → P.edge (.inr 0) a b = .inl (K.edge P.base a b) := fun b hb => by
    obtain ⟨b, rfl⟩ := P.σ.surjective b
    have hb' : b ≠ 3 := fun h => hb (h ▸ rfl)
    refine ⟨by simp [vertex, order, point, hb'], fun a ha => ?_⟩
    obtain ⟨a, rfl⟩ := P.σ.surjective a
    have ha' : a ≠ 3 := fun h => ha (h ▸ rfl)
    simp [edge, order, pairEdge, ha', hb']
  have hmir := P.mirror
  have hne : ∀ b, b ≠ P.σ 3 → Equiv.swap (P.σ 0) (P.σ 2) b ≠ P.σ 3 := fun b hb h =>
    hb ((Equiv.swap (P.σ 0) (P.σ 2)).injective (h.trans hfix.symm))
  have hmate : K.mate (P.base, P.σ 3) ≠ (P.base, P.σ 3) := K.mate_ne _
  rcases x with ⟨t | j, a⟩
  · by_cases h1 : (t, a) = (P.base, P.σ 3)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ h1
      simp only [partner, if_pos]
      refine ⟨by simp, ?_, Equiv.Perm.sign_swap h02, hfix, fun b hb => ⟨?_, fun c hc _ => ?_⟩⟩
      · rw [P.cell_copy, P.cell_base]
        rfl
      · exact (hmir 0 b).1.trans (hpos b hb).1
      · exact ((hmir 0 b).2 c).trans ((hpos b hb).2 c hc)
    by_cases h2 : (t, a) = K.mate (P.base, P.σ 3)
    · have hm : K.mate (t, a) = (P.base, P.σ 3) := by rw [h2, K.mate_mate]
      simp only [partner, if_neg h1, if_pos h2]
      refine ⟨by simp, ?_, K.sign_gluing _, ?_, fun b hb => ?_⟩
      · rw [P.cell_copy, P.cell_old h1, if_pos rfl, Pillow.face,
          ← K.faceOf_mate (P.base, P.σ 3), ← h2]
      · rw [K.gluing_apex, hm]
      · obtain ⟨hv, he⟩ := K.vertex_gluing (t, a) b hb
        have hx : ∀ c, c ≠ a → K.gluing (t, a) c ≠ P.σ 3 := fun c hc h =>
          hc ((K.gluing (t, a)).injective
            (h.trans ((congrArg Prod.snd hm).symm.trans (K.gluing_apex (t, a)).symm)))
        rw [hm] at hv he
        exact ⟨(hpos _ (hx b hb)).1.trans (congrArg some hv),
          fun c hc hcb => ((hpos _ (hx b hb)).2 _ (hx c hc)).trans (congrArg Sum.inl (he c hc hcb))⟩
    · have hm1 : K.mate (t, a) ≠ (P.base, P.σ 3) := fun h => h2 (by rw [← h, K.mate_mate])
      simp only [partner, if_neg h1, if_neg h2]
      refine ⟨fun h => K.mate_fst_ne (t, a) (Sum.inl_injective (congrArg Prod.fst h)), ?_,
        K.sign_gluing _, K.gluing_apex _, fun b hb => ?_⟩
      · rw [P.cell_old h1, P.cell_old (t := (K.mate (t, a)).1) (a := (K.mate (t, a)).2) hm1,
          K.faceOf_mate]
      · obtain ⟨hv, he⟩ := K.vertex_gluing (t, a) b hb
        exact ⟨congrArg some hv, fun c hc hcb => congrArg Sum.inl (he c hc hcb)⟩
  · by_cases ha : a = P.σ 3
    · subst ha
      rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) j with rfl | rfl
      · simp only [partner, if_pos]
        refine ⟨by simp, ?_, K.sign_gluing _, K.gluing_apex _, fun b hb => ?_⟩
        · rw [P.cell_copy, P.cell_old (t := (K.mate (P.base, P.σ 3)).1)
            (a := (K.mate (P.base, P.σ 3)).2) hmate, if_pos rfl,
            K.faceOf_mate]
          rfl
        · obtain ⟨hv, he⟩ := K.vertex_gluing (P.base, P.σ 3) b hb
          exact ⟨(congrArg some hv).trans (hpos b hb).1.symm,
            fun c hc hcb => (congrArg Sum.inl (he c hc hcb)).trans ((hpos b hb).2 c hc).symm⟩
      · simp only [partner, if_pos, if_neg (by decide : ¬(1 : Fin 2) = 0)]
        refine ⟨by simp, ?_, Equiv.Perm.sign_swap h02, hfix, fun b hb => ?_⟩
        · rw [P.cell_copy, P.cell_base]
          rfl
        · have h := hmir 1 b
          rw [show (1 : Fin 2) - 1 = 0 from rfl] at h
          exact ⟨(hpos _ (hne b hb)).1.symm.trans h.1,
            fun c hc _ => ((hpos _ (hne b hb)).2 _ (hne c hc)).symm.trans (h.2 c)⟩
    · simp only [partner, if_neg ha]
      refine ⟨fun h => ?_, ?_, Equiv.Perm.sign_swap h02, trivial,
        fun b _ => ⟨(hmir j b).1, fun c _ _ => (hmir j b).2 c⟩⟩
      · have h' : 1 - j = j := Sum.inr_injective (congrArg Prod.fst h)
        exact (by decide : ∀ j : Fin 2, 1 - j ≠ j) j h'
      · obtain ⟨q, rfl⟩ := (P.order j).surjective a
        simp only [cell, swap_order, Equiv.symm_apply_apply]
        fin_cases q <;> first | rfl | exact absurd (P.order_three j) ha

/-- A side determines the only other one in its cell. -/
theorem eq_partner {x y : (K.Tet ⊕ Fin 2) × Fin 4} (hne : y ≠ x) (h : P.cell y = P.cell x) :
    y = (P.partner x).1 := by
  have hinr : ∀ (j : Fin 2) (a : Fin 4) (c : K.Face), P.cell (.inr j, a) = .inl (.inl c) →
      j = 0 ∧ a = P.σ 3 ∧ c = P.face := fun j a c hc => by
    obtain ⟨q, rfl⟩ := (P.order j).surjective a
    simp only [cell, Equiv.symm_apply_apply] at hc
    fin_cases q <;> fin_cases j <;> simp [bubbleFace, order] at hc ⊢
    exact hc.symm
  have hinr' : ∀ (j : Fin 2) (a : Fin 4), P.cell (.inr j, a) = .inl (.inr ()) →
      j = 1 ∧ a = P.σ 3 := fun j a hc => by
    obtain ⟨q, rfl⟩ := (P.order j).surjective a
    simp only [cell, Equiv.symm_apply_apply] at hc
    fin_cases q <;> fin_cases j <;> simp [bubbleFace] at hc ⊢
    exact P.order_three 1
  rcases x with ⟨t | j, a⟩
  · by_cases h1 : (t, a) = (P.base, P.σ 3)
    · rw [show P.cell (.inl t, a) = .inl (.inr ()) from if_pos h1] at h
      rcases y with ⟨t' | j', a'⟩
      · simp only [cell] at h
        split_ifs at h with h'
        · exact absurd (by rw [Prod.mk.injEq] at h1 h'; rw [h'.1, h'.2, h1.1, h1.2]) hne
        · simp at h
      · obtain ⟨rfl, rfl⟩ := hinr' j' a' h
        simp [partner, h1]
    rw [show P.cell (.inl t, a) = .inl (.inl (K.faceOf t a)) from if_neg h1] at h
    rcases y with ⟨t' | j', a'⟩
    · simp only [cell] at h
      split_ifs at h with h'
      · simp at h
      have hk : (t', a') = K.mate (t, a) := (K.eq_or_eq_mate (x := (t, a)) (y := (t', a'))
        (Sum.inl_injective (Sum.inl_injective h))).resolve_left fun he => hne (by
          rw [Prod.mk.injEq] at he; rw [he.1, he.2])
      have h2 : (t, a) ≠ K.mate (P.base, P.σ 3) := fun he => h' (by rw [hk, he, K.mate_mate])
      simp [partner, h1, h2, ← hk]
    · obtain ⟨rfl, rfl, hc⟩ := hinr j' a' _ h
      have h2 : (t, a) = K.mate (P.base, P.σ 3) :=
        (K.eq_or_eq_mate (x := (P.base, P.σ 3)) (y := (t, a)) hc).resolve_left h1
      simp only [partner, if_neg h1, if_pos h2]
  · obtain ⟨q, rfl⟩ := (P.order j).surjective a
    by_cases hq : q = 3
    · subst hq
      rw [P.order_three] at h hne ⊢
      rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) j with rfl | rfl
      · rw [show P.cell (.inr (0 : Fin 2), P.σ 3) = .inl (.inl P.face) by
          simp [cell, bubbleFace, order]] at h
        rcases y with ⟨t' | j', a'⟩
        · simp only [cell] at h
          split_ifs at h with h'
          · simp at h
          have hk : (t', a') = K.mate (P.base, P.σ 3) :=
            (K.eq_or_eq_mate (x := (P.base, P.σ 3)) (y := (t', a'))
              (Sum.inl_injective (Sum.inl_injective h))).resolve_left h'
          simp [partner, ← hk]
        · obtain ⟨rfl, rfl, -⟩ := hinr j' a' _ h
          exact absurd rfl hne
      · rw [show P.cell (.inr (1 : Fin 2), P.σ 3) = .inl (.inr ()) by
          simp [cell, bubbleFace, ← P.order_three 1]] at h
        rcases y with ⟨t' | j', a'⟩
        · simp only [cell] at h
          split_ifs at h with h'
          · rw [Prod.mk.injEq] at h'
            simp [partner, h'.1, h'.2]
          · simp at h
        · obtain ⟨rfl, rfl⟩ := hinr' j' a' h
          exact absurd rfl hne
    · have hc : ∃ i : Fin 3, P.cell (.inr j, P.order j q) = .inr i ∧ i.castSucc = q := by
        simp only [cell, Equiv.symm_apply_apply]
        fin_cases q <;> first | exact ⟨_, rfl, rfl⟩ | exact absurd rfl hq
      obtain ⟨i, hi, hiq⟩ := hc
      rw [hi] at h
      rcases y with ⟨t' | j', a'⟩
      · simp only [cell] at h
        split_ifs at h
      · obtain ⟨q', rfl⟩ := (P.order j').surjective a'
        simp only [cell, Equiv.symm_apply_apply] at h
        have hq' : q' = q := by
          rw [← hiq]
          fin_cases q' <;> fin_cases i <;> simp [bubbleFace] at h ⊢
        subst hq'
        have hj : j' ≠ j := fun he => hne (by rw [he])
        have ha : P.order j q' ≠ P.σ 3 := fun he => hq ((P.order j).injective
          (he.trans (P.order_three j).symm))
        simp only [partner, if_neg ha, P.swap_order]
        obtain rfl : j' = 1 - j := (by decide : ∀ j j' : Fin 2, j' ≠ j → j' = 1 - j) j j' hj
        rfl

/-- The data of the complex after the bubble. -/
@[reducible] def data : CellData where
  Tet := K.Tet ⊕ Fin 2
  Vertex := Option K.Vertex
  Edge := K.Edge ⊕ Fin 3
  Cell := (K.Face ⊕ Unit) ⊕ Fin 3
  vertex := P.vertex
  vertex_injective := by
    rintro (t | j) a b h
    · exact K.vertex_injective t (Option.some_injective _ h)
    · simp only [vertex, point] at h
      split_ifs at h with ha hb
      · exact (P.order j).symm.injective (ha.trans hb.symm)
      · exact (P.order j).symm.injective (P.σ.injective
          (K.vertex_injective P.base (Option.some_injective _ h)))
  edge := P.edge
  edge_symm := by
    rintro (t | j) a b
    · exact congrArg Sum.inl (K.edge_symm t a b)
    · exact P.pairEdge_symm _ _
  ends := P.ends
  ends_edge := by
    rintro (t | j) a b h
    · simp [Pillow.edge, Pillow.ends, Pillow.vertex, K.ends_edge t a b h]
    · exact P.ends_pairEdge ((P.order j).symm.injective.ne h)
  exists_edge_eq := by
    rintro (e | q)
    · obtain ⟨t, a, b, h, rfl⟩ := K.exists_edge_eq e
      exact ⟨.inl t, a, b, h, rfl⟩
    · refine ⟨.inr 0, P.σ q.castSucc, P.σ 3, P.σ.injective.ne (Fin.castSucc_lt_last q).ne, ?_⟩
      fin_cases q <;> simp [Pillow.edge, Pillow.order, pairEdge, newIndex]
  link := {x | (∃ e ∈ K.link, e ≠ K.edge P.base (P.σ 0) (P.σ 2) ∧ x = .inl e) ∨
    x = .inr 0 ∨ x = .inr 2}
  cell := P.cell
  exists_ne x := ⟨_, (P.partner_spec x).1, (P.partner_spec x).2.1⟩
  eq_or_eq x y z hy hz := by
    by_contra h
    obtain ⟨hxy, hxz, hyz⟩ : x ≠ y ∧ x ≠ z ∧ y ≠ z := by tauto
    exact hyz ((P.eq_partner hxy.symm hy).trans (P.eq_partner hxz.symm hz).symm)
  glue x y hxy h := by
    obtain ⟨-, -, hs, hx, hv⟩ := P.partner_spec x
    rw [← P.eq_partner hxy.symm h.symm] at hx hv
    exact ⟨_, hs, hx, hv⟩

/-- The complex after the bubble. -/
@[reducible] def complex : TetComplex :=
  P.data.complex

/-- All names of faces occur. -/
theorem cell_surjective : Function.Surjective P.cell := by
  rintro ((f | u) | i)
  · obtain ⟨t, a, rfl⟩ := K.exists_faceOf_eq f
    by_cases h : (t, a) = (P.base, P.σ 3)
    · refine ⟨(.inr 0, P.σ 3), ?_⟩
      rw [Prod.mk.injEq] at h
      simp [cell, bubbleFace, order, Pillow.face, h.1, h.2]
    · exact ⟨(.inl t, a), if_neg h⟩
  · exact ⟨(.inl P.base, P.σ 3), if_pos rfl⟩
  · exact ⟨(.inr 0, P.σ i.castSucc), by fin_cases i <;> simp [cell, bubbleFace, order]⟩

/-- The names of the faces are the faces after the bubble. -/
def faceName : (K.Face ⊕ Unit) ⊕ Fin 3 ≃ P.complex.Face :=
  (Equiv.subtypeUnivEquiv fun c => Set.mem_range.2 (P.cell_surjective c)).symm

/-- The face of a side after the bubble. -/
theorem faceOf_eq (t : K.Tet ⊕ Fin 2) (a : Fin 4) :
    P.complex.faceOf t a = P.faceName (P.cell (t, a)) :=
  Subtype.ext (P.data.faceOf_val t a)

/-- **The bubble move.** -/
def bubble : P.complex.Bubble K where
  vertexMap := Function.Embedding.some
  edge := Equiv.refl _
  face := P.faceName
  tet := Equiv.refl _
  order := P.order
  sign_order := P.sign_order
  point := P.point
  vertex_new j a := by simp [Pillow.vertex]
  rim a b := K.edge P.base (P.σ a) (P.σ b)
  edge_new j a b h := by
    show P.edge (.inr j) (P.order j a) (P.order j b) =
      bubbleEdge (fun a b => K.edge P.base (P.σ a) (P.σ b)) a b
    revert h
    simp only [Pillow.edge, Equiv.symm_apply_apply, pairEdge, bubbleEdge]
    fin_cases a <;> fin_cases b <;> simp [newIndex]
  base := P.face
  face_new j a := by
    rw [P.faceOf_eq]
    simp [Pillow.cell]
  vertex_kept t a := rfl
  edge_kept t a b h := rfl
  face_kept t a := by
    simp only [P.faceOf_eq, Pillow.cell, Equiv.refl_apply]
    split_ifs with h
    · refine ⟨.inr (), rfl, ?_⟩
      rw [Prod.mk.injEq] at h
      simp [Pillow.face, h.1, h.2]
    · exact ⟨.inl (K.faceOf t a), rfl, rfl⟩
  link_kept e h := by simp [h]
  rim_mem := P.link_mem
  rim_notMem := by simp
  link_new i := by fin_cases i <;> simp

end Pillow

end TetComplex

end SpineCalculus

end
