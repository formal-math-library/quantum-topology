/-
A vertex of a complex split along a part of its star.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.Gauge.Sectors
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.Gauge.CellData

/-!
# Splitting a vertex

When a set `X` of tetrahedra at `v` has gone over to a new vertex `w`, there is a new tetrahedron
with both `v` and `w` over each side by which `X` looks out at `v`. It is listed as the
tetrahedron of `X` with `w` in the place opposite to this side. The copies at `w` of edges and
faces are told apart by a mark, and the faces through `v` and `w` are named by the edge at `v`.

## Main definitions

* `SpineCalculus.TetComplex.splitData`: the data of the complex after the split.
-/

open scoped Classical
open Finset

noncomputable section

namespace SpineCalculus

namespace TetComplex

variable (K : TetComplex) (v : K.Vertex) (X : Finset K.Tet)

/-- The sides by which `X` looks out at `v`: a tetrahedron, the position opposite to the side and
that of `v`. -/
abbrev CutSide : Type :=
  {p : K.Tet × Fin 4 × Fin 4 //
    p.1 ∈ X ∧ K.vertex p.1 p.2.2 = v ∧ p.2.2 ≠ p.2.1 ∧ (K.mate (p.1, p.2.1)).1 ∉ X}

/-- The tetrahedra after the split: the old ones and one over each side that looks out. -/
abbrev SplitTet : Type := K.Tet ⊕ K.CutSide v X

/-- The names of the edges after the split: old edges, copies at `w` and the edge `vw`. -/
abbrev SplitEdge : Type := (K.Edge × Bool) ⊕ Unit

/-- The names of the faces after the split: old faces, copies at `w` and faces through `v`, `w`. -/
abbrev SplitCell : Type := (K.Face × Bool) ⊕ K.Edge

variable {K v X}

/-- The vertices after the split, the new one being `none`. -/
def splitVertex : K.SplitTet v X → Fin 4 → Option K.Vertex
  | .inl t, a => if t ∈ X ∧ K.vertex t a = v then none else some (K.vertex t a)
  | .inr p, a => if a = p.1.2.1 then none else some (K.vertex p.1.1 a)

/-- The name of an edge of a tetrahedron after the split. -/
def splitEdge : K.SplitTet v X → Fin 4 → Fin 4 → K.SplitEdge
  | .inl t, a, b =>
    .inl (K.edge t a b, decide (t ∈ X ∧ (K.vertex t a = v ∨ K.vertex t b = v)))
  | .inr p, a, b =>
    if a = p.1.2.1 then
      if b = p.1.2.2 then .inr () else .inl (K.edge p.1.1 p.1.2.2 b, true)
    else if b = p.1.2.1 then
      if a = p.1.2.2 then .inr () else .inl (K.edge p.1.1 p.1.2.2 a, true)
    else .inl (K.edge p.1.1 a b, false)

/-- The name of the face of a side after the split. -/
def splitCell : K.SplitTet v X × Fin 4 → K.SplitCell
  | (.inl t, a) => .inl (K.faceOf t a, decide (t ∈ X ∧ K.vertex t a ≠ v))
  | (.inr p, a) =>
    if a = p.1.2.1 then .inl (K.faceOf p.1.1 p.1.2.1, false)
    else if a = p.1.2.2 then .inl (K.faceOf p.1.1 p.1.2.1, true)
    else .inr (K.edge p.1.1 p.1.2.2 (2 - a - p.1.2.1 - p.1.2.2))

variable (K v)

/-- The ends of an edge after the split. -/
def splitEnds : K.SplitEdge → Sym2 (Option K.Vertex)
  | .inl (e, m) => (K.ends e).map fun z => if m = true ∧ z = v then none else some z
  | .inr _ => s(some v, none)

/-- The link after the split, when the link edge `eS` at `v` goes over to `w`. -/
def splitLink (eS : K.Edge) : Set K.SplitEdge :=
  {x | (∃ e ∈ K.link, e ≠ eS ∧ x = .inl (e, false)) ∨ x = .inl (eS, true) ∨ x = .inr ()}

variable {K v}

/-- The vertices of a split tetrahedron are distinct. -/
theorem splitVertex_injective (t : K.SplitTet v X) : Function.Injective (splitVertex t) := by
  rcases t with t | p <;> intro a b h <;> simp only [splitVertex] at h <;>
    split_ifs at h with ha hb hb
  · exact K.vertex_injective t (ha.2.trans hb.2.symm)
  · exact K.vertex_injective t (Option.some_injective _ h)
  · exact ha.trans hb.symm
  · exact K.vertex_injective p.1.1 (Option.some_injective _ h)

/-- The name of an edge does not depend on the order of its corners. -/
theorem splitEdge_symm (t : K.SplitTet v X) (a b : Fin 4) : splitEdge t b a = splitEdge t a b := by
  rcases t with t | p
  · simp only [splitEdge, K.edge_symm t a b, or_comm]
  · simp only [splitEdge]
    split_ifs with hb ha' ha <;> first | rfl | simp_all [K.edge_symm]

/-- The ends of an edge of a split tetrahedron. -/
theorem splitEnds_splitEdge (t : K.SplitTet v X) (a b : Fin 4) (hab : a ≠ b) :
    K.splitEnds v (splitEdge t a b) = s(splitVertex t a, splitVertex t b) := by
  rcases t with t | ⟨⟨u, j, i⟩, hu, hi, hij, hout⟩
  · simp only [splitEdge, splitVertex, splitEnds, K.ends_edge t a b hab, Sym2.map_mk]
    by_cases hX : t ∈ X <;> by_cases ha : K.vertex t a = v <;> by_cases hb : K.vertex t b = v <;>
      simp [hX, ha, hb]
  · have hne : ∀ c, c ≠ i → K.vertex u c ≠ v := fun c hc h =>
      hc (K.vertex_injective u (h.trans hi.symm))
    simp only [splitEdge, splitVertex]
    by_cases ha : a = j
    · subst ha
      by_cases hb : b = i
      · subst hb
        simp [splitEnds, hi, hij]
      · simp [splitEnds, hb, hab.symm, K.ends_edge u i b (Ne.symm hb), hi, hne b hb]
    by_cases hb : b = j
    · subst hb
      by_cases ha' : a = i
      · subst ha'
        simp [splitEnds, hi, ha]
      · simp [splitEnds, ha, ha', K.ends_edge u i a (Ne.symm ha'), hi, hne a ha', Sym2.eq_swap]
    · simp [splitEnds, ha, hb, K.ends_edge u a b hab]

/-- The corner left over by three different ones. -/
theorem fourth_corner : ∀ a j i : Fin 4, a ≠ j → a ≠ i → i ≠ j →
    ∃ P : Equiv.Perm (Fin 4), P 0 = i ∧ P 1 = j ∧ P 2 = 2 - a - j - i ∧ P 3 = a := by
  decide

/-- The sector of a side through `v` and `w` after the split. -/
theorem exists_sector_of_splitCell {p : K.CutSide v X} {a : Fin 4} {e : K.Edge}
    (h : splitCell (.inr p, a) = .inr e) :
    ∃ P : Equiv.Perm (Fin 4), P 0 = p.1.2.2 ∧ P 1 = p.1.2.1 ∧ P 3 = a ∧
      (p.1.1, P) ∈ K.cutSectors v X e := by
  obtain ⟨⟨u, j, i⟩, hu, hi, hij, hout⟩ := p
  simp only [splitCell] at h
  split_ifs at h with haj hai
  obtain ⟨P, h0, h1, h2, h3⟩ := fourth_corner a j i haj hai hij
  refine ⟨P, h0, h1, h3, mem_cutSectors.2 ⟨⟨hu, ?_, ?_⟩, ?_⟩⟩
  · rw [h0]; exact hi
  · rw [h0, h2]; exact Sum.inr_injective h
  · rw [h1]; exact hout

/-- A tetrahedron of a split set has the vertex `v` on each side but one. -/
theorem IsSplitSet.exists_ne_vertex (hX : K.IsSplitSet v X) {u : K.Tet} (hu : u ∈ X) {a : Fin 4}
    (h : K.vertex u a ≠ v) : ∃ i, i ≠ a ∧ K.vertex u i = v := by
  obtain ⟨i, hi⟩ := hX.mem_star u hu
  exact ⟨i, fun he => h (he ▸ hi), hi⟩

/-- Every side after the split has a partner in its cell, matched by an odd relisting. -/
theorem IsSplitSet.exists_partner (hX : K.IsSplitSet v X) (x : K.SplitTet v X × Fin 4) :
    ∃ y, y ≠ x ∧ splitCell y = splitCell x ∧ ∃ ρ : Equiv.Perm (Fin 4),
      Equiv.Perm.sign ρ = -1 ∧ ρ x.2 = y.2 ∧ ∀ b, b ≠ x.2 →
        splitVertex y.1 (ρ b) = splitVertex x.1 b ∧ ∀ a, a ≠ x.2 → a ≠ b →
          splitEdge y.1 (ρ a) (ρ b) = splitEdge x.1 a b := by
  rcases x with ⟨t | ⟨⟨u, j, i⟩, hu, hi, hij, hout⟩, a⟩
  · -- an old side
    set y := K.mate (t, a) with hy
    have hρ : ∀ b, b ≠ a → K.vertex y.1 (K.gluing (t, a) b) = K.vertex t b ∧ ∀ c, c ≠ a → c ≠ b →
        K.edge y.1 (K.gluing (t, a) c) (K.gluing (t, a) b) = K.edge t c b :=
      K.vertex_gluing (t, a)
    have hy2 : K.gluing (t, a) a = y.2 := K.gluing_apex (t, a)
    have hcone : ∀ i, i ≠ a → K.vertex t i = v → y.1 ∈ X → K.vertex y.1 y.2 ≠ v :=
      fun i hi hv _ he => hi ((K.gluing (t, a)).injective
        (K.vertex_injective y.1 (((hρ i hi).1.trans hv).trans (he.symm.trans (by rw [hy2])))))
    have hcone' : K.vertex y.1 y.2 ≠ v → y.1 ∈ X → ∃ i, i ≠ a ∧ K.vertex t i = v := fun hv hyX => by
      obtain ⟨i', hi', hi'v⟩ := hX.exists_ne_vertex hyX hv
      obtain ⟨i, rfl⟩ := (K.gluing (t, a)).surjective i'
      have hia : i ≠ a := fun he => hi' (he ▸ hy2)
      exact ⟨i, hia, (hρ i hia).1.symm.trans hi'v⟩
    by_cases hcut : t ∈ X ∧ K.vertex t a ≠ v ∧ y.1 ∉ X
    · obtain ⟨htX, hta, hyX⟩ := hcut
      obtain ⟨i, hia, hi⟩ := hX.exists_ne_vertex htX hta
      have hne : ∀ c, c ≠ i → K.vertex t c ≠ v := fun c hc h =>
        hc (K.vertex_injective t (h.trans hi.symm))
      refine ⟨(.inr ⟨(t, a, i), htX, hi, hia, hyX⟩, i), by simp, ?_, Equiv.swap a i, ?_, ?_, ?_⟩
      · simp [splitCell, hia, htX, hta]
      · exact Equiv.Perm.sign_swap hia.symm
      · exact Equiv.swap_apply_left a i
      · intro b hb
        refine ⟨?_, fun c hc hcb => ?_⟩
        · by_cases hbi : b = i
          · subst hbi; simp [splitVertex, htX, hi]
          · simp [splitVertex, htX, hne b hbi, Equiv.swap_apply_of_ne_of_ne hb hbi, hb]
        · by_cases hbi : b = i
          · subst hbi
            simp [splitEdge, htX, hi, Equiv.swap_apply_of_ne_of_ne hc hcb, hc, hcb,
              K.edge_symm t b c]
          · by_cases hci : c = i
            · subst hci
              simp [splitEdge, htX, hi, Equiv.swap_apply_of_ne_of_ne hb hbi, hbi]
            · simp [splitEdge, htX, hne b hbi, hne c hci, Equiv.swap_apply_of_ne_of_ne hb hbi,
                Equiv.swap_apply_of_ne_of_ne hc hci, hb, hc]
    by_cases hcut' : t ∉ X ∧ y.1 ∈ X ∧ K.vertex y.1 y.2 ≠ v
    · obtain ⟨htX, hyX, hyv⟩ := hcut'
      obtain ⟨i', hi', hi'v⟩ := hX.exists_ne_vertex hyX hyv
      have hout : (K.mate y).1 ∉ X := by rw [hy, K.mate_mate]; exact htX
      refine ⟨(.inr ⟨(y.1, y.2, i'), hyX, hi'v, hi', hout⟩, y.2), by simp, ?_, K.gluing (t, a),
        K.sign_gluing _, hy2, fun b hb => ?_⟩
      · simp [splitCell, htX, hy, K.faceOf_mate]
      · have hb' : K.gluing (t, a) b ≠ y.2 := fun h => hb ((K.gluing (t, a)).injective
          (h.trans hy2.symm))
        refine ⟨?_, fun c hc hcb => ?_⟩
        · simp [splitVertex, htX, hb', (hρ b hb).1]
        · have hc' : K.gluing (t, a) c ≠ y.2 := fun h => hc ((K.gluing (t, a)).injective
            (h.trans hy2.symm))
          simp [splitEdge, htX, hb', hc', (hρ b hb).2 c hc hcb]
    · -- the side and its mate are on one part
      have hmem : ∀ i, i ≠ a → K.vertex t i = v → (t ∈ X ↔ y.1 ∈ X) := fun i hia hiv => by
        refine ⟨fun h => ?_, fun h => ?_⟩ <;> by_contra h'
        · exact hcut ⟨h, fun he => hia (K.vertex_injective t (hiv.trans he.symm)), h'⟩
        · exact hcut' ⟨h', h, hcone i hia hiv h⟩
      refine ⟨(.inl y.1, y.2), fun h => K.mate_fst_ne (t, a) (Sum.inl.inj (congrArg Prod.fst h)),
        ?_, K.gluing (t, a), K.sign_gluing _, hy2, fun b hb => ?_⟩
      · simp only [splitCell, hy, K.faceOf_mate, Sum.inl.injEq, Prod.mk.injEq, true_and,
          decide_eq_decide]
        refine ⟨fun ⟨h, hv⟩ => ?_, fun ⟨h, hv⟩ => ?_⟩
        · obtain ⟨i, hia, hiv⟩ := hcone' hv h
          exact ⟨(hmem i hia hiv).2 h, fun he => hia (K.vertex_injective t (hiv.trans he.symm))⟩
        · obtain ⟨i, hia, hiv⟩ := hX.exists_ne_vertex h hv
          exact ⟨(hmem i hia hiv).1 h, hcone i hia hiv ((hmem i hia hiv).1 h)⟩
      · have key : ∀ c, c ≠ a → K.vertex t c = v → (t ∈ X ↔ y.1 ∈ X) := hmem
        refine ⟨?_, fun c hc hcb => ?_⟩
        · simp only [splitVertex, (hρ b hb).1]
          by_cases hv : K.vertex t b = v
          · simp [hv, key b hb hv]
          · simp [hv]
        · simp only [splitEdge, (hρ b hb).1, (hρ c hc).1, (hρ b hb).2 c hc hcb]
          by_cases hv : K.vertex t b = v
          · simp [hv, key b hb hv]
          by_cases hv' : K.vertex t c = v
          · simp [hv', key c hc hv']
          · simp [hv, hv']
  · have hne : ∀ c, c ≠ i → K.vertex u c ≠ v := fun c hc h =>
      hc (K.vertex_injective u (h.trans hi.symm))
    by_cases haj : a = j
    · subst haj
      -- towards the old tetrahedron outside
      set y := K.mate (u, a) with hy
      have hρ : ∀ b, b ≠ a → K.vertex y.1 (K.gluing (u, a) b) = K.vertex u b ∧ ∀ c, c ≠ a → c ≠ b →
          K.edge y.1 (K.gluing (u, a) c) (K.gluing (u, a) b) = K.edge u c b :=
        K.vertex_gluing (u, a)
      refine ⟨(.inl y.1, y.2), by simp, ?_, K.gluing (u, a), K.sign_gluing _, K.gluing_apex _,
        fun b hb => ?_⟩
      · have hout' : (K.mate (u, a)).1 ∉ X := hout
        simp [splitCell, hy, K.faceOf_mate, hout']
      · refine ⟨?_, fun c hc hcb => ?_⟩
        · simp [splitVertex, hout, hb, (hρ b hb).1]
        · simp [splitEdge, hout, hb, hc, (hρ b hb).2 c hc hcb]
    by_cases hai : a = i
    · subst hai
      -- towards the tetrahedron that went over
      refine ⟨(.inl u, j), by simp, ?_, Equiv.swap a j, Equiv.Perm.sign_swap hij,
        Equiv.swap_apply_left a j, fun b hb => ?_⟩
      · simp [splitCell, hij, hu, hne j hij.symm]
      · refine ⟨?_, fun c hc hcb => ?_⟩
        · by_cases hbj : b = j
          · subst hbj; simp [splitVertex, hu, hi]
          · simp [splitVertex, Equiv.swap_apply_of_ne_of_ne hb hbj, hne b hb, hbj]
        · by_cases hbj : b = j
          · subst hbj
            simp [splitEdge, hu, hi, Equiv.swap_apply_of_ne_of_ne hc hcb, hcb, hc,
              K.edge_symm u a c]
          · by_cases hcj : c = j
            · subst hcj
              simp [splitEdge, hu, hi, Equiv.swap_apply_of_ne_of_ne hb hbj, hb]
            · simp [splitEdge, hne b hb, hne c hc, Equiv.swap_apply_of_ne_of_ne hb hbj,
                Equiv.swap_apply_of_ne_of_ne hc hcj, hbj, hcj]
    -- towards the other sector at the edge
    obtain ⟨e, he⟩ : ∃ e, splitCell (.inr ⟨(u, j, i), hu, hi, hij, hout⟩, a) =
        (.inr e : K.SplitCell) :=
      ⟨K.edge u i (2 - a - j - i), by simp [splitCell, haj, hai]⟩
    obtain ⟨P, h0, h1, h3, hP⟩ := exists_sector_of_splitCell he
    simp only at h0 h1
    obtain ⟨⟨u', Q⟩, hQ, hne', hsign⟩ := hX.exists_opposite hP
    obtain ⟨⟨hu', hQ0, hQe⟩, hQout⟩ := mem_cutSectors.1 hQ
    obtain ⟨⟨-, -, hPe⟩, -⟩ := mem_cutSectors.1 hP
    simp only at hu' hQ0 hQe hQout hPe
    have hQ01 : Q 0 ≠ Q 1 := Q.injective.ne (by decide)
    refine ⟨(.inr ⟨(u', Q 1, Q 0), hu', hQ0, hQ01, hQout⟩, Q 3), ?_, ?_, Q * P⁻¹, ?_, ?_, ?_⟩
    · intro h
      simp only [Prod.mk.injEq, Sum.inr.injEq, Subtype.mk.injEq] at h
      obtain ⟨⟨rfl, hj, hi'⟩, ha⟩ := h
      refine hne' (Prod.ext rfl (Equiv.ext fun x => ?_))
      have hx : Q 0 = P 0 ∧ Q 1 = P 1 ∧ Q 3 = P 3 :=
        ⟨hi'.trans h0.symm, hj.trans h1.symm, ha.trans h3.symm⟩
      have key : ∀ P Q : Equiv.Perm (Fin 4), Q 0 = P 0 → Q 1 = P 1 → Q 3 = P 3 → Q = P := by
        decide
      exact congrArg (fun R => R x) (key P Q hx.1 hx.2.1 hx.2.2)
    · rw [he]
      have h20 : Q 3 ≠ Q 1 := Q.injective.ne (by decide)
      have h30 : Q 3 ≠ Q 0 := Q.injective.ne (by decide)
      have key : ∀ Q : Equiv.Perm (Fin 4), 2 - Q 3 - Q 1 - Q 0 = Q 2 := by decide
      simp [splitCell, h20, h30, key, hQe]
    · simp [hsign]
    · simp [← h3]
    · intro b hb
      obtain ⟨b, rfl⟩ := P.surjective b
      have hb3 : b ≠ 3 := fun h => hb (h ▸ h3)
      have hval : ∀ c, (Q * P⁻¹) (P c) = Q c := fun c => by simp
      -- the two other ends of the edge agree
      have h2 : K.vertex u' (Q 2) = K.vertex u (P 2) := by
        have h := congrArg K.ends (hQe.trans hPe.symm)
        rw [K.ends_edge _ _ _ (Q.injective.ne (by decide : (0 : Fin 4) ≠ 2)),
          K.ends_edge _ _ _ (P.injective.ne (by decide : (0 : Fin 4) ≠ 2)), hQ0, h0, hi,
          Sym2.congr_right] at h
        exact h
      have fin3 : ∀ x : Fin 4, x ≠ 3 → x = 0 ∨ x = 1 ∨ x = 2 := by decide
      refine ⟨?_, fun c hc hcb => ?_⟩
      · rw [hval]
        subst h0 h1
        rcases fin3 b hb3 with rfl | rfl | rfl
        · simp [splitVertex, hQ01, hQ0, hi, hij]
        · simp [splitVertex]
        · simp [splitVertex, h2]
      · obtain ⟨c, rfl⟩ := P.surjective c
        have hc3 : c ≠ 3 := fun h => hc (h ▸ h3)
        rw [hval, hval]
        subst h0 h1
        rcases fin3 b hb3 with rfl | rfl | rfl <;> rcases fin3 c hc3 with rfl | rfl | rfl <;>
          first
          | exact absurd rfl hcb
          | simp [splitEdge, K.edge_symm, hQe, hPe]

/-- The old side that stands for a side in a copy of an old face. -/
def splitKey : K.SplitTet v X × Fin 4 → K.Tet × Fin 4
  | (.inl t, a) => (t, a)
  | (.inr p, a) => if a = p.1.2.1 then (p.1.1, p.1.2.1) else K.mate (p.1.1, p.1.2.1)

/-- In a copy of an old face a side is known from the old side that stands for it, and this lies
in the face. -/
theorem splitKey_spec {c : K.Face × Bool} {z z' : K.SplitTet v X × Fin 4}
    (h : splitCell z = .inl c) (h' : splitCell z' = .inl c) :
    K.faceOf (splitKey z).1 (splitKey z).2 = c.1 ∧ (splitKey z = splitKey z' → z = z') := by
  have hkey : ∀ z : K.SplitTet v X × Fin 4, splitCell z = .inl c →
      K.faceOf (splitKey z).1 (splitKey z).2 = c.1 ∧
      ((∃ t a, z = (.inl t, a) ∧ splitKey z = (t, a) ∧ c.2 = decide (t ∈ X ∧ K.vertex t a ≠ v)) ∨
        (∃ p, z = (.inr p, p.1.2.1) ∧ splitKey z = (p.1.1, p.1.2.1) ∧ c.2 = false) ∨
        ∃ p, z = (.inr p, p.1.2.2) ∧ splitKey z = K.mate (p.1.1, p.1.2.1) ∧ c.2 = true) := by
    rintro ⟨t | p, a⟩ hz <;> simp only [splitCell] at hz
    · obtain rfl := Sum.inl_injective hz
      exact ⟨rfl, .inl ⟨t, a, rfl, rfl, rfl⟩⟩
    · split_ifs at hz with h1 h2
      · obtain rfl := Sum.inl_injective hz
        subst h1
        exact ⟨by simp [splitKey], .inr (.inl ⟨p, rfl, by simp [splitKey], rfl⟩)⟩
      · obtain rfl := Sum.inl_injective hz
        subst h2
        exact ⟨by simp [splitKey, h1, K.faceOf_mate],
          .inr (.inr ⟨p, rfl, by simp [splitKey, h1], rfl⟩)⟩
  refine ⟨(hkey z h).1, fun hk => ?_⟩
  have hi : ∀ p : K.CutSide v X, K.vertex p.1.1 p.1.2.1 ≠ v := fun p he =>
    p.2.2.2.1 (K.vertex_injective p.1.1 (p.2.2.1.trans he.symm))
  have hext : ∀ p q : K.CutSide v X, (p.1.1, p.1.2.1) = (q.1.1, q.1.2.1) → p = q := by
    rintro ⟨⟨u, j, i⟩, hp⟩ ⟨⟨u', j', i'⟩, hq⟩ he
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ he
    obtain rfl := K.vertex_injective u (hp.2.1.trans hq.2.1.symm)
    rfl
  rcases (hkey z h).2 with ⟨t, a, rfl, e, hm⟩ | ⟨p, rfl, e, hm⟩ | ⟨p, rfl, e, hm⟩ <;>
    rcases (hkey z' h').2 with ⟨t', a', rfl, e', hm'⟩ | ⟨q, rfl, e', hm'⟩ | ⟨q, rfl, e', hm'⟩ <;>
      rw [e, e'] at hk
  · simp only [Prod.mk.injEq] at hk
    rw [hk.1, hk.2]
  · simp only [Prod.mk.injEq] at hk
    simp [hk.1, hk.2, q.2.1, hi q, hm'] at hm
  · have ht := (decide_eq_true_iff.1 (hm.symm.trans hm')).1
    exact absurd ((congrArg Prod.fst hk : t = _) ▸ ht) q.2.2.2.2
  · simp only [Prod.mk.injEq] at hk
    simp [← hk.1, ← hk.2, p.2.1, hi p, hm] at hm'
  · rw [hext p q hk]
  · simp [hm] at hm'
  · have ht := (decide_eq_true_iff.1 (hm'.symm.trans hm)).1
    exact absurd ((congrArg Prod.fst hk.symm : t' = _) ▸ ht) p.2.2.2.2
  · simp [hm] at hm'
  · rw [hext p q (by simpa using congrArg K.mate hk)]

/-- A cell after the split has no third side. -/
theorem IsSplitSet.eq_or_eq (hX : K.IsSplitSet v X) (x y z : K.SplitTet v X × Fin 4)
    (hy : splitCell y = splitCell x) (hz : splitCell z = splitCell x) :
    x = y ∨ x = z ∨ y = z := by
  rcases hc : splitCell x with c | e <;> rw [hc] at hy hz
  · obtain ⟨fx, kxy⟩ := splitKey_spec hc hy
    obtain ⟨-, kxz⟩ := splitKey_spec hc hz
    obtain ⟨fy, ky⟩ := splitKey_spec hy hz
    rcases K.eq_or_eq_mate (x := splitKey x) (y := splitKey y) (fy.trans fx.symm) with h | h
    · exact .inl (kxy h.symm)
    rcases K.eq_or_eq_mate (x := splitKey x) (y := splitKey z)
      ((splitKey_spec hz hy).1.trans fx.symm) with h' | h'
    · exact .inr (.inl (kxz h'.symm))
    · exact .inr (.inr (ky (h.trans h'.symm)))
  · have key : ∀ x : K.SplitTet v X × Fin 4, splitCell x = .inr e →
        ∃ q ∈ K.cutSectors v X e, ∃ p, x.1 = .inr p ∧ q.1 = p.1.1 ∧ q.2 0 = p.1.2.2 ∧
          q.2 1 = p.1.2.1 ∧ q.2 3 = x.2 := by
      rintro ⟨t | p, a⟩ hx
      · simp [splitCell] at hx
      · obtain ⟨P, h0, h1, h3, hP⟩ := exists_sector_of_splitCell hx
        exact ⟨_, hP, p, rfl, rfl, h0, h1, h3⟩
    obtain ⟨qx, hqx, px, hpx, ux, ix, jx, ax⟩ := key x hc
    obtain ⟨qy, hqy, py, hpy, uy, iy, jy, ay⟩ := key y hy
    obtain ⟨qz, hqz, pz, hpz, uz, iz, jz, az⟩ := key z hz
    have inj : ∀ (p p' : K.CutSide v X) (x x' : K.SplitTet v X × Fin 4)
        (q q' : K.Tet × Equiv.Perm (Fin 4)), x.1 = .inr p → x'.1 = .inr p' → q.1 = p.1.1 →
        q.2 0 = p.1.2.2 → q.2 1 = p.1.2.1 → q.2 3 = x.2 → q'.1 = p'.1.1 → q'.2 0 = p'.1.2.2 →
        q'.2 1 = p'.1.2.1 → q'.2 3 = x'.2 → q = q' → x = x' := by
      rintro p p' x x' q _ hp hp' u i j a u' i' j' a' rfl
      have : p = p' := Subtype.ext (Prod.ext (u.symm.trans u')
        (Prod.ext (j.symm.trans j') (i.symm.trans i')))
      exact Prod.ext (hp.trans (by rw [this, hp'])) (a.symm.trans a')
    by_contra hne
    obtain ⟨hxy, hxz, hyz⟩ : x ≠ y ∧ x ≠ z ∧ y ≠ z := by tauto
    have hcard := hX.card_le e
    have hsub : ({qx, qy, qz} : Finset _) ⊆ K.cutSectors v X e := by
      simp [insert_subset_iff, hqx, hqy, hqz]
    have := (card_le_card hsub).trans hcard
    rw [card_insert_of_notMem, card_pair] at this
    · omega
    · exact fun h => hyz (inj _ _ _ _ _ _ hpy hpz uy iy jy ay uz iz jz az h)
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨fun h => hxy (inj _ _ _ _ _ _ hpx hpy ux ix jx ax uy iy jy ay h),
        fun h => hxz (inj _ _ _ _ _ _ hpx hpz ux ix jx ax uz iz jz az h)⟩

/-- The complex after the split of `v` along `X`, with the link edge `eS` going over to `w`. -/
@[reducible] def splitData (hX : K.IsSplitSet v X) (eS : K.Edge) : CellData where
  Tet := K.SplitTet v X
  Vertex := Option K.Vertex
  Edge := {x : K.SplitEdge // ∃ (t : K.SplitTet v X) (a b : Fin 4), a ≠ b ∧ splitEdge t a b = x}
  Cell := K.SplitCell
  vertex := splitVertex
  vertex_injective := splitVertex_injective
  edge t a b := if h : a = b then ⟨splitEdge t a (a + 1), t, a, a + 1,
    (by decide : ∀ a : Fin 4, a ≠ a + 1) a, rfl⟩
    else ⟨splitEdge t a b, t, a, b, h, rfl⟩
  edge_symm t a b := by
    by_cases h : a = b
    · subst h; rfl
    · rw [dif_neg h, dif_neg (Ne.symm h)]
      exact Subtype.ext (splitEdge_symm t a b)
  ends x := K.splitEnds v x.1
  ends_edge t a b h := by rw [dif_neg h]; exact splitEnds_splitEdge t a b h
  exists_edge_eq := by
    rintro ⟨x, t, a, b, h, rfl⟩
    exact ⟨t, a, b, h, by rw [dif_neg h]⟩
  link := {x | x.1 ∈ K.splitLink eS}
  cell := splitCell
  exists_ne x := by
    obtain ⟨y, h1, h2, -⟩ := hX.exists_partner x
    exact ⟨y, h1, h2⟩
  eq_or_eq := hX.eq_or_eq
  glue x y hxy h := by
    obtain ⟨y', h1, h2, ρ, hs, hρ, hv⟩ := hX.exists_partner x
    rcases hX.eq_or_eq x y' y h2 h.symm with h' | h' | h'
    · exact absurd h'.symm h1
    · exact absurd h' hxy
    subst h'
    refine ⟨ρ, hs, hρ, fun b hb => ⟨(hv b hb).1, fun a ha hab => ?_⟩⟩
    rw [dif_neg (ρ.injective.ne hab), dif_neg hab]
    exact Subtype.ext ((hv b hb).2 a ha hab)

end TetComplex

end SpineCalculus

end
