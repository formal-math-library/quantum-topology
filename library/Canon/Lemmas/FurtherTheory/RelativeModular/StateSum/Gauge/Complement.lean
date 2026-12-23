/-
The split along the rest of a star.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.Gauge.SplitColouring
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.Renaming

/-!
# Exchanging the old and the new vertex

Splitting `v` along `X` and along the rest `Y` of its star give the same complex with the two
vertices exchanged. So the steps of a sweep that shrink the rest are those that enlarge a set.

## Main definitions and results

* `SpineCalculus.TetComplex.isSplitSet_singleton`, `SpineCalculus.TetComplex.IsSplitSet.compl`.
* `SpineCalculus.TetComplex.splitRenaming`: the renaming.
* `SpineCalculus.TetComplex.rankedSum_split_complement`: the two state sums agree.
-/

open scoped Classical
open Finset

noncomputable section

namespace SpineCalculus

namespace TetComplex

variable {K : TetComplex} {v : K.Vertex} {X Y : Finset K.Tet}

/-- One tetrahedron at `v` can be split off. -/
theorem isSplitSet_singleton {t : K.Tet} {i : Fin 4} (hi : K.vertex t i = v) :
    K.IsSplitSet v {t} := by
  refine ⟨fun u hu => ⟨i, mem_singleton.1 hu ▸ hi⟩, fun e => ?_⟩
  rcases (K.cutSectors v {t} e).eq_empty_or_nonempty with h | ⟨q, hq⟩
  · simp [h]
  obtain ⟨⟨hq, hq0, hqe⟩, -⟩ := mem_cutSectors.1 hq
  refine (card_le_card (fun p hp => ?_ :
    _ ⊆ ({q, (q.1, q.2 * Equiv.swap 1 3)} : Finset _))).trans card_le_two
  obtain ⟨⟨hp, hp0, hpe⟩, -⟩ := mem_cutSectors.1 hp
  obtain ⟨u, P⟩ := p
  obtain ⟨u', Q⟩ := q
  obtain rfl : u = t := mem_singleton.1 hp
  obtain rfl : u' = u := mem_singleton.1 hq
  have h0 : P 0 = Q 0 := K.vertex_injective u' (hp0.trans hq0.symm)
  have h2 : P 2 = Q 2 := by
    have h := congrArg K.ends (hpe.trans hqe.symm)
    rw [K.ends_edge _ _ _ (P.injective.ne (by decide : (0 : Fin 4) ≠ 2)),
      K.ends_edge _ _ _ (Q.injective.ne (by decide : (0 : Fin 4) ≠ 2)), hp0, hq0,
      Sym2.congr_right] at h
    exact K.vertex_injective u' h
  have key : ∀ P Q : Equiv.Perm (Fin 4), P 0 = Q 0 → P 2 = Q 2 →
      P = Q ∨ P = Q * Equiv.swap 1 3 := by
    decide
  rcases key P Q h0 h2 with rfl | rfl <;> simp

variable (hX : K.IsSplitSet v X) (hY : K.IsSplitSet v Y)
  (hXY : ∀ t, (∃ i, K.vertex t i = v) → (t ∈ Y ↔ t ∉ X))

include hXY in
/-- The relation between a set and the rest of the star is symmetric. -/
theorem complement_symm (t : K.Tet) (ht : ∃ i, K.vertex t i = v) : t ∈ X ↔ t ∉ Y := by
  rw [hXY t ht, not_not]

include hXY in
/-- The sectors that look out of the rest are the others across those that look out of the
set. -/
theorem acrossSector_mem {e : K.Edge} {p : K.Tet × Equiv.Perm (Fin 4)}
    (hp : p ∈ K.cutSectors v X e) : acrossSector p ∈ K.cutSectors v Y e := by
  obtain ⟨⟨hX', hv, he⟩, hout⟩ := mem_cutSectors.1 hp
  have hρ := K.vertex_gluing (p.1, p.2 1)
  have h01 : p.2 0 ≠ p.2 1 := p.2.injective.ne (by decide)
  have hv' : K.vertex (acrossSector p).1 ((acrossSector p).2 0) = v := (hρ _ h01).1.trans hv
  refine mem_cutSectors.2 ⟨⟨(hXY _ ⟨_, hv'⟩).2 hout, hv', ?_⟩, ?_⟩
  · exact ((hρ _ (p.2.injective.ne (by decide))).2 _ h01 (p.2.injective.ne (by decide))).trans he
  · show (K.mate ((K.mate (p.1, p.2 1)).1, (K.gluing (p.1, p.2 1) * p.2) 1)).1 ∉ Y
    rw [Equiv.Perm.mul_apply, K.gluing_apex (p.1, p.2 1), Prod.mk.eta, K.mate_mate]
    exact fun h => (hXY _ ⟨_, hv⟩).1 h hX'

include hX hXY in
/-- The rest of the star of a split set is a split set. -/
theorem IsSplitSet.compl (hstar : ∀ t ∈ Y, ∃ i, K.vertex t i = v) : K.IsSplitSet v Y := by
  refine ⟨hstar, fun e => le_trans ?_ (hX.card_le e)⟩
  refine card_le_card_of_injOn acrossSector (fun p hp => ?_) fun p _ q _ h => ?_
  · exact acrossSector_mem (complement_symm hXY) hp
  · rw [← acrossSector_acrossSector p, h, acrossSector_acrossSector]

/-- A side that looks out of a set, seen from the rest. -/
def swapSide (hXY : ∀ t, (∃ i, K.vertex t i = v) → (t ∈ Y ↔ t ∉ X)) (p : K.CutSide v X) :
    K.CutSide v Y :=
  ⟨((K.mate (p.1.1, p.1.2.1)).1, (K.mate (p.1.1, p.1.2.1)).2,
      K.gluing (p.1.1, p.1.2.1) p.1.2.2), by
    obtain ⟨⟨u, j, i⟩, hu, hi, hij, hout⟩ := p
    have hv := ((K.vertex_gluing (u, j)) i hij).1.trans hi
    refine ⟨(hXY _ ⟨_, hv⟩).2 hout, hv, fun h => hij ?_, ?_⟩
    · exact (K.gluing (u, j)).injective (h.trans (K.gluing_apex (u, j)).symm)
    · rw [Prod.mk.eta, K.mate_mate]
      exact fun h => (hXY _ ⟨i, hi⟩).1 h hu⟩

/-- Crossing twice gives back the side. -/
theorem swapSide_swapSide (hYX : ∀ t, (∃ i, K.vertex t i = v) → (t ∈ X ↔ t ∉ Y))
    (p : K.CutSide v X) : swapSide hYX (swapSide hXY p) = p := by
  obtain ⟨⟨u, j, i⟩, hp⟩ := p
  refine Subtype.ext ?_
  simp only [swapSide, Prod.mk.eta, K.mate_mate, ← Equiv.Perm.mul_apply, K.gluing_mate_mul,
    Equiv.Perm.one_apply]

/-- The tetrahedra of the two splits. -/
def swapTet (hXY : ∀ t, (∃ i, K.vertex t i = v) → (t ∈ Y ↔ t ∉ X)) :
    K.SplitTet v X ≃ K.SplitTet v Y :=
  Equiv.sumCongr (Equiv.refl _)
    { toFun := swapSide hXY
      invFun := swapSide (complement_symm hXY)
      left_inv := swapSide_swapSide hXY _
      right_inv := swapSide_swapSide (complement_symm hXY) hXY }

/-- The relisting of a tetrahedron of a split for the other one. -/
def swapRelist : K.SplitTet v X → Equiv.Perm (Fin 4)
  | .inl _ => 1
  | .inr p => K.gluing (p.1.1, p.1.2.1) * Equiv.swap p.1.2.2 p.1.2.1

variable (K v)

/-- The face has a vertex at `v`. -/
def IsFaceAt (f : K.Face) : Prop :=
  ∃ b, b ≠ (K.side (f, false)).2 ∧ K.vertex (K.side (f, false)).1 b = v

/-- The exchange of the names of the edges. -/
def swapEdge : K.SplitEdge → K.SplitEdge
  | .inl (e, m) => .inl (e, if v ∈ K.ends e then !m else m)
  | .inr u => .inr u

/-- The exchange of the names of the faces. -/
def swapCell : K.SplitCell → K.SplitCell
  | .inl (f, m) => .inl (f, if K.IsFaceAt v f then !m else m)
  | .inr e => .inr e

/-- The exchange of the edges is an involution. -/
theorem swapEdge_involutive : Function.Involutive (K.swapEdge v) := by
  rintro (⟨e, m⟩ | u) <;> simp only [swapEdge]
  split_ifs <;> simp

/-- The exchange of the faces is an involution. -/
theorem swapCell_involutive : Function.Involutive (K.swapCell v) := by
  rintro (⟨f, m⟩ | u) <;> simp only [swapCell]
  split_ifs <;> simp

variable {K v}

/-- A face has a vertex at `v` when any of its sides has. -/
theorem isFaceAt_faceOf (t : K.Tet) (a : Fin 4) :
    K.IsFaceAt v (K.faceOf t a) ↔ ∃ b, b ≠ a ∧ K.vertex t b = v := by
  unfold IsFaceAt
  rcases K.eq_or_eq_mate (x := (t, a)) (y := K.side (K.faceOf t a, false)) (K.faceOf_side _) with
    h | h <;> rw [h]
  constructor
  · rintro ⟨b, hb, hv⟩
    obtain ⟨b, rfl⟩ := (K.gluing (t, a)).surjective b
    have hba : b ≠ a := fun h => hb (h ▸ K.gluing_apex (t, a))
    exact ⟨b, hba, (K.vertex_gluing (t, a) b hba).1.symm.trans hv⟩
  · rintro ⟨b, hba, hv⟩
    exact ⟨K.gluing (t, a) b,
      fun h => hba ((K.gluing (t, a)).injective (h.trans (K.gluing_apex (t, a)).symm)),
      (K.vertex_gluing (t, a) b hba).1.trans hv⟩

/-- The vertices correspond. -/
theorem splitVertex_swapTet (t : K.SplitTet v X) (a : Fin 4) :
    splitVertex (swapTet hXY t) (swapRelist t a) =
      Equiv.swap (some v) none (splitVertex t a) := by
  rcases t with t | ⟨⟨u, j, i⟩, hu, hi, hij, hout⟩
  · show splitVertex (.inl t : K.SplitTet v Y) a = _
    simp only [splitVertex]
    by_cases hv : K.vertex t a = v
    · by_cases ht : t ∈ X
      · simp [hv, ht, (hXY t ⟨a, hv⟩).not.2 (not_not.2 ht)]
      · simp [hv, ht, (hXY t ⟨a, hv⟩).2 ht]
    · simp [hv, Equiv.swap_apply_of_ne_of_ne]
  · show (if (K.gluing (u, j) * Equiv.swap i j) a = (K.mate (u, j)).2 then none
      else some (K.vertex (K.mate (u, j)).1 ((K.gluing (u, j) * Equiv.swap i j) a))) = _
    rw [Equiv.Perm.mul_apply, ← K.gluing_apex (u, j)]
    simp only [(K.gluing (u, j)).injective.eq_iff, splitVertex]
    by_cases ha : a = i
    · subst ha
      simp [hij, hi]
    by_cases haj : a = j
    · subst haj
      simp [hij, (K.vertex_gluing (u, a) i hij).1, hi]
    · have hne : K.vertex u a ≠ v := fun h => ha (K.vertex_injective u (h.trans hi.symm))
      simp [Equiv.swap_apply_of_ne_of_ne ha haj, haj, (K.vertex_gluing (u, j) a haj).1,
        Equiv.swap_apply_of_ne_of_ne, hne]

/-- The names of the edges correspond. -/
theorem splitEdge_swapTet (t : K.SplitTet v X) (a b : Fin 4) (hab : a ≠ b) :
    splitEdge (swapTet hXY t) (swapRelist t a) (swapRelist t b) =
      K.swapEdge v (splitEdge t a b) := by
  rcases t with t | ⟨⟨u, j, i⟩, hu, hi, hij, hout⟩
  · show splitEdge (.inl t : K.SplitTet v Y) a b = _
    have hends : v ∈ K.ends (K.edge t a b) ↔ K.vertex t a = v ∨ K.vertex t b = v := by
      rw [K.ends_edge t a b hab, Sym2.mem_iff, eq_comm, eq_comm (a := v)]
    simp only [splitEdge, swapEdge, hends]
    by_cases h : K.vertex t a = v ∨ K.vertex t b = v
    · have ht := hXY t (h.elim (fun h => ⟨a, h⟩) fun h => ⟨b, h⟩)
      by_cases ht' : t ∈ X <;> simp [h, ht, ht']
    · simp [h]
  · set ρ := K.gluing (u, j) with hρdef
    have hρ : ∀ c, c ≠ j → K.vertex (K.mate (u, j)).1 (ρ c) = K.vertex u c ∧ ∀ d, d ≠ j → d ≠ c →
        K.edge (K.mate (u, j)).1 (ρ d) (ρ c) = K.edge u d c := K.vertex_gluing (u, j)
    have hne : ∀ c, c ≠ i → K.vertex u c ≠ v := fun c hc h =>
      hc (K.vertex_injective u (h.trans hi.symm))
    have hmem : ∀ c, c ≠ i → v ∈ K.ends (K.edge u i c) := fun c hc => by
      rw [K.ends_edge u i c hc.symm, hi]; exact Sym2.mem_mk_left _ _
    have hnot : ∀ c d, c ≠ d → c ≠ i → d ≠ i → v ∉ K.ends (K.edge u c d) := fun c d h hc hd => by
      rw [K.ends_edge u c d h, Sym2.mem_iff, not_or]
      exact ⟨(hne c hc).symm, (hne d hd).symm⟩
    show splitEdge (.inr (swapSide hXY ⟨(u, j, i), hu, hi, hij, hout⟩) : K.SplitTet v Y)
      ((ρ * Equiv.swap i j) a) ((ρ * Equiv.swap i j) b) = _
    simp only [splitEdge, swapSide, ← K.gluing_apex (u, j), ← hρdef, Equiv.Perm.mul_apply,
      ρ.injective.eq_iff]
    by_cases ha : a = i
    · subst ha
      by_cases hb : b = j
      · subst hb; simp [swapEdge, hij]
      · simp [swapEdge, hij, hb, hab.symm, Equiv.swap_apply_of_ne_of_ne hab.symm hb,
          (hρ b hb).2 a hij hab, hmem b hab.symm]
    by_cases haj : a = j
    · subst haj
      by_cases hb : b = i
      · subst hb; simp [swapEdge, hij]
      · simp [swapEdge, hij, hb, hab.symm, Equiv.swap_apply_of_ne_of_ne hb hab.symm,
          (hρ b hab.symm).2 i hij (Ne.symm hb), hmem b hb]
    by_cases hb : b = i
    · subst hb
      simp [swapEdge, hij, ha, haj, Equiv.swap_apply_of_ne_of_ne ha haj,
        (hρ a haj).2 b hij hab.symm, K.edge_symm u b a, hmem a ha]
    by_cases hbj : b = j
    · subst hbj
      simp [swapEdge, hij, ha, haj, Equiv.swap_apply_of_ne_of_ne ha haj, hmem a ha]
      exact (K.edge_symm _ (ρ i) (ρ a)).trans ((hρ a haj).2 i hij (Ne.symm ha))
    · simp [swapEdge, haj, hbj, Equiv.swap_apply_of_ne_of_ne ha haj,
        Equiv.swap_apply_of_ne_of_ne hb hbj, (hρ b hbj).2 a haj hab,
        hnot a b hab ha hb]

include hX hY in
/-- The names of the faces correspond. -/
theorem splitCell_swapTet (t : K.SplitTet v X) (a : Fin 4) :
    splitCell (swapTet hXY t, swapRelist t a) = K.swapCell v (splitCell (t, a)) := by
  rcases t with t | ⟨⟨u, j, i⟩, hu, hi, hij, hout⟩
  · show splitCell ((.inl t : K.SplitTet v Y), a) = _
    simp only [splitCell, swapCell, isFaceAt_faceOf, Sum.inl.injEq, Prod.mk.injEq, true_and]
    by_cases h : ∃ b, b ≠ a ∧ K.vertex t b = v
    · rw [if_pos h]
      obtain ⟨b, hb, hv⟩ := h
      have hne : K.vertex t a ≠ v := fun he => hb (K.vertex_injective t (hv.trans he.symm))
      by_cases ht : t ∈ X <;> simp [hne, hXY t ⟨b, hv⟩, ht]
    · rw [if_neg h]
      have hn : ∀ Z : Finset K.Tet, K.IsSplitSet v Z → ¬ (t ∈ Z ∧ K.vertex t a ≠ v) :=
        fun Z hZ hc => h (hZ.exists_ne_vertex hc.1 hc.2)
      simp [hn X hX, hn Y hY]
  · set ρ := K.gluing (u, j) with hρdef
    show splitCell ((.inr (swapSide hXY ⟨(u, j, i), hu, hi, hij, hout⟩) : K.SplitTet v Y),
      (ρ * Equiv.swap i j) a) = _
    have hcone : K.IsFaceAt v (K.faceOf u j) := (isFaceAt_faceOf u j).2 ⟨i, hij, hi⟩
    simp only [splitCell, swapSide, ← K.gluing_apex (u, j), ← hρdef, Equiv.Perm.mul_apply,
      ρ.injective.eq_iff]
    have hface : K.faceOf (K.mate (u, j)).1 (ρ j) = K.faceOf u j := by
      rw [hρdef, K.gluing_apex (u, j)]
      exact K.faceOf_mate (u, j)
    by_cases ha : a = i
    · subst ha; simp [swapCell, hij, hface, hcone]
    by_cases haj : a = j
    · subst haj; simp [swapCell, hij, hface, hcone]
    · have key : ∀ (σ : Equiv.Perm (Fin 4)) (a j i : Fin 4), a ≠ j → a ≠ i → i ≠ j →
          2 - σ a - σ j - σ i = σ (2 - a - j - i) := by
        decide
      obtain ⟨P, h0, h1, h2, -⟩ := fourth_corner a j i haj ha hij
      have he := ((K.vertex_gluing (u, j)) (P 2)
        (h1 ▸ P.injective.ne (by decide : (2 : Fin 4) ≠ 1))).2 i hij
        (h0 ▸ P.injective.ne (by decide : (0 : Fin 4) ≠ 2))
      simp [swapCell, ha, haj, Equiv.swap_apply_of_ne_of_ne ha haj, hρdef,
        (key (K.gluing (u, j)) a j i haj ha hij).trans (congrArg _ h2.symm), he, ← h2]

include hXY in
/-- A name of an edge that occurs has its exchange occurring. -/
theorem used_swapEdge {x : K.SplitEdge}
    (h : ∃ (t : K.SplitTet v X) (a b : Fin 4), a ≠ b ∧ splitEdge t a b = x) :
    ∃ (t : K.SplitTet v Y) (a b : Fin 4), a ≠ b ∧ splitEdge t a b = K.swapEdge v x := by
  obtain ⟨t, a, b, hab, rfl⟩ := h
  exact ⟨_, _, _, (swapRelist t).injective.ne hab, splitEdge_swapTet hXY t a b hab⟩

include hX hY hXY in
/-- A name of a face that occurs has its exchange occurring. -/
theorem mem_range_swapCell {c : K.SplitCell}
    (h : c ∈ Set.range (splitCell (v := v) (X := X))) :
    K.swapCell v c ∈ Set.range (splitCell (v := v) (X := Y)) := by
  obtain ⟨⟨t, a⟩, rfl⟩ := h
  exact ⟨_, splitCell_swapTet hX hY hXY t a⟩

variable {eS eN : K.Edge}

/-- The renaming of the split along `X` to the split along the rest of the star, the link edges
`eS` and `eN` at `v` going over in turn. -/
def splitRenaming (hS : v ∈ K.ends eS) (hN : v ∈ K.ends eN) (hne : eS ≠ eN)
    (hlink : ∀ e, e ∈ K.link ∧ v ∈ K.ends e ↔ e = eS ∨ e = eN) :
    Renaming (splitData hX eS).complex (splitData hY eN).complex where
  tet := swapTet hXY
  relist := swapRelist
  sign_relist t := by
    rcases t with t | p
    · simp [swapRelist]
    · simp [swapRelist, Equiv.Perm.sign_mul, K.sign_gluing, Equiv.Perm.sign_swap p.2.2.2.1]
  face := Equiv.subtypeEquiv (Function.Involutive.toPerm _ (K.swapCell_involutive v))
    fun c => ⟨mem_range_swapCell hX hY hXY, fun h => by
      simpa [K.swapCell_involutive v c] using
        mem_range_swapCell hY hX (complement_symm hXY) h⟩
  edge := Equiv.subtypeEquiv (Function.Involutive.toPerm _ (K.swapEdge_involutive v))
    fun x => ⟨used_swapEdge hXY, fun h => by
      simpa [K.swapEdge_involutive v x] using used_swapEdge (complement_symm hXY) h⟩
  vertex := Equiv.swap (some v) none
  vertex_eq t a := splitVertex_swapTet hXY t a
  edge_eq t a b hab := by
    show (splitData hY eN).edge _ _ _ = _
    simp only [dif_neg hab, dif_neg ((swapRelist t).injective.ne hab)]
    exact Subtype.ext (splitEdge_swapTet hXY t a b hab)
  faceOf_eq t a := Subtype.ext <| by
    rw [CellData.faceOf_val]
    show _ = K.swapCell v ((splitData hX eS).complex.faceOf t a).1
    rw [CellData.faceOf_val]
    exact splitCell_swapTet hX hY hXY t a
  mem_link x := by
    show K.swapEdge v x.1 ∈ K.splitLink eN ↔ x.1 ∈ K.splitLink eS
    obtain ⟨⟨e, m⟩ | u, -⟩ := x
    · simp only [swapEdge, splitLink, Set.mem_ofPred_eq, Sum.inl.injEq, Prod.mk.injEq, or_false,
        reduceCtorEq]
      by_cases hv : v ∈ K.ends e
      · simp only [hv, if_true]
        have h := hlink e
        simp only [hv, and_true] at h
        rcases eq_or_ne e eS with rfl | h1 <;> cases m <;> simp_all
      · have h1 : e ≠ eS := fun h => hv (h ▸ hS)
        have h2 : e ≠ eN := fun h => hv (h ▸ hN)
        cases m <;> simp [hv, h1, h2]
    · simp [swapEdge, splitLink]

universe w₁ w w'

variable {G : Type w₁} [AddCommGroup G] {Z : Set G} {k : Type w} [Field k] {Λ : Type w'}
  [DecidableEq Λ]

include hXY in
/-- The split along `X` has the state sum of the split along the rest of the star for the
colouring changed at `v` and the opposite change. -/
theorem rankedSum_split_complement (S : SymbolSystem G Z k Λ) (hS : v ∈ K.ends eS)
    (hN : v ∈ K.ends eN) (hne : eS ≠ eN)
    (hlink : ∀ e, e ∈ K.link ∧ v ∈ K.ends e ↔ e = eS ∨ e = eN) (Φ : K.Colouring G) (x : G)
    (rk : Option K.Vertex ↪ ℕ) :
    (splitData hY eN).complex.rankedSum ((Equiv.swap (some v) none).toEmbedding.trans rk) S
        (splitColouring hY eN (Φ.shift (Pi.single v x)) (-x)) =
      (splitData hX eS).complex.rankedSum rk S (splitColouring hX eS Φ x) := by
  refine (splitRenaming hX hY hXY hS hN hne hlink).rankedSum_eq S (fun z => ?_) _ _ ?_
  · show rk (Equiv.swap (some v) none (Equiv.swap (some v) none z)) = rk z
    rw [Equiv.swap_apply_self]
  rintro ⟨name, t, a, b, hab, rfl⟩ z hz
  have he := splitEnds_splitEdge t a b hab
  change z ∈ K.splitEnds v (splitEdge t a b) at hz
  rw [he, Sym2.mem_iff] at hz
  wlog h : z = splitVertex t a generalizing a b
  · have hz' := hz.resolve_left h
    refine this b a hab.symm (splitEnds_splitEdge t b a hab.symm) (.inl hz') hz' |> fun H => ?_
    have heq : (⟨splitEdge t b a, t, b, a, hab.symm, rfl⟩ :
        (splitData hX eS).Edge) = ⟨splitEdge t a b, t, a, b, hab, rfl⟩ :=
      Subtype.ext (splitEdge_symm t a b)
    rwa [heq] at H
  subst h
  clear hz
  have hne' := (splitVertex_injective t).ne hab
  set t' := swapTet hXY t with ht'
  set a' := swapRelist t a with ha'
  set b' := swapRelist t b with hb'
  have hab' : a' ≠ b' := (swapRelist t).injective.ne hab
  have hname : K.swapEdge v (splitEdge t a b) = splitEdge t' a' b' :=
    (splitEdge_swapTet hXY t a b hab).symm
  have hσ : Equiv.swap (some v) none (splitVertex t a) = splitVertex t' a' :=
    (splitVertex_swapTet hXY t a).symm
  have hσ' : Equiv.swap (some v) none (splitVertex t b) = splitVertex t' b' :=
    (splitVertex_swapTet hXY t b).symm
  show (splitColouring hY eN (Φ.shift (Pi.single v x)) (-x)).value
      ⟨K.swapEdge v (splitEdge t a b), _⟩ (Equiv.swap (some v) none (splitVertex t a)) =
    collapseValue v Φ (splitEdge t a b) (splitVertex t a) +
      (if (splitData hX eS).complex.otherEnd ⟨splitEdge t a b, t, a, b, hab, rfl⟩
        (splitVertex t a) = none then x else 0) - (if splitVertex t a = none then x else 0)
  rw [TetComplex.otherEnd_eq (K := (splitData hX eS).complex)
    (e := ⟨splitEdge t a b, t, a, b, hab, rfl⟩) he hne']
  simp only [hname, hσ]
  show collapseValue v (Φ.shift (Pi.single v x)) (splitEdge t' a' b') (splitVertex t' a') +
      (if (splitData hY eN).complex.otherEnd ⟨splitEdge t' a' b', t', a', b', hab', rfl⟩
        (splitVertex t' a') = none then -x else 0) -
      (if splitVertex t' a' = none then -x else 0) = _
  rw [TetComplex.otherEnd_eq (K := (splitData hY eN).complex)
    (e := ⟨splitEdge t' a' b', t', a', b', hab', rfl⟩) (splitEnds_splitEdge t' a' b' hab')
    ((splitVertex_injective t').ne hab'), ← hσ, ← hσ', ← hname]
  -- the old edge of a name, and its degree after the change at `v`
  generalize splitEdge t a b = name at he ⊢
  generalize splitVertex t a = z at he hne' ⊢
  generalize splitVertex t b = z' at he hne' ⊢
  have hswap : ∀ z : Option K.Vertex,
      (Equiv.swap (some v) none z).getD v = z.getD v ∧
        (Equiv.swap (some v) none z = none ↔ z = some v) := fun z => by
    refine ⟨?_, by rw [← Equiv.eq_symm_apply, Equiv.symm_swap, Equiv.swap_apply_right]⟩
    rcases z with _ | z
    · simp
    · by_cases h : z = v
      · subst h; simp
      · simp [Equiv.swap_apply_of_ne_of_ne, h]
  rcases name with ⟨e, m⟩ | u
  · have hends : K.ends e = s(z.getD v, z'.getD v) := by
      have h := congrArg (Sym2.map fun y : Option K.Vertex => y.getD v) he
      simp only [splitEnds, Sym2.map_map, Sym2.map_mk] at h
      rw [← h]
      refine ((congrArg (fun f => Sym2.map f (K.ends e)) (funext fun y => ?_ : _ = id)).trans
        (congrFun Sym2.map_id _)).symm
      by_cases hy : m = true ∧ y = v <;> simp [hy]
    have hne'' : z.getD v ≠ z'.getD v := K.ends_ne hends
    simp only [collapseValue, swapEdge, (hswap z).1, Colouring.shift, otherEnd_eq hends hne'',
      (hswap z).2, (hswap z').2, Pi.single_apply]
    rcases z with _ | z <;> rcases z' with _ | z' <;>
      simp only [Option.getD_none, Option.getD_some, reduceCtorEq, Option.some.injEq, if_false,
        if_true] at hne'' ⊢ <;>
      (try split_ifs) <;> abel
  · have h : s(z, z') = s(some v, none) := he.symm
    simp only [collapseValue, swapEdge, (hswap z).2, (hswap z').2]
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

end TetComplex

end SpineCalculus

end
