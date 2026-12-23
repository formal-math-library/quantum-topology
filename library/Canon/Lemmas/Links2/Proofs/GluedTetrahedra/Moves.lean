/-
The moves on tables of glued tetrahedra and the official bistellar moves.
-/
import Canon.Lemmas.Links2.Proofs.GluedTetrahedra.Table
import Canon.Lemmas.Topology.TetrahedralGluing.MoveSequences
import Canon.Other.Proofs.Lemmas.Topology.GluedTetrahedra.Check
import Canon.Published2.GluingMoves

/-!
# Moves on tables of glued tetrahedra

The proofs code gluings of tetrahedra by tables of numbers and change the first tetrahedra of a
table by rules: `Canon.GluedTetrahedra.starBlock` stars the first tetrahedron at its centre, and
`Canon.GluedTetrahedra.twoThreeBlock` cuts the first two, glued along a face, into three round an
edge.  On tables of gluings these are the official 1–4 and 2–3 moves, and the inverse rules lead
back.

## Main results

* `Published2.Links.GluedTetrahedra.isStarring_iff`: the 1–4 move.
* `Published2.Links.GluedTetrahedra.isMove23_iff`: the 2–3 move.
* `Published2.Links.GluedTetrahedra.rebuild_unstarBlock`,
  `Published2.Links.GluedTetrahedra.rebuild_threeTwoBlock`: the inverse rules.
-/

noncomputable section

open Canon.GluedTetrahedra Equiv

namespace Published2.Links.GluedTetrahedra

/-- An entry determines the tetrahedron and the map of the corners. -/
theorem entry_inj {u v : ℕ} {f g : Fin 4 → Fin 4} : entry u f = entry v g ↔ u = v ∧ f = g := by
  refine ⟨fun h => ?_, fun h => by rw [h.1, h.2]⟩
  have hu := encode_div u f
  have hv := encode_div v g
  have hf := encode_mod u f
  have hg := encode_mod v g
  simp only [entry] at h
  rw [h] at hu hf
  exact ⟨hu.symm.trans hv, by
    rw [← permOf_encode f, ← permOf_encode g, ← hf, hg]⟩

/-- A table is that of the gluing `g`, for some choice of ideal corners, exactly when its entries
are those of `g`. -/
theorem exists_eq_table_iff_face {N : ℕ} {B : Table} (g : TetrahedralGluing (Fin N)) :
    (∃ m, B = table g m) ↔ B.length = N ∧ ∀ (i : Fin N) (a : Fin 4),
      (B.getD i default).face a = entry (g.partner (i, a)).1 (g.vertexMap (i, a)) := by
  constructor
  · rintro ⟨m, rfl⟩
    exact ⟨length_table g m, fun i a => by rw [getD_table, Cell.face_mk']⟩
  · rintro ⟨rfl, h⟩
    refine ⟨fun i => (B.getD i default).ideal, List.ext_getElem (length_table _ _).symm
      fun i hi hi' => ?_⟩
    rw [List.getElem_eq_getD (h := hi) default, List.getElem_eq_getD (h := hi') default]
    refine Eq.trans ?_ (getD_table g _ ⟨i, hi⟩).symm
    rw [show (fun a => entry (g.partner (⟨i, hi⟩, a)).1 (g.vertexMap (⟨i, hi⟩, a))) =
      (B.getD i default).face from funext fun a => (h ⟨i, hi⟩ a).symm]
    rfl

variable {τ σ : Type} {m n N : ℕ} (e : τ ≃ Fin n)

/-- The tetrahedra with the last `m` of them put first. -/
def split (m : ℕ) : τ ⊕ Fin m ≃ Fin (m + n) :=
  (sumComm _ _).trans (((Equiv.refl _).sumCongr e).trans finSumFinEquiv)

/-- The tetrahedra of the first summand come after the `m` others. -/
theorem split_inl (t : τ) : (split e m (.inl t) : ℕ) = m + e t := by
  simp [split]

/-- The `m` tetrahedra of the second summand come first. -/
theorem split_inr (k : Fin m) : (split e m (.inr k) : ℕ) = k := by
  simp [split]

/-- The tetrahedra with the last one put first. -/
def splitUnit : τ ⊕ Unit ≃ Fin (1 + n) :=
  (sumCongr (Equiv.refl _) finOneEquiv.symm).trans (split e 1)

/-- The tetrahedra of the first summand come after the other one. -/
theorem splitUnit_inl (t : τ) : (splitUnit e (.inl t) : ℕ) = 1 + e t :=
  split_inl e t

/-- The tetrahedron of the second summand comes first. -/
theorem splitUnit_inr (k : Unit) : (splitUnit e (.inr k) : ℕ) = 0 :=
  split_inr e _

/-- The entry after a replacement of the first tetrahedra of a face that was there before. -/
theorem newEntry_table (B : Block) (K : TetrahedralGluing σ) (e : σ ≃ Fin N) (μ : Fin N → ℕ)
    {i i' : ℕ} {b : Fin 4} {f : σ × Fin 4} {p r : Fin 4 → Fin 4}
    (h : B.pullFace i b = some ((e f.1 : ℕ), p)) (hp : p b = f.2)
    (h' : B.backFace (e (K.partner f).1) (K.partner f).2 = some (i', r)) :
    B.newEntry (table (K.reindex e) μ) i b = entry i' (r ∘ K.vertexMap f ∘ p) := by
  have ht : target (table (K.reindex e) μ) (e f.1) f.2 = e (K.partner f).1 :=
    (target_table _ _ _ _).trans (by simp [TetrahedralGluing.reindex])
  have ha : across (table (K.reindex e) μ) (e f.1) f.2 = K.vertexMap f :=
    (across_table _ _ _ _).trans (by simp [TetrahedralGluing.reindex])
  simp only [Block.newEntry, h, Block.remap, hp, ht, ha, K.vertexMap_self, h', Option.getD_some]

open GluingMoves

/-- The face before starring of a face after it. -/
theorem pullFace_star (f : (τ ⊕ Unit) × Fin 4) :
    starBlock.pullFace (split e 4 (outerFace f).1) (outerFace f).2 =
      some ((splitUnit e f.1 : ℕ), id) := by
  obtain ⟨i | i, a⟩ := f
  · simp only [outerFace, Block.pullFace, split_inl, splitUnit_inl, starBlock]
    simp
    omega
  · simp only [outerFace, Block.pullFace, split_inr, splitUnit_inr, starBlock]
    simp

/-- The face after starring of a face before it. -/
theorem backFace_star (f : (τ ⊕ Unit) × Fin 4) :
    starBlock.backFace (splitUnit e f.1) f.2 = some ((split e 4 (outerFace f).1 : ℕ), id) := by
  obtain ⟨i | i, a⟩ := f
  · simp only [outerFace, Block.backFace, split_inl, splitUnit_inl, starBlock]
    simp
    omega
  · simp only [outerFace, Block.backFace, split_inr, splitUnit_inr, starBlock]
    simp

/-- The entries of the table of a gluing, read along a numbering of its tetrahedra. -/
theorem exists_eq_table_reindex_iff {B : Table} (L : TetrahedralGluing σ) (e : σ ≃ Fin N) :
    (∃ μ, B = table (L.reindex e) μ) ↔ B.length = N ∧ ∀ x : σ × Fin 4,
      (B.getD (e x.1) default).face x.2 = entry (e (L.partner x).1) (L.vertexMap x) := by
  rw [exists_eq_table_iff_face]
  refine and_congr_right fun _ => ⟨fun h x => (h (e x.1) x.2).trans ?_, fun h i a => ?_⟩
  · simp [TetrahedralGluing.reindex]
  · have := h (e.symm i, a)
    simp only [apply_symm_apply] at this
    exact this

/-- A face is glued to a given face by a given map of the corners exactly when its entry says so. -/
theorem entry_eq_entry_iff (L : TetrahedralGluing σ) (e : σ ≃ Fin N) {x y : σ × Fin 4}
    {p : Perm (Fin 4)} (hp : p x.2 = y.2) :
    entry (e y.1) p = entry (e (L.partner x).1) (L.vertexMap x) ↔
      L.partner x = y ∧ L.vertexMap x = p := by
  rw [entry_inj]
  constructor
  · rintro ⟨h, h'⟩
    obtain rfl : p = L.vertexMap x := DFunLike.coe_injective h'
    exact ⟨Prod.ext (e.injective (Fin.ext h.symm)) ((L.vertexMap_self x).symm.trans hp), rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩

/-- A face after a replacement is glued as expected exactly when the table says so. -/
theorem face_rebuild_iff {B : Block} {A : Table} (hl : (B.rebuild A).length = N)
    (L : TetrahedralGluing σ) (e : σ ≃ Fin N) {x y : σ × Fin 4} {p : Perm (Fin 4)}
    (hp : p x.2 = y.2) (h : B.newEntry A (e x.1) x.2 = entry (e y.1) p) :
    ((B.rebuild A).getD (e x.1) default).face x.2 = entry (e (L.partner x).1) (L.vertexMap x) ↔
      L.partner x = y ∧ L.vertexMap x = p := by
  rw [Block.face_rebuild (by rw [hl]; exact Fin.isLt _), h, entry_eq_entry_iff L e hp]

/-- The entries of the faces between the new tetrahedra after starring. -/
theorem newEntry_star_inner (A : Table) {k l : Fin 4} (hkl : k ≠ l) :
    starBlock.newEntry A (split e 4 (.inr k)) l = entry (split e 4 (.inr l)) (swap k l) := by
  have : (l : ℕ) ≠ k := fun h => hkl (Fin.ext h.symm)
  simp [Block.newEntry, Block.pullFace, split_inr, starBlock, this, swap_comm k l, cornerIndex,
    Nat.mod_eq_of_lt k.isLt]

/-- **The 1–4 move.**  One gluing arises from another by the official 1–4 move at its first
tetrahedron exactly when `starBlock` leads from the table of the one to that of the other. -/
theorem isStarring_iff (K : TetrahedralGluing (τ ⊕ Unit)) (L : TetrahedralGluing (τ ⊕ Fin 4))
    (μ : Fin (1 + n) → ℕ) :
    IsStarring K L ↔ ∃ μ', starBlock.rebuild (table (K.reindex (splitUnit e)) μ) =
      table (L.reindex (split e 4)) μ' := by
  set A := table (K.reindex (splitUnit e)) μ with hA
  have hl : (starBlock.rebuild A).length = 4 + n := by
    rw [Block.length_rebuild, hA, length_table]
    simp only [starBlock]
    omega
  have hlab : ∀ f : (τ ⊕ Unit) × Fin 4, (outerFace f).2 = f.2 := by
    rintro ⟨i | i, a⟩ <;> rfl
  have outer : ∀ f, _ ↔ L.partner (outerFace f) = outerFace (K.partner f) ∧
      L.vertexMap (outerFace f) = K.vertexMap f := fun f =>
    face_rebuild_iff hl L (split e 4) (by rw [hlab, hlab, K.vertexMap_self]) <|
      newEntry_table starBlock K (splitUnit e) μ (pullFace_star e f) (hlab f) (backFace_star e _)
  have inner : ∀ k l : Fin 4, k ≠ l → (_ ↔ L.partner (.inr k, l) = (.inr l, k) ∧
      L.vertexMap (.inr k, l) = swap k l) := fun k l hkl =>
    face_rebuild_iff hl L (split e 4) (swap_apply_right k l) (newEntry_star_inner e A hkl)
  rw [exists_eq_table_reindex_iff, and_iff_right hl]
  constructor
  · rintro ⟨h, h'⟩ ⟨t | k, l⟩
    · exact (outer (.inl t, l)).2 (h' _)
    · by_cases hkl : k = l
      · subst hkl
        exact (outer (.inr (), k)).2 (h' _)
      · exact (inner k l hkl).2 (h k l hkl)
  · exact fun h => ⟨fun k l hkl => (inner k l hkl).1 (h (.inr k, l)), fun f => (outer f).1 (h _)⟩

/-- The faces on the boundary of the two tetrahedra that a 2–3 move replaces, and those of the
others. -/
def IsOuter (f : (τ ⊕ Fin 2) × Fin 4) : Prop := f.1.isRight → f.2 ≠ 3

open TetrahedralGluing (move23Face)

/-- The face before the 2–3 move of a face on the boundary after it. -/
theorem pullFace_twoThree {f : (τ ⊕ Fin 2) × Fin 4} (hf : IsOuter f) :
    twoThreeBlock.pullFace (split e 3 (move23Face f).1.1) (move23Face f).1.2 =
      some ((split e 2 f.1 : ℕ), ⇑(move23Face f).2⁻¹) := by
  obtain ⟨i | i, a⟩ := f
  · simp [move23Face, Block.pullFace, split_inl, twoThreeBlock, Nat.add_comm]
  · obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.2 (show a ≠ Fin.last 3 from hf rfl)
    have key : ∀ (i : Fin 2) (k : Fin 3),
        twoThreeBlock.pull k (if i = 0 then k.castSucc else 3) =
          some ((i : ℕ), ⇑(if i = 0 then (1 : Perm (Fin 4)) else swap k.castSucc 3)⁻¹) := by
      decide +kernel
    have hk : (k : ℕ) % 3 = k := Nat.mod_eq_of_lt k.isLt
    have hlt : (k : ℕ) < twoThreeBlock.newSize := k.isLt
    have := key i k
    simp only [move23Face]
    split_ifs at this ⊢ with h <;>
      simpa [Block.pullFace, split_inr, hk, hlt] using this

/-- The face after the 2–3 move of a face on the boundary before it. -/
theorem backFace_twoThree {f : (τ ⊕ Fin 2) × Fin 4} (hf : IsOuter f) :
    twoThreeBlock.backFace (split e 2 f.1) f.2 =
      some ((split e 3 (move23Face f).1.1 : ℕ), ⇑(move23Face f).2) := by
  obtain ⟨i | i, a⟩ := f
  · have h : ¬2 + (e i : ℕ) < 2 := by omega
    simp [move23Face, Block.backFace, split_inl, twoThreeBlock, h, Nat.add_comm]
  · obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.2 (show a ≠ Fin.last 3 from hf rfl)
    have key : ∀ (i : Fin 2) (k : Fin 3),
        twoThreeBlock.back i k.castSucc =
          some ((k : ℕ), ⇑(if i = 0 then (1 : Perm (Fin 4)) else swap k.castSucc 3)) := by
      decide +kernel
    have hk : (k : ℕ) % 3 = k := Nat.mod_eq_of_lt k.isLt
    have hlt : (i : ℕ) < twoThreeBlock.oldSize := i.isLt
    have := key i k
    simp only [move23Face]
    split_ifs at this ⊢ with h <;>
      simpa [Block.backFace, split_inr, hk, hlt] using this

/-- When the two tetrahedra are glued to each other, the faces on the boundary are glued to such
faces. -/
theorem isOuter_partner {K : TetrahedralGluing (τ ⊕ Fin 2)}
    (hK : K.partner (.inr 0, 3) = (.inr 1, 3)) {f : (τ ⊕ Fin 2) × Fin 4} (hf : IsOuter f) :
    IsOuter (K.partner f) := by
  intro hr h3
  obtain ⟨i, hi⟩ := Sum.isRight_iff.1 hr
  have hp : K.partner f = (.inr i, 3) := Prod.ext hi h3
  have hf' : f = K.partner (.inr i, 3) := by rw [← hp, K.partner_partner]
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · rw [hf', hK] at hf
    exact hf rfl rfl
  · rw [hf', ← hK, K.partner_partner] at hf
    exact hf rfl rfl

/-- The map of the corners carries a face to the face which it becomes. -/
theorem move23Face_label (f : (τ ⊕ Fin 2) × Fin 4) :
    (move23Face f).2 f.2 = (move23Face f).1.2 := by
  obtain ⟨i | i, a⟩ := f
  · rfl
  · simp only [move23Face]
    split_ifs
    · rfl
    · exact swap_apply_left _ _

/-- The entries of the faces between the new tetrahedra after cutting two into three. -/
theorem newEntry_twoThree_inner (A : Table) {k l : Fin 3} (hkl : k ≠ l) :
    twoThreeBlock.newEntry A (split e 3 (.inr k)) l.castSucc =
      entry (split e 3 (.inr l)) (swap k.castSucc l.castSucc) := by
  have h : (l : ℕ) ≠ k := fun h => hkl (Fin.ext h.symm)
  have hc : cornerIndex k = k.castSucc := Fin.ext (Nat.mod_eq_of_lt (by omega))
  simp [Block.newEntry, Block.pullFace, split_inr, twoThreeBlock, h, hc, l.isLt.ne,
    swap_comm l.castSucc]

/-- **The 2–3 move.**  One gluing arises from another by the official 2–3 move at its first two
tetrahedra exactly when these are glued along their last faces, with the corners in order, and
`twoThreeBlock` leads from the table of the one to that of the other. -/
theorem isMove23_iff (K : TetrahedralGluing (τ ⊕ Fin 2)) (L : TetrahedralGluing (τ ⊕ Fin 3))
    (μ : Fin (2 + n) → ℕ) :
    K.IsMove23 L ↔ (K.partner (.inr 0, 3) = (.inr 1, 3) ∧ K.vertexMap (.inr 0, 3) = 1) ∧
      ∃ μ', twoThreeBlock.rebuild (table (K.reindex (split e 2)) μ) =
        table (L.reindex (split e 3)) μ' := by
  rw [TetrahedralGluing.IsMove23, ← and_assoc]
  refine and_congr_right fun hK => ?_
  set A := table (K.reindex (split e 2)) μ with hA
  have hl : (twoThreeBlock.rebuild A).length = 3 + n := by
    rw [Block.length_rebuild, hA, length_table]
    simp only [twoThreeBlock]
    omega
  have hout := fun f => isOuter_partner hK.1 (f := f)
  have outer : ∀ f, IsOuter f → (_ ↔ L.partner (move23Face f).1 = (move23Face (K.partner f)).1 ∧
      L.vertexMap (move23Face f).1 =
        (move23Face (K.partner f)).2 * K.vertexMap f * (move23Face f).2⁻¹) := fun f hf =>
    face_rebuild_iff hl L (split e 3)
      (by rw [← move23Face_label, ← move23Face_label]; simp [K.vertexMap_self]) <|
      newEntry_table twoThreeBlock K (split e 2) μ (pullFace_twoThree e hf)
        (by rw [← move23Face_label]; simp) (backFace_twoThree e (hout f hf))
  have inner : ∀ k l : Fin 3, k ≠ l → (_ ↔
      L.partner (.inr k, l.castSucc) = (.inr l, k.castSucc) ∧
        L.vertexMap (.inr k, l.castSucc) = swap k.castSucc l.castSucc) := fun k l hkl =>
    face_rebuild_iff hl L (split e 3) (swap_apply_right _ _) (newEntry_twoThree_inner e A hkl)
  rw [exists_eq_table_reindex_iff, and_iff_right hl]
  constructor
  · rintro ⟨h, h'⟩ ⟨t | k, l⟩
    · exact (outer (.inl t, l) (by simp [IsOuter])).2 (h' _ (by simp))
    · have hm : ∀ i : Fin 2, (move23Face (.inr i, k.castSucc) : ((τ ⊕ Fin 3) × Fin 4) × _).1 =
          (.inr k, if i = 0 then k.castSucc else 3) := fun i => by
        have hk : (⟨(k.castSucc : ℕ) % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) = k :=
          Fin.ext (Nat.mod_eq_of_lt k.isLt)
        simp only [move23Face, hk]
        split_ifs <;> rfl
      have ho : ∀ i : Fin 2, IsOuter (τ := τ) (.inr i, k.castSucc) := fun i _ =>
        Fin.castSucc_ne_last k
      have hi := fun i => (outer _ (ho i)).2 (h' _ (ho i))
      simp only [hm] at hi
      rcases Fin.eq_castSucc_or_eq_last l with ⟨l, rfl⟩ | rfl
      · by_cases hkl : k = l
        · subst hkl
          exact hi 0
        · exact (inner k l hkl).2 (h k l hkl)
      · exact hi 1
  · exact fun h => ⟨fun k l hkl => (inner k l hkl).1 (h (.inr k, l.castSucc)),
      fun f hf => (outer f hf).1 (h _)⟩

/-- The 4–1 move: `unstarBlock` leads back from the table after an official 1–4 move. -/
theorem rebuild_unstarBlock {K : TetrahedralGluing (τ ⊕ Unit)}
    {L : TetrahedralGluing (τ ⊕ Fin 4)} (h : IsStarring K L) (μ : Fin (4 + n) → ℕ) :
    ∃ μ', unstarBlock.rebuild (table (L.reindex (split e 4)) μ) =
      table (K.reindex (splitUnit e)) μ' := by
  have hl : (unstarBlock.rebuild (table (L.reindex (split e 4)) μ)).length = 1 + n := by
    rw [Block.length_rebuild, length_table]
    simp only [unstarBlock]
    omega
  refine (exists_eq_table_reindex_iff K (splitUnit e)).2 ⟨hl, fun f => ?_⟩
  refine (face_rebuild_iff hl K (splitUnit e) (K.vertexMap_self f) ?_).2 ⟨rfl, rfl⟩
  rw [← (h.2 f).2]
  exact newEntry_table unstarBlock L (split e 4) μ (backFace_star e f)
    (by obtain ⟨i | i, a⟩ := f <;> rfl) (by rw [(h.2 f).1]; exact pullFace_star e (K.partner f))

/-- The 3–2 move: `threeTwoBlock` leads back from the table after an official 2–3 move. -/
theorem rebuild_threeTwoBlock {K : TetrahedralGluing (τ ⊕ Fin 2)}
    {L : TetrahedralGluing (τ ⊕ Fin 3)} (h : K.IsMove23 L) (μ : Fin (3 + n) → ℕ) :
    ∃ μ', threeTwoBlock.rebuild (table (L.reindex (split e 3)) μ) =
      table (K.reindex (split e 2)) μ' := by
  have hl : (threeTwoBlock.rebuild (table (L.reindex (split e 3)) μ)).length = 2 + n := by
    rw [Block.length_rebuild, length_table]
    simp only [threeTwoBlock]
    omega
  refine (exists_eq_table_reindex_iff K (split e 2)).2 ⟨hl, fun f => ?_⟩
  refine (face_rebuild_iff hl K (split e 2) (K.vertexMap_self f) ?_).2 ⟨rfl, rfl⟩
  by_cases hf : IsOuter f
  · obtain ⟨h₁, h₂⟩ := h.2.2.2 f hf
    have hb := pullFace_twoThree e (isOuter_partner h.1 hf)
    rw [← h₁] at hb
    refine (newEntry_table threeTwoBlock L (split e 3) μ (backFace_twoThree e hf)
      (move23Face_label f) hb).trans ?_
    rw [h₂]
    refine congrArg (entry _) (funext fun a => ?_)
    simp
  · obtain ⟨t | i, a⟩ := f
    · exact absurd (fun h => by simp at h) hf
    · obtain rfl : a = 3 := by simpa [IsOuter] using hf
      have hi : K.partner (.inr i, 3) = (.inr (1 - i), 3) ∧ K.vertexMap (.inr i, 3) = 1 := by
        obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        · exact ⟨h.1, h.2.1⟩
        · have := K.vertexMap_partner (.inr 0, 3)
          rw [h.1, h.2.1, inv_one] at this
          exact ⟨by rw [← h.1, K.partner_partner]; rfl, this⟩
      have hv : ((1 - i : Fin 2) : ℕ) = 1 - i := by omega
      simp only [hi.1, hi.2, Block.newEntry, Block.pullFace, split_inr]
      rw [if_pos (show (i : ℕ) < threeTwoBlock.newSize from i.isLt), hv]
      rfl

/-! ### Tables without ideal corners -/

/-- The table of a gluing without ideal corners. -/
theorem eq_table_zero {B : Table} {g : TetrahedralGluing (Fin N)} (h : ∃ μ, B = table g μ)
    (h0 : ∀ X ∈ B, X.ideal = 0) : B = table g 0 := by
  obtain ⟨μ, rfl⟩ := h
  rw [show μ = 0 from funext fun i => h0 _ (List.mem_ofFn.2 ⟨i, rfl⟩)]

/-- No corner is ideal in this table. -/
theorem ideal_table_zero (g : TetrahedralGluing (Fin N)) : ∀ X ∈ table g 0, X.ideal = 0 := by
  intro X hX
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hX
  rfl

/-- A corner without mark is not ideal. -/
theorem isIdeal_eq_false {A : Table} (hA : ∀ X ∈ A, X.ideal = 0) (i : ℕ) (a : Fin 4) :
    isIdeal A i a = false := by
  have : (A.getD i default).ideal = 0 := by
    rw [List.getD_eq_getElem?_getD]
    cases h : A[i]? with
    | none => rfl
    | some X => exact hA X (List.mem_of_getElem? h)
  rw [isIdeal, this, Nat.zero_testBit]

/-- A replacement by tetrahedra without ideal corners creates none. -/
theorem ideal_rebuild_eq_zero {B : Block} {A : Table} (hA : ∀ X ∈ A, X.ideal = 0)
    (hB : ∀ i, B.ideal A i = 0) : ∀ X ∈ B.rebuild A, X.ideal = 0 := by
  intro X hX
  simp only [Block.rebuild, List.mem_append, List.mem_map] at hX
  obtain ⟨i, -, rfl⟩ | ⟨Y, hY, rfl⟩ := hX
  · exact hB i
  · exact hA Y (List.mem_of_mem_drop hY)

/-- Starring creates no ideal corners. -/
theorem ideal_star {A : Table} (hA : ∀ X ∈ A, X.ideal = 0) (i : ℕ) : starBlock.ideal A i = 0 := by
  simp [starBlock, isIdeal_eq_false hA]

/-- Undoing a starring creates no ideal corners. -/
theorem ideal_unstar {A : Table} (hA : ∀ X ∈ A, X.ideal = 0) (i : ℕ) :
    unstarBlock.ideal A i = 0 := by
  simp [unstarBlock, isIdeal_eq_false hA]

/-- Cutting two tetrahedra into three creates no ideal corners. -/
theorem ideal_twoThree {A : Table} (hA : ∀ X ∈ A, X.ideal = 0) (i : ℕ) :
    twoThreeBlock.ideal A i = 0 := by
  simp [twoThreeBlock, isIdeal_eq_false hA]

/-- Undoing this creates no ideal corners. -/
theorem ideal_threeTwo {A : Table} (hA : ∀ X ∈ A, X.ideal = 0) (i : ℕ) :
    threeTwoBlock.ideal A i = 0 := by
  simp [threeTwoBlock, isIdeal_eq_false hA]

end Published2.Links.GluedTetrahedra

end
