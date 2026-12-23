import Canon.HigherFusion.Ribbon.Category
import Canon.Lemmas.FurtherTheory.RibbonTurns.AxialPicture

/-!
# Diagonal rotations of cells

The diagonal rotations of space are the triples of signs with product one: the identity and the half
turns about the coordinate axes.  With the operators of cells they form a category of cells: an
arrow multiplies the coordinates by signs and then includes the box and its intervals in others.
Every cell is isomorphic in it to the cell with the directions of the signs `-1` reversed.

## Main definitions

* `FurtherTheory.RibbonTurns.diagonalSigns`: the group of the diagonal rotations.
* `FurtherTheory.RibbonTurns.SignedCell`: the category of cells.
* `FurtherTheory.RibbonTurns.SignedCell.toPicture`: its arrows as pictures.
* `FurtherTheory.RibbonTurns.flip ε`: the reversal of the directions with sign `-1`.
* `FurtherTheory.RibbonTurns.flipIso ε`: the reversed cells are isomorphic to the cells.
-/

open scoped Matrix

open CategoryTheory Opposite HigherBord HigherFusion

noncomputable section

namespace FurtherTheory.RibbonTurns

/-! ### Signs -/

section Signs

variable {m n l : ℕ}

/-- A monotone map conjugated by the order reversals. -/
def revConj (f : Fin (m + 1) →o Fin (n + 1)) : Fin (m + 1) →o Fin (n + 1) :=
  ⟨fun j => (f j.rev).rev, fun _ _ h => Fin.rev_le_rev.2 (f.monotone (Fin.rev_le_rev.2 h))⟩

@[simp]
theorem revConj_apply (f : Fin (m + 1) →o Fin (n + 1)) (j : Fin (m + 1)) :
    revConj f j = (f j.rev).rev :=
  rfl

/-- A place in a row, counted from the other end for the sign `-1`. -/
def signRev (ε : ℤˣ) (j : Fin (n + 1)) : Fin (n + 1) :=
  if ε = 1 then j else j.rev

@[simp]
theorem signRev_one (j : Fin (n + 1)) : signRev 1 j = j :=
  rfl

@[simp]
theorem signRev_neg_one (j : Fin (n + 1)) : signRev (-1) j = j.rev :=
  rfl

/-- A monotone map, conjugated by the order reversals for the sign `-1`. -/
def signConj (ε : ℤˣ) (f : Fin (m + 1) →o Fin (n + 1)) : Fin (m + 1) →o Fin (n + 1) :=
  if ε = 1 then f else revConj f

@[simp]
theorem signConj_one (f : Fin (m + 1) →o Fin (n + 1)) : signConj 1 f = f :=
  rfl

@[simp]
theorem signConj_neg_one (f : Fin (m + 1) →o Fin (n + 1)) : signConj (-1) f = revConj f :=
  rfl

/-- The product of the signs counts the places from the other end twice. -/
theorem signRev_mul (ε ε' : ℤˣ) (j : Fin (n + 1)) :
    signRev (ε * ε') j = signRev ε (signRev ε' j) := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or ε' with rfl | rfl <;>
    simp

/-- The product of the signs conjugates twice. -/
theorem signConj_mul (ε ε' : ℤˣ) (f : Fin (m + 1) →o Fin (n + 1)) :
    signConj (ε * ε') f = signConj ε (signConj ε' f) := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or ε' with rfl | rfl <;>
    simp [OrderHom.ext_iff, funext_iff]

/-- The identity is conjugated to itself. -/
@[simp]
theorem signConj_id (ε : ℤˣ) :
    signConj ε (OrderHom.id : Fin (n + 1) →o Fin (n + 1)) = OrderHom.id := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [OrderHom.ext_iff, funext_iff]

/-- Composites are conjugated factor by factor. -/
theorem signConj_comp (ε : ℤˣ) (g : Fin (n + 1) →o Fin (l + 1)) (f : Fin (m + 1) →o Fin (n + 1)) :
    signConj ε (g.comp f) = (signConj ε g).comp (signConj ε f) := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [OrderHom.ext_iff, funext_iff]

/-- The conjugated map at a place counted from the other end. -/
theorem signConj_signRev (ε : ℤˣ) (f : Fin (m + 1) →o Fin (n + 1)) (j : Fin (m + 1)) :
    signConj ε f (signRev ε j) = signRev ε (f j) := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp

/-- The place of the conjugated map counted from the other end. -/
theorem signRev_signConj (ε : ℤˣ) (f : Fin (m + 1) →o Fin (n + 1)) (j : Fin (m + 1)) :
    signRev ε (signConj ε f j) = f (signRev ε j) := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp

/-- The sign as a real number. -/
def signValue (ε : ℤˣ) : ℝ :=
  if ε = 1 then 1 else -1

@[simp]
theorem signValue_one : signValue 1 = 1 :=
  if_pos rfl

@[simp]
theorem signValue_neg_one : signValue (-1) = -1 :=
  if_neg (by decide)

/-- Products of signs. -/
theorem signValue_mul (ε ε' : ℤˣ) : signValue (ε * ε') = signValue ε * signValue ε' := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or ε' with rfl | rfl <;>
    simp

end Signs

/-! ### The diagonal rotations -/

/-- The diagonal rotations of space, as triples of signs with product one. -/
def diagonalSigns : Subgroup (Fin 3 → ℤˣ) where
  carrier := {ε | ε 0 * ε 1 * ε 2 = 1}
  mul_mem' {ε ε'} h h' := by
    change ε 0 * ε' 0 * (ε 1 * ε' 1) * (ε 2 * ε' 2) = 1
    rw [mul_mul_mul_comm (ε 0), mul_mul_mul_comm, h, h', one_mul]
  one_mem' := by simp
  inv_mem' {ε} h := by
    change (ε 0)⁻¹ * (ε 1)⁻¹ * (ε 2)⁻¹ = 1
    rw [← mul_inv, ← mul_inv, h, inv_one]

/-- The rotation that multiplies the coordinates by signs. -/
def diagonalRotation : diagonalSigns →* Matrix.rotationGroup 3 where
  toFun ε := ⟨⟨Matrix.diagonal fun i => signValue (ε.1 i), by
      rw [Matrix.mem_orthogonalGroup_iff, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
        ← Matrix.diagonal_one]
      exact congrArg Matrix.diagonal (funext fun i => by
        rw [← signValue_mul, Int.units_mul_self, signValue_one])⟩, by
    change (Matrix.diagonal fun i => signValue (ε.1 i)).det = 1
    rw [Matrix.det_diagonal, Fin.prod_univ_three, ← signValue_mul, ← signValue_mul, ε.2,
      signValue_one]⟩
  map_one' := Subtype.ext (Subtype.ext (by simp))
  map_mul' ε ε' := Subtype.ext (Subtype.ext (by simp [signValue_mul]))

/-- The rotation multiplies the coordinates by the signs. -/
theorem diagonalRotation_mulVec (ε : diagonalSigns) (v : Fin 3 → ℝ) (i : Fin 3) :
    (rotationMatrix (diagonalRotation ε) *ᵥ v) i = signValue (ε.1 i) * v i :=
  Matrix.mulVec_diagonal (fun i => signValue (ε.1 i)) v i

/-! ### The category of cells and signed operators -/

/-- An operator of cells turned by a diagonal rotation: the rotation and an operator of parameters
carry intervals into intervals, in the order that the signs give. -/
@[ext]
structure SignedOperator (J K : Cell) : Type where
  /-- The signs of the rotation. -/
  sign : diagonalSigns
  /-- The operator of parameters. -/
  param : Fin (J.dim + 1) →o Fin (K.dim + 1)
  /-- The maps of the intervals in the order of `K`. -/
  maps : ∀ i, Fin (J.len i + 1) →o Fin (K.len i + 1)
  /-- Intervals go into intervals. -/
  mem : ∀ i j s, ∀ x ∈ Set.Icc ((J.I i).a j s) ((J.I i).b j s), signValue (sign.1 i) * x ∈ Set.Icc
    ((K.I i).a (maps i (signRev (sign.1 i) j)) (ExtSimplex.map param s))
    ((K.I i).b (maps i (signRev (sign.1 i) j)) (ExtSimplex.map param s))

namespace SignedOperator

variable {J K N : Cell}

/-- An operator of cells, not turned. -/
def ofOperator (e : CellOperator J K) : SignedOperator J K where
  sign := 1
  param := e.1.1
  maps := e.1.2
  mem i j s x hx := by
    change signValue 1 * x ∈ Set.Icc ((K.I i).a (e.1.2 i j) (ExtSimplex.map e.1.1 s))
      ((K.I i).b (e.1.2 i j) (ExtSimplex.map e.1.1 s))
    rw [signValue_one, one_mul]
    exact ⟨(e.2 i j s).1.trans hx.1, hx.2.trans (e.2 i j s).2⟩

/-- The composite. -/
def comp (f : SignedOperator J K) (g : SignedOperator K N) : SignedOperator J N where
  sign := g.sign * f.sign
  param := g.param.comp f.param
  maps i := (g.maps i).comp (signConj (g.sign.1 i) (f.maps i))
  mem i j s x hx := by
    have h := g.mem i _ _ _ (f.mem i j s x hx)
    rw [← signConj_signRev, ← signRev_mul, ← ExtSimplex.map_comp, ← mul_assoc, ← signValue_mul] at h
    exact h

/-- The rotation and the operator of parameters carry the box into the box. -/
theorem isAxial (f : SignedOperator J K) : IsAxial J K (diagonalRotation f.sign) f.param where
  axis := ⟨_, fun v => diagonalRotation_mulVec f.sign v 2⟩
  box x hx i := by
    change (K.I i).a 0 (ExtSimplex.map f.param x.2) <
        (rotationMatrix (diagonalRotation f.sign) *ᵥ x.1) i ∧
      (rotationMatrix (diagonalRotation f.sign) *ᵥ x.1) i <
        (K.I i).b (Fin.last _) (ExtSimplex.map f.param x.2)
    rw [diagonalRotation_mulVec]
    have h₀ := f.mem i 0 x.2 _ ⟨le_rfl, ((J.I i).lt 0 x.2).le⟩
    have h₁ := f.mem i (Fin.last _) x.2 _ ⟨((J.I i).lt _ x.2).le, le_rfl⟩
    have ha (j) := (K.I i).a_mono 0 j (Fin.zero_le _) (ExtSimplex.map f.param x.2)
    have hb (j) := (K.I i).b_mono j (Fin.last _) (Fin.le_last _) (ExtSimplex.map f.param x.2)
    obtain ⟨hx₀, hx₁⟩ := hx i
    rcases Int.units_eq_one_or (f.sign.1 i) with h | h <;> rw [h] at h₀ h₁ ⊢
    · rw [signValue_one, one_mul] at h₀ h₁ ⊢
      exact ⟨((ha _).trans h₀.1).trans_lt hx₀, hx₁.trans_le (h₁.2.trans (hb _))⟩
    · rw [signValue_neg_one, neg_one_mul] at h₀ h₁ ⊢
      exact ⟨((ha _).trans h₁.1).trans_lt (neg_lt_neg hx₁),
        (neg_lt_neg hx₀).trans_le (h₀.2.trans (hb _))⟩
  slab i x := fun ⟨j, hj⟩ => ⟨_, by
    change (K.I i).a _ (ExtSimplex.map f.param x.2) ≤
        (rotationMatrix (diagonalRotation f.sign) *ᵥ x.1) i ∧
      (rotationMatrix (diagonalRotation f.sign) *ᵥ x.1) i ≤ (K.I i).b _ (ExtSimplex.map f.param x.2)
    rw [diagonalRotation_mulVec]
    exact f.mem i j x.2 _ hj⟩

end SignedOperator

/-- A cell as an object of the category of cells and signed operators. -/
def SignedCell : Type :=
  Cell

namespace SignedCell

/-- The cell of an object of the category `SignedCell`. -/
abbrev cell (J : SignedCell) : Cell := J

instance category : SmallCategory SignedCell where
  Hom J K := SignedOperator J.cell K.cell
  id J := .ofOperator (@CategoryStruct.id BoxCell _ J)
  comp f g := f.comp g
  id_comp f := SignedOperator.ext (mul_one f.sign) rfl (funext fun i =>
    congrArg (f.maps i).comp (signConj_id (f.sign.1 i)))
  comp_id f := SignedOperator.ext (one_mul f.sign) rfl rfl
  assoc f g h := SignedOperator.ext (mul_assoc h.sign g.sign f.sign).symm rfl (funext fun i => by
    change (h.maps i).comp (signConj (h.sign.1 i) ((g.maps i).comp (signConj (g.sign.1 i)
      (f.maps i)))) = ((h.maps i).comp (signConj (h.sign.1 i) (g.maps i))).comp
        (signConj (h.sign.1 i * g.sign.1 i) (f.maps i))
    rw [signConj_comp, signConj_mul]
    rfl)

/-- The operators of cells among the signed ones. -/
def ofBox : BoxCell ⥤ SignedCell where
  obj J := J
  map {J K} e := SignedOperator.ofOperator (J := J.cell) (K := K.cell) e
  map_comp _ _ := SignedOperator.ext (one_mul 1).symm rfl rfl

/-- The signed operators as pictures with constant frames. -/
def toPicture : SignedCell ⥤ PictureCell where
  obj J := PictureCell.mk J.cell
  map f := axialPicture (SignedOperator.isAxial f)
  map_id J := (axialPicture_congr (map_one diagonalRotation) rfl _
    (isAxial_operator (J := J.cell) (K := J.cell) (@CategoryStruct.id BoxCell _ J))).trans
      ((axialPicture_operator (J := J.cell) (K := J.cell) (@CategoryStruct.id BoxCell _ J)).trans
        (CellOperator.picture_id J))
  map_comp f g := (axialPicture_congr (map_mul diagonalRotation g.sign f.sign) rfl _
    ((SignedOperator.isAxial f).comp (SignedOperator.isAxial g))).trans
      (axialPicture_comp (SignedOperator.isAxial f) (SignedOperator.isAxial g)).symm

/-- The operators that are not turned are the inclusions. -/
theorem toPicture_map_ofBox_map {J K : BoxCell} (e : J ⟶ K) :
    toPicture.map (ofBox.map e) = BoxCell.toPicture.map e :=
  (axialPicture_congr (map_one diagonalRotation) rfl _
    (isAxial_operator (J := J.cell) (K := K.cell) e)).trans
      (axialPicture_operator (J := J.cell) (K := K.cell) e)

end SignedCell

/-! ### Reversed cells -/

/-- A family of intervals negated, in the reversed order. -/
def negIntervals {k l : ℕ} (I : IntSimplex k l) : IntSimplex k l where
  a j s := -I.b j.rev s
  b j s := -I.a j.rev s
  smooth_a j := by
    obtain ⟨G, hG, hs⟩ := I.smooth_b j.rev
    exact ⟨fun v => -G v, hG.neg, fun s => congrArg Neg.neg (hs s)⟩
  smooth_b j := by
    obtain ⟨G, hG, hs⟩ := I.smooth_a j.rev
    exact ⟨fun v => -G v, hG.neg, fun s => congrArg Neg.neg (hs s)⟩
  lt j s := neg_lt_neg (I.lt j.rev s)
  a_mono i j h s := neg_le_neg (I.b_mono _ _ (Fin.rev_le_rev.2 h) s)
  b_mono i j h s := neg_le_neg (I.a_mono _ _ (Fin.rev_le_rev.2 h) s)

variable (ε : diagonalSigns)

/-- The intervals of the reversed cell. -/
def flipIntervals (J : Cell) (i : Fin 3) : IntSimplex (J.len i) J.dim :=
  if ε.1 i = 1 then J.I i else negIntervals (J.I i)

/-- The cell with the directions of the signs `-1` reversed. -/
def flipCell (J : Cell) : Cell :=
  ⟨J.dim, J.len, flipIntervals ε J, fun i j j' h s => by
    unfold flipIntervals
    split_ifs
    · exact J.separated i h s
    · exact neg_lt_neg (J.separated i (Fin.rev_lt_rev.2 h) s)⟩

/-- The intervals of the reversed cell are those of the cell multiplied by the signs. -/
theorem mem_flipIntervals (J : Cell) (i : Fin 3) (j : Fin (J.len i + 1)) (s : ExtSimplex J.dim)
    (x : ℝ) : x ∈ Set.Icc ((flipIntervals ε J i).a j s) ((flipIntervals ε J i).b j s) ↔
      signValue (ε.1 i) * x ∈ Set.Icc ((J.I i).a (signRev (ε.1 i) j) s)
        ((J.I i).b (signRev (ε.1 i) j) s) := by
  unfold flipIntervals
  rcases Int.units_eq_one_or (ε.1 i) with h | h <;> rw [h]
  · rw [if_pos rfl, signValue_one, one_mul, signRev_one]
  · rw [if_neg (by decide), signValue_neg_one, neg_one_mul, signRev_neg_one]
    exact and_comm.trans (and_congr le_neg neg_le)

/-- An operator of cells with directions reversed. -/
def flipOperator {J K : Cell} (e : CellOperator J K) :
    CellOperator (flipCell ε J) (flipCell ε K) :=
  ⟨(e.1.1, fun i => signConj (ε.1 i) (e.1.2 i)), fun i j s => by
    have h (x : ℝ) (hx : x ∈ Set.Icc ((flipIntervals ε J i).a j s) ((flipIntervals ε J i).b j s)) :
        x ∈ Set.Icc ((flipIntervals ε K i).a (signConj (ε.1 i) (e.1.2 i) j)
          (ExtSimplex.map e.1.1 s)) ((flipIntervals ε K i).b (signConj (ε.1 i) (e.1.2 i) j)
          (ExtSimplex.map e.1.1 s)) := by
      have hx' := (mem_flipIntervals ε J i j s x).1 hx
      refine (mem_flipIntervals ε K i _ _ x).2 ((congrArg (fun q => signValue (ε.1 i) * x ∈
        Set.Icc ((K.I i).a q (ExtSimplex.map e.1.1 s)) ((K.I i).b q (ExtSimplex.map e.1.1 s)))
          (signRev_signConj (ε.1 i) (e.1.2 i) j)).mpr ?_)
      exact ⟨(e.2 i _ s).1.trans hx'.1, hx'.2.trans (e.2 i _ s).2⟩
    exact ⟨(h _ ⟨le_rfl, ((flipIntervals ε J i).lt j s).le⟩).1,
      (h _ ⟨((flipIntervals ε J i).lt j s).le, le_rfl⟩).2⟩⟩

/-- Reversing directions, on cells and their operators. -/
def flip : BoxCell ⥤ BoxCell where
  obj J := flipCell ε J.cell
  map {J K} e := flipOperator ε (J := J.cell) (K := K.cell) e
  map_id _ := Subtype.ext (Prod.ext rfl (funext fun i => signConj_id (ε.1 i)))
  map_comp e e' := Subtype.ext (Prod.ext rfl (funext fun i =>
    signConj_comp (ε.1 i) (e'.1.2 i) (e.1.2 i)))

/-- The operator of parameters that does nothing. -/
theorem map_orderHom_id {l : ℕ} (s : ExtSimplex l) :
    ExtSimplex.map (OrderHom.id : Fin (l + 1) →o Fin (l + 1)) s = s :=
  ExtSimplex.map_id s

/-- The rotation from the reversed cell to the cell. -/
def fromFlip (J : Cell) : SignedOperator (flipCell ε J) J where
  sign := ε
  param := (OrderHom.id : Fin (J.dim + 1) →o Fin (J.dim + 1))
  maps i := (OrderHom.id : Fin (J.len i + 1) →o Fin (J.len i + 1))
  mem i j s x hx := (map_orderHom_id s).symm ▸ (mem_flipIntervals ε J i j s x).1 hx

/-- The rotation from the cell to the reversed cell. -/
def toFlip (J : Cell) : SignedOperator J (flipCell ε J) where
  sign := ε
  param := (OrderHom.id : Fin (J.dim + 1) →o Fin (J.dim + 1))
  maps i := (OrderHom.id : Fin (J.len i + 1) →o Fin (J.len i + 1))
  mem i j s x hx := (map_orderHom_id s).symm ▸
    (mem_flipIntervals ε J i (signRev (ε.1 i) j) s _).2 (by
    rwa [← mul_assoc, ← signValue_mul, ← signRev_mul, Int.units_mul_self, signValue_one, one_mul,
      signRev_one])

/-- Diagonal rotations are their own inverses. -/
theorem sign_mul_self : ε * ε = 1 :=
  Subtype.ext (funext fun i => Int.units_mul_self (ε.1 i))

/-- The rotation carries the reversed cells to the cells, naturally in their operators. -/
def flipIso : flip ε ⋙ SignedCell.ofBox ≅ SignedCell.ofBox :=
  NatIso.ofComponents (fun J =>
    { hom := fromFlip ε J.cell
      inv := toFlip ε J.cell
      hom_inv_id := SignedOperator.ext (sign_mul_self ε) rfl (funext fun _ => signConj_id _)
      inv_hom_id := SignedOperator.ext (sign_mul_self ε) rfl (funext fun _ => signConj_id _) })
    fun {J K} e => SignedOperator.ext ((mul_one ε).trans (one_mul ε).symm) rfl (funext fun i => by
      change signConj (ε.1 i) (signConj (ε.1 i) (e.1.2 i)) = e.1.2 i
      rw [← signConj_mul, Int.units_mul_self, signConj_one])

/-- **A diagonal rotation reverses directions.**  In the category of pictures the cells are
naturally isomorphic to those with the directions of the signs `-1` reversed. -/
def flipPictureIso : flip ε ⋙ BoxCell.toPicture ≅ BoxCell.toPicture :=
  NatIso.ofComponents (fun J => SignedCell.toPicture.mapIso ((flipIso ε).app J)) fun {J K} e => by
    rw [Functor.comp_map]
    iterate 2 rw [← SignedCell.toPicture_map_ofBox_map]
    exact (SignedCell.toPicture.map_comp _ _).symm.trans
      ((congrArg SignedCell.toPicture.map ((flipIso ε).hom.naturality e)).trans
        (SignedCell.toPicture.map_comp _ _))

end FurtherTheory.RibbonTurns

end
