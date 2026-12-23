import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.BlockProjectors
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.Pieces

/-!
# Schur complements

Let `p` be an idempotent of a ring, and let the corner `p * g * p` of `g` be invertible. Then the
entries of `g` between the parts of `p` can be eliminated by row and column operations.

## Main definitions

* `WebsterWilliamson.corner p g`: the corner, with the identity outside.
* `WebsterWilliamson.eliminateBlock p g`: the elimination.
* `WebsterWilliamson.insertBlock p w m`: the element with a given elimination and given entries
  between the parts.

## Main results

* `WebsterWilliamson.insertBlock_eliminateBlock`, `WebsterWilliamson.eliminateBlock_insertBlock`:
  the two are inverse to each other.
* `WebsterWilliamson.eliminateBlock_mul_mul`: the elimination is equivariant.
-/

open Matrix
open scoped Ring

noncomputable section

namespace WebsterWilliamson

section Ring

variable {R : Type*} [Ring R]

/-- The corner of `g` for the idempotent `p`, with the identity outside. -/
def corner (p g : R) : R := p * g * p + (1 - p)

/-- The elimination of the entries between the parts of an idempotent: the Schur complement. -/
def eliminateBlock (p g : R) : R :=
  p * g * p + (1 - p) * (g - g * p * (corner p g)⁻¹ʳ * p * g) * (1 - p)

/-- The element with a given elimination `w` and given entries between the parts of an
idempotent. -/
def insertBlock (p w m : R) : R := (1 + (1 - p) * m * p) * w * (1 + p * m * (1 - p))

variable {p g w m : R}

theorem map_corner {S : Type*} [Ring S] (f : R →+* S) (p g : R) :
    f (corner p g) = corner (f p) (f g) := by
  simp only [corner, map_add, map_sub, map_mul, map_one]

theorem map_eliminateBlock {S : Type*} [Ring S] (f : R →+* S) (h : IsUnit (corner p g)) :
    f (eliminateBlock p g) = eliminateBlock (f p) (f g) := by
  obtain ⟨c, hc⟩ := h
  have h' : corner (f p) (f g) = (Units.map f.toMonoidHom c : Sˣ) :=
    (map_corner f p g).symm.trans (congrArg f hc.symm)
  rw [eliminateBlock, eliminateBlock, h', ← hc, Ring.inverse_unit, Ring.inverse_unit, ← map_inv]
  simp only [map_add, map_sub, map_mul, map_one]
  rfl

theorem map_insertBlock {S : Type*} [Ring S] (f : R →+* S) (p w m : R) :
    f (insertBlock p w m) = insertBlock (f p) (f w) (f m) := by
  simp only [insertBlock, map_add, map_sub, map_mul, map_one]

theorem commute_inverse_corner {q : R} (h : Commute q p) (h' : Commute q g) :
    Commute q (corner p g)⁻¹ʳ := by
  by_cases hu : IsUnit (corner p g)
  · obtain ⟨c, hc⟩ := hu
    rw [← hc, Ring.inverse_unit]
    refine Commute.units_inv_right ?_
    rw [hc]
    exact ((h.mul_right h').mul_right h).add_right ((Commute.one_right q).sub_right h)
  · rw [Ring.inverse_non_unit _ hu]
    exact .zero_right q

theorem commute_eliminateBlock {q : R} (h : Commute q p) (h' : Commute q g) :
    Commute q (eliminateBlock p g) ∧
      Commute q (g * p * (corner p g)⁻¹ʳ * p + p * (corner p g)⁻¹ʳ * p * g) := by
  have h₁ := (Commute.one_right q).sub_right h
  have h₂ := commute_inverse_corner h h'
  have h₃ := ((h'.mul_right h).mul_right h₂).mul_right h
  exact ⟨((h.mul_right h').mul_right h).add_right
    ((h₁.mul_right (h'.sub_right (h₃.mul_right h'))).mul_right h₁),
      h₃.add_right (((h.mul_right h₂).mul_right h).mul_right h')⟩

theorem commute_insertBlock {q : R} (h : Commute q p) (hw : Commute q w) (hm : Commute q m) :
    Commute q (insertBlock p w m) := by
  have h₁ := Commute.one_right q
  have h₂ := h₁.sub_right h
  exact ((h₁.add_right ((h₂.mul_right hm).mul_right h)).mul_right hw).mul_right
    (h₁.add_right ((h.mul_right hm).mul_right h₂))

variable (hp : p * p = p)

include hp

theorem insertBlock_eliminateBlock (h : IsUnit (corner p g)) : insertBlock p (eliminateBlock p g)
    (g * p * (corner p g)⁻¹ʳ * p + p * (corner p g)⁻¹ʳ * p * g) = g := by
  have h₁ := Ring.mul_inverse_cancel _ h
  have h₂ := Ring.inverse_mul_cancel _ h
  rw [eliminateBlock, insertBlock]
  generalize (corner p g)⁻¹ʳ = u at h₁ h₂ ⊢
  have h₃ : p * (g * (p * u)) = p := by
    have := congrArg (p * ·) h₁
    simp only [corner, add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, mul_assoc] at this
    rw [← mul_assoc p p, hp, ← mul_assoc p p, hp, sub_self, add_zero] at this
    exact this
  have h₄ : u * (p * (g * p)) = p := by
    have := congrArg (· * p) h₂
    simp only [corner, add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, mul_assoc, hp,
      sub_self, add_zero] at this
    exact this
  have hp' (a : R) : p * (p * a) = p * a := by rw [← mul_assoc, hp]
  have h₃' (a : R) : p * (g * (p * (u * a))) = p * a := by
    rw [← mul_assoc p u, ← mul_assoc g, ← mul_assoc p, h₃]
  simp only [add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, mul_assoc, hp, hp', h₃', h₄]
  abel

/-- The elimination is the only block diagonal factor. -/
theorem eliminateBlock_insertBlock (hw : IsUnit w) (hwp : Commute p w) (m : R) :
    IsUnit (corner p (insertBlock p w m)) ∧ eliminateBlock p (insertBlock p w m) = w := by
  obtain ⟨w, rfl⟩ := hw
  have hp' (a : R) : p * (p * a) = p * a := by rw [← mul_assoc, hp]
  have hwp' : w * p = p * w := hwp.eq.symm
  have hv : w⁻¹.1 * p = p * w⁻¹.1 := hwp.units_inv_right.eq.symm
  have h₅ (a : R) : w * (p * a) = p * (w * a) := by rw [← mul_assoc, hwp', mul_assoc]
  have h₆ (a : R) : w⁻¹.1 * (p * a) = p * (w⁻¹.1 * a) := by rw [← mul_assoc, hv, mul_assoc]
  have h : corner p (insertBlock p w m) = p * w + (1 - p) := by
    rw [corner, insertBlock]
    simp only [add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, mul_assoc, hp, hp', hwp', h₅]
    abel
  have h₇ : (p * w + (1 - p)) * (p * w⁻¹.1 + (1 - p)) = 1 := by
    simp only [add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, mul_assoc, hp, hp', h₅, hwp',
      w.mul_inv]
    abel
  have h₈ : (p * w⁻¹.1 + (1 - p)) * (p * w + (1 - p)) = 1 := by
    simp only [add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, mul_assoc, hp, hp', h₆, hv,
      w.inv_mul]
    abel
  let c : Rˣ := ⟨_, _, h₇, h₈⟩
  have hc : (corner p (insertBlock p w m))⁻¹ʳ = p * w⁻¹.1 + (1 - p) := by
    rw [h]
    exact Ring.inverse_unit c
  refine ⟨h ▸ c.isUnit, ?_⟩
  rw [eliminateBlock, hc, insertBlock]
  simp only [add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, mul_assoc, hp, hp', h₅, hwp',
    h₆, hv, Units.mul_inv_cancel_left, Units.inv_mul_cancel_left]
  abel

/-- The corner is multiplicative for factors that commute with the idempotent. -/
theorem corner_mul_mul {a b : R} (ha : Commute p a) (hb : Commute p b) (g : R) :
    corner p (a * g * b) = corner p a * corner p g * corner p b := by
  have hp' (c : R) : p * (p * c) = p * c := by rw [← mul_assoc, hp]
  have ha' (c : R) : a * (p * c) = p * (a * c) := by rw [← mul_assoc, ← ha.eq, mul_assoc]
  have hb' : b * p = p * b := hb.eq.symm
  simp only [corner, add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, mul_assoc, hp, hp', ha',
    hb']
  abel

theorem isUnit_corner {a : Rˣ} (ha : Commute p a) : IsUnit (corner p (a : R)) := by
  have h (a : Rˣ) (ha : Commute p a) : corner p (a : R) * corner p (a⁻¹ : Rˣ) = 1 := by
    have := corner_mul_mul hp ha ha.units_inv_right 1
    rwa [mul_one, a.mul_inv, corner, mul_one, hp, add_sub_cancel, mul_one, eq_comm] at this
  exact ⟨⟨_, _, h a ha, by simpa using h a⁻¹ ha.units_inv_right⟩, rfl⟩

theorem commute_eliminateBlock_self : Commute p (eliminateBlock p g) := by
  have h (c : R) : p * ((1 - p) * c) = 0 := by
    rw [← mul_assoc, mul_sub, mul_one, hp, sub_self, zero_mul]
  have h' : (1 - p) * p = 0 := by rw [sub_mul, one_mul, hp, sub_self]
  rw [commute_iff_eq, eliminateBlock]
  simp only [mul_add, add_mul, mul_assoc, h, h', hp, mul_zero, add_zero]
  rw [← mul_assoc p p, hp]

theorem isUnit_insertBlock_iff : IsUnit (insertBlock p w m) ↔ IsUnit w := by
  have h₁ : (1 - p) * p = 0 := by rw [sub_mul, one_mul, hp, sub_self]
  have h₂ : p * (1 - p) = 0 := by rw [mul_sub, mul_one, hp, sub_self]
  obtain ⟨a, ha⟩ : IsUnit (1 + (1 - p) * m * p) := IsNilpotent.isUnit_one_add ⟨2, by
    rw [pow_two, ← mul_assoc, ← mul_assoc, mul_assoc _ p, h₂, mul_zero, zero_mul, zero_mul]⟩
  obtain ⟨b, hb⟩ : IsUnit (1 + p * m * (1 - p)) := IsNilpotent.isUnit_one_add ⟨2, by
    rw [pow_two, ← mul_assoc, ← mul_assoc, mul_assoc _ (1 - p), h₁, mul_zero, zero_mul, zero_mul]⟩
  rw [insertBlock, ← ha, ← hb, Units.isUnit_mul_units, Units.isUnit_units_mul]

theorem isUnit_eliminateBlock (h : IsUnit (corner p g)) (hg : IsUnit g) :
    IsUnit (eliminateBlock p g) := by
  rwa [← insertBlock_eliminateBlock hp h, isUnit_insertBlock_iff hp] at hg

/-- The elimination is equivariant. -/
theorem eliminateBlock_mul_mul {a b : Rˣ} (ha : Commute p a) (hb : Commute p b)
    (h : IsUnit (corner p g)) (hg : IsUnit g) :
    eliminateBlock p (a * g * b) = a * eliminateBlock p g * b := by
  have hw := (a.isUnit.mul (isUnit_eliminateBlock hp h hg)).mul b.isUnit
  have hwp := (ha.mul_right (commute_eliminateBlock_self hp (g := g))).mul_right hb
  have key := insertBlock_eliminateBlock hp h
  generalize g * p * (corner p g)⁻¹ʳ * p + p * (corner p g)⁻¹ʳ * p * g = m at key
  have hp' (a : R) : p * (p * a) = p * a := by rw [← mul_assoc, hp]
  have ha₁ (c : R) : a * (p * c) = p * (a * c) := by rw [← mul_assoc, ← ha.eq, mul_assoc]
  have ha₂ (c : R) : a⁻¹.1 * (p * c) = p * (a⁻¹.1 * c) := by
    rw [← mul_assoc, ← ha.units_inv_right.eq, mul_assoc]
  have hb₁ (c : R) : b * (p * c) = p * (b * c) := by rw [← mul_assoc, ← hb.eq, mul_assoc]
  have hb₂ : b * p = p * b := hb.eq.symm
  have h' := (eliminateBlock_insertBlock hp hw hwp
    ((1 - p) * (a * m * a⁻¹.1) * p + p * (b⁻¹.1 * m * b) * (1 - p))).2
  rw [← h']
  congr 1
  conv_lhs => rw [← key]
  generalize eliminateBlock p g = w
  simp only [insertBlock, add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, mul_assoc, hp, hp',
    ha₁, ha₂, hb₁, hb₂, Units.mul_inv_cancel_left, Units.inv_mul_cancel_left]
  abel

theorem mul_insertBlock_mul (hwp : Commute p w) (m : R) :
    (1 - p) * insertBlock p w m * p = (1 - p) * m * p * w ∧
      p * insertBlock p w m * (1 - p) = w * (p * m * (1 - p)) := by
  have hp' (a : R) : p * (p * a) = p * a := by rw [← mul_assoc, hp]
  have hw : w * p = p * w := hwp.eq.symm
  have hw' (a : R) : w * (p * a) = p * (w * a) := by rw [← mul_assoc, hw, mul_assoc]
  constructor <;>
  · simp only [insertBlock, add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, mul_assoc, hp,
      hp', hw, hw']
    abel

theorem insertBlock_inj {m' : R} (hw : IsUnit w) (hwp : Commute p w) :
    insertBlock p w m = insertBlock p w m' ↔
      (1 - p) * m * p = (1 - p) * m' * p ∧ p * m * (1 - p) = p * m' * (1 - p) := by
  refine ⟨fun h ↦ ⟨hw.mul_right_cancel ?_, hw.mul_left_cancel ?_⟩, fun h ↦ ?_⟩
  · rw [← (mul_insertBlock_mul hp hwp m).1, h, (mul_insertBlock_mul hp hwp m').1]
  · rw [← (mul_insertBlock_mul hp hwp m).2, h, (mul_insertBlock_mul hp hwp m').2]
  · rw [insertBlock, h.1, h.2, insertBlock]

end Ring

section Matrices

variable {N : ℕ} {D : Set (Fin N)} {A : Type*} [CommRing A] {M : Matrix (Fin N) (Fin N) A}

theorem one_sub_coordinateProjector :
    1 - coordinateProjector D A = coordinateProjector Dᶜ A := by
  rw [coordinateProjector, ← diagonal_one, diagonal_sub, coordinateProjector, Set.indicator_compl]
  rfl

theorem coordinateProjector_mul_mul_apply (D D' : Set (Fin N)) (i j : Fin N) :
    (coordinateProjector D A * M * coordinateProjector D' A) i j =
      D.indicator 1 i * M i j * D'.indicator 1 j := by
  rw [coordinateProjector, coordinateProjector, mul_diagonal, diagonal_mul]

theorem commute_coordinateProjector_iff :
    Commute (coordinateProjector D A) M ↔ ∀ i j, ¬ (i ∈ D ↔ j ∈ D) → M i j = 0 := by
  rw [commute_iff_eq, ← Matrix.ext_iff]
  refine forall₂_congr fun i j ↦ ?_
  rw [coordinateProjector, mul_diagonal, diagonal_mul]
  by_cases hi : i ∈ D <;> by_cases hj : j ∈ D <;> simp [hi, hj, eq_comm (a := (0 : A))]

end Matrices

section Blocks

variable {N : ℕ} {b : Fin N → Fin N} {D : Set (Fin N)} {A : Type*} [CommRing A]
  {w m m' : Matrix (Fin N) (Fin N) A}

theorem coordinateProjector_mul_self : coordinateProjector D A * coordinateProjector D A =
    coordinateProjector D A := by
  rw [coordinateProjector_mul, Set.inter_self]

theorem forall_apply_eq_zero_iff {M : Matrix (Fin N) (Fin N) A} :
    (∀ i j, b i ≠ b j → M i j = 0) ↔ ∀ c, Commute (coordinateProjector (b ⁻¹' {c}) A) M :=
  ⟨fun h c ↦ (commute_coordinateProjector h c).symm, fun h i j hij ↦
    commute_coordinateProjector_iff.1 (h (b i)) i j fun h' ↦ hij (h'.1 rfl).symm⟩

theorem commute_coordinateProjector_self (D D' : Set (Fin N)) :
    Commute (coordinateProjector D A) (coordinateProjector D' A) := by
  rw [commute_iff_eq, coordinateProjector_mul, coordinateProjector_mul, Set.inter_comm]

theorem mem_blockSubgroup_refinedBlocks_iff {g : GL (Fin N) A} :
    g ∈ blockSubgroup (refinedBlocks b D) A ↔
      g ∈ blockSubgroup b A ∧ Commute (coordinateProjector D A) g.1 := by
  rw [commute_coordinateProjector_iff]
  refine ⟨fun h ↦ ⟨fun i j hij ↦ h i j ?_, fun i j hij ↦ h i j ?_⟩, fun h i j hij ↦ ?_⟩
  · exact fun h' ↦ hij ((refinedBlocks_eq_iff _ _).1 h').1
  · exact fun h' ↦ hij ((refinedBlocks_eq_iff _ _).1 h').2
  · by_contra h'
    exact hij ((refinedBlocks_eq_iff _ _).2 ⟨not_not.1 fun hb ↦ h' (h.1 i j hb),
      not_not.1 fun hD ↦ h' (h.2 i j hD)⟩)

theorem insertBlock_coordinateProjector_inj (hw : IsUnit w)
    (hwp : Commute (coordinateProjector D A) w) :
    insertBlock (coordinateProjector D A) w m = insertBlock (coordinateProjector D A) w m' ↔
      ∀ i j, ¬ (i ∈ D ↔ j ∈ D) → m i j = m' i j := by
  rw [insertBlock_inj coordinateProjector_mul_self hw hwp, one_sub_coordinateProjector]
  simp only [← Matrix.ext_iff, coordinateProjector_mul_mul_apply]
  refine ⟨fun h i j hij ↦ ?_, fun h ↦ ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩⟩
  · by_cases hi : i ∈ D <;> by_cases hj : j ∈ D
    · exact (hij ⟨fun _ ↦ hj, fun _ ↦ hi⟩).elim
    · simpa [hi, hj] using h.2 i j
    · simpa [hi, hj] using h.1 i j
    · exact (hij ⟨fun h ↦ (hi h).elim, fun h ↦ (hj h).elim⟩).elim
  all_goals by_cases hi : i ∈ D <;> by_cases hj : j ∈ D <;> simp [hi, hj]
  · exact h i j (by simp [hi, hj])
  · exact h i j (by simp [hi, hj])

theorem insertBlock_map {B : Type*} [CommRing B] (f : A →+* B) :
    (insertBlock (coordinateProjector D A) w m).map f =
      insertBlock (coordinateProjector D B) (w.map f) (m.map f) := by
  rw [← map_coordinateProjector D f]
  exact map_insertBlock (f.mapMatrix (m := Fin N)) _ w m

/-- The entries of a row in the columns of `D` generate the same ideal before and after an
insertion. -/
theorem insertBlock_apply_mem_iff (hw : IsUnit w) (hwp : Commute (coordinateProjector D A) w)
    (I : Ideal A) {i : Fin N} (hi : i ∉ D) :
    (∀ j ∈ D, insertBlock (coordinateProjector D A) w m i j ∈ I) ↔ ∀ j ∈ D, m i j ∈ I := by
  have h₁ (M : Matrix (Fin N) (Fin N) A) : (∀ j ∈ D, M i j ∈ I) ↔
      ∀ j, ((1 - coordinateProjector D A) * M * coordinateProjector D A) i j ∈ I := by
    rw [one_sub_coordinateProjector]
    refine forall_congr' fun j ↦ ?_
    rw [coordinateProjector_mul_mul_apply]
    by_cases hj : j ∈ D <;> simp [hi, hj]
  have h₂ (M w : Matrix (Fin N) (Fin N) A) (hM : ∀ j, M i j ∈ I) (j : Fin N) : (M * w) i j ∈ I :=
    mul_apply (M := M) ▸ Ideal.sum_mem _ fun l _ ↦ I.mul_mem_right _ (hM l)
  rw [h₁, h₁, (mul_insertBlock_mul coordinateProjector_mul_self hwp m).1]
  obtain ⟨w, rfl⟩ := hw
  refine ⟨fun h ↦ ?_, h₂ _ _⟩
  simpa using h₂ _ w⁻¹.1 h

end Blocks

end WebsterWilliamson
