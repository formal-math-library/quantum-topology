/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Frames

/-!
# Frames of a flat bundle over the circle of four points

The circle of four points has two closed points and two open points, each closed point lying
in the closure of each open point; it has the weak homotopy type of the circle.  A unitary
operator `g` of a Hilbert space `H` gives a bundle of algebras of compact operators over it:
the product bundle over the complement of each closed point, glued over the open points by
the identity and by the conjugation with `g`.  Its frames are the pairs of a point and a frame
of the algebra of compact operators; a set of them is open when, with a frame over a closed
point, it contains the frames over the two open points that continue it.
-/

noncomputable section

open Topology

namespace KTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The circle of four points: two closed points and two open points, each closed point lying
in the closure of each open point. -/
structure FourPointCircle where
  /-- Whether the point is one of the two open points. -/
  isOpenPoint : Bool
  /-- Which of the two open points, or of the two closed points, it is. -/
  index : Bool

namespace FourPointCircle

instance : TopologicalSpace FourPointCircle where
  IsOpen s := ∀ i j, (⟨false, i⟩ : FourPointCircle) ∈ s → (⟨true, j⟩ : FourPointCircle) ∈ s
  isOpen_univ := fun _ _ _ => Set.mem_univ _
  isOpen_inter := fun _ _ hs ht i j h => ⟨hs i j h.1, ht i j h.2⟩
  isOpen_sUnion := fun _ hS i j ⟨t, htS, ht⟩ => ⟨t, htS, hS t htS i j ht⟩

/-- A set of points is open when it contains the two open points, or no closed point. -/
theorem isOpen_iff (s : Set FourPointCircle) :
    IsOpen s ↔ ∀ i j, (⟨false, i⟩ : FourPointCircle) ∈ s → (⟨true, j⟩ : FourPointCircle) ∈ s :=
  Iff.rfl

/-- The trivial group acts trivially on the circle of four points. -/
instance : MulAction Unit FourPointCircle where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

instance : ContinuousSMul Unit FourPointCircle :=
  ⟨continuous_snd⟩

end FourPointCircle

/-- The frames of the flat bundle of algebras of compact operators over the circle of four
points whose holonomy is the conjugation with the unitary operator `g`: the pairs of a point
and of a frame of the algebra of compact operators. -/
structure FlatFrame (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (g : unitary (H →L[ℂ] H)) where
  /-- The point of the circle of four points. -/
  point : FourPointCircle
  /-- The frame, an automorphism `T ↦ w⁻¹ T w` of the algebra of operators. -/
  frame : Frame H

namespace FlatFrame

variable {g : unitary (H →L[ℂ] H)}

/-- The continuation of a frame over the closed point `i` to the open point `j`: it is
composed with the conjugation by `g` from the second closed point to the second open point,
and is unchanged otherwise. -/
def transport (g : unitary (H →L[ℂ] H)) : Bool → Bool → Frame H → Frame H
  | true, true, ψ => ψ.conj g
  | _, _, ψ => ψ

/-- The operator whose value under the continuation of a frame is the value of `T` under the
frame. -/
def twist (g : unitary (H →L[ℂ] H)) : Bool → Bool → (H →L[ℂ] H) → H →L[ℂ] H
  | true, true, T => g * T * star (g : H →L[ℂ] H)
  | _, _, T => T

/-- The continuation of a frame takes the twisted operator to the value of the frame. -/
theorem transport_apply_twist (g : unitary (H →L[ℂ] H)) (i j : Bool) (ψ : Frame H)
    (T : H →L[ℂ] H) : (transport g i j ψ).1 (twist g i j T) = ψ.1 T := by
  cases i <;> cases j <;> try rfl
  have h : star (g : H →L[ℂ] H) * g = 1 := Unitary.star_mul_self_of_mem g.2
  change ψ.1 (star (g : H →L[ℂ] H) * (g * T * star (g : H →L[ℂ] H)) * g) = ψ.1 T
  refine congrArg ψ.1 ?_
  calc star (g : H →L[ℂ] H) * (g * T * star (g : H →L[ℂ] H)) * g
      = star (g : H →L[ℂ] H) * g * T * (star (g : H →L[ℂ] H) * g) := by simp only [mul_assoc]
    _ = T := by rw [h, one_mul, mul_one]

/-- The continuation of frames commutes with the action of the unitary group. -/
theorem transport_act (g : unitary (H →L[ℂ] H)) (i j : Bool) (ψ : Frame H)
    (u : unitary (H →L[ℂ] H)) : transport g i j (ψ.act u) = (transport g i j ψ).act u := by
  cases i <;> cases j <;> rfl

instance : TopologicalSpace (FlatFrame H g) where
  IsOpen W := (∀ x, IsOpen {ψ : Frame H | (⟨x, ψ⟩ : FlatFrame H g) ∈ W}) ∧
    ∀ i j ψ, (⟨⟨false, i⟩, ψ⟩ : FlatFrame H g) ∈ W →
      (⟨⟨true, j⟩, transport g i j ψ⟩ : FlatFrame H g) ∈ W
  isOpen_univ := ⟨fun _ => isOpen_univ, fun _ _ _ _ => Set.mem_univ _⟩
  isOpen_inter := fun _ _ hs ht => ⟨fun x => (hs.1 x).inter (ht.1 x),
    fun i j ψ h => ⟨hs.2 i j ψ h.1, ht.2 i j ψ h.2⟩⟩
  isOpen_sUnion := fun S hS => ⟨fun x => isOpen_iff_forall_mem_open.2 fun ψ ⟨t, htS, ht⟩ =>
      ⟨{ψ | (⟨x, ψ⟩ : FlatFrame H g) ∈ t}, fun _ h => ⟨t, htS, h⟩, (hS t htS).1 x, ht⟩,
    fun i j ψ ⟨t, htS, ht⟩ => ⟨t, htS, (hS t htS).2 i j ψ ht⟩⟩

/-- A set of frames is open when it meets each fibre in an open set and, with a frame over a
closed point, contains the frames over the two open points that continue it. -/
theorem isOpen_iff (W : Set (FlatFrame H g)) :
    IsOpen W ↔ (∀ x, IsOpen {ψ : Frame H | (⟨x, ψ⟩ : FlatFrame H g) ∈ W}) ∧ ∀ i j ψ, (⟨⟨false, i⟩, ψ⟩ : FlatFrame H g) ∈ W →
      (⟨⟨true, j⟩, transport g i j ψ⟩ : FlatFrame H g) ∈ W :=
  Iff.rfl

/-- The trivial group acts trivially on the frames. -/
instance : MulAction Unit (FlatFrame H g) where
  smul _ p := p
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- The right action of a unitary operator `u` on the frames: `ψ ↦ (T ↦ u⁻¹ ψ(T) u)`. -/
def act (p : FlatFrame H g) (u : unitary (H →L[ℂ] H)) : FlatFrame H g :=
  ⟨p.point, p.frame.act u⟩

/-- The projection of the frames to the circle of four points is continuous. -/
theorem continuous_point : Continuous (point : FlatFrame H g → FourPointCircle) :=
  continuous_def.2 fun s hs =>
    ⟨fun x => show IsOpen {_ψ : Frame H | x ∈ s} from isOpen_const, fun i j _ h => hs i j h⟩

/-- A continuous function on the frames with operators as values takes the same value at a
frame over a closed point and at the frames that continue it. -/
theorem apply_transport_eq {c : FlatFrame H g → H →L[ℂ] H} (hc : Continuous c) (i j : Bool)
    (ψ : Frame H) : c ⟨⟨true, j⟩, transport g i j ψ⟩ = c ⟨⟨false, i⟩, ψ⟩ := by
  by_contra hne
  have hopen : IsOpen (c ⁻¹' {c ⟨⟨true, j⟩, transport g i j ψ⟩}ᶜ) :=
    isOpen_compl_singleton.preimage hc
  exact hopen.2 i j ψ (fun h => hne h.symm) rfl

/-- A continuous function on the frames with operators as values takes the same value at a
frame over the second open point and at its composition with the conjugation by `g`: going
once around the circle composes the frames with the conjugation by `g`. -/
theorem apply_conj_eq {c : FlatFrame H g → H →L[ℂ] H} (hc : Continuous c) (ψ : Frame H) :
    c ⟨⟨true, true⟩, ψ.conj g⟩ = c ⟨⟨true, true⟩, ψ⟩ := by
  have h1 : c ⟨⟨true, true⟩, ψ.conj g⟩ = c ⟨⟨false, true⟩, ψ⟩ := apply_transport_eq hc true true ψ
  have h2 : c ⟨⟨true, false⟩, ψ⟩ = c ⟨⟨false, true⟩, ψ⟩ := apply_transport_eq hc true false ψ
  have h3 : c ⟨⟨true, false⟩, ψ⟩ = c ⟨⟨false, false⟩, ψ⟩ := apply_transport_eq hc false false ψ
  have h4 : c ⟨⟨true, true⟩, ψ⟩ = c ⟨⟨false, false⟩, ψ⟩ := apply_transport_eq hc false true ψ
  rw [h1, ← h2, h3, ← h4]

/-- The complement of a closed point of the circle of four points: the two open points and
the closed point `i`. -/
def chart (i : Bool) : Set FourPointCircle :=
  {y | y.isOpenPoint = true ∨ y.index = i}

/-- The complement of a closed point is open. -/
theorem isOpen_chart (i : Bool) : IsOpen (chart i) :=
  fun _ _ _ => Or.inl rfl

/-- Reading a frame over the complement of the closed point `i` in the fibre over that point:
frames over the open points are continued back. -/
def untransport (g : unitary (H →L[ℂ] H)) : Bool → Bool → Frame H → Frame H
  | true, true, ψ => ψ.conj (star g)
  | _, _, ψ => ψ

/-- Continuing back inverts the continuation. -/
theorem untransport_transport (g : unitary (H →L[ℂ] H)) (i j : Bool) (ψ : Frame H) :
    untransport g i j (transport g i j ψ) = ψ ∧ transport g i j (untransport g i j ψ) = ψ := by
  cases i <;> cases j <;> try exact ⟨rfl, rfl⟩
  have h₁ : star (g : H →L[ℂ] H) * g = 1 := Unitary.star_mul_self_of_mem g.2
  have h₂ : (g : H →L[ℂ] H) * star (g : H →L[ℂ] H) = 1 := Unitary.mul_star_self_of_mem g.2
  constructor <;> refine Subtype.ext (funext fun T => congrArg ψ.1 ?_)
  · simp only [Unitary.coe_star, star_star]
    calc star (g : H →L[ℂ] H) * (g * T * star (g : H →L[ℂ] H)) * g
        = star (g : H →L[ℂ] H) * g * T * (star (g : H →L[ℂ] H) * g) := by simp only [mul_assoc]
      _ = T := by rw [h₁, one_mul, mul_one]
  · simp only [Unitary.coe_star, star_star]
    calc (g : H →L[ℂ] H) * (star (g : H →L[ℂ] H) * T * g) * star (g : H →L[ℂ] H)
        = g * star (g : H →L[ℂ] H) * T * (g * star (g : H →L[ℂ] H)) := by simp only [mul_assoc]
      _ = T := by rw [h₂, one_mul, mul_one]

/-- The continuation of frames is continuous. -/
theorem continuous_transport (g : unitary (H →L[ℂ] H)) (i j : Bool) :
    Continuous (transport g i j) := by
  cases i <;> cases j <;> first | exact continuous_id | exact Frame.continuous_conj g

/-- Continuing back is continuous. -/
theorem continuous_untransport (g : unitary (H →L[ℂ] H)) (i j : Bool) :
    Continuous (untransport g i j) := by
  cases i <;> cases j <;> first | exact continuous_id | exact Frame.continuous_conj (star g)

/-- The coordinate of a frame in the product over the complement of the closed point `i`. -/
def coordinate (i : Bool) : FlatFrame H g → Frame H
  | ⟨⟨true, j⟩, ψ⟩ => untransport g i j ψ
  | ⟨⟨false, _⟩, ψ⟩ => ψ

/-- The frame with a given point and coordinate. -/
def ofCoordinate (g : unitary (H →L[ℂ] H)) (i : Bool) : FourPointCircle → Frame H → FlatFrame H g
  | ⟨true, j⟩, ψ => ⟨⟨true, j⟩, transport g i j ψ⟩
  | ⟨false, k⟩, ψ => ⟨⟨false, k⟩, ψ⟩

/-- The frame with a given point and coordinate lies over that point. -/
theorem point_ofCoordinate (i : Bool) (y : FourPointCircle) (ψ : Frame H) :
    (ofCoordinate g i y ψ).point = y := by
  obtain ⟨b, j⟩ := y
  cases b <;> rfl

/-- The coordinate commutes with the action of the unitary group. -/
theorem coordinate_act (i : Bool) (p : FlatFrame H g) (u : unitary (H →L[ℂ] H)) :
    coordinate i (p.act u) = (coordinate i p).act u := by
  obtain ⟨⟨b, j⟩, ψ⟩ := p
  cases b
  · rfl
  · cases i <;> cases j <;> rfl

/-- Over the complement of a closed point the frames are the product with the frames of one
fibre. -/
def trivialization (g : unitary (H →L[ℂ] H)) (i : Bool) :
    (point ⁻¹' chart i : Set (FlatFrame H g)) ≃ₜ chart i × Frame H where
  toFun p := (⟨p.1.point, p.2⟩, coordinate i p.1)
  invFun q := ⟨ofCoordinate g i q.1.1 q.2, by
    rw [Set.mem_preimage, point_ofCoordinate]
    exact q.1.2⟩
  left_inv := by
    rintro ⟨⟨⟨b, j⟩, ψ⟩, h⟩
    cases b
    · rfl
    · exact Subtype.ext (congrArg (FlatFrame.mk _) (untransport_transport g i j ψ).2)
  right_inv := by
    rintro ⟨⟨⟨b, j⟩, h⟩, ψ⟩
    cases b
    · rfl
    · exact Prod.ext rfl (untransport_transport g i j ψ).1
  continuous_toFun := by
    refine ((continuous_point.comp continuous_subtype_val).subtype_mk _).prodMk ?_
    have h : ContinuousOn (coordinate (g := g) i) (point ⁻¹' chart i) := by
      refine (continuousOn_open_iff ((isOpen_chart i).preimage continuous_point)).2 fun t ht =>
        ⟨fun x => ?_, fun k j ψ h => ?_⟩
      · by_cases hx : x ∈ chart i
        · obtain ⟨b, j⟩ := x
          cases b
          · simpa [hx, coordinate] using ht
          · convert ht.preimage (continuous_untransport g i j) using 1
            ext ψ
            simp [hx, coordinate]
        · convert isOpen_empty
          exact Set.eq_empty_of_forall_notMem fun ψ h => hx h.1
      · have hk : k = i := h.1.resolve_left Bool.false_ne_true
        subst hk
        refine ⟨Or.inl rfl, ?_⟩
        change untransport g k j (transport g k j ψ) ∈ t
        rw [(untransport_transport g k j ψ).1]
        exact h.2
    exact h.comp_continuous continuous_subtype_val fun p => p.2
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_def.2 fun W hW => ?_) _
    refine isOpen_iff_forall_mem_open.2 ?_
    rintro ⟨⟨⟨b, j⟩, hy⟩, ψ⟩ hψ
    cases b
    · have hj : j = i := hy.resolve_left Bool.false_ne_true
      subst hj
      refine ⟨Set.univ ×ˢ {φ : Frame H | (⟨⟨false, j⟩, φ⟩ : FlatFrame H g) ∈ W}, ?_,
        isOpen_univ.prod (hW.1 _), ⟨trivial, hψ⟩⟩
      rintro ⟨⟨⟨b, k⟩, hk⟩, φ⟩ ⟨-, hφ⟩
      cases b
      · obtain rfl : k = j := hk.resolve_left Bool.false_ne_true
        exact hφ
      · exact hW.2 j k φ hφ
    · refine ⟨{y : chart i | y.1 = (⟨true, j⟩ : FourPointCircle)} ×ˢ
        (transport g i j ⁻¹' {φ : Frame H | (⟨⟨true, j⟩, φ⟩ : FlatFrame H g) ∈ W}), ?_,
        ?_, ⟨(rfl : (⟨true, j⟩ : FourPointCircle) = ⟨true, j⟩), hψ⟩⟩
      · rintro ⟨⟨y, hk⟩, φ⟩ ⟨rfl, hφ⟩
        exact hφ
      · refine IsOpen.prod ?_ ((hW.1 _).preimage (continuous_transport g i j))
        exact IsOpen.preimage (t := ({⟨true, j⟩} : Set FourPointCircle)) continuous_subtype_val
          fun _ _ h => by simp at h

end FlatFrame

end KTheory

end
