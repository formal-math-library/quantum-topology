/-
A knot through three rooms: the closures with respect to three cutting surfaces.
-/
import Canon.Lemmas.Knot.SumPrinciple.Rooms

/-!
# The three-room lemma

A knot `k` runs through three rooms in cyclic order: a first room `A₁`, a second room `A₂`, both
inside the left side `W_X` of a first surface, and the right side `W_Y` of that surface.  Three
pairs of sides cut it: `(W_X, W_Y)`, `(A₁, B₁)` and `(A₂, B₂)`, each in its own parameter and
with its own closing circle.  Write `X`, `Y` for the closures of `k` with respect to the first
pair, `C₁`, `R₁` for those with respect to the second and `C₂`, `R₂` for those with respect to
the third.  If the three closing circles are sum circles for their pairs, then

* `R₁` is a connected sum of `C₂` and a knot `Z`, which is a connected sum of a thin loop and `Y`
  (`Knot.IsThreeRoomPosition.exists_isConnectedSum_right₁`);
* `X` is a connected sum of `C₁` and a knot `Z`, which is a connected sum of `C₂` and a thin
  loop (`Knot.IsThreeRoomPosition.exists_isConnectedSum_left`);
* `R₂` is a connected sum of `C₁` and a knot `Z`, which is a connected sum of a thin loop and `Y`
  (`Knot.IsThreeRoomPosition.exists_isConnectedSum_right₂`).

The thin loops are made of the three closing circles and of the part of `k` between the two
rooms only.  Hence they are the same for a second knot `k₀` in the same position that agrees
with `k` between the rooms; and if `k₀` is trivial, then all its closures are trivial, so the
thin loops are trivial knots.  This gives the three identities

`X = C₁ # C₂`, `R₁ = C₂ # Y`, `R₂ = C₁ # Y`

(`Knot.IsThreeRoomPosition.isConnectedSum_of_isotopic_unknot`).
-/

open scoped Manifold ContDiff Topology

namespace Knot

variable {WX WY A₁ B₁ A₂ B₂ : Set (EuclideanSpace ℝ (Fin 3))}

/-- *Three rooms*: the sides `W_X`, `W_Y` of a first surface, `A₁`, `B₁` of a second and `A₂`,
`B₂` of a third, such that the rooms `A₁` and `A₂` lie in `W_X`, each of them lies on the far
side of the surface of the other, and `W_Y` lies on the far side of both. -/
structure IsThreeRooms (WX WY A₁ B₁ A₂ B₂ : Set (EuclideanSpace ℝ (Fin 3))) : Prop where
  /-- The sides of the first surface are disjoint. -/
  disjoint : Disjoint WX WY
  /-- The sides of the second surface are disjoint. -/
  disjoint₁ : Disjoint A₁ B₁
  /-- The sides of the third surface are disjoint. -/
  disjoint₂ : Disjoint A₂ B₂
  /-- The first room lies in the left side. -/
  subset₁ : A₁ ⊆ WX
  /-- The second room lies in the left side. -/
  subset₂ : A₂ ⊆ WX
  /-- The first room lies outside the second. -/
  subset₁₂ : A₁ ⊆ B₂
  /-- The second room lies outside the first. -/
  subset₂₁ : A₂ ⊆ B₁
  /-- The right side lies outside the first room. -/
  right_subset₁ : WY ⊆ B₁
  /-- The right side lies outside the second room. -/
  right_subset₂ : WY ⊆ B₂

/-- A closed curve `k` *in position with respect to three rooms*: `k` is cut by `W_X`, `W_Y` with
closing circle `w`; in the parameter `φ₁` it is the curve `k₁`, cut by `A₁`, `B₁` with closing
circle `w₁`; `k₁` in the parameter `ψ` is the curve `k₂`, cut by `A₂`, `B₂` with closing circle
`w₂`; `k₂` in the parameter `χ` is `k` again; the crossing points of `k₁` lie in `B₂` and those
of `k₂` in `B₁`, and none of them lies in `W_Y`. -/
structure IsThreeRoomPosition (WX WY A₁ B₁ A₂ B₂ : Set (EuclideanSpace ℝ (Fin 3)))
    (φ₁ ψ χ : ℝ → ℝ) (k k₁ k₂ w w₁ w₂ : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop where
  /-- The curve is cut by the first pair of sides. -/
  cut : IsCutBy WX WY k w
  /-- In its second parameter the curve is cut by the sides of the first room. -/
  cut₁ : IsCutBy A₁ B₁ k₁ w₁
  /-- In its third parameter the curve is cut by the sides of the second room. -/
  cut₂ : IsCutBy A₂ B₂ k₂ w₂
  /-- The second parameter. -/
  eq₁ : ∀ t, k₁ t = k (φ₁ t)
  /-- The third parameter. -/
  eq₂ : ∀ t, k₂ t = k₁ (ψ t)
  /-- Back to the first parameter. -/
  eq₀ : ∀ t, k t = k₂ (χ t)
  /-- The crossing points of the first room lie outside the second room. -/
  mem₁ : ∀ t, Real.cos t = 0 → k₁ t ∈ B₂
  /-- The crossing points of the second room lie outside the first room. -/
  mem₂ : ∀ t, Real.cos t = 0 → k₂ t ∈ B₁
  /-- The crossing points of the first room are not on the right side. -/
  notMem₁ : ∀ t, Real.cos t = 0 → k₁ t ∉ WY
  /-- The crossing points of the second room are not on the right side. -/
  notMem₂ : ∀ t, Real.cos t = 0 → k₂ t ∉ WY

/-- The thin loop of the first room: the closing arc of the first room, the curve between the
rooms, the closing arc of the second room and the closing arc on the right side. -/
noncomputable def thinLoopRight₁ (ψ χ : ℝ → ℝ) (k₁ w w₁ w₂ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    ℝ → EuclideanSpace ℝ (Fin 3) :=
  leftClosure (fun t => rightClosure (fun s => rightClosure k₁ w₁ (ψ s)) w₂ (χ t)) w

/-- The thin loop of the left side: the same four arcs, read in the parameter of the second
room. -/
noncomputable def thinLoopLeft (φ₁ ψ : ℝ → ℝ) (k w w₁ w₂ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    ℝ → EuclideanSpace ℝ (Fin 3) :=
  rightClosure (fun t => rightClosure (fun s => leftClosure k w (φ₁ s)) w₁ (ψ t)) w₂

/-- The thin loop of the second room: the same four arcs, the second room closed first. -/
noncomputable def thinLoopRight₂ (φ₁ ψ χ : ℝ → ℝ) (k₂ w w₁ w₂ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    ℝ → EuclideanSpace ℝ (Fin 3) :=
  leftClosure (fun t => rightClosure (fun s => rightClosure k₂ w₂ (χ (φ₁ s))) w₁ (ψ (χ t))) w

variable {φ₁ ψ χ : ℝ → ℝ}
  {k k₁ k₂ c c₁ c₂ X Y C₁ R₁ C₂ R₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

namespace IsThreeRoomPosition

/-- **The outside of the first room.**  The right closure `R₁` of the first room is a connected
sum of the left closure `C₂` of the second room and a knot `Z`, and `Z` is a connected sum of the
thin loop and the right closure `Y` of the first surface. -/
theorem exists_isConnectedSum_right₁ (hr : IsThreeRooms WX WY A₁ B₁ A₂ B₂)
    (hp : IsThreeRoomPosition WX WY A₁ B₁ A₂ B₂ φ₁ ψ χ (k 0) (k₁ 0) (k₂ 0) (c 0) (c₁ 0) (c₂ 0))
    (hψ : IsParamChange ψ) (hχ : IsParamChange χ)
    (hSP : IsSumCircle WX WY (c 0))
    (hSP₂ : IsSumCircle A₂ B₂ (c₂ 0))
    (hY : ∀ t, Y 0 t = rightClosure (k 0) (c 0) t)
    (hR₁ : ∀ t, R₁ 0 t = rightClosure (k₁ 0) (c₁ 0) t)
    (hC₂ : ∀ t, C₂ 0 t = leftClosure (k₂ 0) (c₂ 0) t) :
    ∃ Z u : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, IsConnectedSum C₂ Z R₁ ∧
      IsConnectedSum u Y Z ∧
      ∀ t, u 0 t = thinLoopRight₁ ψ χ (k₁ 0) (c 0) (c₁ 0) (c₂ 0) t := by
  -- the right closure of the first room, in the parameter of the second room
  obtain ⟨r₂, hr₂, hi₂⟩ := hψ.exists_link R₁
  have hf₂ : FollowsLeft (k₂ 0) (r₂ 0) B₂ :=
    (FollowsLeft.comp_rightClosure hψ.continuous
      (hp.cut₂.followsLeft.congr fun t => (hp.eq₂ t).symm) hp.cut₁ hp.cut₂ hr.disjoint₂
      hr.subset₁₂ hp.mem₁).congr fun t => by rw [hr₂ t, hR₁]
  have hcut₂ : IsCutBy A₂ B₂ (r₂ 0) (c₂ 0) := hf₂.isCutBy hp.cut₂
  obtain ⟨z₀, hz₀⟩ := IsCutBy.exists_rightClosure hr.disjoint₂ r₂ c₂ hcut₂
  have hs₁ : IsConnectedSum C₂ z₀ r₂ := hSP₂.of_followsLeft hp.cut₂ hf₂ hC₂ hz₀
  -- back to the first parameter
  obtain ⟨z, hz, hiz⟩ := hχ.exists_link z₀
  have hk0 : ∀ t, k₁ 0 (ψ (χ t)) = k 0 t := fun t => by rw [hp.eq₀ t, hp.eq₂]
  have hf₀ : FollowsRight (k 0) (fun t => r₂ 0 (χ t)) WX :=
    (FollowsRight.comp_rightClosure (hψ.comp hχ).continuous
      (hp.cut.followsRight.congr hk0) hp.cut₁ hp.cut hr.disjoint hr.subset₁).congr
      fun t => by rw [hr₂, hR₁]
  have hf : FollowsRight (k 0) (z 0) WX :=
    (FollowsRight.comp_rightClosure hχ.continuous hf₀ hcut₂ hp.cut hr.disjoint
      hr.subset₂).congr fun t => by rw [hz t, hz₀]
  obtain ⟨u, hu⟩ := IsCutBy.exists_leftClosure hr.disjoint z c (hf.isCutBy hp.cut)
  have hs₂ : IsConnectedSum u Y z := hSP.of_followsRight hp.cut hf hu hY
  refine ⟨z₀, u, hs₁.congr (Link.IsotopicB.refl C₂) (Link.IsotopicB.refl z₀) hi₂.symm,
    hs₂.congr (Link.IsotopicB.refl u) (Link.IsotopicB.refl Y) hiz.symm, fun t => ?_⟩
  rw [hu t]
  have e : z 0 = fun t => rightClosure (fun s => rightClosure (k₁ 0) (c₁ 0) (ψ s)) (c₂ 0) (χ t) := by
    funext t
    rw [hz t, hz₀]
    congr 1
    funext s
    rw [hr₂ s, hR₁]
  rw [e]
  rfl

/-- **The left side.**  The left closure `X` of the first surface is a connected sum of the left
closure `C₁` of the first room and a knot `Z`, and `Z` is a connected sum of the left closure
`C₂` of the second room and the thin loop. -/
theorem exists_isConnectedSum_left (hr : IsThreeRooms WX WY A₁ B₁ A₂ B₂)
    (hp : IsThreeRoomPosition WX WY A₁ B₁ A₂ B₂ φ₁ ψ χ (k 0) (k₁ 0) (k₂ 0) (c 0) (c₁ 0) (c₂ 0))
    (hφ₁ : IsParamChange φ₁) (hψ : IsParamChange ψ)
    (hSP₁ : IsSumCircle A₁ B₁ (c₁ 0))
    (hSP₂ : IsSumCircle A₂ B₂ (c₂ 0))
    (hX : ∀ t, X 0 t = leftClosure (k 0) (c 0) t)
    (hC₁ : ∀ t, C₁ 0 t = leftClosure (k₁ 0) (c₁ 0) t)
    (hC₂ : ∀ t, C₂ 0 t = leftClosure (k₂ 0) (c₂ 0) t) :
    ∃ Z u : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, IsConnectedSum C₁ Z X ∧
      IsConnectedSum C₂ u Z ∧
      ∀ t, u 0 t = thinLoopLeft φ₁ ψ (k 0) (c 0) (c₁ 0) (c₂ 0) t := by
  -- the left closure of the first surface, in the parameter of the first room
  obtain ⟨x₁, hx₁, hi₁⟩ := hφ₁.exists_link X
  have hf₁ : FollowsLeft (k₁ 0) (x₁ 0) B₁ :=
    (FollowsLeft.comp_leftClosure hφ₁.continuous
      (hp.cut₁.followsLeft.congr fun t => (hp.eq₁ t).symm) hp.cut hr.disjoint hp.cut₁
      hr.subset₁ hr.right_subset₁ hp.notMem₁).congr fun t => by rw [hx₁ t, hX]
  have hcut₁ : IsCutBy A₁ B₁ (x₁ 0) (c₁ 0) := hf₁.isCutBy hp.cut₁
  obtain ⟨z₀, hz₀⟩ := IsCutBy.exists_rightClosure hr.disjoint₁ x₁ c₁ hcut₁
  have hs₁ : IsConnectedSum C₁ z₀ x₁ := hSP₁.of_followsLeft hp.cut₁ hf₁ hC₁ hz₀
  -- in the parameter of the second room
  obtain ⟨z, hz, hiz⟩ := hψ.exists_link z₀
  have hk0 : ∀ t, k 0 (φ₁ (ψ t)) = k₂ 0 t := fun t => by rw [hp.eq₂ t, hp.eq₁]
  have hf₀ : FollowsLeft (k₂ 0) (fun t => x₁ 0 (ψ t)) B₂ :=
    (FollowsLeft.comp_leftClosure (hφ₁.comp hψ).continuous
      (hp.cut₂.followsLeft.congr hk0) hp.cut hr.disjoint hp.cut₂ hr.subset₂ hr.right_subset₂
      hp.notMem₂).congr fun t => by rw [hx₁, hX]
  have hf : FollowsLeft (k₂ 0) (z 0) B₂ :=
    (FollowsLeft.comp_rightClosure hψ.continuous hf₀ hcut₁ hp.cut₂ hr.disjoint₂ hr.subset₁₂
      fun s hs => by rw [hf₁.eq s hs.le]; exact hp.mem₁ s hs).congr
      fun t => by rw [hz t, hz₀]
  obtain ⟨u, hu⟩ := IsCutBy.exists_rightClosure hr.disjoint₂ z c₂ (hf.isCutBy hp.cut₂)
  have hs₂ : IsConnectedSum C₂ u z := hSP₂.of_followsLeft hp.cut₂ hf hC₂ hu
  refine ⟨z₀, u, hs₁.congr (Link.IsotopicB.refl C₁) (Link.IsotopicB.refl z₀) hi₁.symm,
    hs₂.congr (Link.IsotopicB.refl C₂) (Link.IsotopicB.refl u) hiz.symm, fun t => ?_⟩
  rw [hu t]
  have e : z 0 = fun t => rightClosure (fun s => leftClosure (k 0) (c 0) (φ₁ s)) (c₁ 0) (ψ t) := by
    funext t
    rw [hz t, hz₀]
    congr 1
    funext s
    rw [hx₁ s, hX]
  rw [e]
  rfl

/-- **The outside of the second room.**  The right closure `R₂` of the second room is a
connected sum of the left closure `C₁` of the first room and a knot `Z`, and `Z` is a connected
sum of the thin loop and the right closure `Y` of the first surface. -/
theorem exists_isConnectedSum_right₂ (hr : IsThreeRooms WX WY A₁ B₁ A₂ B₂)
    (hp : IsThreeRoomPosition WX WY A₁ B₁ A₂ B₂ φ₁ ψ χ (k 0) (k₁ 0) (k₂ 0) (c 0) (c₁ 0) (c₂ 0))
    (hφ₁ : IsParamChange φ₁) (hψ : IsParamChange ψ) (hχ : IsParamChange χ)
    (hSP : IsSumCircle WX WY (c 0))
    (hSP₁ : IsSumCircle A₁ B₁ (c₁ 0))
    (hY : ∀ t, Y 0 t = rightClosure (k 0) (c 0) t)
    (hC₁ : ∀ t, C₁ 0 t = leftClosure (k₁ 0) (c₁ 0) t)
    (hR₂ : ∀ t, R₂ 0 t = rightClosure (k₂ 0) (c₂ 0) t) :
    ∃ Z u : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, IsConnectedSum C₁ Z R₂ ∧
      IsConnectedSum u Y Z ∧
      ∀ t, u 0 t = thinLoopRight₂ φ₁ ψ χ (k₂ 0) (c 0) (c₁ 0) (c₂ 0) t := by
  -- the right closure of the second room, in the parameter of the first room
  obtain ⟨r₁, hr₁, hi₁⟩ := (hχ.comp hφ₁).exists_link R₂
  have hk1 : ∀ t, k₂ 0 (χ (φ₁ t)) = k₁ 0 t := fun t => by rw [hp.eq₁ t, hp.eq₀]
  have hf₁ : FollowsLeft (k₁ 0) (r₁ 0) B₁ :=
    (FollowsLeft.comp_rightClosure (hχ.comp hφ₁).continuous
      (hp.cut₁.followsLeft.congr hk1) hp.cut₂ hp.cut₁ hr.disjoint₁ hr.subset₂₁ hp.mem₂).congr
      fun t => by rw [hr₁ t, hR₂]
  have hcut₁ : IsCutBy A₁ B₁ (r₁ 0) (c₁ 0) := hf₁.isCutBy hp.cut₁
  obtain ⟨z₀, hz₀⟩ := IsCutBy.exists_rightClosure hr.disjoint₁ r₁ c₁ hcut₁
  have hs₁ : IsConnectedSum C₁ z₀ r₁ := hSP₁.of_followsLeft hp.cut₁ hf₁ hC₁ hz₀
  -- back to the first parameter
  obtain ⟨z, hz, hiz⟩ := (hψ.comp hχ).exists_link z₀
  have hk0 : ∀ t, k₂ 0 (χ (φ₁ (ψ (χ t)))) = k 0 t := fun t => by
    rw [hk1, hp.eq₀ t, hp.eq₂]
  have hf₀ : FollowsRight (k 0) (fun t => r₁ 0 (ψ (χ t))) WX :=
    (FollowsRight.comp_rightClosure ((hχ.comp hφ₁).comp (hψ.comp hχ)).continuous
      (hp.cut.followsRight.congr hk0) hp.cut₂ hp.cut hr.disjoint hr.subset₂).congr
      fun t => by rw [hr₁, hR₂]
  have hf : FollowsRight (k 0) (z 0) WX :=
    (FollowsRight.comp_rightClosure (hψ.comp hχ).continuous hf₀ hcut₁ hp.cut hr.disjoint
      hr.subset₁).congr fun t => by rw [hz t, hz₀]
  obtain ⟨u, hu⟩ := IsCutBy.exists_leftClosure hr.disjoint z c (hf.isCutBy hp.cut)
  have hs₂ : IsConnectedSum u Y z := hSP.of_followsRight hp.cut hf hu hY
  refine ⟨z₀, u, hs₁.congr (Link.IsotopicB.refl C₁) (Link.IsotopicB.refl z₀) hi₁.symm,
    hs₂.congr (Link.IsotopicB.refl u) (Link.IsotopicB.refl Y) hiz.symm, fun t => ?_⟩
  rw [hu t]
  have e : z 0 = fun t =>
      rightClosure (fun s => rightClosure (k₂ 0) (c₂ 0) (χ (φ₁ s))) (c₁ 0) (ψ (χ t)) := by
    funext t
    rw [hz t, hz₀]
    congr 1
    funext s
    rw [hr₁ s, hR₂]
  rw [e]
  rfl

/-! ### Two knots in the same position -/

section Agree

variable {j j₁ j₂ j' j₁' j₂' w w₁ w₂ : ℝ → EuclideanSpace ℝ (Fin 3)}

/-- Two curves in the same position with respect to three rooms, with the same closing circles,
which agree between the rooms, agree at every parameter of the closed left half at which the
first is outside both rooms. -/
theorem eq_of_forall_eq (hr : IsThreeRooms WX WY A₁ B₁ A₂ B₂)
    (hp : IsThreeRoomPosition WX WY A₁ B₁ A₂ B₂ φ₁ ψ χ j j₁ j₂ w w₁ w₂)
    (hp' : IsThreeRoomPosition WX WY A₁ B₁ A₂ B₂ φ₁ ψ χ j' j₁' j₂' w w₁ w₂)
    (hσ : ∀ t, Real.cos t < 0 → j t ∉ A₁ → j t ∉ A₂ → j' t = j t) {t : ℝ}
    (h0 : Real.cos t ≤ 0) (h1 : j t ∈ B₁) (h2 : j t ∈ B₂) : j' t = j t := by
  rcases h0.lt_or_eq with h | h
  · exact hσ t h (Set.disjoint_right.1 hr.disjoint₁ h1) (Set.disjoint_right.1 hr.disjoint₂ h2)
  · rw [hp'.cut.eq_of_cos_eq_zero h, hp.cut.eq_of_cos_eq_zero h]

/-- The thin loop of the first room is the same for two curves in the same position that agree
between the rooms. -/
theorem thinLoopRight₁_eq (hr : IsThreeRooms WX WY A₁ B₁ A₂ B₂)
    (hp : IsThreeRoomPosition WX WY A₁ B₁ A₂ B₂ φ₁ ψ χ j j₁ j₂ w w₁ w₂)
    (hp' : IsThreeRoomPosition WX WY A₁ B₁ A₂ B₂ φ₁ ψ χ j' j₁' j₂' w w₁ w₂)
    (hσ : ∀ t, Real.cos t < 0 → j t ∉ A₁ → j t ∉ A₂ → j' t = j t) (t : ℝ) :
    thinLoopRight₁ ψ χ j₁' w w₁ w₂ t = thinLoopRight₁ ψ χ j₁ w w₁ w₂ t := by
  rw [thinLoopRight₁, thinLoopRight₁]
  rcases le_or_gt (Real.cos t) 0 with h0 | h0
  · rw [leftClosure_of_cos_nonpos _ _ h0, leftClosure_of_cos_nonpos _ _ h0]
    rcases le_or_gt (Real.cos (χ t)) 0 with h1 | h1
    · rw [rightClosure_of_cos_nonpos _ _ h1, rightClosure_of_cos_nonpos _ _ h1]
    · rw [rightClosure_of_cos_pos _ _ h1, rightClosure_of_cos_pos _ _ h1]
      rcases le_or_gt (Real.cos (ψ (χ t))) 0 with h2 | h2
      · rw [rightClosure_of_cos_nonpos _ _ h2, rightClosure_of_cos_nonpos _ _ h2]
      · rw [rightClosure_of_cos_pos _ _ h2, rightClosure_of_cos_pos _ _ h2, ← hp.eq₂, ← hp.eq₀,
          ← hp'.eq₂, ← hp'.eq₀]
        refine eq_of_forall_eq hr hp hp' hσ h0 ?_ ?_
        · rw [hp.eq₀, hp.eq₂]
          exact hp.cut₁.mem_right _ h2
        · rw [hp.eq₀]
          exact hp.cut₂.mem_right _ h1
  · rw [leftClosure_of_cos_pos _ _ h0, leftClosure_of_cos_pos _ _ h0]

/-- The thin loop of the left side is the same for two curves in the same position that agree
between the rooms. -/
theorem thinLoopLeft_eq (hr : IsThreeRooms WX WY A₁ B₁ A₂ B₂)
    (hp : IsThreeRoomPosition WX WY A₁ B₁ A₂ B₂ φ₁ ψ χ j j₁ j₂ w w₁ w₂)
    (hp' : IsThreeRoomPosition WX WY A₁ B₁ A₂ B₂ φ₁ ψ χ j' j₁' j₂' w w₁ w₂)
    (hσ : ∀ t, Real.cos t < 0 → j t ∉ A₁ → j t ∉ A₂ → j' t = j t) (t : ℝ) :
    thinLoopLeft φ₁ ψ j' w w₁ w₂ t = thinLoopLeft φ₁ ψ j w w₁ w₂ t := by
  rw [thinLoopLeft, thinLoopLeft]
  rcases le_or_gt (Real.cos t) 0 with h0 | h0
  · rw [rightClosure_of_cos_nonpos _ _ h0, rightClosure_of_cos_nonpos _ _ h0]
  · rw [rightClosure_of_cos_pos _ _ h0, rightClosure_of_cos_pos _ _ h0]
    rcases le_or_gt (Real.cos (ψ t)) 0 with h1 | h1
    · rw [rightClosure_of_cos_nonpos _ _ h1, rightClosure_of_cos_nonpos _ _ h1]
    · rw [rightClosure_of_cos_pos _ _ h1, rightClosure_of_cos_pos _ _ h1]
      rcases le_or_gt (Real.cos (φ₁ (ψ t))) 0 with h2 | h2
      · rw [leftClosure_of_cos_nonpos _ _ h2, leftClosure_of_cos_nonpos _ _ h2]
        refine eq_of_forall_eq hr hp hp' hσ h2 ?_ ?_
        · rw [← hp.eq₁]
          exact hp.cut₁.mem_right _ h1
        · rw [← hp.eq₁, ← hp.eq₂]
          exact hp.cut₂.mem_right _ h0
      · rw [leftClosure_of_cos_pos _ _ h2, leftClosure_of_cos_pos _ _ h2]

/-- The thin loop of the second room is the same for two curves in the same position that agree
between the rooms. -/
theorem thinLoopRight₂_eq (hr : IsThreeRooms WX WY A₁ B₁ A₂ B₂)
    (hp : IsThreeRoomPosition WX WY A₁ B₁ A₂ B₂ φ₁ ψ χ j j₁ j₂ w w₁ w₂)
    (hp' : IsThreeRoomPosition WX WY A₁ B₁ A₂ B₂ φ₁ ψ χ j' j₁' j₂' w w₁ w₂)
    (hσ : ∀ t, Real.cos t < 0 → j t ∉ A₁ → j t ∉ A₂ → j' t = j t) (t : ℝ) :
    thinLoopRight₂ φ₁ ψ χ j₂' w w₁ w₂ t = thinLoopRight₂ φ₁ ψ χ j₂ w w₁ w₂ t := by
  rw [thinLoopRight₂, thinLoopRight₂]
  rcases le_or_gt (Real.cos t) 0 with h0 | h0
  · rw [leftClosure_of_cos_nonpos _ _ h0, leftClosure_of_cos_nonpos _ _ h0]
    rcases le_or_gt (Real.cos (ψ (χ t))) 0 with h1 | h1
    · rw [rightClosure_of_cos_nonpos _ _ h1, rightClosure_of_cos_nonpos _ _ h1]
    · rw [rightClosure_of_cos_pos _ _ h1, rightClosure_of_cos_pos _ _ h1]
      rcases le_or_gt (Real.cos (χ (φ₁ (ψ (χ t))))) 0 with h2 | h2
      · rw [rightClosure_of_cos_nonpos _ _ h2, rightClosure_of_cos_nonpos _ _ h2]
      · rw [rightClosure_of_cos_pos _ _ h2, rightClosure_of_cos_pos _ _ h2]
        have e : ∀ {a a₁ a₂ : ℝ → EuclideanSpace ℝ (Fin 3)},
            IsThreeRoomPosition WX WY A₁ B₁ A₂ B₂ φ₁ ψ χ a a₁ a₂ w w₁ w₂ →
            a₂ (χ (φ₁ (ψ (χ t)))) = a t := fun h => by
          rw [← h.eq₀, ← h.eq₁, ← h.eq₂, ← h.eq₀]
        rw [e hp, e hp']
        refine eq_of_forall_eq hr hp hp' hσ h0 ?_ ?_
        · rw [hp.eq₀, hp.eq₂]
          exact hp.cut₁.mem_right _ h1
        · rw [← e hp]
          exact hp.cut₂.mem_right _ h2
  · rw [leftClosure_of_cos_pos _ _ h0, leftClosure_of_cos_pos _ _ h0]

end Agree

/-- **The three-room lemma.**  Let the knot `k` be in position with respect to three rooms, with
closing circles that are sum circles for the three pairs of sides.  Suppose
that some trivial knot `k₀` is in the same position, with the same parameters and the same
closing circles, and agrees with `k` between the rooms.  Then the left closure `X` of the first
surface is a connected sum of the left closures `C₁`, `C₂` of the two rooms, and the right
closure of each room is a connected sum of the left closure of the other room and the right
closure `Y` of the first surface. -/
theorem isConnectedSum_of_isotopic_unknot
    {k₀ k₀₁ k₀₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hr : IsThreeRooms WX WY A₁ B₁ A₂ B₂)
    (hp : IsThreeRoomPosition WX WY A₁ B₁ A₂ B₂ φ₁ ψ χ (k 0) (k₁ 0) (k₂ 0) (c 0) (c₁ 0) (c₂ 0))
    (hp₀ : IsThreeRoomPosition WX WY A₁ B₁ A₂ B₂ φ₁ ψ χ (k₀ 0) (k₀₁ 0) (k₀₂ 0) (c 0) (c₁ 0)
      (c₂ 0))
    (hφ₁ : IsParamChange φ₁) (hψ : IsParamChange ψ) (hχ : IsParamChange χ)
    (hSP : IsSumCircle WX WY (c 0))
    (hSP₁ : IsSumCircle A₁ B₁ (c₁ 0))
    (hSP₂ : IsSumCircle A₂ B₂ (c₂ 0))
    (h₀ : k₀.IsotopicB unknot)
    (hσ : ∀ t, Real.cos t < 0 → k 0 t ∉ A₁ → k 0 t ∉ A₂ → k₀ 0 t = k 0 t)
    (hX : ∀ t, X 0 t = leftClosure (k 0) (c 0) t)
    (hY : ∀ t, Y 0 t = rightClosure (k 0) (c 0) t)
    (hC₁ : ∀ t, C₁ 0 t = leftClosure (k₁ 0) (c₁ 0) t)
    (hR₁ : ∀ t, R₁ 0 t = rightClosure (k₁ 0) (c₁ 0) t)
    (hC₂ : ∀ t, C₂ 0 t = leftClosure (k₂ 0) (c₂ 0) t)
    (hR₂ : ∀ t, R₂ 0 t = rightClosure (k₂ 0) (c₂ 0) t) :
    IsConnectedSum C₁ C₂ X ∧ IsConnectedSum C₂ Y R₁ ∧ IsConnectedSum C₁ Y R₂ := by
  -- the closures of the trivial knot are trivial
  obtain ⟨X₀, hX₀⟩ := IsCutBy.exists_leftClosure hr.disjoint k₀ c hp₀.cut
  obtain ⟨Y₀, hY₀⟩ := IsCutBy.exists_rightClosure hr.disjoint k₀ c hp₀.cut
  obtain ⟨C₀₁, hC₀₁⟩ := IsCutBy.exists_leftClosure hr.disjoint₁ k₀₁ c₁ hp₀.cut₁
  obtain ⟨R₀₁, hR₀₁⟩ := IsCutBy.exists_rightClosure hr.disjoint₁ k₀₁ c₁ hp₀.cut₁
  obtain ⟨C₀₂, hC₀₂⟩ := IsCutBy.exists_leftClosure hr.disjoint₂ k₀₂ c₂ hp₀.cut₂
  obtain ⟨R₀₂, hR₀₂⟩ := IsCutBy.exists_rightClosure hr.disjoint₂ k₀₂ c₂ hp₀.cut₂
  have h₀₁ : k₀₁.IsotopicB unknot := (hφ₁.isotopic hp₀.eq₁).symm.trans h₀
  have h₀₂ : k₀₂.IsotopicB unknot := (hψ.isotopic hp₀.eq₂).symm.trans h₀₁
  have tX := (hSP k₀ X₀ Y₀ hp₀.cut hX₀ hY₀).isotopic_unknot h₀
  have t₁ := (hSP₁ k₀₁ C₀₁ R₀₁ hp₀.cut₁ hC₀₁ hR₀₁).isotopic_unknot h₀₁
  have t₂ := (hSP₂ k₀₂ C₀₂ R₀₂ hp₀.cut₂ hC₀₂ hR₀₂).isotopic_unknot h₀₂
  refine ⟨?_, ?_, ?_⟩
  · -- the left side
    obtain ⟨Z₀, u₀, a₁, a₂, hu₀⟩ := exists_isConnectedSum_left hr hp₀ hφ₁ hψ hSP₁ hSP₂ hX₀ hC₀₁
      hC₀₂
    obtain ⟨Z, u, b₁, b₂, hu⟩ := exists_isConnectedSum_left hr hp hφ₁ hψ hSP₁ hSP₂ hX hC₁ hC₂
    have hu0 : u₀.IsotopicB unknot := (a₂.isotopic_unknot (a₁.isotopic_unknot tX.1).2).2
    have huu : u = u₀ := Link.ext fun i t => by
      obtain rfl : i = 0 := Subsingleton.elim i 0
      rw [hu t, hu₀ t, thinLoopLeft_eq hr hp hp₀ hσ]
    rw [huu] at b₂
    have hCZ : C₂.IsotopicB Z := isConnectedSum_unknot_right_iff.1
      (b₂.congr (Link.IsotopicB.refl C₂) hu0 (Link.IsotopicB.refl Z))
    exact b₁.congr (Link.IsotopicB.refl C₁) hCZ.symm (Link.IsotopicB.refl X)
  · -- the outside of the first room
    obtain ⟨Z₀, u₀, a₁, a₂, hu₀⟩ := exists_isConnectedSum_right₁ hr hp₀ hψ hχ hSP hSP₂ hY₀ hR₀₁
      hC₀₂
    obtain ⟨Z, u, b₁, b₂, hu⟩ := exists_isConnectedSum_right₁ hr hp hψ hχ hSP hSP₂ hY hR₁ hC₂
    have hu0 : u₀.IsotopicB unknot := (a₂.isotopic_unknot (a₁.isotopic_unknot t₁.2).2).1
    have huu : u = u₀ := Link.ext fun i t => by
      obtain rfl : i = 0 := Subsingleton.elim i 0
      rw [hu t, hu₀ t, thinLoopRight₁_eq hr hp hp₀ hσ]
    rw [huu] at b₂
    have hYZ : Y.IsotopicB Z := isConnectedSum_unknot_left_iff.1
      (b₂.congr hu0 (Link.IsotopicB.refl Y) (Link.IsotopicB.refl Z))
    exact b₁.congr (Link.IsotopicB.refl C₂) hYZ.symm (Link.IsotopicB.refl R₁)
  · -- the outside of the second room
    obtain ⟨Z₀, u₀, a₁, a₂, hu₀⟩ := exists_isConnectedSum_right₂ hr hp₀ hφ₁ hψ hχ hSP hSP₁ hY₀
      hC₀₁ hR₀₂
    obtain ⟨Z, u, b₁, b₂, hu⟩ := exists_isConnectedSum_right₂ hr hp hφ₁ hψ hχ hSP hSP₁ hY hC₁
      hR₂
    have hu0 : u₀.IsotopicB unknot := (a₂.isotopic_unknot (a₁.isotopic_unknot t₂.2).2).1
    have huu : u = u₀ := Link.ext fun i t => by
      obtain rfl : i = 0 := Subsingleton.elim i 0
      rw [hu t, hu₀ t, thinLoopRight₂_eq hr hp hp₀ hσ]
    rw [huu] at b₂
    have hYZ : Y.IsotopicB Z := isConnectedSum_unknot_left_iff.1
      (b₂.congr hu0 (Link.IsotopicB.refl Y) (Link.IsotopicB.refl Z))
    exact b₁.congr (Link.IsotopicB.refl C₁) hYZ.symm (Link.IsotopicB.refl R₂)

end IsThreeRoomPosition

end Knot
