/-
Tracks of half turns.
-/
import Canon.Lemmas.Lasagna.GlTwo.Ball.Straighten
import Canon.Lemmas.Lasagna.GlTwo.Ball.Union
import Canon.Lemmas.Lasagna.GlTwo.SpaceFunctor

/-!
# Half turns

The track of a half turn of space about the vertical axis: two of them make a full turn, so their
maps are injective, and a product before one leaves the track of a half turn.

## Main definitions and results

* `Lasagna.GlTwo.halfTurn`: the motion; `halfTurnImage`: the turned link;
* `Lasagna.GlTwo.exists_halfTurn_track`, `SpaceTheory.map_injective_of_halfTurn`,
  `IsProductOver.isTurnTrack_stack`.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Lasagna.GlTwo

/-- The turns of space from rest to a half turn. -/
def halfTurn : SpaceMotion ℝ :=
  (SpaceMotion.linear axisTurn contDiff_axisTurn injective_axisTurn).reparam (fun u => Real.pi * u)
    (contDiff_const.mul contDiff_id)

theorem halfTurn_apply (u : ℝ) (x : R3) : halfTurn.toFun u x = turn (Real.pi * u) x :=
  (turn_eq_axisTurn _ x).symm

theorem turn_zero_apply (x : R3) : turn 0 x = x := by
  ext i
  fin_cases i <;> simp [turn]

theorem turn_pi_turn_pi (x : R3) : turn Real.pi (turn Real.pi x) = x := by
  ext i
  fin_cases i <;> simp [turn]

theorem turn_add (a b : ℝ) (x : R3) : turn a (turn b x) = turn (a + b) x := by
  ext i
  fin_cases i <;> simp [turn, Real.cos_add, Real.sin_add] <;> ring

theorem norm_turn_sub (a : ℝ) (x y : R3) : ‖turn a x - turn a y‖ = ‖x - y‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three, turn, sq_abs]
  linear_combination ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) * Real.sin_sq_add_cos_sq a

/-- The half turn of the points of the sphere that come from space. -/
def halfTurnSphere (z : S3) : S3 :=
  Knot.stereoInv (turn Real.pi (Knot.stereoProj (z : EuclideanSpace ℝ (Fin 4))))

theorem halfTurnSphere_stereoInv (x : R3) :
    halfTurnSphere (Knot.stereoInv x) = Knot.stereoInv (turn Real.pi x) := by
  rw [halfTurnSphere, Knot.stereoProj_stereoInv]

/-- A link turned by a half turn. -/
def halfTurnImage (X : SpaceLink) : SpaceLink := ⟨X.1, halfTurn.move X.2 1⟩

theorem halfTurnImage_apply (X : SpaceLink) (i : Fin X.1) (t : ℝ) :
    (halfTurnImage X).2 i t = turn Real.pi (X.2 i t) := by
  show (halfTurn.move X.2 1) i t = _
  rw [SpaceMotion.move_apply, halfTurn_apply, mul_one]

theorem isImage_halfTurnImage (X : SpaceLink) :
    RoundLink.IsImage halfTurnSphere X.round (halfTurnImage X).round :=
  ⟨Equiv.refl _, fun _ t => t, fun i => ⟨contDiff_id, fun t => by simp, fun _ => rfl, fun t => by
    rw [round_apply, round_apply, halfTurnSphere_stereoInv]
    exact congrArg Knot.stereoInv (halfTurnImage_apply X i t).symm⟩⟩

theorem isImage_halfTurnImage_back (X : SpaceLink) :
    RoundLink.IsImage halfTurnSphere (halfTurnImage X).round X.round :=
  ⟨Equiv.refl _, fun _ t => t, fun i => ⟨contDiff_id, fun t => by simp, fun _ => rfl, fun t => by
    rw [round_apply, round_apply, halfTurnSphere_stereoInv]
    exact congrArg Knot.stereoInv ((congrArg (turn Real.pi) (halfTurnImage_apply X i t)).trans
      (turn_pi_turn_pi _))⟩⟩

theorem mem_carrier_halfTurnImage {X : SpaceLink} {x : R3} :
    x ∈ (halfTurnImage X).2.carrier ↔ ∃ y ∈ X.2.carrier, turn Real.pi y = x := by
  constructor
  · intro h
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 h
    exact ⟨X.2 i t, mem_iUnion.2 ⟨i, t, rfl⟩, (halfTurnImage_apply X i t).symm⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hy
    exact mem_iUnion.2 ⟨i, t, halfTurnImage_apply X i t⟩

/-- **Half turns have tracks**, carried by the turns from the cylinders. -/
theorem exists_halfTurn_track {X Y : SpaceLink}
    (h : RoundLink.IsImage halfTurnSphere X.round Y.round) :
    ∃ R : Knot.LinkCobordism X.2 Y.2,
      IsCarried (sweep (Motion.ofSpaceMotion halfTurn) ramp) (Knot.LinkCobordism.cylinder X.2) R ∧
        IsTurnTrack Real.pi (fun t => Real.pi * ramp t) R := by
  obtain ⟨R, hR⟩ := exists_carried (L := X) (M := X) (Knot.LinkCobordism.cylinder X.2)
    (G := Motion.ofSpaceMotion halfTurn) contDiff_ramp ⟨1 / 3, by norm_num,
      fun t ht => by rw [ramp_of_le ht.le, ramp_zero],
      fun t ht => by rw [ramp_of_ge (by linarith), ramp_one]⟩
    (fun _ _ _ => mem_univ _) (fun u p _ => Motion.spaceDet_pos _
      (fun y _ => by simp [Motion.ofSpaceMotion, halfTurn_apply, turn_zero_apply])
      fun _ _ => mem_univ _)
    (g₀ := id) (g₁ := halfTurnSphere) (L' := X) (M' := Y)
    (fun y _ => by simp [Motion.ofSpaceMotion, halfTurn_apply, turn_zero_apply])
    (fun y _ => by simp [Motion.ofSpaceMotion, halfTurn_apply, halfTurnSphere_stereoInv])
    (RoundLink.isImage_id _) h
  refine ⟨R, hR, contDiff_const.mul contDiff_ramp, ⟨1 / 3, by norm_num,
    fun t ht => by simp [ramp_of_le ht.le],
    fun t ht => by simp [ramp_of_ge (show (2 : ℝ) / 3 ≤ t by linarith)]⟩, fun t x => ?_⟩
  rw [hR.carrier]
  constructor
  · rintro ⟨⟨y, t'⟩, hy, e⟩
    obtain ⟨e', rfl : t' = t⟩ := Prod.ext_iff.1 e
    exact ⟨y, hy, by rw [← halfTurn_apply]; exact e'⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨(y, t), hy, Prod.ext (halfTurn_apply _ _) rfl⟩

theorem IsTurnTrack.mem_end {X Y : SpaceLink} {a : ℝ} {θ : ℝ → ℝ}
    {T : Knot.LinkCobordism X.2 Y.2} (h : IsTurnTrack a θ T) :
    Y.2.carrier = turn a '' X.2.carrier := by
  obtain ⟨-, ⟨ε, hε, -, ht⟩, hmem⟩ := h
  obtain ⟨δ, hδ, hb⟩ := T.top'
  ext x
  rw [← (hb 1 (by linarith)).1 x, hmem, ht 1 (by linarith)]

variable {k : Type} [Field k] (A : SpaceTheory k)

/-- **Two half turns make a full turn**, so the maps of their tracks are injective. -/
theorem SpaceTheory.map_injective_of_halfTurn {X Y : SpaceLink}
    {R : Knot.LinkCobordism X.2 Y.2} {R' : Knot.LinkCobordism Y.2 X.2}
    (h : IsTurnTrack Real.pi (fun t => Real.pi * ramp t) R)
    (h' : IsTurnTrack Real.pi (fun t => Real.pi * ramp t) R') (n : ℤ) :
    Function.Injective (A.map R n) := by
  have hfull : IsTurnTrack (2 * Real.pi)
      (fun t => Real.pi * ramp (2 * t) + Real.pi * ramp (2 * t - 1)) (R.stack R') := by
    refine ⟨(contDiff_const.mul (contDiff_ramp.comp (contDiff_const.mul contDiff_id))).add
      (contDiff_const.mul (contDiff_ramp.comp ((contDiff_const.mul contDiff_id).sub
        contDiff_const))), ⟨1 / 6, by norm_num, fun t ht => ?_, fun t ht => ?_⟩, fun t x => ?_⟩
    · simp [ramp_of_le (show 2 * t ≤ 1 / 3 by linarith),
        ramp_of_le (show 2 * t - 1 ≤ 1 / 3 by linarith)]
    · simp [ramp_of_ge (show 2 / 3 ≤ 2 * t by linarith),
        ramp_of_ge (show 2 / 3 ≤ 2 * t - 1 by linarith)]
      ring
    show (t ≤ 1 / 2 ∧ (x, 2 * t) ∈ R.carrier ∨ 1 / 2 ≤ t ∧ (x, 2 * t - 1) ∈ R'.carrier) ↔ _
    rw [h.2.2, h'.2.2, h.mem_end, image_image]
    simp only [turn_add]
    have h1 : t ≤ 1 / 2 → ramp (2 * t - 1) = 0 := fun ht => ramp_of_le (by linarith)
    have h2 : 1 / 2 ≤ t → ramp (2 * t) = 1 := fun ht => ramp_of_ge (by linarith)
    constructor
    · rintro (⟨ht, hx⟩ | ⟨ht, hx⟩)
      · simpa [h1 ht] using hx
      · simpa [h2 ht, add_comm] using hx
    · intro hx
      rcases le_total t (1 / 2) with ht | ht
      · exact Or.inl ⟨ht, by simpa [h1 ht] using hx⟩
      · exact Or.inr ⟨ht, by simpa [h2 ht, add_comm] using hx⟩
  intro x y e
  have key := fun z => DFunLike.congr_fun ((A.map_stack' (L := X) (M := Y) (N := X) R R' n).symm.trans
    (A.map_turn' _ _ hfull n)) z
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at key
  rw [← key x, e, key y]

/-- A product followed by the track of a half turn is such a track. -/
theorem IsProductOver.isTurnTrack_stack {X Y Z : SpaceLink} {C : Knot.LinkCobordism X.2 Y.2}
    (hC : IsProductOver C) {R : Knot.LinkCobordism Y.2 Z.2}
    (h : IsTurnTrack Real.pi (fun t => Real.pi * ramp t) R) :
    IsTurnTrack Real.pi (fun t => Real.pi * ramp (2 * t - 1)) (C.stack R) := by
  refine ⟨contDiff_const.mul (contDiff_ramp.comp ((contDiff_const.mul contDiff_id).sub
      contDiff_const)), ⟨1 / 6, by norm_num, fun t ht => ?_, fun t ht => ?_⟩, fun t x => ?_⟩
  · simp [ramp_of_le (show 2 * t - 1 ≤ 1 / 3 by linarith)]
  · simp [ramp_of_ge (show 2 / 3 ≤ 2 * t - 1 by linarith)]
  show (t ≤ 1 / 2 ∧ (x, 2 * t) ∈ C.carrier ∨ 1 / 2 ≤ t ∧ (x, 2 * t - 1) ∈ R.carrier) ↔ _
  rw [hC, h.2.2, hC.carrier_eq]
  have h1 : t ≤ 1 / 2 → ramp (2 * t - 1) = 0 := fun ht => ramp_of_le (by linarith)
  constructor
  · rintro (⟨ht, hx⟩ | ⟨-, hx⟩)
    · exact ⟨x, hx, by simp only [h1 ht, mul_zero, turn_zero_apply]⟩
    · exact hx
  · intro hx
    rcases le_total t (1 / 2) with ht | ht
    · obtain ⟨y, hy, e⟩ := hx
      simp only [h1 ht, mul_zero, turn_zero_apply] at e
      exact Or.inl ⟨ht, e ▸ hy⟩
    · exact Or.inr ⟨ht, hx⟩

end Lasagna.GlTwo

end
