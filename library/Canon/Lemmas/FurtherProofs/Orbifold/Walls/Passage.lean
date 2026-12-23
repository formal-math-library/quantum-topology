/-
The parts of a four-orbifold between walls, with families of equations.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.Along
import Canon.Lemmas.FurtherProofs.Orbifold.Faces.WallData
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.LateTerm
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.NestedNecks
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.UniversalSign
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.FrameSystems
import Canon.Lemmas.FurtherProofs.Orbifold.Triangle.EndOrder
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.Apart
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.PieceTime
import Canon.Lemmas.FurtherProofs.SingularCube.FaceMaps

/-!
# Parts between walls

Walls cut a four-orbifold into parts.  A wall inside of a part is a neck between two smaller parts,
and when this neck becomes longer and longer, families of equations on the part are joined from
families on the two smaller ones.  A part between two walls is a passage from a closed
three-orbifold to another one, and there the solutions are counted with signs.

## Main definitions

* `FurtherProofs.Orbifold.WallPart w ε`: the part between the walls `w`.
* `FurtherProofs.Orbifold.WallPart.Neck`: the neck between two parts of a part.
* `FurtherProofs.Orbifold.WallPart.IsComplete X P c`: complete families.
* `FurtherProofs.Orbifold.WallPart.Neck.IsJoinedAlong`: joined families.
* `FurtherProofs.Orbifold.Passage w w'`: the part between the walls `w` and `w'`, with
  orientations.
* `FurtherProofs.Orbifold.Passage.Neck p a b`: the neck between two parts of a passage.
* `FurtherProofs.Orbifold.Passage.number`: the numbers of solutions.
* `FurtherProofs.Orbifold.Passage.Neck.IsSign n S χ`: the signs of the neck.
-/

open scoped Manifold ContDiff NNReal
open Set Manifold Filter TopologicalSpace
open FurtherProofs.InstantonKnot (Slab)
open FurtherProofs.SingularCube (faceMap)

noncomputable section

namespace FurtherProofs.Orbifold

open Bordism QuaternionBundle.Ends

variable {M : Type} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {F : QuaternionBundle T} {r : ℝ}

/-- **The part between the walls** `w`, which lies on the side of the wall `w k` that the sign `ε k`
tells.  It has a metric and a connection for which the walls are its ends, and a perturbation of the
equation. -/
structure WallPart {κ : Type} {N : κ → SliceDatum (𝓡 3)} (w : ∀ k, Wall F (N k) r)
    (ε : κ → ℝ) where
  /-- The points between the walls. -/
  part : Opens M
  /-- The metric. -/
  frame : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) part 4
  /-- The connection. -/
  bundle : QuaternionBundle frame
  /-- The ends. -/
  ends : bundle.Ends N ε
  isPiece : IsPiece w ends
  /-- Each component of a stratum has an end. -/
  exists_time_pos (U : Set part) : IsClopenOnStrata (𝓘(ℝ, ℝ).prod (𝓡 3)) U → U.Nonempty →
    ∃ y ∈ U, 0 < ends.time y
  /-- The perturbation of the equation at the ends. -/
  late : Perturbation bundle
  isLateTerm : ends.IsLateTerm late 1
  isSliceTermAfter (k : κ) : (ends.toEnd k).IsSliceTermAfter late.toFun 2
  /-- The perturbation is not larger than those of the slices. -/
  norm_late_le {b : ℝ} : 0 ≤ b → (∀ k B, (N k).bundle.IsConnection B →
    ∀ y, ‖(N k).term.toFun B y‖ ≤ b) → ∀ A, bundle.IsConnection A → ∀ x, ‖late.toFun A x‖ ≤ b

namespace WallPart

section Neck

variable {κ κ₁ κ₂ κ' κ'' : Type} [Finite κ] {N : κ → SliceDatum (𝓡 3)}
  {N₁ : κ₁ → SliceDatum (𝓡 3)} {N₂ : κ₂ → SliceDatum (𝓡 3)} {w : ∀ k, Wall F (N k) r}
  {w₁ : ∀ k, Wall F (N₁ k) r} {w₂ : ∀ k, Wall F (N₂ k) r} {ε : κ → ℝ} {ε₁ : κ₁ → ℝ}
  {ε₂ : κ₂ → ℝ}

/-- **The neck** at the wall `u` in the part `X`: for the metric of the wall the part has a long
neck, whose halves are the parts `Y` and `Z` on both sides of the wall.  The ends of `X` are first
those of `Y`, then those of `Z`. -/
structure Neck (X : WallPart w ε) (Y : WallPart w₁ ε₁) (Z : WallPart w₂ ε₂) {K : SliceDatum (𝓡 3)}
    (u : Wall F K r) (N' : κ' → SliceDatum (𝓡 3)) (N'' : κ'' → SliceDatum (𝓡 3)) (ε' : κ' → ℝ)
    (ε'' : κ'' → ℝ) (i : κ' ⊕ κ'' ≃ κ) (i₁ : Unit ⊕ κ' ≃ κ₁) (i₂ : Unit ⊕ κ'' ≃ κ₂) where
  /-- The walls of `Y` are `u` and walls of `X`. -/
  heq_left : HEq (w₁ (i₁ (.inl ()))) u
  heq_left_inr (k : κ') : HEq (w₁ (i₁ (.inr k))) (w (i (.inl k)))
  /-- The walls of `Z` are `u` and walls of `X`. -/
  heq_right : HEq (w₂ (i₂ (.inl ()))) u
  heq_right_inr (k : κ'') : HEq (w₂ (i₂ (.inr k))) (w (i (.inr k)))
  areApart_left (k : κ') : u.AreApart (w (i (.inl k))) (-1) (ε (i (.inl k)))
  areApart_right (k : κ'') : u.AreApart (w (i (.inr k))) 1 (ε (i (.inr k)))
  /-- The metric of the wall. -/
  metric : X.frame.Stretch
  metric_eq_one (x : X.part) : 0 < X.ends.time x → metric.toFun x = 1
  metric_eq (x : X.part) : metric.toFun x = u.metric.toFun x
  /-- The long neck. -/
  neck : LongNeck Y.frame (fun x => placeTime r (u.place x)) Z.frame
    (fun x => placeTime r (-u.place x)) (X.frame.stretch metric) r
  /-- The ends of the part. -/
  outerEnds : (X.bundle.stretch metric).Ends (Sum.elim N' N'') (Sum.elim ε' ε'')
  /-- The ends before the neck, that at the neck first. -/
  leftEnds : Y.bundle.Ends (Sum.elim (fun _ : Unit => K) N') (Sum.elim (fun _ => 1) ε')
  /-- The ends after the neck, that at the neck first. -/
  rightEnds : Z.bundle.Ends (Sum.elim (fun _ : Unit => K) N'') (Sum.elim (fun _ => -1) ε'')
  isReindexed_outerEnds : outerEnds.IsReindexed (X.ends.inFrames metric_eq_one) i
  isReindexed_leftEnds : leftEnds.IsReindexed Y.ends i₁
  isReindexed_rightEnds : rightEnds.IsReindexed Z.ends i₂
  joinsEnds : neck.JoinsEnds (X.bundle.stretch metric) leftEnds rightEnds
  hasOuterEnds : neck.HasOuterEnds leftEnds rightEnds outerEnds
  coe_left (x : Y.part) : x ∈ neck.left.source → (neck.left x : M) = x
  coe_right (x : Z.part) : x ∈ neck.right.source → (neck.right x : M) = x
  isStraight (S : Slab r) {t : ℝ} (ht : 0 ≤ t) (x : X.part) :
    IsStraight ((neck.longer S t).toFun x * metric.toFun x)

variable {Λ Λ' Λ'' : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ']
  [NormedSpace ℝ Λ'] [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ'']

/-- **Complete families** of equations on a part, which are cylindrical from the time `c` on.  Near
the walls the metric is always the same. -/
structure IsComplete (X : WallPart w ε) (P : Family X.bundle Λ) (c : ℝ) : Prop where
  isIn : P.IsIn X.ends X.late (X.ends.wallData 1 {x | ∃ k, (x : M) ∈ (w k).core})
  isCylindricalAfter : P.IsCylindricalAfter X.ends c
  isComplete : P.IsComplete X.ends

/-- When the distance `t` to a face is large, the family `P` is joined from `P'` and `P''` in the
neck, which has become longer by `t`. -/
def Neck.IsJoinedAlong {X : WallPart w ε} {Y : WallPart w₁ ε₁} {Z : WallPart w₂ ε₂}
    {K : SliceDatum (𝓡 3)} {u : Wall F K r} {N' : κ' → SliceDatum (𝓡 3)}
    {N'' : κ'' → SliceDatum (𝓡 3)} {ε' : κ' → ℝ} {ε'' : κ'' → ℝ} {i : κ' ⊕ κ'' ≃ κ}
    {i₁ : Unit ⊕ κ' ≃ κ₁} {i₂ : Unit ⊕ κ'' ≃ κ₂} (n : X.Neck Y Z u N' N'' ε' ε'' i i₁ i₂)
    (S : Slab r) (P : Family X.bundle Λ) (P' : Family Y.bundle Λ') (P'' : Family Z.bundle Λ'')
    (e : ((Λ' × Λ'') × ℝ) ≃L[ℝ] Λ) (g : Λ' × Λ'' → ℝ) : Prop :=
  ∃ t₀, ∀ t, t₀ ≤ t → ∀ l' l'', n.neck.IsJoinedTimes (n.neck.longer S t)
    (P.inFrames X.ends n.metric_eq_one) (faceMap e g t (l', l'')) P' l' P'' l''

end Neck

end WallPart

variable {N N' N'' : FloerSlice}

/-- **The part between two walls**, with coherent orientations. -/
structure Passage (w : Wall F N.datum r) (w' : Wall F N'.datum r) extends
    WallPart (N := slice (fun _ : Unit => N) fun _ : Unit => N') (Sum.rec (fun _ => w) fun _ => w')
      (endSign Unit Unit) where
  /-- The orientations. -/
  signs : SignSystem ends late (fun _ => 0) fun _ => 0

namespace Passage

variable {w : Wall F N.datum r} {w' : Wall F N'.datum r} {w'' : Wall F N''.datum r}

/-- The numbers of solutions of a complete family. -/
def number {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    (p : Passage w w') {P : Family p.bundle Λ} {c : ℝ} (h : p.IsComplete P c) (x : N.Generator)
    (y : N'.Generator) : ℤ :=
  p.signs.number h.isIn.toIsOver univ (limits (fun _ => x) fun _ => y)

/-- The neck at a wall in a passage, between two shorter passages. -/
abbrev Neck (p : Passage w w'') (a : Passage w w') (b : Passage w' w'') : Type :=
  p.toWallPart.Neck a.toWallPart b.toWallPart w' (fun _ : Unit => N.datum)
    (fun _ : Unit => N''.datum) (fun _ => -1) (fun _ => 1) (Equiv.refl _) (Equiv.sumComm Unit Unit)
    (Equiv.refl _)

/-- **The signs of a neck** which has become longer by `t`: the orientations for joined families are
the products of those on both sides, with this sign. -/
def Neck.IsSign {p : Passage w w''} {a : Passage w w'} {b : Passage w' w''} (n : p.Neck a b)
    (S : Slab r) (χ : ℝ≥0 → ℤˣ) : Prop :=
  ∃ σ : SignSystem (p.ends.inFrames n.metric_eq_one) (p.late.inFrames p.ends n.metric_eq_one)
    (fun _ => 0) (fun _ => 0), σ.IsInFrames n.metric_eq_one p.signs ∧
      LongNeck.IsNeckSign n.joinsEnds n.hasOuterEnds S atTop (fun t : ℝ≥0 => t.2)
        (incomingFirst σ n.isReindexed_outerEnds) (outgoingFirst a.signs n.isReindexed_leftEnds)
        (incomingFirst b.signs n.isReindexed_rightEnds) fun t => χ t

end Passage

end FurtherProofs.Orbifold
