/-
The parts of a four-orbifold between the walls of a cube.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.ExistsNeck
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.SmallerParts
import Canon.Lemmas.FurtherProofs.SingularCube.ChangeFaces

/-!
# The parts of a cube

The links of a cube lie along walls of one four-orbifold, and between two links there are changes in
balls.  There is another wall round each two successive changes in the same ball.  These walls cut
the orbifold into parts.

## Main definition

* `FurtherProofs.Orbifold.CubeParts K J`: the parts between the walls of a cube, and the necks
  between them.

## Main results

* `FurtherProofs.Orbifold.CubeParts.exists_passage_eq`,
  `FurtherProofs.Orbifold.CubeParts.exists_inside_eq`: **the parts of a cube exist**.
* `FurtherProofs.Orbifold.CubeParts.nonempty_neck_before`,
  `FurtherProofs.Orbifold.CubeParts.nonempty_neck_after`: necks outside of the wall round two
  changes.
-/

open scoped Manifold Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold

open Bordism
open SingularCube (HappenBetween tower)

variable {n m : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {F : QuaternionBundle T} {r : ℝ} {S : (Fin n → Fin (m + 2)) → FloerSlice}
  {H : Fin n × Fin m → FloerSlice}

/-- **The parts of a cube.**  The link `v` lies along the wall `K v`, and the wall `J z` is round
the two successive changes `z` in one ball. -/
structure CubeParts (K : ∀ v, Wall F (S v).datum r) (J : ∀ z, Wall F (H z).datum r) where
  /-- The part between two links. -/
  passage ⦃v u : Fin n → Fin (m + 2)⦄ : u < v → Passage (K v) (K u)
  /-- The neck at the link `w`. -/
  neck ⦃v w u : Fin n → Fin (m + 2)⦄ (h : u < w) (h' : w < v) :
    (passage (h.trans h')).Neck (passage h') (passage h)
  /-- The part inside of the wall round two changes. -/
  inside (z : Fin n × Fin m) : WallPart (fun _ : Unit => J z) fun _ => 1
  /-- The part outside of this wall, between two links. -/
  outside ⦃z : Fin n × Fin m⦄ ⦃v u : Fin n → Fin (m + 2)⦄ : HappenBetween z v u →
    WallPart (N := Sum.elim (fun _ : Unit => (H z).datum) (slice (fun _ : Unit => S v)
      fun _ : Unit => S u)) (Sum.rec (fun _ => J z) (Sum.rec (fun _ => K v) fun _ => K u))
      (Sum.elim (fun _ => -1) (endSign Unit Unit))
  /-- The neck at this wall. -/
  pairNeck ⦃z : Fin n × Fin m⦄ ⦃v u : Fin n → Fin (m + 2)⦄ (h : HappenBetween z v u) :
    (passage h.lt).toWallPart.Neck (inside z) (outside h) (J z) Empty.elim
      (slice (fun _ : Unit => S v) fun _ : Unit => S u) Empty.elim (endSign Unit Unit)
      (Equiv.emptySum _ _) (Equiv.sumEmpty _ _) (Equiv.refl _)

namespace CubeParts

variable {K : ∀ v, Wall F (S v).datum r} {J : ∀ z, Wall F (H z).datum r}

section AreApart

variable (X : CubeParts K J) {z : Fin n × Fin m} {v w u : Fin n → Fin (m + 2)}
include X

theorem areApart_left (h₁ : u < w) (h₂ : w < v) : (K v).AreApart (K w) 1 1 := by
  have h : (K w).AreApart (K v) (-1) (-1) := (X.neck h₁ h₂).areApart_left ()
  have h' := h.symm
  rwa [neg_neg] at h'

theorem areApart_right (h₁ : u < w) (h₂ : w < v) : (K w).AreApart (K u) 1 1 :=
  (X.neck h₁ h₂).areApart_right ()

/-- The wall round two changes lies after the first link. -/
theorem areApart_first (hz : HappenBetween z v u) : (J z).AreApart (K v) 1 (-1) :=
  (X.pairNeck hz).areApart_right (.inl ())

/-- The wall round two changes lies before the last link. -/
theorem areApart_last (hz : HappenBetween z v u) : (J z).AreApart (K u) 1 1 :=
  (X.pairNeck hz).areApart_right (.inr ())

end AreApart

section OuterNecks

/-- The exchange of the first two of three ends. -/
def swapFirst : Unit ⊕ Unit ⊕ Unit ≃ Unit ⊕ Unit ⊕ Unit :=
  (Equiv.sumAssoc _ _ _).symm.trans
    (((Equiv.sumComm _ _).sumCongr (.refl _)).trans (Equiv.sumAssoc _ _ _))

variable (X : CubeParts K J) (hr : 0 < r) {z : Fin n × Fin m} {v w u : Fin n → Fin (m + 2)}
  (h₁ : u < w) (h₂ : w < v) (hz : HappenBetween z v u)
include hr h₁ h₂

/-- **The neck at a link before two changes**, outside of the wall round them. -/
theorem nonempty_neck_before (hz' : HappenBetween z w u) :
    Nonempty ((X.outside hz).Neck (X.passage h₂).toWallPart (X.outside hz') (K w)
      (fun _ : Unit => (S v).datum)
      (Sum.elim (fun _ : Unit => (H z).datum) fun _ : Unit => (S u).datum) (fun _ => -1)
      (Sum.elim (fun _ => -1) fun _ => 1) swapFirst (Equiv.sumComm Unit Unit) swapFirst) := by
  have (w) : Nonempty (S w).datum.Slice := (S w).connectedSpace.toNonempty
  refine WallPart.nonempty_neck _ _ _ hr
    (Sum.rec (fun _ => rfl) (Sum.rec (fun _ => rfl) fun _ => rfl))
    (Sum.rec (fun _ => rfl) (Sum.rec (fun _ => rfl) fun _ => rfl))
    (Sum.rec (fun _ => rfl) fun _ => rfl) (Sum.rec (fun _ => rfl) fun _ => rfl)
    (Sum.rec (fun _ => rfl) (Sum.rec (fun _ => rfl) fun _ => rfl))
    (Sum.rec (fun _ => rfl) (Sum.rec (fun _ => rfl) fun _ => rfl)) .rfl (fun _ => .rfl) .rfl
    (Sum.rec (fun _ => .rfl) fun _ => .rfl) (fun _ => (X.areApart_left h₁ h₂).symm)
    (Sum.rec (fun _ => ?_) fun _ => X.areApart_right h₁ h₂)
  have h := (X.areApart_first hz').symm
  rwa [neg_neg] at h

/-- **The neck at a link after two changes**, outside of the wall round them. -/
theorem nonempty_neck_after (hz' : HappenBetween z v w) :
    Nonempty ((X.outside hz).Neck (X.outside hz') (X.passage h₁).toWallPart (K w)
      (Sum.elim (fun _ : Unit => (H z).datum) fun _ : Unit => (S v).datum)
      (fun _ : Unit => (S u).datum) (Sum.elim (fun _ => -1) fun _ => -1) (fun _ => 1)
      (Equiv.sumAssoc _ _ _) ((Equiv.sumComm _ _).trans (Equiv.sumAssoc _ _ _))
      (Equiv.refl _)) :=
  have (w) : Nonempty (S w).datum.Slice := (S w).connectedSpace.toNonempty
  WallPart.nonempty_neck _ _ _ hr
    (Sum.rec (Sum.rec (fun _ => rfl) fun _ => rfl) fun _ => rfl)
    (Sum.rec (Sum.rec (fun _ => rfl) fun _ => rfl) fun _ => rfl)
    (Sum.rec (fun _ => rfl) (Sum.rec (fun _ => rfl) fun _ => rfl))
    (Sum.rec (fun _ => rfl) (Sum.rec (fun _ => rfl) fun _ => rfl))
    (Sum.rec (fun _ => rfl) fun _ => rfl) (Sum.rec (fun _ => rfl) fun _ => rfl) .rfl
    (Sum.rec (fun _ => .rfl) fun _ => .rfl) .rfl (fun _ => .rfl)
    (Sum.rec (fun _ => (X.areApart_last hz').symm) fun _ => (X.areApart_left h₁ h₂).symm)
    fun _ => X.areApart_right h₁ h₂

end OuterNecks

/-- The part between two walls and outside of a third one. -/
private theorem nonempty_outside {N N' N'' : FloerSlice} {w : Wall F N.datum r}
    {w' : Wall F N'.datum r} {j : Wall F N''.datum r} (p : Passage w w') (hr : 0 ≤ r)
    (hw : w.AreApart w' 1 1) (hj : j.AreApart w 1 (-1)) (hj' : j.AreApart w' 1 1) :
    Nonempty (WallPart (N := Sum.elim (fun _ : Unit => N''.datum) (slice (fun _ : Unit => N)
      fun _ : Unit => N')) (Sum.rec (fun _ => j) (Sum.rec (fun _ => w) fun _ => w'))
      (Sum.elim (fun _ => -1) (endSign Unit Unit))) := by
  have h0 (k) : Nonempty (Sum.elim (fun _ : Unit => N''.datum) (slice (fun _ : Unit => N)
      fun _ : Unit => N') k).Slice := by
    obtain _ | _ | _ := k
    exacts [N''.connectedSpace.toNonempty, N.connectedSpace.toNonempty,
      N'.connectedSpace.toNonempty]
  refine p.toWallPart.nonempty_of_place _ hr (Sum.rec (fun _ => by norm_num) (Sum.rec
    (fun _ => by norm_num [endSign]) fun _ => by norm_num [endSign])) ?_ ?_
    fun k => ⟨.inr k, fun x _ => .inr ?_⟩
  · rintro (_ | _ | _) (_ | _ | _) h
    exacts [(h rfl).elim, hj.disjoint_core, hj'.disjoint_core, hj.disjoint_core.symm, (h rfl).elim,
      hw.disjoint_core, hj'.disjoint_core.symm, hw.disjoint_core.symm, (h rfl).elim]
  · rintro (_ | _ | _) (_ | _ | _) x h hx
    exacts [(h rfl).elim, hj.place_le_of_mem_core hx, hj'.place_le_of_mem_core hx,
      hj.symm.place_le_of_mem_core hx, (h rfl).elim, hw.place_le_of_mem_core hx,
      hj'.symm.place_le_of_mem_core hx, hw.symm.place_le_of_mem_core hx, (h rfl).elim]
  · rcases k with k | k <;> rfl

section Exists

variable (hr : 0 < r) (hK : ∀ ⦃v u⦄, u < v → (K v).AreApart (K u) 1 1)
  (hJ : ∀ z, ∀ v ∈ tower (m + 1) z.1, (z.2 : ℕ) + 2 ≤ v z.1 → (J z).AreApart (K v) 1 (-1))
  (hJ' : ∀ z, ∀ v ∈ tower (m + 1) z.1, (v z.1 : ℕ) ≤ z.2 → (J z).AreApart (K v) 1 1)
  (I : ∀ z, WallPart (fun _ : Unit => J z) fun _ => 1)
include hr hK hJ hJ'

/-- **The parts of a cube exist**, with given parts between the links and inside of the walls round
two changes. -/
theorem exists_passage_eq (p : ∀ ⦃v u⦄, u < v → Passage (K v) (K u)) :
    ∃ X : CubeParts K J, X.passage = p ∧ X.inside = I := by
  let o ⦃z : Fin n × Fin m⦄ ⦃v u : Fin n → Fin (m + 2)⦄ (h : HappenBetween z v u) :=
    (nonempty_outside (p h.lt) hr.le (hK h.lt) (hJ z v h.left_mem h.add_two_le)
      (hJ' z u h.right_mem h.le_snd)).some
  have h1 ⦃z : Fin n × Fin m⦄ ⦃v u : Fin n → Fin (m + 2)⦄ (h : HappenBetween z v u) :
      Nonempty ((p h.lt).toWallPart.Neck (I z) (o h) (J z) Empty.elim
        (slice (fun _ : Unit => S v) fun _ : Unit => S u) Empty.elim (endSign Unit Unit)
        (Equiv.emptySum _ _) (Equiv.sumEmpty _ _) (Equiv.refl _)) :=
    have := (H z).connectedSpace.toNonempty
    WallPart.nonempty_neck _ _ _ hr (Sum.rec (fun k => k.elim) fun _ => rfl)
      (Sum.rec (fun k => k.elim) fun _ => rfl) (Sum.rec (fun _ => rfl) fun k => k.elim)
      (Sum.rec (fun _ => rfl) fun k => k.elim) (Sum.rec (fun _ => rfl) fun _ => rfl)
      (Sum.rec (fun _ => rfl) fun _ => rfl) .rfl (fun k => k.elim) .rfl (fun _ => .rfl)
      (fun k => k.elim) (Sum.rec (fun _ => hJ z v h.left_mem h.add_two_le)
        fun _ => hJ' z u h.right_mem h.le_snd)
  exact ⟨⟨p, fun v w u h h' => ((p (h.trans h')).nonempty_neck (p h') (p h) hr (hK h') (hK h)).some,
    I, o, fun z v u h => (h1 h).some⟩, rfl, rfl⟩

/-- **The parts of a cube exist**, with given parts inside of the walls round two changes. -/
theorem exists_inside_eq
    (hKc : ∀ ⦃v u⦄, u < v → IsCompact {x | 0 ≤ (K v).place x ∧ (K u).place x ≤ 0})
    (hKV : ∀ ⦃v u⦄, u < v → ∀ V : Set M, (∀ x, -(r + 3) < (K v).place x →
      (K u).place x < r + 3 → IsClopenOnStratumAt (𝓘(ℝ, ℝ).prod (𝓡 3)) V x) →
        (∃ x ∈ V, -(r + 3) < (K v).place x ∧ (K u).place x < r + 3) →
          ∃ x ∈ V, -(r + 3) < (K v).place x ∧ (K u).place x < r + 3 ∧
            ((K v).place x < r + 3 ∨ -(r + 3) < (K u).place x)) :
    ∃ X : CubeParts K J, X.inside = I := by
  obtain ⟨X, -, hX⟩ := exists_passage_eq hr hK hJ hJ' I fun v u h =>
    (Passage.nonempty hr.le (hK h) (hKc h) (hKV h)).some
  exact ⟨X, hX⟩

end Exists

end CubeParts

end FurtherProofs.Orbifold
