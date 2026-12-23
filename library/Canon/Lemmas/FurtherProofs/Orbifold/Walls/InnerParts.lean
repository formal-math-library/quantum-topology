/-
Parts between walls which lie in other ones.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.ExistsNeck
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.SmallerParts

/-!
# Inner parts

A wall in a part between other walls bounds an inner part.  The part outside of it is joined to the
inner one at a neck.

## Main definition

* `FurtherProofs.Orbifold.WallPart.Inner X I`: the part `I` lies in the part `X`.

## Main results

* `FurtherProofs.Orbifold.WallPart.nonempty_inside`: inner parts exist.
* `FurtherProofs.Orbifold.WallPart.nonempty_inner`: so do the parts outside of them.
-/

open scoped Manifold
open Set Function

namespace FurtherProofs.Orbifold

variable {M : Type} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {F : QuaternionBundle T} {r : ℝ} {κ : Type} {N : κ → SliceDatum (𝓡 3)}
  {w : ∀ k, Wall F (N k) r} {ε : κ → ℝ} {H : SliceDatum (𝓡 3)} {v : Wall F H r}

namespace WallPart

/-- The part `I`, which ends at the wall `v`, lies in the part `X`. -/
structure Inner (X : WallPart w ε) (I : WallPart (fun _ : Unit => v) fun _ => 1) where
  /-- The part outside of the wall `v`. -/
  outside : WallPart (N := Sum.elim (fun _ : Unit => H) N) (Sum.rec (fun _ => v) w)
    (Sum.elim (fun _ => -1) ε)
  /-- The neck at this wall. -/
  neck : X.Neck I outside v Empty.elim N Empty.elim ε (Equiv.emptySum _ _) (Equiv.sumEmpty _ _)
    (Equiv.refl _)

variable [T2Space M] [Nonempty H.Slice]

/-- **The part inside of a wall** exists. -/
theorem nonempty_inside (X : WallPart w ε) (hr : 0 ≤ r) (hv : ∀ k, v.AreApart (w k) 1 (ε k)) :
    Nonempty (WallPart (fun _ : Unit => v) fun _ => 1) :=
  X.nonempty_of_place _ hr (fun _ => one_mul 1) (fun _ _ h => (h (Subsingleton.elim _ _)).elim)
    (fun _ _ _ h => (h (Subsingleton.elim _ _)).elim) fun k =>
      ⟨(), fun _ hx => .inl ((hv k).place_le hx.le)⟩

/-- **The part outside of an inner one** exists. -/
theorem nonempty_inner [Finite κ] [∀ k, Nonempty (N k).Slice] (X : WallPart w ε)
    (I : WallPart (fun _ : Unit => v) fun _ => 1) (hr : 0 < r)
    (hv : ∀ k, v.AreApart (w k) 1 (ε k)) : Nonempty (X.Inner I) := by
  have h0 : ∀ k, Nonempty (Sum.elim (fun _ : Unit => H) N k).Slice :=
    Sum.rec (fun _ => ‹Nonempty H.Slice›) ‹∀ k, Nonempty (N k).Slice›
  obtain ⟨O⟩ := X.nonempty_of_place (N' := Sum.elim (fun _ : Unit => H) N) (Sum.rec (fun _ => v) w)
    hr.le (ε' := Sum.elim (fun _ : Unit => -1) ε)
    (Sum.rec (fun _ => by norm_num) X.ends.sign_mul_self) (by
      rintro (_ | k) (_ | l) hkl
      exacts [(hkl rfl).elim, (hv l).disjoint_core, (hv k).disjoint_core.symm,
        X.isPiece.disjoint_core fun h => hkl (congrArg _ h)]) (by
      rintro (_ | k) (_ | l) x hkl hx
      exacts [(hkl rfl).elim, (hv l).place_le_of_mem_core hx, (hv k).symm.place_le_of_mem_core hx,
        X.isPiece.place_le (fun h => hkl (congrArg _ h)) hx]) fun k => ⟨.inr k, fun _ _ => .inr rfl⟩
  obtain ⟨n⟩ := nonempty_neck X I O (u := v) hr (N' := Empty.elim) (N'' := N) (ε' := Empty.elim)
    (ε'' := ε) (i := Equiv.emptySum _ _) (i₁ := Equiv.sumEmpty _ _) (i₂ := Equiv.refl _)
    (Sum.rec (fun k => k.elim) fun _ => rfl) (Sum.rec (fun k => k.elim) fun _ => rfl)
    (Sum.rec (fun _ => rfl) fun k => k.elim) (Sum.rec (fun _ => rfl) fun k => k.elim)
    (Sum.rec (fun _ => rfl) fun _ => rfl) (Sum.rec (fun _ => rfl) fun _ => rfl) .rfl
    (fun k => k.elim) .rfl (fun _ => .rfl) (fun k => k.elim) hv
  exact ⟨⟨O, n⟩⟩

end WallPart

end FurtherProofs.Orbifold
