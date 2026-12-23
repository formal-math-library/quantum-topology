/-
Holes which are replaced without changing numbers of solutions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.MovedHole
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Stacks

/-!
# Replacing holes

The holes of a cylinder are given by a function.  They can be replaced by those of another function
if for every twisted space which contains the cylinder with the first holes there is one with the
second holes, so that the numbers with insertions before the holes are proportional.

## Main definitions

* `FurtherProofs.PropertyP.HoledCylinder.number`: numbers with insertions before the time zero.
* `FurtherProofs.PropertyP.HoledCylinder.Replaces n C F F'`: the holes given by `F` can be
  replaced by those given by `F'`.

## Main results

* `FurtherProofs.PropertyP.HoledCylinder.Replaces.trans`
* `FurtherProofs.PropertyP.IsStack.isReplaceable_of_replaces`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

namespace HoledCylinder

instance (C : HoledCylinder) [CompactSpace C] {F : ℝ × C → ℂ}
    {hF : ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ F C.region} : CompactSpace (C.withHole F hF) :=
  inferInstanceAs (CompactSpace C)

/-- There is no hole before the time zero. -/
def IsClear (C : HoledCylinder) : Prop := ∀ t ∈ Ioo (-1 : ℝ) 0, ∀ y, (t, y) ∈ C.part

/-- Places before the time zero, at fibres over `-1` of the maps in the list `w`. -/
def earlyPlaces {C : HoledCylinder} [CompactSpace C] (h : C.IsClear) {X : TwistedSpace}
    {j : C.piece → X.toPiece} (hj : Piece.IsPart j) (w : List {E : C → ℂ // IsCircleMap E}) :
    List (Place X.toPiece) :=
  ((C.slab (neg_one_lt_zero (R := ℝ)) h).map hj).places 0
    (w.map fun E => ⟨_, (C.isAngle_slab _ _ E.2).map hj⟩)

/-- The number of a twisted space with insertions before the time zero, at fibres over `-1` of the
maps in the list `w`, and at the places in the list `l`. -/
def number {C : HoledCylinder} [CompactSpace C] (h : C.IsClear) (n : Counting) {v : C → ℍ[ℝ]}
    {X : TwistedSpace} {j : C.piece → X.toPiece} (hj : C.IsIn v X j) (l : List (Place X.toPiece))
    (w : List {E : C → ℂ // IsCircleMap E}) : ℤ :=
  n X (earlyPlaces h hj.isPart w ++ l)

/-- **The holes given by `F` can be replaced by those given by `F'`**, so that the numbers with
insertions before the time zero are proportional. -/
def Replaces (n : Counting) (C : HoledCylinder) [CompactSpace C] (F F' : ℝ × C → ℂ) : Prop :=
  ∀ (hF : ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ F C.region) (h : (C.withHole F hF).IsClear)
    {v : C → ℍ[ℝ]}, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ v → (∀ y, v y * v y = -1) →
    ∀ {X : TwistedSpace} {j : (C.withHole F hF).piece → X.toPiece}
      (hj : (C.withHole F hF).IsIn v X j) {l : List (Place X.toPiece)}, X.IsConnected →
      IsSeparated l → (∀ p ∈ l, Disjoint p.zeros (range j)) →
      ∃ (hF' : ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ F' C.region)
        (h' : (C.withHole F' hF').IsClear) (X' : TwistedSpace)
        (j' : (C.withHole F' hF').piece → X'.toPiece) (hj' : (C.withHole F' hF').IsIn v X' j')
        (l' : List (Place X'.toPiece)) (c : ℚ), X'.IsConnected ∧ IsSeparated l' ∧
        (∀ p ∈ l', Disjoint p.zeros (range j')) ∧ c ≠ 0 ∧
          ∀ w, (number h' n hj' l' w : ℚ) = c * number h n hj l w

/-- Holes are replaced in several steps. -/
theorem Replaces.trans {n : Counting} {C : HoledCylinder} [CompactSpace C] {F F' F'' : ℝ × C → ℂ}
    (h : C.Replaces n F F') (h' : C.Replaces n F' F'') : C.Replaces n F F'' :=
  fun hF hC v hv hv1 X j hj l hX hl hlj => by
    obtain ⟨hF', hC', X', j', hj', l', c, hX', hl', hlj', hc, h1⟩ := h hF hC hv hv1 hj hX hl hlj
    obtain ⟨hF₂, hC₂, X₂, j₂, hj₂, l₂, d, hX₂, hl₂, hlj₂, hd, h2⟩ :=
      h' hF' hC' hv hv1 hj' hX' hl' hlj'
    exact ⟨hF₂, hC₂, X₂, j₂, hj₂, l₂, d * c, hX₂, hl₂, hlj₂, mul_ne_zero hd hc, fun w =>
      (h2 w).trans ((congrArg (d * ·) (h1 w)).trans (mul_assoc _ _ _).symm)⟩

end HoledCylinder

/-- The holes of a stack are replaced if this is possible for every frame. -/
theorem IsStack.isReplaceable_of_replaces {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]
    {a b : N → ℂ} {L L' : List (ℝ × (N → ℂ))} {n : Counting} (H : IsStack a b L)
    (H' : IsStack a b L') (h : ∀ {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y}
      (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ),
      (H.cylinder hf).Replaces n (stackHole L) (stackHole L')) : H.IsReplaceable n H' := by
  intro f hf v hv hv1 X j hj l hX hl hlj
  obtain ⟨hF', hC', X', j', hj', l', c, h1⟩ := h hf (H.cylinder hf).contMDiffOn_hole
    (fun _ ht y => H.mem_part hf ht y) hv hv1 hj hX hl hlj
  exact ⟨X', j', hj', l', c, h1⟩

end FurtherProofs.PropertyP
