/-
The matchings of a cube of circles with a triangle and the changes of labels.
-/
import Canon.Lemmas.KhovanovR3.TriangleReduced
import Canon.Lemmas.KhovanovR3.CubePullback
import Canon.Lemmas.Khovanov.CubeEquivariant

/-!
# Label changes and the matchings of a triangle

The change of the label of the circle through a point off the triangle
(`KhovanovB.CubeDegree.flip`) respects the matchings of a cube of circles with a triangle
(`KhovanovR3.IsTriangleMatching`): it permutes the sources of the matched pairs, their targets
and the remaining generators.  For a pair of cubes that agree off their triangles, the changes
of the label at a common point in the two cubes correspond under the bijection of the remaining
generators.

## Main results

* `KhovanovR3.SmallLift.flip`: changing the label at a point off the small circle in a generator
  and in its lift.
* `KhovanovR3.GenMatches.flip`: changing the label at a common point in two corresponding
  generators.
* `KhovanovR3.IsTriangleMatching.flip_src`, `KhovanovR3.IsTriangleMatching.flip_tgt`,
  `KhovanovR3.IsTriangleMatching.flip_rest`: the change of a label on the three families of
  generators of a matching.
* `KhovanovR3.push_flip`: the change of a label in a cube with relabelled crossings.
-/

namespace KhovanovR3

open Function ReidemeisterII KhovanovB KhovanovB.CubeCommutes KhovanovB.CubeFace

section Lift

variable {n : ℕ} {X : Type*} {Circ : (Fin n → Bool) → Type*} [∀ s, DecidableEq (Circ s)]
  {circ : ∀ s, X → Circ s} {W : Set X}

/-- Changing the label of the circle through a point off the small circle, in a generator and
in a lift of it over a state with the small circle, gives a generator and a lift of it with the
same label on the small circle. -/
theorem SmallLift.flip {v : Bool} {C F : Gen Circ} (hA : Absorbs (circ F.1) (circ C.1) W)
    (h : SmallLift circ W v C F) {z : X} (hz : z ∉ W) :
    SmallLift circ W v (CubeDegree.flip circ z C) (CubeDegree.flip circ z F) := by
  obtain ⟨sC, lC⟩ := C
  obtain ⟨sF, lF⟩ := F
  obtain ⟨h1, h2⟩ := h
  dsimp only at h1 h2 hA
  refine ⟨fun w hw => ?_, fun x hx => ?_⟩
  · show update lF (circ sF z) (!lF (circ sF z)) (circ sF w) = v
    rw [update_of_ne fun hc => hz ((hA.small w hw z).1 hc), h1 w hw]
  · show update lF (circ sF z) (!lF (circ sF z)) (circ sF x) =
      update lC (circ sC z) (!lC (circ sC z)) (circ sC x)
    by_cases hxz : circ sF x = circ sF z
    · rw [hxz, (hA.same x hx z hz).2 hxz, update_self, update_self, h2 z hz]
    · rw [update_of_ne hxz, update_of_ne fun hc => hxz ((hA.same x hx z hz).1 hc), h2 x hx]

end Lift

section Matches

variable {n n' : ℕ} {X X' Y : Type*} {Circ : (Fin n → Bool) → Type*}
  {Circ' : (Fin n' → Bool) → Type*} [∀ s, DecidableEq (Circ s)] [∀ s, DecidableEq (Circ' s)]
  {circ : ∀ s, X → Circ s} {circ' : ∀ s, X' → Circ' s} {φ : Y → X} {φ' : Y → X'}

/-- Changing the label of the circle through a common point in two corresponding generators of
two cubes gives corresponding generators. -/
theorem GenMatches.flip {x : Gen Circ} {x' : Gen Circ'} (h : GenMatches φ φ' circ circ' x x')
    (y : Y) :
    GenMatches φ φ' circ circ' (CubeDegree.flip circ (φ y) x)
      (CubeDegree.flip circ' (φ' y) x') := by
  obtain ⟨s, l⟩ := x
  obtain ⟨s', l'⟩ := x'
  obtain ⟨h1, h2⟩ := h
  dsimp only at h1 h2
  refine ⟨h1, fun y' => ?_⟩
  show update l' (circ' s' (φ' y)) (!l' (circ' s' (φ' y))) (circ' s' (φ' y')) =
    update l (circ s (φ y)) (!l (circ s (φ y))) (circ s (φ y'))
  by_cases hy : circ s (φ y') = circ s (φ y)
  · rw [hy, (h1.iff y' y).1 hy, update_self, update_self, h2 y]
  · rw [update_of_ne hy, update_of_ne fun hc => hy ((h1.iff y' y).2 hc), h2 y']

end Matches

section Matching

variable {n : ℕ} {X : Type*} {Circ : (Fin n → Bool) → Type*} [∀ s, DecidableEq (Circ s)]
  {circ : ∀ s, X → Circ s} {p q : Fin n → X} {k₁ k₂ k₃ : Fin n} {b₃ : Bool} {W : Set X}
  {e : (Src Circ k₁ k₂ k₃ b₃ ⊕ Tgt Circ k₁ k₂ k₃ b₃) ⊕
    (Src Circ k₁ k₂ k₃ b₃ ⊕ Tgt Circ k₁ k₂ k₃ b₃) ⊕ Rest Circ k₁ k₂ k₃ b₃ ≃ Gen Circ}

/-- The change of the label of the circle through a point, as a permutation of the sources of
the first matching of a triangle. -/
def flipSrc (circ : ∀ s, X → Circ s) (k₁ k₂ k₃ : Fin n) (b₃ : Bool) (z : X) :
    Equiv.Perm (Src Circ k₁ k₂ k₃ b₃) :=
  (CubeDegree.flipPerm circ z).subtypePerm fun _ => Iff.rfl

/-- The change of the label of the circle through a point, as a permutation of the targets of
the second matching of a triangle. -/
def flipTgt (circ : ∀ s, X → Circ s) (k₁ k₂ k₃ : Fin n) (b₃ : Bool) (z : X) :
    Equiv.Perm (Tgt Circ k₁ k₂ k₃ b₃) :=
  (CubeDegree.flipPerm circ z).subtypePerm fun _ => Iff.rfl

/-- The change of the label of the circle through a point, as a permutation of the generators
that the matchings of a triangle leave over. -/
def flipRest (circ : ∀ s, X → Circ s) (k₁ k₂ k₃ : Fin n) (b₃ : Bool) (z : X) :
    Equiv.Perm (Rest Circ k₁ k₂ k₃ b₃) :=
  (CubeDegree.flipPerm circ z).subtypePerm fun _ => Iff.rfl

/-- **Label changes and the sources of the matched pairs.**  Changing the label of the circle
through a point off the triangle carries the source of a matched pair to the source of a matched
pair. -/
theorem IsTriangleMatching.flip_src (hM : IsTriangleMatching circ k₁ k₂ k₃ b₃ W e)
    (hT : IsTriangleCube circ p q k₁ k₂ k₃ b₃ W) {z : X} (hz : z ∉ W)
    (k : Src Circ k₁ k₂ k₃ b₃ ⊕ Tgt Circ k₁ k₂ k₃ b₃) :
    CubeDegree.flip circ z (e (Sum.inl k)) =
      e (Sum.inl (Equiv.sumCongr (flipSrc circ k₁ k₂ k₃ b₃ z) (flipTgt circ k₁ k₂ k₃ b₃ z) k)) := by
  rcases k with T | T
  · show CubeDegree.flip circ z (e (Sum.inl (Sum.inl T))) =
      e (Sum.inl (Sum.inl (flipSrc circ k₁ k₂ k₃ b₃ z T)))
    rw [hM.src T, hM.src]
    rfl
  · show CubeDegree.flip circ z (e (Sum.inl (Sum.inr T))) =
      e (Sum.inl (Sum.inr (flipTgt circ k₁ k₂ k₃ b₃ z T)))
    obtain ⟨hG, hK⟩ := hM.tgtLift T
    obtain ⟨hG', hK'⟩ := hM.tgtLift (flipTgt circ k₁ k₂ k₃ b₃ z T)
    obtain ⟨h1, h2, h3⟩ := hM.tgtLift_state hT T
    have hTs : T.1.1 = update (e (Sum.inl (Sum.inr T))).1 k₂ true := by
      rw [hG]
      exact (update_update_of_eq T.2.2.1 false).symm
    have hA : Absorbs (circ (e (Sum.inl (Sum.inr T))).1) (circ T.1.1) W := by
      rw [hTs]
      exact hT.absorbs₂ h1 h2 h3
    exact SmallLift.unique_fine hT.surj (hK.flip hA hz) hK' (hG.trans hG'.symm)

/-- **Label changes and the targets of the matched pairs.**  Changing the label of the circle
through a point off the triangle carries the target of a matched pair to the target of the
corresponding matched pair. -/
theorem IsTriangleMatching.flip_tgt (hM : IsTriangleMatching circ k₁ k₂ k₃ b₃ W e)
    (hT : IsTriangleCube circ p q k₁ k₂ k₃ b₃ W) {z : X} (hz : z ∉ W)
    (k : Src Circ k₁ k₂ k₃ b₃ ⊕ Tgt Circ k₁ k₂ k₃ b₃) :
    CubeDegree.flip circ z (e (Sum.inr (Sum.inl k))) =
      e (Sum.inr (Sum.inl
        (Equiv.sumCongr (flipSrc circ k₁ k₂ k₃ b₃ z) (flipTgt circ k₁ k₂ k₃ b₃ z) k))) := by
  rcases k with T | T
  · show CubeDegree.flip circ z (e (Sum.inr (Sum.inl (Sum.inl T)))) =
      e (Sum.inr (Sum.inl (Sum.inl (flipSrc circ k₁ k₂ k₃ b₃ z T))))
    obtain ⟨hF, hL⟩ := hM.srcLift T
    obtain ⟨hF', hL'⟩ := hM.srcLift (flipSrc circ k₁ k₂ k₃ b₃ z T)
    have hA : Absorbs (circ (e (Sum.inr (Sum.inl (Sum.inl T)))).1) (circ T.1.1) W := by
      rw [hF]
      exact hT.absorbs₁ T.2.1 T.2.2.1 T.2.2.2
    exact SmallLift.unique_fine hT.surj (hL.flip hA hz) hL' (hF.trans hF'.symm)
  · show CubeDegree.flip circ z (e (Sum.inr (Sum.inl (Sum.inr T)))) =
      e (Sum.inr (Sum.inl (Sum.inr (flipTgt circ k₁ k₂ k₃ b₃ z T))))
    rw [hM.tgt T, hM.tgt]
    rfl

/-- **Label changes and the remaining generators.**  Changing the label of the circle through a
point carries a generator that the matchings leave over to such a generator. -/
theorem IsTriangleMatching.flip_rest (hM : IsTriangleMatching circ k₁ k₂ k₃ b₃ W e) (z : X)
    (w : Rest Circ k₁ k₂ k₃ b₃) :
    CubeDegree.flip circ z (e (Sum.inr (Sum.inr w))) =
      e (Sum.inr (Sum.inr (flipRest circ k₁ k₂ k₃ b₃ z w))) := by
  rw [hM.rest w, hM.rest]
  rfl

end Matching

section Push

variable {n n' : ℕ} {X' : Type*} (e : Fin n ≃ Fin n') {Circ' : (Fin n' → Bool) → Type*}
  [∀ s, DecidableEq (Circ' s)] (circ' : ∀ s, X' → Circ' s)

/-- Changing the label of the circle through a point commutes with the passage from a cube with
relabelled crossings to the original cube. -/
theorem push_flip (z : X') (x : Gen (pullCirc e Circ')) :
    push e Circ' (CubeDegree.flip (pullCircle e circ') z x) =
      CubeDegree.flip circ' z (push e Circ' x) :=
  rfl

end Push

end KhovanovR3
