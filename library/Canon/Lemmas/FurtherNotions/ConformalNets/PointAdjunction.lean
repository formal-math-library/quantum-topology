/-
Adjunctions between defects of functions.
-/
import Canon.Lemmas.ConformalNet.Dual.DefectIso
import Canon.Lemmas.FurtherNotions.ConformalNets.PointIdentity

/-!
# Adjunctions between defects of functions

Let `A` and `B` be nets of functions on the sets `X` and `Y`. A set `S` with maps to `X` and `Y`
gives a defect from `A` to `B`, the functions on `S`, and also one from `B` to `A`. These two
defects are adjoint to each other in both orders, whatever the maps are. The unit and the counit are
sectors `ℓ²(S)`: they lie on the diagonals of the two fibre products of `S` with itself, which are
the composites of the two defects.

## Main definitions

* `FurtherNotions.ConformalNets.spanDefect`: the defect of a set over `X` and `Y`.
* `FurtherNotions.ConformalNets.spanAdjunction`: its adjunction with the reversed defect.
-/

open ConformalNet ConformalNet.Sector GroupVonNeumann
open ConformalNet.BiInterval (standard)

noncomputable section

namespace FurtherNotions.ConformalNets

variable {A B : Net} {X Y S : Type} [DecidableEq S]
  {a : X → NetPoint A} (hA : IsPointNet a)
  {b : Y → NetPoint B} (hB : IsPointNet b) (w : S → X) (k : S → Y)

/-- The pairs of elements over one point. -/
abbrev Pairs (w : S → X) : Type := {r : S × S // w r.1 = w r.2}

/-- The triples of elements whose first two lie over one point of `Y` and whose last two lie over
one point of `X`. -/
abbrev Triples (w : S → X) (k : S → Y) : Type :=
  {r : S × S × S // k r.1 = k r.2.1 ∧ w r.2.1 = w r.2.2}

/-- The defect of the functions on a set over the points of two nets. -/
abbrev spanDefect (a : X → NetPoint A) (b : Y → NetPoint B) (w : S → X) (k : S → Y) :
    BicolouredNet A B :=
  functionDefect (fun s => a (w s)) fun s => b (k s)

/-- Its points. -/
abbrev spanPoint (a : X → NetPoint A) (b : Y → NetPoint B) (w : S → X) (k : S → Y) (s : S) :
    DefectPoint (spanDefect a b w k) :=
  functionPoint (fun s => a (w s)) (fun s => b (k s)) s

/-- Its composite with the reversed defect, over `B`. -/
def fusionPairs : BicolouredNet.Fusion (spanDefect a b w k) (spanDefect b a k w)
    (spanDefect a a (fun r : Pairs k => w r.1.1) fun r => w r.1.2) :=
  functionFusion (isPointDefect_functionPoint _ _) (isPointDefect_functionPoint _ _) hB
    (j := k) (j' := k) (fun _ => rfl) (fun _ => rfl) (isFibreProduct_subtype k k) (fun _ => rfl)
    fun _ => rfl

/-- The sector from the identity defect to the composite over the first net, on the diagonal. -/
def diagonalUnit (b : Y → NetPoint B) (w : S → X) (k : S → Y) :
    Sector (BicolouredNet.identity B)
      (spanDefect b b (fun r : Pairs w => k r.1.1) fun r => k r.1.2) :=
  pointSector (fun s : S => (b (k s)).identity)
    (fun s => spanPoint b b (fun r : Pairs w => k r.1.1) (fun r => k r.1.2) ⟨(s, s), rfl⟩)
    (fun _ => rfl) fun _ => rfl

/-- The sector from the composite over the second net to the identity defect, on the diagonal. -/
def diagonalCounit (a : X → NetPoint A) (w : S → X) (k : S → Y) :
    Sector (spanDefect a a (fun r : Pairs k => w r.1.1) fun r => w r.1.2)
      (BicolouredNet.identity A) :=
  pointSector
    (fun s => spanPoint a a (fun r : Pairs k => w r.1.1) (fun r => w r.1.2) ⟨(s, s), rfl⟩)
    (fun s : S => (a (w s)).identity) (fun _ => rfl) fun _ => rfl

/-- The triangle identity on a defect of functions. -/
theorem satisfiesTriangle_diagonal :
    BicolouredNet.SatisfiesTriangle (fusionPairs (a := a) hB w k) (fusionPairs (a := b) hA k w)
      (diagonalUnit b w k) (diagonalCounit a w k) := by
  let F := spanDefect a b w k
  have hF : IsPointDefect (spanPoint a b w k) := isPointDefect_functionPoint _ _
  let P := spanDefect a b (fun r : Triples w k => w r.1.1) fun r => k r.1.2.2
  have hP : IsPointDefect (spanPoint a b (fun r : Triples w k => w r.1.1) fun r => k r.1.2.2) :=
    isPointDefect_functionPoint _ _
  let fa : BicolouredNet.Fusion F (BicolouredNet.identity B) F :=
    functionFusion hF hB.identity hB (j := k) (j' := id) (p := id) (q := k) (fun _ => rfl)
      (fun _ => rfl) ⟨fun _ => rfl, fun s y h => ⟨s, ⟨rfl, h⟩, fun _ h => h.1⟩⟩ (fun _ => rfl)
      fun _ => rfl
  let fd : BicolouredNet.Fusion (BicolouredNet.identity A) F F :=
    functionFusion hA.identity hF hA (j := id) (j' := w) (p := w) (q := id) (fun _ => rfl)
      (fun _ => rfl) ⟨fun _ => rfl, fun x s h => ⟨s, ⟨h.symm, rfl⟩, fun _ h => h.2⟩⟩ (fun _ => rfl)
      fun _ => rfl
  let fb : BicolouredNet.Fusion
      (spanDefect a a (fun r : Pairs k => w r.1.1) fun r => w r.1.2) F P :=
    functionFusion (isPointDefect_functionPoint _ _) hF hA (j := fun r : Pairs k => w r.1.2)
      (j' := w) (p := fun r : Triples w k => ⟨(r.1.1, r.1.2.1), r.2.1⟩) (q := fun r => r.1.2.2)
      (fun _ => rfl) (fun _ => rfl)
      ⟨fun r => r.2.2, fun r u h => ⟨⟨(r.1.1, r.1.2, u), r.2, h⟩, ⟨rfl, rfl⟩, fun t ht => by
        obtain ⟨rfl, rfl⟩ := ht
        rfl⟩⟩ (fun _ => rfl) fun _ => rfl
  let fc : BicolouredNet.Fusion F
      (spanDefect b b (fun r : Pairs w => k r.1.1) fun r => k r.1.2) P :=
    functionFusion hF (isPointDefect_functionPoint _ _) hB (j := k)
      (j' := fun r : Pairs w => k r.1.1) (p := fun r : Triples w k => r.1.1)
      (q := fun r => ⟨(r.1.2.1, r.1.2.2), r.2.2⟩) (fun _ => rfl) (fun _ => rfl)
      ⟨fun r => r.2.1, fun s r h => ⟨⟨(s, r.1.1, r.1.2), h, r.2⟩, ⟨rfl, rfl⟩, fun t ht => by
        obtain ⟨rfl, rfl⟩ := ht
        rfl⟩⟩ (fun _ => rfl) fun _ => rfl
  let H : Sector F F := pointSector (spanPoint a b w k) (spanPoint a b w k) (fun _ => rfl)
    fun _ => rfl
  let U₁ : Sector F P := pointSector (fun r : Pairs k => spanPoint a b w k r.1.1)
    (fun r => spanPoint a b (fun r : Triples w k => w r.1.1) (fun r => k r.1.2.2)
      ⟨(r.1.1, r.1.2, r.1.2), r.2, rfl⟩) (fun _ => rfl) fun r => congrArg b r.2
  let U₂ : Sector P F := pointSector (fun r : Pairs w =>
      spanPoint a b (fun r : Triples w k => w r.1.1) (fun r => k r.1.2.2)
        ⟨(r.1.1, r.1.1, r.1.2), rfl, r.2⟩)
    (fun r => spanPoint a b w k r.1.2) (fun r => congrArg a r.2) fun _ => rfl
  refine ⟨F, P, P, F, fa, fb, fc, fd, DefectIso.refl P, H, U₁, U₂, H, H, H, ?_,
    isVacuum_pointSector hF, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine fun I => ⟨fun x => isCoordinates_value.ext fun r => ?_,
      fun x => isCoordinates_value.ext fun r => ?_, fun x => isCoordinates_value.ext fun r => ?_⟩
    · exact (value_restrictDefect _ _ _ r).trans ((value_restrictDefect _ _ x _).trans
        (value_restrictDefect (fun r : Triples w k => spanPoint a b w k r.1.1) _ x r).symm)
    · exact (value_restrictDefect _ _ _ r).trans ((value_restrictDefect _ _ x _).trans
        ((value_restrictDefect _ _ _ r).trans (value_restrictDefect
          (fun r : Pairs w => spanPoint b a k w r.1.1) _ x _)).symm)
    · exact (value_restrictDefect (fun r : Triples w k => spanPoint a b w k r.1.2.2) _ x r).trans
        ((value_restrictDefect _ _ _ r).trans (value_restrictDefect
          (fun r : Pairs w => spanPoint a b w k r.1.2) _ x _)).symm
  · exact isHorizontalFusion_pointSector hB _ _ _ _ (fun _ => rfl) (fun _ => rfl)
      (isFibreProduct_subtype k k)
      (fun r => ⟨fun _ x => value_restrictDefect (spanPoint a b w k) _ x r.1.1, fun I y =>
        (value_restrictDefect (fun s => (b (k s)).identity) _ y r.1.1).trans
          (congrArg (fun z => (b z).identity.character I.rightPart y) r.2)⟩)
      (fun r => ⟨fun _ x => value_restrictDefect (fun r : Triples w k => spanPoint a b w k r.1.1)
        _ x _, fun _ y => value_restrictDefect (fun r : Triples w k =>
          spanPoint b b (fun r : Pairs w => k r.1.1) (fun r => k r.1.2)
            ⟨(r.1.2.1, r.1.2.2), r.2.2⟩) _ y _⟩) _ _
  · exact isHorizontalFusion_pointSector hA _ _ _ _ (fun _ => rfl) (fun _ => rfl)
      (isFibreProduct_subtype w w)
      (fun r => ⟨fun _ x => value_restrictDefect (fun r : Triples w k =>
          spanPoint a a (fun r : Pairs k => w r.1.1) (fun r => w r.1.2)
            ⟨(r.1.1, r.1.2.1), r.2.1⟩) _ x _, fun _ y =>
        value_restrictDefect (fun r : Triples w k => spanPoint a b w k r.1.2.2) _ y _⟩)
      (fun r => ⟨fun I x => (value_restrictDefect (fun s => (a (w s)).identity) _ x r.1.2).trans
          (congrArg (fun z => (a z).identity.character I.leftPart x) r.2.symm),
        fun _ y => value_restrictDefect (spanPoint a b w k) _ y r.1.2⟩) _ _
  · refine isVerticalFusion_of_coordinates (H := U₁) hP (pointCoordinates _ _ _ _)
      (pointCoordinates _ _ _ _) (pointCoordinates _ _ _ _)
      (j := fun r : Pairs k => ⟨(r.1.1, r.1.2, r.1.2), r.2, rfl⟩)
      (j' := fun r : Pairs w => ⟨(r.1.1, r.1.1, r.1.2), rfl, r.2⟩) (p := fun s => ⟨(s, s), rfl⟩)
      (q := fun s => ⟨(s, s), rfl⟩) ⟨fun _ => rfl, fun r t h => ?_⟩ (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) fun _ => rfl
    obtain ⟨⟨s, s'⟩, hs⟩ := r
    obtain ⟨⟨t, t'⟩, ht⟩ := t
    simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨_, ⟨rfl, rfl⟩, fun u hu => congrArg (fun r : Pairs k => r.1.1) hu.1⟩
  · exact isLeftIdentity_pointSector hF (fun s =>
      ⟨fun _ x => value_restrictDefect (fun s => (a (w s)).identity) _ x s,
        fun _ y => value_restrictDefect (spanPoint a b w k) _ y s⟩) _ _
  · exact isRightIdentity_pointSector hF (fun s =>
      ⟨fun _ x => value_restrictDefect (spanPoint a b w k) _ x s,
        fun _ y => value_restrictDefect (fun s => (b (k s)).identity) _ y s⟩) _ _
  · exact isVerticalFusion_of_coordinates hF (pointCoordinates _ _ _ _) (pointCoordinates _ _ _ _)
      (pointCoordinates _ _ _ _) (j := id) (j' := id) (p := id) (q := id)
      ⟨fun _ => rfl, fun s t h => ⟨s, ⟨rfl, h⟩, fun _ h => h.1⟩⟩ (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) fun _ => rfl

/-- The triangle identity on the reversed defect. -/
theorem satisfiesTriangle'_diagonal :
    BicolouredNet.SatisfiesTriangle' (fusionPairs (a := a) hB w k) (fusionPairs (a := b) hA k w)
      (diagonalUnit b w k) (diagonalCounit a w k) := by
  let G := spanDefect b a k w
  have hG : IsPointDefect (spanPoint b a k w) := isPointDefect_functionPoint _ _
  let P := spanDefect b a (fun r : Triples k w => k r.1.1) fun r => w r.1.2.2
  have hP : IsPointDefect (spanPoint b a (fun r : Triples k w => k r.1.1) fun r => w r.1.2.2) :=
    isPointDefect_functionPoint _ _
  let fa : BicolouredNet.Fusion (BicolouredNet.identity B) G G :=
    functionFusion hB.identity hG hB (j := id) (j' := k) (p := k) (q := id) (fun _ => rfl)
      (fun _ => rfl) ⟨fun _ => rfl, fun x s h => ⟨s, ⟨h.symm, rfl⟩, fun _ h => h.2⟩⟩ (fun _ => rfl)
      fun _ => rfl
  let fd : BicolouredNet.Fusion G (BicolouredNet.identity A) G :=
    functionFusion hG hA.identity hA (j := w) (j' := id) (p := id) (q := w) (fun _ => rfl)
      (fun _ => rfl) ⟨fun _ => rfl, fun s y h => ⟨s, ⟨rfl, h⟩, fun _ h => h.1⟩⟩ (fun _ => rfl)
      fun _ => rfl
  let fb : BicolouredNet.Fusion
      (spanDefect b b (fun r : Pairs w => k r.1.1) fun r => k r.1.2) G P :=
    functionFusion (isPointDefect_functionPoint _ _) hG hB (j := fun r : Pairs w => k r.1.2)
      (j' := k) (p := fun r : Triples k w => ⟨(r.1.1, r.1.2.1), r.2.1⟩) (q := fun r => r.1.2.2)
      (fun _ => rfl) (fun _ => rfl)
      ⟨fun r => r.2.2, fun r u h => ⟨⟨(r.1.1, r.1.2, u), r.2, h⟩, ⟨rfl, rfl⟩, fun t ht => by
        obtain ⟨rfl, rfl⟩ := ht
        rfl⟩⟩ (fun _ => rfl) fun _ => rfl
  let fc : BicolouredNet.Fusion G
      (spanDefect a a (fun r : Pairs k => w r.1.1) fun r => w r.1.2) P :=
    functionFusion hG (isPointDefect_functionPoint _ _) hA (j := w)
      (j' := fun r : Pairs k => w r.1.1) (p := fun r : Triples k w => r.1.1)
      (q := fun r => ⟨(r.1.2.1, r.1.2.2), r.2.2⟩) (fun _ => rfl) (fun _ => rfl)
      ⟨fun r => r.2.1, fun s r h => ⟨⟨(s, r.1.1, r.1.2), h, r.2⟩, ⟨rfl, rfl⟩, fun t ht => by
        obtain ⟨rfl, rfl⟩ := ht
        rfl⟩⟩ (fun _ => rfl) fun _ => rfl
  let H : Sector G G := pointSector (spanPoint b a k w) (spanPoint b a k w) (fun _ => rfl)
    fun _ => rfl
  let U₁ : Sector G P := pointSector (fun r : Pairs k => spanPoint b a k w r.1.2)
    (fun r => spanPoint b a (fun r : Triples k w => k r.1.1) (fun r => w r.1.2.2)
      ⟨(r.1.1, r.1.1, r.1.2), rfl, r.2⟩) (fun r => congrArg b r.2.symm) fun _ => rfl
  let U₂ : Sector P G := pointSector (fun r : Pairs w =>
      spanPoint b a (fun r : Triples k w => k r.1.1) (fun r => w r.1.2.2)
        ⟨(r.1.1, r.1.2, r.1.2), r.2, rfl⟩)
    (fun r => spanPoint b a k w r.1.1) (fun _ => rfl) fun r => congrArg a r.2.symm
  refine ⟨G, P, P, G, fa, fb, fc, fd, DefectIso.refl P, H, U₁, U₂, H, H, H, ?_,
    isVacuum_pointSector hG, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine fun I => ⟨fun x => isCoordinates_value.ext fun r => ?_,
      fun x => isCoordinates_value.ext fun r => ?_, fun x => isCoordinates_value.ext fun r => ?_⟩
    · exact (value_restrictDefect _ _ _ r).trans ((value_restrictDefect _ _ x _).trans
        (value_restrictDefect (fun r : Triples k w => spanPoint b a k w r.1.1) _ x r).symm)
    · exact (value_restrictDefect _ _ _ r).trans ((value_restrictDefect _ _ x _).trans
        ((value_restrictDefect _ _ _ r).trans (value_restrictDefect
          (fun r : Pairs k => spanPoint a b w k r.1.1) _ x _)).symm)
    · exact (value_restrictDefect (fun r : Triples k w => spanPoint b a k w r.1.2.2) _ x r).trans
        ((value_restrictDefect _ _ _ r).trans (value_restrictDefect
          (fun r : Pairs k => spanPoint b a k w r.1.2) _ x _)).symm
  · exact isHorizontalFusion_pointSector hB _ _ _ _ (fun _ => rfl) (fun _ => rfl)
      (isFibreProduct_subtype k k)
      (fun r => ⟨fun I x => (value_restrictDefect (fun s => (b (k s)).identity) _ x r.1.2).trans
          (congrArg (fun z => (b z).identity.character I.leftPart x) r.2.symm),
        fun _ y => value_restrictDefect (spanPoint b a k w) _ y r.1.2⟩)
      (fun r => ⟨fun _ x => value_restrictDefect (fun r : Triples k w =>
          spanPoint b b (fun r : Pairs w => k r.1.1) (fun r => k r.1.2)
            ⟨(r.1.1, r.1.2.1), r.2.1⟩) _ x _, fun _ y =>
        value_restrictDefect (fun r : Triples k w => spanPoint b a k w r.1.2.2) _ y _⟩) _ _
  · exact isHorizontalFusion_pointSector hA _ _ _ _ (fun _ => rfl) (fun _ => rfl)
      (isFibreProduct_subtype w w)
      (fun r => ⟨fun _ x => value_restrictDefect (fun r : Triples k w => spanPoint b a k w r.1.1)
        _ x _, fun _ y => value_restrictDefect (fun r : Triples k w =>
          spanPoint a a (fun r : Pairs k => w r.1.1) (fun r => w r.1.2)
            ⟨(r.1.2.1, r.1.2.2), r.2.2⟩) _ y _⟩)
      (fun r => ⟨fun _ x => value_restrictDefect (spanPoint b a k w) _ x r.1.1, fun I y =>
        (value_restrictDefect (fun s => (a (w s)).identity) _ y r.1.1).trans
          (congrArg (fun z => (a z).identity.character I.rightPart y) r.2)⟩) _ _
  · refine isVerticalFusion_of_coordinates (K := U₂) hP (pointCoordinates _ _ _ _)
      (pointCoordinates _ _ _ _) (pointCoordinates _ _ _ _)
      (j := fun r : Pairs k => ⟨(r.1.1, r.1.1, r.1.2), rfl, r.2⟩)
      (j' := fun r : Pairs w => ⟨(r.1.1, r.1.2, r.1.2), r.2, rfl⟩) (p := fun s => ⟨(s, s), rfl⟩)
      (q := fun s => ⟨(s, s), rfl⟩) ⟨fun _ => rfl, fun r t h => ?_⟩ (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) fun _ => rfl
    obtain ⟨⟨s, s'⟩, hs⟩ := r
    obtain ⟨⟨t, t'⟩, ht⟩ := t
    simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨_, ⟨rfl, rfl⟩, fun u hu => congrArg (fun r : Pairs k => r.1.1) hu.1⟩
  · exact isLeftIdentity_pointSector hG (fun s =>
      ⟨fun _ x => value_restrictDefect (fun s => (b (k s)).identity) _ x s,
        fun _ y => value_restrictDefect (spanPoint b a k w) _ y s⟩) _ _
  · exact isRightIdentity_pointSector hG (fun s =>
      ⟨fun _ x => value_restrictDefect (spanPoint b a k w) _ x s,
        fun _ y => value_restrictDefect (fun s => (a (w s)).identity) _ y s⟩) _ _
  · exact isVerticalFusion_of_coordinates hG (pointCoordinates _ _ _ _) (pointCoordinates _ _ _ _)
      (pointCoordinates _ _ _ _) (j := id) (j' := id) (p := id) (q := id)
      ⟨fun _ => rfl, fun s t h => ⟨s, ⟨rfl, h⟩, fun _ h => h.1⟩⟩ (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) fun _ => rfl

/-- **A defect of functions is adjoint to the reversed defect.** -/
def spanAdjunction : BicolouredNet.Adjunction (spanDefect a b w k) (spanDefect b a k w) where
  compFG := _
  compGF := _
  fusionFG := fusionPairs hB w k
  fusionGF := fusionPairs hA k w
  unit := diagonalUnit b w k
  counit := diagonalCounit a w k
  triangle := satisfiesTriangle_diagonal hA hB w k
  triangle' := satisfiesTriangle'_diagonal hA hB w k

end FurtherNotions.ConformalNets
