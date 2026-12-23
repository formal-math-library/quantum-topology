import Canon.Lemmas.SharedLemmas.PresentationOperations.Operations
import Canon.Lemmas.SharedLemmas.PresentationOperations.Subfactor
import Canon.Lemmas.GJS.Levels
import Canon.Lemmas.Links.Proofs.PlanarAlgebra.MirrorImage
import Canon.Published.PlanarAlgebra.GradedAlgebra

/-!
# Boxes of a presented planar algebra and its graded space

A planar algebra presented on labelled tangles has boxes of level `k`: the lists of slices that
lead from `k` points to `2 n + k` points. The points above are the left side of the box, and the
points below are its top and its right side. With its points above led around the right to the end,
such a list is an element of degree `n` of the graded space `Published.PlanarAlgebra.GradedBoxes` of
the planar algebra in which tangles are filled with lists of slices.

## Main definitions

* `Published.Links.GradedBoxes.planarAlgebra`: the planar algebra of a presentation.
* `Published.Links.GradedBoxes.gradedBox`: the element of the graded space that belongs to a
  combination of boxes of level `k`.

## Main results

* `Published.Links.GradedBoxes.act_box`: the value of a tangle on lists of slices.
* `Published.Links.GradedBoxes.gradedBox_eq`: lists of slices may be changed by isotopies.
* `Published.Links.GradedBoxes.gradedBox_of_valid`: the points below may be led around instead of
  the points above.
-/

noncomputable section

namespace Published.Links.GradedBoxes

open PlanarAlgebraB PlanarAlgebraB.GJS SharedLemmas.PresentedBoxes
open Published.PlanarAlgebra Published.Links.MirrorImage
open ShadedPlanar (Colour Picture Operations IsSubfactor)

universe u v

variable {L : ℕ → Type u} {P : ℕ → Type v} [∀ k, Ring (P k)] [∀ k, Algebra ℂ (P k)]
  {incl : ∀ k, P k →ₐ[ℂ] P (k + 1)}

/-! ### Tangles filled with lists of slices -/

section Fill

variable {ι : Type} {X : ι → Colour}

/-- The list of slices of a tangle whose discs are filled with lists of slices. The tangle is read
from below and the list from above. -/
def fill (t : ι → List (Slice L)) (w : List (ShadedPlanar.Slice ι)) : List (Slice L) :=
  w.flatMap fun
    | ShadedPlanar.Slice.min p => [Slice.cap p]
    | ShadedPlanar.Slice.max p => [Slice.cup p]
    | ShadedPlanar.Slice.disc p i => (t i).map (Slice.shift p)

/-- The two shadings of the regions between strands agree. -/
theorem shade_eq_shade (s : Bool) (p : ℕ) : ShadedPlanar.shade s p = PlanarAlgebraB.shade s p := by
  induction p with
  | zero => simp [ShadedPlanar.shade, PlanarAlgebraB.shade]
  | succ p ih =>
    show _ = !PlanarAlgebraB.shade s p
    rw [← ih]
    simp [ShadedPlanar.shade, Nat.bodd_succ]

/-- The list of slices of a filled tangle fits between the same numbers of points. -/
theorem valid_fill {t : ι → List (Slice L)}
    (ht : ∀ i, Valid (X i).1 0 (t i) (2 * (X i).2)) {s : Bool} {a b : ℕ}
    {w : List (ShadedPlanar.Slice ι)} (hw : ShadedPlanar.Valid X s a w b) :
    Valid s a (fill t w) b := by
  induction w generalizing a with
  | nil => exact hw
  | cons g w ih =>
    obtain ⟨hg, hw⟩ := hw
    cases g with
    | min p => exact ⟨hg, ih hw⟩
    | max p => exact ⟨hg, ih hw⟩
    | disc p i =>
      obtain ⟨hp, hs⟩ := hg
      refine Valid.append (b := a + 2 * (X i).2) ?_ (ih hw)
      have h := (show Valid (PlanarAlgebraB.shade s p) 0 (t i) (2 * (X i).2) by
        rw [← shade_eq_shade, hs]; exact ht i).shift (a - p)
      exact h.cast (by omega) (by omega)

end Fill

/-! ### The planar algebra of a presentation -/

section PlanarAlgebra

variable (Φ : Presentation ℂ L P incl)

/-- The boxes of a presented planar algebra, by their colours. -/
abbrev Space (c : Colour) : Type u := gr Φ c.1 (2 * c.2)

variable {Φ}

/-- The box of a list of slices without points above: its points below are turned up. -/
def box {s : Bool} {n : ℕ} (t : List (Slice L)) (ht : Valid s 0 t (2 * n)) : Space Φ (s, n) :=
  ⟨boxOf Φ s (halfTurnWord 0 (2 * n) t), boxOf_mem_gr (valid_halfTurn ht)⟩

variable [∀ k, InvolutiveStar (L k)] [∀ k, StarRing (P k)] [∀ k, StarModule ℂ (P k)] {δ : ℝ}
  (h : Std Φ δ)

/-- The planar algebra of a presentation whose lists of slices are read downwards: the mirror image
of the one in which they are read upwards. -/
def planarAlgebra : Operations (Space Φ) := mirror (operations (subfactorCalculus h))

/-- It is a subfactor planar algebra with the loop parameter of the presentation. -/
theorem isSubfactor_planarAlgebra : IsSubfactor (planarAlgebra h) δ :=
  isSubfactor_mirror (isSubfactor_operations (subfactorCalculus h))

/-- The reflection of the box of a list of slices. -/
theorem adjoint_box {s : Bool} {m : ℕ} {t : List (Slice L)} (ht : Valid s 0 t m) :
    adjoint h (boxOf Φ s (halfTurnWord 0 m t)) = boxOf Φ s (starWord t) := by
  have e := adjoint_boxOf h ht.star
  rw [starWord_involutive] at e
  rw [← e, adjoint_adjoint]

/-- The value of a tangle on reflected lists of slices. -/
theorem eval_boxOf {ι : Type} {X : ι → Colour} {t : ι → List (Slice L)}
    (ht : ∀ i, Valid (X i).1 0 (t i) (2 * (X i).2)) {s : Bool} {a b : ℕ}
    {w : List (ShadedPlanar.Slice ι)} (hw : ShadedPlanar.Valid X s a w b) {u : List (Slice L)}
    (hu : Valid s 0 u a) :
    (subfactorCalculus h).eval (c := fun i => (X i).1) (fun i => boxOf Φ (X i).1 (starWord (t i))) w
      (boxOf Φ s (starWord u)) = boxOf Φ s (starWord (u ++ fill t w)) := by
  induction w generalizing a u with
  | nil => simp [fill]
  | cons g w ih =>
    obtain ⟨hg, hw'⟩ := hw
    have hf : fill t (g :: w) = fill t [g] ++ fill t w := by simp [fill]
    have hg' : ShadedPlanar.Valid X s a [g] (a - g.inp + g.out X) := ⟨hg, rfl⟩
    have hu' := hu.append (valid_fill ht hg')
    rw [PlanarEmbedding.SliceCalculus.eval_cons, hf, ← List.append_assoc, ← ih hw' hu']
    congr 1
    rw [starWord_append]
    cases g with
    | min p => exact cup_boxOf p _
    | max p => exact cap_boxOf p _
    | disc p i =>
      obtain ⟨hp, hs⟩ := hg
      have e := insertBox_boxOf' h (t := (X i).1) (s := s) (p := p)
        (by rw [← shade_eq, ← shade_eq_shade, hs]) (ht i).star hu.star hp
      refine e.trans ?_
      simp [fill, PlanarAlgebraB.starWord_map_shift]

/-- **The value of a tangle** on the boxes of lists of slices: the tangle is filled with them. -/
theorem act_box {ι : Type} {X : ι → Colour} {Y : Colour} (T : Picture X Y)
    {t : ι → List (Slice L)} (ht : ∀ i, Valid (X i).1 0 (t i) (2 * (X i).2)) :
    (planarAlgebra h).act T (fun i => box (t i) (ht i)) =
      box (n := Y.2) (fill t T.word) (valid_fill ht T.valid) := by
  refine (mirror_act (isSubfactor_operations (subfactorCalculus h)).toIsPlanarStarAlgebra T _).trans
    (Subtype.ext ?_)
  have e := eval_boxOf h ht T.valid (u := []) rfl
  rw [List.nil_append] at e
  have hf := adjoint_boxOf h (valid_fill ht T.valid).star
  rw [starWord_involutive] at hf
  refine (congrArg (adjoint h) (Eq.trans ?_ e)).trans hf
  show (subfactorCalculus h).eval (c := fun i => (X i).1)
    (fun i => adjoint h (boxOf Φ (X i).1 (halfTurnWord 0 (2 * (X i).2) (t i)))) T.word
      (boxOf Φ Y.1 []) = _
  simp only [adjoint_box h (ht _)]
  rfl

include h in
/-- Isotopic lists of slices have the same box. -/
theorem box_isotopic {s : Bool} {n : ℕ} {t t' : List (Slice L)} (ht : Valid s 0 t (2 * n))
    (hi : IsotopicB s 0 (2 * n) t t') :
    (box t ht : Space Φ (s, n)) = box t' ((IsotopicB.valid_iff hi).1 ht) := by
  have e := hi.halfTurnWord_congr
  rw [← ht.shade_eq s] at e
  exact Subtype.ext (boxOf_isotopic h (valid_halfTurn ht) e)

end PlanarAlgebra

/-! ### Boxes of a level -/

section Level

variable (Φ : Presentation ℂ L P incl) {k : ℕ}

/-- A box of level `k` whose points above are led around the right to the end of its points
below. -/
theorem valid_nestCaps_append {w : List (Slice L)} (hw : IsAt k w) :
    Valid false 0 (nestCaps k ++ w) (2 * (deg w / 2 + k)) := by
  have hd := Nat.div_mul_cancel (even_deg w).two_dvd
  exact ((valid_nestCaps false 0 k).append
    ((Valid.add_right hw k).cast (by omega) rfl)).cast rfl (by omega)

variable (k) in
open Classical in
/-- The element of the graded space that belongs to a combination of boxes of level `k`. Lists of
slices that are not boxes of level `k` count for zero. -/
def gradedBox : V L →ₗ[ℂ] GradedBoxes (Space Φ) k :=
  ofWords fun w => if hw : IsAt k w then
    DirectSum.of (fun n => Space Φ (false, n + k)) (deg w / 2) (box _ (valid_nestCaps_append hw))
  else 0

/-- The element of a single box of level `k`. -/
theorem gradedBox_wd {w : List (Slice L)} (hw : IsAt k w) :
    gradedBox Φ k (WordCalc.wd w) = DirectSum.of (fun n => Space Φ (false, n + k)) (deg w / 2)
      (box _ (valid_nestCaps_append hw)) := by
  classical
  exact (ofWords_wd _ _).trans (dif_pos hw)

variable {Φ}
variable [∀ k, InvolutiveStar (L k)] [∀ k, StarRing (P k)] [∀ k, StarModule ℂ (P k)] {δ : ℝ}

/-- The element of a single box of level `k`, when its list of slices is only known up to isotopy
and with its points above led around the right. -/
theorem gradedBox_eq (h : Std Φ δ) {w : List (Slice L)} (hw : IsAt k w) {n : ℕ} (hn : deg w = 2 * n)
    {t : List (Slice L)} (hi : IsotopicB false 0 (2 * (n + k)) (nestCaps k ++ w) t)
    (ht : Valid false 0 t (2 * (n + k))) :
    gradedBox Φ k (WordCalc.wd w) =
      DirectSum.of (fun n => Space Φ (false, n + k)) n (box t ht) := by
  obtain rfl : deg w / 2 = n := by omega
  rw [gradedBox_wd Φ hw, box_isotopic h (valid_nestCaps_append hw) hi]

omit [∀ k, InvolutiveStar (L k)] [∀ k, StarRing (P k)] [∀ k, StarModule ℂ (P k)] in
/-- A box with its points below led around the right and then turned half-way is the box with its
points above led around the right. -/
theorem isotopic_halfTurnWord {w : List (Slice L)} {m : ℕ} (hw : Valid false k w m) :
    IsotopicB false 0 (k + m) (halfTurnWord (k + m) 0 (w ++ nestCups m)) (nestCaps k ++ w) := by
  have hv : Valid false 0 (nestCaps k ++ (w ++ (nestCaps m).map (Slice.shift m)) ++ nestCups m)
      (k + m) :=
    ((valid_nestCaps false 0 k).append (((hw.add_right k).cast (by omega) rfl).append
      (((valid_nestCaps (shade false m) 0 m).shift k).cast rfl rfl))).append
        ((valid_nestCups false (k + m) m).cast (by omega) rfl)
  have h1 := IsotopicB.interchange w hw (nestCaps m) 0 m k (by omega) (by omega) (nestCaps k)
    (nestCups m) (by simpa only [map_shift_zero] using hv)
  have h2 := IsotopicB.zigzag_left m 0 m (by omega) (nestCaps k ++ w) []
    (by simpa only [map_shift_zero, List.append_nil, List.append_assoc] using hv)
  have e : halfTurnWord (k + m) 0 (w ++ nestCups m) =
      nestCaps k ++ ((nestCaps m).map (Slice.shift k) ++ w) ++ nestCups m := by
    simp only [halfTurnWord, nestCaps_add, map_shift_zero, List.append_assoc]
    simp [nestCups]
  simp only [map_shift_zero, List.append_nil, List.append_assoc] at h1 h2 e ⊢
  rw [e]
  exact h1.symm.trans h2

/-- The element of a single box of level `k` is the box with its points below led around the
right. -/
theorem gradedBox_of_valid (h : Std Φ δ) {w : List (Slice L)} {n : ℕ}
    (hw : Valid false k w (2 * n + k))
    (hm : boxOf Φ false (w ++ nestCups (2 * n + k)) ∈ gr Φ false (2 * (n + k))) :
    gradedBox Φ k (WordCalc.wd w) = DirectSum.of (fun n => Space Φ (false, n + k)) n ⟨_, hm⟩ := by
  have hd : deg w = 2 * n := by rw [deg_of_valid hw, Nat.add_sub_cancel]
  have hn : k + (2 * n + k) = 2 * (n + k) := by omega
  have hv : Valid false (2 * (n + k)) (w ++ nestCups (2 * n + k)) 0 :=
    ((hw.add_right (2 * n + k)).cast (by omega) rfl).append
      ((valid_nestCups false 0 _).cast (Nat.zero_add _) rfl)
  have hi := isotopic_halfTurnWord hw
  rw [hn] at hi
  rw [gradedBox_eq h (isAt_of_valid hw (by omega)) hd hi.symm (valid_halfTurnWord hv)]
  exact congrArg _ (Subtype.ext (boxOf_isotopic h hv (IsotopicB.turn_eq hv).symm).symm)

end Level

end Published.Links.GradedBoxes
