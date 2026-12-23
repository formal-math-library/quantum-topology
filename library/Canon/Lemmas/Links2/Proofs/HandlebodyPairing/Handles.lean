/-
Isotopies of words for graphs in a handlebody and in its mirror image.
-/
import Canon.Other.Proofs.Lemmas.Knot.Tangle.MapColoursMoves
import Canon.Other.Proofs.Lemmas.Knot.Tangle.Turning
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Encircling.Diagram

/-!
# Handles of a pairing

A graph in a handlebody is cut open along discs, each of which crosses one strand of the graph, and
is glued to its mirror image.  At every disc the two strands pass through the surgery circle between
a minimum and a maximum.  If the strands of the mirror image are bent to the right, the minimum
becomes straight, and what is left is a circle round the two middle ones of four strands, under two
maxima.

## Main definitions

* `Published2.Links.HandlebodyPairing.cutEnds`: the ends of a graph that is cut open along discs.
* `Published2.Links.HandlebodyPairing.passagesWord`: the strands at the discs with their circles.
* `Published2.Links.HandlebodyPairing.handlesWord`: a word inside circles and pairs of maxima.

## Main results

* `Published2.Links.HandlebodyPairing.wordIsotopic_passages`: passages under the nested maxima of
  the mirror image are circles under pairs of maxima.
* `Published2.Links.HandlebodyPairing.wordIsotopic_pairing`: a graph with two coupons joined by two
  legs, one of which is cut, paired with its mirror image.
-/

universe w w' u u'

namespace Published2.Links.HandlebodyPairing

open Canon Canon.SlicedTangle

variable {κ : Type w} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type w'}

/-! ### Words at the discs -/

/-- The ends of a graph that is cut open along discs, each given by the colour of its circle and the
strand that crosses it: both ends of every cut strand, and the ends `p` on the boundary. -/
def cutEnds (p : List (TangleEnd κ)) : List (κ × TangleEnd κ) → List (TangleEnd κ)
  | [] => p
  | d :: D => d.2 :: d.2.flip :: cutEnds p D

/-- The strands at a disc: a minimum of the second graph, a circle of colour `c` round one strand of
each graph, and a maximum of the first graph. -/
def passageWord (c : κ) (x : TangleEnd κ) : List (Slice κ Coupon) :=
  ⟨[x, x.flip], .cup x, []⟩ ::
    ((encirclingWord true [x.flip, x] c).map (Slice.whisker · [x] [x.flip]) ++
      [⟨[], .cap x, [x, x.flip]⟩])

/-- The passages at all discs. -/
def passagesWord (p : List (TangleEnd κ)) : List (κ × TangleEnd κ) → List (Slice κ Coupon)
  | [] => []
  | d :: D => (passageWord d.1 d.2).map (Slice.whisker · [] (cutEnds p D)) ++
      (passagesWord p D).map (Slice.whisker · [d.2, d.2.flip] [])

/-- Two maxima side by side with a circle of colour `c` round the two strands in the middle. -/
def handleWord (c : κ) (x : TangleEnd κ) : List (Slice κ Coupon) :=
  (encirclingWord true [x.flip, x] c).map (Slice.whisker · [x] [x.flip]) ++
    [⟨[], .cap x, [x, x.flip]⟩, ⟨[], .cap x, []⟩]

/-- The word `w` inside the handles at all discs, the last disc innermost. -/
def handlesWord (w : List (Slice κ Coupon)) : List (κ × TangleEnd κ) → List (Slice κ Coupon)
  | [] => w
  | d :: D => (handlesWord w D).map (Slice.whisker · [d.2, d.2.flip] [d.2, d.2.flip]) ++
      handleWord d.1 d.2

/-- The ends at some discs and at further ones. -/
theorem cutEnds_append (p : List (TangleEnd κ)) (D' : List (κ × TangleEnd κ)) :
    ∀ D, cutEnds p (D ++ D') = cutEnds [] D ++ cutEnds p D'
  | [] => rfl
  | d :: D => congrArg (d.2 :: d.2.flip :: ·) (cutEnds_append p D' D)

/-- The handles at some discs are outside those at further ones. -/
theorem handlesWord_append (w : List (Slice κ Coupon)) (D' : List (κ × TangleEnd κ)) :
    ∀ D, handlesWord w (D ++ D') =
      (handlesWord w D').map (Slice.whisker · (cutEnds [] D) (dualEnds (cutEnds [] D))) ++
        handlesWord [] D
  | [] => by simp [handlesWord, cutEnds, dualEnds]
  | d :: D => by
    rw [List.cons_append, handlesWord, handlesWord_append w D' D]
    simp [handlesWord, cutEnds, dualEnds, Slice.whisker, Function.comp_def, TangleEnd.flip_flip]

/-- A passage starts and ends with both ends of its strand. -/
theorem isPath_passageWord (c : κ) (x : TangleEnd κ) :
    IsPath (Coupon := Coupon) [x, x.flip] (passageWord c x) [x, x.flip] :=
  ⟨rfl, IsPath.append (t := [x, x.flip, x, x.flip])
    ((isPath_encirclingWord true [x.flip, x] c).whisker [x] [x.flip]) ⟨rfl, rfl⟩⟩

/-- The passages lead from the ends of the cut graph to the same ends. -/
theorem isPath_passagesWord (p : List (TangleEnd κ)) : ∀ D : List (κ × TangleEnd κ),
    IsPath (Coupon := Coupon) (cutEnds p D) (passagesWord p D) (cutEnds p D)
  | [] => rfl
  | d :: D => IsPath.append ((isPath_passageWord d.1 d.2).whisker [] (cutEnds p D))
      (by simpa [cutEnds] using (isPath_passagesWord p D).whisker [d.2, d.2.flip] [])

section Colours

variable {κ' : Type u} {Coupon' : List (TangleEnd κ') → List (TangleEnd κ') → Type u'} (f : κ → κ')
  (g : ∀ {s t : List (TangleEnd κ)}, Coupon s t →
    Coupon' (s.map (Prod.map f _root_.id)) (t.map (Prod.map f _root_.id)))

/-- The ends in new colours. -/
theorem cutEnds_map (p : List (TangleEnd κ)) : ∀ D : List (κ × TangleEnd κ),
    cutEnds (p.map (Prod.map f _root_.id)) (D.map (Prod.map f (Prod.map f _root_.id))) =
      (cutEnds p D).map (Prod.map f _root_.id)
  | [] => rfl
  | d :: D => congrArg ([Prod.map f _root_.id d.2, Prod.map f _root_.id d.2.flip] ++ ·)
      (cutEnds_map p D)

/-- The passages in new colours. -/
theorem passagesWord_map (p : List (TangleEnd κ)) : ∀ D : List (κ × TangleEnd κ),
    passagesWord (p.map (Prod.map f _root_.id)) (D.map (Prod.map f (Prod.map f _root_.id))) =
      (passagesWord p D).map (Slice.mapColours f g)
  | [] => rfl
  | d :: D => by
    rw [List.map_cons, passagesWord, passagesWord, List.map_append, map_mapColours_whisker,
      map_mapColours_whisker, passagesWord_map p D, cutEnds_map]
    rfl

end Colours

/-! ### Bending the strands of the mirror image -/

/-- A passage under the two maxima of the mirror image is a circle under two maxima. -/
theorem wordIsotopic_passage (c : κ) (x : TangleEnd κ) :
    WordIsotopic (Coupon := Coupon) [x, x.flip, x, x.flip] []
      ((passageWord c x).map (Slice.whisker · [] [x, x.flip]) ++
        [⟨[x], .cap x.flip, [x.flip]⟩, ⟨[], .cap x, []⟩]) (handleWord c x) := by
  have hf : x.flip.flip = x := TangleEnd.flip_flip x
  have hW := isPath_encirclingWord (Coupon := Coupon) true [x.flip, x] c
  have hcap : IsPath (Coupon := Coupon) [x, x.flip] [⟨[], .cap x, []⟩] [] := ⟨rfl, rfl⟩
  have hcaps : IsPath (Coupon := Coupon) [x, x.flip, x, x.flip]
    [⟨[], .cap x, [x, x.flip]⟩, ⟨[], .cap x, []⟩] [] := ⟨rfl, hcap⟩
  have hcup : IsPath (Coupon := Coupon) [x, x.flip, x, x.flip] [⟨[x, x.flip], .cup x, [x, x.flip]⟩]
    [x, x.flip, x, x.flip, x, x.flip] := ⟨rfl, rfl⟩
  -- the inner maximum of the mirror image is lowered below that of the graph
  have h₁ := ((wordIsotopic_slice_comm (Coupon := Coupon) ⟨[], .cap x, []⟩
    ⟨[], .cap x.flip, [x.flip]⟩ [x]).cast (s' := [x, x.flip, x, x.flip, x, x.flip])
      (t' := [x, x.flip]) (by simp [Slice.src, Generator.src, hf]) rfl).appendRight hcap
        |>.appendLeft (hW.whisker [x] [x.flip, x, x.flip]) |>.appendLeft hcup
  -- and below the circle
  have h₂ := (wordIsotopic_comm hW (v := [⟨[], .cap x.flip, [x.flip]⟩])
    (s' := [x.flip, x, x.flip]) (t' := [x.flip]) (by simp [IsPath, Slice.src, Slice.tgt,
      Generator.src, Generator.tgt, hf]) []).whisker [x] [] |>.appendRight hcaps
        |>.appendLeft hcup
  -- where it straightens the minimum
  have h₃ := ((WordIsotopic.of_move (Coupon := Coupon) (s := [x]) (t := [x])
    (Or.inl (Move.zigzagRight x)) (by simp [IsPath, Slice.src, Slice.tgt,
      Generator.src, Generator.tgt, hf]) rfl).whisker [x, x.flip] [x.flip]).appendRight
        ((hW.whisker [x] [x.flip]).append hcaps)
  simp only [passageWord, handleWord]
  generalize encirclingWord (Coupon := Coupon) true [x.flip, x] c = W at *
  simp [Slice.whisker, Slice.src, Slice.tgt, Generator.src, Generator.tgt, hf,
    Function.comp_def] at h₁ h₂ h₃ ⊢
  exact h₁.trans (h₂.trans h₃)

/-- **The passages at the discs under the nested maxima of the mirror image are nested handles.** -/
theorem wordIsotopic_passages (p : List (TangleEnd κ)) : ∀ D : List (κ × TangleEnd κ),
    WordIsotopic (Coupon := Coupon) (cutEnds p D ++ dualEnds (cutEnds p D)) []
      ((passagesWord p D).map (Slice.whisker · [] (dualEnds (cutEnds p D))) ++
        capsWord (cutEnds p D)) (handlesWord (capsWord p) D)
  | [] => .of_eq (by simpa [passagesWord] using isPath_capsWord _) rfl
  | d :: D => by
    obtain ⟨c, x⟩ := d
    have hf : x.flip.flip = x := TangleEnd.flip_flip x
    have ih := wordIsotopic_passages p D
    have hcaps : IsPath (Coupon := Coupon) [x, x.flip, x, x.flip]
        [⟨[x], .cap x.flip, [x.flip]⟩, ⟨[], .cap x, []⟩] [] := by
      simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, hf]
    have h₁ := (ih.whisker [x, x.flip] [x, x.flip]).appendRight hcaps |>.appendLeft
      ((isPath_passageWord c x).whisker [] ((cutEnds p D ++ dualEnds (cutEnds p D)) ++ [x, x.flip]))
    have h₂ := ((wordIsotopic_comm (isPath_passageWord (Coupon := Coupon) c x) ih.isPath_right
      []).whisker [] [x, x.flip]).appendRight hcaps
    have h₃ := (wordIsotopic_passage c x).appendLeft
      (ih.isPath_right.whisker [x, x.flip] [x, x.flip])
    simp [Slice.whisker, Function.comp_def, handlesWord, passagesWord, cutEnds, dualEnds, capsWord,
      hf] at h₁ h₂ h₃ ⊢
    exact h₁.trans (h₂.trans h₃)

/-! ### The hole with the two legs -/

/-- Words on the strands `s` and `s'` are moved under words on the strands beside them. -/
private theorem wordIsotopic_lower {s s' u u' v v' : List (TangleEnd κ)}
    {L L' A A' K : List (Slice κ Coupon)} (hL : IsPath [] L (u ++ s))
    (hL' : IsPath [] L' (s' ++ u')) (hA : IsPath u A v) (hA' : IsPath u' A' v')
    (hK : IsPath (s ++ s') K []) :
    WordIsotopic [] (v ++ v')
      (L ++ (A.map (Slice.whisker · [] s) ++ (L'.map (Slice.whisker · (v ++ s) []) ++
        (A'.map (Slice.whisker · (v ++ (s ++ s')) []) ++ K.map (Slice.whisker · v v')))))
      (L ++ (L'.map (Slice.whisker · (u ++ s) []) ++ (K.map (Slice.whisker · u u') ++
        (A.map (Slice.whisker · [] u') ++ A'.map (Slice.whisker · v []))))) := by
  have hQ : IsPath s (L'.map (Slice.whisker · s []) ++ K.map (Slice.whisker · [] u')) u' :=
    IsPath.append (t := s ++ (s' ++ u')) (by simpa using hL'.whisker s [])
      (by simpa using hK.whisker [] u')
  have h₁ := ((wordIsotopic_comm hK hA' []).symm.whisker v []).cast
    (s' := v ++ (s ++ (s' ++ u'))) (t' := v ++ v') (by simp) (by simp)
      |>.appendLeft (s := v ++ (s ++ (s' ++ u'))) (u := v ++ s)
        (v := L'.map (Slice.whisker · (v ++ s) [])) (by simpa using hL'.whisker (v ++ s) [])
      |>.appendLeft (by simpa using hA.whisker [] s) |>.appendLeft hL
  have h₂ := (wordIsotopic_comm hA hQ []).cast (s' := u ++ s) (t' := v ++ u') (by simp) (by simp)
      |>.appendRight (u := v ++ v') (v := A'.map (Slice.whisker · v []))
        (by simpa using hA'.whisker v []) |>.appendLeft hL
  simp [-Slice.whisker_nil, Function.comp_def, Slice.whisker_whisker] at h₁ h₂ ⊢
  exact h₁.trans h₂

/-- A word on a strand and its mirror image, with a zigzag above it on either side. -/
private theorem wordIsotopic_zigzags {r : TangleEnd κ} {W : List (Slice κ Coupon)}
    (hW : IsPath [r, r.flip] W [r, r.flip]) :
    WordIsotopic [r, r.flip] [r, r.flip]
      (⟨[], .cup r, [r, r.flip]⟩ :: ⟨[r, r.flip, r, r.flip], .cup r, []⟩ ::
        (W.map (Slice.whisker · [r, r.flip] [r, r.flip]) ++
          [⟨[r], .cap r.flip, [r.flip, r, r.flip]⟩, ⟨[r], .cap r.flip, [r.flip]⟩])) W := by
  have hf : r.flip.flip = r := TangleEnd.flip_flip r
  have hcap : IsPath (Coupon := Coupon) [r, r.flip, r, r.flip] [⟨[r], .cap r.flip, [r.flip]⟩]
      [r, r.flip] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, hf]
  have hcaps : IsPath (Coupon := Coupon) [r, r.flip, r, r.flip, r, r.flip]
      [⟨[r], .cap r.flip, [r.flip, r, r.flip]⟩, ⟨[r], .cap r.flip, [r.flip]⟩] [r, r.flip] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, hf]
  have hcup : IsPath (Coupon := Coupon) [] [⟨[], .cup r, []⟩] [r, r.flip] := ⟨rfl, rfl⟩
  -- the two minima are lifted above the word
  have h₁ := (wordIsotopic_comm hW hcup []).symm.whisker [r, r.flip] [] |>.appendLeft
    (hcup.whisker [] [r, r.flip]) |>.appendRight hcaps
  have h₂ := (wordIsotopic_comm hcup hW []).appendRight
    ((hcup.whisker [r, r.flip, r, r.flip] []).append hcaps)
  -- the right one is lifted above the left maximum
  have h₃ := (wordIsotopic_comm (s := [r, r.flip, r, r.flip]) (t := [r, r.flip])
    (w := [⟨[r], .cap r.flip, [r.flip]⟩]) hcap hcup []).symm.appendRight hcap
      |>.appendLeft (hcup.whisker [] [r, r.flip]) |>.appendLeft hW
  -- and both zigzags are straightened
  have h₄ := ((WordIsotopic.of_move (Coupon := Coupon) (s := [r]) (t := [r])
    (Or.inl (Move.zigzagRight r)) (by simp [IsPath, Slice.src, Slice.tgt,
      Generator.src, Generator.tgt, hf]) rfl).whisker [] [r.flip]).append
        ((WordIsotopic.of_move (Coupon := Coupon) (s := [r.flip]) (t := [r.flip])
          (Or.inl (Move.zigzagLeft r.flip)) (by simp [IsPath, Slice.src, Slice.tgt,
            Generator.src, Generator.tgt, hf]) rfl).whisker [r] []) |>.appendLeft hW
  simp [Slice.whisker, hf, Function.comp_def] at h₁ h₂ h₃ h₄ ⊢
  exact h₁.trans (h₂.trans (h₃.trans h₄))

/-- The coupons above the discs of a cut leg and its mirror image are moved above its circle. -/
private theorem wordIsotopic_upper {e e' r : TangleEnd κ} {t t' : List (TangleEnd κ)}
    {U U' W : List (Slice κ Coupon)} (hU : IsPath [e, r] U t) (hU' : IsPath [r.flip, e'] U' t')
    (hW : IsPath [r, r.flip] W [r, r.flip]) :
    WordIsotopic [e, r, r.flip, e'] (t ++ t')
      (⟨[e], .cup r, [r, r.flip, e']⟩ :: (U.map (Slice.whisker · [] [r.flip, r, r.flip, e']) ++
        ⟨t ++ [r.flip, r, r.flip], .cup r, [e']⟩ ::
          (U'.map (Slice.whisker · (t ++ [r.flip, r, r.flip, r]) []) ++
            (W.map (Slice.whisker · (t ++ [r.flip]) (r :: t')) ++
              [⟨t, .cap r.flip, r.flip :: r :: t'⟩, ⟨t, .cap r.flip, t'⟩]))))
      (W.map (Slice.whisker · [e] [e']) ++ (U.map (Slice.whisker · [] [r.flip, e']) ++
        U'.map (Slice.whisker · t []))) := by
  have hf : r.flip.flip = r := TangleEnd.flip_flip r
  have hc : IsPath (Coupon := Coupon) [e, r, r.flip, e'] [⟨[e], .cup r, [r, r.flip, e']⟩]
    [e, r, r.flip, r, r.flip, e'] := ⟨rfl, rfl⟩
  have hc' : IsPath (Coupon := Coupon) [r.flip, r, r.flip, e'] [⟨[r.flip, r, r.flip], .cup r, [e']⟩]
    [r.flip, r, r.flip, r, r.flip, e'] := ⟨rfl, rfl⟩
  have hY : IsPath [r.flip, r, r.flip, r] (W.map (Slice.whisker · [r.flip] [r]) ++
      [⟨[], .cap r.flip, [r.flip, r]⟩, ⟨[], .cap r.flip, []⟩]) [] :=
    (hW.whisker [r.flip] [r]).append (by simp [IsPath, Slice.src, Slice.tgt,
      Generator.src, Generator.tgt, hf])
  have h₁ := ((wordIsotopic_comm hY hU' []).symm.whisker t []).cast
    (s' := t ++ [r.flip, r, r.flip, r, r.flip, e']) (t' := t ++ t') (by simp) (by simp)
      |>.appendLeft (hc'.whisker t []) |>.appendLeft (hU.whisker [] [r.flip, r, r.flip, e'])
      |>.appendLeft hc
  have h₂ := ((wordIsotopic_comm hU (hc'.append (hY.whisker [] [r.flip, e'])) []).cast
    (s' := [e, r, r.flip, r, r.flip, e']) (t' := t ++ [r.flip, e']) (by simp) (by simp)).appendRight
      (hU'.whisker t []) |>.appendLeft hc
  have h₃ := ((wordIsotopic_zigzags hW).whisker [e] [e']).appendRight
    ((hU.whisker [] [r.flip, e']).append (hU'.whisker t []))
  simp [Slice.whisker, Function.comp_def] at h₁ h₂ h₃ ⊢
  exact h₁.trans (h₂.trans h₃)

/-! ### A graph and its mirror image -/

/-- A graph with lower part `L` and upper part `U`, joined by the legs `e` and `r`, the right leg
being cut: its upper end is joined to a minimum. -/
def cutWord (e r : TangleEnd κ) (s : List (TangleEnd κ)) (L U : List (Slice κ Coupon)) :
    List (Slice κ Coupon) :=
  L ++ ⟨[e], .cup r, r :: s⟩ :: U.map (Slice.whisker · [] (r.flip :: r :: s))

/-- The mirror image of such a graph, with lower part `L` and upper part `U`. -/
def mirrorWord (e r : TangleEnd κ) (s : List (TangleEnd κ)) (L U : List (Slice κ Coupon)) :
    List (Slice κ Coupon) :=
  L ++ ⟨s ++ [r.flip], .cup r, [e.flip]⟩ :: U.map (Slice.whisker · (s ++ [r.flip, r]) [])

section Pairing

variable {p : List (TangleEnd κ)} {D D' : List (κ × TangleEnd κ)} {e r : TangleEnd κ}
  {L L' U U' : List (Slice κ Coupon)}

/-- The ends of a graph with a cut leg between the discs `D'` above and `D` below. -/
theorem cutEnds_leg (c : κ) :
    cutEnds p (D' ++ (c, r.flip) :: D) = cutEnds [] D' ++ (r.flip :: r :: cutEnds p D) := by
  rw [cutEnds_append, cutEnds, TangleEnd.flip_flip]

/-- The ends of the mirror image. -/
theorem dualEnds_cutEnds_leg (c : κ) : dualEnds (cutEnds p (D' ++ (c, r.flip) :: D)) =
    dualEnds (cutEnds p D) ++ (r.flip :: r :: dualEnds (cutEnds [] D')) := by
  rw [cutEnds_leg]
  simp [dualEnds, TangleEnd.flip_flip]

/-- The graph leads to its ends. -/
theorem isPath_cutWord (c : κ) (hL : IsPath [] L (e :: r :: cutEnds p D))
    (hU : IsPath [e, r] U (cutEnds [] D')) :
    IsPath [] (cutWord e r (cutEnds p D) L U) (cutEnds p (D' ++ (c, r.flip) :: D)) := by
  rw [cutEnds_leg]
  exact hL.append ⟨rfl, hU.whisker [] (r.flip :: r :: cutEnds p D)⟩

/-- The mirror image leads to the mirror image of the ends. -/
theorem isPath_mirrorWord (c : κ) (hL' : IsPath [] L' (dualEnds (cutEnds p D) ++ [r.flip, e.flip]))
    (hU' : IsPath [r.flip, e.flip] U' (dualEnds (cutEnds [] D'))) :
    IsPath [] (mirrorWord e r (dualEnds (cutEnds p D)) L' U')
      (dualEnds (cutEnds p (D' ++ (c, r.flip) :: D))) := by
  rw [dualEnds_cutEnds_leg]
  refine hL'.append ⟨by simp [Slice.src, Generator.src], ?_⟩
  simpa [Slice.tgt, Generator.tgt] using hU'.whisker (dualEnds (cutEnds p D) ++ [r.flip, r]) []

/-- **The pairing of a graph with its mirror image.**  The graph has a lower and an upper part that
are joined by two legs, and the right leg is cut at a disc with a circle of colour `c`.  It is
followed by the passages at all discs and by its mirror image under nested maxima.  This is isotopic
to the lower part and its mirror image, under the handles of the discs `D`, the circle round the two
right legs, the upper part and its mirror image, and the handles of the discs `D'`. -/
theorem wordIsotopic_pairing (c : κ) (hL : IsPath [] L (e :: r :: cutEnds p D))
    (hL' : IsPath [] L' (dualEnds (cutEnds p D) ++ [r.flip, e.flip]))
    (hU : IsPath [e, r] U (cutEnds [] D'))
    (hU' : IsPath [r.flip, e.flip] U' (dualEnds (cutEnds [] D'))) :
    WordIsotopic [] []
      (cutWord e r (cutEnds p D) L U ++ (passagesWord p (D' ++ (c, r.flip) :: D) ++
        ((mirrorWord e r (dualEnds (cutEnds p D)) L' U').map
          (Slice.whisker · (cutEnds p (D' ++ (c, r.flip) :: D)) []) ++
            capsWord (cutEnds p (D' ++ (c, r.flip) :: D)))))
      (L ++ (L'.map (Slice.whisker · (e :: r :: cutEnds p D) []) ++
        ((handlesWord (capsWord p) D).map (Slice.whisker · [e, r] [r.flip, e.flip]) ++
          ((encirclingWord true [r, r.flip] c).map (Slice.whisker · [e] [e.flip]) ++
            (U.map (Slice.whisker · [] [r.flip, e.flip]) ++
              (U'.map (Slice.whisker · (cutEnds [] D') []) ++ handlesWord [] D')))))) := by
  have hf : r.flip.flip = r := TangleEnd.flip_flip r
  have hS := isPath_cutWord c hL hU
  have hM := isPath_mirrorWord c hL' hU'
  have hW := isPath_encirclingWord (Coupon := Coupon) true [r, r.flip] c
  have hK := (wordIsotopic_passages (Coupon := Coupon) p D).isPath_right
  have hN := (wordIsotopic_passages (Coupon := Coupon) [] D').isPath_right
  have hP := isPath_passagesWord (Coupon := Coupon) p (D' ++ (c, r.flip) :: D)
  have hQ := isPath_capsWord (Coupon := Coupon) (cutEnds p (D' ++ (c, r.flip) :: D))
  have hb := wordIsotopic_passages (Coupon := Coupon) p (D' ++ (c, r.flip) :: D)
  rw [handlesWord_append, handlesWord, handleWord] at hb
  rw [dualEnds_cutEnds_leg, cutEnds_leg] at *
  simp only [hf, capsWord] at hb hN
  generalize capsWord (cutEnds [] D' ++ (r.flip :: r :: cutEnds p D)) = Q at *
  generalize encirclingWord (Coupon := Coupon) true [r, r.flip] c = W at *
  generalize handlesWord (capsWord p) D = K at *
  generalize passagesWord p (D' ++ (c, r.flip) :: D) = P at *
  generalize handlesWord (Coupon := Coupon) [] D' = N at *
  generalize cutEnds p D = s at *
  generalize cutEnds [] D' = t at *
  generalize dualEnds s = s' at *
  generalize dualEnds t = t' at *
  -- the mirror image is moved under the passages, which become handles
  have h₁ := ((wordIsotopic_comm hP hM []).cast (s' := t ++ r.flip :: r :: s)
    (t' := t ++ r.flip :: r :: s ++ (s' ++ r.flip :: r :: t')) (by simp) (by simp)).appendRight hQ
      |>.appendLeft hS
  have h₂ := hb.appendLeft (u := t ++ r.flip :: r :: s)
    (v := (mirrorWord e r s' L' U').map (Slice.whisker · (t ++ r.flip :: r :: s) []))
      (by simpa using hM.whisker (t ++ r.flip :: r :: s) []) |>.appendLeft hS
  -- the lower parts are moved down with the handles between them
  have hH : IsPath [r.flip, r, r.flip, r] (W.map (Slice.whisker · [r.flip] [r]) ++
      [⟨[], .cap r.flip, [r.flip, r]⟩, ⟨[], .cap r.flip, []⟩]) [] :=
    (hW.whisker [r.flip] [r]).append (by simp [IsPath, Slice.src, Slice.tgt,
      Generator.src, Generator.tgt, hf])
  have hA : IsPath [r.flip, e.flip]
      (⟨[r.flip], .cup r, [e.flip]⟩ :: U'.map (Slice.whisker · [r.flip, r] []))
        (r.flip :: r :: t') :=
    ⟨rfl, (by simpa using hU'.whisker [r.flip, r] [] : IsPath [r.flip, r, r.flip, e.flip] _ _)⟩
  have h₃ := (wordIsotopic_lower (u := [e, r]) (A := ⟨[e], .cup r, [r]⟩ ::
    U.map (Slice.whisker · [] [r.flip, r])) (v := t ++ [r.flip, r]) hL hL'
      ⟨rfl, hU.whisker [] [r.flip, r]⟩ hA hK).cast (s' := [])
        (t' := t ++ ([r.flip, r, r.flip, r] ++ t')) rfl (by simp)
          |>.appendRight ((hH.whisker t t').append hN)
  -- and the upper parts up
  have hB : IsPath [] (L ++ (L'.map (Slice.whisker · (e :: r :: s) []) ++
      K.map (Slice.whisker · [e, r] [r.flip, e.flip]))) [e, r, r.flip, e.flip] :=
    hL.append (IsPath.append (t := e :: r :: s ++ (s' ++ [r.flip, e.flip]))
      (by simpa using hL'.whisker (e :: r :: s) [])
      (by simpa using hK.whisker [e, r] [r.flip, e.flip]))
  have h₄ := ((wordIsotopic_upper hU hU' hW).appendRight hN).appendLeft hB
  simp [Slice.whisker, Function.comp_def, cutWord, mirrorWord] at h₁ h₂ h₃ h₄ ⊢
  exact h₁.trans (h₂.trans (h₃.trans h₄))

end Pairing

end Published2.Links.HandlebodyPairing
