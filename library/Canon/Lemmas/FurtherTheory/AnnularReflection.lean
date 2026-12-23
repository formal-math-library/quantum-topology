/-
Turning annular Temperley–Lieb tangles inside out is an involution that reverses gluing.
-/
import Canon.Lemmas.PlanarAlgebra.AnnularTL.GluingIsotopy
import Canon.Lemmas.PlanarAlgebra.AnnularTL.Levels
import Canon.Lemmas.PlanarAlgebra.ClosureCyclic
import Canon.Lemmas.PlanarAlgebra.Relabel

/-!
# Annular Temperley–Lieb tangles turned inside out

The part above the hole of a tangle turned inside out is the former part above the hole, reflected,
with nested caps for the strings that passed the hole.  Doing this twice leaves one zigzag for each
such string.  For a glued tangle the caps of the outer tangle slide along the strings of the
reflected inner one.  The parts below the hole are the reflections of such parts.

## Main results

* `FurtherTheory.isIsotopic_adjoint_adjoint`: turning inside out twice gives the tangle back.
* `FurtherTheory.isIsotopic_adjoint_comp`: turning inside out reverses gluing.
-/

universe u

namespace FurtherTheory

open PlanarAlgebraB AnnularTL

variable {L : ℕ → Type u}

/-- Zigzags above and below a list of slices may be removed. -/
theorem ofWord_snake_snake {s : Bool} {k : ℕ} {l w l' : List (Slice L)} (h : Snake l)
    (h' : Snake l') (hv : Valid s k (l ++ w ++ l') k) (hw : Valid s k w k) :
    TangleB.ofWord (l ++ w ++ l') hv = TangleB.ofWord w hw := by
  have h₁ : IsotopicB s k k ([] ++ l ++ (w ++ l')) ([] ++ (w ++ l')) :=
    IsotopicB.of_snake h (by rwa [List.nil_append, ← List.append_assoc])
  simp only [List.nil_append, ← List.append_assoc] at h₁
  have h₂ : IsotopicB s k k (w ++ l' ++ []) (w ++ []) :=
    IsotopicB.of_snake h' (by rw [List.append_nil]; exact (IsotopicB.valid_iff h₁).1 hv)
  simp only [List.append_nil] at h₂
  exact (h₁.trans h₂).ofWord_eq hv hw

section Bend

variable [∀ k, InvolutiveStar (L k)]

/-- A list of slices reflected in a horizontal line, with `l` strings on its left and `r` on its
right led back to the top by nested caps, the right ones having `m` strings on their left. -/
def bend (m l r : ℕ) (w : List (Slice L)) : List (Slice L) :=
  (nestCaps r).map (Slice.shift m) ++ (nestCaps l ++ (starWord w).map (Slice.shift l))

/-- Bending twice leaves zigzags only. -/
theorem isotopicB_bend_bend {s : Bool} {n m l r : ℕ} {w : List (Slice L)}
    (hw : Valid s n w (l + m + r)) (hb : Valid s n (bend n l r (bend m l r w)) (l + m + r)) :
    IsotopicB s n (l + m + r) (bend n l r (bend m l r w)) w := by
  have e₀ : bend n l r (bend m l r w) = (nestCaps r).map (Slice.shift n) ++
      ((nestCaps l).map (Slice.shift 0) ++ w.map (Slice.shift (l + l))) ++
        ((nestCups l).map (Slice.shift l) ++ (nestCups r).map (Slice.shift (l + m))) := by
    simp only [bend, starWord_append, starWord_map_shift, starWord_nestCaps, starWord_involutive,
      List.map_append, map_shift_map_shift, map_shift_zero, List.append_assoc]
  rw [e₀] at hb ⊢
  have h₁ := IsotopicB.interchange (nestCaps l) (valid_nestCaps (L := L) s 0 l) w 0 (l + l) 0
    (by omega) rfl ((nestCaps r).map (Slice.shift n))
    ((nestCups l).map (Slice.shift l) ++ (nestCups r).map (Slice.shift (l + m))) hb
  have hb₁ := (IsotopicB.valid_iff h₁).1 hb
  have h₂ := IsotopicB.zigzag l 0 l (Nat.zero_add l).symm
    ((nestCaps r).map (Slice.shift n) ++ w.map (Slice.shift 0))
    ((nestCups r).map (Slice.shift (l + m))) (by simpa only [List.append_assoc] using hb₁)
  have v₁ : Valid s (l + m + r + 0 + 0) ((nestCaps r).map (Slice.shift (l + m + r)))
      (l + m + r + (0 + (r + r)) + 0) := (valid_nestCaps (L := L) _ 0 r).shift 0
  have v₂ : Valid s (l + m + (0 + (r + r)) + r) ((nestCups r).map (Slice.shift (l + m)))
      (l + m + 0 + r) := (valid_nestCups (L := L) _ 0 r).shift r
  have v₃ := hw.append ((v₁.cast rfl (by omega)).append v₂)
  have h₃ := IsotopicB.interchange w hw (nestCaps r) 0 (l + m + r) n (Nat.zero_add _).symm
    (Nat.zero_add n).symm [] ((nestCups r).map (Slice.shift (l + m)))
    (by simpa only [map_shift_zero, List.append_assoc, List.nil_append] using v₃)
  have h₄ := IsotopicB.zigzag_left r (l + m) (l + m + r) rfl w []
    (by simpa only [List.append_assoc, List.append_nil] using v₃)
  simp only [map_shift_zero, List.append_assoc, List.nil_append, List.append_nil] at h₁ h₂ h₃ h₄ ⊢
  exact h₁.trans (h₂.trans (h₃.symm.trans h₄))

/-- Bending two lists of slices, the second inside the strings of the first, is bending the second
and then, inside its strings, the first. -/
theorem isotopicB_bend_append {s : Bool} {m n l r l' r' c : ℕ} {w w' : List (Slice L)}
    (hw : Valid s n w (l + m + r))
    (hb : Valid s m (bend m (l' + l) (r + r') (w' ++ w.map (Slice.shift l'))) c)
    (hb' : Valid s m (bend m l r w ++ (bend n l' r' w').map (Slice.shift l)) c) :
    IsotopicB s m c (bend m (l' + l) (r + r') (w' ++ w.map (Slice.shift l')))
      (bend m l r w ++ (bend n l' r' w').map (Slice.shift l)) := by
  have ht : Valid (shade s l) (m + r) (nestCaps l ++ (starWord w).map (Slice.shift l)) (l + n) := by
    have v₂ : Valid (shade s l) (l + (l + m + r) + 0) ((starWord w).map (Slice.shift l))
        (l + n + 0) := Valid.shift (by rw [shade_shade]; exact hw.star) 0
    exact ((valid_nestCaps _ (m + r) l).cast rfl (by omega)).append v₂
  have h₁ := IsotopicB.interchange _ ht (nestCaps r') 0 (l + n) (m + r) (Nat.zero_add _).symm
    (Nat.zero_add _).symm ((nestCaps r).map (Slice.shift m))
    ((nestCaps l').map (Slice.shift l) ++ (starWord w').map (Slice.shift (l + l')))
    (a := m) (b := c) (s := s) (by
      simpa only [bend, map_shift_zero, List.map_append, map_shift_map_shift, Nat.zero_add,
        List.append_assoc] using hb')
  have e : l' + l + l' = l + (l' + l') := by omega
  have h₂ := IsotopicB.interchange (nestCaps l') (valid_nestCaps (L := L) s 0 l') (starWord w) l
    (l + (l' + l')) l (by omega) rfl
    ((nestCaps r).map (Slice.shift m) ++ ((nestCaps r').map (Slice.shift (m + r)) ++ nestCaps l))
    ((starWord w').map (Slice.shift (l + l'))) (a := m) (b := c) (s := s) (by
      simpa only [bend, starWord_append, starWord_map_shift, nestCaps_add, Nat.add_comm l' l,
        map_shift_zero, List.map_append, map_shift_map_shift, Nat.add_assoc,
        List.append_assoc] using hb)
  simp only [bend, starWord_append, starWord_map_shift, nestCaps_add, Nat.add_comm l' l,
    map_shift_zero, List.map_append, map_shift_map_shift, Nat.add_assoc, Nat.zero_add,
    List.append_assoc] at h₁ h₂ ⊢
  exact h₂.trans h₁.symm

end Bend

/-! ### Isotopies above and below the hole -/

/-- An isotopy move of cups and caps stays one over any labels. -/
theorem step_plainWord {p : Sigma L → Prop} {w w' : List (ℕ × Bool)}
    (h : Step (fun _ => True) (plainWord w : List (Slice fun _ => Empty)) (plainWord w')) :
    Step p (plainWord w : List (Slice L)) (plainWord w') := by
  let f : Slice (fun _ => Empty) → Slice L := Slice.relabel fun _ x => x.elim
  have e : ∀ v : List (ℕ × Bool), (plainWord v : List (Slice L)) = (plainWord v).map f := fun v => by
    simp [plainWord, plainSlice, f, Slice.relabel]
  rw [e w, e w']
  obtain ⟨u, v, l, l', hu, hu', h⟩ := h
  rw [hu, hu']
  refine ⟨u.map f, v.map f, l.map f, l'.map f, by simp, by simp, ?_⟩
  rcases h with ⟨⟨i, rfl | rfl⟩, rfl⟩ | ⟨g, t, d, rfl, rfl⟩ | ⟨_, _, x, -⟩
  · exact Or.inl ⟨⟨i, Or.inl rfl⟩, rfl⟩
  · exact Or.inl ⟨⟨i, Or.inr rfl⟩, rfl⟩
  · refine Or.inr (Or.inl ⟨f g, t.map id fun x => ⟨x.1, x.2.elim⟩, d, ?_, ?_⟩)
    · simp [f, Slice.relabel_mk, Slice.pos_relabel, Slice.bot_relabel]
    · simp [f, Slice.relabel_mk, Slice.pos_relabel, Slice.top_relabel]
  · exact x.elim

/-- A list of slices without labels is a list of cups and caps. -/
theorem exists_plainWord_eq (x : List (Slice fun _ => Empty)) :
    ∃ w : List (ℕ × Bool), plainWord w = x := by
  induction x with
  | nil => exact ⟨[], rfl⟩
  | cons g x ih =>
    obtain ⟨w, rfl⟩ := ih
    rcases g with ⟨i, c | ⟨_, y⟩⟩
    · exact ⟨(i, c) :: w, rfl⟩
    · exact y.elim

/-- A list of cups and caps can be read off its slices. -/
theorem plainWord_injective :
    Function.Injective (plainWord : List (ℕ × Bool) → List (Slice L)) :=
  List.map_injective_iff.2 fun x y h => by simpa [plainSlice, Prod.ext_iff] using h

variable {a b c : ShadedObj}

/-- Replacing cups and caps in one place of a tangle by isotopic ones gives an isotopic tangle. -/
theorem isIsotopic_of_isotopicB {n m : ℕ} (F : ∀ w, PlainValid n w m → AnnularTLTangle a b)
    {u v : List (Slice (Holed fun _ => Empty))}
    (hF : ∀ w hw, (F w hw).word = u ++ plainWord w ++ v) {w w' : List (ℕ × Bool)}
    (h : IsotopicB (L := fun _ => Empty) false n m (plainWord w) (plainWord w'))
    (hw : PlainValid n w m) (hw' : PlainValid n w' m) : (F w hw).IsIsotopic (F w' hw') := by
  suffices key : ∀ x y, IsotopicB (L := fun _ => Empty) false n m x y → ∀ w w' hw hw',
      plainWord w = x → plainWord w' = y → (F w hw).IsIsotopic (F w' hw') from
    key _ _ h w w' hw hw' rfl rfl
  intro x y h
  induction h with
  | rel x y h =>
    rintro w w' hw hw' rfl rfl
    refine Relation.EqvGen.rel _ _ ?_
    show Step _ (F w hw).word (F w' hw').word
    rw [hF, hF]
    exact ((step_plainWord h.2.2).append_left u).append_right v
  | refl x =>
    rintro w w' hw hw' rfl e
    obtain rfl := plainWord_injective e
    exact Relation.EqvGen.refl _
  | symm x y _ ih => exact fun w w' hw hw' e e' => Relation.EqvGen.symm _ _ (ih w' w hw' hw e' e)
  | trans x y z h₁ _ ih₁ ih₂ =>
    intro w w' hw hw' e e'
    obtain ⟨w₀, rfl⟩ := exists_plainWord_eq y
    have hw₀ : PlainValid n w₀ m := (IsotopicB.valid_iff h₁).1 (e ▸ hw)
    exact Relation.EqvGen.trans _ _ _ (ih₁ w w₀ hw hw₀ e rfl) (ih₂ w₀ w' hw₀ hw' rfl e')

/-- Tangles with as many strings beside the hole and with isotopic cups and caps above it and below
it are isotopic. -/
theorem isIsotopic_of_above_below {T T' : AnnularTLTangle a b} (hl : T.left = T'.left)
    (hr : T.right = T'.right)
    (h : IsotopicB (L := fun _ => Empty) false b.weight (T'.left + a.weight + T'.right)
      (plainWord T.above) (plainWord T'.above))
    (h' : IsotopicB (L := fun _ => Empty) false (T'.left + a.weight + T'.right) b.weight
      (plainWord T.below) (plainWord T'.below)) : T.IsIsotopic T' := by
  obtain ⟨l, r, A, B, hA, hB, hs⟩ := T
  obtain ⟨l', r', A', B', hA', hB', hs'⟩ := T'
  obtain rfl : l = l' := hl
  obtain rfl : r = r' := hr
  exact Relation.EqvGen.trans _ _ _
    (isIsotopic_of_isotopicB (fun w hw => ⟨l, r, w, B, hw, hB, hs⟩) (u := [])
      (v := (l, Sum.inr ⟨a.weight, none⟩) :: plainWord B) (fun _ _ => rfl) h hA hA')
    (isIsotopic_of_isotopicB (fun w hw => ⟨l, r, A', w, hA', hw, hs⟩)
      (u := plainWord A' ++ [(l, Sum.inr ⟨a.weight, none⟩)]) (v := [])
      (fun _ _ => by simp [AnnularTLTangle.word]) h' hB hB')

/-! ### Turning inside out -/

/-- There are no labels, so that their adjoint is no choice. -/
private abbrev emptyStar : InvolutiveStar Empty where
  star := id
  star_involutive _ := rfl

attribute [local instance] emptyStar

/-- The part above the hole of a tangle turned inside out. -/
theorem plainWord_adjoint_above (T : AnnularTLTangle a b) :
    (plainWord T.adjoint.above : List (Slice fun _ => Empty)) =
      bend a.weight T.left T.right (plainWord T.above) := by
  simp only [AnnularTLTangle.adjoint, bend, plainWord_append, plainWord_plainCaps,
    plainWord_plainShift, plainWord_plainStar, map_shift_zero]
  rfl

/-- The part below the hole of a tangle turned inside out, reflected. -/
theorem starWord_plainWord_adjoint_below (T : AnnularTLTangle a b) :
    starWord (plainWord T.adjoint.below : List (Slice fun _ => Empty)) =
      bend a.weight T.left T.right (starWord (plainWord T.below)) := by
  simp only [AnnularTLTangle.adjoint, bend, plainWord_append, plainWord_plainCups,
    plainWord_plainShift, plainWord_plainStar, map_shift_zero, starWord_append, starWord_map_shift,
    starWord_involutive, List.append_assoc]
  have e : ∀ n, starWord ((List.range n).reverse.map Slice.cup : List (Slice fun _ => Empty)) =
    nestCaps n := starWord_nestCups
  rw [e, e]

/-- Turning an annular tangle inside out twice gives the tangle back, up to isotopy. -/
theorem isIsotopic_adjoint_adjoint (T : AnnularTLTangle a b) :
    T.adjoint.adjoint.IsIsotopic T := by
  refine isIsotopic_of_above_below rfl rfl ?_ ?_
  · have hv := T.adjoint.adjoint.above_valid
    unfold PlainValid at hv
    rw [plainWord_adjoint_above, plainWord_adjoint_above] at hv ⊢
    exact isotopicB_bend_bend T.above_valid hv
  · have hv := Valid.star T.adjoint.adjoint.below_valid
    rw [← starWord_involutive (plainWord T.adjoint.adjoint.below),
      ← starWord_involutive (plainWord T.below)]
    rw [starWord_plainWord_adjoint_below, starWord_plainWord_adjoint_below] at hv ⊢
    exact (isotopicB_bend_bend (Valid.star T.below_valid) hv).reflect

/-- Turning glued annular tangles inside out reverses the gluing, up to isotopy. -/
theorem isIsotopic_adjoint_comp (S : AnnularTLTangle b c) (T : AnnularTLTangle a b) :
    (S.comp T).adjoint.IsIsotopic (T.adjoint.comp S.adjoint) := by
  refine isIsotopic_of_above_below (Nat.add_comm _ _) (Nat.add_comm _ _) ?_ ?_
  · have e₁ : (plainWord (S.comp T).adjoint.above : List (Slice fun _ => Empty)) =
        bend a.weight (S.left + T.left) (T.right + S.right)
          (plainWord S.above ++ (plainWord T.above).map (Slice.shift S.left)) := by
      rw [plainWord_adjoint_above, AnnularTLTangle.comp, plainWord_append, plainWord_plainShift]
    have e₂ : (plainWord (T.adjoint.comp S.adjoint).above : List (Slice fun _ => Empty)) =
        bend a.weight T.left T.right (plainWord T.above) ++
          (bend b.weight S.left S.right (plainWord S.above)).map (Slice.shift T.left) := by
      rw [← plainWord_adjoint_above, ← plainWord_adjoint_above, ← plainWord_plainShift,
        ← plainWord_append]
      rfl
    have hv := (S.comp T).adjoint.above_valid.cast rfl
      (show _ = (T.adjoint.comp S.adjoint).left + c.weight + (T.adjoint.comp S.adjoint).right by
        simp only [AnnularTLTangle.comp, AnnularTLTangle.adjoint]; omega)
    have hv' := (T.adjoint.comp S.adjoint).above_valid
    unfold PlainValid at hv hv'
    rw [e₁] at hv ⊢
    rw [e₂] at hv' ⊢
    exact isotopicB_bend_append T.above_valid hv hv'
  · have e₁ : starWord (plainWord (S.comp T).adjoint.below : List (Slice fun _ => Empty)) =
        bend a.weight (S.left + T.left) (T.right + S.right) (starWord (plainWord S.below) ++
          (starWord (plainWord T.below)).map (Slice.shift S.left)) := by
      rw [starWord_plainWord_adjoint_below, AnnularTLTangle.comp, plainWord_append,
        plainWord_plainShift, starWord_append, starWord_map_shift]
    have e₂ : starWord (plainWord (T.adjoint.comp S.adjoint).below : List (Slice fun _ => Empty)) =
        bend a.weight T.left T.right (starWord (plainWord T.below)) ++
          (bend b.weight S.left S.right (starWord (plainWord S.below))).map
            (Slice.shift T.left) := by
      rw [← starWord_plainWord_adjoint_below, ← starWord_plainWord_adjoint_below,
        ← starWord_map_shift, ← plainWord_plainShift, ← starWord_append, ← plainWord_append]
      rfl
    have hv := Valid.star ((S.comp T).adjoint.below_valid.cast
      (show _ = (T.adjoint.comp S.adjoint).left + c.weight + (T.adjoint.comp S.adjoint).right by
        simp only [AnnularTLTangle.comp, AnnularTLTangle.adjoint]; omega) rfl)
    have hv' := Valid.star (T.adjoint.comp S.adjoint).below_valid
    rw [← starWord_involutive (plainWord (S.comp T).adjoint.below),
      ← starWord_involutive (plainWord (T.adjoint.comp S.adjoint).below)]
    rw [e₁] at hv ⊢
    rw [e₂] at hv' ⊢
    exact (isotopicB_bend_append (Valid.star T.below_valid) hv hv').reflect

end FurtherTheory
