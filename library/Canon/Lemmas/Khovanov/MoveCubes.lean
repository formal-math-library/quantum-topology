/-
The cubes of circles of two diagrams that differ by a first or second Reidemeister move.
-/
import Canon.Lemmas.Khovanov.EraseFace
import Canon.Lemmas.Khovanov.BigonMatching

/-!
# Curls and bigons of diagrams in the cube of circles

For a diagram `D'` obtained from a diagram `D` by adding a curl (`Diagram.PD.AddsCurl`), the
cubes of circles of the two diagrams are in the situation of `KhovanovB.CubeFace.IsCurl`: the
smoothing of the new crossing that does not close the loop gives the circles of `D`, the other
one gives one more circle, the loop of the curl.  For a diagram obtained by pushing one strand
over another (`Diagram.PD.AddsBigon`), the cube is in the situation of
`KhovanovB.CubeFace.exists_matching_of_isBigon`.

## Main results

* `KhovanovB.CubeFace.IsFace.congr_points`: the map of points of a face may be changed as long as
  the circles through the image points stay the same.
* `Diagram.PD.exists_isCurl_of_erasesVia`, `Diagram.PD.AddsCurl.exists_isCurl`: the cube of a
  diagram with a curl added.
* `Diagram.PD.exists_isFace_of_bigon_relabelDart`, `Diagram.PD.AddsBigon.exists_isBigon_face`:
  the cube of a planar diagram in which a strand has been pushed over another one has a bigon,
  and the cube of the original diagram is the face in which the two new crossings are smoothed so
  as to separate the strands.
-/

namespace KhovanovB

namespace CubeFace

variable {ι ι' X X' : Type*} [DecidableEq ι] [DecidableEq ι']
  {Circ : (ι → Bool) → Type*} {Circ' : (ι' → Bool) → Type*}
  {circ : ∀ s, X → Circ s} {p q : ι → X} {circ' : ∀ s, X' → Circ' s} {p' q' : ι' → X'}
  {j : ι → ι'} {ext : (ι → Bool) → ι' → Bool} {φ : X → X'}

/-- A face without spectator circle stays a face when the image of every point is moved along
its circle in all the states of the face. -/
theorem IsFace.congr_points (hF : IsFace circ p q circ' p' q' j ext φ ∅) (φ' : X → X')
    (hφ' : ∀ s x, circ' (ext s) (φ' x) = circ' (ext s) (φ x)) :
    IsFace circ p q circ' p' q' j ext φ' ∅ where
  surj := hF.surj
  surj' := hF.surj'
  inj := hF.inj
  ext_apply := hF.ext_apply
  ext_update := hF.ext_update
  ext_off := hF.ext_off
  iff := fun s x y => by
    rw [hφ', hφ']
    exact hF.iff s x y
  cover := fun s x' hx' => by
    obtain ⟨x, hx⟩ := hF.cover s x' hx'
    exact ⟨x, hx.trans (hφ' s x).symm⟩
  spect := hF.spect
  notMem := fun x => Set.notMem_empty _
  marked := fun s c => by
    rw [hφ', hφ']
    exact hF.marked s c

end CubeFace

end KhovanovB

namespace Diagram

namespace PD

open KhovanovB.CubeFace ReidemeisterII

/-- A transposition of two darts at one crossing acts on the labels of the darts there. -/
theorem swap_dart_apply {n : ℕ} (c : Fin n) (i i' k : ZMod 4) :
    Equiv.swap ((c, i) : Fin n × ZMod 4) (c, i') (c, k) = (c, Equiv.swap i i' k) := by
  by_cases h1 : k = i
  · subst h1
    rw [Equiv.swap_apply_left, Equiv.swap_apply_left]
  · by_cases h2 : k = i'
    · subst h2
      rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne
        (fun h => h1 (congrArg Prod.snd h)) (fun h => h2 (congrArg Prod.snd h))]

variable {D D' : PD}

/-- **The cube of a diagram with a curl, with the images of the arcs.**  Let `D` be the diagram
`D'` with the crossing of a dart `d` erased, where an arc of `D'` joins `d` to the next dart
counterclockwise.  Then the cube of circles of `D'` is the cube of `D` with a curl added at that
crossing: the small circle is the arc of the loop, and it is present in the states that smooth
the crossing by `1` if `d` lies on the over strand, by `0` otherwise.  The map of arcs is such
that: in the states without small circle the image of the arc at a dart of `D` lies on the
circle of the corresponding dart of `D'`; a component of `D` without crossings that is one of
`D'` is mapped to itself; and a strand of `D'` that closes up is mapped to an arc which, in the
states without small circle, lies on the circle of the dart opposite to `d`, whose arc is not
the arc of the loop. -/
theorem exists_isCurl_of_erasesVia_relabelDart {d : D'.Dart} {f : D.Crossing → D'.Crossing}
    {r : D.Crossing → ZMod 4} (hd : D'.edge d = D'.rot d) (h : D'.ErasesVia [d.1] D f r) :
    ∃ (ext : Bool → D.State → D'.State) (φ : D.Edge → D'.Edge) (Z : D'.Edge),
      IsCurl D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2)) D'.circleOf
        (fun c => D'.edgeOf (c, 0)) (fun c => D'.edgeOf (c, 2)) f d.1 ext φ {D'.edgeOf d} Z
        (D'.isOver d) ∧
      (∀ (t : D.State) (x : D.Dart), D'.circleOf (ext (!D'.isOver d) t) (φ (D.edgeOf x)) =
        D'.dartCircle (ext (!D'.isOver d) t) (relabelDart f r x)) ∧
      (∀ (l : Fin D.loops) (hl : l.val < D'.loops), φ (Sum.inr l) = Sum.inr ⟨l.val, hl⟩) ∧
      (∀ l : Fin D.loops, ¬ l.val < D'.loops → ∀ t : D.State,
        D'.circleOf (ext (!D'.isOver d) t) (φ (Sum.inr l)) =
          D'.dartCircle (ext (!D'.isOver d) t) (D'.opp d)) ∧
      D'.edgeOf (D'.opp d) ≠ D'.edgeOf d := by
  classical
  obtain ⟨c, i⟩ := d
  have hf := h.2.1
  have hrange := h.2.2.1
  have hκ : ∀ x, f x ≠ c := (hrange c).1 (List.mem_singleton.2 rfl)
  have hcases : ∀ c', c' = c ∨ ∃ x, f x = c' := by
    intro c'
    by_cases hc' : ∃ x, f x = c'
    · exact Or.inr hc'
    · exact Or.inl (List.mem_singleton.1 ((hrange c').2 fun x hx => hc' ⟨x, hx⟩))
  let ext : Bool → D.State → D'.State := fun v t c' =>
    if hx : ∃ x, f x = c' then t hx.choose else v
  have hextκ : ∀ v t, ext v t c = v := fun v t => dif_neg fun ⟨x, hx⟩ => hκ x hx
  have hextf : ∀ v t x, ext v t (f x) = t x := by
    intro v t x
    have hx : ∃ y, f y = f x := ⟨x, rfl⟩
    show (if hx : ∃ y, f y = f x then t hx.choose else v) = t x
    rw [dif_pos hx, hf hx.choose_spec]
  -- the arcs and the over strand at the curl
  have he0 : D'.edge (c, i) = (c, i + 1) := hd
  have he1 : D'.edge (c, i + 1) = (c, i) := by rw [← he0, D'.edge_edge]
  have hov1 : D'.isOver (c, i + 1) = !D'.isOver (c, i) := D'.isOver_rot c i
  -- the conjugation of the smoothing that keeps the loop open
  have key : ∀ (i k : ZMod 4) (o v : Bool), v = !(decide (i = 1 ∨ i = 3) == o) →
      Equiv.swap i (i + 1) (Equiv.swap i (i + 1) k + 2) =
        if (decide (k = 1 ∨ k = 3) == o) = v then k + 1 else k - 1 := by decide
  have hπ : ∀ u : D'.Dart, Equiv.swap ((c, i) : D'.Dart) (c, i + 1)
      (Equiv.swap ((c, i) : D'.Dart) (c, i + 1) u) = u := fun u => Equiv.swap_apply_self _ _ u
  have hfix : ∀ u : D'.Dart, u.1 ∉ [c] → Equiv.swap ((c, i) : D'.Dart) (c, i + 1) u = u := by
    intro u hu
    have hu' : u.1 ≠ c := fun hc => hu (List.mem_singleton.2 hc)
    exact Equiv.swap_apply_of_ne_of_ne (fun hc => hu' (congrArg Prod.fst hc))
      (fun hc => hu' (congrArg Prod.fst hc))
  have hedge : ∀ u : D'.Dart, Equiv.swap ((c, i) : D'.Dart) (c, i + 1)
      (D'.edge (Equiv.swap ((c, i) : D'.Dart) (c, i + 1) u)) = D'.edge u := by
    intro u
    by_cases h1 : u = (c, i)
    · rw [h1, Equiv.swap_apply_left, he1, Equiv.swap_apply_left, he0]
    · by_cases h2 : u = (c, i + 1)
      · rw [h2, Equiv.swap_apply_right, he0, Equiv.swap_apply_right, he1]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
        refine Equiv.swap_apply_of_ne_of_ne (fun hc => h2 ?_) (fun hc => h1 ?_)
        · rw [← D'.edge_edge u, hc, he0]
        · rw [← D'.edge_edge u, hc, he1]
  have hsm : ∀ u : D'.Dart, u.1 ∈ [c] → Equiv.swap ((c, i) : D'.Dart) (c, i + 1)
      (D'.opp (Equiv.swap ((c, i) : D'.Dart) (c, i + 1) u)) =
        D'.smooth (fun _ => !D'.isOver (c, i)) u := by
    rintro ⟨c', k⟩ hu
    obtain rfl : c' = c := List.mem_singleton.1 hu
    have e : D'.smooth (fun _ => !D'.isOver (c', i)) (c', k) =
        (c', if D'.isOver (c', k) = !D'.isOver (c', i) then k + 1 else k - 1) := by
      unfold smooth
      split_ifs <;> rfl
    rw [e, swap_dart_apply]
    show Equiv.swap ((c', i) : D'.Dart) (c', i + 1) (c', Equiv.swap i (i + 1) k + 2) = _
    rw [swap_dart_apply, D'.isOver_eq c' k, D'.isOver_eq c' i]
    exact congrArg (Prod.mk c') (key i k (D'.oddOver c') _ rfl)
  obtain ⟨φ, hF, hφd, hφl, hφc⟩ := h.exists_isFace_relabelDart (List.nodup_singleton c)
    (fun _ => !D'.isOver (c, i)) (ext (!D'.isOver (c, i))) (hextf _)
    (fun t c' hc' => by rw [List.mem_singleton.1 hc']; exact hextκ _ t)
    (Equiv.swap ((c, i) : D'.Dart) (c, i + 1)) hπ hfix hedge hsm
  -- the dart of the marked point outside the loop
  have hz : ∀ i : ZMod 4, (if i = 0 ∨ i = 3 then (2 : ZMod 4) else 0) = i + 2 ∨
      (if i = 0 ∨ i = 3 then (2 : ZMod 4) else 0) = i + 3 := by decide
  have hzW : ∀ k : ZMod 4, k = i + 2 ∨ k = i + 3 → D'.edgeOf (c, k) ≠ D'.edgeOf (c, i) := by
    have hk : ∀ i k : ZMod 4, k = i + 2 ∨ k = i + 3 → k ≠ i ∧ k ≠ i + 1 := by decide
    intro k hk' heq
    rcases (edgeOf_eq_edgeOf_iff (D := D') (c, k) (c, i)).1 heq with h1 | h1
    · exact (hk i k hk').1 (congrArg Prod.snd h1).symm
    · have h2 : ((c, k) : D'.Dart) = (c, i + 1) := by rw [← he0, h1, D'.edge_edge]
      exact (hk i k hk').2 (congrArg Prod.snd h2)
  -- in the states that keep the loop open, the loop lies on the circle of the other darts
  have hopen : ∀ (s : D'.State), s c = !D'.isOver (c, i) → ∀ k : ZMod 4, k = i + 2 ∨ k = i + 3 →
      D'.dartCircle s (c, k) = D'.dartCircle s (c, i) := by
    intro s hs k hk
    rcases hk with rfl | rfl
    · have e : D'.smooth s (c, i + 1) = (c, i + 1 + 1) := if_pos (hov1.trans hs.symm)
      have h1 := D'.dartCircle_smooth s (c, i + 1)
      rw [e, ← he0, D'.dartCircle_edge, add_assoc] at h1
      exact h1
    · have e : D'.smooth s (c, i) = (c, i - 1) := if_neg (by
        rw [hs]
        cases D'.isOver (c, i) <;> simp)
      have h1 := D'.dartCircle_smooth s (c, i)
      rw [e] at h1
      have e3 : i + 3 = i - 1 := by
        have : ∀ i : ZMod 4, i + 3 = i - 1 := by decide
        exact this i
      rw [e3]
      exact h1
  -- in the other states the loop is a circle of its own
  have hclosed : ∀ (s : D'.State), s c = D'.isOver (c, i) → ∀ u : D'.Dart,
      D'.dartCircle s (c, i) = D'.dartCircle s u ↔ (u = (c, i) ∨ u = (c, i + 1)) := by
    intro s hs u
    have es0 : D'.smooth s (c, i) = (c, i + 1) := if_pos hs.symm
    have es1 : D'.smooth s (c, i + 1) = (c, i) := by
      rw [← es0]
      exact D'.smooth_involutive s (c, i)
    constructor
    · intro hu
      rw [dartCircle_eq_iff_linked] at hu
      have hS : ∀ x y : D'.Dart, Linked D'.edge (D'.smooth s) x y →
          ((x = (c, i) ∨ x = (c, i + 1)) ↔ (y = (c, i) ∨ y = (c, i + 1))) := by
        intro x y hxy
        refine Linked.rec_on (r := fun x y : D'.Dart =>
          (x = (c, i) ∨ x = (c, i + 1)) ↔ (y = (c, i) ∨ y = (c, i + 1)))
          ⟨fun _ => Iff.rfl, fun h => h.symm, fun h h' => h.trans h'⟩ ?_ ?_ hxy
        · intro x
          constructor
          · rintro (rfl | rfl)
            · exact Or.inr he0
            · exact Or.inl he1
          · rintro (hx | hx)
            · right
              rw [← D'.edge_edge x, hx, he0]
            · left
              rw [← D'.edge_edge x, hx, he1]
        · intro x
          constructor
          · rintro (rfl | rfl)
            · exact Or.inr es0
            · exact Or.inl es1
          · rintro (hx | hx)
            · right
              rw [← D'.smooth_involutive s x, hx, es0]
            · left
              rw [← D'.smooth_involutive s x, hx, es1]
      exact (hS _ _ hu).1 (Or.inl rfl)
    · rintro (rfl | rfl)
      · rfl
      · rw [← he0, D'.dartCircle_edge]
  refine ⟨ext, fun x => if φ x = D'.edgeOf (c, i) then
      D'.edgeOf (c, if i = 0 ∨ i = 3 then (2 : ZMod 4) else 0) else φ x,
    D'.edgeOf (c, if i = 0 ∨ i = 3 then (2 : ZMod 4) else 0), ?_, ?_, ?_, ?_,
    hzW (i + 2) (Or.inl rfl)⟩
  refine
    { face := hF.congr_points _ fun s x => ?_
      ext_κ := hextκ
      ext_j := hextf
      cases := hcases
      surj' := fun s => D'.circleOf_surjective _
      nonempty := ⟨_, rfl⟩
      Z_notMem := fun hZ => hzW _ (hz i) hZ
      notMem := fun x => ?_
      small := fun s w hw y => ?_
      pq_κ := ?_
      pq_other := fun x => ⟨fun hx => ?_, fun hx => ?_⟩ }
  · by_cases hx : φ x = D'.edgeOf (c, i)
    · rw [if_pos hx, hx, circleOf_edgeOf, circleOf_edgeOf]
      exact hopen _ (hextκ _ s) _ (hz i)
    · rw [if_neg hx]
  · by_cases hx : φ x = D'.edgeOf (c, i)
    · rw [if_pos hx]
      exact fun hZ => hzW _ (hz i) hZ
    · rw [if_neg hx]
      exact hx
  · obtain rfl : w = D'.edgeOf (c, i) := hw
    induction y using D'.edge_cases with
    | dart u =>
      rw [circleOf_edgeOf, circleOf_edgeOf, hclosed _ (hextκ _ s) u, Set.mem_singleton_iff,
        edgeOf_eq_edgeOf_iff]
      constructor
      · rintro (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr he1.symm
      · rintro (hu | hu)
        · exact Or.inl hu.symm
        · right
          rw [← D'.edge_edge u, ← hu, he0]
    | loop l =>
      constructor
      · intro hl
        exact absurd hl (D'.dartCircle_ne_loopCircle _ _ l)
      · intro hl
        exact absurd hl Sum.inr_ne_inl
  · have hi4 : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
    have hi := hi4 i
    have e01 : D'.edgeOf (c, i + 1) = D'.edgeOf (c, i) :=
      ((edgeOf_eq_edgeOf_iff (D := D') (c, i + 1) (c, i)).2 (Or.inr he1.symm))
    rcases hi with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨e01, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨e01, rfl⟩
  · rcases (edgeOf_eq_edgeOf_iff (D := D') (f x, 0) (c, i)).1 hx with h1 | h1
    · exact hκ x (congrArg Prod.fst h1).symm
    · have h2 : ((f x, 0) : D'.Dart) = (c, i + 1) := by rw [← he0, h1, D'.edge_edge]
      exact hκ x (congrArg Prod.fst h2)
  · rcases (edgeOf_eq_edgeOf_iff (D := D') (f x, 2) (c, i)).1 hx with h1 | h1
    · exact hκ x (congrArg Prod.fst h1).symm
    · have h2 : ((f x, 2) : D'.Dart) = (c, i + 1) := by rw [← he0, h1, D'.edge_edge]
      exact hκ x (congrArg Prod.fst h2)
  · -- the images of the arcs at the darts
    intro t x
    show D'.circleOf (ext (!D'.isOver (c, i)) t) (if φ (D.edgeOf x) = D'.edgeOf (c, i) then
      D'.edgeOf (c, if i = 0 ∨ i = 3 then (2 : ZMod 4) else 0) else φ (D.edgeOf x)) = _
    by_cases hx : φ (D.edgeOf x) = D'.edgeOf (c, i)
    · rw [if_pos hx, ← hφd, hx, circleOf_edgeOf, circleOf_edgeOf]
      exact hopen _ (hextκ _ t) _ (hz i)
    · rw [if_neg hx, hφd]
  · -- the components without crossings
    intro l hl
    show (if φ (Sum.inr l) = D'.edgeOf (c, i) then
      D'.edgeOf (c, if i = 0 ∨ i = 3 then (2 : ZMod 4) else 0) else φ (Sum.inr l)) = _
    rw [hφl l hl]
    exact if_neg fun h' => Sum.inr_ne_inl h'
  · -- the strands that close up
    intro l hl t
    obtain ⟨⟨c', k⟩, hu, hφu⟩ := hφc l hl
    obtain rfl : c' = c := List.mem_singleton.1 hu
    have hs := hextκ (!D'.isOver (c', i)) t
    have h2 : D'.dartCircle (ext (!D'.isOver (c', i)) t) (D'.opp (c', i)) =
        D'.dartCircle (ext (!D'.isOver (c', i)) t) (c', i) := hopen _ hs _ (Or.inl rfl)
    show D'.circleOf (ext (!D'.isOver (c', i)) t) (if φ (Sum.inr l) = D'.edgeOf (c', i) then
      D'.edgeOf (c', if i = 0 ∨ i = 3 then (2 : ZMod 4) else 0) else φ (Sum.inr l)) = _
    rw [h2]
    by_cases hx : φ (Sum.inr l) = D'.edgeOf (c', i)
    · rw [if_pos hx, circleOf_edgeOf]
      exact hopen _ hs _ (hz i)
    · rw [if_neg hx, hφu, circleOf_edgeOf]
      have hk4 : ∀ i k : ZMod 4, k = i ∨ k = i + 1 ∨ k = i + 2 ∨ k = i + 3 := by decide
      rcases hk4 i k with rfl | rfl | rfl | rfl
      · rfl
      · rw [← he0, D'.dartCircle_edge]
      · exact hopen _ hs _ (Or.inl rfl)
      · exact hopen _ hs _ (Or.inr rfl)

/-- **The cube of a diagram with a curl.**  Let `D` be the diagram `D'` with the crossing of a
dart `d` erased, where an arc of `D'` joins `d` to the next dart counterclockwise.  Then the cube
of circles of `D'` is the cube of `D` with a curl added at that crossing: the small circle is the
arc of the loop, and it is present in the states that smooth the crossing by `1` if `d` lies on
the over strand, by `0` otherwise. -/
theorem exists_isCurl_of_erasesVia {d : D'.Dart} {f : D.Crossing → D'.Crossing}
    {r : D.Crossing → ZMod 4} (hd : D'.edge d = D'.rot d) (h : D'.ErasesVia [d.1] D f r) :
    ∃ (ext : Bool → D.State → D'.State) (φ : D.Edge → D'.Edge) (Z : D'.Edge),
      IsCurl D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2)) D'.circleOf
        (fun c => D'.edgeOf (c, 0)) (fun c => D'.edgeOf (c, 2)) f d.1 ext φ {D'.edgeOf d} Z
        (D'.isOver d) := by
  obtain ⟨ext, φ, Z, hC, -⟩ := exists_isCurl_of_erasesVia_relabelDart hd h
  exact ⟨ext, φ, Z, hC⟩

/-- **Adding a curl.**  If the diagram `D'` is the diagram `D` with a curl added, then the cube
of circles of `D'` is the cube of `D` with a curl added, whose small circle is present in the
states that smooth the new crossing by `0` if the curl is positive and by `1` if it is
negative. -/
theorem AddsCurl.exists_isCurl {positive : Bool} (h : AddsCurl positive D D') :
    ∃ (f : D.Crossing → D'.Crossing) (κ : D'.Crossing) (ext : Bool → D.State → D'.State)
      (φ : D.Edge → D'.Edge) (W : Set D'.Edge) (Z : D'.Edge),
      IsCurl D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2)) D'.circleOf
        (fun c => D'.edgeOf (c, 0)) (fun c => D'.edgeOf (c, 2)) f κ ext φ W Z (!positive) := by
  obtain ⟨d, hd, hov, f, r, hE⟩ := h
  obtain ⟨ext, φ, Z, hC⟩ := exists_isCurl_of_erasesVia hd hE
  rw [hov] at hC
  exact ⟨f, d.1, ext, φ, _, Z, hC⟩

/-- **The kept layer of a bigon, with the images of the arcs.**  Let `D` be the diagram `D'` with
the crossings of two darts `a`, `b` erased, where the arc leaving at the dart after `a` ends at
`b` and the arc leaving at the dart after `b` ends at `a`, and let the darts `rep i` number the
strands of `D'` that close up, as in `Diagram.PD.ErasesVia.exists_closed_representatives`.
Smooth the two crossings so that neither `a` nor `b` is joined to the next dart.  Then the cube
of circles of `D` is a face, without spectator circle, of the cube of circles of `D'`, by a map
of arcs such that: in every state of the face the image of the arc at a dart of `D` lies on the
circle of the corresponding dart of `D'`; a component of `D` without crossings that is one of
`D'` is mapped to itself; the others are mapped, in their order, to arcs which in every state of
the face lie on the circles of the darts `rep i`, each of `a`, `b` being exchanged with the next
dart; and no arc is mapped to one of the two arcs of the bigon. -/
theorem exists_isFace_of_bigon_relabelDart {a b : D'.Dart} {f : D.Crossing → D'.Crossing}
    {r : D.Crossing → ZMod 4} (hne : a.1 ≠ b.1) (hab : D'.edge (D'.rot a) = b)
    (hba : D'.edge (D'.rot b) = a) (h : D'.ErasesVia [a.1, b.1] D f r)
    (rep : Fin (D'.closedStrands [a.1, b.1]) → D'.Dart)
    (hrep : ∀ s : D'.State,
      (∀ i w, Linked D'.edge (D'.passThrough [a.1, b.1] (D'.smooth s)) (rep i) w →
        w.1 ∈ [a.1, b.1]) ∧
      (∀ i i', Linked D'.edge (D'.passThrough [a.1, b.1] (D'.smooth s)) (rep i) (rep i') →
        i = i') ∧
      ∀ u, (∀ w, Linked D'.edge (D'.passThrough [a.1, b.1] (D'.smooth s)) u w →
          w.1 ∈ [a.1, b.1]) →
        ∃ i, Linked D'.edge (D'.passThrough [a.1, b.1] (D'.smooth s)) u (rep i)) :
    ∃ (ext : D.State → D'.State) (φ : D.Edge → D'.Edge),
      IsFace D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2)) D'.circleOf
        (fun c => D'.edgeOf (c, 0)) (fun c => D'.edgeOf (c, 2)) f ext φ ∅ ∧
      (∀ s, ext s a.1 = !D'.isOver a) ∧ (∀ s, ext s b.1 = !D'.isOver b) ∧
      (∀ c', c' = a.1 ∨ c' = b.1 ∨ ∃ c, f c = c') ∧
      (∀ (t : D.State) (x : D.Dart),
        D'.circleOf (ext t) (φ (D.edgeOf x)) = D'.dartCircle (ext t) (relabelDart f r x)) ∧
      (∀ (l : Fin D.loops) (hl : l.val < D'.loops), φ (Sum.inr l) = Sum.inr ⟨l.val, hl⟩) ∧
      (∀ (l : Fin D.loops) (_ : ¬ l.val < D'.loops)
        (hl' : l.val - D'.loops < D'.closedStrands [a.1, b.1]) (t : D.State),
        D'.circleOf (ext t) (φ (Sum.inr l)) = D'.dartCircle (ext t)
          ((Equiv.swap a (D'.rot a) * Equiv.swap b (D'.rot b)) (rep ⟨l.val - D'.loops, hl'⟩))) ∧
      ∀ x, φ x ≠ D'.edgeOf a ∧ φ x ≠ D'.edgeOf b := by
  classical
  obtain ⟨ca, ia⟩ := a
  obtain ⟨cb, ib⟩ := b
  have hne' : ca ≠ cb := hne
  have hf := h.2.1
  have hrange := h.2.2.1
  have hκa : ∀ x, f x ≠ ca := (hrange ca).1 (by simp)
  have hκb : ∀ x, f x ≠ cb := (hrange cb).1 (by simp)
  have hcases : ∀ c', c' = ca ∨ c' = cb ∨ ∃ x, f x = c' := by
    intro c'
    by_cases hc' : ∃ x, f x = c'
    · exact Or.inr (Or.inr hc')
    · have hm : c' ∈ [ca, cb] := (hrange c').2 fun x hx => hc' ⟨x, hx⟩
      rcases List.mem_cons.1 hm with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl (List.mem_singleton.1 h1))
  let σ : D'.State := fun c' => if c' = ca then !D'.isOver (ca, ia) else !D'.isOver (cb, ib)
  have hσa : σ ca = !D'.isOver (ca, ia) := if_pos rfl
  have hσb : σ cb = !D'.isOver (cb, ib) := if_neg (Ne.symm hne')
  let ext : D.State → D'.State := fun t c' => if hx : ∃ x, f x = c' then t hx.choose else σ c'
  have hextσ : ∀ t c', (∀ x, f x ≠ c') → ext t c' = σ c' := fun t c' hc' =>
    dif_neg fun ⟨x, hx⟩ => hc' x hx
  have hextf : ∀ t x, ext t (f x) = t x := by
    intro t x
    have hx : ∃ y, f y = f x := ⟨x, rfl⟩
    show (if hx : ∃ y, f y = f x then t hx.choose else σ (f x)) = t x
    rw [dif_pos hx, hf hx.choose_spec]
  -- the four arcs ends of the bigon
  have hra : D'.rot (ca, ia) = (ca, ia + 1) := rfl
  have hrb : D'.rot (cb, ib) = (cb, ib + 1) := rfl
  rw [hra] at hab
  rw [hrb] at hba
  have hab' : D'.edge (cb, ib) = (ca, ia + 1) := by rw [← hab, D'.edge_edge]
  have hba' : D'.edge (ca, ia) = (cb, ib + 1) := by rw [← hba, D'.edge_edge]
  -- the permutation exchanging the two sides of the bigon
  have hπ1 : ∀ k : ZMod 4, (Equiv.swap ((ca, ia) : D'.Dart) (ca, ia + 1) *
      Equiv.swap ((cb, ib) : D'.Dart) (cb, ib + 1)) (ca, k) = (ca, Equiv.swap ia (ia + 1) k) := by
    intro k
    have e1 : Equiv.swap ((cb, ib) : D'.Dart) (cb, ib + 1) (ca, k) = (ca, k) :=
      Equiv.swap_apply_of_ne_of_ne (fun hc => hne' (congrArg Prod.fst hc))
        (fun hc => hne' (congrArg Prod.fst hc))
    rw [Equiv.Perm.mul_apply, e1, swap_dart_apply]
  have hπ2 : ∀ k : ZMod 4, (Equiv.swap ((ca, ia) : D'.Dart) (ca, ia + 1) *
      Equiv.swap ((cb, ib) : D'.Dart) (cb, ib + 1)) (cb, k) = (cb, Equiv.swap ib (ib + 1) k) := by
    intro k
    have e1 : ∀ k' : ZMod 4, Equiv.swap ((ca, ia) : D'.Dart) (ca, ia + 1) (cb, k') = (cb, k') :=
      fun k' => Equiv.swap_apply_of_ne_of_ne (fun hc => hne' (congrArg Prod.fst hc).symm)
        (fun hc => hne' (congrArg Prod.fst hc).symm)
    rw [Equiv.Perm.mul_apply, swap_dart_apply, e1]
  have hπ3 : ∀ u : D'.Dart, u.1 ≠ ca → u.1 ≠ cb → (Equiv.swap ((ca, ia) : D'.Dart) (ca, ia + 1) *
      Equiv.swap ((cb, ib) : D'.Dart) (cb, ib + 1)) u = u := by
    intro u h1 h2
    have e1 : Equiv.swap ((cb, ib) : D'.Dart) (cb, ib + 1) u = u :=
      Equiv.swap_apply_of_ne_of_ne (fun hc => h2 (congrArg Prod.fst hc))
        (fun hc => h2 (congrArg Prod.fst hc))
    have e2 : Equiv.swap ((ca, ia) : D'.Dart) (ca, ia + 1) u = u :=
      Equiv.swap_apply_of_ne_of_ne (fun hc => h1 (congrArg Prod.fst hc))
        (fun hc => h1 (congrArg Prod.fst hc))
    rw [Equiv.Perm.mul_apply, e1, e2]
  have hsw : ∀ i k : ZMod 4, Equiv.swap i (i + 1) (Equiv.swap i (i + 1) k) = k :=
    fun i k => Equiv.swap_apply_self _ _ k
  have hs0 : ∀ i : ZMod 4, Equiv.swap i (i + 1) i = i + 1 := fun i => Equiv.swap_apply_left _ _
  have hs1 : ∀ i : ZMod 4, Equiv.swap i (i + 1) (i + 1) = i := fun i => Equiv.swap_apply_right _ _
  have hπ : ∀ u : D'.Dart, (Equiv.swap ((ca, ia) : D'.Dart) (ca, ia + 1) *
      Equiv.swap ((cb, ib) : D'.Dart) (cb, ib + 1)) ((Equiv.swap ((ca, ia) : D'.Dart) (ca, ia + 1) *
      Equiv.swap ((cb, ib) : D'.Dart) (cb, ib + 1)) u) = u := by
    rintro ⟨c', k⟩
    by_cases h1 : c' = ca
    · subst h1
      rw [hπ1, hπ1, hsw]
    · by_cases h2 : c' = cb
      · subst h2
        rw [hπ2, hπ2, hsw]
      · have e := hπ3 (c', k) h1 h2
        rw [e, e]
  have hfix : ∀ u : D'.Dart, u.1 ∉ [ca, cb] → (Equiv.swap ((ca, ia) : D'.Dart) (ca, ia + 1) *
      Equiv.swap ((cb, ib) : D'.Dart) (cb, ib + 1)) u = u := by
    intro u hu
    exact hπ3 u (fun hc => hu (by simp [hc])) (fun hc => hu (by simp [hc]))
  have hedge : ∀ u : D'.Dart, (Equiv.swap ((ca, ia) : D'.Dart) (ca, ia + 1) *
      Equiv.swap ((cb, ib) : D'.Dart) (cb, ib + 1)) (D'.edge ((Equiv.swap ((ca, ia) : D'.Dart)
      (ca, ia + 1) * Equiv.swap ((cb, ib) : D'.Dart) (cb, ib + 1)) u)) = D'.edge u := by
    intro u
    by_cases h1 : u = (ca, ia)
    · rw [h1, hπ1, hs0, hab, hπ2, hs0, hba']
    · by_cases h2 : u = (ca, ia + 1)
      · rw [h2, hπ1, hs1, hba', hπ2, hs1, hab]
      · by_cases h3 : u = (cb, ib)
        · rw [h3, hπ2, hs0, hba, hπ1, hs0, hab']
        · by_cases h4 : u = (cb, ib + 1)
          · rw [h4, hπ2, hs1, hab', hπ1, hs1, hba]
          · have hu : (Equiv.swap ((ca, ia) : D'.Dart) (ca, ia + 1) *
                Equiv.swap ((cb, ib) : D'.Dart) (cb, ib + 1)) u = u := by
              rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h3 h4,
                Equiv.swap_apply_of_ne_of_ne h1 h2]
            have he : ∀ v : D'.Dart, D'.edge u = v → u = D'.edge v := fun v hv => by
              rw [← hv, D'.edge_edge]
            rw [hu, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne
              (fun hc => h2 ((he _ hc).trans hab')) (fun hc => h1 ((he _ hc).trans hba)),
              Equiv.swap_apply_of_ne_of_ne
              (fun hc => h4 ((he _ hc).trans hba')) (fun hc => h3 ((he _ hc).trans hab))]
  have key : ∀ (i k : ZMod 4) (o v : Bool), v = !(decide (i = 1 ∨ i = 3) == o) →
      Equiv.swap i (i + 1) (Equiv.swap i (i + 1) k + 2) =
        if (decide (k = 1 ∨ k = 3) == o) = v then k + 1 else k - 1 := by decide
  have hsm : ∀ u : D'.Dart, u.1 ∈ [ca, cb] → (Equiv.swap ((ca, ia) : D'.Dart) (ca, ia + 1) *
      Equiv.swap ((cb, ib) : D'.Dart) (cb, ib + 1)) (D'.opp ((Equiv.swap ((ca, ia) : D'.Dart)
      (ca, ia + 1) * Equiv.swap ((cb, ib) : D'.Dart) (cb, ib + 1)) u)) = D'.smooth σ u := by
    rintro ⟨c', k⟩ hu
    have e : D'.smooth σ (c', k) = (c', if D'.isOver (c', k) = σ c' then k + 1 else k - 1) := by
      unfold smooth
      split_ifs <;> rfl
    rcases List.mem_cons.1 hu with h1 | h1
    · obtain rfl : c' = ca := h1
      rw [e, hπ1]
      show (Equiv.swap ((c', ia) : D'.Dart) (c', ia + 1) *
        Equiv.swap ((cb, ib) : D'.Dart) (cb, ib + 1)) (c', Equiv.swap ia (ia + 1) k + 2) = _
      rw [hπ1, hσa, D'.isOver_eq c' k, D'.isOver_eq c' ia]
      exact congrArg (Prod.mk c') (key ia k (D'.oddOver c') _ rfl)
    · obtain rfl : c' = cb := List.mem_singleton.1 h1
      rw [e, hπ2]
      show (Equiv.swap ((ca, ia) : D'.Dart) (ca, ia + 1) *
        Equiv.swap ((c', ib) : D'.Dart) (c', ib + 1)) (c', Equiv.swap ib (ib + 1) k + 2) = _
      rw [hπ2, hσb, D'.isOver_eq c' k, D'.isOver_eq c' ib]
      exact congrArg (Prod.mk c') (key ib k (D'.oddOver c') _ rfl)
  obtain ⟨φ, hF, hφd, hφl, hφc⟩ := h.exists_isFace_of_representatives σ ext hextf
    (fun t c' hc' => hextσ t c' ((hrange c').1 hc'))
    (Equiv.swap ((ca, ia) : D'.Dart) (ca, ia + 1) * Equiv.swap ((cb, ib) : D'.Dart) (cb, ib + 1))
    hπ hfix hedge hsm rep hrep
  have hexta : ∀ s, ext s ca = !D'.isOver (ca, ia) := fun s => (hextσ s ca hκa).trans hσa
  have hextb : ∀ s, ext s cb = !D'.isOver (cb, ib) := fun s => (hextσ s cb hκb).trans hσb
  -- a dart that a state does not join to the next dart lies on the circle of the dart before it
  have hprev : ∀ (s : D'.State) (c : D'.Crossing) (k : ZMod 4), s c = !D'.isOver (c, k) →
      D'.dartCircle s (c, k - 1) = D'.dartCircle s (c, k) := by
    intro s c k hs
    have e : D'.smooth s (c, k) = (c, k - 1) := if_neg (by
      rw [hs]
      cases D'.isOver (c, k) <;> simp)
    have h1 := D'.dartCircle_smooth s (c, k)
    rw [e] at h1
    exact h1
  -- the arcs at the darts before `a` and before `b` are not arcs of the bigon
  have hm1 : ∀ k : ZMod 4, k ≠ k - 1 ∧ k + 1 ≠ k - 1 := by decide
  have hWa : D'.edgeOf (ca, ia - 1) ≠ D'.edgeOf (ca, ia) ∧
      D'.edgeOf (ca, ia - 1) ≠ D'.edgeOf (cb, ib) := by
    constructor
    · intro heq
      rcases (edgeOf_eq_edgeOf_iff (D := D') (ca, ia - 1) (ca, ia)).1 heq with h1 | h1
      · exact (hm1 ia).1 (congrArg Prod.snd h1)
      · have h2 : ((cb, ib + 1) : D'.Dart) = (ca, ia - 1) := by
          rw [← hba', h1, D'.edge_edge]
        exact hne' (congrArg Prod.fst h2).symm
    · intro heq
      rcases (edgeOf_eq_edgeOf_iff (D := D') (ca, ia - 1) (cb, ib)).1 heq with h1 | h1
      · exact hne' (congrArg Prod.fst h1).symm
      · have h2 : ((ca, ia + 1) : D'.Dart) = (ca, ia - 1) := by
          rw [← hab', h1, D'.edge_edge]
        exact (hm1 ia).2 (congrArg Prod.snd h2)
  have hWb : D'.edgeOf (cb, ib - 1) ≠ D'.edgeOf (ca, ia) ∧
      D'.edgeOf (cb, ib - 1) ≠ D'.edgeOf (cb, ib) := by
    constructor
    · intro heq
      rcases (edgeOf_eq_edgeOf_iff (D := D') (cb, ib - 1) (ca, ia)).1 heq with h1 | h1
      · exact hne' (congrArg Prod.fst h1)
      · have h2 : ((cb, ib + 1) : D'.Dart) = (cb, ib - 1) := by
          rw [← hba', h1, D'.edge_edge]
        exact (hm1 ib).2 (congrArg Prod.snd h2)
    · intro heq
      rcases (edgeOf_eq_edgeOf_iff (D := D') (cb, ib - 1) (cb, ib)).1 heq with h1 | h1
      · exact (hm1 ib).1 (congrArg Prod.snd h1)
      · have h2 : ((ca, ia + 1) : D'.Dart) = (cb, ib - 1) := by
          rw [← hab', h1, D'.edge_edge]
        exact hne' (congrArg Prod.fst h2)
  -- the map of arcs, moved off the two arcs of the bigon
  let φ' : D.Edge → D'.Edge := fun x =>
    if φ x = D'.edgeOf (ca, ia) then D'.edgeOf (ca, ia - 1)
    else if φ x = D'.edgeOf (cb, ib) then D'.edgeOf (cb, ib - 1) else φ x
  have hφ' : ∀ s x, D'.circleOf (ext s) (φ' x) = D'.circleOf (ext s) (φ x) := by
    intro s x
    show D'.circleOf (ext s) (if φ x = D'.edgeOf (ca, ia) then D'.edgeOf (ca, ia - 1)
      else if φ x = D'.edgeOf (cb, ib) then D'.edgeOf (cb, ib - 1) else φ x) = _
    by_cases h1 : φ x = D'.edgeOf (ca, ia)
    · rw [if_pos h1, h1, circleOf_edgeOf, circleOf_edgeOf]
      exact hprev _ ca ia (hexta s)
    · by_cases h2 : φ x = D'.edgeOf (cb, ib)
      · rw [if_neg h1, if_pos h2, h2, circleOf_edgeOf, circleOf_edgeOf]
        exact hprev _ cb ib (hextb s)
      · rw [if_neg h1, if_neg h2]
  refine ⟨ext, φ', hF.congr_points φ' hφ', hexta, hextb, hcases,
    fun t x => (hφ' t _).trans (hφd t x), fun l hl => ?_,
    fun l hl hl' t => (hφ' t _).trans (by rw [hφc l hl hl']; rfl), fun x => ?_⟩
  · show (if φ (Sum.inr l) = D'.edgeOf (ca, ia) then D'.edgeOf (ca, ia - 1)
      else if φ (Sum.inr l) = D'.edgeOf (cb, ib) then D'.edgeOf (cb, ib - 1)
      else φ (Sum.inr l)) = _
    rw [hφl l hl]
    exact (if_neg fun h' => Sum.inr_ne_inl h').trans (if_neg fun h' => Sum.inr_ne_inl h')
  · show (if φ x = D'.edgeOf (ca, ia) then D'.edgeOf (ca, ia - 1)
        else if φ x = D'.edgeOf (cb, ib) then D'.edgeOf (cb, ib - 1) else φ x) ≠
        D'.edgeOf (ca, ia) ∧
      (if φ x = D'.edgeOf (ca, ia) then D'.edgeOf (ca, ia - 1)
        else if φ x = D'.edgeOf (cb, ib) then D'.edgeOf (cb, ib - 1) else φ x) ≠
        D'.edgeOf (cb, ib)
    by_cases h1 : φ x = D'.edgeOf (ca, ia)
    · rw [if_pos h1]
      exact hWa
    · by_cases h2 : φ x = D'.edgeOf (cb, ib)
      · rw [if_neg h1, if_pos h2]
        exact hWb
      · rw [if_neg h1, if_neg h2]
        exact ⟨h1, h2⟩

/-- **The cube of a diagram with a bigon, with the images of the arcs.**  Let `D'` be a planar
diagram and `D` the diagram `D'` with the crossings of two darts `a`, `b` erased, where the arc
leaving at the dart after `a` ends at `b`, the arc leaving at the dart after `b` ends at `a`,
and one of the two strands is the over strand at both crossings.  Then the cube of circles of
`D'` has a bigon at the two crossings, whose small circle consists of the two arcs of the bigon,
and the cube of circles of `D` is its face of the states that smooth the first crossing of the
bigon by `0` and the second by `1`, by a map of arcs as in
`Diagram.PD.exists_isFace_of_bigon_relabelDart`, for darts `rep i` that number the strands of
`D'` that close up. -/
theorem exists_isBigon_face_of_erasesVia {a b : D'.Dart} {f : D.Crossing → D'.Crossing}
    {r : D.Crossing → ZMod 4} (hD' : D'.IsPlanar) (hne : a.1 ≠ b.1)
    (hab : D'.edge (D'.rot a) = b) (hba : D'.edge (D'.rot b) = a)
    (hov : D'.isOver a ≠ D'.isOver b) (hE : D'.ErasesVia [a.1, b.1] D f r)
    (rep : Fin (D'.closedStrands [a.1, b.1]) → D'.Dart)
    (hrep : ∀ s : D'.State,
      (∀ i w, Linked D'.edge (D'.passThrough [a.1, b.1] (D'.smooth s)) (rep i) w →
        w.1 ∈ [a.1, b.1]) ∧
      (∀ i i', Linked D'.edge (D'.passThrough [a.1, b.1] (D'.smooth s)) (rep i) (rep i') →
        i = i') ∧
      ∀ u, (∀ w, Linked D'.edge (D'.passThrough [a.1, b.1] (D'.smooth s)) u w →
          w.1 ∈ [a.1, b.1]) →
        ∃ i, Linked D'.edge (D'.passThrough [a.1, b.1] (D'.smooth s)) u (rep i)) :
    ∃ (a' b' : D'.Crossing) (W : Set D'.Edge) (A B : D'.Edge) (ext : D.State → D'.State)
      (φ : D.Edge → D'.Edge),
      IsBigon D'.circleOf (fun c => D'.edgeOf (c, 0)) (fun c => D'.edgeOf (c, 2)) a' b' W A B ∧
      IsFace D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2)) D'.circleOf
        (fun c => D'.edgeOf (c, 0)) (fun c => D'.edgeOf (c, 2)) f ext φ ∅ ∧
      (∀ s, ext s a' = false) ∧ (∀ s, ext s b' = true) ∧
      (∀ c', c' = a' ∨ c' = b' ∨ ∃ c, f c = c') ∧
      (∀ w ∈ W, w = D'.edgeOf a ∨ w = D'.edgeOf b) ∧
      (∀ (t : D.State) (x : D.Dart),
        D'.circleOf (ext t) (φ (D.edgeOf x)) = D'.dartCircle (ext t) (relabelDart f r x)) ∧
      (∀ (l : Fin D.loops) (hl : l.val < D'.loops), φ (Sum.inr l) = Sum.inr ⟨l.val, hl⟩) ∧
      (∀ (l : Fin D.loops) (_ : ¬ l.val < D'.loops)
        (hl' : l.val - D'.loops < D'.closedStrands [a.1, b.1]) (t : D.State),
        D'.circleOf (ext t) (φ (Sum.inr l)) = D'.dartCircle (ext t)
          ((Equiv.swap a (D'.rot a) * Equiv.swap b (D'.rot b)) (rep ⟨l.val - D'.loops, hl'⟩))) ∧
      ∀ x, φ x ≠ D'.edgeOf a ∧ φ x ≠ D'.edgeOf b := by
  obtain ⟨ext, φ, hF, hFa, hFb, hcases, hφd, hφl, hφc, hφW⟩ :=
    exists_isFace_of_bigon_relabelDart hne hab hba hE rep hrep
  cases hoa : D'.isOver a with
  | true =>
    have hob : D'.isOver b = false := by
      cases hb : D'.isOver b
      · rfl
      · exact absurd (hoa.trans hb.symm) hov
    obtain ⟨A, B, hB⟩ := exists_isBigon hD' hne hab hba hoa hob
    refine ⟨a.1, b.1, _, A, B, ext, φ, hB, hF, fun s => ?_, fun s => ?_, hcases, fun w hw => hw,
      hφd, hφl, hφc, hφW⟩
    · rw [hFa, hoa]
      rfl
    · rw [hFb, hob]
      rfl
  | false =>
    have hob : D'.isOver b = true := by
      cases hb : D'.isOver b
      · exact absurd (hoa.trans hb.symm) hov
      · rfl
    obtain ⟨A, B, hB⟩ := exists_isBigon hD' (Ne.symm hne) hba hab hob hoa
    refine ⟨b.1, a.1, _, A, B, ext, φ, hB, hF, fun s => ?_, fun s => ?_, fun c' => ?_,
      fun w hw => Or.symm hw, hφd, hφl, hφc, hφW⟩
    · rw [hFb, hob]
      rfl
    · rw [hFa, hoa]
      rfl
    · rcases hcases c' with h1 | h1 | h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inl h1
      · exact Or.inr (Or.inr h1)

/-- **Adding a bigon.**  If the planar diagram `D'` is the diagram `D` with one strand pushed
over another, then the cube of circles of `D'` has a bigon at the two new crossings, and the
cube of circles of `D` is its face of the states that smooth the first of them by `0` and the
second by `1`. -/
theorem AddsBigon.exists_isBigon_face (h : AddsBigon D D') (hD' : D'.IsPlanar) :
    ∃ (a b : D'.Crossing) (W : Set D'.Edge) (A B : D'.Edge) (f : D.Crossing → D'.Crossing)
      (ext : D.State → D'.State) (φ : D.Edge → D'.Edge),
      IsBigon D'.circleOf (fun c => D'.edgeOf (c, 0)) (fun c => D'.edgeOf (c, 2)) a b W A B ∧
      IsFace D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2)) D'.circleOf
        (fun c => D'.edgeOf (c, 0)) (fun c => D'.edgeOf (c, 2)) f ext φ ∅ ∧
      (∀ s, ext s a = false) ∧ (∀ s, ext s b = true) ∧
      ∀ c', c' = a ∨ c' = b ∨ ∃ c, f c = c' := by
  obtain ⟨a, b, hne, hab, hba, hov, f, r, hE⟩ := h
  obtain ⟨rep, hrep⟩ := hE.exists_closed_representatives
    (List.nodup_cons.2 ⟨by simpa using hne, List.nodup_singleton b.1⟩)
  obtain ⟨a', b', W, A, B, ext, φ, hB, hF, hFa, hFb, hcases, -⟩ :=
    exists_isBigon_face_of_erasesVia hD' hne hab hba hov hE rep hrep
  exact ⟨a', b', W, A, B, f, ext, φ, hB, hF, hFa, hFb, hcases⟩

end PD

end Diagram
