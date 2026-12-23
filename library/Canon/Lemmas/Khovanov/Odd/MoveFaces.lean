/-
The cube of circles of a diagram with a curl or a bigon, marked along arrows.
-/
import Canon.Lemmas.Khovanov.MoveCubes
import Canon.Lemmas.Khovanov.Odd.PointHomology

/-!
# The first two moves, for any arrows

The cubes of circles of a code and of the code with a curl or a bigon added are in the situation
of a curl or a bigon with the marks at the darts `0` and `2` of every crossing.  They are so with
the marks of any arrows.

## Main results

* `KhovanovB.ReidemeisterII.IsBigon.exists_congr_marks`: other marks at a bigon.
* `KhovanovOdd.exists_isCurl_marks`, `KhovanovOdd.exists_isBigon_marks`: the two moves.
-/

namespace KhovanovB

open Function

variable {ι X : Type*} [DecidableEq ι] {Circ : (ι → Bool) → Type*}
  {circ : ∀ s, X → Circ s} {p q : ι → X}

/-- **Other marks at a bigon.**  Marks which, at the two crossings of the bigon, lie one in it
and one outside, elsewhere outside, and on the circles of the old marks, form a bigon. -/
theorem ReidemeisterII.IsBigon.exists_congr_marks {a b : ι} {W : Set X} {A B : X}
    (hB : ReidemeisterII.IsBigon circ p q a b W A B) {p₁ q₁ : ι → X}
    (ha : (p₁ a ∈ W ∧ q₁ a ∉ W) ∨ (q₁ a ∈ W ∧ p₁ a ∉ W))
    (hb : (p₁ b ∈ W ∧ q₁ b ∉ W) ∨ (q₁ b ∈ W ∧ p₁ b ∉ W))
    (hother : ∀ c, c ≠ a → c ≠ b → p₁ c ∉ W ∧ q₁ c ∉ W)
    (hmark : ∀ s c, (circ s (p₁ c) = circ s (p c) ∨ circ s (p₁ c) = circ s (q c)) ∧
      (circ s (q₁ c) = circ s (p c) ∨ circ s (q₁ c) = circ s (q c))) :
    ∃ A₁ B₁, ReidemeisterII.IsBigon circ p₁ q₁ a b W A₁ B₁ := by
  have key : ∀ (c : ι) (C x : X), x ∉ W → (p c ∈ W ∧ q c = C ∨ q c ∈ W ∧ p c = C) →
      (∀ t, circ t x = circ t (p c) ∨ circ t x = circ t (q c)) →
      ∀ s, s a = true → s b = false → circ s x = circ s C := by
    intro c C x hx hC hxc s hsa hsb
    have hne : ∀ w ∈ W, circ s w ≠ circ s x := fun w hw h =>
      hx ((hB.small s hsa hsb w hw x).1 h)
    rcases hC with ⟨hw, rfl⟩ | ⟨hw, rfl⟩
    · exact (hxc s).resolve_left fun h => hne _ hw h.symm
    · exact (hxc s).resolve_right fun h => hne _ hw h.symm
  obtain ⟨A₁, hA, hA₁, hAm⟩ : ∃ A₁, ((p₁ a ∈ W ∧ q₁ a = A₁) ∨ (q₁ a ∈ W ∧ p₁ a = A₁)) ∧
      A₁ ∉ W ∧ ∀ t, circ t A₁ = circ t (p a) ∨ circ t A₁ = circ t (q a) := by
    rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨_, Or.inl ⟨h1, rfl⟩, h2, fun t => (hmark t a).2⟩
    · exact ⟨_, Or.inr ⟨h1, rfl⟩, h2, fun t => (hmark t a).1⟩
  obtain ⟨B₁, hB', hB₁, hBm⟩ : ∃ B₁, ((p₁ b ∈ W ∧ q₁ b = B₁) ∨ (q₁ b ∈ W ∧ p₁ b = B₁)) ∧
      B₁ ∉ W ∧ ∀ t, circ t B₁ = circ t (p b) ∨ circ t B₁ = circ t (q b) := by
    rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨_, Or.inl ⟨h1, rfl⟩, h2, fun t => (hmark t b).2⟩
    · exact ⟨_, Or.inr ⟨h1, rfl⟩, h2, fun t => (hmark t b).1⟩
  exact ⟨A₁, B₁,
    { surj := hB.surj
      ne := hB.ne
      nonempty := hB.nonempty
      A_notMem := hA₁
      B_notMem := hB₁
      small := hB.small
      same_b := hB.same_b
      absorb_b := fun s hsa hsb w hw => (hB.absorb_b s hsa hsb w hw).trans
        ((hB.same_b s hsa hsb B hB.B_notMem B₁ hB₁).2
          (key b B B₁ hB₁ hB.pq_b hBm s hsa hsb).symm)
      same_a := hB.same_a
      absorb_a := fun s hsa hsb w hw => (hB.absorb_a s hsa hsb w hw).trans
        ((hB.same_a s hsa hsb A hB.A_notMem A₁ hA₁).2
          (key a A A₁ hA₁ hB.pq_a hAm s hsa hsb).symm)
      pq_other := hother
      pq_a := hA
      pq_b := hB' }⟩

end KhovanovB

namespace KhovanovOdd

open Diagram Diagram.PD Function KhovanovB _root_.ReidemeisterII

variable {D D' : PD}

/-- The marks of arrows lie on the circles of the marks at the darts `0` and `2`. -/
theorem circleOf_marks_eq_or (D : PD) (k : D.Crossing → ZMod 4) (s : D.State) (c : D.Crossing) :
    (D.circleOf s (tailMark D k c) = D.circleOf s (D.edgeOf (c, 0)) ∨
        D.circleOf s (tailMark D k c) = D.circleOf s (D.edgeOf (c, 2))) ∧
      (D.circleOf s (headMark D k c) = D.circleOf s (D.edgeOf (c, 0)) ∨
        D.circleOf s (headMark D k c) = D.circleOf s (D.edgeOf (c, 2))) :=
  ⟨LadybugFace.dartCircle_eq_or s c _, LadybugFace.dartCircle_eq_or s c _⟩

/-- Of two opposite darts exactly one is a given dart or the next one counterclockwise. -/
theorem corner_xor (i j : ZMod 4) :
    ((j = i ∨ j = i + 1) ∧ ¬ (j + 2 = i ∨ j + 2 = i + 1)) ∨
      ((j + 2 = i ∨ j + 2 = i + 1) ∧ ¬ (j = i ∨ j = i + 1)) := by
  revert i j
  decide

/-- **The cube of a diagram with a curl, for any arrows.** -/
theorem exists_isCurl_marks {positive : Bool} (h : AddsCurl positive D D')
    (k' : D'.Crossing → ZMod 4) :
    ∃ (f : D.Crossing → D'.Crossing) (r : D.Crossing → ZMod 4) (κ : D'.Crossing)
      (ext : Bool → D.State → D'.State) (φ : D.Edge → D'.Edge) (W : Set D'.Edge) (Z : D'.Edge),
      CubeFace.IsCurl D.circleOf (tailMark D (pullArrows f r k'))
          (headMark D (pullArrows f r k')) D'.circleOf (tailMark D' k') (headMark D' k') f κ ext φ
          W Z (!positive) ∧
        CubeFace.IsFace D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
          D'.circleOf (fun c => D'.edgeOf (c, 0)) (fun c => D'.edgeOf (c, 2)) f (ext positive) φ ∅ ∧
        (∀ t x, D'.circleOf (ext positive t) (φ (D.edgeOf x)) =
          D'.dartCircle (ext positive t) (relabelDart f r x)) ∧
        ∀ x i, D'.isOver (f x, i + r x) = D.isOver (x, i) := by
  obtain ⟨⟨c, i⟩, hd, hov, f, r, hE⟩ := h
  obtain ⟨ext, φ, Z, hC, hφ, -⟩ := exists_isCurl_of_erasesVia_relabelDart hd hE
  rw [hov] at hC
  replace hφ : ∀ t x, D'.circleOf (ext positive t) (φ (D.edgeOf x)) =
      D'.dartCircle (ext positive t) (relabelDart f r x) := fun t x => by
    have := hφ t x
    rwa [hov, Bool.not_not] at this
  have hF := hC.face
  rw [Bool.not_not] at hF
  have hF' : CubeFace.IsFace D.circleOf (tailMark D (pullArrows f r k'))
      (headMark D (pullArrows f r k')) D'.circleOf (tailMark D' k') (headMark D' k') f
      (ext (!!positive)) φ ∅ := by
    rw [Bool.not_not]
    refine { hF with marked := fun t x => Or.inl ⟨?_, ?_⟩ } <;>
      refine Eq.trans ?_ (hφ t (x, _)).symm <;>
      simp only [tailMark, headMark, relabelDart, pullArrows, circleOf_edgeOf]
    · rw [sub_add_cancel]
    · rw [show k' (f x) - r x + 2 + r x = k' (f x) + 2 by ring]
  have hmem : ∀ x, D'.edgeOf x ∈ ({D'.edgeOf (c, i)} : Set D'.Edge) ↔
      x = (c, i) ∨ x = (c, i + 1) := by
    intro x
    rw [Set.mem_singleton_iff, eq_comm, edgeOf_eq_edgeOf_iff, hd]
    rfl
  have hκ : ∀ j, D'.edgeOf (c, j) ∈ ({D'.edgeOf (c, i)} : Set D'.Edge) ↔ j = i ∨ j = i + 1 := by
    intro j
    rw [hmem]
    simp
  have hother : ∀ x, tailMark D' k' (f x) ∉ ({D'.edgeOf (c, i)} : Set D'.Edge) ∧
      headMark D' k' (f x) ∉ ({D'.edgeOf (c, i)} : Set D'.Edge) := by
    intro x
    constructor <;> refine mt (hmem _).1 ?_ <;> rintro (e | e) <;>
      exact hC.j_ne x (congrArg Prod.fst e)
  obtain ⟨Z', hZ', hpq⟩ : ∃ Z', Z' ∉ ({D'.edgeOf (c, i)} : Set D'.Edge) ∧
      ((tailMark D' k' c ∈ ({D'.edgeOf (c, i)} : Set D'.Edge) ∧ headMark D' k' c = Z') ∨
        (headMark D' k' c ∈ ({D'.edgeOf (c, i)} : Set D'.Edge) ∧ tailMark D' k' c = Z')) := by
    rcases corner_xor i (k' c) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨_, mt (hκ _).1 h2, Or.inl ⟨(hκ _).2 h1, rfl⟩⟩
    · exact ⟨_, mt (hκ _).1 h2, Or.inr ⟨(hκ _).2 h1, rfl⟩⟩
  exact ⟨f, r, c, ext, φ, _, Z',
    { face := hF'
      ext_κ := hC.ext_κ
      ext_j := hC.ext_j
      cases := hC.cases
      surj' := hC.surj'
      nonempty := hC.nonempty
      Z_notMem := hZ'
      notMem := hC.notMem
      small := hC.small
      pq_κ := hpq
      pq_other := hother }, hF, hφ, hE.2.2.2.2⟩

/-- **The cube of a diagram with a bigon, for any arrows.** -/
theorem exists_isBigon_marks (h : AddsBigon D D') (k' : D'.Crossing → ZMod 4) :
    ∃ (a b : D'.Crossing) (W : Set D'.Edge) (A B : D'.Edge) (f : D.Crossing → D'.Crossing)
      (r : D.Crossing → ZMod 4) (ext : D.State → D'.State) (φ : D.Edge → D'.Edge),
      ReidemeisterII.IsBigon D'.circleOf (tailMark D' k') (headMark D' k') a b W A B ∧
        CubeFace.IsFace D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
          D'.circleOf (fun c => D'.edgeOf (c, 0)) (fun c => D'.edgeOf (c, 2)) f ext φ ∅ ∧
        (∀ t x, D'.circleOf (ext t) (φ (D.edgeOf x)) = D'.dartCircle (ext t) (relabelDart f r x)) ∧
        (∀ x i, D'.isOver (f x, i + r x) = D.isOver (x, i)) ∧
        (∀ s, ext s a = false) ∧ (∀ s, ext s b = true) ∧
        ∀ c', c' = a ∨ c' = b ∨ ∃ c, f c = c' := by
  obtain ⟨⟨ca, ia⟩, ⟨cb, ib⟩, hne, hab, hba, hov, f, r, hE⟩ := h
  obtain ⟨rep, hrep⟩ := hE.exists_closed_representatives
    (List.nodup_cons.2 ⟨by simpa using hne, List.nodup_singleton cb⟩)
  obtain ⟨ext, φ, hF, hFa, hFb, hcases, hφ, -⟩ :=
    exists_isFace_of_bigon_relabelDart hne hab hba hE rep hrep
  have e5 : D'.edge (ca, ia) = (cb, ib + 1) := by
    rw [← hba, D'.edge_edge]
    rfl
  have e6 : D'.edge (cb, ib) = (ca, ia + 1) := by
    rw [← hab, D'.edge_edge]
    rfl
  let W : Set D'.Edge := {e | e = D'.edgeOf (ca, ia) ∨ e = D'.edgeOf (cb, ib)}
  have hmem : ∀ x, D'.edgeOf x ∈ W ↔
      (x = (ca, ia) ∨ x = (cb, ib + 1)) ∨ (x = (cb, ib) ∨ x = (ca, ia + 1)) := by
    intro x
    show D'.edgeOf x = _ ∨ D'.edgeOf x = _ ↔ _
    rw [eq_comm, edgeOf_eq_edgeOf_iff, eq_comm (a := D'.edgeOf x), edgeOf_eq_edgeOf_iff, e5, e6]
  have hca : ∀ j, D'.edgeOf (ca, j) ∈ W ↔ j = ia ∨ j = ia + 1 := fun j => by
    rw [hmem]
    simp [hne]
  have hcb : ∀ j, D'.edgeOf (cb, j) ∈ W ↔ j = ib ∨ j = ib + 1 := fun j => by
    rw [hmem]
    simp [Ne.symm hne, or_comm]
  have hrest : ∀ c j, c ≠ ca → c ≠ cb → D'.edgeOf (c, j) ∉ W := fun c j h1 h2 => by
    rw [hmem]
    simp [h1, h2]
  have xa : (tailMark D' k' ca ∈ W ∧ headMark D' k' ca ∉ W) ∨
      (headMark D' k' ca ∈ W ∧ tailMark D' k' ca ∉ W) :=
    (corner_xor ia (k' ca)).imp (fun h => ⟨(hca _).2 h.1, mt (hca _).1 h.2⟩)
      fun h => ⟨(hca _).2 h.1, mt (hca _).1 h.2⟩
  have xb : (tailMark D' k' cb ∈ W ∧ headMark D' k' cb ∉ W) ∨
      (headMark D' k' cb ∈ W ∧ tailMark D' k' cb ∉ W) :=
    (corner_xor ib (k' cb)).imp (fun h => ⟨(hcb _).2 h.1, mt (hcb _).1 h.2⟩)
      fun h => ⟨(hcb _).2 h.1, mt (hcb _).1 h.2⟩
  cases hoa : D'.isOver (ca, ia) with
  | true =>
    have hob : D'.isOver (cb, ib) = false := by
      simpa [hoa] using hov
    obtain ⟨A, B, hB⟩ := exists_isBigon D'.isPlanar hne hab hba hoa hob
    obtain ⟨A₁, B₁, hB₁⟩ := hB.exists_congr_marks (p₁ := tailMark D' k')
      (q₁ := headMark D' k') xa xb
      (fun c h1 h2 => ⟨hrest c _ h1 h2, hrest c _ h1 h2⟩) (circleOf_marks_eq_or D' k')
    refine ⟨ca, cb, _, A₁, B₁, f, r, ext, φ, hB₁, hF, hφ, hE.2.2.2.2, fun s => ?_, fun s => ?_,
      hcases⟩
    · simp [hFa, hoa]
    · simp [hFb, hob]
  | false =>
    have hob : D'.isOver (cb, ib) = true := by
      simpa [hoa] using hov
    obtain ⟨A, B, hB⟩ := exists_isBigon D'.isPlanar (Ne.symm hne) hba hab hob hoa
    have hW : {e | e = D'.edgeOf (cb, ib) ∨ e = D'.edgeOf (ca, ia)} = W :=
      Set.ext fun e => or_comm
    simp only [hW] at hB
    obtain ⟨A₁, B₁, hB₁⟩ := hB.exists_congr_marks (p₁ := tailMark D' k')
      (q₁ := headMark D' k') xb xa
      (fun c h1 h2 => ⟨hrest c _ h2 h1, hrest c _ h2 h1⟩) (circleOf_marks_eq_or D' k')
    refine ⟨cb, ca, _, A₁, B₁, f, r, ext, φ, hB₁, hF, hφ, hE.2.2.2.2, fun s => ?_, fun s => ?_,
      fun c' => ?_⟩
    · simp [hFb, hob]
    · simp [hFa, hoa]
    · rcases hcases c' with h | h | h
      exacts [Or.inr (Or.inl h), Or.inl h, Or.inr (Or.inr h)]

end KhovanovOdd
