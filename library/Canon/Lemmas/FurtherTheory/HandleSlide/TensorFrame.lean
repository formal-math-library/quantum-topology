/-
The frames of the factors of a sum along the side, placed in the cube of the sum.
-/
import Canon.Lemmas.FurtherTheory.HandleSlide.Frame

/-!
# Frames in a sum along the side

The cubes of two cobordisms stand side by side in the cube of their sum.  So the points of the
frames of the two factors have places in this cube, and two of them are the same point of the sum if
and only if they have the same place.

## Main definitions

* `FurtherTheory.HandleSlide.leftPlace`, `rightPlace`: the places in the cube of the sum.

## Main results

* `FurtherTheory.HandleSlide.frames_eq_iff`: points with the same place are the same.
* `FurtherTheory.HandleSlide.top_eq_frames`, `bottom_eq_frames`, `exists_side_eq`: the frames on the
  boundary of the sum.
-/

open Set Function Topology FiniteTypeFoundations

noncomputable section

namespace FurtherTheory.HandleSlide

variable {g f h k : ℕ} {ℓ : ℝ}

/-- The place in the cube of a sum of a point of the cube of the left factor. -/
def leftPlace (g f h k : ℕ) (q : Space) : Space :=
  !₂[sideLeftCoord g f h k (q 0) (q 2), q 1, q 2]

/-- The place in the cube of a sum of a point of the cube of the right factor. -/
def rightPlace (g f h k : ℕ) (q : Space) : Space :=
  !₂[sideRightCoord g f h k (q 0) (q 2), q 1, q 2]

@[fun_prop]
theorem continuous_leftPlace : Continuous (leftPlace g f h k) := by
  unfold leftPlace sideLeftCoord; fun_prop

@[fun_prop]
theorem continuous_rightPlace : Continuous (rightPlace g f h k) := by
  unfold rightPlace sideRightCoord; fun_prop

theorem leftPlace_top (u v : ℝ) : leftPlace g f h k !₂[u, v, 1] = !₂[leftCoord g h u, v, 1] := by
  simp [leftPlace, sideLeftCoord]

theorem rightPlace_top (u v : ℝ) : rightPlace g f h k !₂[u, v, 1] = !₂[rightCoord g h u, v, 1] := by
  simp [rightPlace, sideRightCoord]

theorem leftPlace_bottom (u v : ℝ) :
    leftPlace g f h k !₂[u, v, -1] = !₂[leftCoord f k u, v, -1] := by
  simp [leftPlace, sideLeftCoord]

theorem rightPlace_bottom (u v : ℝ) :
    rightPlace g f h k !₂[u, v, -1] = !₂[rightCoord f k u, v, -1] := by
  simp [rightPlace, sideRightCoord]

theorem leftPlace_injOn : InjOn (leftPlace g f h k) {q | cubeNorm q ≤ 1} := fun p hp q _ e => by
  have e1 : p 1 = q 1 := (congrArg (fun s : Space => s 1) e :)
  have e2 : p 2 = q 2 := (congrArg (fun s : Space => s 2) e :)
  have e0 : sideLeftCoord g f h k (p 0) (p 2) = sideLeftCoord g f h k (q 0) (q 2) :=
    (congrArg (fun s : Space => s 0) e :)
  rw [← e2] at e0
  exact space_ext ((strictMono_sideLeftCoord (cubeNorm_le_one_iff.1 hp).2.2).injective e0) e1 e2

theorem rightPlace_injOn : InjOn (rightPlace g f h k) {q | cubeNorm q ≤ 1} := fun p hp q _ e => by
  have e1 : p 1 = q 1 := (congrArg (fun s : Space => s 1) e :)
  have e2 : p 2 = q 2 := (congrArg (fun s : Space => s 2) e :)
  have e0 : sideRightCoord g f h k (p 0) (p 2) = sideRightCoord g f h k (q 0) (q 2) :=
    (congrArg (fun s : Space => s 0) e :)
  rw [← e2] at e0
  exact space_ext ((strictMono_sideRightCoord (cubeNorm_le_one_iff.1 hp).2.2).injective e0) e1 e2

/-- The two cubes meet in the right face of the left one and the left face of the right one. -/
theorem leftPlace_eq_rightPlace_iff {p q : Space} (hp : cubeNorm p ≤ 1) (hq : cubeNorm q ≤ 1) :
    leftPlace g f h k p = rightPlace g f h k q ↔
      p 0 = 1 ∧ q 0 = -1 ∧ p 1 = q 1 ∧ p 2 = q 2 := by
  obtain ⟨p0, -, p2⟩ := cubeNorm_le_one_iff.1 hp
  have q0 := (cubeNorm_le_one_iff.1 hq).1
  constructor
  · intro e
    have e1 : p 1 = q 1 := (congrArg (fun s : Space => s 1) e :)
    have e2 : p 2 = q 2 := (congrArg (fun s : Space => s 2) e :)
    have e0 : sideLeftCoord g f h k (p 0) (p 2) = sideRightCoord g f h k (q 0) (q 2) :=
      (congrArg (fun s : Space => s 0) e :)
    rw [← e2] at e0
    have hl := strictMono_sideLeftCoord (g := g) (f := f) (h := h) (k := k) p2
    have hr := strictMono_sideRightCoord (g := g) (f := f) (h := h) (k := k) p2
    have h1 := hl.monotone (abs_le.1 p0).2
    have h2 := hr.monotone (abs_le.1 q0).1
    simp only [sideLeftCoord_one_eq] at h1
    simp only at h2
    exact ⟨hl.injective (by simp only [sideLeftCoord_one_eq]; linarith),
      hr.injective (by simp only; linarith), e1, e2⟩
  · rintro ⟨e0, e0', e1, e2⟩
    refine space_ext ?_ e1 e2
    show sideLeftCoord g f h k (p 0) (p 2) = sideRightCoord g f h k (q 0) (q 2)
    rw [e0, e0', e2, sideLeftCoord_one_eq]

/-- The two cubes fill the cube of the sum. -/
theorem exists_place {w : Space} (hw : cubeNorm w ≤ 1) :
    (∃ q, cubeNorm q ≤ 1 ∧ leftPlace g f h k q = w) ∨
      ∃ q, cubeNorm q ≤ 1 ∧ rightPlace g f h k q = w := by
  obtain ⟨w0, w1, w2⟩ := cubeNorm_le_one_iff.1 hw
  have hmem : ∀ {x : ℝ}, x ∈ Icc (-1 : ℝ) 1 → cubeNorm !₂[x, w 1, w 2] ≤ 1 := fun hx =>
    cubeNorm_le_one_iff.2 ⟨abs_le.2 hx, w1, w2⟩
  rcases le_total (w 0) (sideLeftCoord g f h k 1 (w 2)) with hs | hs
  · obtain ⟨x, hx, e⟩ := intermediate_value_Icc (f := fun x => sideLeftCoord g f h k x (w 2))
      (by norm_num : (-1 : ℝ) ≤ 1) (Continuous.continuousOn (by unfold sideLeftCoord; fun_prop))
      ⟨(sideLeftCoord_neg_one _).trans_le (abs_le.1 w0).1, hs⟩
    exact Or.inl ⟨_, hmem hx, space_ext e rfl rfl⟩
  · obtain ⟨x, hx, e⟩ := intermediate_value_Icc (f := fun x => sideRightCoord g f h k x (w 2))
      (by norm_num : (-1 : ℝ) ≤ 1) (Continuous.continuousOn (by unfold sideRightCoord; fun_prop))
      ⟨(sideLeftCoord_one_eq _).symm.trans_le hs, (abs_le.1 w0).2.trans_eq
        (sideRightCoord_one _).symm⟩
    exact Or.inr ⟨_, hmem hx, space_ext e rfl rfl⟩

/-- The place in the cube of a sum of a point of the frame of one of the factors. -/
def place (g f h k : ℕ) : frame ℓ ⊕ frame ℓ → Space :=
  Sum.elim (fun q => leftPlace g f h k q) fun q => rightPlace g f h k q

/-- A point of the top of a sum lies in one of the frames or over one of the blocks. -/
theorem exists_place_top (hg : IsWide g ℓ) (hh : IsWide h ℓ) (x : standardSurface (g + h)) :
    ((x : Space) 2 = 0 ∧ ∃ a : frame ℓ ⊕ frame ℓ, place g f h k a = x + vertical) ∨
      (∃ y, sumLeft g h y = x ∧ |(y : Space) 0| ≤ ℓ ∧ |(y : Space) 1| ≤ 1 / 2) ∨
        ∃ y, sumRight g h y = x ∧ |(y : Space) 0| ≤ ℓ ∧ |(y : Space) 1| ≤ 1 / 2 := by
  have hout : ∀ {p : Space}, ¬ IsOuter ℓ p → |p 0| ≤ ℓ ∧ |p 1| ≤ 1 / 2 := fun hp =>
    ⟨(not_le.1 fun h => hp (Or.inl h)).le, (not_le.1 fun h => hp (Or.inr h)).le⟩
  have hmem : ∀ {p : Space}, |p 0| ≤ 1 → |p 1| ≤ 1 → IsOuter ℓ p →
      (!₂[p 0, p 1, 1] : Space) ∈ frame ℓ := fun h0 h1 ho =>
    ⟨cubeNorm_le_one_iff.2 ⟨h0, h1, by simp⟩, ho⟩
  rcases (range_sumLeft_union_range_sumRight g h).symm.subset (mem_univ x) with
    ⟨y, rfl⟩ | ⟨y, rfl⟩
  · by_cases ho : IsOuter ℓ (y : Space)
    · have hy := hg.apply_two_eq_zero y.2 ho
      refine Or.inl ⟨hy, Sum.inl ⟨_, hmem y.2.1 y.2.2.1 ho⟩, space_ext ?_ ?_ ?_⟩ <;>
        simp [place, leftPlace, sideLeftCoord, sumLeft, leftPoint, vertical, hy]
    · exact Or.inr (Or.inl ⟨y, rfl, hout ho⟩)
  · by_cases ho : IsOuter ℓ (y : Space)
    · have hy := hh.apply_two_eq_zero y.2 ho
      refine Or.inl ⟨hy, Sum.inr ⟨_, hmem y.2.1 y.2.2.1 ho⟩, space_ext ?_ ?_ ?_⟩ <;>
        simp [place, rightPlace, sideRightCoord, sumRight, rightPoint, vertical, hy]
    · exact Or.inr (Or.inr ⟨y, rfl, hout ho⟩)

/-- A point of the bottom of a sum lies in one of the frames or over one of the blocks. -/
theorem exists_place_bottom (hf : IsWide f ℓ) (hk : IsWide k ℓ) (x : standardSurface (f + k)) :
    ((x : Space) 2 = 0 ∧ ∃ a : frame ℓ ⊕ frame ℓ, place g f h k a = x - vertical) ∨
      (∃ y, sumLeft f k y = x ∧ |(y : Space) 0| ≤ ℓ ∧ |(y : Space) 1| ≤ 1 / 2) ∨
        ∃ y, sumRight f k y = x ∧ |(y : Space) 0| ≤ ℓ ∧ |(y : Space) 1| ≤ 1 / 2 := by
  have hout : ∀ {p : Space}, ¬ IsOuter ℓ p → |p 0| ≤ ℓ ∧ |p 1| ≤ 1 / 2 := fun hp =>
    ⟨(not_le.1 fun h => hp (Or.inl h)).le, (not_le.1 fun h => hp (Or.inr h)).le⟩
  have hmem : ∀ {p : Space}, |p 0| ≤ 1 → |p 1| ≤ 1 → IsOuter ℓ p →
      (!₂[p 0, p 1, -1] : Space) ∈ frame ℓ := fun h0 h1 ho =>
    ⟨cubeNorm_le_one_iff.2 ⟨h0, h1, by simp⟩, ho⟩
  rcases (range_sumLeft_union_range_sumRight f k).symm.subset (mem_univ x) with
    ⟨y, rfl⟩ | ⟨y, rfl⟩
  · by_cases ho : IsOuter ℓ (y : Space)
    · have hy := hf.apply_two_eq_zero y.2 ho
      refine Or.inl ⟨hy, Sum.inl ⟨_, hmem y.2.1 y.2.2.1 ho⟩, space_ext ?_ ?_ ?_⟩ <;>
        simp [place, leftPlace, sideLeftCoord, sumLeft, leftPoint, vertical, hy]
    · exact Or.inr (Or.inl ⟨y, rfl, hout ho⟩)
  · by_cases ho : IsOuter ℓ (y : Space)
    · have hy := hk.apply_two_eq_zero y.2 ho
      refine Or.inl ⟨hy, Sum.inr ⟨_, hmem y.2.1 y.2.2.1 ho⟩, space_ext ?_ ?_ ?_⟩ <;>
        simp [place, rightPlace, sideRightCoord, sumRight, rightPoint, vertical, hy]
    · exact Or.inr (Or.inr ⟨y, rfl, hout ho⟩)

/-- **Points of the frames of the factors with the same place are the same point of the sum.** -/
theorem frames_eq_iff (hℓ : ℓ ≤ 1) {M : Cobordism g f} {N : Cobordism h k} {P : Type*}
    {i : M.carrier → P} {j : N.carrier → P} (hi : Injective i) (hj : Injective j)
    (hm : ∀ a b, i a = j b ↔ ∃ y z, a = M.side (rightFace y z) ∧ b = N.side (leftFace y z))
    {ω : C(frame ℓ, M.carrier)} {C : Set M.carrier} (hω : IsFrame M ω C)
    {ω' : C(frame ℓ, N.carrier)} {C' : Set N.carrier} (hω' : IsFrame N ω' C')
    (a b : frame ℓ ⊕ frame ℓ) :
    Sum.elim (i ∘ ω) (j ∘ ω') a = Sum.elim (i ∘ ω) (j ∘ ω') b ↔
      place g f h k a = place g f h k b := by
  have hface : ∀ p : sideFaces, |(p : Space) 0| = 1 → (p : Space) ∈ frame ℓ := fun p hp =>
    ⟨max_le p.2.1.le p.2.2, Or.inl (hℓ.trans_eq hp.symm)⟩
  have key : ∀ q q' : frame ℓ,
      i (ω q) = j (ω' q') ↔ leftPlace g f h k q = rightPlace g f h k q' := by
    intro q q'
    rw [hm, leftPlace_eq_rightPlace_iff q.2.1 q'.2.1]
    constructor
    · rintro ⟨y, z, e, e'⟩
      have hq : q = ⟨rightFace y z, hface _ (by simp [rightFace])⟩ :=
        hω.injective (e.trans (hω.eq_param _ (modelSide g f (rightFace y z)) rfl).symm)
      have hq' : q' = ⟨leftFace y z, hface _ (by simp [leftFace])⟩ :=
        hω'.injective (e'.trans (hω'.eq_param _ (modelSide h k (leftFace y z)) rfl).symm)
      rw [hq, hq']
      exact ⟨rfl, rfl, rfl, rfl⟩
    · rintro ⟨e0, e0', e1, e2⟩
      obtain ⟨-, q1, q2⟩ := cubeNorm_le_one_iff.1 q.2.1
      refine ⟨⟨_, abs_le.1 q1⟩, ⟨_, abs_le.1 q2⟩, hω.eq_param q (modelSide g f _) ?_,
        hω'.eq_param q' (modelSide h k _) ?_⟩
      · exact space_ext e0 rfl rfl
      · exact space_ext e0' e1.symm e2.symm
  rcases a with q | q <;> rcases b with q' | q'
  · exact (hi.comp hω.injective).eq_iff.trans
      ⟨fun e => e ▸ rfl, fun e => Subtype.ext (leftPlace_injOn q.2.1 q'.2.1 e)⟩
  · exact key q q'
  · exact eq_comm.trans ((key q' q).trans eq_comm)
  · exact (hj.comp hω'.injective).eq_iff.trans
      ⟨fun e => e ▸ rfl, fun e => Subtype.ext (rightPlace_injOn q.2.1 q'.2.1 e)⟩

section Ends

variable {M : Cobordism g f} {N : Cobordism h k} {P : Cobordism (g + h) (f + k)}
  {i : M.carrier → P.carrier} {j : N.carrier → P.carrier} {ω : C(frame ℓ, M.carrier)}
  {C : Set M.carrier} {ω' : C(frame ℓ, N.carrier)} {C' : Set N.carrier}

/-- A point of the left frame in the top of the sum. -/
theorem IsFrame.top_eq_left (hω : IsFrame M ω C) (hn : IsWide g ℓ)
    (ht : ∀ x, P.top (sumLeft g h x) = i (M.top x)) {q : frame ℓ}
    {x : standardSurface (g + h)} (hq : (q : Space) 2 = 1)
    (e : leftPlace g f h k q = x + vertical) : P.top x = i (ω q) := by
  obtain ⟨q0, q1, -⟩ := cubeNorm_le_one_iff.1 q.2.1
  have e0 : sideLeftCoord g f h k ((q : Space) 0) ((q : Space) 2) = (x : Space) 0 + 0 :=
    (congrArg (fun s : Space => s 0) e :)
  have e1 : (q : Space) 1 = (x : Space) 1 + 0 := (congrArg (fun s : Space => s 1) e :)
  have e2 : (q : Space) 2 = (x : Space) 2 + 1 := (congrArg (fun s : Space => s 2) e :)
  let y : standardSurface g := ⟨_, hn.flat_mem q.2.2 (max_le q0 q1)⟩
  have hy : sumLeft g h y = x := Subtype.ext (space_ext (by
    rw [hq, add_zero] at e0
    rw [← e0]
    simp [sideLeftCoord, sumLeft, leftPoint, y]) (e1.trans (add_zero _))
    (show 0 = (x : Space) 2 by linarith))
  rw [← hy, ht]
  exact congrArg i (hω.eq_param q (modelTop g f y) (space_ext
    (by simp [modelTop, y, vertical]) (by simp [modelTop, y, vertical])
    (by simp [modelTop, y, vertical, hq]))).symm

/-- A point of the right frame in the top of the sum. -/
theorem IsFrame.top_eq_right (hω : IsFrame N ω' C') (hn : IsWide h ℓ)
    (ht : ∀ x, P.top (sumRight g h x) = j (N.top x)) {q : frame ℓ}
    {x : standardSurface (g + h)} (hq : (q : Space) 2 = 1)
    (e : rightPlace g f h k q = x + vertical) : P.top x = j (ω' q) := by
  obtain ⟨q0, q1, -⟩ := cubeNorm_le_one_iff.1 q.2.1
  have e0 : sideRightCoord g f h k ((q : Space) 0) ((q : Space) 2) = (x : Space) 0 + 0 :=
    (congrArg (fun s : Space => s 0) e :)
  have e1 : (q : Space) 1 = (x : Space) 1 + 0 := (congrArg (fun s : Space => s 1) e :)
  have e2 : (q : Space) 2 = (x : Space) 2 + 1 := (congrArg (fun s : Space => s 2) e :)
  let y : standardSurface h := ⟨_, hn.flat_mem q.2.2 (max_le q0 q1)⟩
  have hy : sumRight g h y = x := Subtype.ext (space_ext (by
    rw [hq, add_zero] at e0
    rw [← e0]
    simp [sideRightCoord, sumRight, rightPoint, y]) (e1.trans (add_zero _))
    (show 0 = (x : Space) 2 by linarith))
  rw [← hy, ht]
  exact congrArg j (hω.eq_param q (modelTop h k y) (space_ext
    (by simp [modelTop, y, vertical]) (by simp [modelTop, y, vertical])
    (by simp [modelTop, y, vertical, hq]))).symm

/-- A point of the left frame in the bottom of the sum. -/
theorem IsFrame.bottom_eq_left (hω : IsFrame M ω C) (hn : IsWide f ℓ)
    (ht : ∀ x, P.bottom (sumLeft f k x) = i (M.bottom x)) {q : frame ℓ}
    {x : standardSurface (f + k)} (hq : (q : Space) 2 = -1)
    (e : leftPlace g f h k q = x - vertical) : P.bottom x = i (ω q) := by
  obtain ⟨q0, q1, -⟩ := cubeNorm_le_one_iff.1 q.2.1
  have e0 : sideLeftCoord g f h k ((q : Space) 0) ((q : Space) 2) = (x : Space) 0 - 0 :=
    (congrArg (fun s : Space => s 0) e :)
  have e1 : (q : Space) 1 = (x : Space) 1 - 0 := (congrArg (fun s : Space => s 1) e :)
  have e2 : (q : Space) 2 = (x : Space) 2 - 1 := (congrArg (fun s : Space => s 2) e :)
  let y : standardSurface f := ⟨_, hn.flat_mem q.2.2 (max_le q0 q1)⟩
  have hy : sumLeft f k y = x := Subtype.ext (space_ext (by
    rw [hq, sub_zero] at e0
    rw [← e0]
    simp [sideLeftCoord, sumLeft, leftPoint, y]) (e1.trans (sub_zero _))
    (show 0 = (x : Space) 2 by linarith))
  rw [← hy, ht]
  exact congrArg i (hω.eq_param q (modelBottom g f y) (space_ext
    (by simp [modelBottom, y, vertical]) (by simp [modelBottom, y, vertical])
    (by simp [modelBottom, y, vertical, hq]))).symm

/-- A point of the right frame in the bottom of the sum. -/
theorem IsFrame.bottom_eq_right (hω : IsFrame N ω' C') (hn : IsWide k ℓ)
    (ht : ∀ x, P.bottom (sumRight f k x) = j (N.bottom x)) {q : frame ℓ}
    {x : standardSurface (f + k)} (hq : (q : Space) 2 = -1)
    (e : rightPlace g f h k q = x - vertical) : P.bottom x = j (ω' q) := by
  obtain ⟨q0, q1, -⟩ := cubeNorm_le_one_iff.1 q.2.1
  have e0 : sideRightCoord g f h k ((q : Space) 0) ((q : Space) 2) = (x : Space) 0 - 0 :=
    (congrArg (fun s : Space => s 0) e :)
  have e1 : (q : Space) 1 = (x : Space) 1 - 0 := (congrArg (fun s : Space => s 1) e :)
  have e2 : (q : Space) 2 = (x : Space) 2 - 1 := (congrArg (fun s : Space => s 2) e :)
  let y : standardSurface k := ⟨_, hn.flat_mem q.2.2 (max_le q0 q1)⟩
  have hy : sumRight f k y = x := Subtype.ext (space_ext (by
    rw [hq, sub_zero] at e0
    rw [← e0]
    simp [sideRightCoord, sumRight, rightPoint, y]) (e1.trans (sub_zero _))
    (show 0 = (x : Space) 2 by linarith))
  rw [← hy, ht]
  exact congrArg j (hω.eq_param q (modelBottom h k y) (space_ext
    (by simp [modelBottom, y, vertical]) (by simp [modelBottom, y, vertical])
    (by simp [modelBottom, y, vertical, hq]))).symm

/-- The frames in the top of the sum. -/
theorem top_eq_frames (hω : IsFrame M ω C) (hω' : IsFrame N ω' C') (hg : IsWide g ℓ)
    (hh : IsWide h ℓ) (hl : ∀ x, P.top (sumLeft g h x) = i (M.top x))
    (hr : ∀ x, P.top (sumRight g h x) = j (N.top x)) {a : frame ℓ ⊕ frame ℓ}
    {x : standardSurface (g + h)} (hx : (x : Space) 2 = 0) (e : place g f h k a = x + vertical) :
    P.top x = Sum.elim (i ∘ ω) (j ∘ ω') a := by
  have e2 : place g f h k a 2 = (x : Space) 2 + 1 := (congrArg (fun s : Space => s 2) e :)
  rw [hx, zero_add] at e2
  rcases a with q | q
  exacts [hω.top_eq_left hg hl e2 e, hω'.top_eq_right hh hr e2 e]

/-- The frames in the bottom of the sum. -/
theorem bottom_eq_frames (hω : IsFrame M ω C) (hω' : IsFrame N ω' C') (hf : IsWide f ℓ)
    (hk : IsWide k ℓ) (hl : ∀ x, P.bottom (sumLeft f k x) = i (M.bottom x))
    (hr : ∀ x, P.bottom (sumRight f k x) = j (N.bottom x)) {a : frame ℓ ⊕ frame ℓ}
    {x : standardSurface (f + k)} (hx : (x : Space) 2 = 0) (e : place g f h k a = x - vertical) :
    P.bottom x = Sum.elim (i ∘ ω) (j ∘ ω') a := by
  have e2 : place g f h k a 2 = (x : Space) 2 - 1 := (congrArg (fun s : Space => s 2) e :)
  rw [hx, zero_sub] at e2
  rcases a with q | q
  exacts [hω.bottom_eq_left hf hl e2 e, hω'.bottom_eq_right hk hr e2 e]

/-- Every point of the side of the sum lies in one of the frames. -/
theorem exists_side_eq (hℓ : ℓ ≤ 1) (hω : IsFrame M ω C) (hω' : IsFrame N ω' C')
    (hl : ∀ p q : sideFaces,
      (p : Space) 0 = sideLeftCoord g f h k ((q : Space) 0) ((q : Space) 2) →
      (p : Space) 1 = (q : Space) 1 → (p : Space) 2 = (q : Space) 2 → P.side p = i (M.side q))
    (hr : ∀ p q : sideFaces,
      (p : Space) 0 = sideRightCoord g f h k ((q : Space) 0) ((q : Space) 2) →
      (p : Space) 1 = (q : Space) 1 → (p : Space) 2 = (q : Space) 2 → P.side p = j (N.side q))
    (p : sideFaces) : ∃ a, place g f h k a = p ∧ P.side p = Sum.elim (i ∘ ω) (j ∘ ω') a := by
  have hmem : ∀ q : sideFaces, (q : Space) ∈ frame ℓ := fun q => by
    refine ⟨max_le q.2.1.le q.2.2, ?_⟩
    rcases max_choice |(q : Space) 0| |(q : Space) 1| with e | e <;> rw [q.2.1] at e
    · exact Or.inl (hℓ.trans_eq e)
    · exact Or.inr (by rw [← e]; norm_num)
  rcases exists_sideLeftCoord_or_sideRightCoord g f h k p with ⟨q, e0, e1, e2⟩ | ⟨q, e0, e1, e2⟩
  · exact ⟨Sum.inl ⟨q, hmem q⟩, space_ext e0.symm e1.symm e2.symm, (hl p q e0 e1 e2).trans
      (congrArg i (hω.eq_param _ (modelSide g f q) rfl).symm)⟩
  · exact ⟨Sum.inr ⟨q, hmem q⟩, space_ext e0.symm e1.symm e2.symm, (hr p q e0 e1 e2).trans
      (congrArg j (hω'.eq_param _ (modelSide h k q) rfl).symm)⟩

end Ends

end FurtherTheory.HandleSlide

end
