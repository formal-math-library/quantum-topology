/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.CapFace
import Canon.Lemmas.FurtherTheorems.SLnInjective.FaceExchange
import Canon.Lemmas.FurtherTheorems.SLnInjective.ForkBraid
import Canon.Lemmas.FurtherTheorems.SLnInjective.SideCrossing

/-!
# Tangles that begin with a fork

Some strands pass in front of others, and the first two of them are joined with the two strands
beside them by two caps, one inside the other.  Such a framed tangle is put together from three
layers, below a given class of framed tangles.

## Main definition

* `FurtherTheorems.SLnInjective.longCap`: a cap over two vertical strands.

## Main results

* `FurtherTheorems.SLnInjective.exists_stack`: a framed tangle on top of another one.
* `FurtherTheorems.SLnInjective.exists_forkTangle`: the framed tangle with its picture.
-/

open scoped ContDiff Manifold Topology
open Set Filter Skein CategoryTheory MonoidalCategory TangleB TangleB.Curve

noncomputable section

namespace FurtherTheorems.SLnInjective

/-- A cap over two vertical strands of the height `h`. -/
def longCap (x d : ℝ) (s : Bool) (h : ℝ) : Set (TangentPair (𝓡 3) Space) :=
  ⋃ t ∈ Icc (-h) (1 + h), upRay (boxCoord (bendArc x d false t) + boxCoord (0, 0, h))
    (dirSign (!s) • boxCoord (deriv (bendArc x d false) t))

/-- The strand over the entry `p` goes through `y`. -/
def IsOnStrand (y : TangentPair (𝓡 3) Space) (p : ℝ × Bool) : Prop :=
  y ∈ upRay !₂[y.1 0, -p.1, 0] (dirSign (!p.2) • !₂[1, 0, 0])

variable {x d h : ℝ} {s : Bool} {y : TangentPair (𝓡 3) Space}

/-- The points of vertical strands. -/
theorem mem_vertPicture_iff_isOnStrand {L : List (ℝ × Bool)} : y ∈ vertPicture h L ↔
    y.1 0 ∈ Icc 0 h ∧ ∃ p ∈ L, IsOnStrand y p :=
  mem_vertPicture

/-- A point that is moved up is on the same strand. -/
theorem isOnStrand_shiftPair (z : TangentPair (𝓡 3) Space) (h : ℝ) (p : ℝ × Bool) :
    IsOnStrand (shiftPair (boxCoord (0, 0, h)) z) p ↔ IsOnStrand z p := by
  have e : (!₂[(shiftPair (boxCoord (0, 0, h)) z).1 0, -p.1, 0] : Space) =
      !₂[z.1 0, -p.1, 0] + boxCoord (0, 0, h) := by
    have h0 : (shiftPair (boxCoord (0, 0, h)) z).1 0 = z.1 0 + h := rfl
    rw [h0, boxCoord_apply]
    ext i
    fin_cases i <;> simp
  rw [IsOnStrand, e, ← shiftPair_image_upRay, (bijective_shiftPair _).1.mem_set_image]
  rfl

/-- Below the cap there are two vertical strands. -/
theorem mem_longCap_iff (hh : 0 ≤ h) (hy : y.1 0 < h + 1 / 3) : y ∈ longCap x d s h ↔
    0 ≤ y.1 0 ∧ (IsOnStrand y (x, s) ∨ IsOnStrand y (x + d, !s)) := by
  obtain ⟨z, rfl⟩ := (bijective_shiftPair (boxCoord (0, 0, h))).2 y
  have h0 : (shiftPair (boxCoord (0, 0, h)) z).1 0 = z.1 0 + h := rfl
  rw [h0] at hy ⊢
  rw [isOnStrand_shiftPair, isOnStrand_shiftPair]
  have h1 := exists_mem_upRay_bendArc_iff (x := x) (d := d) (s := s) hh (z := z) (by linarith)
  rw [neg_le_iff_add_nonneg] at h1
  simp only [longCap, mem_iUnion, exists_prop, ← shiftPair_image_upRay,
    (bijective_shiftPair _).1.mem_set_image, IsOnStrand, Bool.not_not]
  exact h1

/-- Above the strands there is the cap. -/
theorem mem_longCap_iff_of_le (hh : 0 ≤ h) (hy : h ≤ y.1 0) : y ∈ longCap x d s h ↔
    y ∈ shiftPair (boxCoord (0, 0, h)) '' ⋃ t : Icc (0 : ℝ) 1, upRay
      (boxCoord (bendArc x d false t)) (dirSign (!s) • boxCoord (deriv (bendArc x d false) t)) := by
  simp only [longCap, image_iUnion, shiftPair_image_upRay, mem_iUnion, exists_prop,
    Subtype.exists]
  refine exists_congr fun t => ⟨fun ⟨_, h1⟩ => ⟨?_, h1⟩, fun ⟨h0, h1⟩ =>
    ⟨⟨by linarith [h0.1], by linarith [h0.2]⟩, h1⟩⟩
  have h0 : y.1 0 = smoothHump t + h := by
    rw [fst_of_mem_upRay h1]
    rfl
  constructor
  · by_contra! h2
    rw [smoothHump_of_le (by linarith)] at h0
    linarith
  · by_contra! h2
    rw [smoothHump_of_ge (by linarith)] at h0
    linarith

/-- A cap without strands below it. -/
theorem longCap_zero (x d : ℝ) (s : Bool) : longCap x d s 0 = ⋃ t : Icc (0 : ℝ) 1, upRay
    (boxCoord (bendArc x d false t)) (dirSign (!s) • boxCoord (deriv (bendArc x d false) t)) := by
  have h : boxCoord (0, 0, 0) = 0 := map_zero boxCoord
  rw [longCap, h, neg_zero, add_zero, iUnion_coe_set]
  simp only [add_zero]

/-- The cap over the height `h` is a cap that is moved up. -/
theorem mem_longCap_iff_shiftPair (hh : 0 ≤ h) (hy : h ≤ y.1 0) : y ∈ longCap x d s h ↔
    y ∈ shiftPair (boxCoord (0, 0, h)) '' longCap x d s 0 := by
  rw [mem_longCap_iff_of_le hh hy, longCap_zero]

/-- A cap is below the top of its box. -/
theorem lt_of_mem_longCap (hy : y ∈ longCap x d s h) : y.1 0 < h + 1 := by
  simp only [longCap, mem_iUnion] at hy
  obtain ⟨t, -, hy⟩ := hy
  have h0 : y.1 0 = smoothHump t + h := by
    rw [fst_of_mem_upRay hy]
    rfl
  have h1 : smoothHump t < 1 := by
    rcases eq_or_ne t (1 / 2) with rfl | h2
    · rw [smoothHump_half]
      norm_num
    · exact (smoothHump_lt_half h2).trans (by norm_num)
  linarith

/-- **Strands that pass behind others**, between vertical strands. -/
theorem exists_passLayer {L B K R : List (ℝ × Bool)} (hL : L.Pairwise fun p q => p.1 < q.1)
    (hB : B.Pairwise fun p q => p.1 < q.1) (hK : K.Pairwise fun p q => p.1 < q.1)
    (hR : R.Pairwise fun p q => p.1 < q.1) {c X Y W : ℝ} (hc : 0 < c) (hX : 0 < X) (hXY : X < Y)
    (hYW : Y < W) (hLX : ∀ p ∈ L, 0 < p.1 ∧ p.1 < X) (hBX : ∀ a ∈ B, X < a.1 ∧ a.1 < Y)
    (hKX : ∀ o ∈ K, X < o.1 ∧ o.1 + c < Y) (hRY : ∀ p ∈ R, Y < p.1 ∧ p.1 < W)
    (hBK : ∀ a ∈ B, ∀ o ∈ K, o.1 < a.1 ∧ a.1 < o.1 + c) :
    ∃ (m m' : ℕ) (M : FramedTangleB m m') (C : Set (TangentPair (𝓡 3) Space)), M.width = W ∧
      M.height = 1 ∧ IsPlain M ∧ FT.IsMember ((FT.of (L.map Prod.snd) ◁
        FT.braid false (K.map Prod.snd) (B.map Prod.snd)) ▷ FT.of (R.map Prod.snd)) M ∧
      tanglePicture M = vertPicture 1 (L ++ B ++ R) ∪ C ∧
      (∀ y, y.1 0 < 1 / 4 → (y ∈ C ↔ y ∈ vertPicture 1 K)) ∧
      (∀ y, 3 / 4 < y.1 0 → (y ∈ C ↔ y ∈ vertPicture 1 (K.map fun o => (o.1 + c, o.2)))) ∧
      ∀ y ∈ C, (∃ o ∈ K, y.1 1 = -o.1 ∧ y.1 2 ≤ 0) ∨ y.1 2 = -1 / 2 ∨
        ∃ o ∈ K, y.1 1 = -(o.1 + c) := by
  -- the strands that cross, in a smaller box
  have hsh : ∀ {D : List (ℝ × Bool)}, D.Pairwise (fun p q => p.1 < q.1) →
      (D.map fun a => (a.1 - X, a.2)).Pairwise fun p q => p.1 < q.1 := fun h =>
    List.pairwise_map.2 (h.imp fun h => sub_lt_sub_right h _)
  have hsnd : ∀ D : List (ℝ × Bool), (D.map fun a => (a.1 - X, a.2)).map Prod.snd =
      D.map Prod.snd := fun D => by
    rw [List.map_map]
    rfl
  have hback : ∀ D : List (ℝ × Bool), (D.map fun a => (a.1 - X, a.2)).map
      (fun a => (a.1 + X, a.2)) = D := fun D => by
    rw [List.map_map]
    refine (List.map_congr_left fun a _ => ?_).trans (List.map_id D)
    exact Prod.ext (sub_add_cancel _ _) rfl
  obtain ⟨m, m', N, C, hN1, hN2, hN3, hN4, hN5, hC0, hC1, hC2⟩ := exists_pass_behind
    (W := Y - X) (c := c) (hsh hB) (hsh hK) hc (sub_pos.2 hXY)
    (List.forall_mem_map.2 fun a ha => ⟨sub_pos.2 (hBX a ha).1, sub_lt_sub_right (hBX a ha).2 _⟩)
    (List.forall_mem_map.2 fun o ho => ⟨sub_pos.2 (hKX o ho).1, by
      dsimp only
      linarith [(hKX o ho).2]⟩)
    (List.forall_mem_map.2 fun a ha => List.forall_mem_map.2 fun o ho =>
      ⟨sub_lt_sub_right (hBK a ha o ho).1 _, by
        dsimp only
        linarith [(hBK a ha o ho).2]⟩)
  rw [hsnd, hsnd] at hN4
  have hXN : X + N.width = Y := by
    rw [hN1, add_sub_cancel]
  obtain ⟨m₁, m₂, M, hM1, hM2, hM3, hM4, hM5⟩ := exists_beside hN3 hN4 hL hR hX hLX
    (hXN.trans_lt hYW) fun p hp => ⟨hXN.trans_lt (hRY p hp).1, (hRY p hp).2⟩
  have hmem : ∀ (y : TangentPair (𝓡 3) Space), shiftPair (boxCoord (X, 0, 0)) y ∈
      shiftPair (boxCoord (X, 0, 0)) '' C ↔ y ∈ C := fun y =>
    (bijective_shiftPair _).1.mem_set_image
  have hvert : ∀ (y : TangentPair (𝓡 3) Space) (D : List (ℝ × Bool)),
      shiftPair (boxCoord (X, 0, 0)) y ∈ vertPicture 1 D ↔
        y ∈ vertPicture 1 (D.map fun a => (a.1 - X, a.2)) := fun y D => by
    have h := (bijective_shiftPair (boxCoord (X, 0, 0))).1.mem_set_image (a := y)
      (s := vertPicture 1 (D.map fun a => (a.1 - X, a.2)))
    rwa [shiftPair_image_vertPicture, hback] at h
  refine ⟨m₁, m₂, M, shiftPair (boxCoord (X, 0, 0)) '' C, hM1, hM2.trans hN2, hM3, hM4, ?_, ?_, ?_,
    ?_⟩
  · rw [hM5, hN2, hN5, image_union, shiftPair_image_vertPicture, hback, vertPicture_append,
      vertPicture_append]
    ac_rfl
  · intro y hy
    obtain ⟨y, rfl⟩ := (bijective_shiftPair (boxCoord (X, 0, 0))).2 y
    have h0 : (shiftPair (boxCoord (X, 0, 0)) y).1 0 = y.1 0 + 0 := rfl
    rw [hmem, hvert, hC0 y (by linarith)]
  · intro y hy
    obtain ⟨y, rfl⟩ := (bijective_shiftPair (boxCoord (X, 0, 0))).2 y
    have h0 : (shiftPair (boxCoord (X, 0, 0)) y).1 0 = y.1 0 + 0 := rfl
    rw [hmem, hvert, hC1 y (by linarith), List.map_map, List.map_map]
    have e : (fun o : ℝ × Bool => (o.1 + c, o.2)) ∘ (fun a : ℝ × Bool => (a.1 - X, a.2)) =
        (fun a : ℝ × Bool => (a.1 - X, a.2)) ∘ fun o : ℝ × Bool => (o.1 + c, o.2) := by
      funext o
      exact Prod.ext (sub_add_eq_add_sub _ _ _) rfl
    rw [e]
  · rintro _ ⟨y, hy, rfl⟩
    have h1 : (shiftPair (boxCoord (X, 0, 0)) y).1 1 = y.1 1 + -X := rfl
    have h2 : (shiftPair (boxCoord (X, 0, 0)) y).1 2 = y.1 2 + -0 := rfl
    rw [h1, h2, neg_zero, add_zero]
    refine (hC2 y hy).imp ?_ (Or.imp_right ?_)
    · rintro ⟨_, ho, h3, h4⟩
      obtain ⟨o, ho', rfl⟩ := List.mem_map.1 ho
      exact ⟨o, ho', by rw [h3]; ring, h4⟩
    · rintro ⟨_, ho, h3⟩
      obtain ⟨o, ho', rfl⟩ := List.mem_map.1 ho
      exact ⟨o, ho', by rw [h3]; ring⟩

/-- The points of a framed tangle are in its box. -/
theorem mem_Icc_of_mem_tanglePicture {a c : ℕ} {T : FramedTangleB a c}
    (hy : y ∈ tanglePicture T) : y.1 0 ∈ Icc 0 T.height := by
  obtain ⟨p, v, f, hv, -, b, r, -, rfl⟩ := hy
  exact T.snd_snd_mem_Icc_of_mem_orientedCarrier hv

/-- **A framed tangle on top of another one** that ends in the strands with which it begins. -/
theorem exists_stack {a₁ c₁ a₂ c₂ : ℕ} {M : FramedTangleB a₁ c₁} {T : FramedTangleB a₂ c₂}
    (hM : IsPlain M) (hT : IsPlain T) {u v w : List Bool} {f : FT.of u ⟶ FT.of v}
    {g : FT.of v ⟶ FT.of w} (hf : FT.IsMember f M) (hg : FT.IsMember g T)
    (hw : T.width = M.width) {h : ℝ} (hh : M.height = h) (he : ∀ y : TangentPair (𝓡 3) Space,
      y.1 0 = 0 → (y ∈ tanglePicture T ↔ shiftPair (boxCoord (0, 0, h)) y ∈ tanglePicture M)) :
    ∃ (a c : ℕ) (U : FramedTangleB a c), U.width = M.width ∧ IsPlain U ∧ FT.IsMember (f ≫ g) U ∧
      (∀ y, y.1 0 < h → (y ∈ tanglePicture U ↔ y ∈ tanglePicture M)) ∧
      ∀ y, 0 ≤ y.1 0 → (shiftPair (boxCoord (0, 0, h)) y ∈ tanglePicture U ↔
        y ∈ tanglePicture T) := by
  subst hh
  have hends : ∀ x y, ((x, 0, 0), y) ∈ T.orientedCarrier ↔
      ((x, 0, M.height), y) ∈ M.orientedCarrier := fun x y => by
    have h : boxCoord (x, 0, M.height) = boxCoord (x, 0, 0) + boxCoord (0, 0, M.height) := by
      rw [← map_add]
      simp
    rw [mem_orientedCarrier_iff_exists, mem_orientedCarrier_iff_exists, h]
    exact exists_congr fun f => he _ rfl
  obtain ⟨a, c, U, hs, hb, hU⟩ := FramedTangleB.exists_isProduct hw hends hT.straight hM.straight
    hT.blackboard hM.blackboard
  have hp := tanglePicture_of_isProduct hT hM hU
  refine ⟨a, c, U, hU.1.width_right, hT.of_isProduct hM hU hs hb, isMember_comp hf hg hU,
    fun y hy => ?_, fun y hy => ?_⟩
  · rw [hp, mem_union, or_iff_left]
    rintro ⟨z, hz, rfl⟩
    have h0 : (shiftPair (boxCoord (0, 0, M.height)) z).1 0 = z.1 0 + M.height := rfl
    linarith [(mem_Icc_of_mem_tanglePicture hz).1]
  · rw [hp, mem_union, (bijective_shiftPair _).1.mem_set_image, or_iff_right_of_imp]
    intro h1
    have h0 : (shiftPair (boxCoord (0, 0, M.height)) y).1 0 = y.1 0 + M.height := rfl
    exact (he y (le_antisymm (by linarith [(mem_Icc_of_mem_tanglePicture h1).2]) hy)).2 h1

section Lists

variable {α : Type*} {L K F R : List α} {a b a' b' : α} {P : α → Prop} {Q : Prop}

/-- The strands below the outer cap of a fork. -/
theorem exists_mem_append_cons_iff :
    (∃ p ∈ L ++ [a] ++ b :: (F ++ K ++ R), P p) ∨ Q ↔
      (∃ p ∈ L ++ F ++ R, P p) ∨ (∃ p ∈ K, P p) ∨ Q ∨ P a ∨ P b := by
  simp only [List.mem_append, List.mem_cons, or_and_right, exists_or, exists_eq_left,
    List.not_mem_nil, or_false]
  exact Iff.of_eq (by ac_rfl)

/-- The strands below both caps of a fork. -/
theorem exists_mem_fork_iff : (∃ p ∈ L ++ [a, a'] ++ ([b', b] ++ F) ++ R, P p) ∨ Q ↔
    (∃ p ∈ L ++ F ++ R, P p) ∨ Q ∨ (P a' ∨ P b') ∨ P a ∨ P b := by
  simp only [List.mem_append, List.mem_cons, or_and_right, exists_or, exists_eq_left,
    List.not_mem_nil, or_false]
  exact Iff.of_eq (by ac_rfl)

/-- The strands above the caps of a fork. -/
theorem exists_mem_append_iff : (∃ p ∈ L ++ (F ++ K ++ R), P p) ∨ Q ↔
    (∃ p ∈ L ++ F ++ R, P p) ∨ (∃ p ∈ K, P p) ∨ Q := by
  simp only [List.mem_append, or_and_right, exists_or]
  exact Iff.of_eq (by ac_rfl)

end Lists

/-- The places of the strands of a fork, and places between them. -/
theorem exists_forkPlaces {L K K' F R : List (ℝ × Bool)} {x₁ x₂ y₁ y₂ : ℝ} {x : Bool}
    (hrow : (L ++ [(x₁, x), (x₂, x)] ++ K ++ ([(y₁, !x), (y₂, !x)] ++ F) ++ R).Pairwise
      fun p q => p.1 < q.1) (h0 : ∀ p ∈ L ++ [(x₁, x)], 0 < p.1)
    (hBK : ∀ a ∈ [(y₁, !x), (y₂, !x)] ++ F, ∀ o ∈ K', a.1 < o.1)
    (hKR : ∀ o ∈ K', ∀ p ∈ R, o.1 < p.1) (hK' : K'.Pairwise fun p q => p.1 < q.1) :
    ((y₂, !x) :: (F ++ K' ++ R)).Pairwise (fun p q => p.1 < q.1) ∧
    (∀ p ∈ (y₂, !x) :: (F ++ K' ++ R), y₁ < p.1) ∧
    ∃ X Y W : ℝ, (∀ p ∈ L ++ [(x₁, x), (x₂, x)], 0 < p.1 ∧ p.1 < X) ∧
      (∀ p ∈ K ++ ([(y₁, !x), (y₂, !x)] ++ F), X < p.1) ∧ X < Y ∧
      (∀ p ∈ [(y₁, !x), (y₂, !x)] ++ F ++ K', p.1 < Y) ∧ (∀ p ∈ R, Y < p.1) ∧ Y < W ∧
      ∀ p ∈ R, p.1 < W := by
  simp only [List.pairwise_append, List.pairwise_cons, List.mem_append, List.mem_cons, or_imp,
    forall_and, List.not_mem_nil, or_false, forall_eq, List.Pairwise.nil, and_true, false_imp_iff,
    imp_true_iff] at hrow h0 hBK
  obtain ⟨X, hX1, hX2⟩ := exists_place_between (A := L ++ [(x₁, x), (x₂, x)])
    (B := K ++ ([(y₁, !x), (y₂, !x)] ++ F)) (by
      simp only [List.mem_append, List.mem_cons, or_imp, forall_and, List.not_mem_nil, or_false,
        forall_eq]
      tauto)
  obtain ⟨Y, hY1, hY2⟩ := exists_place_between (A := [(y₁, !x), (y₂, !x)] ++ F ++ K') (B := R) (by
      simp only [List.mem_append, List.mem_cons, or_imp, forall_and, List.not_mem_nil, or_false,
        forall_eq]
      tauto)
  obtain ⟨W, hW, -⟩ := exists_place_between (A := (Y, x) :: R) (B := []) (by simp)
  refine ⟨?_, ?_, X, Y, W, fun p hp => ⟨?_, hX1 p hp⟩, hX2,
    (hX2 (y₁, !x) (by simp)).trans (hY1 (y₁, !x) (by simp)), hY1, hY2, List.forall_mem_cons.1 hW⟩
  · simp only [List.pairwise_append, List.pairwise_cons, List.mem_append, or_imp, forall_and]
    tauto
  · simp only [List.mem_append, List.mem_cons, or_imp, forall_and, forall_eq]
    tauto
  · revert p
    simp only [List.mem_append, List.mem_cons, or_imp, forall_and, List.not_mem_nil, or_false,
        forall_eq]
    have := h0.2.trans hrow.1.1.1.2.1
    tauto

/-- **A fork of framed tangles.**  The strands over `K` pass behind those to the right of them, the
first two of which are then joined with the strands at `x₁` and `x₂`.  Below a given class `g` this
has a member that consists up to the height `3` of vertical strands, the two caps and the strands
`C` that pass behind, which are at a lower height before they are at their new places. -/
theorem exists_forkTangle {L K F R : List (ℝ × Bool)} {x₁ x₂ y₁ y₂ c : ℝ} {x : Bool}
    (hrow : (L ++ [(x₁, x), (x₂, x)] ++ K ++ ([(y₁, !x), (y₂, !x)] ++ F) ++ R).Pairwise
      fun p q => p.1 < q.1) (h0 : ∀ p ∈ L ++ [(x₁, x)], 0 < p.1) (hc : 0 < c)
    (hcB : ∀ a ∈ [(y₁, !x), (y₂, !x)] ++ F, ∀ o ∈ K, a.1 < o.1 + c)
    (hcR : ∀ o ∈ K, ∀ p ∈ R, o.1 + c < p.1) {l k f r u₀ u₁ u₂ : List Bool}
    (hl : L.map Prod.snd = l) (hk : K.map Prod.snd = k) (hf : F.map Prod.snd = f)
    (hr : R.map Prod.snd = r) (h₀ : u₀ = l ++ [x, x] ++ (k ++ ([!x, !x] ++ f)) ++ r)
    (h₁ : u₁ = l ++ [x, x] ++ ([!x, !x] ++ f ++ k) ++ r)
    (h₁' : u₁ = l ++ [x, x, !x, !x] ++ (f ++ k ++ r)) (h₂ : u₂ = l ++ [] ++ (f ++ k ++ r))
    (g : FT.of u₂ ⟶ FT.of []) :
    ∃ (m m' : ℕ) (T : FramedTangleB m m') (C : Set (TangentPair (𝓡 3) Space)), IsPlain T ∧
      FT.IsMember (put (back ([!x, !x] ++ f) k) (l ++ [x, x]) r h₀ h₁ ≫
        put (twoCaps x) l (f ++ k ++ r) h₁' h₂ ≫ g) T ∧
      (∀ y, y.1 0 < 3 → (y ∈ tanglePicture T ↔ y ∈ vertPicture 3 (L ++ F ++ R) ∨ y ∈ C ∨
        y ∈ longCap x₂ (y₁ - x₂) x 1 ∨ y ∈ longCap x₁ (y₂ - x₁) x 2)) ∧
      (∀ y, y.1 0 < 1 / 4 → (y ∈ C ↔ y ∈ vertPicture 1 K)) ∧
      ∀ y ∈ C, (y.1 0 ≤ 1 ∧ ∃ o ∈ K, y.1 1 = -o.1 ∧ y.1 2 ≤ 0) ∨ y.1 2 = -1 / 2 ∨
        ∃ o ∈ K, y.1 1 = -(o.1 + c) := by
  obtain ⟨h1, hR, -⟩ := List.pairwise_append.1 hrow
  obtain ⟨h2, hB, hKB⟩ := List.pairwise_append.1 h1
  obtain ⟨hL, hK, -⟩ := List.pairwise_append.1 h2
  obtain ⟨K', hK'⟩ : ∃ K', K' = K.map fun o : ℝ × Bool => (o.1 + c, o.2) := ⟨_, rfl⟩
  have hK's : K'.Pairwise fun p q => p.1 < q.1 := by
    rw [hK']
    exact List.pairwise_map.2 (hK.imp fun h => add_lt_add_left h c)
  have hBK' : ∀ a ∈ [(y₁, !x), (y₂, !x)] ++ F, ∀ o ∈ K', a.1 < o.1 := fun a ha => by
    rw [hK']
    exact List.forall_mem_map.2 (hcB a ha)
  have hK'R : ∀ o ∈ K', ∀ p ∈ R, o.1 < p.1 := by
    rw [hK']
    exact List.forall_mem_map.2 hcR
  have hk' : K'.map Prod.snd = k := by
    rw [hK', List.map_map, ← hk]
    rfl
  obtain ⟨hs, hyR, X, Y, W, hX1, hX2, hXY, hY1, hY2, hYW, hRW⟩ :=
    exists_forkPlaces hrow h0 hBK' hK'R hK's
  have hx₁ := hX1 (x₁, x) (by simp)
  have hx₂ := hX1 (x₂, x) (by simp)
  have hy₁ := hX2 (y₁, !x) (by simp)
  have hy₂ := hX2 (y₂, !x) (by simp)
  have hy₁' := hY1 (y₁, !x) (by simp)
  have hy₂' := hY1 (y₂, !x) (by simp)
  -- the strands pass
  obtain ⟨m₁, n₁, M₁, C, hM1w, hM1h, hM1, hM1m, hM1p, hC0, hC1, hC2⟩ := exists_passLayer (X := X)
    (Y := Y) (W := W) hL hB hK hR hc (hx₁.1.trans hx₁.2) hXY hYW hX1
    (fun a ha => ⟨hX2 a (List.mem_append_right _ ha), hY1 a (List.mem_append_left _ ha)⟩)
    (fun o ho => ⟨hX2 o (List.mem_append_left _ ho), hY1 _ (List.mem_append_right _
      (hK' ▸ List.mem_map_of_mem ho))⟩) (fun p hp => ⟨hY2 p hp, hRW p hp⟩)
    fun a ha o ho => ⟨hKB o (List.mem_append_right _ ho) a ha, hcB a ha o ho⟩
  -- the inner cap
  have hLs := List.pairwise_append.1 hL
  have hL₁ : (L ++ [(x₁, x)]).Pairwise fun p q => p.1 < q.1 := List.pairwise_append.2
    ⟨hLs.1, List.pairwise_singleton _ _, fun p hp => List.forall_mem_singleton.2
      (hLs.2.2 p hp (x₁, x) (by simp))⟩
  have hL₁x : ∀ p ∈ L ++ [(x₁, x)], 0 < p.1 ∧ p.1 < x₂ := fun p hp => ⟨h0 p hp, by
    rcases List.mem_append.1 hp with hp | hp
    · exact hLs.2.2 p hp (x₂, x) (by simp)
    · rw [List.mem_singleton.1 hp]
      simpa using hLs.2.1⟩
  have hRy : ∀ p ∈ (y₂, !x) :: (F ++ K' ++ R), y₁ < p.1 ∧ p.1 < W := fun p hp => ⟨hyR p hp, by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact hy₂'.trans hYW
    rcases List.mem_append.1 hp with hp | hp
    · refine (hY1 p ?_).trans hYW
      rcases List.mem_append.1 hp with hp | hp
      exacts [List.mem_append_left _ (List.mem_append_right _ hp), List.mem_append_right _ hp]
    · exact hRW p hp⟩
  obtain ⟨m₂, n₂, M₂, hM2w, hM2h, hM2, hM2m, hM2p⟩ := exists_capLayer (L := L ++ [(x₁, x)])
    (R := (y₂, !x) :: (F ++ K' ++ R)) (x := x₂) (d := y₁ - x₂) (W := W) hL₁ hs hx₂.1
    (sub_pos.2 (hx₂.2.trans hy₁)) (by linarith) hL₁x
    (fun p hp => by rw [add_sub_cancel]; exact hRy p hp) x
  -- the outer cap
  obtain ⟨hsy, hs'⟩ := List.pairwise_cons.1 hs
  obtain ⟨m₃, n₃, M₃, hM3w, hM3h, hM3, hM3m, hM3p⟩ := exists_capLayer (L := L)
    (R := F ++ K' ++ R) (x := x₁) (d := y₂ - x₁) (W := W) hLs.1 hs' hx₁.1
    (sub_pos.2 (hx₁.2.trans hy₂)) (by linarith)
    (fun p hp => ⟨h0 p (List.mem_append_left _ hp), hLs.2.2 p hp (x₁, x) (by simp)⟩)
    (fun p hp => by
      rw [add_sub_cancel]
      exact ⟨hsy p hp, (hRy p (List.mem_cons_of_mem _ hp)).2⟩) x
  -- the classes
  have e₁ : (L ++ [(x₁, x), (x₂, x)]).map Prod.snd = l ++ [x, x] := by simp [hl]
  have e₂ : (L ++ [(x₁, x)]).map Prod.snd = l ++ [x] := by simp [hl]
  have e₃ : ([(y₁, !x), (y₂, !x)] ++ F).map Prod.snd = [!x, !x] ++ f := by simp [hf]
  have e₄ : (F ++ K' ++ R).map Prod.snd = f ++ k ++ r := by simp [hf, hk', hr]
  have e₅ : ((y₂, !x) :: (F ++ K' ++ R)).map Prod.snd = (!x) :: (f ++ k ++ r) :=
    congrArg _ e₄
  rw [hl, e₄] at hM3m
  rw [e₂, e₅] at hM2m
  rw [e₁, e₃, hk, hr] at hM1m
  have h₃ : l ++ [x] ++ [] ++ (!x) :: (f ++ k ++ r) = l ++ [x, !x] ++ (f ++ k ++ r) := by simp
  have h₄ : u₁ = l ++ [x] ++ [x, !x] ++ (!x) :: (f ++ k ++ r) := by simp [h₁']
  replace hM3m := isMember_put_of_whisker h₃ h₂ hM3m
  replace hM2m := isMember_put_of_whisker h₄ rfl hM2m
  replace hM1m := isMember_put_of_whisker (f := back ([!x, !x] ++ f) k) h₀ h₁ hM1m
  obtain ⟨N, N', T', U, h', -, hU, hT'⟩ := exists_above (ι := Unit) (M := fun _ => M₃)
    (fun _ => hM3) (m := fun _ => _) (fun _ => hM3m) (fun _ => hM3w) (fun _ => hM3h)
    (fun _ _ _ _ h => h) g
  obtain ⟨hT1, hT2, hT3, -, hT4⟩ := hT' ()
  generalize T' () = T₃ at hT1 hT2 hT3 hT4
  -- the pictures of the layers
  have hup : ∀ z : TangentPair (𝓡 3) Space, (shiftPair (boxCoord (0, 0, 1)) z).1 0 = z.1 0 + 1 :=
    fun _ => rfl
  have q₃ : ∀ z : TangentPair (𝓡 3) Space, z.1 0 ∈ Ico 0 1 → (z ∈ tanglePicture T₃ ↔
      (∃ p ∈ L ++ (F ++ K' ++ R), IsOnStrand z p) ∨ z ∈ longCap x₁ (y₂ - x₁) x 0) :=
    fun z hz => by
      rw [hT4, mem_union, or_iff_left fun h => (hU z h).not_gt hz.2, hM3p, ← longCap_zero,
        mem_union, mem_vertPicture_iff_isOnStrand, and_iff_right ⟨hz.1, hz.2.le⟩]
  have q₂ : ∀ z : TangentPair (𝓡 3) Space, z.1 0 ∈ Icc 0 1 → (z ∈ tanglePicture M₂ ↔
      (∃ p ∈ L ++ [(x₁, x)] ++ (y₂, !x) :: (F ++ K' ++ R), IsOnStrand z p) ∨
        z ∈ longCap x₂ (y₁ - x₂) x 0) := fun z hz => by
      rw [hM2p, ← longCap_zero, mem_union, mem_vertPicture_iff_isOnStrand, and_iff_right hz]
  have q₁ : ∀ z : TangentPair (𝓡 3) Space, z.1 0 ∈ Icc 0 1 → (z ∈ tanglePicture M₁ ↔
      (∃ p ∈ L ++ [(x₁, x), (x₂, x)] ++ ([(y₁, !x), (y₂, !x)] ++ F) ++ R, IsOnStrand z p) ∨
        z ∈ C) := fun z hz => by
      rw [hM1p, mem_union, mem_vertPicture_iff_isOnStrand, and_iff_right hz]
  have hbot : ∀ {a b : ℝ} {z : TangentPair (𝓡 3) Space}, z.1 0 = 0 → (z ∈ longCap a (b - a) x 0 ↔
      IsOnStrand z (a, x) ∨ IsOnStrand z (b, !x)) := fun {a b z} hz => by
    rw [mem_longCap_iff le_rfl (by rw [hz]; norm_num), and_iff_right hz.ge, add_sub_cancel]
  have htop : ∀ {a b : ℝ} {z : TangentPair (𝓡 3) Space}, z.1 0 = 0 →
      shiftPair (boxCoord (0, 0, 1)) z ∉ longCap a b x 0 := fun {a b z} hz h => by
    have h1 := lt_of_mem_longCap h
    rw [hup, hz] at h1
    exact lt_irrefl _ h1
  obtain ⟨m₄, n₄, T₂, hT2w, hT2, hT2m, hT2p, hT2p'⟩ := exists_stack hM2 hT1 hM2m hT2
    (hT3.trans hM2w.symm) hM2h fun z hz => by
      rw [q₃ z (by simp [hz]), q₂ _ (by rw [hup, hz]; simp), hbot hz, exists_mem_append_iff,
        exists_mem_append_cons_iff, iff_false_intro (htop hz), false_or]
      simp only [isOnStrand_shiftPair]
  obtain ⟨m₅, n₅, T₁, -, hT1, hT1m, hT1p, hT1p'⟩ := exists_stack hM1 hT2 hM1m hT2m
    (hT2w.trans (hM2w.trans hM1w.symm)) hM1h fun z hz => by
      rw [hT2p z (by rw [hz]; exact one_pos), q₂ z (by simp [hz]), q₁ _ (by rw [hup, hz]; simp),
        hbot hz, hC1 _ (by rw [hup, hz]; norm_num), ← hK', mem_vertPicture_iff_isOnStrand,
        and_iff_right (by rw [hup, hz]; simp), exists_mem_append_cons_iff, exists_mem_fork_iff]
      simp only [isOnStrand_shiftPair]
  have hvert : ∀ {y : TangentPair (𝓡 3) Space}, y.1 0 ∈ Ico 0 3 → (y ∈ vertPicture 3 (L ++ F ++ R) ↔
      ∃ p ∈ L ++ F ++ R, IsOnStrand y p) := fun {y} hy => by
    rw [mem_vertPicture_iff_isOnStrand, and_iff_right ⟨hy.1, hy.2.le⟩]
  -- the strands that pass, over the whole height
  obtain ⟨C', hC'0, hC'1⟩ : ∃ C' : Set (TangentPair (𝓡 3) Space),
      (∀ y, y.1 0 < 1 → (y ∈ C' ↔ y ∈ C)) ∧
        ∀ y, 1 ≤ y.1 0 → (y ∈ C' ↔ ∃ p ∈ K', IsOnStrand y p) :=
    ⟨{y | (y.1 0 < 1 ∧ y ∈ C) ∨ 1 ≤ y.1 0 ∧ ∃ p ∈ K', IsOnStrand y p},
      fun y hy => ⟨fun h => h.elim And.right fun h => absurd h.1 hy.not_ge, fun h => .inl ⟨hy, h⟩⟩,
      fun y hy => ⟨fun h => h.elim (fun h => absurd h.1 hy.not_gt) And.right,
        fun h => .inr ⟨hy, h⟩⟩⟩
  refine ⟨m₅, n₅, T₁, C', hT1, ?_, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · have e := put_twoCaps x rfl rfl (hs := h₁') (ht := h₂) (hs' := h₄) (hm := rfl) (hm' := h₃)
    rw [e, Category.assoc]
    exact hT1m
  · rcases lt_or_ge (y.1 0) 0 with h0 | h0
    · refine iff_of_false (fun h => h0.not_ge (mem_Icc_of_mem_tanglePicture h).1) ?_
      rintro (h | h | h | h)
      · exact h0.not_ge (mem_vertPicture.1 h).1.1
      · rw [hC'0 y (by linarith), hC0 y (by linarith)] at h
        exact h0.not_ge (mem_vertPicture.1 h).1.1
      · exact h0.not_ge ((mem_longCap_iff one_pos.le (by linarith)).1 h).1
      · exact h0.not_ge ((mem_longCap_iff two_pos.le (by linarith)).1 h).1
    rcases lt_or_ge (y.1 0) 1 with h1 | h1
    · rw [hT1p y h1, q₁ y ⟨h0, h1.le⟩, hvert ⟨h0, hy⟩, mem_longCap_iff one_pos.le (by linarith),
        mem_longCap_iff two_pos.le (by linarith), and_iff_right h0, and_iff_right h0,
        add_sub_cancel, add_sub_cancel, hC'0 y h1]
      exact exists_mem_fork_iff
    obtain ⟨z, rfl⟩ := (bijective_shiftPair (boxCoord (0, 0, 1))).2 y
    rw [hvert ⟨h0, hy⟩, hC'1 _ h1]
    rw [hup] at hy h1 h0
    rcases lt_or_ge (z.1 0) 1 with h2 | h2
    · rw [hT1p' z (by linarith), hT2p z h2, q₂ z ⟨by linarith, h2.le⟩,
        mem_longCap_iff_shiftPair one_pos.le (by rwa [hup]),
        (bijective_shiftPair _).1.mem_set_image,
        mem_longCap_iff two_pos.le (by rw [hup]; linarith), hup, and_iff_right h0, add_sub_cancel]
      simp only [isOnStrand_shiftPair]
      exact exists_mem_append_cons_iff
    obtain ⟨w, rfl⟩ := (bijective_shiftPair (boxCoord (0, 0, 1))).2 z
    have h3 : shiftPair (boxCoord (0, 0, 1)) (shiftPair (boxCoord (0, 0, 1)) w) =
        shiftPair (boxCoord (0, 0, 2)) w := by
      refine tangentPair_ext ?_ rfl rfl
      show w.1 + boxCoord (0, 0, 1) + boxCoord (0, 0, 1) = w.1 + boxCoord (0, 0, 2)
      rw [add_assoc, ← map_add]
      norm_num
    rw [hup] at hy h1 h0 h2
    have h4 : shiftPair (boxCoord (0, 0, 2)) w ∉ longCap x₂ (y₁ - x₂) x 1 := fun h => by
      have h5 := lt_of_mem_longCap h
      rw [← h3, hup, hup] at h5
      linarith
    rw [hT1p' _ (by rw [hup]; linarith), hT2p' w (by linarith), q₃ w ⟨by linarith, by linarith⟩,
      h3, mem_longCap_iff_shiftPair (h := 2) two_pos.le (by rw [← h3, hup, hup]; linarith),
      (bijective_shiftPair _).1.mem_set_image, iff_false_intro h4, false_or]
    simp only [isOnStrand_shiftPair]
    exact exists_mem_append_iff
  · rw [hC'0 y (by linarith), hC0 y hy]
  · rcases lt_or_ge (y.1 0) 1 with h1 | h1
    · exact (hC2 y ((hC'0 y h1).1 hy)).imp_left (And.intro h1.le)
    · obtain ⟨p, hp, hy⟩ := (hC'1 y h1).1 hy
      rw [hK'] at hp
      obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hp
      exact .inr (.inr ⟨o, ho, congrArg (fun p : Space => p 1) (fst_of_mem_upRay hy)⟩)

end FurtherTheorems.SLnInjective
