/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.BottomLayer
import Canon.Lemmas.FurtherTheorems.SLnInjective.CupTangle
import Canon.Lemmas.Skein.RogerYang.Span.Merge.Height
import Canon.Lemmas.Tangle.EndRays
import Canon.Lemmas.Tangle.MorseWordStandard
import Mathlib.Order.CountableDenseLinearOrder

/-!
# Tangles that begin with a cap

Two neighbouring ends of opposite signs on the bottom line are joined by a cap, between vertical
strands and below a given class of framed tangles.

## Main results

* `FurtherTheorems.SLnInjective.exists_capLayer`: a cap between vertical strands, with its picture.
* `FurtherTheorems.SLnInjective.exists_capTangle`: such a framed tangle with its picture.
-/

open scoped ContDiff Manifold
open Set Skein CategoryTheory MonoidalCategory TangleB TangleB.Curve

noncomputable section

namespace FurtherTheorems.SLnInjective

/-- There is a place between the strands of two lists. -/
theorem exists_place_between {A B : List (ℝ × Bool)} (h : ∀ p ∈ A, ∀ q ∈ B, p.1 < q.1) :
    ∃ X : ℝ, (∀ p ∈ A, p.1 < X) ∧ ∀ q ∈ B, X < q.1 := by
  obtain ⟨X, h1, h2⟩ := Order.exists_between_finsets (A.map Prod.fst).toFinset
    (B.map Prod.fst).toFinset (fun x hx y hy => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hx)
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hy)
      exact h p hp q hq)
  exact ⟨X, fun p hp => h1 _ (List.mem_toFinset.2 (List.mem_map_of_mem hp)),
    fun q hq => h2 _ (List.mem_toFinset.2 (List.mem_map_of_mem hq))⟩

/-- Changes of the width of a box which are affine in the middle. -/
theorem exists_isIncrDiffeo_of_width {x d W : ℝ} (hx : 0 < x) (hd : 0 < d) (hW : x + d < W) :
    ∃ f : ℝ → ℝ, IsIncrDiffeo f ∧ f 0 = 0 ∧ f 2 = W ∧
      ∀ t ∈ Icc (1 / 2 : ℝ) (3 / 2), f t = x + d * (t - 1 / 2) := by
  obtain ⟨f, hf, hf0, hf1⟩ := (FramedTangleB.isIncrDiffeo_const_mul (r := 2 * x)
    (by linarith)).exists_glue ((FramedTangleB.isIncrDiffeo_const_mul hd).shift (1 / 2) x)
      (a := 1 / 4) (b := 1 / 2) (by norm_num) (by linarith)
  obtain ⟨g, hg, hg0, hg1⟩ := hf.exists_glue ((FramedTangleB.isIncrDiffeo_const_mul
    (r := 2 * (W - (x + d))) (by linarith)).shift 2 W) (a := 3 / 2) (b := 7 / 4) (by norm_num)
      (by rw [hf1 _ (by norm_num)]; linarith)
  refine ⟨g, hg, ?_, ?_, fun t ht => ?_⟩
  · rw [hg0 _ (by norm_num), hf0 _ (by norm_num), mul_zero]
  · rw [hg1 _ (by norm_num), sub_self, mul_zero, zero_add]
  · rw [hg0 _ ht.2, hf1 _ ht.1, add_comm]

/-- A cap in a box of any width, with its picture. -/
theorem exists_cap {x d W : ℝ} (hx : 0 < x) (hd : 0 < d) (hW : x + d < W) (s : Bool) :
    ∃ T : FramedTangleB 1 0, T.width = W ∧ T.height = 1 ∧ IsPlain T ∧
      FT.IsMember (FramedHom.cap' s : FT.of [s, !s] ⟶ FT.of []) T ∧
      tanglePicture T = ⋃ t : Icc (0 : ℝ) 1, upRay (boxCoord (bendArc x d false t))
        (dirSign (!s) • boxCoord (deriv (bendArc x d false) t)) := by
  obtain ⟨f, hf, hf0, hfW, hfm⟩ := exists_isIncrDiffeo_of_width hx hd hW
  set T := (FramedTangleB.cap (!s)).rescale f (fun t => t) hf isIncrDiffeo_id hf0 rfl
  have harc : T.arc = fun _ => directed (!s) (bendArc x d false) := by
    funext i t
    refine Prod.ext ?_ rfl
    show f (1 / 2 + 1 * smoothStep (if (!s) = true then t else 1 - t)) = x + d * smoothStep _
    have h0 := smoothStep_nonneg (if (!s) = true then t else 1 - t)
    have h1 := smoothStep_le_one (if (!s) = true then t else 1 - t)
    rw [one_mul, hfm _ ⟨by linarith, by linarith⟩, add_sub_cancel_left]
  have hB : T.IsBlackboard := ⟨fun i t ht =>
    Prod.ext (mul_zero _) (Prod.ext rfl (mul_zero _)), fun j => j.elim0⟩
  have hup : ∀ i, IsUpright (T.arc i) false true := fun i => by
    rw [harc]
    have h := (isUpright_bendArc x d false).directed (!s)
    cases s <;> exact h
  have hS := hasStraightEnds_of_isUpright hup
  have hm : FT.IsMember (FramedHom.cap' s : FT.of [s, !s] ⟶ FT.of []) (FramedTangleB.cap (!s)) := by
    cases s <;> exact FramedHom.isClassOf_mk _ _
  refine ⟨T, hfW, rfl, ⟨hS, hS.hasVerticalEnds fun i => ?_, hB.hasBlackboardEnds⟩,
    FramedHom.IsClassOf.of_freeEndIsotopic hm
      (FramedTangleB.isotopic_rescale _ _ _ _ _).freeEndIsotopic, ?_⟩
  · rw [(hup i).deriv_zero, (hup i).deriv_one]
    exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
  · have h1 : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ∈ Icc (0 : ℝ) 1 := fun t ht =>
      ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
    rw [tanglePicture_of_isBlackboard hB, harc]
    simp only [deriv_directed, map_smul]
    ext x
    simp only [mem_iUnion]
    cases s
    · exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨0, h⟩⟩
    · exact ⟨fun ⟨_, t, h⟩ => ⟨⟨1 - t, h1 t t.2⟩, h⟩, fun ⟨t, h⟩ => ⟨0, ⟨1 - t, h1 t t.2⟩, by
        simpa [directed, dirSign] using h⟩⟩

/-- **A cap between vertical strands.** -/
theorem exists_capLayer {L R : List (ℝ × Bool)} (hL : L.Pairwise fun a b => a.1 < b.1)
    (hR : R.Pairwise fun a b => a.1 < b.1) {x d W : ℝ} (hx : 0 < x) (hd : 0 < d) (hW : x + d < W)
    (hLx : ∀ p ∈ L, 0 < p.1 ∧ p.1 < x) (hRx : ∀ p ∈ R, x + d < p.1 ∧ p.1 < W) (s : Bool) :
    ∃ (a c : ℕ) (M : FramedTangleB a c), M.width = W ∧ M.height = 1 ∧ IsPlain M ∧
      FT.IsMember ((FT.of (L.map Prod.snd) ◁ (FramedHom.cap' s : FT.of [s, !s] ⟶ FT.of [])) ▷
        FT.of (R.map Prod.snd)) M ∧
      tanglePicture M = vertPicture 1 (L ++ R) ∪ ⋃ t : Icc (0 : ℝ) 1,
        upRay (boxCoord (bendArc x d false t))
          (dirSign (!s) • boxCoord (deriv (bendArc x d false) t)) := by
  obtain ⟨X, hX, hXx⟩ := exists_place_between (A := (0, s) :: L) (B := [(x, s)])
    (List.forall_mem_cons.2 ⟨List.forall_mem_singleton.2 hx, fun p hp =>
      List.forall_mem_singleton.2 (hLx p hp).2⟩)
  obtain ⟨Y, hY, hYR⟩ := exists_place_between (A := [(x + d, s)]) (B := (W, s) :: R)
    (List.forall_mem_singleton.2 (List.forall_mem_cons.2 ⟨hW, fun p hp => (hRx p hp).1⟩))
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    at hX hXx hY hYR
  obtain ⟨C, hCw, hCh, hC, hCm, hCp⟩ := exists_cap (x := x - X) (d := d) (W := Y - X)
    (sub_pos.2 hXx) hd (by linarith) s
  have hXC : X + C.width = Y := by
    rw [hCw, add_sub_cancel]
  obtain ⟨a, c, M, hMw, hMh, hM, hMm, hMp⟩ := exists_beside hC hCm hL hR hX.1
    (fun p hp => ⟨(hLx p hp).1, hX.2 p hp⟩) (hXC.trans_lt hYR.1) fun p hp =>
      ⟨hXC.trans_lt (hYR.2 p hp), (hRx p hp).2⟩
  have harc : bendArc x d false = fun t => bendArc (x - X) d false t + (X, 0, 0) := by
    funext t
    refine Prod.ext ?_ (add_zero _).symm
    show x + d * _ = x - X + d * _ + X
    ring
  refine ⟨a, c, M, hMw, hMh.trans hCh, hM, hMm, ?_⟩
  rw [hMp, hCp, hCh, vertPicture_append, union_right_comm, image_iUnion]
  congr 1
  refine iUnion_congr fun t => ?_
  rw [shiftPair_image_upRay, ← map_add, harc, deriv_add_const]

/-- **A cap between vertical strands**, below a given class of tangles. -/
theorem exists_capTangle {L R : List (ℝ × Bool)} (hL : L.Pairwise fun a b => a.1 < b.1)
    (hR : R.Pairwise fun a b => a.1 < b.1) {x d : ℝ} (hd : 0 < d) (hx : 0 < x)
    (hLx : ∀ p ∈ L, 0 < p.1 ∧ p.1 < x) (hRx : ∀ p ∈ R, x + d < p.1) {s : Bool}
    {v : List Bool} (g : FT.of ((L.map Prod.snd ++ []) ++ R.map Prod.snd) ⟶ FT.of v) :
    ∃ (a c : ℕ) (T : FramedTangleB a c), IsPlain T ∧
      FT.IsMember (((FT.of (L.map Prod.snd) ◁ (FramedHom.cap' s : FT.of [s, !s] ⟶ FT.of [])) ▷
        FT.of (R.map Prod.snd)) ≫ g) T ∧
      ∀ y : TangentPair (𝓡 3) Space, y.1 0 < 1 → (y ∈ tanglePicture T ↔
        y ∈ vertPicture 1 (L ++ R) ∨ ∃ t ∈ Icc (0 : ℝ) 1, y ∈ upRay (boxCoord (bendArc x d false t))
          (dirSign (!s) • boxCoord (deriv (bendArc x d false) t))) := by
  obtain ⟨W, hW, -⟩ := exists_place_between (A := (x + d, s) :: R) (B := []) (by simp)
  obtain ⟨a', c', M, hMw, hMh, hM, hMm, hMp⟩ := exists_capLayer hL hR hx hd
    (hW _ List.mem_cons_self) hLx (fun p hp => ⟨hRx p hp, hW p (List.mem_cons_of_mem _ hp)⟩) s
  obtain ⟨N, K, T, U, h', -, hU, hT⟩ := exists_above (ι := Unit) (M := fun _ => M) (fun _ => hM)
    (m := fun _ => _) (fun _ => hMm) (fun _ => hMw) (fun _ => hMh) (fun _ _ _ _ h => h) g
  obtain ⟨hT1, hT2, -, -, hT3⟩ := hT ()
  refine ⟨_, _, T (), hT1, hT2, fun y hy => ?_⟩
  have hyU : y ∉ U := fun h => (hU y h).not_gt hy
  rw [hT3, hMp]
  simp only [mem_union, mem_iUnion, Subtype.exists, exists_prop, hyU, or_false]

end FurtherTheorems.SLnInjective
