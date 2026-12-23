/-
The webs of an antiparallel bigon without its cycle.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BigonStraightenCode
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondAntiColours
import Canon.Lemmas.LinkPoly.FoamEvaluation.PieceWebSplitting

/-!
# The webs of an antiparallel bigon without its cycle

With both crossings smoothed the sides of the bigon form a circle; without it the pieces carry a
web, one step round the circle below the resolution.  With both crossings thick the resolution of
the diagram with the bigon pulled straight is two steps round the cycle below.

* `GlFoam.IsCycleStep.congr_bottom`: the web below may be replaced by one of equal flows.
* `GlFoam.DrawnDiagram.IsAntiBigon.isThinning_circle`: the pieces without the circle.
* `GlFoam.DrawnDiagram.IsAntiBigon.isCycleStep_circle`: the step to the resolution.
* `GlFoam.DrawnDiagram.IsAntiBigon.isCycleStep_straightened`: the step from the diagram pulled
  straight.
-/

namespace GlFoam

/-- A step from another web with the same flows, whose segments are segments above, is one too. -/
theorem IsCycleStep.congr_bottom {n : ℕ} [NeZero n] {Γ Δ Γ' : PlaneWeb} {m : ℕ}
    {P : Fin n → ℝ × ℝ} {left : Bool} (h : IsCycleStep Γ Γ' m P left)
    (hflow : ∀ p q, Δ.netFlow p q = Γ.netFlow p q)
    (hseg : ∀ x, ∃ y, ({Δ.tail x, Δ.head x} : Set (ℝ × ℝ)) = {Γ'.tail y, Γ'.head y}) :
    IsCycleStep Δ Γ' m P left := by
  have up : ∀ x, ∃ y, ({unionTail Δ Γ' x, unionHead Δ Γ' x} : Set (ℝ × ℝ)) =
      {Γ'.tail y, Γ'.head y} := by
    rintro (x | x)
    exacts [hseg x, ⟨x, rfl⟩]
  refine ⟨h.pos, h.three_le, h.injective, fun p q => by rw [hflow, h.step], fun x y => ?_,
    fun j q h₁ h₂ hq => h.outside j q h₁ h₂ (.inr ?_), fun p => ?_⟩
  · obtain ⟨a, ha⟩ := up x
    obtain ⟨b, hb⟩ := up y
    have e : ∀ {u v u' v' : ℝ × ℝ}, ({u, v} : Set (ℝ × ℝ)) = {u', v'} →
        segment ℝ u v = segment ℝ u' v' := fun e => by
      rcases Set.pair_eq_pair_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [rfl, segment_symm ℝ _ _]
    rw [e ha, e hb, ha, hb]
    exact h.meet (.inr a) (.inr b)
  · rcases hq with hq | hq
    · obtain ⟨⟨x, hx⟩, rfl⟩ := hq
      obtain ⟨y, hy⟩ := hseg x
      refine Γ'.joins_of_segment y ?_
      have hΔ : s(Γ'.tail y, Γ'.head y) = s(Δ.tail x, Δ.head x) :=
        Sym2.eq_iff.2 (Set.pair_eq_pair_iff.1 hy.symm)
      refine hΔ.trans ?_
      simp only [PlaneWeb.farEnd]
      rcases hx with hx | hx
      · rw [if_pos hx, hx]
      · rw [if_neg fun e => Δ.tail_ne_head x (e.trans hx.symm), hx, Sym2.eq_swap]
    · exact hq
  · refine le_trans (Set.ncard_le_ncard ?_ ?_) (h.valence p)
    · rintro q ⟨x, hx⟩
      obtain ⟨y, hy⟩ := up x
      exact ⟨.inr y, Set.pair_eq_pair_iff.1 (hy.symm.trans (Set.pair_eq_pair_iff.2 hx))⟩
    · refine ((Set.finite_range (unionTail Γ Γ')).union
        (Set.finite_range (unionHead Γ Γ'))).subset ?_
      rintro q ⟨x, ⟨-, rfl⟩ | ⟨rfl, -⟩⟩
      exacts [.inr ⟨x, rfl⟩, .inl ⟨x, rfl⟩]

namespace DrawnDiagram

namespace IsAntiBigon

variable {D : DrawnDiagram} {A B : Fin D.numCrossings} {l : Bool} (h : D.IsAntiBigon A B l)

open Classical in
/-- The thicknesses without the circle of a smoothed bigon. -/
noncomputable def circleThickness (A B : Fin D.numCrossings) (l : Bool) (r : D.State)
    (x : D.Piece) : ℕ :=
  D.pieceThickness r x - if x ∈ D.bigonPieces l false A B then 1 else 0

include h

open Classical in
/-- What comes in round the cycle of a bigon goes out. -/
theorem sum_pieces_ends (thick : Bool) (p : ℝ × ℝ) :
    ∑ x, (if x ∈ D.bigonPieces l thick A B then (1 : ℤ) else 0) *
      ((if D.pieceHead x = p then 1 else 0) - if D.pieceTail x = p then 1 else 0) = 0 := by
  set L := D.bigonPieces l thick A B with hL
  have hget : Function.Injective L.get :=
    List.nodup_iff_injective_get.1 (List.Nodup.of_map _ (h.nodup_tails thick))
  rw [← Fintype.sum_of_injective L.get hget
    (fun j => (if D.pieceHead (L.get j) = p then (1 : ℤ) else 0) -
      if D.pieceTail (L.get j) = p then 1 else 0) _
    (fun x hx => by rw [if_neg fun hm => hx (List.mem_iff_get.1 hm), zero_mul])
    fun j => by rw [if_pos (List.get_mem L j), one_mul]]
  rw [Finset.sum_sub_distrib, sub_eq_zero, ← Equiv.sum_comp (Equiv.addRight 1)
    fun j => if D.pieceTail (L.get j) = p then (1 : ℤ) else 0]
  simp only [Equiv.coe_addRight]
  exact Finset.sum_congr rfl fun j _ => by rw [(h.isPath_pieces thick).head_get]; rfl

variable (hD : ∀ e, D.colour e = 1) {r : D.State} (hA : (r A : ℕ) = 0) (hB : (r B : ℕ) = 0)
include hD hA hB

omit h in
/-- The rungs at a smoothed bigon. -/
theorem rung_smoothed : D.rung r A = (bif false then 1 else 0) ∧
    D.rung r B = (bif false then 1 else 0) := by
  simp [rung, leftColour, rightColour, hD, hA, hB]

open Classical in
/-- **The pieces without the circle** carry a web. -/
theorem isThinning_circle : D.IsThinning r (circleThickness A B l r) := by
  refine ⟨fun x hx => by simp [circleThickness, hx], fun p => ?_⟩
  have hle : ∀ x,
      (if x ∈ D.bigonPieces l false A B then 1 else 0) ≤ D.pieceThickness r x := by
    intro x
    split_ifs with hm
    · obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hm
      exact Nat.one_le_iff_ne_zero.2
        (h.thickness_get hD (rung_smoothed hD hA hB).1 (rung_smoothed hD hA hB).2 j)
    · exact Nat.zero_le _
  simp only [circleThickness, Nat.cast_sub (hle _), sub_mul, Finset.sum_sub_distrib,
    Nat.cast_ite, Nat.cast_one, Nat.cast_zero, (D.isThinning_pieceThickness r).flow,
    h.sum_pieces_ends false, sub_zero]

/-- **The step round the circle.** -/
theorem isCycleStep_circle :
    IsCycleStep (D.pieceWeb (h.isThinning_circle hD hA hB)) (D.resolution r) 1
      (D.bigonLoop l false A B) l := by
  classical
  obtain ⟨hrA, hrB⟩ := rung_smoothed hD hA hB
  refine (h.isCycleStep_lowered (thick := false) hD hrA hrB one_pos).congr_bottom
    (fun p q => ?_) fun x => ?_
  · have e := (h.isCycleStep_lowered (thick := false) hD hrA hrB one_pos).step p q
    rw [netFlow_pieceWeb]
    rw [← D.pieceWeb_pieceThickness r, netFlow_pieceWeb] at e
    set L := D.bigonPieces l false A B with hL
    have hget : Function.Injective L.get :=
      List.nodup_iff_injective_get.1 (List.Nodup.of_map _ (h.nodup_tails false))
    have hsum : ∀ u v, ((Finset.univ.filter fun j : Fin L.length =>
        D.bigonLoop l false A B j = u ∧ D.bigonLoop l false A B (j + 1) = v).card : ℤ) =
        ∑ x, if x ∈ L then
          (if D.pieceTail x = u ∧ D.pieceHead x = v then (1 : ℤ) else 0) else 0 := fun u v => by
      rw [← Fintype.sum_of_injective L.get hget
        (fun j => if D.pieceTail (L.get j) = u ∧ D.pieceHead (L.get j) = v then (1 : ℤ) else 0)
        _
        (fun x hx => if_neg fun hm => hx (List.mem_iff_get.1 hm))
        fun j => (if_pos (List.get_mem L j)).symm]
      rw [Finset.sum_boole]
      simp only [h.bigonLoop_succ]
      rfl
    erw [hsum, hsum] at e
    rw [← Finset.sum_sub_distrib, Nat.cast_one, one_mul, ← sub_eq_iff_eq_add] at e
    refine Eq.trans ?_ e
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [circleThickness, ← hL]
    by_cases hy : y ∈ L
    · obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hy
      have h1 : 1 ≤ D.pieceThickness r (L.get j) :=
        Nat.one_le_iff_ne_zero.2 (h.thickness_get hD hrA hrB j)
      simp only [if_pos hy]
      rw [Nat.cast_sub h1]
      ring
    · simp only [if_neg hy, Nat.sub_zero, sub_zero]
  · obtain ⟨j, -, hj⟩ := exists_present_resolution (h.isThinning_circle hD hA hB)
    exact ⟨j x, by rw [(hj x).1, (hj x).2]⟩

omit hA hB

open Classical in
/-- **The step from the diagram pulled straight.** -/
theorem isCycleStep_straightened (s : h.straightened.State)
    (hrs : ∀ d, (r (otherAt A B d).1 : ℕ) = s d) (hA : (r A : ℕ) = 1) (hB : (r B : ℕ) = 1) :
    IsCycleStep (h.straightened.resolution s) (D.resolution r) 2 (D.bigonLoop l true A B) l := by
  have hrA : D.rung r A = bif true then 1 else 0 := by simp [rung, leftColour, rightColour, hD, hA]
  have hrB : D.rung r B = bif true then 1 else 0 := by simp [rung, leftColour, rightColour, hD, hB]
  refine (h.isCycleStep_lowered (thick := true) hD hrA hrB two_pos).congr_bottom
    (fun p q => ?_) fun x => ?_
  · have e := (h.isCycleStep_lowered (thick := true) hD hrA hrB two_pos).step p q
    rw [h.netFlow_straightened hD s r hrs hA hB, e, polygonTurns, Finset.sum_sub_distrib,
      Finset.sum_boole, Finset.sum_boole]
    exact add_sub_cancel_right _ _
  · obtain ⟨z, hz⟩ : ∃ z, h.straightened.pieceAt s x = z := ⟨_, rfl⟩
    have ht := h.straightened.pieceThickness_pieceAt s x
    rw [hz] at ht
    suffices hp : ∃ y, D.pieceThickness r y ≠ 0 ∧
        ({h.straightened.pieceTail z, h.straightened.pieceHead z} : Set (ℝ × ℝ)) =
          {D.pieceTail y, D.pieceHead y} by
      obtain ⟨y, hy, he⟩ := hp
      obtain ⟨j, hj⟩ := D.exists_pieceAt hy
      refine ⟨j, ?_⟩
      simp only [resolution, hz, hj]
      exact he
    rcases z with i | ⟨c, k⟩
    · refine ⟨(keptAt A B i).1, ?_, ?_⟩
      · have hk := (keptAt A B i).2
        have hpl : h.straightened.IsPlain i := by
          by_contra hn
          exact ht (by simp [pieceThickness, hn])
        rw [h.isPlain_straightened_iff] at hpl
        generalize (keptAt A B i).1 = y at hk hpl ⊢
        rcases y with e | ⟨c, k⟩
        · simp [pieceThickness, hpl e rfl, hD]
        · obtain ⟨hc, h2, h3⟩ := hk
          have hr : D.rung r c = 1 := by rcases hc with rfl | rfl <;> simpa using ‹_›
          simp only [pieceThickness, Sum.elim_inr, leftColour, rightColour, hD, hr]
          exact (by decide : ∀ k : Fin 8, k ≠ 2 → k ≠ 3 → ladderLabel 1 1 1 k ≠ 0) k h2
            h3
      · rcases namedPoint_ends (A := A) (B := B) (l := l) (keptAt A B i).1 with
          ⟨hs, hf⟩ | ⟨hs, hf⟩
        · exact congrArg₂ (fun u v => ({u, v} : Set (ℝ × ℝ))) hs hf
        · exact (congrArg₂ (fun u v => ({u, v} : Set (ℝ × ℝ))) hs hf).trans
            (Set.pair_comm _ _)
    · refine ⟨.inr ((otherAt A B c).1, k), ?_, ?_⟩
      · simpa [pieceThickness, rung, leftColour, rightColour, hD, hrs c, straightened] using ht
      · simp only [pieceTail, pieceHead, Sum.elim_inr, h.node_straightened]

end IsAntiBigon

end DrawnDiagram

end GlFoam
