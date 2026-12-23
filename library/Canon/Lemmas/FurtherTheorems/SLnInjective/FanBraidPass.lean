/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.FanBraid
import Canon.Lemmas.FurtherTheorems.SLnInjective.FanPass

/-!
# The braid of a vertex that passes in front of other strands over a face

Over a face a vertex moves in front of some of the strands through the ports and the edges of some
of the other vertices.  The tangle that its edges trace out, beside the resting strands, is a member
of the braiding, put between vertical strands.

## Main result

* `FurtherTheorems.SLnInjective.exists_isFanBraid_pass`
-/

open scoped Manifold ContDiff
open Set Real Skein Skein.WebPicture TangleB CategoryTheory MonoidalCategory

noncomputable section

namespace FurtherTheorems.SLnInjective

/-- The path of a vertex in front of other strands is smooth. -/
theorem contDiff_passPath (a b : ℝ) : ContDiff ℝ ∞ (passPath a b) := by
  rw [contDiff_euclidean]
  have h : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun t => smoothTransition (f t) :=
    fun hf => smoothTransition.contDiff.comp hf
  intro i
  fin_cases i
  exacts [contDiff_const, contDiff_const.add (contDiff_const.mul (h (by fun_prop))),
    ((h (by fun_prop)).mul (h (by fun_prop))).div_const 2]

/-- The path begins at the first place. -/
theorem passPath_zero (a b : ℝ) : passPath a b 0 = !₂[0, a, 0] := by
  ext i
  fin_cases i <;> simp [passPath, smoothTransition.zero_of_nonpos]

/-- The path ends at the second place. -/
theorem passPath_one (a b : ℝ) : passPath a b 1 = !₂[0, b, 0] := by
  ext i
  fin_cases i <;>
    simp [passPath, smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 3 - 1 by norm_num)]

/-- The path does not meet a strand at a distance from both places. -/
theorem lt_abs_sub_passPath {a b x : ℝ} (ha : 1 ≤ |x - a|) (hb : 1 ≤ |x - b|) (t : ℝ) :
    5 / 8 < |x - passPath a b t 1| ∨ 1 / 8 < |passPath a b t 2| := by
  have h1 : passPath a b t 1 = a + (b - a) * smoothTransition (3 * t - 1) := rfl
  have h2 : passPath a b t 2 = smoothTransition (3 * t) * smoothTransition (3 - 3 * t) / 2 := rfl
  rw [h1, h2]
  rcases le_or_gt (3 * t - 1) 0 with h | h
  · left
    rw [smoothTransition.zero_of_nonpos h, mul_zero, add_zero]
    linarith
  · rcases le_or_gt 1 (3 * t - 1) with h' | h'
    · left
      rw [smoothTransition.one_of_one_le h', mul_one, add_sub_cancel]
      linarith
    · right
      rw [smoothTransition.one_of_one_le (by linarith),
        smoothTransition.one_of_one_le (by linarith)]
      norm_num

/-- The ends of the tangle over a face keep a distance from other places. -/
theorem lt_abs_of_mem_rowPlaces {n : ℕ} {w : Fin 3 → List Bool} {Q : List (ℝ × Bool)} {x : ℝ}
    (h : ∀ q ∈ Q, 1 ≤ |q.1 - x|) (h' : ∀ k, 1 ≤ |portPlace k - x|) {p : ℝ × Bool}
    (hp : p ∈ rowPlaces n w Q) : 3 / 4 < |p.1 - (3 - x)| := by
  have key : ∀ {N : ℕ} {a : ℝ} (j : Fin N), 1 ≤ |a - x| →
      3 / 4 < |3 - (a + strandPos N j / 4) - (3 - x)| := fun {N a} j h1 => by
    have h2 := abs_lt.1 (abs_strandPos_lt j)
    rcases le_abs.1 h1 with h3 | h3
    · exact lt_abs.2 (Or.inr (by linarith))
    · exact lt_abs.2 (Or.inl (by linarith))
  rcases mem_rowPlaces.1 hp with ⟨k, j, rfl⟩ | ⟨a, ha, j, rfl⟩
  exacts [key j (h' k), key j (h a ha)]

/-- Framed points moved by a vector that depends on the distance from the bottom and by a constant
vector. -/
theorem shiftPair_tangentPairMap_levelShift (v : Space) (g : ℝ → Space)
    (x : TangentPair (𝓡 3) Space) :
    shiftPair v (tangentPairMap (J' := 𝓡 3) (levelShift g) x) =
      tangentPairMap (J' := 𝓡 3) (levelShift fun z => g z + v) x := by
  have h : (levelShift fun z => g z + v) = fun p => levelShift g p + v :=
    funext fun p => (add_assoc _ _ _).symm
  have h1 : ∀ u : Space, fderiv ℝ (levelShift g) x.1 u =
      fderiv ℝ (levelShift fun z => g z + v) x.1 u := fun u => by
    rw [h, fderiv_add_const]
  exact tangentPair_ext (add_assoc _ _ _) (by rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv]; exact h1 _)
    (by rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv]; exact h1 _)

/-- **A vertex passes in front of some of the other strands over a face**: those between the places
`x₀` and `x₁`, which are the entries of `B`. -/
theorem exists_isFanBraid_pass {n : ℕ} {w : Fin 3 → List Bool} {Q P P' : List (ℝ × Bool)}
    (hQ : IsVertexRow Q) {x₀ x₁ : ℝ} (h01 : x₁ < x₀) (hx₀ : x₀ ≤ 2)
    (h0 : ∀ q ∈ Q, 1 ≤ |q.1 - x₀|) (h1 : ∀ q ∈ Q, 1 ≤ |q.1 - x₁|)
    (h0' : ∀ k, 1 ≤ |portPlace k - x₀|) (h1' : ∀ k, 1 ≤ |portPlace k - x₁|) {s : Bool}
    (hP : ∀ p, p ∈ P ↔ p = (x₀, s) ∨ p ∈ Q) (hP' : ∀ p, p ∈ P' ↔ p = (x₁, s) ∨ p ∈ Q)
    {L B R : List (ℝ × Bool)} (hLBR : rowPlaces n w Q = L ++ B ++ R)
    (hL : ∀ p ∈ L, p.1 < 3 - x₀) (hB : ∀ p ∈ B, 3 - x₀ < p.1 ∧ p.1 < 3 - x₁)
    (hR : ∀ p ∈ R, 3 - x₁ < p.1) :
    ∃ (a c : ℕ) (X : FramedTangleB a c),
      IsFanBraid n w Q P P' (fun _ : Unit => s) (fun _ => passPath x₀ x₁) X ∧
      FT.IsMember ((FT.of (L.map Prod.snd) ◁ FT.braid true (List.replicate n s) (B.map Prod.snd)) ▷
        FT.of (R.map Prod.snd)) X := by
  have hm : ∀ p ∈ L ++ B ++ R, 3 / 4 < |p.1 - (3 - x₀)| ∧ 3 / 4 < |p.1 - (3 - x₁)| := fun p hp =>
    ⟨lt_abs_of_mem_rowPlaces h0 h0' (hLBR ▸ hp), lt_abs_of_mem_rowPlaces h1 h1' (hLBR ▸ hp)⟩
  have hpos : ∀ p ∈ L ++ B ++ R, 0 < p.1 := fun p hp => by
    have key : ∀ {N : ℕ} {a : ℝ} (j : Fin N), a ≤ 2 → 0 < 3 - (a + strandPos N j / 4) :=
      fun j h => by linarith [(abs_lt.1 (abs_strandPos_lt j)).2]
    rcases mem_rowPlaces.1 (hLBR ▸ hp) with ⟨k, j, rfl⟩ | ⟨a, ha, j, rfl⟩
    · have : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
      exact key j (by rw [portPlace]; linarith)
    · exact key j ((hQ.le a ha).trans (by norm_num))
  obtain ⟨hLB, hRs, -⟩ := List.pairwise_append.1 (hLBR ▸ pairwise_rowPlaces hQ)
  obtain ⟨hLs, hBs, -⟩ := List.pairwise_append.1 hLB
  have hL' : ∀ p ∈ L, p.1 < 3 - x₀ - 3 / 4 := fun p hp => by
    have h := (hm p (by simp [hp])).1
    rw [abs_of_neg (sub_neg.2 (hL p hp))] at h
    linarith
  have hB' : ∀ p ∈ B, 3 - x₀ + 3 / 4 < p.1 ∧ p.1 < 3 - x₁ - 3 / 4 := fun p hp => by
    obtain ⟨h, h'⟩ := hm p (by simp [hp])
    rw [abs_of_pos (sub_pos.2 (hB p hp).1)] at h
    rw [abs_of_neg (sub_neg.2 (hB p hp).2)] at h'
    constructor <;> linarith
  have hR' : ∀ p ∈ R, 3 - x₁ + 3 / 4 < p.1 := fun p hp => by
    have h := (hm p (by simp [hp])).2
    rw [abs_of_pos (sub_pos.2 (hR p hp))] at h
    linarith
  obtain ⟨u, hu, hu0, hu1⟩ : ∃ u : ℝ → ℝ, ContDiff ℝ ∞ u ∧ (∀ z ≤ 1 / 4, u z = 0) ∧
      ∀ z, 3 / 4 ≤ z → u z = 1 :=
    ⟨fun z => smoothTransition (2 * z - 1 / 2), smoothTransition.contDiff.comp (by fun_prop),
      fun z hz => smoothTransition.zero_of_nonpos (by linarith),
      fun z hz => smoothTransition.one_of_one_le (by linarith)⟩
  obtain ⟨X, hX⟩ : ∃ X, X = 3 - x₀ - 1 / 2 := ⟨_, rfl⟩
  obtain ⟨_, _, T, hTw, hTh, hT, hTm, hTp⟩ := exists_fan_pass n s
    (B := B.map fun p => (p.1 - X, p.2)) (x₀ := 3 - x₀ - X) (x₁ := 3 - x₁ - X)
    (W := 3 - x₁ - X + 1 / 2) (List.pairwise_map.2 (hBs.imp fun h => sub_lt_sub_right h X))
    (by linarith) (by linarith) (by linarith) (fun p hp => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hp
      have := hB' b hb
      constructor <;> dsimp only <;> linarith) hu hu0 hu1
  rw [List.map_map] at hTm
  obtain ⟨W, hW, hRW⟩ : ∃ W, X + T.width < W ∧ ∀ p ∈ R, p.1 < W := by
    obtain ⟨m, hm⟩ := (insert (X + T.width) (R.map Prod.fst).toFinset).bddAbove
    refine ⟨m + 1, (hm (by simp)).trans_lt (lt_add_one m), fun p hp =>
      (hm (Finset.mem_coe.2 (Finset.mem_insert_of_mem ?_))).trans_lt (lt_add_one m)⟩
    exact List.mem_toFinset.2 (List.mem_map_of_mem hp)
  obtain ⟨a, c, M, -, hMh, hM, hMm, hMp⟩ := exists_beside hT (K := FT.braid true _ (B.map Prod.snd))
    hTm hLs hRs (X := X) (W := W) (by linarith)
    (fun p hp => ⟨hpos p (by simp [hp]), by linarith [hL' p hp]⟩) hW
    (fun p hp => ⟨by linarith [hR' p hp], hRW p hp⟩)
  refine ⟨a, c, M, ?_, hMm⟩
  exact
    { contDiff := fun _ => contDiff_passPath _ _
      apply_zero := fun _ _ => rfl
      bounded := by
        refine ⟨|x₀| + |x₁ - x₀| + 1, fun _ t => ⟨?_, ?_⟩⟩
        · show |x₀ + (x₁ - x₀) * smoothTransition (3 * t - 1)| ≤ _
          have h2 := abs_add_le x₀ ((x₁ - x₀) * smoothTransition (3 * t - 1))
          rw [abs_mul, abs_of_nonneg (smoothTransition.nonneg _)] at h2
          have h3 := mul_le_of_le_one_right (abs_nonneg (x₁ - x₀))
            (smoothTransition.le_one (3 * t - 1))
          linarith
        · show |smoothTransition (3 * t) * smoothTransition (3 - 3 * t) / 2| ≤ _
          have h2 := mul_le_one₀ (smoothTransition.le_one (3 * t))
            (smoothTransition.nonneg (3 - 3 * t)) (smoothTransition.le_one (3 - 3 * t))
          have h3 := mul_nonneg (smoothTransition.nonneg (3 * t))
            (smoothTransition.nonneg (3 - 3 * t))
          rw [abs_of_nonneg (by linarith)]
          linarith [abs_nonneg x₀, abs_nonneg (x₁ - x₀)]
      apart := fun i j hij => absurd (Subsingleton.elim i j) hij
      rest := fun b hb _ t => lt_abs_sub_passPath (h0 b hb) (h1 b hb) t
      port := fun k _ t => lt_abs_sub_passPath (h0' k) (h1' k) t
      left := fun _ => by rw [passPath_zero]; rfl
      right := fun _ => by rw [passPath_one]; rfl
      mem_left := fun p => by
        rw [hP, passPath_zero, or_comm]
        exact or_congr_right ⟨fun h => ⟨(), h⟩, fun ⟨_, h⟩ => h⟩
      mem_right := fun p => by
        rw [hP', passPath_one, or_comm]
        exact or_congr_right ⟨fun h => ⟨(), h⟩, fun ⟨_, h⟩ => h⟩
      height := hMh.trans hTh
      plain := hM
      picture := by
        refine ⟨u, hu, hu0, hu1, ?_⟩
        have e1 : (fun a : ℝ × Bool => (a.1 + X, a.2)) ∘ (fun p => (p.1 - X, p.2)) = id :=
          funext fun p => Prod.ext (sub_add_cancel _ _) rfl
        have e2 : (fun z => (passPath (-(3 - x₀ - X)) (-(3 - x₁ - X)) ∘ u) z + boxCoord (X, 0, 0)) =
            fun z => passPath x₀ x₁ (u z) - !₂[0, 3, 0] := funext fun z => by
          rw [boxCoord_apply, Function.comp_apply, passPath, passPath]
          ext i
          fin_cases i <;> simp
          ring
        rw [hMp, hTh, hTp, image_union, shiftPair_image_vertPicture, List.map_map, e1, List.map_id,
          image_image, hLBR, vertPicture_append, vertPicture_append, iUnion_const]
        simp only [shiftPair_tangentPairMap_levelShift, e2]
        rw [← union_assoc, union_right_comm] }

end FurtherTheorems.SLnInjective
