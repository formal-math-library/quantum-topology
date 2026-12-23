/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.CapRow
import Canon.Lemmas.FurtherTheorems.SLnInjective.FaceFork
import Canon.Lemmas.FurtherTheorems.SLnInjective.ForkArcs
import Canon.Lemmas.FurtherTheorems.SLnInjective.ForkTangle

/-!
# The picture of a fork over a face

A vertex beside the port of a side has its first two legs joined with two neighbouring strands
through the port.  Over the face this is a tangle in which two arcs leave the vertex, turn and go
through the port, and the other legs of the vertex leave it straight on.

## Main definition

* `FurtherTheorems.SLnInjective.faceArc`: such an arc in the coordinates of the face.

## Main results

* `FurtherTheorems.SLnInjective.exists_isOver_fork`: the tangle with its picture near the port.
-/

open scoped ContDiff Manifold
open Set Skein Skein.WebPicture CategoryTheory MonoidalCategory TangleB TangleB.Curve

noncomputable section

namespace FurtherTheorems.SLnInjective

section Arcs

/-- The arc `i` of a fork in the coordinates of a face, where the distance `1` from the wall is the
distance `1/16` from the edge and the place `0` is at `p`. -/
def faceArc (p a b : ℝ) (i : Fin 2) (t : ℝ) : Space :=
  !₂[forkDist i t / 16, p + forkPlace a b i t / 4, 0]

variable {p a b x d : ℝ} {i : Fin 2}

/-- The arcs of a fork are arches. -/
theorem faceArc_eq (hx : 3 - x = p + a / 4) (hd : d = (a - b) / 4) (t : ℝ) : faceArc p a b i t =
    boxCoord (bendArc x d false (forkTime i t)) + boxCoord (0, 0, 1 + (i : ℕ)) +
      !₂[1 / 8, 3, 0] := by
  rw [boxCoord_bendArc, faceArc, forkDist, forkPlace, boxCoord_apply]
  ext j
  fin_cases j
  · simp
    ring
  · simp
    linear_combination -hx + hd * smoothStep (forkTime i t)
  · simp

/-- The velocity of the arcs. -/
theorem deriv_faceArc (hx : 3 - x = p + a / 4) (hd : d = (a - b) / 4) (t : ℝ) :
    deriv (faceArc p a b i) t =
      (-1 / 16 : ℝ) • boxCoord (deriv (bendArc x d false) (forkTime i t)) := by
  rw [funext (faceArc_eq hx hd)]
  refine HasDerivAt.deriv ((HasDerivAt.add_const _ ?_).add_const _)
  exact boxCoord.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    (((bendArc_contDiff x d false).differentiable (by simp) _).hasDerivAt.scomp t
      (hasDerivAt_forkTime i t)) |>.congr_deriv (map_smul _ _ _)

/-- The arcs leave the vertex straight on. -/
theorem faceArc_of_le (p a b : ℝ) (i : Fin 2) {t : ℝ} (ht : t ≤ 3) :
    faceArc p a b i t = !₂[t / 16, p + b / 4, 0] ∧
      deriv (faceArc p a b i) t = (1 / 16 : ℝ) • !₂[1, 0, 0] := by
  obtain ⟨h1, h2⟩ := forkDist_forkPlace_of_le i a b (t := t) (by linarith)
  have h3 : 2 / 3 < forkTime i t := by
    have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    rw [forkTime]
    linarith
  refine ⟨by rw [faceArc, h1, h2], ?_⟩
  rw [deriv_faceArc (sub_sub_cancel _ _) rfl, deriv_bendArc_of_gt _ _ _ h3, boxCoord_apply]
  ext j
  fin_cases j <;> norm_num

/-- The arcs arrive straight at the port. -/
theorem faceArc_of_ge (p a b : ℝ) (i : Fin 2) {t : ℝ} (ht : forkEnd i - 3 ≤ t) :
    faceArc p a b i t = !₂[(forkEnd i - t) / 16, p + a / 4, 0] ∧
      deriv (faceArc p a b i) t = (-1 / 16 : ℝ) • !₂[1, 0, 0] := by
  obtain ⟨h1, h2⟩ := forkDist_forkPlace_of_ge i a b ht
  have h3 : forkTime i t < 1 / 3 := by
    have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    rw [forkEnd] at ht
    rw [forkTime]
    linarith
  refine ⟨by rw [faceArc, h1, h2], ?_⟩
  rw [deriv_faceArc (sub_sub_cancel _ _) rfl, deriv_bendArc_of_lt _ _ _ h3, boxCoord_apply]
  ext j
  fin_cases j <;> simp

/-- **The caps of a fork** in the coordinates of a face. -/
theorem shiftPair_mem_faceArc_iff (hx : 3 - x = p + a / 4) (hd : d = (a - b) / 4) {s : Bool}
    {y : TangentPair (𝓡 3) Space} (hy : 0 ≤ y.1 0) : y ∈ longCap x d s (1 + (i : ℕ)) ↔
      ∃ t ∈ Icc 0 (forkEnd i), shiftPair !₂[1 / 8, 3, 0] y ∈
        upRay (faceArc p a b i t) (dirSign s • deriv (faceArc p a b i) t) := by
  have h0 : dirSign (!s) = -dirSign s := by cases s <;> simp [dirSign]
  have h2 : ∀ t, shiftPair !₂[1 / 8, 3, 0] y ∈
      upRay (faceArc p a b i t) (dirSign s • deriv (faceArc p a b i) t) ↔
      y ∈ upRay (boxCoord (bendArc x d false (forkTime i t)) + boxCoord (0, 0, 1 + ((i : ℕ) : ℝ)))
        (dirSign (!s) • boxCoord (deriv (bendArc x d false) (forkTime i t))) := fun t => by
    rw [faceArc_eq hx hd, ← shiftPair_image_upRay, (bijective_shiftPair _).1.mem_set_image,
      deriv_faceArc hx hd, ← upRay_smul _ (dirSign (!s) • _) (show (0 : ℝ) < 1 / 16 by norm_num),
      h0, neg_smul, smul_comm (dirSign s), neg_div, neg_smul, smul_neg]
  simp only [longCap, mem_iUnion, exists_prop, h2]
  constructor
  · rintro ⟨t, ht, h⟩
    have h3 : forkTime i (34 + 16 * (i : ℕ) - 16 * t) = t := by
      rw [forkTime]
      ring
    refine ⟨34 + 16 * (i : ℕ) - 16 * t, ⟨?_, ?_⟩, by rwa [h3]⟩
    · linarith [ht.2]
    · rw [forkEnd]
      linarith [ht.1]
  · rintro ⟨t, ht, h⟩
    have h3 : y.1 0 = smoothHump (forkTime i t) + (1 + (i : ℕ)) := by
      rw [fst_of_mem_upRay h]
      rfl
    have h4 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    refine ⟨forkTime i t, ⟨?_, ?_⟩, h⟩
    · by_contra! h5
      rw [smoothHump_of_le (by linarith)] at h3
      linarith
    · by_contra! h5
      rw [smoothHump_of_ge (by linarith)] at h3
      linarith

end Arcs

/-- The place of a strand, counted from the last one. -/
theorem strandPos_eq_of_add {N d : ℕ} {l : Fin N} (h : l + d + 1 = N) :
    strandPos N l = (N - 1 - 2 * d) / N := by
  have h' : ((l : ℕ) : ℝ) + d + 1 = N := by exact_mod_cast h
  rw [strandPos]
  congr 1
  linarith

/-- The entries before and after two neighbours in a sorted list. -/
theorem mem_iff_of_pairwise {A B : List (ℝ × Bool)} {p q r : ℝ × Bool}
    (h : (A ++ [p, q] ++ B).Pairwise fun p q => p.1 < q.1) :
    (r ∈ A ↔ r ∈ A ++ [p, q] ++ B ∧ r.1 < p.1) ∧ (r ∈ B ↔ r ∈ A ++ [p, q] ++ B ∧ q.1 < r.1) := by
  simp only [List.pairwise_append, List.pairwise_cons, List.mem_append, List.mem_cons, or_imp,
    forall_and, List.not_mem_nil, or_false, forall_eq] at h
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  obtain ⟨⟨-, ⟨hpq, -⟩, hAp, hAq⟩, -, -, hpB, hqB⟩ := h
  constructor
  · refine ⟨fun hr => ⟨.inl (.inl hr), hAp r hr⟩, ?_⟩
    rintro ⟨(hr | rfl | rfl) | hr, h⟩
    exacts [hr, absurd h (lt_irrefl _), absurd h hpq.not_gt, absurd h (hpB r hr).not_gt]
  · refine ⟨fun hr => ⟨.inr hr, hqB r hr⟩, ?_⟩
    rintro ⟨(hr | rfl | rfl) | hr, h⟩
    exacts [absurd h (hAq r hr).not_gt, absurd h hpq.not_gt, absurd h (lt_irrefl _), hr]

/-- Two neighbouring ends at a port. -/
theorem exists_endPlaces_eq {N : ℕ} {a : ℝ} {g : Fin N → Bool} {u v : List Bool} {x : Bool}
    (h : (endPlaces N a g).map Prod.snd = u ++ [x, x] ++ v) :
    ∃ (A B : List (ℝ × Bool)) (hj : v.length + 2 ≤ N), endPlaces N a g =
      A ++ [(3 - (a + strandPos N ⟨v.length + 1, by omega⟩ / 4), x),
        (3 - (a + strandPos N ⟨v.length, by omega⟩ / 4), x)] ++ B ∧
      A.map Prod.snd = u ∧ B.map Prod.snd = v ∧
      ∀ (i : Fin 2) (l : Fin N), (l : ℕ) = v.length + i → g l = !x := by
  obtain ⟨M, B, hMB, hM, rfl⟩ := List.map_eq_append_iff.1 h
  obtain ⟨A, X, rfl, rfl, hX⟩ := List.map_eq_append_iff.1 hM
  obtain ⟨⟨p, s₁⟩, Y, rfl, rfl, hY⟩ := List.map_eq_cons_iff.1 hX
  obtain ⟨⟨q, s₂⟩, Z, rfl, hs₂, hZ⟩ := List.map_eq_cons_iff.1 hY
  obtain rfl := List.map_eq_nil_iff.1 hZ
  have hN : A.length + 2 + B.length = N := by
    have h1 := congrArg List.length hMB
    simp [endPlaces] at h1
    omega
  have e1 := getElem?_endPlaces (x := a) (g := g) (i := A.length) (j := B.length + 1) (by omega)
  have e2 := getElem?_endPlaces (x := a) (g := g) (i := A.length + 1) (j := B.length) (by omega)
  rw [hMB] at e1 e2
  obtain ⟨e3, e5⟩ := Prod.ext_iff.1
    (Option.some.inj ((by simp : _ = some (p, s₁)).symm.trans e1))
  obtain ⟨e4, e6⟩ := Prod.ext_iff.1
    (Option.some.inj ((by simp : _ = some (q, s₂)).symm.trans e2))
  refine ⟨A, B, by rw [List.length_map]; omega, ?_, rfl, rfl, fun i l hl => ?_⟩
  · rw [hMB, show p = _ from e3, show q = _ from e4, show s₂ = _ from hs₂]
    simp only [List.length_map]
  · rw [List.length_map] at hl
    fin_cases i
    · rw [show l = ⟨B.length, by omega⟩ from Fin.ext hl]
      exact (Bool.not_not _).symm.trans (congrArg not (e6.symm.trans hs₂))
    · rw [show l = ⟨B.length + 1, by omega⟩ from Fin.ext hl]
      exact (Bool.not_not _).symm.trans (congrArg not e5.symm)

/-- The tangle next to a side, between other strands. -/
theorem put_sideFork (x : Bool) (i : ℕ) {a b l r l' f s t m : List Bool} (hl : l' = l ++ a)
    (hf : f = List.replicate i (!x)) {h₀ : s = l' ++ [x, x] ++ (b ++ ([!x, !x] ++ f)) ++ r}
    {h₁ : m = l' ++ [x, x] ++ ([!x, !x] ++ f ++ b) ++ r}
    {h₁' : m = l' ++ [x, x, !x, !x] ++ (f ++ b ++ r)} {h₂ : t = l' ++ [] ++ (f ++ b ++ r)}
    {h₃ : s = l ++ (a ++ [x, x] ++ b ++ List.replicate (i + 2) (!x)) ++ r}
    {h₄ : t = l ++ (a ++ (List.replicate i (!x) ++ b)) ++ r} :
    put (sideFork x i a b) l r h₃ h₄ = put (back ([!x, !x] ++ f) b) (l' ++ [x, x]) r h₀ h₁ ≫
      put (twoCaps x) l' (f ++ b ++ r) h₁' h₂ := by
  subst hl hf h₁
  rw [sideFork, put_comp', put_put, put_put]
  exact comp_eq_comp _ _ _ _ (by simp [List.replicate_succ])
    (heq_put_put _ _ _ _ _ (by simp) rfl) (heq_put_put _ _ _ _ _ rfl (by simp))

/-- **The picture of a fork over a face.**  There is a tangle over the vertices `Q` and one more
vertex beside the port of the side `k`, in which the strands `b.length` and `b.length + 1` through
this port are joined with legs of this vertex.  Away from the edge and near the port it consists of
the two arcs and the other legs, for points that are not on one of the other strands. -/
theorem exists_isOver_fork {n : ℕ} {w : Fin 3 → List Bool} {k : Fin 3} {Q L R : List (ℝ × Bool)}
    {a b : List Bool} {x : Bool} {i : ℕ} (hi : i + 2 = n) (hQ : IsVertexRow Q)
    (hQ5 : ∀ p ∈ Q, p.1 ≤ -5) (hrow : rowPlaces n w Q =
      L ++ endPlaces (w k).length (portPlace k) (w k).get ++ R)
    (hD : (endPlaces (w k).length (portPlace k) (w k).get).map Prod.snd = a ++ [x, x] ++ b)
    (hR : ∀ p ∈ R, 4 - portPlace k < p.1) {u : List Bool} (hc : L.map Prod.snd ++
      (a ++ (List.replicate i (!x) ++ b)) ++ R.map Prod.snd = u) (g : FT.of u ⟶ FT.of []) :
    ∃ (hj : b.length + 2 ≤ (w k).length) (m c : ℕ) (T : FramedTangleB m c), IsPlain T ∧
      FT.IsMember (((FT.of (L.map Prod.snd) ◁ sideFork x i a b) ▷ FT.of (R.map Prod.snd)) ≫
        eqToHom (congrArg FT.of hc) ≫ g) T ∧ IsOver n w ((portPlace k - 1, !x) :: Q) T ∧
      (∀ (i : Fin 2) (l : Fin (w k).length), (l : ℕ) = b.length + i → (w k).get l = !x) ∧
      ∀ y : TangentPair (𝓡 3) Space, 1 / 8 ≤ y.1 0 → y.1 0 < 3 → portPlace k - 5 / 4 < y.1 1 →
        y.1 1 < portPlace k + 3 / 8 →
        -- the point is not on another strand
        (∀ l : Fin (w k).length, b.length + 2 ≤ (l : ℕ) → y.1 1 < strandPlace k (w k).length l) →
        (∀ l : Fin (w k).length, (l : ℕ) < b.length → y.1 0 ≤ 9 / 8 →
          y.1 1 = strandPlace k (w k).length l → 0 < y.1 2) → y.1 2 ≠ -1 / 2 →
        (y ∈ facePicture n w ((portPlace k - 1, !x) :: Q) T ↔
          (∃ i : Fin 2, ∃ t ∈ Icc 0 (forkEnd i), y ∈ upRay (faceArc (portPlace k - 1)
            (4 * (strandPlace k (w k).length ⟨b.length + i, by omega⟩ - portPlace k + 1))
            ((n - 1 - 2 * (i : ℕ)) / n) i t) (dirSign x • deriv (faceArc (portPlace k - 1)
            (4 * (strandPlace k (w k).length ⟨b.length + i, by omega⟩ - portPlace k + 1))
            ((n - 1 - 2 * (i : ℕ)) / n) i) t)) ∨
          ∃ l : Fin n, (l : ℕ) + 2 < n ∧ y ∈ upRay !₂[y.1 0, portPlace k - 1 + strandPos n l / 4, 0]
            (dirSign x • !₂[1, 0, 0])) := by
  subst hi
  have hpk : -2 ≤ portPlace k ∧ portPlace k ≤ 2 := by
    have h1 : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
    have h2 : ((k : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ k.2
    rw [portPlace]
    constructor <;> linarith
  have hQ4 : ∀ p ∈ Q, p.1 ≤ -4 := fun p hp => (hQ5 p hp).trans (by norm_num)
  -- the strands through the port and the legs of the vertex
  obtain ⟨A, B, hj, hAB, rfl, rfl, hwk⟩ := exists_endPlaces_eq hD
  obtain ⟨E, F, hj', hEF, hE, hF, -⟩ := exists_endPlaces_eq (N := i + 2) (a := portPlace k - 1)
    (g := fun _ => x) (u := []) (v := List.replicate i (!x)) (x := !x) (by
      rw [endPlaces, List.map_reverse, List.map_ofFn]
      show (List.ofFn fun _ => !x).reverse = _
      rw [List.ofFn_const, List.reverse_replicate]
      rfl)
  obtain rfl := List.map_eq_nil_iff.1 hE
  rw [List.nil_append] at hEF
  have hDp : ∀ p ∈ endPlaces (w k).length (portPlace k) (w k).get,
      |3 - portPlace k - p.1| < 1 / 4 := fun p hp => abs_lt_of_mem_endPlaces hp
  have hEp : ∀ p ∈ endPlaces (i + 2) (portPlace k - 1) fun _ => x,
      |3 - (portPlace k - 1) - p.1| < 1 / 4 := fun p hp => abs_lt_of_mem_endPlaces hp
  have hRp : ∀ p ∈ R, 19 / 4 - portPlace k ≤ p.1 := fun p hp => by
    have h1 := hR p hp
    rcases exists_eq_or_le_of_mem_rowPlaces (n := i + 2) (w := w) hQ4 k
      (hrow ▸ List.mem_append_right _ hp) with h | h
    · obtain ⟨l, rfl⟩ := h
      have h2 := abs_lt.1 (hDp _ (mem_endPlaces.2 ⟨l, rfl⟩))
      have h3 : 4 - portPlace k < 3 - (portPlace k + strandPos (w k).length l / 4) := h1
      dsimp only at h2
      linarith
    · rcases le_abs.1 h with h | h <;> linarith
  have hs := pairwise_rowPlaces (n := i + 2) (w := w) hQ
  have h0 : ∀ p ∈ rowPlaces (i + 2) w Q, 0 < p.1 := fun p hp => pos_of_mem_rowPlaces hQ4 hp
  have hDs := pairwise_endPlaces (N := (w k).length) (a := portPlace k) (g := (w k).get)
  have hEs := pairwise_endPlaces (N := i + 2) (a := portPlace k - 1) (g := fun _ => x)
  rw [hAB] at hrow hDp hDs
  rw [hEF] at hEp hEs
  rw [hrow] at hs h0
  obtain ⟨x₁, hx₁⟩ : ∃ x₁, x₁ = 3 - (portPlace k + strandPos (w k).length
    ⟨(B.map Prod.snd).length + 1, by omega⟩ / 4) := ⟨_, rfl⟩
  obtain ⟨x₂, hx₂⟩ : ∃ x₂, x₂ = 3 - (portPlace k + strandPos (w k).length
    ⟨(B.map Prod.snd).length, by omega⟩ / 4) := ⟨_, rfl⟩
  obtain ⟨y₁, hy₁⟩ : ∃ y₁, y₁ = 3 - (portPlace k - 1 + strandPos (i + 2)
    ⟨(List.replicate i (!x)).length + 1, by omega⟩ / 4) := ⟨_, rfl⟩
  obtain ⟨y₂, hy₂⟩ : ∃ y₂, y₂ = 3 - (portPlace k - 1 + strandPos (i + 2)
    ⟨(List.replicate i (!x)).length, by omega⟩ / 4) := ⟨_, rfl⟩
  rw [← hx₁, ← hx₂] at hAB hrow hDp hDs hs h0
  rw [← hy₁, ← hy₂] at hEF hEp hEs
  -- the sorted list
  obtain ⟨h1, hRs, hLR⟩ := List.pairwise_append.1 hs
  have h2 := (List.pairwise_append.1 h1).2.2
  have hrow' : (L ++ A ++ [(x₁, x), (x₂, x)] ++ B ++ ([(y₁, !x), (y₂, !x)] ++ F) ++ R).Pairwise
      fun p q => p.1 < q.1 := by
    refine List.pairwise_append.2 ⟨List.pairwise_append.2 ⟨by simpa using h1, hEs,
      fun p hp q hq => ?_⟩, hRs, fun p hp q hq => ?_⟩
    · have h3 := abs_lt.1 (hEp q hq)
      have h4 := abs_lt.1 (hDp (x₁, x) (by simp))
      have h5 : p ∈ L ∨ p ∈ A ++ [(x₁, x), (x₂, x)] ++ B := by simpa using hp
      dsimp only at h4
      rcases h5 with h5 | h5
      · have h6 := h2 p h5 (x₁, x) (by simp)
        dsimp only at h6
        linarith
      · linarith [abs_lt.1 (hDp p h5)]
    · rcases List.mem_append.1 hp with hp | hp
      · exact hLR p (by simpa using hp) q hq
      · linarith [abs_lt.1 (hEp p hp), hRp q hq]
  obtain ⟨m, c, T, C, hT, hTm, hTp, hC0, hC1⟩ := exists_forkTangle hrow' (c := 3 / 2)
    (fun p hp => h0 p (by
      simp only [List.mem_append, List.mem_cons] at hp ⊢
      tauto)) (by norm_num) (fun p hp o ho => by
        linarith [abs_lt.1 (hEp p hp), abs_lt.1 (hDp o (by simp [ho]))]) (fun o ho p hp => by
        linarith [hRp p hp, abs_lt.1 (hDp o (by simp [ho]))]) (k := B.map Prod.snd)
        (f := List.replicate i (!x)) (r := R.map Prod.snd) List.map_append rfl hF rfl
        (u₀ := L.map Prod.snd ++ (A.map Prod.snd ++ [x, x] ++ B.map Prod.snd ++
          List.replicate (i + 2) (!x)) ++ R.map Prod.snd) (by simp [List.replicate_succ]) rfl
        (by simp) (u₂ := L.map Prod.snd ++ (A.map Prod.snd ++ (List.replicate i (!x) ++
          B.map Prod.snd)) ++ R.map Prod.snd) (by simp) (eqToHom (congrArg FT.of hc) ≫ g)
  refine ⟨hj, m, c, T, hT, ?_, ?_, hwk, ?_⟩
  · have e := put_sideFork x i (a := A.map Prod.snd) (b := B.map Prod.snd) (l := L.map Prod.snd)
      (r := R.map Prod.snd) (f := List.replicate i (!x)) rfl rfl
      (h₀ := by simp [List.replicate_succ]) (h₁ := rfl) (h₁' := by simp) (h₂ := by simp)
      (h₃ := rfl) (h₄ := rfl)
    rw [← Category.assoc, ← e] at hTm
    have e' : (FT.of (L.map Prod.snd) ◁ sideFork x i (A.map Prod.snd) (B.map Prod.snd)) ▷
        FT.of (R.map Prod.snd) = put (sideFork x i (A.map Prod.snd) (B.map Prod.snd))
          (L.map Prod.snd) (R.map Prod.snd) rfl rfl := (eq_of_heq (heq_put ..)).symm
    rwa [e']
  · intro z hz
    have hmem : ∀ p, p ∈ rowPlaces (i + 2) w ((portPlace k - 1, !x) :: Q) ↔
        p ∈ L ++ (A ++ [(x₁, x), (x₂, x)] ++ B) ++ R ∨ p ∈ [(y₁, !x), (y₂, !x)] ++ F := fun p => by
      rw [← hrow, ← hEF, mem_rowPlaces, mem_rowPlaces, mem_endPlaces, or_assoc]
      simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left]
      rw [or_comm (a := ∃ j : Fin (i + 2), _)]
    rw [hTp z (by linarith), hC0 z (by linarith), mem_longCap_iff one_pos.le (by linarith),
      mem_longCap_iff two_pos.le (by linarith), mem_vertPicture_iff_isOnStrand,
      mem_vertPicture_iff_isOnStrand]
    by_cases h0 : 0 ≤ z.1 0
    · have h8 : (shiftPair !₂[1 / 8, 3, 0] z).1 0 = z.1 0 + 1 / 8 := rfl
      rw [mem_rowPicture_iff (by rw [h8]; linarith), h8, and_iff_right h0, and_iff_right h0,
        and_iff_right h0, and_iff_right ⟨h0, by linarith⟩, and_iff_right ⟨h0, by linarith⟩]
      simp only [shiftPair_mem_upRay_iff, hmem, add_sub_cancel]
      show _ ↔ ∃ p, _ ∧ IsOnStrand z p
      simp only [List.mem_append, List.mem_cons, or_and_right, exists_or, exists_eq_left,
        List.not_mem_nil, or_false]
      exact Iff.of_eq (by ac_rfl)
    · exact iff_of_false (by simp [h0]) fun h => h0 h.1
  · intro y hy0 hy3 hyl hyr hyA hyB hyh
    obtain ⟨z, rfl⟩ := (bijective_shiftPair !₂[1 / 8, 3, 0]).2 y
    have h8 : (shiftPair !₂[1 / 8, 3, 0] z).1 0 = z.1 0 + 1 / 8 := rfl
    have h9 : (shiftPair !₂[1 / 8, 3, 0] z).1 1 = z.1 1 + 3 := rfl
    have h10 : (shiftPair !₂[1 / 8, 3, 0] z).1 2 = z.1 2 := add_zero _
    rw [h8] at hy0 hy3 hyB
    rw [h9] at hyl hyr hyB
    simp only [h9] at hyA
    rw [h10] at hyB hyh
    have hz0 : 0 ≤ z.1 0 := by linarith
    have hon : ∀ {p : ℝ × Bool}, IsOnStrand z p → z.1 1 = -p.1 := fun h =>
      congrArg (fun p : Space => p 1) (fst_of_mem_upRay h)
    have h4 : shiftPair !₂[1 / 8, 3, 0] z ∈
        facePicture (i + 2) w ((portPlace k - 1, !x) :: Q) T ↔ z ∈ tanglePicture T := by
      refine (or_iff_right fun h => ?_).trans (bijective_shiftPair !₂[1 / 8, 3, 0]).1.mem_set_image
      have h5 : z.1 0 + 1 / 8 < 1 / 8 := h.2
      linarith
    have hlt : ∀ {l m : Fin (w k).length}, strandPlace k (w k).length l <
        strandPlace k (w k).length m → l < m := fun h =>
      (strictMono_strandPos _).lt_iff_lt.1 (by rw [strandPlace, strandPlace] at h; linarith)
    -- the strands that pass behind the legs are below the point
    have h5 : z ∉ C := fun h => by
      rcases hC1 z h with ⟨h5, o, ho, h6, h7⟩ | h5 | ⟨o, ho, h6⟩
      · obtain ⟨ho, h11⟩ := (mem_iff_of_pairwise hDs).2.1 ho
        rw [← hAB] at ho
        obtain ⟨l, rfl⟩ := mem_endPlaces.1 ho
        refine h7.not_gt (hyB l (hlt (m := ⟨(B.map Prod.snd).length, by omega⟩) ?_) (by linarith)
          ?_)
        · rw [strandPlace, strandPlace]
          dsimp only at h11
          linarith
        · rw [h6, strandPlace]
          ring
      · exact hyh h5
      · linarith [abs_lt.1 (hDp o (by simp [ho]))]
    -- the other strands are beside the point
    have h6 : z ∈ vertPicture 3 (L ++ A ++ F ++ R) ↔ ∃ p ∈ F, IsOnStrand z p := by
      rw [mem_vertPicture_iff_isOnStrand, and_iff_right ⟨hz0, by linarith⟩]
      refine ⟨?_, fun ⟨p, hp, h⟩ => ⟨p, by simp [hp], h⟩⟩
      rintro ⟨p, hp, h⟩
      have h7 := hon h
      rcases List.mem_append.1 hp with hp | hp
      rcases List.mem_append.1 hp with hp | hp
      · have h11 : p ∈ rowPlaces (i + 2) w Q ∧ p.1 < x₁ := by
          rw [hrow]
          have h12 : (L ++ A ++ [(x₁, x), (x₂, x)] ++ (B ++ R)).Pairwise fun p q => p.1 < q.1 := by
            simpa using hs
          simpa using (mem_iff_of_pairwise h12).1.1 hp
        obtain ⟨h11, h12⟩ := h11
        rcases exists_eq_or_le_of_mem_rowPlaces hQ4 k h11 with ⟨l, rfl⟩ | h13
        · dsimp only at h7 h12
          have h13 : (⟨(B.map Prod.snd).length + 1, by omega⟩ : Fin (w k).length) < l := hlt (by
            simp only [strandPlace, hx₁] at h12 ⊢
            linarith)
          have h14 := hyA l h13
          linarith
        · have h14 := abs_lt.1 (hDp (x₁, x) (by simp))
          dsimp only at h14
          rcases le_abs.1 h13 with h13 | h13 <;> linarith
      · exact ⟨p, hp, h⟩
      · linarith [hRp p hp]
    rw [h4, hTp z (by linarith), or_iff_right h5, h6, or_comm]
    refine or_congr ?_ ?_
    · have e₀ := shiftPair_mem_faceArc_iff (p := portPlace k - 1) (i := 0) (x := x₂) (d := y₁ - x₂)
        (s := x) (a := 4 * (strandPlace k (w k).length ⟨(B.map Prod.snd).length, by omega⟩ -
          portPlace k + 1)) (b := (((i + 2 : ℕ) : ℝ) - 1 - 2 * ((0 : ℕ) : ℝ)) / ((i + 2 : ℕ) : ℝ))
          (y := z)
        (by rw [hx₂, strandPlace]; ring) (by
          rw [hy₁, hx₂, strandPos_eq_of_add (d := 0) (by simp), strandPlace]
          ring) hz0
      have e₁ := shiftPair_mem_faceArc_iff (p := portPlace k - 1) (i := 1) (x := x₁) (d := y₂ - x₁)
        (s := x) (a := 4 * (strandPlace k (w k).length ⟨(B.map Prod.snd).length + 1, by omega⟩ -
          portPlace k + 1)) (b := (((i + 2 : ℕ) : ℝ) - 1 - 2 * ((1 : ℕ) : ℝ)) / ((i + 2 : ℕ) : ℝ))
          (y := z)
        (by rw [hx₁, strandPlace]; ring) (by
          rw [hy₂, hx₁, strandPos_eq_of_add (d := 1) (by simp), strandPlace]
          ring) hz0
      rw [Fin.exists_fin_two]
      refine or_congr ?_ ?_
      · simpa using e₀
      · simpa [one_add_one_eq_two] using e₁
    · have hleg : ∀ l : Fin (i + 2), shiftPair !₂[1 / 8, 3, 0] z ∈
          upRay !₂[(shiftPair !₂[1 / 8, 3, 0] z).1 0, portPlace k - 1 + strandPos (i + 2) l / 4, 0]
            (dirSign x • !₂[1, 0, 0]) ↔
          IsOnStrand z (3 - (portPlace k - 1 + strandPos (i + 2) l / 4), !x) := fun l => by
        rw [h8, IsOnStrand, Bool.not_not, ← shiftPair_mem_upRay_iff, sub_sub_cancel]
      simp only [hleg]
      have hF' : ∀ p, p ∈ F ↔ _ := fun p => (mem_iff_of_pairwise (A := []) (r := p) hEs).2
      constructor
      · rintro ⟨p, hp, h⟩
        obtain ⟨hp, h7⟩ := (hF' p).1 hp
        rw [List.nil_append, ← hEF] at hp
        obtain ⟨l, rfl⟩ := mem_endPlaces.1 hp
        refine ⟨l, ?_, h⟩
        have h11 : l < ⟨(List.replicate i (!x)).length, by omega⟩ :=
          (strictMono_strandPos _).lt_iff_lt.1 (by rw [hy₂] at h7; dsimp only at h7; linarith)
        simpa using Fin.lt_def.1 h11
      · rintro ⟨l, hl, h⟩
        refine ⟨_, (hF' _).2 ⟨?_, ?_⟩, h⟩
        · rw [List.nil_append, ← hEF]
          exact mem_endPlaces.2 ⟨l, rfl⟩
        · have h11 := strictMono_strandPos (i + 2) (a := l)
            (b := ⟨(List.replicate i (!x)).length, by omega⟩) (by simpa [Fin.lt_def] using hl)
          rw [hy₂]
          dsimp only
          linarith

end FurtherTheorems.SLnInjective
