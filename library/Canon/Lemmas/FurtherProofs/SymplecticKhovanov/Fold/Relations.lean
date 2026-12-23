import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Fold.ArcLinks
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Fold.ArcPass
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Fold.Braids

/-!
# Relations between small arcs and braids

Half twists of other points commute with a small arc, its own half twist moves the grading, and the
arc may pass a point on either side.

## Main results

* `SeidelSmith.IsArc.shift`, `SeidelSmith.IsArc.congr`, `SeidelSmith.IsArc.carries_one`
* `SeidelSmith.IsArc.carries_left`, `SeidelSmith.IsArc.carries_right`
* `SeidelSmith.IsArc.carries_turn`, `SeidelSmith.IsArc.carries_pass`
-/

open Set Function EmbeddedKahler SymplecticKhovanov Braid Filter Topology
open FurtherTheory.SymplecticKhovanov
open scoped ContDiff

namespace SeidelSmith

variable {n : ℕ} {A B : GradedSubmanifold n} {L M : GradedSubmanifold (n + 1)}
  {β : BraidGroup (2 * n)} {i : ℕ}

/-- A submanifold is carried along every loop of a braid. -/
theorem Carries.areJoined (hn : 1 ≤ n) (h : Carries β A B) {γ : ℝ → Fin (2 * n) → ℂ}
    (hγ : IsBraidLoop (symmetricPoints n) β γ) :
    AreJoined (fibreVolume n) (fun s => fibre n (γ s)) A.carrier A.grading B.carrier B.grading := by
  have ht := strictMono_symmetricPoints n
  obtain ⟨q, hq⟩ := exists_hasTrace_loop hγ.1 (isConfigurationOf_real ht)
  obtain ⟨p, hp, h⟩ := h.exists_hasBraid (isConfigurationOf_real ht)
  exact h.areJoined hn hγ.1.1 hq (hp.homotopic ht hγ hq).symm

theorem GradedSubmanifold.shift_zero (A : GradedSubmanifold n) : A.shift 0 = A := by
  cases A
  simp [GradedSubmanifold.shift]

/-- Integers may be added to the gradings. -/
theorem IsArc.shift (h : IsArc i A L) (m : ℤ) : IsArc i (A.shift m) (L.shift m) := by
  filter_upwards [h] with η h x y p hp
  obtain ⟨α, hα, b, hb, H⟩ := h hp
  refine ⟨α, hα, _, ⟨(hb.add_int m).1, fun Q hQ N hN ht hN' =>
    ((hb.add_int m).2 Q hQ N hN ht hN').trans ?_⟩, H.add_int m (fun _ _ => rfl) fun _ _ => rfl⟩
  simp only [GradedSubmanifold.shift]
  ring

/-- An isotopy of the submanifold with the arc gives another one. -/
theorem IsArc.congr (h : IsArc i A L) (H : Carries 1 L M) : IsArc i A M := by
  filter_upwards [h] with η h x y p hp
  obtain ⟨α, hα, b, hb, h⟩ := h hp
  have hT := strictMono_symmetricPoints (n + 1)
  have hy := hp 1
  rw [p.target] at hy
  simp only [Icc.coe_one, sub_self, zero_mul, zero_add, one_mul] at hy
  obtain ⟨q, hq, H⟩ := H.exists_hasBraid hy
  have h1 : q.Homotopic (.refl y) :=
    hq.homotopic hT (isBraidLoop_one hT (sum_symmetricPoints (n + 1))) fun _ => hy
  exact ⟨α, hα, b, hb, (h.trans (H.of_homotopic h1).linkedAlong).of_homotopic
    (Path.Homotopic.trans_refl p)⟩

/-- **A relation between arcs** comes from a motion of the other points around the pair and the
braid of the motion of all points. -/
theorem IsArc.carries_of_hasBraid (hn : 1 ≤ n) (hi : i ≤ 2 * n) {j : ℕ} (hj : j ≤ 2 * n)
    (h : IsArc i A L) (h' : IsArc j B M) {c : ℝ → Fin (2 * n) → ℂ} (hc : ContDiff ℝ ∞ c)
    (hci : ∀ s ∈ Icc (0 : ℝ) 1, Injective (c s) ∧ ∀ k, c s k ≠ 0)
    (h0 : c 0 = fun k => ((symmetricPoints n k - gap n i : ℝ) : ℂ)) {e : Equiv.Perm (Fin (2 * n))}
    (h1 : c 1 = (fun k => ((symmetricPoints n k - gap n j : ℝ) : ℂ)) ∘ e) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφ0 : φ 0 = 0) {m : ℤ} (hφ1 : φ 1 = m)
    (H : AreJoined (fibreVolume n) (fun s => fibre n (c s)) A.carrier A.grading B.carrier B.grading)
    {β : BraidGroup (2 * (n + 1))}
    (hβ : ∀ η ∈ Ioo (0 : ℝ) (1 / 2), ∀ {x y u : UnorderedConfigurationSpace (Fin (2 * (n + 1))) ℂ}
      {p : Path x u} {q : Path y u},
      HasTrace (slide (arcPoints n i η) (symmetricPoints (n + 1))) p →
      HasTrace (slide (arcPoints n j η) (symmetricPoints (n + 1))) q →
      ∃ w : Path x y, HasTrace (fun s => movingPair c (fun _ => 1) φ (s, η)) w ∧
        HasBraid (symmetricPoints (n + 1)) β ((p.symm.trans w).trans q)) :
    Carries β L (M.shift m) := by
  obtain ⟨η, hJ, hη⟩ := ((h.eventually_joinedAlong hn h' hc hci h0 h1 hφ hφ0 hφ1 H).and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))).exists
  have hT := strictMono_symmetricPoints (n + 1)
  have hi' := strictMono_arcPoints hi hη
  have hj' := strictMono_arcPoints hj hη
  obtain ⟨p, hp⟩ := exists_hasTrace_slide hi' hT (isConfigurationOf_real hi')
    (isConfigurationOf_real hT)
  obtain ⟨q, hq⟩ := exists_hasTrace_slide hj' hT (isConfigurationOf_real hj')
    (isConfigurationOf_real hT)
  obtain ⟨w, hw, hβ⟩ := hβ η hη hp hq
  exact hβ.carries (hJ hp hw hq)

/-- The way from the points of an arc to the symmetric points is determined by these. -/
theorem eq_of_hasTrace_slide {m : ℕ} {T t : Fin m → ℝ}
    {x y u : UnorderedConfigurationSpace (Fin m) ℂ} {p : Path x u} {q : Path y u}
    (hp : HasTrace (slide T t) p) (hq : HasTrace (slide T t) q) :
    ∃ h : x = y, q = p.cast h.symm rfl := by
  have h := hp 0
  have h' := hq 0
  rw [Path.source] at h h'
  obtain rfl := eq_of_isConfigurationOf h h'
  exact ⟨rfl, eq_of_hasTrace hq hp⟩

/-- **The half twist of an arc** moves the grading. -/
theorem IsArc.carries_turn (hn : 1 ≤ n) (hi : i ≤ 2 * n) (h : IsArc i A L) :
    Carries (BraidGroup.mk (2 * (n + 1)) (FreeGroup.mk [(⟨i, by omega⟩, true)])) L
      (L.shift (-1)) := by
  refine h.carries_of_hasBraid hn hi hi h
    (c := fun _ k => ((symmetricPoints n k - gap n i : ℝ) : ℂ)) contDiff_const
    (fun s _ => ⟨injective_sub_gap n i, fun k hk => sub_gap_ne_zero i k
      (Complex.ofReal_eq_zero.1 hk)⟩) rfl (e := .refl _) rfl (φ := fun s => -s) contDiff_neg
    neg_zero (by simp) ?_ fun η hη x y u p q hp hq => ?_
  · simp only [fibre_sub_gap hn]
    exact areJoined_self A.isExactPath A.isGrading
  · obtain ⟨rfl, rfl⟩ := eq_of_hasTrace_slide hp hq
    obtain ⟨e, he⟩ := exists_perm_turn_pair hi η
    have hT := strictMono_arcPoints hi hη
    obtain ⟨w, hw⟩ := exists_hasTrace_turn hT (i := ⟨i, by omega⟩) (j := ⟨i + 1, by omega⟩) rfl
      true (x := x) (by simpa [slide_zero] using hp 0)
    exact ⟨w, hasTrace_of_comp_perm e (he ▸ hw), hasBraid_conj_turn hT
      (strictMono_symmetricPoints (n + 1)) (sum_symmetricPoints (n + 1)) rfl hp hw⟩

/-- **Half twists on one side** of an arc. -/
theorem IsArc.carries_side (hn : 1 ≤ n) (hi : i ≤ 2 * n) (h : IsArc i A L) (h' : IsArc i B M)
    {j j' : ℕ} (hj : j + 1 < 2 * n) (hj' : j' + 1 < 2 * (n + 1))
    (hjj : j' = j ∧ j + 2 ≤ i ∨ j' = j + 2 ∧ i ≤ j) (b : Bool)
    (H : Carries (BraidGroup.mk (2 * n) (FreeGroup.mk [(⟨j, by omega⟩, b)])) A B) :
    Carries (BraidGroup.mk (2 * (n + 1)) (FreeGroup.mk [(⟨j', by omega⟩, b)])) L M := by
  have hs := strictMono_symmetricPoints n
  have hlt : (⟨j, by omega⟩ : Fin (2 * n)) < ⟨j + 1, hj⟩ := Nat.lt_succ_self j
  rw [← M.shift_zero]
  refine h.carries_of_hasBraid hn hi hi h' (c := fun s k =>
    turn (symmetricPoints n) ⟨j, by omega⟩ ⟨j + 1, hj⟩ b s k - gap n i) (contDiff_pi.2 fun k =>
      (contDiff_pi.1 contDiff_turn k).sub contDiff_const)
    (fun s hs' => ⟨fun k l hkl => injective_of_mem_crossingTuples (turn_mem hs rfl hs')
      (sub_left_inj.1 hkl), fun k h0 => ?_⟩) ?_ (e := Equiv.swap ⟨j, by omega⟩ ⟨j + 1, hj⟩) ?_
    (φ := fun _ => 0) contDiff_const rfl (by simp) ?_ fun η hη x y u p q hp hq => ?_
  · by_cases hk : k = ⟨j, by omega⟩ ∨ k = ⟨j + 1, hj⟩
    · have h1 := re_turn_mem (b := b) (s := s) (hs hlt) hk
      rw [sub_eq_zero.1 h0, Complex.ofReal_re] at h1
      rcases hjj with ⟨-, h2⟩ | ⟨-, h2⟩
      · linarith [symmetricPoints_sub_gap_le (n := n) (i := i) ⟨j + 1, hj⟩ h2, h1.2]
      · linarith [le_symmetricPoints_sub_gap (n := n) (i := i) ⟨j, by omega⟩ h2, h1.1]
    · obtain ⟨h1, h2⟩ := not_or.1 hk
      rw [turn_of_ne h1 h2] at h0
      exact sub_gap_ne_zero i k (by exact_mod_cast h0)
  · rw [turn_zero hlt.ne']
    funext k
    push_cast
    rfl
  · rw [turn_one hlt.ne']
    funext k
    simp
  · simp only [fibre_sub_const hn]
    exact H.areJoined hn (isBraidLoop_turn hs (sum_symmetricPoints n) rfl)
  · obtain ⟨rfl, rfl⟩ := eq_of_hasTrace_slide hp hq
    obtain ⟨e, he⟩ := exists_perm_turn_arcPoints hi hj hj' hjj b η
    have hT := strictMono_arcPoints hi hη
    obtain ⟨w, hw⟩ := exists_hasTrace_turn hT (i := ⟨j', by omega⟩) (j := ⟨j' + 1, hj'⟩) rfl b
      (x := x) (by simpa [slide_zero] using hp 0)
    exact ⟨w, hasTrace_of_comp_perm e (he ▸ hw), hasBraid_conj_turn hT
      (strictMono_symmetricPoints (n + 1)) (sum_symmetricPoints (n + 1)) rfl hp hw⟩

/-- **Half twists on the left** of the arc. -/
theorem IsArc.carries_left (hn : 1 ≤ n) (hi : i ≤ 2 * n) (h : IsArc i A L) (h' : IsArc i B M)
    (j : Fin (2 * n - 1)) (hj : j.val + 2 ≤ i) (b : Bool)
    (H : Carries (BraidGroup.mk (2 * n) (FreeGroup.mk [(j, b)])) A B) :
    Carries (BraidGroup.mk (2 * (n + 1)) (FreeGroup.mk [(⟨j.val, by omega⟩, b)])) L M :=
  h.carries_side hn hi h' (by omega) (by omega) (.inl ⟨rfl, hj⟩) b H

/-- **Half twists on the right** of the arc. -/
theorem IsArc.carries_right (hn : 1 ≤ n) (hi : i ≤ 2 * n) (h : IsArc i A L) (h' : IsArc i B M)
    (j : Fin (2 * n - 1)) (hj : i ≤ j.val) (b : Bool)
    (H : Carries (BraidGroup.mk (2 * n) (FreeGroup.mk [(j, b)])) A B) :
    Carries (BraidGroup.mk (2 * (n + 1)) (FreeGroup.mk [(⟨j.val + 2, by omega⟩, b)])) L M :=
  h.carries_side hn hi h' (by omega) (by omega) (.inr ⟨rfl, hj⟩) b H

/-- **An arc is unique** up to isotopy, and isotopies of `A` extend. -/
theorem IsArc.carries_one (hn : 1 ≤ n) (hi : i ≤ 2 * n) (h : IsArc i A L) (h' : IsArc i B M)
    (H : Carries 1 A B) : Carries 1 L M := by
  have hT := strictMono_symmetricPoints (n + 1)
  rw [← M.shift_zero]
  refine h.carries_of_hasBraid hn hi hi h'
    (c := fun _ k => ((symmetricPoints n k - gap n i : ℝ) : ℂ)) contDiff_const
    (fun s _ => ⟨injective_sub_gap n i, fun k hk => sub_gap_ne_zero i k
      (Complex.ofReal_eq_zero.1 hk)⟩) rfl (e := .refl _) rfl (φ := fun _ => 0) contDiff_const rfl
    (by simp) ?_ fun η hη x y u p q hp hq => ?_
  · simp only [fibre_sub_gap hn]
    exact H.areJoined hn (isBraidLoop_one (strictMono_symmetricPoints n) (sum_symmetricPoints n))
  · obtain ⟨rfl, rfl⟩ := eq_of_hasTrace_slide hp hq
    obtain ⟨e, he⟩ := exists_perm_turn_pair hi η
    refine ⟨.refl x, hasTrace_of_comp_perm e fun s => ?_, _, .refl u,
      isBraidLoop_one hT (sum_symmetricPoints (n + 1)), fun _ => by simpa [slide_one] using hp 1,
      ((Path.Homotopic.trans_refl p.symm).hcomp (.refl p)).trans (Path.Homotopic.symm_trans p)⟩
    have h1 := congrFun he 0
    rw [turn_zero (by simp)] at h1
    simp only [movingPair, pairVector, neg_zero] at h1 ⊢
    rw [h1]
    simpa [slide_zero] using hp 0

/-- **A small arc may pass a point on either side.** -/
theorem IsArc.carries_pass (hn : 1 ≤ n) (hi : i < 2 * n) (h : IsArc i A L) (h' : IsArc (i + 1) A M)
    (b : Bool) : Carries (BraidGroup.mk (2 * (n + 1))
      (FreeGroup.mk [(⟨i, by omega⟩, b), (⟨i + 1, by omega⟩, b)])) L M := by
  have H := h'.carries_of_hasBraid hn hi hi.le h (contDiff_passingPoints n i !b)
    (fun s hs => ⟨injective_passingPoints, passingPoints_ne_zero hi hs⟩) passingPoints_zero
    (e := .refl _) passingPoints_one (φ := fun _ => 0) contDiff_const rfl (m := 0) (by simp) ?_
    fun η hη x y u p q hp hq => exists_hasBraid_pass hi hη (!b) hp hq
  · have h1 := H.inv
    rw [← map_inv, FreeGroup.inv_mk, L.shift_zero] at h1
    simpa [FreeGroup.invRev] using h1
  · have h1 : ∀ s, fibre n (passingPoints n i (!b) s) =
        fibre n fun k => (symmetricPoints n k : ℂ) := fun s => by
      rw [← fibre_sub_const hn (fun k => (symmetricPoints n k : ℂ))
        ⟨(1 - s) * gap n (i + 1) + s * gap n i, -((if !b then 1 else -1) * (s * (1 - s)))⟩]
      congr 1
      funext k
      apply Complex.ext <;> simp [passingPoints]
    simp only [h1]
    exact areJoined_self A.isExactPath A.isGrading

end SeidelSmith
