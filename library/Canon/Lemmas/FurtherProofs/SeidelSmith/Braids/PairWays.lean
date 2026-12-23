import Canon.Lemmas.FurtherProofs.SeidelSmith.Braids.PairMotions
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.Ends
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.Transported

/-!
# The two ways of the second Markov move

The point `-1` meets zero from the left, after the braid has moved the left points, or from the
right, after it has passed zero.  Graded Lagrangian submanifolds are carried both ways, and with a
small pair around zero the same motions are paths of configurations.

## Main results

* `SeidelSmith.exists_small_ways`: graded Lagrangian submanifolds are carried both ways.
* `SeidelSmith.exists_hasTrace_insertPair`: the paths of configurations with a small pair.
-/

open Set Function EmbeddedKahler SymplecticKhovanov Braid FurtherProofs.SeidelSmith
open FurtherTheory.SymplecticKhovanov
open scoped ContDiff

namespace SeidelSmith

variable {n : ℕ} {b : Bool} {i : Fin n} {δ : ℝ → Fin n → ℂ} {β : BraidGroup n}

/-- The motion of the left points is a loop. -/
theorem isCentredLoop_putIn (hδ : Performs (fun k => (k.val : ℝ) - n) β δ) :
    IsCentredLoop (fun k => (symmetricPoints n k : ℂ)) fun s => putIn (symmetricPoints n) (δ s) :=
  (hδ.2.2.2.2 (2 * n) (by omega) _ (strictMono_symmetricPoints n) (sum_symmetricPoints n)
    (fun k => by simp [symmetricPoints]) (addTrivialStrands n) fun i => by
      simp only [addTrivialStrands, BraidGroup.lift_σ]
      rfl).1

/-- The left points stay on the left. -/
theorem putIn_ne_zero (hδ : Performs (fun k => (k.val : ℝ) - n) β δ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (k : Fin (2 * n)) : putIn (symmetricPoints n) (δ s) k ≠ 0 := by
  unfold putIn
  split_ifs with hk
  · obtain ⟨l, hl⟩ := (hδ.2.2.2.1 s hs).2.2 ⟨k.val, hk⟩
    intro h
    rw [h, Complex.zero_re] at hl
    have : (l.val : ℝ) + 1 ≤ n := by exact_mod_cast l.2
    linarith
  · intro h
    have h1 := one_le_sq_symmetricPoints k
    rw [Complex.ofReal_eq_zero.1 h] at h1
    norm_num at h1

theorem re_sub_one_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ((s - 1 : ℝ) : ℂ).re ∈ Ioo (-2 : ℝ) 1 := by
  rw [Complex.ofReal_re]
  constructor <;> linarith [hs.1, hs.2]

theorem re_one_sub_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (((1 - s) / 2 : ℝ) : ℂ).re ∈ Ioo (-2 : ℝ) 1 := by
  rw [Complex.ofReal_re]
  constructor <;> linarith [hs.1, hs.2]

theorem contDiff_withPoint_left : ContDiff ℝ ∞ fun s : ℝ => withPoint i ((s - 1 : ℝ) : ℂ) :=
  contDiff_withPoint (Complex.ofRealCLM.contDiff.comp
    (by fun_prop : ContDiff ℝ ∞ fun s : ℝ => s - 1))

theorem contDiff_withPoint_right :
    ContDiff ℝ ∞ fun s : ℝ => withPoint i (((1 - s) / 2 : ℝ) : ℂ) :=
  contDiff_withPoint (Complex.ofRealCLM.contDiff.comp
    (by fun_prop : ContDiff ℝ ∞ fun s : ℝ => (1 - s) / 2))

/-- **The two ways in the smaller fibre.** -/
theorem exists_small_ways (b : Bool) (hi : i.val + 1 = n)
    (hδ : Performs (fun k => (k.val : ℝ) - n) β⁻¹ δ) {L : Set (Slice n)} {a : Slice n → ℝ}
    (hL : IsExactPath (2 * n) (fun _ => fibre n fun k => (symmetricPoints n k : ℂ)) L fun _ => id)
    (ha : IsGrading (fibreVolume n) L a) :
    ∃ (A₁ A B₁ B : Set (Slice n)) (a₁ a' b₁ b' : Slice n → ℝ),
      AreJoined (fibreVolume n) (fun s => fibre n (putIn (symmetricPoints n) (δ s))) L a A₁ a₁ ∧
      AreJoined (fibreVolume n) (fun s => fibre n (withPoint i ((s - 1 : ℝ) : ℂ))) A₁ a₁ A a' ∧
      AreJoined (fibreVolume n) (fun s => fibre n (withPoint i (passage b s))) L a B₁ b₁ ∧
      AreJoined (fibreVolume n) (fun s => fibre n (withPoint i (((1 - s) / 2 : ℝ) : ℂ))) B₁ b₁
        B b' ∧
      ∀ y ∈ A ∩ B, tangent A y ⊓ tangent B y = ⊥ := by
  have hn : 1 ≤ n := by omega
  have hs : Injective fun k => (symmetricPoints n k : ℂ) :=
    Complex.ofReal_injective.comp (strictMono_symmetricPoints n).injective
  obtain ⟨q1, q2, q3, q4⟩ := isCentredLoop_putIn hδ
  replace q2 : putIn (symmetricPoints n) (δ 0) = fun k => (symmetricPoints n k : ℂ) := q2
  obtain ⟨A₁, a₁, hA₁⟩ := exists_areJoined hn q1 (fun r hr => (q4 r hr).1) (L := L) (a := a)
    (by simpa only [q2] using hL) ha
  have e1 : fibre n (putIn (symmetricPoints n) (δ 1)) =
      fibre n (withPoint i ((0 - 1 : ℝ) : ℂ)) := by
    have h : ((0 - 1 : ℝ) : ℂ) = -1 := by norm_num
    rw [h, withPoint_neg_one hi]
    exact fibre_eq_of_range_eq hs (q4 1 (right_mem_Icc.2 zero_le_one)).1 q3
  obtain ⟨A, a', hA⟩ := exists_areJoined hn (contDiff_withPoint_left (i := i))
    (fun r hr => injective_withPoint hi (re_sub_one_mem hr))
    (by simpa only [e1] using (areJoined_right hA₁).1) (areJoined_right hA₁).2
  obtain ⟨B₁, b₁, hB₁⟩ := exists_areJoined hn (contDiff_withPoint (i := i) (contDiff_passage b))
    (fun r hr => injective_withPoint hi (re_passage_mem hr)) (L := L) (a := a) (by
      have h : ((-1 : ℝ) : ℂ) = -1 := by norm_num
      simpa only [passage_zero, h, withPoint_neg_one hi] using hL) ha
  obtain ⟨B, b', hB, ht⟩ := exists_areJoined_transverse hn (contDiff_withPoint_right (i := i))
    (A := A) (fun r hr => injective_withPoint hi (re_one_sub_mem hr))
    (by
      have h : ((1 / 2 : ℝ) : ℂ) = (((1 - 0) / 2 : ℝ) : ℂ) := by norm_num
      simpa only [passage_one, h] using (areJoined_right hB₁).1) (areJoined_right hB₁).2 (by
      have h : ((1 - 1 : ℝ) : ℂ) = (((1 - 1) / 2 : ℝ) : ℂ) := by norm_num
      simpa only [h] using (areJoined_right hA).1)
  exact ⟨A₁, A, B₁, B, a₁, a', b₁, b', hA₁, hA, hB₁, hB, ht⟩

/-- **The two ways with a small pair**, as paths of configurations. -/
theorem exists_hasTrace_insertPair (b : Bool) (hi : i.val + 1 = n)
    (hδ : Performs (fun k => (k.val : ℝ) - n) β⁻¹ δ) {η : ℝ} (hη : η ∈ Ioo (0 : ℝ) (1 / 2))
    {x : UnorderedConfigurationSpace (Fin (2 * (n + 1))) ℂ}
    (hx : IsConfigurationOf (fun k => ((insertPair (symmetricPoints n) (-η) η k : ℝ) : ℂ)) x) :
    ∃ (y z : UnorderedConfigurationSpace (Fin (2 * (n + 1))) ℂ) (h q : Path x x) (r : Path x y)
      (p' : Path x z) (r' : Path z y),
      IsConfigurationOf (insertPair (withPoint i (-η : ℂ)) 0 (η : ℂ)) y ∧
      HasTrace (turn (insertPair (symmetricPoints n) (-η) η) ⟨n, by omega⟩ ⟨n + 1, by omega⟩ b) h ∧
      HasTrace (fun s => putIn (insertPair (symmetricPoints n) (-η) η) (δ s)) q ∧
      HasTrace (fun s => insertPair (withPoint i (-(1 - s) - s * η : ℝ))
        ((-(1 - s) * η : ℝ) : ℂ) η) r ∧
      HasTrace (fun s => insertPair (withPoint i (passage b s)) (-η : ℂ) η) p' ∧
      HasTrace (fun s => insertPair (withPoint i ((1 - s) / 2 + s * η : ℝ))
        (-η : ℂ) (((1 - s) * η : ℝ) : ℂ)) r' := by
  obtain ⟨h1, h2⟩ := hη
  have hη' : η ∈ Ioo (0 : ℝ) 1 := ⟨h1, by linarith⟩
  have hT := strictMono_insertPair (n := n) hη'
  have hT0 : ∑ k, insertPair (symmetricPoints n) (-η) η k = 0 :=
    sum_eq_zero_of_symmetric (insertPair_rev η)
  have hre : ∀ r : ℝ, (r : ℂ).re = r := Complex.ofReal_re
  have hη0 : ((-η : ℝ) : ℂ) = -(η : ℂ) := by push_cast; ring
  -- the turn of the pair and the motion of the other points
  have gh := (isBraidLoop_turn (b := b) hT hT0 (i := ⟨n, by omega⟩) (j := ⟨n + 1, by omega⟩) rfl).1
  have gq := (hδ.2.2.2.2 (2 * (n + 1)) (by omega) _ hT hT0 (fun k => by
    simp [insertPair_symmetricPoints_apply])
    ((addTrivialStrands (n + 1)).comp (BraidGroup.inclSucc n)) fun i => by
        simp only [MonoidHom.comp_apply, BraidGroup.inclSucc, addTrivialStrands, BraidGroup.lift_σ]
        rfl).1
  obtain ⟨h, hh⟩ := exists_hasTrace_loop gh hx
  obtain ⟨q, hq⟩ := exists_hasTrace_loop gq hx
  -- the collision from the left
  have gr : Continuous fun s : ℝ => insertPair (withPoint i (-(1 - s) - s * η : ℝ))
      ((-(1 - s) * η : ℝ) : ℂ) η := (contDiff_insertPair (contDiff_withPoint
    (Complex.ofRealCLM.contDiff.comp (by fun_prop : ContDiff ℝ ∞ fun s : ℝ => -(1 - s) - s * η)))
    (Complex.ofRealCLM.contDiff.comp (by fun_prop : ContDiff ℝ ∞ fun s : ℝ => -(1 - s) * η))
    contDiff_const).continuous
  have ir : ∀ s ∈ Icc (0 : ℝ) 1, Injective (insertPair (withPoint i (-(1 - s) - s * η : ℝ))
      ((-(1 - s) * η : ℝ) : ℂ) η) := fun s ⟨h3, h4⟩ => by
    refine injective_insertPair_withPoint hi ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [hre, mem_Ioo, ne_eq, Complex.ofReal_inj]
    · constructor <;> nlinarith
    · constructor <;> nlinarith
    · constructor <;> linarith
    · intro h; nlinarith
    · intro h; nlinarith
    · intro h; nlinarith
  -- the passage
  have gp : Continuous fun s : ℝ => insertPair (withPoint i (passage b s)) (-η : ℂ) η :=
    (contDiff_insertPair (contDiff_withPoint (contDiff_passage b)) contDiff_const
      contDiff_const).continuous
  have ip : ∀ s ∈ Icc (0 : ℝ) 1, Injective (insertPair (withPoint i (passage b s)) (-η : ℂ) η) :=
    fun s hs => by
    have key : ∀ u : ℝ, u ^ 2 < 1 / 4 → passage b s ≠ u := fun u hu h => by
      have h5 := congrArg Complex.re h
      have h6 := congrArg Complex.im h
      simp only [passage, Complex.ofReal_re, Complex.ofReal_im] at h5 h6
      have h7 : s * (1 - s) = 0 := by cases b <;> simpa using h6
      rcases mul_eq_zero.1 h7 with h8 | h8
      · subst h8; rw [← h5] at hu; norm_num at hu
      · obtain rfl : s = 1 := by linarith
        rw [← h5] at hu; norm_num at hu
    rw [← hη0]
    refine injective_insertPair_withPoint hi (re_passage_mem hs) ?_ ?_ ?_ (key _ (by nlinarith))
      (key _ (by nlinarith))
    · rw [hre]; constructor <;> linarith
    · rw [hre]; constructor <;> linarith
    · simp only [ne_eq, Complex.ofReal_inj]; intro h; linarith
  -- the collision from the right
  have gr' : Continuous fun s : ℝ => insertPair (withPoint i ((1 - s) / 2 + s * η : ℝ))
      (-η : ℂ) (((1 - s) * η : ℝ) : ℂ) := (contDiff_insertPair (contDiff_withPoint
    (Complex.ofRealCLM.contDiff.comp (by fun_prop : ContDiff ℝ ∞ fun s : ℝ => (1 - s) / 2 + s * η)))
    contDiff_const (Complex.ofRealCLM.contDiff.comp
      (by fun_prop : ContDiff ℝ ∞ fun s : ℝ => (1 - s) * η))).continuous
  have ir' : ∀ s ∈ Icc (0 : ℝ) 1, Injective (insertPair (withPoint i ((1 - s) / 2 + s * η : ℝ))
      (-η : ℂ) (((1 - s) * η : ℝ) : ℂ)) := fun s ⟨h3, h4⟩ => by
    rw [← hη0]
    refine injective_insertPair_withPoint hi ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [hre, mem_Ioo, ne_eq, Complex.ofReal_inj]
    · constructor <;> nlinarith
    · constructor <;> linarith
    · constructor <;> nlinarith
    · intro h; nlinarith
    · intro h; nlinarith
    · intro h
      rcases h4.lt_or_eq with h5 | rfl
      · nlinarith
      · linarith
  -- the ends
  obtain ⟨y, hy⟩ : ∃ y, IsConfigurationOf (insertPair (withPoint i (-η : ℂ)) 0 (η : ℂ)) y :=
    ⟨_, by simpa using ir 1 (right_mem_Icc.2 zero_le_one), rfl⟩
  obtain ⟨z, hz⟩ : ∃ z,
      IsConfigurationOf (insertPair (withPoint i ((1 / 2 : ℝ) : ℂ)) (-η : ℂ) η) z :=
    ⟨_, by simpa only [passage_one] using ip 1 (right_mem_Icc.2 zero_le_one), rfl⟩
  have e0 := insertPair_symmetricPoints (n := n) hi (-η) η
  rw [hη0] at e0
  obtain ⟨r, hr⟩ := exists_hasTrace (a := x) (b := y) gr ir (by simpa [e0] using hx)
    (by simpa using hy)
  obtain ⟨p', hp'⟩ := exists_hasTrace (a := x) (b := z) gp ip
    (by simpa only [passage_zero, ← e0] using hx) (by simpa only [passage_one] using hz)
  obtain ⟨r', hr'⟩ := exists_hasTrace (a := z) (b := y) gr' ir' (by simpa using hz)
    (isConfigurationOf_of_range_eq hy (ir' 1 (right_mem_Icc.2 zero_le_one)) (by
      simpa using range_insertPair_withPoint i (-η : ℂ) 0 η))
  exact ⟨y, z, h, q, r, p', r', hy, hh, hq, hr, hp', hr'⟩

end SeidelSmith
