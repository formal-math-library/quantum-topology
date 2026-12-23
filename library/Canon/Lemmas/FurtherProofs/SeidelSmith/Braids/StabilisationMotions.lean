import Canon.Lemmas.FurtherProofs.SeidelSmith.Braids.StabilisedLoop
import Canon.Lemmas.FurtherProofs.SeidelSmith.Cluster.Configurations
import Canon.Lemmas.SymplecticKhovanov.SymmetricPoints

/-!
# The motions of the second Markov move

A point on the left of a small pair comes to it in two ways: after a half turn of the pair and the
inverse of a braid it comes from the left, and it passes the pair on one side and comes from the
right.  The ways differ by the loop of the stabilised braid, and without the pair by that of the
braid.

## Main results

* `SeidelSmith.homotopic_small`, `SeidelSmith.homotopic_big`.
-/

open Set Function SymplecticKhovanov Braid UnorderedConfigurationSpace
open FurtherTheory.SymplecticKhovanov (strictMono_symmetricPoints sum_symmetricPoints)
open scoped ContDiff unitInterval

namespace SeidelSmith

variable {n : ℕ}

/-- The symmetric points other than `-1` do not lie between `-2` and `1`. -/
theorem symmetricPoints_of_ne {i : Fin n} (hi : i.val + 1 = n) {k : Fin (2 * n)}
    (hk : k.val ≠ i.val) : symmetricPoints n k ≤ -2 ∨ 1 ≤ symmetricPoints n k := by
  unfold symmetricPoints
  split_ifs with h
  · left
    have : (k.val : ℝ) + 2 ≤ n := by exact_mod_cast (by omega : k.val + 2 ≤ n)
    linarith
  · right
    have : (n : ℝ) ≤ k.val := by exact_mod_cast not_lt.1 h
    linarith

theorem continuous_passage (b : Bool) : Continuous (passage b) := by
  have h : passage b = fun s : ℝ => ((-1 + 3 / 2 * s : ℝ) : ℂ) +
      (((if b then 1 else -1) * (s * (1 - s)) : ℝ) : ℂ) * Complex.I :=
    funext fun s => Complex.ext (by simp [passage]) (by simp [passage])
  rw [h]
  fun_prop

theorem passage_zero (b : Bool) : passage b 0 = ((-1 : ℝ) : ℂ) :=
  Complex.ext (by simp [passage]) (by simp [passage])

theorem passage_one (b : Bool) : passage b 1 = ((1 / 2 : ℝ) : ℂ) :=
  Complex.ext (by norm_num [passage]) (by simp [passage])

/-- The motion of a braid of the points on the left. -/
theorem hasBraid_of_performs {m : ℕ} (h : n ≤ m) {T : Fin m → ℝ} (hT : StrictMono T)
    (h0 : ∑ k, T k = 0) (hTk : ∀ k : Fin n, T (Fin.castLE h k) = k.val - n) {β : BraidGroup n}
    {δ : ℝ → Fin n → ℂ} (hδ : Performs (fun k => (k.val : ℝ) - n) β⁻¹ δ)
    {φ : BraidGroup n →* BraidGroup m}
    (hφ : ∀ i, φ (BraidGroup.σ i) = BraidGroup.σ (Fin.castLE (Nat.sub_le_sub_right h 1) i))
    {x : UnorderedConfigurationSpace (Fin m) ℂ} {q : Path x x}
    (hq : HasTrace (fun s => putIn T (δ s)) q) : HasBraid T (φ β)⁻¹ q := by
  rw [← map_inv]
  exact hasBraid_of_isBraidLoop (hδ.2.2.2.2 m h T hT h0 hTk φ hφ) hq

/-- **Small configurations.** -/
theorem homotopic_small (i : Fin n) (hi : i.val + 1 = n) (b : Bool) {β : BraidGroup n}
    {δ : ℝ → Fin n → ℂ} (hδ : Performs (fun k => (k.val : ℝ) - n) β⁻¹ δ)
    {γ : ℝ → Fin (2 * n) → ℂ} (hγ : IsBraidLoop (symmetricPoints n) (addTrivialStrands n β) γ)
    {x y z : UnorderedConfigurationSpace (Fin (2 * n)) ℂ} {p q : Path x x} {r : Path x y}
    {p' : Path x z} {r' : Path z y} (hp : HasTrace γ p)
    (hq : HasTrace (fun s => putIn (symmetricPoints n) (δ s)) q)
    (hr : HasTrace (fun s => withPoint i ((s - 1 : ℝ) : ℂ)) r)
    (hp' : HasTrace (fun s => withPoint i (passage b s)) p')
    (hr' : HasTrace (fun s => withPoint i (((1 - s) / 2 : ℝ) : ℂ)) r') :
    (p.trans (q.trans r)).Homotopic (p'.trans r') := by
  have hT := strictMono_symmetricPoints n
  have h0 := sum_symmetricPoints n
  have hx : IsConfigurationOf (fun k => (symmetricPoints n k : ℂ)) x := by
    have := hp 0
    rwa [p.source, Icc.coe_zero, hγ.1.2.1] at this
  have hpq := (hasBraid_of_performs (by omega) hT h0 (fun k => by simp [symmetricPoints]) hδ
    (φ := addTrivialStrands n) (fun _ => BraidGroup.lift_σ _ _ _ _) hq).mul hT
      (hasBraid_of_isBraidLoop hγ hp)
  rw [inv_mul_cancel] at hpq
  have H : (p.trans (q.trans r)).Homotopic r :=
    (Path.Homotopic.trans_assoc p q r).symm.trans ((hpq.homotopic hT (isBraidLoop_one hT h0)
      (q := .refl x) fun _ => hx).hcomp (.refl r) |>.trans (Path.Homotopic.refl_trans r))
  refine H.trans ?_
  let j : Fin (2 * n) := ⟨i.val, by omega⟩
  let S : Set (Fin (2 * n) → ℂ) :=
    {z | (∀ k ≠ j, z k = symmetricPoints n k) ∧ (z j).re ∈ Ioo (-2 : ℝ) 1}
  have hS : Convex ℝ S := fun z hz w hw r s hr hs hrs => by
    refine ⟨fun k hk => ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, hz.1 k hk, hw.1 k hk]
      rw [← add_smul, hrs, one_smul]
    · simpa using convex_Ioo (-2 : ℝ) 1 hz.2 hw.2 hr hs hrs
  have hmem : ∀ w : ℂ, w.re ∈ Ioo (-2 : ℝ) 1 → withPoint i w ∈ S := fun w hw =>
    ⟨fun k hk => by rw [withPoint, update_of_ne hk], by rw [withPoint, update_self]; exact hw⟩
  have := hS.contractibleSpace ⟨_, hmem 0 (by norm_num)⟩
  have hi : ∀ z ∈ S, Injective z := by
    have key : ∀ z ∈ S, ∀ k ≠ j, z j ≠ z k := fun z hz k hk e => by
      have h1 := hz.2
      rw [e, hz.1 k hk, Complex.ofReal_re] at h1
      rcases symmetricPoints_of_ne hi fun h => hk (Fin.ext h) with h2 | h2
      exacts [h1.1.not_ge h2, h1.2.not_ge h2]
    intro z hz k l e
    rcases eq_or_ne k j with rfl | hk
    · by_contra h
      exact key z hz l (Ne.symm h) e
    · rcases eq_or_ne l j with rfl | hl
      · exact (key z hz k hk e.symm).elim
      · rw [hz.1 k hk, hz.1 l hl] at e
        exact hT.injective (by exact_mod_cast e)
  have hc : ∀ {w : ℝ → ℂ}, Continuous w → ContinuousOn (fun s => withPoint i (w s)) (Icc 0 1) :=
    fun hw => (continuous_const.update _ hw).continuousOn
  refine homotopic_of_contractibleSpace hi hr (hasTrace_joinMotion hp' hr') (hc (by fun_prop))
    (continuousOn_joinMotion (hc ?_) (hc (by fun_prop)) ?_) (fun s hs => hmem _ ?_)
    (joinMotion_mem (fun s hs => hmem _ ?_) fun s hs => hmem _ ?_) ?_ ?_
  · exact continuous_passage b
  · simp [passage_one]
  · rw [Complex.ofReal_re]
    constructor <;> linarith [hs.1, hs.2]
  · constructor <;> simp only [passage] <;> linarith [hs.1, hs.2]
  · rw [Complex.ofReal_re]
    constructor <;> linarith [hs.1, hs.2]
  · norm_num [joinMotion, passage_zero]
  · norm_num [joinMotion]

/-- The coordinates of the symmetric points with one point moved and a small pair. -/
theorem insertPair_withPoint {i : Fin n} (hi : i.val + 1 = n) (w p q : ℂ)
    (k : Fin (2 * (n + 1))) : insertPair (withPoint i w) p q k =
      if k.val < i.val then (k.val : ℂ) - n else if k.val = i.val then w else if k.val = n then p
        else if k.val = n + 1 then q else (k.val : ℂ) - n - 1 := by
  unfold insertPair withPoint
  simp only [update_apply, symmetricPoints, Fin.ext_iff]
  split_ifs <;> first | rfl | (exfalso; omega) | push_cast
  · ring
  · rw [Nat.cast_sub (by omega)]
    push_cast
    ring

theorem insertPair_mem_passTuples {i : Fin n} (hi : i.val + 1 = n) {w p q : ℂ} {b : Bool}
    (hw : w.re ∈ Ioo (-2 : ℝ) 1) (hp : p.re ∈ Ioo (-2 : ℝ) 1) (hq : q.re ∈ Ioo (-2 : ℝ) 1)
    (hpq : p.re < q.re) (h : ∀ u, u = p ∨ u = q → w.re = u.re →
      if b then u.im < w.im else w.im < u.im) :
    insertPair (withPoint i w) p q ∈ passTuples ⟨i.val, by omega⟩ ⟨n + 1, by omega⟩ b := by
  have e := insertPair_withPoint hi w p q
  refine ⟨fun k l hkl hn => ?_, fun l hl hln he => ?_⟩
  · rw [e, e]
    have hkl' := Fin.lt_def.1 hkl
    simp only [Fin.ext_iff, Fin.le_def, not_and, not_le] at hn
    have h1 : (k.val : ℝ) + 1 ≤ l.val := by exact_mod_cast hkl'
    have h2 : k.val < i.val → (k.val : ℝ) + 2 ≤ n := fun h => by
      exact_mod_cast (by omega : k.val + 2 ≤ n)
    have h3 : n + 2 ≤ l.val → (n : ℝ) + 2 ≤ l.val := fun h => by exact_mod_cast h
    obtain ⟨w1, w2⟩ := hw
    obtain ⟨p1, p2⟩ := hp
    obtain ⟨q1, q2⟩ := hq
    split_ifs <;> first | (exfalso; omega) | skip
    all_goals try simp only [Complex.sub_re, Complex.natCast_re, Complex.one_re]
    all_goals first | linarith | linarith [h2 (by omega)] | linarith [h3 (by omega)] |
      linarith [h2 (by omega), h3 (by omega)]
  · have hl' := Fin.lt_def.1 hl
    have hln' := Fin.le_def.1 hln
    have e1 : insertPair (withPoint i w) p q ⟨i.val, by omega⟩ = w := by simp [e]
    have e2 : insertPair (withPoint i w) p q l = p ∨ insertPair (withPoint i w) p q l = q := by
      simp only at hl' hln'
      rw [e]
      split_ifs <;> first | (exfalso; omega) | simp
    rw [e1] at he ⊢
    exact h _ e2 he

theorem strictMono_re_insertPair {i : Fin n} (hi : i.val + 1 = n) {w p q : ℂ} (hw : -2 < w.re)
    (hp : w.re < p.re) (hpq : p.re < q.re) (hq : q.re < 1) :
    StrictMono fun k => (insertPair (withPoint i w) p q k).re := by
  intro k l hkl
  simp only [insertPair_withPoint hi]
  have hkl' := Fin.lt_def.1 hkl
  have h1 : (k.val : ℝ) + 1 ≤ l.val := by exact_mod_cast hkl'
  have h2 : k.val < i.val → (k.val : ℝ) + 2 ≤ n := fun h => by
    exact_mod_cast (by omega : k.val + 2 ≤ n)
  have h3 : n + 2 ≤ l.val → (n : ℝ) + 2 ≤ l.val := fun h => by exact_mod_cast h
  split_ifs <;> first | (exfalso; omega) | skip
  all_goals try simp only [Complex.sub_re, Complex.natCast_re, Complex.one_re]
  all_goals first | linarith | linarith [h2 (by omega)] | linarith [h3 (by omega)] |
    linarith [h2 (by omega), h3 (by omega)]

/-- The symmetric points with a small pair. -/
theorem insertPair_symmetricPoints {i : Fin n} (hi : i.val + 1 = n) (p q : ℝ) :
    (fun k => ((insertPair (symmetricPoints n) p q k : ℝ) : ℂ)) =
      insertPair (withPoint i ((-1 : ℝ) : ℂ)) (p : ℂ) q := by
  have h : ((-1 : ℝ) : ℂ) = symmetricPoints n ⟨i.val, by omega⟩ := by
    have h1 : (i.val : ℝ) + 1 = n := by exact_mod_cast hi
    rw [symmetricPoints, if_pos i.2, ← h1]
    congr 1
    ring
  funext k
  rw [withPoint, h, update_eq_self]
  unfold insertPair
  split_ifs <;> rfl

/-- **Configurations with a small pair.** -/
theorem homotopic_big (i : Fin n) (hi : i.val + 1 = n) (b : Bool) {β : BraidGroup n}
    {δ : ℝ → Fin n → ℂ} (hδ : Performs (fun k => (k.val : ℝ) - n) β⁻¹ δ)
    {η : ℝ} (hη : η ∈ Ioo (0 : ℝ) (1 / 2)) {γ : ℝ → Fin (2 * (n + 1)) → ℂ}
    (hγ : IsBraidLoop (insertPair (symmetricPoints n) (-η) η) (addTrivialStrands (n + 1)
      (BraidGroup.inclSucc n β * BraidGroup.mk (n + 1) (FreeGroup.mk [(⟨i.val, by omega⟩, b)]))) γ)
    {x y z : UnorderedConfigurationSpace (Fin (2 * (n + 1))) ℂ} {p h q : Path x x} {r : Path x y}
    {p' : Path x z} {r' : Path z y} (hp : HasTrace γ p)
    (hh : HasTrace (turn (insertPair (symmetricPoints n) (-η) η) ⟨n, by omega⟩
      ⟨n + 1, by omega⟩ b) h)
    (hq : HasTrace (fun s => putIn (insertPair (symmetricPoints n) (-η) η) (δ s)) q)
    (hr : HasTrace (fun s => insertPair (withPoint i (-(1 - s) - s * η : ℝ))
      ((-(1 - s) * η : ℝ) : ℂ) η) r)
    (hp' : HasTrace (fun s => insertPair (withPoint i (passage b s)) (-η : ℂ) η) p')
    (hr' : HasTrace (fun s => insertPair (withPoint i ((1 - s) / 2 + s * η : ℝ))
      (-η : ℂ) (((1 - s) * η : ℝ) : ℂ)) r') :
    (p.trans (h.trans (q.trans r))).Homotopic (p'.trans r') := by
  obtain ⟨η0, η1⟩ := hη
  let T := insertPair (symmetricPoints n) (-η) η
  have eT : (fun k => (T k : ℂ)) = insertPair (withPoint i ((-1 : ℝ) : ℂ)) ((-η : ℝ) : ℂ) η :=
    insertPair_symmetricPoints hi (-η) η
  have hT : StrictMono T := fun k l hkl => by
    have h1 := strictMono_re_insertPair hi (w := ((-1 : ℝ) : ℂ)) (p := ((-η : ℝ) : ℂ)) (q := η)
      (by norm_num) (by simp only [Complex.ofReal_re]; linarith)
      (by simp only [Complex.ofReal_re]; linarith) (by simp only [Complex.ofReal_re]; linarith) hkl
    rw [← eT] at h1
    exact h1
  have h0 : ∑ k, T k = 0 := by
    have h1 : ∑ k, (T k : ℂ) = 0 := by
      simpa only [hγ.1.2.1] using (hγ.1.2.2.2 0 ⟨le_rfl, zero_le_one⟩).2
    exact_mod_cast h1
  have hc : ∀ {w p q : ℝ → ℂ}, Continuous w → Continuous p → Continuous q →
      ContinuousOn (fun s => insertPair (withPoint i (w s)) (p s) (q s)) (Icc 0 1) := by
    intro w p q hw hp hq
    refine (continuous_pi fun k => ?_).continuousOn
    simp only [insertPair_withPoint hi]
    split_ifs <;> fun_prop
  have hP := hasBraid_stabilise hT h0 (hasTrace_joinMotion hp' hr') hr
    (continuousOn_joinMotion (hc (continuous_passage b) continuous_const continuous_const)
      (hc (by fun_prop) continuous_const (by fun_prop)) ?_)
    (hc (by fun_prop) (by fun_prop) continuous_const) ?_ ?_ i hi (b := b)
    (joinMotion_mem (fun s hs => ?_) fun s hs => ?_) ?_ (fun s hs => ?_)
    (hasBraid_of_isBraidLoop (isBraidLoop_turn hT h0 rfl) hh)
    (hasBraid_of_performs (by omega) hT h0 ?_ hδ
      (φ := (addTrivialStrands (n + 1)).comp (BraidGroup.inclSucc n)) ?_ hq)
  · have H := (hP.homotopic hT hγ hp).symm
    exact (H.hcomp (.refl _)).trans ((Path.Homotopic.trans_assoc _ _ _).trans
      (((Path.Homotopic.refl _).hcomp (Path.Homotopic.symm_trans _)).trans
        (Path.Homotopic.trans_refl _)))
  · norm_num [passage_one]
  · rw [eT]
    norm_num [joinMotion, passage_zero]
  · rw [eT]
    norm_num
  · have h2 : ((-η : ℂ)).re = -η ∧ (-η : ℂ).im = 0 := by simp
    refine insertPair_mem_passTuples hi ?_ ?_ ?_ ?_ ?_
    · constructor <;> simp only [passage] <;> linarith [hs.1, hs.2]
    · constructor <;> rw [h2.1] <;> linarith
    · constructor <;> rw [Complex.ofReal_re] <;> linarith
    · rw [h2.1, Complex.ofReal_re]
      linarith
    · have key : ∀ u : ℂ, u.im = 0 → u.re ∈ Ioo (-1 : ℝ) (1 / 2) → (passage b s).re = u.re →
          if b then u.im < (passage b s).im else (passage b s).im < u.im := by
        intro u hu hu' e
        simp only [passage] at e
        have h3 : 0 < s * (1 - s) := mul_pos (by linarith [hu'.1]) (by linarith [hu'.2])
        cases b <;> simp [hu, passage] <;> linarith
      rintro u (rfl | rfl) e
      · exact key _ h2.2 (by constructor <;> rw [h2.1] <;> linarith) e
      · exact key _ (Complex.ofReal_im _) (by constructor <;> rw [Complex.ofReal_re] <;> linarith) e
  · have h2 : ((-η : ℂ)).re = -η := by simp
    have h3 : 0 ≤ s * η := mul_nonneg hs.1 η0.le
    have h4 : 0 ≤ (1 - s) * η := mul_nonneg (by linarith [hs.2]) η0.le
    have h5 : 0 ≤ (1 - s) * (1 / 2 - η) := mul_nonneg (by linarith [hs.2]) (by linarith)
    refine insertPair_mem_passTuples hi ?_ ?_ ?_ ?_ ?_
    · constructor <;> rw [Complex.ofReal_re] <;> linarith [hs.1, hs.2]
    · constructor <;> rw [h2] <;> linarith
    · constructor <;> rw [Complex.ofReal_re] <;> linarith [hs.1, hs.2]
    · rw [h2, Complex.ofReal_re]
      linarith
    · rintro u (rfl | rfl) e
      · rw [h2, Complex.ofReal_re] at e
        linarith [hs.1, hs.2]
      · rw [Complex.ofReal_re, Complex.ofReal_re] at e
        have h6 : s * η = 0 := by linarith
        obtain rfl : s = 0 := (mul_eq_zero.1 h6).resolve_right η0.ne'
        linarith
  · rw [joinMotion, if_neg (by norm_num), insertPair_withPoint hi, insertPair_withPoint hi]
    have h2 : ¬n + 1 < i.val := by omega
    have h3 : ¬n + 1 = i.val := by omega
    norm_num [h2, h3]
    exact η0
  · refine strictMono_re_insertPair hi ?_ ?_ ?_ ?_ <;> simp only [Complex.ofReal_re]
    all_goals nlinarith [hs.1, hs.2]
  · intro k
    simp [T, insertPair, symmetricPoints]
  · intro k
    simp only [MonoidHom.comp_apply, addTrivialStrands, BraidGroup.inclSucc, BraidGroup.lift_σ]
    rfl

end SeidelSmith
